# /// script
# requires-python = ">=3.11"
# dependencies = ["highspy>=1.7", "numpy>=1.26", "ortools>=9.10"]
# ///
"""Find the case tree for the spectral rhythms of K onsets on N pulses, with exact integer Farkas
certificates. `fuglede_tree_lean.py` writes it as a Lean module.

    uv run scripts/fuglede_tree_export.py 360 30 [jobs]

Writes `out/tree_N.json` containing:
- `orders`: the divisors of N but 1
- `tree`: recursive dict
    {"kind": "leaf", "id": int, "rows": [(row_tag, is_eq, rhs, [(var_idx, coeff), ...], mult), ...]}
    {"kind": "rule"}: more powers of a prime occur than its exponent in K
    {"kind": "split", "side": "A"|"B", "d": int, "true": node, "false": node}
"""
import json
import sys
import time
from fractions import Fraction
from math import lcm
from multiprocessing import Pool
from pathlib import Path

import highspy
import numpy as np
from fuglede_case_tree import Problem

N, K = int(sys.argv[1]), int(sys.argv[2])
INF = highspy.kHighsInf
PROB = Problem(N, K)


def sparse(vec):
    return [[int(j), int(vec[j])] for j in np.nonzero(vec)[0]]


def named_rows(problem, state):
    """Return list of `(c_vec, b, is_eq, tag)` for all active conditions at `state`."""
    rows, k, one = [], problem.k, np.ones(problem.size, int)
    for side, other, shift in (("A", "B", 0), ("B", "A", problem.size)):
        def add(c, b, equal=False, tag=""):
            z = np.zeros(2 * problem.size, int)
            z[shift:shift + problem.size] = c
            rows.append((z, int(b), bool(equal), tag))

        add(one, k * (k - 1), True, f"hT{side}")
        for d in problem.orders:
            c, c0 = problem.power[d]
            if state.get((other, d)) is True:
                add(c, -c0, True, f"q{side}{d}")
            else:
                add(c, -c0, False, f"p{side}{d}")
            sv = state.get((side, d))
            if sv is not None:
                unit = np.zeros(problem.size, int)
                unit[problem.index[d]] = 1
                if sv:
                    add(unit, 2, False, f"u{side}{d}")
                else:
                    add(unit, 0, True, f"z{side}{d}")
        for p, e in problem.f.items():
            for j in range(1, e + 1):
                c, c0 = problem.agree[problem.n // p**j]
                add(-c, c0 - k * p ** min(problem.v[p], j), False, f"f{side}{p}_{j}")
        best = {}
        for m, orders, bound in problem.standard:
            if bound < best.get(m, (m, None))[0] and all(state.get((side, d)) is False for d in orders):
                best[m] = (bound, orders)
        for m, (bound, orders) in best.items():
            c, c0 = problem.agree[problem.n // m]
            tag = f"s{side}{m}_" + "_".join(str(o) for o in orders)
            add(-c, c0 - k * bound, False, tag)
        for s in problem.orders:
            if s < k:
                a, b = divmod(k, s)
                c, c0 = problem.agree[s]
                add(c, b * (a + 1) ** 2 + (s - b) * a * a - c0, False, f"e{side}{s}")
        for s, groups, bound in problem.modular:
            if all(any(state.get((other, d)) for d in g) for g in groups):
                # Identify prime p from group ratios
                p = groups[0][1] // groups[0][0]
                if bound is None:
                    add(np.zeros(problem.size, int), 1, False, f"m{side}{p}_{s}")
                    continue
                c, c0 = problem.agree[s]
                add(c, bound - c0, False, f"r{side}{p}_{s}")
    for i, cl in enumerate(problem.clauses):
        z = np.zeros(2 * problem.size, int)
        z[[problem.index[d] for d in cl]] = 1
        rows.append((z, 2, False, f"hC{i}"))
    return rows


def check_leaf_int(rows, mults):
    acc = {}
    rhs = 0
    for idx, y in mults:
        c, b, is_eq, _ = rows[idx]
        if not is_eq and y < 0:
            return False
        rhs += y * int(b)
        for j in np.nonzero(c)[0]:
            jj = int(j)
            acc[jj] = acc.get(jj, 0) + y * int(c[jj])
            if acc[jj] == 0:
                del acc[jj]
    return rhs > 0 and all(v <= 0 for v in acc.values())


def solve_leaf_int(problem, rows):
    nv = 2 * problem.size + 1
    scale = [max(1, int(np.abs(c).max())) for c, _, _, _ in rows]
    m = np.zeros((len(rows), nv))
    low, high = np.zeros(len(rows)), np.full(len(rows), INF)
    for i, ((c, b, eq, _), s) in enumerate(zip(rows, scale)):
        m[i, :-1], low[i] = c / s, b / s
        if eq:
            high[i] = b / s
        else:
            m[i, -1] = -1
    lp = highspy.HighsLp()
    lp.num_col_, lp.num_row_ = nv, len(rows)
    lp.col_cost_ = np.r_[np.zeros(nv - 1), -1.0]
    lp.col_lower_ = np.r_[np.zeros(nv - 1), -1e4]
    lp.col_upper_ = np.r_[np.full(nv - 1, INF), 1.0]
    lp.row_lower_, lp.row_upper_ = low, high
    nz = [np.nonzero(r)[0] for r in m]
    lp.a_matrix_.format_ = highspy.MatrixFormat.kRowwise
    lp.a_matrix_.start_ = np.r_[0, np.cumsum([len(j) for j in nz])]
    lp.a_matrix_.index_ = np.concatenate(nz)
    lp.a_matrix_.value_ = np.concatenate([m[i, j] for i, j in enumerate(nz)])
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("threads", 1)
    h.passModel(lp)
    h.run()
    status = h.getModelStatus()
    if status == highspy.HighsModelStatus.kInfeasible:
        _, has, ray = h.getDualRay()
        y = np.array(ray) if has else None
        t = -1.0
    elif status == highspy.HighsModelStatus.kOptimal:
        t = -h.getInfo().objective_function_value
        y = np.array(h.getSolution().row_dual)
    else:
        return 1.0, None
    if t > -1e-7 or y is None:
        return t, None
    for sgn in (1, -1):
        fracs = []
        for i, ((c, b, eq, _), s, val) in enumerate(zip(rows, scale, sgn * y)):
            if abs(val) < 1e-10 or (val < 0 and not eq):
                continue
            q = Fraction(float(val)).limit_denominator(10**6) / s
            if q != 0:
                fracs.append((i, q))
        if not fracs:
            continue
        L = 1
        for _, q in fracs:
            L = lcm(L, q.denominator)
        mults = [(i, int(q * L)) for i, q in fracs]
        if check_leaf_int(rows, mults):
            return t, [[rows[i][3], bool(rows[i][2]), int(rows[i][1]), sparse(rows[i][0]), int(yv)]
                      for i, yv in mults]
    return t, None


def choose_split(problem, state, t):
    best = None
    for q in ((s, d) for s in "AB" for d in problem.orders if (s, d) not in state):
        gains = []
        for value in (True, False):
            child = problem.close({**state, q: value})
            if child is None:
                u = -1.0
            else:
                u, _ = solve_leaf_int(problem, named_rows(problem, child))
            gains.append(t - u + (0.5 if u < -1e-7 else 0) + 1e-4)
        sc = gains[0] * gains[1]
        if best is None or sc > best[0]:
            best = (sc, q)
    return None if best is None else best[1]


def solve_subtree(state, max_depth=None, depth=0):
    st = PROB.close(state)
    if st is None:
        return {"kind": "rule"}
    rows = named_rows(PROB, st)
    t, cert = solve_leaf_int(PROB, rows)
    if cert is not None:
        return {"kind": "leaf", "rows": cert}
    q = choose_split(PROB, st, t)
    assert q is not None, f"open node at depth {depth}"
    if max_depth is not None and depth >= max_depth:
        return {"kind": "todo", "state": [[s, d, bool(v)] for (s, d), v in st.items()], "q": [q[0], q[1]]}
    return {
        "kind": "split",
        "side": q[0],
        "d": q[1],
        "true": solve_subtree({**st, q: True}, max_depth, depth + 1),
        "false": solve_subtree({**st, q: False}, max_depth, depth + 1),
    }


def worker(task):
    state_list, q = task
    st = {(s, d): v for s, d, v in state_list}
    return {
        "kind": "split",
        "side": q[0],
        "d": q[1],
        "true": solve_subtree({**st, (q[0], q[1]): True}),
        "false": solve_subtree({**st, (q[0], q[1]): False}),
    }


def assign_ids_and_fill(node, results, it_state, leaf_counter):
    if node["kind"] == "todo":
        idx = it_state[0]
        it_state[0] += 1
        node = results[idx]
    if node["kind"] == "leaf":
        node["id"] = leaf_counter[0]
        leaf_counter[0] += 1
        return node
    if node["kind"] == "rule":
        return node
    node["true"] = assign_ids_and_fill(node["true"], results, it_state, leaf_counter)
    node["false"] = assign_ids_and_fill(node["false"], results, it_state, leaf_counter)
    return node


def collect_todos(node, out):
    if node["kind"] == "todo":
        out.append((node["state"], node["q"]))
    elif node["kind"] == "split":
        collect_todos(node["true"], out)
        collect_todos(node["false"], out)


def main():
    out_path = Path(f"out/tree_{N}.json")
    jobs = int(sys.argv[3]) if len(sys.argv) > 3 else 8
    t0 = time.time()
    print(f"Building top of {N}/{K} tree (depth 5)...")
    top = solve_subtree({}, max_depth=5)
    todos = []
    collect_todos(top, todos)
    print(f"Dispatching {len(todos)} subtrees across {jobs} workers...")
    with Pool(jobs) as pool:
        results = pool.map(worker, todos, chunksize=1)
    leaf_counter = [0]
    tree = assign_ids_and_fill(top, results, [0], leaf_counter)
    print(f"Complete: {leaf_counter[0]} certified leaves in {time.time() - t0:.1f} s")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps({"n": N, "k": K, "orders": PROB.orders, "leaves": leaf_counter[0], "tree": tree}), encoding="utf-8")
    print(f"Wrote {out_path} ({out_path.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
