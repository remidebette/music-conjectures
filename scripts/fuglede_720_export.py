# /// script
# requires-python = ">=3.11"
# dependencies = ["highspy>=1.7", "numpy>=1.26", "ortools>=9.10"]
# ///
"""Export exact integer Farkas certificate trees for all 38 (a, b) mod-3 size patterns of
60 onsets on 720 pulses (using bounded [min M_9, max M_9] intervals).

    uv run --offline scripts/fuglede_720_export.py [--jobs 12] [--out out/tree_720.json]
"""
import argparse
import json
import os
import sys
import time
from fractions import Fraction
from itertools import combinations_with_replacement as cwr
from itertools import product
from math import lcm
from multiprocessing import Pool
from pathlib import Path

import highspy
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fuglede_case_tree import Problem

N, K = 720, 60
INF = highspy.kHighsInf


def children(tops, other):
    return [{(m > 0, sum(c * c for c in ch))
             for ch in cwr(range(21), 3) if sum(ch) == s for m in range(21)
             if all(c * o >= 20 * m and (c * o - 20 * m) % 60 == 0 for c in ch for o in other)}
            for s in tops]


def patterns():
    tops, out = [t for t in cwr(range(1, 59), 3) if sum(t) == K], []
    for a, b in product(tops, tops):
        if a > b or any(x * y % K for x in a for y in b):
            continue
        opts_a, opts_b = children(a, b), children(b, a)
        if all(opts_a) and all(opts_b) and any(m for s in opts_a for m, _ in s) and any(m for s in opts_b for m, _ in s):
            m9a = [sum(q for _, q in c) for c in product(*opts_a) if any(m for m, _ in c)]
            m9b = [sum(q for _, q in c) for c in product(*opts_b) if any(m for m, _ in c)]
            out.append((sum(x * x for x in a), min(m9a), max(m9a),
                        sum(x * x for x in b), min(m9b), max(m9b), list(a), list(b)))
    return out


def sparse(vec):
    return [[int(j), int(vec[j])] for j in np.nonzero(vec)[0]]


def named_rows_720(problem, state, fixed):
    """Same as `fuglede_tree_export.named_rows`, plus M3/M9 class-size rows."""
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
                p = groups[0][1] // groups[0][0]
                if bound is None:
                    add(np.zeros(problem.size, int), 1, False, f"m{side}{p}_{s}")
                    continue
                c, c0 = problem.agree[s]
                add(c, bound - c0, False, f"r{side}{p}_{s}")
    # one order of each standard complement occurs on the side that does not tile, if it is given
    for i, cl in enumerate(problem.clauses if problem.side else []):
        z = np.zeros(2 * problem.size, int)
        z[[problem.index[d] + (problem.size if problem.side == "B" else 0) for d in cl]] = 1
        rows.append((z, 2, False, f"C{problem.side}{i}"))
    # Class-size rows for M_3 and M_9
    m3a, lo9a, hi9a, m3b, lo9b, hi9b = fixed
    for side_idx, sname, (m3, lo9, hi9) in ((0, "A", (m3a, lo9a, hi9a)), (1, "B", (m3b, lo9b, hi9b))):
        c3, c30 = problem.agree[3]
        z3 = np.zeros(2 * problem.size, int)
        z3[problem.size * side_idx:problem.size * (side_idx + 1)] = c3
        rows.append((z3, int(m3 - c30), True, f"M3{sname}"))
        c9, c90 = problem.agree[9]
        z9 = np.zeros(2 * problem.size, int)
        z9[problem.size * side_idx:problem.size * (side_idx + 1)] = c9
        if lo9 == hi9:
            rows.append((z9, int(lo9 - c90), True, f"M9{sname}eq"))
        else:
            rows.append((z9, int(lo9 - c90), False, f"M9{sname}lo"))
            rows.append((-z9, int(c90 - hi9), False, f"M9{sname}hi"))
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


def missing_rule(problem, state):
    for _, other in ("AB", "BA"):
        for s, q in ((80, (1, 3, 9)), (144, (1, 5))):
            if all(any(state.get((other, d * p)) for p in q) for d in problem.orders if s % d == 0):
                return {"kind": "missing", "side": other, "m": s}
    return None


def choose_split(problem, state, fixed, t):
    best = None
    for q in ((s, d) for s in "AB" for d in problem.orders if (s, d) not in state):
        gains = []
        for value in (True, False):
            child = problem.close({**state, q: value})
            if child is None or missing_rule(problem, child) is not None:
                u = -1.0
            else:
                u, _ = solve_leaf_int(problem, named_rows_720(problem, child, fixed))
            gains.append(t - u + (0.5 if u < -1e-7 else 0) + 1e-4)
        sc = gains[0] * gains[1]
        if best is None or sc > best[0]:
            best = (sc, q)
    return None if best is None else best[1]


def count_nodes(node):
    if node["kind"] == "split":
        l1, m1 = count_nodes(node["true"])
        l2, m2 = count_nodes(node["false"])
        return l1 + l2, m1 + m2
    if node["kind"] == "leaf":
        return 1, 0
    return 0, 1


def solve_pattern(args):
    idx, pat, out_dir, max_leaves = args
    out_file = Path(out_dir) / f"pat_{idx:02d}.json"
    if out_file.exists():
        data = json.loads(out_file.read_text())
        return idx, data, 0.0, True
    m3a, lo9a, hi9a, m3b, lo9b, hi9b, a, b = pat
    fixed = (m3a, lo9a, hi9a, m3b, lo9b, hi9b)
    prob = Problem(N, K)
    prob.side = None  # nothing used depends on which side does not tile
    t0 = time.time()
    seen_leaves = 0

    def rec(state, depth=0):
        nonlocal seen_leaves
        st = prob.close(state)
        if st is None:
            return {"kind": "rule"}
        mr = missing_rule(prob, st)
        if mr is not None:
            return mr
        rows = named_rows_720(prob, st, fixed)
        t, cert = solve_leaf_int(prob, rows)
        if cert is not None:
            seen_leaves += 1
            if max_leaves and seen_leaves > max_leaves:
                raise RuntimeError(f"pattern {idx} exceeded max_leaves={max_leaves}")
            return {"kind": "leaf", "rows": cert}
        q = choose_split(prob, st, fixed, t)
        assert q is not None, f"open node in pattern {idx} at depth {depth}"
        return {
            "kind": "split",
            "side": q[0],
            "d": q[1],
            "true": rec({**st, q: True}, depth + 1),
            "false": rec({**st, q: False}, depth + 1),
        }

    tree = rec({})
    leaves, rules = count_nodes(tree)
    res = {"idx": idx, "a": a, "b": b, "fixed": list(fixed), "leaves": leaves, "rules": rules, "tree": tree}
    out_file.write_text(json.dumps(res))
    return idx, res, time.time() - t0, False


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 4) - 1))
    ap.add_argument("--out", type=str, default="out/tree_720.json")
    ap.add_argument("--cache-dir", type=str, default="out/tree_720_parts")
    ap.add_argument("--only", type=str, default="", help="Comma-separated pattern indices to run")
    ap.add_argument("--skip", type=str, default="", help="Comma-separated pattern indices to skip")
    ap.add_argument("--max-leaves", type=int, default=8000)
    a = ap.parse_args()
    pats = patterns()
    cache_dir = Path(a.cache_dir)
    cache_dir.mkdir(parents=True, exist_ok=True)
    only = {int(x) for x in a.only.split(",") if x.strip()} if a.only else None
    skip = {int(x) for x in a.skip.split(",") if x.strip()} if a.skip else set()
    todo = [(i, p, str(cache_dir), a.max_leaves) for i, p in enumerate(pats)
            if (only is None or i in only) and i not in skip]
    print(f"Exporting {len(todo)}/{len(pats)} patterns using {a.jobs} workers (cache: {cache_dir})...", flush=True)
    t0 = time.time()
    done = 0
    total_leaves = 0
    total_rules = 0
    with Pool(a.jobs, maxtasksperchild=1) as pool:
        for idx, res, dt, cached in pool.imap_unordered(solve_pattern, todo):
            done += 1
            total_leaves += res["leaves"]
            total_rules += res["rules"]
            tag = " [cached]" if cached else f" ({dt:.1f}s)"
            print(f"  [{done:2d}/{len(todo)}] pat {idx:2d} {res['a']} {res['b']}: "
                  f"{res['leaves']} leaves, {res['rules']} rules{tag}", flush=True)
    print(f"Finished batch: {done} patterns, {total_leaves} leaves, {total_rules} rules in {time.time() - t0:.1f}s", flush=True)
    if all((cache_dir / f"pat_{i:02d}.json").exists() for i in range(len(pats))):
        results = [json.loads((cache_dir / f"pat_{i:02d}.json").read_text()) for i in range(len(pats))]
        out_path = Path(a.out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        prob = Problem(N, K)
        payload = {
            "n": N,
            "k": K,
            "orders": prob.orders,
            "total_leaves": sum(r["leaves"] for r in results),
            "total_rules": sum(r["rules"] for r in results),
            "patterns": results,
        }
        out_path.write_text(json.dumps(payload))
        print(f"MERGED ALL {len(pats)}: {payload['total_leaves']} leaves, {payload['total_rules']} rules, "
              f"{out_path.stat().st_size / 1e6:.1f} MB", flush=True)


if __name__ == "__main__":
    main()
