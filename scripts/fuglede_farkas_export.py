# /// script
# requires-python = ">=3.11"
# dependencies = ["highspy>=1.7", "numpy>=1.26", "ortools>=9.10"]
# ///
"""Export exact integer Farkas certificates matching `SpectralFarkas.lean`.

For each closed leaf of the pair-count case tree (`fuglede_case_tree.py`), this script computes
exact integer multipliers (denominators cleared) and verifies them with the same sparse check as
`TilingCanons.Farkas.checkLeafDirect` (every multiplier on an inequality is >= 0, every variable
coefficient in the combined row is <= 0, and the combined right-hand side is > 0).

Usage:
    uv run scripts/fuglede_farkas_export.py 378 21 --out out/cert_378.json
    uv run scripts/fuglede_farkas_export.py 270 15 --amgm --out out/cert_270.json
    uv run scripts/fuglede_farkas_export.py 360 30 --amgm --jobs 8 --limit 900 --out out/cert_360.json
"""
import argparse
import json
import time
from fractions import Fraction
from functools import partial
from math import lcm
from multiprocessing import Pool
from pathlib import Path

import highspy
import numpy as np
from fuglede_case_tree import Problem

INF = highspy.kHighsInf


def sparse(vec):
    return [(int(j), int(vec[j])) for j in np.nonzero(vec)[0]]


def check_leaf_int(rows, mults):
    """Exact mirror of Lean's `TilingCanons.Farkas.checkLeafDirect`."""
    acc = {}
    rhs = 0
    for idx, y in mults:
        c, b, is_eq = rows[idx]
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
    """Return `(t, cert)` where `cert` is `(sub_rows, sub_mults)` if closed with an exact integer
    Farkas certificate, otherwise `(t, None)`."""
    if rows is None:
        return -1.0, ([], [])
    nv = 2 * problem.size + 1
    scale = [max(1, int(np.abs(c).max())) for c, _, _ in rows]
    m = np.zeros((len(rows), nv))
    low, high = np.zeros(len(rows)), np.full(len(rows), INF)
    for i, ((c, b, eq), s) in enumerate(zip(rows, scale)):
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
        for i, ((c, b, eq), s, val) in enumerate(zip(rows, scale, sgn * y)):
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
            sub_rows = [(bool(rows[i][2]), int(rows[i][1]), sparse(rows[i][0])) for i, _ in mults]
            sub_mults = [(k, int(yv)) for k, (_, yv) in enumerate(mults)]
            return t, (sub_rows, sub_mults)
    return t, None


def expand_export(problem, state, use_amgm=False):
    state = problem.close(state, use_phi=use_amgm)
    if state is None:
        return "rule", None
    rows = problem.rows(state, use_amgm=use_amgm)
    t, cert = solve_leaf_int(problem, rows)
    if cert is not None:
        return "leaf", cert
    cands = []
    if use_amgm:
        cands += [("phi", s, d) for s in "AB" for d in problem.orders if ("phi", s, d) not in state]
    cands += [(s, d) for s in "AB" for d in problem.orders if (s, d) not in state]
    best = None
    for q in cands:
        gains = []
        for value in (True, False):
            child = problem.close({**state, q: value}, use_phi=use_amgm)
            if child is None:
                u = -1.0
            else:
                u, _ = solve_leaf_int(problem, problem.rows(child, use_amgm=use_amgm))
            gains.append(t - u + (0.5 if u < -1e-7 else 0) + 1e-4)
        sc = gains[0] * gains[1]
        if best is None or sc > best[0]:
            best = (sc, q)
    if best is None:
        return "open", state
    return "split", [{**state, best[1]: True}, {**state, best[1]: False}]


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("n", type=int)
    ap.add_argument("k", type=int)
    ap.add_argument("--amgm", action="store_true")
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--limit", type=float, default=600)
    ap.add_argument("--out", type=Path, default=None)
    a = ap.parse_args()

    problem = Problem(a.n, a.k)
    start, todo = time.time(), [{}]
    leaves, rules, left = [], 0, []
    with Pool(a.jobs) as pool:
        while todo and time.time() - start < a.limit:
            batch, todo = todo[-1500:], todo[:-1500]
            for kind, value in pool.map(
                partial(expand_export, problem, use_amgm=a.amgm), batch, chunksize=1
            ):
                if kind == "leaf":
                    leaves.append(value)
                elif kind == "rule":
                    rules += 1
                elif kind == "open":
                    left.append(value)
                else:
                    todo += value
    elapsed = time.time() - start
    avg_rows = sum(len(rs) for rs, _ in leaves) / max(1, len(leaves))
    max_mult = max((abs(y) for _, ms in leaves for _, y in ms), default=0)
    max_digits = len(str(max_mult)) if max_mult else 0
    print(
        f"{a.n} pulses, {a.k} onsets (amgm={a.amgm}): {len(leaves)} certified leaves, "
        f"{rules} rule closures, {len(left)} open, {len(todo)} unreached "
        f"(avg {avg_rows:.1f} rows/leaf, max |mult| {max_digits} digits, {elapsed:.1f} s)"
    )
    if a.out is not None:
        a.out.parent.mkdir(parents=True, exist_ok=True)
        a.out.write_text(json.dumps({"n": a.n, "k": a.k, "amgm": a.amgm, "leaves": leaves}), encoding="utf-8")
        print(f"Wrote {a.out} ({a.out.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
