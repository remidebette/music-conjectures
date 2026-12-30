# /// script
# requires-python = ">=3.11"
# dependencies = ["highspy>=1.7", "numpy>=1.26", "ortools>=9.10"]
# ///
"""Export sub-interval certificate trees for the 3 hard patterns (33, 35, 37).

Splits each pattern by exact M_9(B) value (or [lo, hi] sub-interval) into cached JSON files
under `out/tree_720_parts/pat_{idx:02d}_{sub}.json`.
"""
import argparse
import json
import sys
import time
from itertools import combinations_with_replacement as cwr
from itertools import product
from multiprocessing import Pool
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fuglede_720_export import K, N, children, count_nodes, missing_rule, named_rows_720, solve_leaf_int, choose_split
from fuglede_case_tree import Problem


def subpatterns(idx):
    specs = {
        33: ([12, 12, 36], [20, 20, 20]),
        35: ([12, 24, 24], [20, 20, 20]),
        37: ([15, 15, 30], [20, 20, 20]),
    }
    a, b = specs[idx]
    oa, ob = children(a, b), children(b, a)
    m9a = sorted({sum(q for _, q in c) for c in product(*oa) if any(m for m, _ in c)})
    m9b = sorted({sum(q for _, q in c) for c in product(*ob) if any(m for m, _ in c)})
    m3a, m3b = sum(x * x for x in a), sum(x * x for x in b)
    return [(idx, f"b{v}", a, b, (m3a, m9a[0], m9a[-1], m3b, v, v)) for v in m9b]


def solve_sub(args):
    idx, tag, a, b, fixed, out_dir, max_leaves, side = args
    out_file = Path(out_dir) / f"pat_{idx:02d}_{tag}.json"
    if out_file.exists():
        data = json.loads(out_file.read_text())
        return idx, tag, data, 0.0, True
    prob = Problem(N, K)
    prob.side = side  # the side that does not tile
    t0 = time.time()
    seen = 0

    def rec(state, depth=0):
        nonlocal seen
        st = prob.close(state)
        if st is None:
            return {"kind": "rule"}
        mr = missing_rule(prob, st)
        if mr is not None:
            return mr
        rows = named_rows_720(prob, st, fixed)
        t, cert = solve_leaf_int(prob, rows)
        if cert is not None:
            seen += 1
            if max_leaves and seen > max_leaves:
                raise RuntimeError(f"pat {idx} {tag} exceeded max_leaves={max_leaves}")
            return {"kind": "leaf", "rows": cert}
        q = choose_split(prob, st, fixed, t)
        assert q is not None, f"open node in pat {idx} {tag} at depth {depth}"
        return {
            "kind": "split", "side": q[0], "d": q[1],
            "true": rec({**st, q: True}, depth + 1),
            "false": rec({**st, q: False}, depth + 1),
        }

    tree = rec({("A", 9): False})  # B is even modulo 3, so Phi_3 divides its mask and Phi_9 does not
    leaves, rules = count_nodes(tree)
    res = {"idx": idx, "tag": tag, "side": side, "a": a, "b": b, "fixed": list(fixed),
           "leaves": leaves, "rules": rules, "tree": tree}
    out_file.write_text(json.dumps(res))
    return idx, tag, res, time.time() - t0, False


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pats", type=str, default="33,35,37")
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--side", choices="AB", help="the side that does not tile")
    ap.add_argument("--max-leaves", type=int, default=4000)
    ap.add_argument("--cache-dir", type=str, default="out/tree_720_sub")
    a = ap.parse_args()
    cache = Path(a.cache_dir)
    cache.mkdir(parents=True, exist_ok=True)
    todo = []
    for s in a.pats.split(","):
        if s.strip():
            for item in subpatterns(int(s.strip())):
                todo.append((*item, str(cache), a.max_leaves, a.side))
    print(f"Exporting {len(todo)} subpatterns using {a.jobs} workers...", flush=True)
    t0 = time.time()
    done = 0
    with Pool(a.jobs, maxtasksperchild=1) as pool:
        for idx, tag, res, dt, cached in pool.imap_unordered(solve_sub, todo):
            done += 1
            c = " [cached]" if cached else f" ({dt:.1f}s)"
            print(f"  [{done:2d}/{len(todo)}] pat {idx:02d} {tag}: {res['leaves']} leaves, {res['rules']} rules{c}", flush=True)
    print(f"DONE in {time.time() - t0:.1f}s", flush=True)


if __name__ == "__main__":
    main()
