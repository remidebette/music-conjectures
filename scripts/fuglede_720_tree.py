# /// script
# requires-python = ">=3.11"
# dependencies = ["highspy>=1.7", "numpy>=1.26", "ortools>=9.10"]
# ///
"""60 onsets on 720 pulses: a case tree with exact certificates, one tree for each choice of class sizes.

Exploration, not a Lean proof. The conditions are those of `fuglede_case_tree.py`, with those of
`notes/problems/fuglede-720.md`: both places in base 3 are linked, so the sizes of the classes of A and B
modulo 3 and 9 are in a finite list, which fixes the numbers of pairs that agree modulo 3 and 9; and A and B
each miss an order modulo 80 and one modulo 144.

    uv run scripts/fuglede_720_tree.py --jobs 28
"""
import argparse
import time
from functools import partial
from itertools import combinations_with_replacement as cwr
from itertools import product
from multiprocessing import Pool

import numpy as np
from fuglede_case_tree import Problem, expand

N, K = 720, 60


def children(tops, other):
    """For each class of size in `tops`, the pairs (m > 0, sum of the squares of its children)."""
    out = []
    for s in tops:
        out.append({(m > 0, sum(c * c for c in ch))
                    for ch in cwr(range(21), 3) if sum(ch) == s for m in range(21)
                    if all(c * o >= 20 * m and (c * o - 20 * m) % 60 == 0 for c in ch for o in other)})
    return out


def sizes():
    """The possible (M_3(A), M_9(A), M_3(B), M_9(B)), up to the exchange of A and B."""
    tops, found = [t for t in cwr(range(1, 59), 3) if sum(t) == K], set()
    for a, b in product(tops, tops):
        if a > b or any(x * y % K for x in a for y in b):
            continue
        nine = [{sum(q for _, q in c) for c in product(*children(x, y)) if any(m for m, _ in c)}
                for x, y in ((a, b), (b, a))]
        for u, v in product(*nine):
            found.add((sum(x * x for x in a), u, sum(x * x for x in b), v))
    return sorted(found)


class Sized(Problem):
    fixed = None

    def rows(self, state, use_amgm=False):
        for side, other in ("AB", "BA"):
            for s, q in ((80, (1, 3, 9)), (144, (1, 5))):
                if all(any(state.get((other, d * p)) for p in q) for d in self.orders if s % d == 0):
                    return None
        rows = super().rows(state, use_amgm)
        if rows is None:
            return None
        for i, value in enumerate(self.fixed):
            c, c0 = self.agree[(3, 9)[i % 2]]
            z = np.zeros(2 * self.size, int)
            z[self.size * (i // 2):self.size * (i // 2 + 1)] = c
            rows.append((z, value - c0, True))
        return rows


def step(problem, job):
    problem.fixed, state = job
    return job[0], *expand(problem, state)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--limit", type=float, default=3600, help="seconds")
    ap.add_argument("--first", type=int, default=None, help="only so many size choices")
    a = ap.parse_args()
    problem, start = Problem.__new__(Sized), time.time()
    problem.__init__(N, K)
    todo = [(f, {}) for f in sizes()][:a.first]
    print(len(todo), "choices of sizes", flush=True)
    leaves, left, shown = 0, [], start
    with Pool(a.jobs) as pool:
        while todo and time.time() - start < a.limit:
            batch, todo = todo[-1500:], todo[:-1500]
            for fixed, kind, value in pool.imap_unordered(partial(step, problem), batch):
                if kind == "leaf":
                    leaves += 1
                elif kind == "open":
                    left.append((fixed, value))
                else:
                    todo += [(fixed, v) for v in value]
            if time.time() - shown > 60:
                shown = time.time()
                print(f"  {leaves} closed, {len(left)} open, {len(todo)} to do ({shown - start:.0f} s)", flush=True)
    print(f"{leaves} cases closed exactly, {len(left)} not closed, {len(todo)} not reached "
          f"({time.time() - start:.0f} s)")
    for fixed, value in left[:5]:
        print("  open", fixed, sorted(q for q, v in value.items() if v))


if __name__ == "__main__":
    main()
