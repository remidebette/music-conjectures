"""The two cases that NoteClockSix.lean leaves out, against two theorems of Westlund as printed.

isHamiltonDecomposableInto_of_not_westlund leaves out three steps a, b, c on n notes when,
for one of them, s, and the two others, r and t (as numbers, with common factors):

    h2:  gcd(s, n) = 2  and  gcd(r, t, n) = 1
    h4:  gcd(s, n) = d >= 4,  d does not divide 2 r,  d does not divide 2 t

The theorems, for a finite abelian group A, with <s> the subgroup of the multiples of s:

    2012  E. E. Westlund, Discrete Math. 312 (2012) 3228-3235, Main result p. 3229: A has even
          order, {r, t} generates A, <s> has index two, and the graph has six neighbours.
    2014  E. E. Westlund, Discrete Math. 331 (2014) 117-132, Theorem 3.4 (1) p. 119:
          {r, t, s} generates A, no step is 0, its own opposite, or the opposite of another; 2 r
          and 2 t are not
          in <s>; <s> has index at least four.

This script computes the subgroups by walking through their notes, not with common factors, and
compares each hypothesis with ours for every pair of steps on every note clock. Then it counts the
choices of three steps in each case. All choices are counted, also multiples of one another.

    python scripts/alspach_westlund.py 400
"""

import sys
from math import gcd


def subgroup(n, s):
    out, v = 1, s % n
    while v:
        out |= 1 << v
        v = (v + s) % n
    return out


def size_of_pair(n, r, t, span):
    """The number of notes r and t reach: those of r, times the first multiple of t in them."""
    k, v = 1, t
    while not span[r] >> v & 1:
        k, v = k + 1, (v + t) % n
    return span[r].bit_count() * k


def main():
    top, wrong = int(sys.argv[1]) if len(sys.argv) > 1 else 100, 0
    total = dict.fromkeys(("all", "one step all round", "2012", "2014", "both", "neither"), 0)
    for n in range(7, top + 1):
        # steps below half: none is 0 or its own opposite, no two are opposite
        steps = range(1, (n + 1) // 2)
        span = {s: subgroup(n, s) for s in steps}
        index = {s: n // span[s].bit_count() for s in steps}
        pair = dict.fromkeys(steps, 0)  # the t that generate everything with r
        far = dict.fromkeys(steps, 0)   # the s of index >= 4 with 2 r outside <s>
        off = dict.fromkeys(steps, 0)   # the r with 2 r outside <s>
        two = sum(1 << s for s in steps if index[s] == 2)
        round_ = sum(1 << s for s in steps if index[s] == 1)
        for s in steps:
            wrong += (gcd(s, n) == 2) != (n % 2 == 0 and index[s] == 2)
            wrong += (gcd(s, n) >= 4) != (index[s] >= 4)
            for r in steps:
                if r == s:
                    continue
                outside = not span[s] >> (2 * r % n) & 1
                wrong += (2 * r % gcd(s, n) != 0) != outside
                generate = size_of_pair(n, r, s, span) == n
                wrong += (gcd(gcd(r, s), n) == 1) != generate
                pair[r] |= generate << s
                off[s] |= outside << r
                far[r] |= (outside and index[s] >= 4) << s
        third = {}
        for a in steps:
            for b in range(a + 1, len(steps) + 1):
                g = gcd(gcd(a, b), n)
                if g not in third:
                    third[g] = sum(1 << c for c in steps if gcd(c, g) == 1)
                all_ = third[g] >> (b + 1) << (b + 1)
                w12 = (pair[b] if index[a] == 2 else 0) | (pair[a] if index[b] == 2 else 0) | (
                    two if pair[a] >> b & 1 else 0)
                w14 = (off[a] if index[a] >= 4 and off[a] >> b & 1 else 0) | (
                    off[b] if index[b] >= 4 and off[b] >> a & 1 else 0) | far[a] & far[b]
                w12, w14 = w12 & all_, w14 & all_
                dean = all_ if (round_ >> a | round_ >> b) & 1 else round_ & all_
                for k, m in zip(total, (all_, dean, w12, w14, w12 & w14, all_ & ~(w12 | w14))):
                    total[k] += m.bit_count()
    print(f"hypotheses that differ from ours: {wrong}")
    print(f"three steps that reach every note, 7 to {top} notes:",
          ", ".join(f"{k} {v}" for k, v in total.items()))


if __name__ == "__main__":
    main()
