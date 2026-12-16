"""Write the Lean theorem `tetradNerveConverse_<n>` for numbers of degrees given as arguments.

    python scripts/tetrad_counts.py 45 46

The theorem applies `tetradNerveConverse_of_counts`
(MusicConjectures/Chords/TetradCounts.lean). This script finds its two lists: one chord in each
affine class that has a period, and one in each class with no period that the numbers of walks of at
most 4 steps between two notes do not settle. It also finds the least number of steps for which
`walkKey` tells the second list apart. Nothing here is trusted: Lean checks all of it.
"""
import sys
from itertools import combinations
from math import gcd

ONES = ("one two three four five six seven eight nine ten eleven twelve thirteen fourteen fifteen "
        "sixteen seventeen eighteen nineteen").split()
TENS = "twenty thirty forty fifty sixty seventy eighty ninety".split()


def name(n):
    if n < 20:
        return ONES[n - 1]
    return TENS[n // 10 - 2] + (ONES[n % 10 - 1].capitalize() if n % 10 else "")


def classes(n):
    """The first chord, in alphabetical order, of each affine class of four-note chords."""
    units = [u for u in range(1, n) if gcd(u, n) == 1]
    seen, out = set(), []
    for t in combinations(range(1, n), 3):
        chord = (0,) + t
        if chord not in seen:
            out.append(chord)
            for u in units:
                for a in chord:
                    seen.add(tuple(sorted(u * (x - a) % n for x in chord)))
    return out


def walks(chord, n, steps):
    """walks[m - 1][d]: the number of walks of m steps over the interval d."""
    share = [0] * n
    for a in chord:
        for b in chord:
            share[(a - b) % n] += 1
    row, out = [1] + [0] * (n - 1), []
    for _ in range(steps):
        row = [sum(row[i] * share[(d - i) % n] for i in range(n)) for d in range(n)]
        out.append(row)
    return out


def has_period(chord, n):
    return any({(x + d) % n for x in chord} == set(chord) for d in range(1, n))


def no_swap(chord, n):
    """No exchange of two notes keeps the numbers of walks of at most 4 steps."""
    w = walks(chord, n, 4)

    def same(d, e):
        return all(row[d % n] == row[e % n] for row in w)
    for a, b in combinations(chord, 2):
        if all(same(c - a, c - b) for c in chord if c not in (a, b)):
            return False
    return True


def walk_key(chord, n, steps):
    out = []
    for row in walks(chord, n, steps):
        size = {}
        for d, v in enumerate(row):
            size[v] = gcd(size.get(v, n), d)
        out.append((row[0], sum(v * size[v] for v in row)))
    return tuple(out)


def wrap(items):
    lines, cur = [], "    ["
    for i, x in enumerate(items):
        t = x + (", " if i < len(items) - 1 else "")
        if len(cur) + len(t) > 96:
            lines.append(cur.rstrip())
            cur = " " * 6 + t
        else:
            cur += t
    return "\n".join(lines + [cur]) + "]"


def theorem(n):
    all_classes = classes(n)
    period = [c for c in all_classes if has_period(c, n)]
    left = [c for c in all_classes if not has_period(c, n) and not no_swap(c, n)]
    steps = next(k for k in range(1, 13) if len({walk_key(c, n, k) for c in left}) == len(left))
    divisors = [d for d in range(1, n) if n % d == 0 and 2 * d != n]
    units = [u for u in range(1, n) if gcd(u, n) == 1]

    def chords(cs):
        return wrap(["{" + ", ".join(map(str, c)) + "}" for c in cs])
    return f"""set_option maxHeartbeats 4000000 in
/-- **On {n} degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_{name(n)} : TetradNerveConverse {n} :=
  tetradNerveConverse_of_counts (by norm_num) (2 ^ 17) 4 (by norm_num)
    (2 ^ {4 * steps + 1}) {steps} (by norm_num)
{wrap(list(map(str, divisors)))} {n // 2 if n % 2 == 0 else 0} (by decide +kernel)
{wrap(list(map(str, units)))}
    (by decide +kernel)
{chords(period)}
{chords(left)}
    (by decide +kernel) (settled_of_forall_period _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)
"""


if __name__ == "__main__":
    print("\n".join(theorem(int(n)) for n in sys.argv[1:]))
