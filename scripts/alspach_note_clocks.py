"""Eight neighbours on note clocks of 9 to 100 notes: writes the lists that the kernel checks.

`MusicConjectures/Paths/ClockSquares.lean` says what a list is. For each number of notes n and each
divisor d, the script goes through the steps d < x < y < z in the order of `todo`. Steps that a
unit brings to a smaller sum get this unit. The others get squares, found by
`alspach_note_clocks.c` (compiled beside this script's output) and checked again here with code
that shares nothing with the search.

Usage, from the root of the repository:
  python scripts/alspach_note_clocks.py SEARCH_PROGRAM (a full path)
"""
import collections
import itertools
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from math import gcd

FIRST, LAST, FILES = 9, 100, 10
FOLDER = "MusicConjectures/Paths/ClockLists"


def easy(n, t):
    d, x, y, z = (gcd(s, n) for s in t)
    return (gcd(gcd(d, x), gcd(y, z)) != 1 or gcd(d, x) == gcd(y, z) == 1
            or gcd(d, y) == gcd(x, z) == 1 or gcd(d, z) == gcd(x, y) == 1)


def todo(n, d):
    others = [x for x in range(d + 1, n) if 2 * x < n and gcd(x, n) >= d]
    return [t for t in ((d,) + r for r in itertools.combinations(others, 3)) if not easy(n, t)]


def low(n, x):
    return min(x % n, n - x % n)


def smaller(n, t):
    """The smallest unit that brings t to steps with a smaller sum, one of them d."""
    for u in range(2, n // 2 + 1):
        if gcd(u, n) == 1:
            s = [low(n, u * x) for x in t]
            if t[0] in s and sum(s) < sum(t):
                return u
    return None


def colours(n, t, squares):
    """The colour of each edge (v, i) from v to v + t[i], and whether each edge is changed once."""
    col = {(v, i): i for v in range(n) for i in range(4)}
    for v, i, j in squares:
        for e, old, new in (((v, i), i, j), (((v + t[j]) % n, i), i, j),
                            ((v, j), j, i), (((v + t[i]) % n, j), j, i)):
            if col[e] != old:
                return None
            col[e] = new
    return col


def walks(n, t, squares):
    """The four walks as lists of moves from 0, or None."""
    col = colours(n, t, squares)
    result = []
    for c in range(4):
        v, last, moves, seen = 0, None, [], set()
        while v not in seen:
            seen.add(v)
            for k in range(8):
                w = (v + t[k % 4] * (1 if k < 4 else -1)) % n
                e = (v if k < 4 else w, k % 4)
                if col[e] == c and e != last:
                    break
            else:
                return None
            moves.append(k)
            v, last = w, e
        if v != 0 or len(seen) != n:
            return None
        result.append(moves)
    return result


def search(program, cases):
    """The squares for each case (n, t). A case that resists is tried from many random starts."""
    found, size, jobs = {}, len(cases), os.cpu_count() or 1

    def run(part, tries):
        lines = "".join("%d %d %d %d %d %d\n" % ((i, cases[i % size][0]) + cases[i % size][1])
                        for i in part)
        return subprocess.run([program, str(tries)], input=lines, capture_output=True, text=True,
                              check=True).stdout
    start = 0
    for tries in [1500] + 30 * [60000]:
        left = [i for i in range(size) if i not in found]
        if tries > 1500:
            copies = max(1, jobs // max(1, len(left)))
            left = [i + size * (start + k) for i in left for k in range(copies)]
            start += copies
        with ThreadPoolExecutor(jobs) as pool:
            for out in pool.map(lambda p: run(p, tries), [left[k::jobs] for k in range(jobs)]):
                for line in out.splitlines():
                    i, m, *q = map(int, line.split())
                    i %= size
                    if m >= 0 and (i not in found or m < len(found[i])):
                        found[i] = [tuple(q[k:k + 3]) for k in range(0, 3 * m, 3)]
        print(tries, "tries:", size - len(found), "left", flush=True)
        if len(found) == size:
            break
    return found


def main():
    todos = {(n, d): todo(n, d) for n in range(FIRST, LAST + 1)
             for d in range(2, (n + 1) // 2) if n % d == 0}
    cases, numbers = [], {}
    for (n, d), ts in todos.items():
        for t in ts:
            u = smaller(n, t)
            if u is None:
                cases.append((n, t))
            else:
                numbers[n, t] = 2 * u
    found = search(sys.argv[1], cases)
    for i, (n, t) in enumerate(cases):
        w = walks(n, t, found[i])
        assert w is not None and len(found[i]) < 64
        h = 0
        for v, a, b in reversed(found[i]):
            h = h * 2048 + 16 * v + 4 * a + b
        for m in reversed(w):
            h = h * 8 + m[0]
        numbers[n, t] = 2 * (h * 64 + len(found[i])) + 1
    print(len(cases), "with squares,", len(numbers) - len(cases), "with a unit,",
          sum(map(len, found.values())), "squares")
    cost = collections.Counter()
    for n, _ in cases:
        cost[n] += n
    total, files, spent = sum(cost.values()), [[]], 0
    for n in range(FIRST, LAST + 1):
        if spent + cost[n] / 2 > total * len(files) / FILES:
            files.append([])
        files[-1].append(n)
        spent += cost[n]
    os.makedirs(FOLDER, exist_ok=True)
    for ns in files:
        name = "%d" % ns[0] if len(ns) == 1 else "%dTo%d" % (ns[0], ns[-1])
        with open("%s/Notes%s.lean" % (FOLDER, name), "w", encoding="utf-8", newline="\n") as f:
            f.write(HEAD % name.replace("To", " to "))
            for n in ns:
                write(f, n, {d: [numbers[n, t] for t in ts] for (m, d), ts in todos.items()
                             if m == n})
            f.write("\nend ClockSquares\n")


HEAD = """module

public import MusicConjectures.Paths.ClockSquares

/-!
# Lists of squares for note clocks of %s notes

Written by `scripts/alspach_note_clocks.py`; do not edit by hand. The kernel checks each list
(`ClockSquares.lean`).
-/

public section

namespace ClockSquares
"""


def write(f, n, lists):
    for d, hs in lists.items():
        parts = [hs[k:k + 100] for k in range(0, len(hs), 100)]
        names = []
        for k, part in enumerate(parts):
            names.append("l%d_%d_%d" % (n, d, k))
            f.write("\nprivate def %s : List ℕ := [" % names[-1])
            line = ""
            for i, h in enumerate(part):
                word = ("%d" % h if h < 1000 else "0x%x" % h) + ("," if i + 1 < len(part) else "]")
                if len(line) + len(word) + 1 > 98:
                    f.write("\n  " + line)
                    line = word
                else:
                    line = (line + " " + word).strip()
            f.write("\n  " + line + "\n")
        f.write("\nprivate theorem c%d_%d : Checked %d %d :=\n  ⟨%s, by decide +kernel⟩\n"
                % (n, d, n, d, " ++ ".join(names) or "[]"))
    ds = list(lists)
    proof = "all_nil"
    for d in reversed(ds):
        proof = "(all_cons c%d_%d %s)" % (n, d, proof)
    f.write("\ntheorem settled%d : Settled %d :=\n  settled_of (L := %s) (by decide +kernel)\n    %s\n"
            % (n, n, ds, proof))


if __name__ == "__main__":
    main()
