"""Test graphs past 10 vertices for scripts/backbite_strong.cpp (arxiv-2610.05068).

Prints graph6 lines (see notes/problems/arxiv-2610.05068.md, "Past 10 vertices"):

  symmetric N    the connected note graphs of a note clock of N notes (circulants, every set of
                 steps) and, for even N, the Cayley graphs of the dihedral group of order N
                 by reflections and rotations, of degree under N/2
  closure N K S  K random graphs on N vertices with a complete Bondy-Chvatal closure and as
                 few edges as that allows: from the complete graph, edges are taken away in a
                 random order (seed S), an edge being put back when the closure without it
                 is no longer complete or a degree falls under 2

Use:  python scripts/backbite_strong_samples.py symmetric 12 | out/backbite_strong
      python scripts/backbite_strong_samples.py closure 13 30000 11 | out/backbite_strong
"""
import itertools
import math
import random
import sys


def graph6(n, adj):
    bits = [1 if i in adj[j] else 0 for j in range(1, n) for i in range(j)]
    bits += [0] * (-len(bits) % 6)
    return chr(63 + n) + "".join(
        chr(63 + int("".join(map(str, bits[k:k + 6])), 2)) for k in range(0, len(bits), 6))


def closure_complete(n, adj):
    a = [set(s) for s in adj]
    changed = True
    while changed:
        changed = False
        for i in range(n):
            for j in range(i + 1, n):
                if j not in a[i] and len(a[i]) + len(a[j]) >= n:
                    a[i].add(j)
                    a[j].add(i)
                    changed = True
    return all(len(s) == n - 1 for s in a)


def symmetric(n):
    for k in range(1, n // 2 + 1):
        for steps in itertools.combinations(range(1, n // 2 + 1), k):
            adj = [set() for _ in range(n)]
            for i in range(n):
                for d in steps:
                    adj[i].add((i + d) % n)
                    adj[(i + d) % n].add(i)
            if 2 * len(adj[0]) < n and math.gcd(n, *steps) == 1:
                yield adj
    if n % 2:
        return
    m = n // 2  # vertices x (rotations) and m + x (reflections), x mod m
    for ka in range(m // 2 + 1):
        for rot in itertools.combinations(range(1, m // 2 + 1), ka):
            for kb in range(1, m + 1):
                for refl in itertools.combinations(range(m), kb):
                    if 0 not in refl:
                        continue
                    adj = [set() for _ in range(n)]
                    for x in range(m):
                        for a in rot:
                            for e in (0, m):
                                adj[e + x].add(e + (x + a) % m)
                                adj[e + (x + a) % m].add(e + x)
                        for b in refl:
                            adj[x].add(m + (b - x) % m)
                            adj[m + (b - x) % m].add(x)
                    if 2 * len(adj[0]) < n:
                        yield adj


def closure_minimal(n, count, seed):
    random.seed(seed)
    seen = set()
    for _ in range(count):
        adj = [set(range(n)) - {i} for i in range(n)]
        edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
        random.shuffle(edges)
        for i, j in edges:
            adj[i].discard(j)
            adj[j].discard(i)
            if min(len(adj[i]), len(adj[j])) < 2 or not closure_complete(n, adj):
                adj[i].add(j)
                adj[j].add(i)
        code = graph6(n, adj)
        if code not in seen:
            seen.add(code)
            yield adj


if __name__ == "__main__":
    if sys.argv[1] == "symmetric":
        size = int(sys.argv[2])
        graphs = symmetric(size)
    else:
        size = int(sys.argv[2])
        graphs = closure_minimal(size, int(sys.argv[3]), int(sys.argv[4]))
    for g in graphs:
        print(graph6(size, g))
