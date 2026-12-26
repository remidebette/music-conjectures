"""The crossing property on the note and triad graphs (arxiv-2610.05068).

A Hamiltonian path w_1 ... w_n has a crossing when, for some i, w_1 is next to w_(i+1) and
w_n is next to w_i: its two ends are neighbours, or one backbite makes them so. A graph has
the crossing property when every Hamiltonian path has one (the hypothesis of the first of the
"Two stronger statements" in notes/problems/arxiv-2610.05068.md). This counts, for the three
music graphs of that note, the Hamiltonian paths (a path and its reverse counted once) and
those without a crossing. Enumeration, not proof.

Use:  python scripts/backbite_crossing.py    (a few seconds)
"""
import sys


def count(n, adj):
    """(Hamiltonian paths, those without a crossing), each path counted once."""
    total = bad = 0
    path = [0] * n
    used = [False] * n

    def dfs(length):
        nonlocal total, bad
        if length == n:
            if path[0] < path[-1]:
                total += 1
                if not any(path[i + 1] in adj[path[0]] and path[i] in adj[path[-1]]
                           for i in range(n - 1)):
                    bad += 1
            return
        for w in adj[path[length - 1]]:
            if not used[w]:
                used[w] = True
                path[length] = w
                dfs(length + 1)
                used[w] = False

    for v in range(n):
        used[v] = True
        path[0] = v
        dfs(1)
        used[v] = False
    return total, bad


def note_graph(n, steps):
    """Notes of a note clock of n notes, two notes joined when they differ by one of the steps."""
    return [{(i + d) % n for d in steps} | {(i - d) % n for d in steps} for i in range(n)]


def triad_graph():
    """The 24 major and minor triads of the 12-note clock joined by P, L and R:
    major r (vertex r) to the minor triads on r, r + 4 and r + 9 (vertices 12 + root)."""
    adj = [set() for _ in range(24)]
    for r in range(12):
        for m in (r, (r + 4) % 12, (r + 9) % 12):
            adj[r].add(12 + m)
            adj[12 + m].add(r)
    return adj


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    rows = [("12 notes by thirds (steps 3, 4)", 12, note_graph(12, [3, 4])),
            ("24 triads by P, L, R", 24, triad_graph()),
            ("12 notes on hexagonal pads (steps 3, 4, 7)", 12, note_graph(12, [3, 4, 7]))]
    for name, n, adj in rows:
        total, bad = count(n, adj)
        print(f"{name}: {total} Hamiltonian paths, {bad} without a crossing")
