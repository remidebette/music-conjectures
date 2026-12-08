# /// script
# requires-python = ">=3.11"
# ///
"""Hamiltonian paths of the note and triad graphs, and the groups backbite moves make of them.

A **Hamiltonian path** of a graph visits every vertex once. A **backbite** adds an edge of the
graph from an end u of the path to a vertex v of it and removes one edge of the path at v, so
that the result is a Hamiltonian path again: the start of the path up to v is kept and what
followed v is walked backwards. The question (A. Kazazi, "Connectivity of the reconfiguration
graph of Hamiltonian paths", arXiv:2610.05068, 2026; abstract read, the paper not):
are all the Hamiltonian paths of a graph linked by backbites? See
`notes/problems/arxiv-2610.05068.md`.

The graphs here are the folded graphs of `notes/problems/mo-92966.md`:

- `notes`: the n notes of a note clock, two notes joined when they differ by one of the steps
  (the circulant graph of the steps). Steps 3 and 4 on 12 notes: the square-pad Tonnetz; steps
  3, 4 and 7: the hexagonal pads (each note has 6 neighbours).
- `triads`: the 2n major and minor triads of a note clock of n notes with a given major third and
  fifth, two triads joined when they share two notes (the moves P, L and R; on 12 notes the
  "chicken-wire torus" of Douthett and Steinbach, J. Music Theory 42 (1998), recalled, not
  reread).

A path is counted once, whatever the end it is read from.

Usage:
    uv run scripts/backbite.py                      # the table of the note
    uv run scripts/backbite.py notes 12 3 4 7       # one note graph: note clock, then steps
    uv run scripts/backbite.py triads 12 4 7        # one triad graph: note clock, third, fifth
    uv run scripts/backbite.py --survey 14          # every two-step note graph up to 14 notes
    uv run scripts/backbite.py --cycles             # Hamiltonian cycles, and how far paths are from one
    uv run scripts/backbite.py --check              # the two checks below

Checks (`--check`): the complete graph on 7 vertices has 7!/2 = 2520 paths; and on small graphs
the moves found by reversing a tail are compared with the moves found from the definition (add
an edge at an end, try each removal, keep the results that are Hamiltonian paths).

`--cycles`: a path whose two ends are neighbours is a Hamiltonian cycle with one edge left out,
and backbites at the far end turn it round the cycle. Printed for the 24 triads and the 12 notes
on square pads: the number of Hamiltonian cycles, and how many paths are 0, 1, 2, ... backbites
away from such a closed path. The 62 cycles of the 24 triads agree with the count we know second
hand (Boland and Hughston, as reported by our bibliography search; not read).

Limits: plain enumeration, in Python; larger graphs go through `scripts/backbite_count.cpp`
(the same count, checked against this one on four graphs). Nothing here is proved.
"""

from __future__ import annotations

import argparse
import sys
from collections import Counter
from math import gcd

Graph = list[list[int]]
Path = tuple[int, ...]


def note_graph(n: int, steps: list[int]) -> Graph:
    """The circulant graph: note v joined to v + s and v - s for each step s."""
    return [sorted({(v + s) % n for s in steps} | {(v - s) % n for s in steps} - {v}) for v in range(n)]


def triad_graph(n: int, third: int, fifth: int) -> Graph:
    """Vertex r: the major triad on r; vertex n + r: the minor triad on r. P keeps the root,
    L sends major r to minor r + third, R sends major r to minor r - (fifth - third)."""
    adj: Graph = [[] for _ in range(2 * n)]
    for r in range(n):
        for minor in (r, (r + third) % n, (r - (fifth - third)) % n):
            adj[r].append(n + minor)
            adj[n + minor].append(r)
    return adj


def normal(path: Path) -> Path:
    return min(path, path[::-1])


def hamiltonian_paths(adj: Graph) -> set[Path]:
    n = len(adj)
    found: set[Path] = set()
    path: list[int] = []

    def extend(used: int) -> None:
        if len(path) == n:
            found.add(normal(tuple(path)))
            return
        for w in adj[path[-1]]:
            if not used >> w & 1:
                path.append(w)
                extend(used | 1 << w)
                path.pop()

    for start in range(n):
        path.append(start)
        extend(1 << start)
        path.pop()
    return found


def backbites(adj: Graph, path: Path) -> set[Path]:
    """The paths one backbite away: at each end u, for each neighbour v of u that is not next
    to u on the path, keep the path up to v and reverse what follows."""
    out: set[Path] = set()
    for q in (path, path[::-1]):
        for v in adj[q[-1]]:
            i = q.index(v)
            if i < len(q) - 2:
                out.add(normal(q[: i + 1] + q[:i:-1]))
    return out


def backbites_by_definition(adj: Graph, path: Path) -> set[Path]:
    """The same from the definition: add an edge at an end, remove a path edge at its other
    vertex, keep what is a Hamiltonian path."""
    n = len(path)
    edges = {frozenset(e) for e in zip(path, path[1:])}
    out: set[Path] = set()
    for u in (path[0], path[-1]):
        for v in adj[u]:
            new = frozenset((u, v))
            if new in edges:
                continue
            for old in [e for e in edges if v in e]:
                kept = (edges - {old}) | {new}
                nbrs: dict[int, list[int]] = {x: [] for x in path}
                for e in kept:
                    a, b = tuple(e)
                    nbrs[a].append(b)
                    nbrs[b].append(a)
                ends = [x for x in path if len(nbrs[x]) == 1]
                if len(ends) != 2 or any(len(nbrs[x]) > 2 for x in path):
                    continue
                walk = [ends[0]]
                while len(walk) < n:
                    nxt = [y for y in nbrs[walk[-1]] if len(walk) < 2 or y != walk[-2]]
                    if not nxt:
                        break
                    walk.append(nxt[0])
                if len(walk) == n and len(set(walk)) == n:
                    out.add(normal(tuple(walk)))
    return out


def groups(adj: Graph, paths: set[Path]) -> list[int]:
    """Sizes of the groups of paths linked by backbites, largest first."""
    index = {p: i for i, p in enumerate(paths)}
    parent = list(range(len(index)))

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for p in paths:
        for r in backbites(adj, p):
            a, b = find(index[p]), find(index[r])
            if a != b:
                parent[a] = b
    return sorted(Counter(find(i) for i in range(len(parent))).values(), reverse=True)


def report(name: str, adj: Graph) -> list[int]:
    paths = hamiltonian_paths(adj)
    sizes = groups(adj, paths)
    degree = sorted({len(a) for a in adj})
    print(f"{name}: {len(adj)} vertices, neighbours {degree}, {len(paths)} paths, "
          f"{len(sizes)} group(s){'' if len(sizes) <= 1 else ' ' + str(sizes[:6])}", flush=True)
    return sizes


def table() -> None:
    report("notes 12, steps 3 4 (square pads)", note_graph(12, [3, 4]))
    report("notes 12, steps 3 4 7 (hexagonal pads)", note_graph(12, [3, 4, 7]))
    report("notes 12, steps 1 2", note_graph(12, [1, 2]))
    report("triads of 12 notes (P, L, R)", triad_graph(12, 4, 7))
    for n, third, fifth in [(7, 2, 4), (8, 3, 5), (9, 3, 5), (10, 3, 6), (15, 5, 9), (16, 5, 9),
                            (17, 5, 10), (19, 6, 11)]:
        report(f"triads of {n} notes, third {third}, fifth {fifth}", triad_graph(n, third, fifth))


def survey(top: int) -> None:
    tested = split = 0
    for n in range(5, top + 1):
        for a in range(1, n // 2 + 1):
            for b in range(a + 1, n // 2 + 1):
                if gcd(gcd(a, b), n) != 1:
                    continue
                adj = note_graph(n, [a, b])
                sizes = groups(adj, hamiltonian_paths(adj))
                tested += 1
                if len(sizes) != 1:
                    split += 1
                    print(f"notes {n}, steps {a} {b}: {sum(sizes)} paths in {len(sizes)} groups {sizes[:6]}")
    print(f"two-step note graphs with 5 to {top} notes: {tested} tested, {split} not in one group")


def cycles() -> None:
    from collections import deque

    for name, adj in (("triads of 12 notes (P, L, R)", triad_graph(12, 4, 7)),
                      ("notes 12, steps 3 4 (square pads)", note_graph(12, [3, 4]))):
        paths = hamiltonian_paths(adj)
        closed = [p for p in paths if p[0] in adj[p[-1]]]
        found = set()
        for p in closed:
            i = p.index(0)
            r = p[i:] + p[:i]
            found.add(min(r, (r[0],) + r[:0:-1]))
        dist = {p: 0 for p in closed}
        todo = deque(closed)
        while todo:
            p = todo.popleft()
            for r in backbites(adj, p):
                if r not in dist:
                    dist[r] = dist[p] + 1
                    todo.append(r)
        spread = sorted(Counter(dist.values()).items())
        print(f"{name}: {len(found)} Hamiltonian cycles, {len(closed)} closed paths of {len(paths)}; "
              f"paths by backbites to a closed one: {spread}")


def check() -> None:
    k7 = note_graph(7, [1, 2, 3])
    assert len(hamiltonian_paths(k7)) == 2520
    for adj in (note_graph(8, [1, 3]), note_graph(9, [2, 3]), note_graph(10, [3, 4]), triad_graph(7, 2, 4),
                triad_graph(12, 4, 7)):
        for p in hamiltonian_paths(adj):
            assert backbites(adj, p) == backbites_by_definition(adj, p), p
    print("checks pass: 2520 paths on 7 points all joined; both ways of listing backbites agree")


def main() -> None:
    sys.stdout.reconfigure(encoding="utf-8")  # type: ignore[union-attr]
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("graph", nargs="?", choices=["notes", "triads"])
    parser.add_argument("numbers", nargs="*", type=int)
    parser.add_argument("--survey", type=int, metavar="N")
    parser.add_argument("--cycles", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        check()
    elif args.cycles:
        cycles()
    elif args.survey:
        survey(args.survey)
    elif args.graph == "notes":
        report(f"notes {args.numbers[0]}, steps {' '.join(map(str, args.numbers[1:]))}",
               note_graph(args.numbers[0], args.numbers[1:]))
    elif args.graph == "triads":
        n, third, fifth = args.numbers
        report(f"triads of {n} notes, third {third}, fifth {fifth}", triad_graph(n, third, fifth))
    else:
        table()


if __name__ == "__main__":
    main()
