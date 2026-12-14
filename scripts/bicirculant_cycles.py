# /// script
# requires-python = ">=3.11"
# ///
"""Hamiltonian cycles of the triad graphs, bicirculants with no edge inside either half.

On a note clock of n notes, a triad graph has the n major triads (r, major) and the n minor triads
(r, minor); three moves with offsets c0, c1, c2 join (r, major) to (r + ci, minor). With offsets
0, 4, 9 on 12 notes the moves are P, L and R. Such a graph is a bicirculant (the rotation r -> r + 1
has two orbits, the majors and the minors) with no edge inside an orbit: a cyclic Haar graph. The
question of Left to Solve `arxiv-2504.16205` (see `notes/problems/arxiv-2504.16205.md`) asks
whether every connected bicirculant, but a few exceptions, has a Hamiltonian cycle.

For each note clock n from 3 to a bound (16 by default), the script lists the offset sets {0, a, b}
giving a simple connected graph, one per class under the maps x -> u x + v of the note clock (u a unit), which give
isomorphic graphs; for each it counts the Hamiltonian cycles (a cycle counted once, whatever its
start and direction) and says whether two offsets differ by a unit (the case proved in Lean,
`MusicConjectures/Paths/TriadCycles.lean`, `triad_isHamiltonian`). It then looks for the first note clock with
a connected triad graph where no two offsets differ by a unit.

Usage:
    python scripts/bicirculant_cycles.py          # note clocks 3 to 16
    python scripts/bicirculant_cycles.py 12       # note clocks 3 to 12

Plain search in Python; nothing here is proved.
"""

from __future__ import annotations

import sys
from math import gcd


def classes(n: int) -> list[tuple[int, int, int]]:
    """Offset sets {0, a, b}, distinct, generating the note clock, one per class under x -> u x + v."""
    units = [u for u in range(1, n) if gcd(u, n) == 1] or [0]
    seen: set[tuple[int, ...]] = set()
    out = []
    for a in range(1, n):
        for b in range(a + 1, n):
            if gcd(gcd(a, b), n) != 1:
                continue
            canon = min(tuple(sorted((u * x + v) % n for x in (0, a, b)))
                        for u in units for v in range(n))
            if canon not in seen:
                seen.add(canon)
                out.append(canon)  # type: ignore[arg-type]
    return out  # type: ignore[return-value]


def graph(n: int, offs: tuple[int, ...]) -> list[list[int]]:
    """Vertex r: the major triad on r; n + r: the minor triad on r."""
    adj: list[list[int]] = [[] for _ in range(2 * n)]
    for r in range(n):
        for c in offs:
            adj[r].append(n + (r + c) % n)
            adj[n + (r + c) % n].append(r)
    return adj


def count_cycles(adj: list[list[int]]) -> int:
    """Hamiltonian cycles through vertex 0, each counted once."""
    m = len(adj)
    full = (1 << m) - 1
    count = 0

    # Depth-first search; a cycle and its reverse are both found.
    def dfs(v: int, used: int) -> None:
        nonlocal count
        if used == full:
            if 0 in adj[v]:
                count += 1
            return
        for w in adj[v]:
            if not used >> w & 1:
                dfs(w, used | 1 << w)
    sys.setrecursionlimit(10000)
    dfs(0, 1)
    return count // 2


def find_cycle(adj: list[list[int]]) -> list[int] | None:
    """One Hamiltonian cycle through vertex 0 (depth-first, the neighbour with fewest free
    neighbours first), or None."""
    m = len(adj)
    sys.setrecursionlimit(10000)
    path = [0]
    used = [False] * m
    used[0] = True

    def dfs(v: int) -> bool:
        if len(path) == m:
            return 0 in adj[v]
        for w in sorted((w for w in adj[v] if not used[w]),
                        key=lambda w: sum(not used[x] for x in adj[w])):
            used[w] = True
            path.append(w)
            if dfs(w):
                return True
            path.pop()
            used[w] = False
        return False

    return path if dfs(0) else None


def unit_difference(n: int, offs: tuple[int, ...]) -> bool:
    return any(gcd((x - y) % n, n) == 1 for x in offs for y in offs if x != y)


def main() -> None:
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    print("| notes | offsets | Hamiltonian cycles | two offsets differ by a unit |")
    print("|---|---|---|---|")
    for n in range(3, top + 1):
        for offs in classes(n):
            c = count_cycles(graph(n, offs))
            print(f"| {n} | {', '.join(map(str, offs))} | {c} | "
                  f"{'yes' if unit_difference(n, offs) else 'no'} |", flush=True)
    first = next((n, offs) for n in range(3, 200) for offs in classes(n)
                 if not unit_difference(n, offs))
    print(f"\nFirst note clock with no unit difference: {first[0]} notes, offsets {first[1]}")
    cyc = find_cycle(graph(*first))
    print("A Hamiltonian cycle of it:", "none found" if cyc is None else
          " ".join(("M" if v < first[0] else "m") + str(v % first[0]) for v in cyc))


if __name__ == "__main__":
    main()
