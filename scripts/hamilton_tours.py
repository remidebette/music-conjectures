# /// script
# requires-python = ">=3.11"
# ///
"""Splitting a note graph into closed tours that each visit every note once.

A **Hamiltonian decomposition** of a graph where every vertex has 2k neighbours is a way to share
out its edges among k Hamiltonian cycles, each edge in exactly one. B. Alspach's conjecture (Research problem 59,
Discrete Math. 50 (1984) p. 115): every connected Cayley graph of a finite abelian group with 2k neighbours has
one. Known for 4 neighbours (J.-C. Bermond, O. Favaron and M. Maheo, J. Combin. Theory Ser. B 46
(1989) 142-153); open in general for 6. See
`notes/problems/alspach-hamilton-decomposition-abelian-cayley.md`.

Here: the note graphs of `scripts/backbite.py` (the n notes of a note clock, two notes joined when
they differ by one of the steps). Steps 3, 4 and 5 on 12 notes are the hexagonal pads: 6
neighbours, 36 edges, so three tours of 12 edges. Enumeration, not proof.

Usage:
    uv run scripts/hamilton_tours.py              # 12 notes, steps 3 4 5
    uv run scripts/hamilton_tours.py 12 3 4       # another note graph: note clock, then steps
"""
import sys
from collections import Counter

sys.stdout.reconfigure(encoding="utf-8")


def note_graph(n: int, steps: list[int]) -> dict[int, list[int]]:
    return {v: sorted({(v + s) % n for s in steps} | {(v - s) % n for s in steps}) for v in range(n)}


def hamiltonian_cycles(adj: dict[int, list[int]]) -> list[tuple[int, ...]]:
    """Each cycle once: from vertex 0, in the direction whose second vertex is the smaller."""
    n = len(adj)
    found: list[tuple[int, ...]] = []

    def extend(path: list[int], seen: set[int]) -> None:
        if len(path) == n:
            if path[0] in adj[path[-1]] and path[1] < path[-1]:
                found.append(tuple(path))
            return
        for w in adj[path[-1]]:
            if w not in seen:
                seen.add(w)
                path.append(w)
                extend(path, seen)
                path.pop()
                seen.discard(w)

    extend([0], {0})
    return found


def decompositions(adj: dict[int, list[int]], cycles: list[tuple[int, ...]]) -> set[tuple[int, ...]]:
    """The sets of cycles that use every edge once (2, 4 or 6 neighbours)."""
    n = len(adj)
    edge = {(v, w): i for i, (v, w) in enumerate((v, w) for v in adj for w in adj[v] if v < w)}
    full = (1 << len(edge)) - 1
    masks = []
    for c in cycles:
        m = 0
        for i in range(n):
            a, b = c[i], c[(i + 1) % n]
            m |= 1 << edge[(min(a, b), max(a, b))]
        masks.append(m)
    index = {m: i for i, m in enumerate(masks)}
    k = len(adj[0]) // 2
    out: set[tuple[int, ...]] = set()
    if k == 1:
        return {(i,) for i, m in enumerate(masks) if m == full}
    for i, a in enumerate(masks):
        if k == 2:
            if full ^ a in index:
                out.add(tuple(sorted((i, index[full ^ a]))))
            continue
        for j in range(i + 1, len(masks)):
            b = masks[j]
            if not a & b and full ^ a ^ b in index:
                out.add(tuple(sorted((i, j, index[full ^ a ^ b]))))
    return out


def step_sizes(n: int, c: tuple[int, ...]) -> list[int]:
    return [min((c[(i + 1) % n] - c[i]) % n, (c[i] - c[(i + 1) % n]) % n) for i in range(n)]


def main() -> None:
    args = [int(a) for a in sys.argv[1:]] or [12, 3, 4, 5]
    n, steps = args[0], args[1:]
    adj = note_graph(n, steps)
    assert len(adj[0]) in (2, 4, 6), "written for 2, 4 or 6 neighbours"
    cycles = hamiltonian_cycles(adj)
    dec = decompositions(adj, cycles)
    print(f"{n} notes, steps {steps}: {len(adj[0])} neighbours, {len(cycles)} Hamiltonian cycles, "
          f"{len(dec)} ways to split the edges into {len(adj[0]) // 2} of them")
    one_step = [d for d in dec if any(len(set(step_sizes(n, cycles[k]))) == 1 for k in d)]
    print(f"  with one tour made of a single step: {len(one_step)}")
    for k in min(one_step or dec):
        print("   ", " ".join(map(str, cycles[k])), "  steps", Counter(step_sizes(n, cycles[k])).most_common())


if __name__ == "__main__":
    main()
