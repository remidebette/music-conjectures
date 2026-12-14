# /// script
# requires-python = ">=3.11"
# ///
"""A vertex-transitive graph whose Hamiltonian paths are NOT all linked by backbites.

The graph is G_20 of P. Wu and Q. Peng, "Two-ended Pósa rotations can get stuck in cubic Cayley
graphs" (Zenodo, doi:10.5281/zenodo.24621623, 2026): the Cayley
graph of S3 x Z/20 with the three generators (a, 0), (b, 1), (b^-1, -1), a = a swap, b = a
3-cycle. It has 120 vertices, each with 3 neighbours, and its left translations take any vertex
to any other. Their paper traps a path that misses vertices; it says nothing of Hamiltonian
paths of G_20 itself. The path `STUCK` below visits all 120 vertices, and only 676 Hamiltonian
paths can be reached from it by backbites (moves at both ends, `scripts/backbite.py`): so the
conjecture of ours in `notes/problems/arxiv-2610.05068.md` (all Hamiltonian paths of a connected
vertex-transitive graph are linked) is false. Proved in Lean in `MusicConjectures/Paths/BackbiteStuck.lean`.

How it was found (our search, after the two-halves idea of their Lemma 4): cut the
graph into two bands of 10 layers; in one band, look for a path through its 60 vertices, from a
vertex of a border layer, whose other end never comes to a border layer whatever backbites are
made at that end. Such an end has all its neighbours inside its own band, so the two halves
never meet. 26 such paths form a closed set in each band, and 26 x 26 = 676.

Vertex number: 6 * layer + index of the permutation in `S3`.

The 676 paths split at the edge between vertices 118 and 0 (the 60th and 61st of `STUCK`): the
first 60 vertices cover layers 10 to 19 and the last 60 layers 0 to 9, and every reached path,
read in the right direction, is `x + reversed(y)` where `x` is one of 26 halves in the upper band
ending at 118 and `y` one of 26 halves in the lower band ending at 0. Each half starts at its free
end, whose three neighbours lie in the half itself, and its backbites at that end give halves of
the same list. `--lean` prints these lists for `MusicConjectures/Paths/BackbiteStuck.lean`, where the
kernel checks this closure.

Usage:
    uv run scripts/backbite_stuck.py      # checks everything said above, about 1 s
    uv run scripts/backbite_stuck.py --lean > MusicConjectures/Paths/BackbiteStuckData.lean
"""
import sys
from itertools import permutations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from backbite import backbites, normal  # noqa: E402

LAYERS = 20
S3 = list(permutations(range(3)))
INDEX = {p: i for i, p in enumerate(S3)}
SWAP, TURN = (1, 0, 2), (1, 2, 0)

STUCK = (
    100, 93, 84, 82, 79, 89, 87, 78, 76, 69, 60, 62, 67, 70, 63, 65, 68, 73, 83, 86, 91, 94, 96,
    105, 107, 97, 92, 90, 88, 81, 72, 74, 71, 61, 64, 66, 75, 77, 80, 85, 95, 98, 103, 106, 99,
    101, 104, 102, 111, 113, 116, 114, 112, 109, 119, 117, 108, 110, 115, 118, 0, 2, 7, 17, 15,
    22, 24, 33, 35, 38, 36, 34, 27, 18, 20, 25, 28, 21, 23, 26, 31, 41, 44, 49, 59, 57, 48, 50,
    55, 58, 51, 42, 40, 37, 47, 45, 52, 54, 56, 53, 43, 46, 39, 30, 32, 29, 19, 14, 12, 10, 3, 5,
    8, 6, 4, 1, 11, 9, 16, 13,
)


def times(p: tuple[int, ...], q: tuple[int, ...]) -> tuple[int, ...]:
    """The permutation "q, then p"."""
    return tuple(p[q[i]] for i in range(3))


def graph() -> list[list[int]]:
    """G_20: (g, h) joined to (g a, h) and to (g b, h + 1)."""
    adj: list[set[int]] = [set() for _ in range(6 * LAYERS)]
    for g in S3:
        for h in range(LAYERS):
            v = 6 * h + INDEX[g]
            for w in (6 * h + INDEX[times(g, SWAP)], 6 * ((h + 1) % LAYERS) + INDEX[times(g, TURN)]):
                adj[v].add(w)
                adj[w].add(v)
    return [sorted(x) for x in adj]


def translate(s: tuple[int, ...], t: int, v: int) -> int:
    """The left translation by (s, t): (g, h) to (s g, h + t)."""
    return 6 * ((v // 6 + t) % LAYERS) + INDEX[times(s, S3[v % 6])]


def is_hamiltonian_path(adj: list[list[int]], path: tuple[int, ...]) -> bool:
    return sorted(path) == list(range(len(adj))) and all(b in adj[a] for a, b in zip(path, path[1:]))


def reachable(adj: list[list[int]], path: tuple[int, ...], cap: int = 100_000) -> set[tuple[int, ...]]:
    seen = {normal(path)}
    todo = [normal(path)]
    while todo:
        for q in backbites(adj, todo.pop()):
            if q not in seen:
                seen.add(q)
                todo.append(q)
        assert len(seen) < cap, "more paths than expected"
    return seen


def main() -> None:
    adj = graph()
    assert all(len(x) == 3 for x in adj)
    # Left translations are symmetries and take vertex 0 to every vertex.
    images = set()
    for s in S3:
        for t in range(LAYERS):
            assert all(sorted(translate(s, t, w) for w in adj[v]) == adj[translate(s, t, v)] for v in range(len(adj)))
            images.add(translate(s, t, 0))
    assert len(images) == len(adj)
    assert is_hamiltonian_path(adj, STUCK)
    seen = reachable(adj, STUCK)
    ends = {v for p in seen for v in (p[0], p[-1])}
    print(f"G_20: {len(adj)} vertices, 3 neighbours each, vertex-transitive (left translations checked)")
    print(f"paths reached from STUCK by backbites: {len(seen)}; layers of their ends: {sorted({v // 6 for v in ends})}")
    assert len(seen) == 676
    moved = normal(tuple(translate(S3[0], 1, v) for v in STUCK))
    assert is_hamiltonian_path(adj, moved) and moved not in seen
    print("the same path moved up one layer is a Hamiltonian path that is not among them: not linked")


def halves(adj: list[list[int]]) -> tuple[list[tuple[int, ...]], list[tuple[int, ...]]]:
    """The two lists of halves, each read from its free end to the edge 118 - 0."""
    root_x, root_y = STUCK[59], STUCK[60]
    xs, ys = set(), set()
    for p in reachable(adj, STUCK):
        if p[59] != root_x:
            p = p[::-1]
        assert p[59] == root_x and p[60] == root_y
        xs.add(p[:60])
        ys.add(p[60:][::-1])
    assert len(xs) * len(ys) == 676
    for hs in (xs, ys):
        for h in hs:
            assert all(w in h for w in adj[h[0]])
    return sorted(xs), sorted(ys)


def lean() -> None:
    adj = graph()
    xs, ys = halves(adj)

    def row(xs: tuple[int, ...] | list[int]) -> str:
        return "[" + ", ".join(map(str, xs)) + "]"

    def rows(ls: list[tuple[int, ...]]) -> str:
        return "[\n    " + ",\n    ".join(row(x) for x in ls) + "]"

    print(f"""module

public import MusicConjectures.Paths.BackbiteCheck

/-!
# Data for the stuck Hamiltonian path of G_20 (generated)

Printed by `uv run scripts/backbite_stuck.py --lean` (do not edit by hand). Data, not trusted: the
kernel checks it (`MusicConjectures.BackbiteStuck`). Vertex `6 * layer + i`, `i` the index of the
permutation in the lexicographic list of the six permutations of three things.
-/

@[expose] public section

namespace MusicConjectures.BackbiteStuckData

set_option maxRecDepth 100000

/-- Neighbours of each vertex. -/
def adjT : List (List (Fin 120)) :=
  {rows([tuple(a) for a in adj])}

/-- The stuck Hamiltonian path. -/
def stuck : List (Fin 120) :=
  {row(STUCK)}

/-- The {len(xs)} halves in layers 10 to 19, from the free end to vertex {STUCK[59]}. -/
def halvesX : List (List (Fin 120)) :=
  {rows(xs)}

/-- The {len(ys)} halves in layers 0 to 9, from the free end to vertex {STUCK[60]}. -/
def halvesY : List (List (Fin 120)) :=
  {rows(ys)}

end MusicConjectures.BackbiteStuckData""")


if __name__ == "__main__":
    if sys.argv[1:] == ["--lean"]:
        lean()
    else:
        main()
