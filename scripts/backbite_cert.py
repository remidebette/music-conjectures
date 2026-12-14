# /// script
# requires-python = ">=3.11"
# ///
"""Print a certificate that all Hamiltonian paths of a graph are linked by backbites, for Lean.

The kernel checks it in `MusicConjectures/Paths/BackbiteCheck.lean` (`linked_of_cert`); this script only
saves the kernel the search, so nothing it prints is trusted. The move and its conventions are
those of A. Kazazi, arXiv:2610.05068 (p. 1, Observation 2.1 p. 3, as reported by our bibliography search): on the path w1 ... wn, if w1 is next to wk (k >= 3), the path becomes
w(k-1) ... w1 wk ... wn. A path and its reverse are one path. See
`notes/problems/arxiv-2610.05068.md`.

The certificate, for a graph on the vertices 0 .. N-1 with a list `syms` of symmetries (here the
24 transpositions and inversions):

- `paths`: every Hamiltonian path whose last vertex is 0, in the order the Lean enumerator
  `lev` lists them (the path is grown at its head, from the neighbours in the order of `adj`); the
  kernel checks that `lev` gives exactly this list, and `lev` is proved to list them all;
- for each path but the root, a backbite (`rev`: done at the last vertex, `j`: the position of the
  vertex the end is joined to, counted from 0) that leads to the image by a symmetry `s` of a path
  `par` of smaller depth (or to its reverse);
- for each symmetry s, a chain of backbites from the image of the root by s back to the root;
- for each symmetry, its inverse; for each vertex, a symmetry that sends it to 0.

Every Hamiltonian path is moved to `paths` by a symmetry, so with the chains all are linked to the
root. The depth is a breadth-first search on `paths`, where two paths are joined when a backbite
leads from one to an image of the other.

Usage (each prints a Lean data module to standard output):
    python scripts/backbite_cert.py triads > MusicConjectures/Paths/BackbiteTriadsData.lean
    python scripts/backbite_cert.py notes > MusicConjectures/Paths/BackbiteNotesData.lean
    python scripts/backbite_cert.py hex > MusicConjectures/Paths/BackbiteHexData.lean
"""

from __future__ import annotations

import sys
from collections import deque

Path = tuple[int, ...]


def triad_graph() -> list[list[int]]:
    """Vertex r < 12: the major triad on r; 12 + r: the minor triad on r. Major r is joined to
    minor r (P), minor r + 4 (L) and minor r + 9 (R)."""
    adj: list[list[int]] = [[] for _ in range(24)]
    for r in range(12):
        for m in (r, (r + 4) % 12, (r + 9) % 12):
            adj[r].append(12 + m)
            adj[12 + m].append(r)
    return [sorted(a) for a in adj]


def triad_syms() -> list[list[int]]:
    """s < 12: transposition by s. 12 + t: the inversion x -> t - x of the notes, which sends the
    major triad on r to the minor triad on t - r - 7 and the minor triad on r to the major one on
    t - r - 7."""
    out = [[(v // 12) * 12 + (v % 12 + s) % 12 for v in range(24)] for s in range(12)]
    for t in range(12):
        out.append([(1 - v // 12) * 12 + (t - v % 12 - 7) % 12 for v in range(24)])
    return out


def note_graph(steps: list[int]) -> list[list[int]]:
    return [sorted({(v + s) % 12 for s in steps} | {(v - s) % 12 for s in steps}) for v in range(12)]


def note_syms() -> list[list[int]]:
    return [[(v + s) % 12 for v in range(12)] for s in range(12)] + \
        [[(t - v) % 12 for v in range(12)] for t in range(12)]


def enumerate_paths(adj: list[list[int]]) -> list[Path]:
    """The Lean enumerator `lev adj 0 (N - 1)`: paths grown at the head from [0]."""
    lev: list[Path] = [(0,)]
    for _ in range(len(adj) - 1):
        lev = [(w,) + p for p in lev for w in adj[p[0]] if w not in p]
    return lev


def moves(adj: list[list[int]], p: Path):
    """(rev, j, result) for every backbite of p, as `stepB` computes it."""
    n = len(p)
    for rev in (False, True):
        q = p[::-1] if rev else p
        for j in range(2, n):
            if q[j] in adj[q[0]]:
                yield rev, j, q[:j][::-1] + q[j:]


def main() -> None:
    kind = sys.argv[1]
    if kind == "triads":
        adj, syms, name, n = triad_graph(), triad_syms(), "Triads", 24
        what = "the 24 major and minor triads under P, L, R"
    elif kind == "notes":
        adj, syms, name, n = note_graph([3, 4]), note_syms(), "Notes", 12
        what = "the 12 notes, steps 3 and 4 (square pads)"
    elif kind == "hex":
        adj, syms, name, n = note_graph([3, 4, 7]), note_syms(), "Hex", 12
        what = "the 12 notes, steps 3, 4 and 7 (hexagonal pads)"
    else:
        raise SystemExit("triads, notes or hex")
    for s in syms:
        assert sorted(s) == list(range(n))
        assert all(sorted(s[w] for w in adj[v]) == adj[s[v]] for v in range(n))
    inv = [next(t for t in range(len(syms)) if all(syms[t][syms[s][v]] == v for v in range(n)))
           for s in range(len(syms))]
    to_zero = [next(s for s in range(len(syms)) if syms[s][v] == 0) for v in range(n)]

    paths = enumerate_paths(adj)
    index = {p: i for i, p in enumerate(paths)}

    def reps(q: Path) -> list[tuple[int, int]]:
        """(index in paths, symmetry s) with q or its reverse equal to s applied to that path."""
        out = []
        for q0 in (q, q[::-1]):
            s0 = to_zero[q0[-1]]
            u = tuple(syms[s0][v] for v in q0)
            out.append((index[u], inv[s0]))
        return out

    root = 0
    depth = {root: 0}
    todo = deque([root])
    while todo:
        i = todo.popleft()
        for _, _, q in moves(adj, paths[i]):
            for k, _ in reps(q):
                if k not in depth:
                    depth[k] = depth[i] + 1
                    todo.append(k)
    assert len(depth) == len(paths), "not one group"
    steps = []
    for i, p in enumerate(paths):
        if i == root:
            steps.append((False, 0, 0, 0, 0))
            continue
        found = None
        for rev, j, q in moves(adj, p):
            for k, s in reps(q):
                if depth[k] == depth[i] - 1:
                    found = (rev, j, s, k, depth[i])
                    break
            if found:
                break
        assert found
        steps.append(found)

    # Chains from the image of the root by each symmetry back to the root, on oriented lists.
    def canon(p: Path) -> Path:
        return min(p, p[::-1])

    target = canon(paths[root])
    prev: dict[Path, tuple[Path, bool, int] | None] = {target: None}
    todo2 = deque([target])
    while todo2:
        c = todo2.popleft()
        for _, _, q in moves(adj, c):
            cq = canon(q)
            if cq not in prev:
                prev[cq] = (c, False, 0)
                todo2.append(cq)
    chains = []
    for s in range(len(syms)):
        cur: Path = tuple(syms[s][v] for v in paths[root])
        chain = []
        while canon(cur) != target:
            nxt = prev[canon(cur)][0]
            for rev, j, q in moves(adj, cur):
                if canon(q) == nxt:
                    chain.append((rev, j))
                    cur = q
                    break
            else:
                raise AssertionError("no move")
        chains.append(chain)

    def lst(xs) -> str:
        return "[" + ", ".join(map(str, xs)) + "]"

    def b(x: bool) -> str:
        return "true" if x else "false"

    out = sys.stdout
    out.reconfigure(encoding="utf-8")  # type: ignore[union-attr]
    w = out.write
    w(f"""module

public import MusicConjectures.Paths.BackbiteCheck

/-!
# Certificate for backbites: {what} (generated)

Printed by `python scripts/backbite_cert.py {kind}` (do not edit by hand). Data, not trusted: the
kernel checks it (`MusicConjectures.BackbiteCheck`). {len(paths)} paths end at vertex 0; the
greatest depth is {max(depth.values())}; the chains back to the root have at most {max(len(c) for c in chains)} moves.
-/

@[expose] public section

namespace MusicConjectures.Backbite{name}Data

open MusicConjectures.BackbiteCheck

set_option maxRecDepth 100000

/-- Neighbours of each vertex, in the order the enumerator uses. -/
def adjT : List (List (Fin {n})) :=
  {lst(lst(a) for a in adj)}

/-- The symmetries, as tables of images. -/
def symT : List (List (Fin {n})) :=
  {lst(lst(s) for s in syms)}

/-- The index of the inverse of each symmetry. -/
def invT : List ℕ := {lst(inv)}

/-- For each vertex, a symmetry sending it to `0`. -/
def zeroT : List ℕ := {lst(to_zero)}

/-- The Hamiltonian paths ending at `0`, as `lev` lists them. -/
def pathsT : List (List (Fin {n})) := [
""")
    w(",\n".join("  " + lst(p) for p in paths))
    w("]\n\n/-- For each path: (at the other end, position, symmetry, parent, depth). -/\n")
    w("def stepsT : List Step := [\n")
    w(",\n".join(f"  ⟨{b(r)}, {j}, {s}, {k}, {d}⟩" for r, j, s, k, d in steps))
    w("]\n\n/-- For each symmetry, the backbites from the image of the root back to the root. -/\n")
    w("def chainsT : List (List (Bool × ℕ)) := [\n")
    w(",\n".join("  [" + ", ".join(f"({b(r)}, {j})" for r, j in c) + "]" for c in chains))
    w(f"]\n\n/-- The whole certificate. -/\ndef cert : Cert {n} :=\n")
    w(f"  ⟨adjT, symT, invT, zeroT, pathsT, {root}, stepsT, chainsT⟩\n\n")
    w(f"end MusicConjectures.Backbite{name}Data\n")
    print(f"{kind}: {len(paths)} paths ending at 0, depth {max(depth.values())}, "
          f"chains up to {max(len(c) for c in chains)}", file=sys.stderr)


if __name__ == "__main__":
    main()
