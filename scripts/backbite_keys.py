# /// script
# requires-python = ">=3.11"
# ///
"""Print a keyed certificate that backbites link all Hamiltonian paths of the hexagonal-pad note
graph (12 notes, steps 3, 4, 5), for Lean (`MusicConjectures/Paths/BackbiteKeys.lean`).

The certificate of `scripts/backbite_cert.py` lists every Hamiltonian path ending at the note 0
and numbers them; for the hexagonal pads (51 932 such paths) the kernel ran out of memory on it
(40 GB after 38 min). This one is lighter:

- the paths are not listed: the kernel runs the enumerator itself, split into chunks by the last
  vertices of the path (`seeds`, the paths of `seed_len` vertices ending at 0), one `decide
  +kernel` per chunk;
- each path ending at 0 has a witness in a search tree keyed by the number
  `key l = sum l[i] * 12^i`: its depth, and a move (a backbite at either end, then possibly a
  reversal) whose result, moved by a transposition or an inversion so that it ends at 0, has a
  witness of depth one less (depth 0: the root);
- for each of the 24 symmetries, a chain of backbites from the image of the root back to it.

Nothing printed is trusted: the kernel checks every witness it uses, and a key with no witness
fails the check. The move is A. Kazazi's (arXiv:2610.05068, p. 1, Observation 2.1 p. 3, as
reported by our bibliography search; see `notes/problems/arxiv-2610.05068.md`).

Usage:
    python scripts/backbite_keys.py data > MusicConjectures/Paths/BackbiteHexData.lean
    python scripts/backbite_keys.py checks K > MusicConjectures/BackbiteHexChecksK.lean
    python scripts/backbite_keys.py stats
"""

from __future__ import annotations

import sys
from collections import deque

N = 12
STEPS = [3, 4, 5]
SEED_LEN = 3          # vertices in a seed: the chunks are the paths ending with a given seed
MODULES = 3           # check modules, built side by side (about 6 GB each)

Path = tuple[int, ...]


def note_graph(steps: list[int]) -> list[list[int]]:
    return [sorted({(v + s) % N for s in steps} | {(v - s) % N for s in steps}) for v in range(N)]


def note_syms() -> list[list[int]]:
    return [[(v + s) % N for v in range(N)] for s in range(N)] + \
        [[(t - v) % N for v in range(N)] for t in range(N)]


ADJ = note_graph(STEPS)
SYMS = note_syms()
INV = [next(t for t in range(len(SYMS)) if all(SYMS[t][SYMS[s][v]] == v for v in range(N)))
       for s in range(len(SYMS))]
ZERO = [next(s for s in range(len(SYMS)) if SYMS[s][v] == 0) for v in range(N)]


def lev_from(seed: Path, k: int) -> list[Path]:
    """The Lean `levFrom`: paths grown at the head from `seed`, `k` more vertices."""
    lev = [seed]
    for _ in range(k):
        lev = [(w,) + p for p in lev for w in ADJ[p[0]] if w not in p]
    return lev


def key(p: Path) -> int:
    return sum(v * N ** i for i, v in enumerate(p))


def norm(q: Path) -> Path:
    s = ZERO[q[-1]]
    return tuple(SYMS[s][v] for v in q)


def moves(p: Path):
    """(rev, j, flip, parent) for every move: a backbite (`stepB`), then possibly a reversal,
    then the symmetry sending the last vertex to 0."""
    for rev in (False, True):
        q = p[::-1] if rev else p
        for j in range(2, N):
            if q[j] in ADJ[q[0]]:
                r = q[:j][::-1] + q[j:]
                yield rev, j, False, norm(r)
                yield rev, j, True, norm(r[::-1])


def build():
    seeds = lev_from((0,), SEED_LEN - 1)
    paths = [p for s in seeds for p in lev_from(s, N - SEED_LEN)]
    pset = set(paths)
    root = paths[0]
    depth = {root: 0}
    todo = deque([root])
    while todo:
        p = todo.popleft()
        for *_, u in moves(p):
            assert u in pset
            if u not in depth:
                depth[u] = depth[p] + 1
                todo.append(u)
    assert len(depth) == len(paths), "not one group"
    wit = {}
    for p in paths:
        d = depth[p]
        if d == 0:
            wit[key(p)] = 0
            continue
        for rev, j, flip, u in moves(p):
            if depth[u] == d - 1:
                wit[key(p)] = d * 64 + flip * 32 + rev * 16 + j
                break
    # Chains from the image of the root by each symmetry back to the root, on oriented lists.
    def canon(p: Path) -> Path:
        return min(p, p[::-1])

    def bites(p: Path):
        for rev in (False, True):
            q = p[::-1] if rev else p
            for j in range(2, N):
                if q[j] in ADJ[q[0]]:
                    yield rev, j, q[:j][::-1] + q[j:]

    target = canon(root)
    prev: dict[Path, Path | None] = {target: None}
    todo2 = deque([target])
    while todo2:
        c = todo2.popleft()
        for _, _, q in bites(c):
            cq = canon(q)
            if cq not in prev:
                prev[cq] = c
                todo2.append(cq)
    chains = []
    for s in range(len(SYMS)):
        cur: Path = tuple(SYMS[s][v] for v in root)
        chain = []
        while canon(cur) != target:
            nxt = prev[canon(cur)]
            for rev, j, q in bites(cur):
                if canon(q) == nxt:
                    chain.append((rev, j))
                    cur = q
                    break
            else:
                raise AssertionError("no move")
        chains.append(chain)
    return seeds, paths, root, depth, wit, chains


def tree(items: list[tuple[int, int]]) -> str:
    """A balanced search tree, as Lean source."""
    if not items:
        return "leaf"
    m = len(items) // 2
    k, w = items[m]
    return f"(node {tree(items[:m])} {k} {w} {tree(items[m + 1:])})"


def lst(xs) -> str:
    return "[" + ", ".join(map(str, xs)) + "]"


def b(x: bool) -> str:
    return "true" if x else "false"


def main() -> None:
    seeds, paths, root, depth, wit, chains = build()
    kind = sys.argv[1]
    out = sys.stdout
    out.reconfigure(encoding="utf-8")  # type: ignore[union-attr]
    w = out.write
    per = -(-len(seeds) // MODULES)
    if kind == "stats":
        sizes = [len(lev_from(s, N - SEED_LEN)) for s in seeds]
        print(f"{len(paths)} paths ending at 0, {len(seeds)} seeds, chunk sizes {min(sizes)}"
              f"..{max(sizes)}, depth {max(depth.values())}, chains up to "
              f"{max(len(c) for c in chains)}")
        return
    if kind == "data":
        items = sorted(wit.items())
        # One balanced search tree; its subtrees at depth SPLIT are separate definitions.
        SPLIT = 4
        subs: list[str] = []

        def tree_at(xs: list[tuple[int, int]], d: int) -> str:
            if not xs:
                return "leaf"
            if d == SPLIT:
                subs.append(tree(xs))
                return f"wt{len(subs) - 1}"
            m = len(xs) // 2
            k, v = xs[m]
            return f"(node {tree_at(xs[:m], d + 1)} {k} {v} {tree_at(xs[m + 1:], d + 1)})"

        top = tree_at(items, 0)
        w(f"""module

public import MusicConjectures.Paths.BackbiteKeys

/-!
# Keyed certificate for backbites: 12 notes, steps 3, 4, 5 (hexagonal pads) (generated)

Printed by `python scripts/backbite_keys.py data` (do not edit by hand). Data, not trusted: the
kernel checks it (`MusicConjectures.BackbiteKeys`). {len(paths)} Hamiltonian paths end at the note 0;
the greatest depth is {max(depth.values())}; the chains back to the root have at most
{max(len(c) for c in chains)} moves; {len(seeds)} seeds of {SEED_LEN} vertices.
-/

@[expose] public section

namespace MusicConjectures.BackbiteHexData

open MusicConjectures.BackbiteKeys MusicConjectures.BackbiteKeys.WTree

set_option maxRecDepth 100000

/-- Neighbours of each vertex, in the order the enumerator uses. -/
def adjT : List (List (Fin {N})) :=
  {lst(lst(a) for a in ADJ)}

/-- The symmetries, as tables of images: the 12 transpositions, then the 12 inversions. -/
def symT : List (List (Fin {N})) :=
  {lst(lst(s) for s in SYMS)}

/-- The index of the inverse of each symmetry. -/
def invT : List ℕ := {lst(INV)}

/-- For each vertex, a symmetry sending it to `0`. -/
def zeroT : List ℕ := {lst(ZERO)}

/-- The root path. -/
def rootT : List (Fin {N}) := {lst(root)}

/-- For each symmetry, the backbites from the image of the root back to the root. -/
def chainsT : List (List (Bool × ℕ)) := [
""")
        w(",\n".join("  [" + ", ".join(f"({b(r)}, {j})" for r, j in c) + "]" for c in chains))
        w("]\n\n/-- The seeds: the chunks of the enumeration. -/\n")
        w(f"def seedsT : List (List (Fin {N})) :=\n  {lst(lst(s) for s in seeds)}\n\n")
        for i, t in enumerate(subs):
            w(f"/-- Witnesses, part {i}. -/\ndef wt{i} : WTree :=\n  {t}\n\n")
        w(f"/-- All the witnesses, keyed by `key`. -/\ndef witT : WTree :=\n  {top}\n\n")
        w(f"/-- The whole certificate. -/\ndef cert : KCert {N} :=\n")
        w("  ⟨⟨adjT, symT, invT, zeroT, [rootT], 0, [], chainsT⟩, witT⟩\n\n")
        w("end MusicConjectures.BackbiteHexData\n")
        return
    if kind == "checks":
        mod = int(sys.argv[2])
        lo, hi = mod * per, min(len(seeds), (mod + 1) * per)
        w(f"""import MusicConjectures.Paths.BackbiteHexData

/-!
# Kernel checks of the hexagonal-pad certificate, seeds {lo} to {hi - 1} (generated)

Printed by `python scripts/backbite_keys.py checks {mod}` (do not edit by hand). Each theorem runs
the enumerator from one seed and checks the witness of every path it lists
(`MusicConjectures.BackbiteKeys.chunkOK`).
-/

namespace MusicConjectures.BackbiteHexData

open MusicConjectures.BackbiteKeys

set_option maxRecDepth 100000

""")
        for i in range(lo, hi):
            w(f"theorem chunk{i} : chunkOK cert (seedsT.getD {i} []) {N - SEED_LEN} = true := by\n"
              f"  decide +kernel\n\n")
        w("end MusicConjectures.BackbiteHexData\n")
        return
    raise SystemExit("data, checks K or stats")


if __name__ == "__main__":
    main()
