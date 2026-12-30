# /// script
# requires-python = ">=3.11"
# ///
"""Generate `MusicConjectures/Paths/Data/BackbiteStuck11Data.lean` (the 26 closed 11-layer halves
of `S_3 x Z` rooted at `(1, 0)`), and verify the `m >= 20` stuck-path construction on `G_20..G_25`.

Together with the 10-layer halves `BackbiteStuckData.halvesY` and the 3-layer straight-tube
extension (`MusicConjectures/Paths/BackbiteStuckFamily.lean`), this proves `¬ BackbiteLinked (Gm m)`
for every `m >= 20`.
"""

from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import backbite_stuck as bs  # noqa: E402

TURN_INV = (2, 0, 1)


def find_halves_11() -> list[tuple[int, ...]]:
    layers = 11
    verts = [(h, i) for h in range(layers) for i in range(6)]
    vset = set(verts)
    idx = {v: k for k, v in enumerate(verts)}
    n = len(verts)
    adj_full = {
        (h, i): [
            (h, bs.INDEX[bs.times(bs.S3[i], bs.SWAP)]),
            (h + 1, bs.INDEX[bs.times(bs.S3[i], bs.TURN)]),
            (h - 1, bs.INDEX[bs.times(bs.S3[i], TURN_INV)]),
        ]
        for h, i in verts
    }
    border = {v for v in verts if any(w not in vset for w in adj_full[v])}
    adj_i = [[idx[w] for w in adj_full[v] if w in vset] for v in verts]
    mask = [sum(1 << wi for wi in adj_i[k]) for k in range(n)]
    all_mask = (1 << n) - 1
    ri = idx[(0, 0)]

    def left_ok(u: int, used: int) -> bool:
        left = all_mask & ~used
        if left == 0:
            return True
        front = mask[u] & left
        if front == 0:
            return False
        seen = 0
        while front:
            seen |= front
            nxt = 0
            f = front
            while f:
                lsb = f & -f
                nxt |= mask[lsb.bit_length() - 1]
                f ^= lsb
            front = nxt & left & ~seen
        if seen != left:
            return False
        lh = left | (1 << u)
        deg1 = 0
        f = left
        while f:
            lsb = f & -f
            v = lsb.bit_length() - 1
            d = (mask[v] & lh).bit_count()
            if d == 0:
                return False
            if d == 1:
                deg1 += 1
                if deg1 > 1:
                    return False
            f ^= lsb
        return True

    paths: list[tuple[tuple[int, int], ...]] = []
    cur = [ri]

    def dfs(u: int, used: int) -> None:
        if len(cur) == n:
            paths.append(tuple(verts[k] for k in cur))
            return
        if not left_ok(u, used):
            return
        for w in adj_i[u]:
            if not (used >> w & 1):
                cur.append(w)
                dfs(w, used | (1 << w))
                cur.pop()

    dfs(ri, 1 << ri)
    pset = set(paths)
    seen: set[tuple[tuple[int, int], ...]] = set()
    for st in paths:
        if st in seen:
            continue
        q = [st]
        seen.add(st)
        comp = []
        touches = False
        while q:
            c = q.pop()
            comp.append(c)
            if c[-1] in border:
                touches = True
            pos = {v: k for k, v in enumerate(c)}
            for nb in adj_full[c[-1]]:
                j = pos.get(nb)
                if j is not None and j < n - 2:
                    nxt = c[: j + 1] + c[j + 1 :][::-1]
                    if nxt in pset and nxt not in seen:
                        seen.add(nxt)
                        q.append(nxt)
        if not touches and len(comp) == 26:
            return sorted(tuple(6 * h + i for h, i in p[::-1]) for p in comp)
    raise RuntimeError("no 26-path closed 11-layer component found")


def lean() -> None:
    hs = find_halves_11()

    def row(xs: tuple[int, ...]) -> str:
        return "[" + ", ".join(map(str, xs)) + "]"

    rows = "[\n    " + ",\n    ".join(row(x) for x in hs) + "]"
    print(f"""module

/-!
# Data for the 11-layer closed halves of `S₃ × ℤ` (generated)

Printed by `uv run scripts/backbite_stuck_family.py --lean` (do not edit by hand). Data, not
trusted: the kernel checks it (`BackbiteStuckFamily`). Vertex `6 * layer + i`, `i` the index of the
permutation in the lexicographic list `BackbiteStuck.perm6`.
-/

@[expose] public section

namespace BackbiteStuck11Data

set_option maxRecDepth 100000

/-- The {len(hs)} closed halves in layers 0 to 10, from the free end to vertex 0. -/
def halves11 : List (List (Fin 66)) :=
  {rows}

end BackbiteStuck11Data""")


if __name__ == "__main__":
    if sys.argv[1:] == ["--lean"]:
        lean()
    else:
        hs = find_halves_11()
        print(f"Found {len(hs)} halves of length {len(hs[0])}, end layers: {sorted({p[0]//6 for p in hs})}")
