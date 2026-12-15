# /// script
# requires-python = ">=3.11"
# ///
"""Print the numbered window machine of `Regions/SweepMachine.lean` for steps 4 and 3.

The machine reads a word along the values (see `scripts/sweep_steps_4_3.py` and
`notes/problems/mo-92966.md`, "Steps 4 and 3 by a sweep"). Its states are those of
`Regions.Sweep.St`: a window of the last W values (for each, no cell, or the turn of its cell
counted from the last cell and a label of its piece), `done`, or dead. Its moves are exactly
those that `Regions.Sweep.Spec` asks for; the kernel checks this on every state, so the table is
data, not trusted.

Usage:
    uv run scripts/gen_sweep_tables.py sq MusicConjectures/Regions/Data/SweepSquareData.lean
"""

from __future__ import annotations

import sys

KINDS = {
    # name: (window W, touching turn for each gap, allowed turns for each gap, Lean name)
    "sq": (4, {3: -1, 4: -1}, {1: (-1, 1), 2: (-2, 1), 3: (-2, 0), 4: (-2, 0)}, "SweepSquareData"),
    "hex": (7, {3: -1, 4: -1, 7: -2},
            {1: (-1, 1), 2: (-2, 1), 3: (-2, 0), 4: (-2, 0), 5: (-3, 0), 6: (-3, -1),
             7: (-3, -1)}, "SweepHexData"),
}

kind = sys.argv[1]
out = sys.argv[2]
W, KAPPA, OK, MODNAME = KINDS[kind]
LO = min(lo for lo, _ in OK.values())
HI = max(hi for _, hi in OK.values())
O = -LO  # the letter j means the turn j - O
L = HI - LO + 1


def canon(slots):
    """Number the pieces in order of first appearance."""
    ren = {}
    res = []
    for s in slots:
        if s is None:
            res.append(None)
        else:
            r, lab = s
            if lab not in ren:
                ren[lab] = len(ren)
            res.append((r, ren[lab]))
    return tuple(res)


def step(s, x):
    """The move of `Spec`: `x` is None (no cell) or the letter j (a cell of turn j - O)."""
    if s is None:
        return None
    if s == "done":
        return "done" if x is None else None
    slots = s
    if x is None:
        if all(slots[k] is None for k in range(1, W)):
            return "done"
        if slots[0] is not None and not any(
            slots[k] is not None and slots[k][1] == slots[0][1] for k in range(1, W)
        ):
            return None
        return canon(slots[1:] + (None,))
    off = x - O
    touch = {}
    for k in range(W):
        if slots[k] is None:
            continue
        gap = W - k
        diff = off - slots[k][0]
        lo, hi = OK[gap]
        if not lo <= diff <= hi:
            return None
        touch[k] = KAPPA.get(gap) == diff
    joined_labs = {slots[k][1] for k in touch if touch[k]}

    def joined(k):
        return slots[k] is not None and slots[k][1] in joined_labs

    if (
        slots[0] is not None
        and not any(slots[k] is not None and slots[k][1] == slots[0][1] for k in range(1, W))
        and not joined(0)
    ):
        return None
    new_lab = -1
    res = []
    for k in range(1, W):
        if slots[k] is None:
            res.append(None)
        else:
            r, lab = slots[k]
            res.append((r - off, new_lab if joined(k) else lab))
    res.append((0, new_lab))
    return canon(tuple(res))


def accepting(s):
    if s == "done":
        return True
    labs = {sl[1] for sl in s if sl is not None}
    return len(labs) <= 1


start = (None,) * (W - 1) + ((0, 0),)
idx = {start: 0}
order = [start]
i = 0
while i < len(order):
    s = order[i]
    i += 1
    for x in [None] + list(range(L)):
        n = step(s, x)
        if n is not None and n not in idx:
            idx[n] = len(order)
            order.append(n)
N = len(order)


def lean_int(v):
    return str(v) if v >= 0 else f"({v})"


def lean_state(s):
    if s == "done":
        return "some .done"
    slots = ", ".join("none" if sl is None else f"some ({lean_int(sl[0])}, {sl[1]})" for sl in s)
    return f"some (.win [{slots}])"


def nxt(s, x):
    n = step(s, x)
    return N if n is None else idx[n]


live = {s for s in order if accepting(s)}
changed = True
while changed:
    changed = False
    for s in order:
        if s not in live and any(step(s, x) in live for x in [None] + list(range(L))):
            live.add(s)
            changed = True

rows = [
    (lean_state(s), [nxt(s, None)] + [nxt(s, j) for j in range(L)], accepting(s), s in live,
     s == "done")
    for s in order
]
depth = max(1, (N - 1).bit_length())
P = 1 << depth
rows += [("none", [], False, False, False)] * (P - N)


CHUNK = 128  # leaves per definition, so that each elaborates quickly


def tree(lo, size, top=True):
    if top and size == CHUNK and P > CHUNK:
        return f"part{lo // CHUNK}"
    if size == 1:
        c, l, a, v, d = rows[lo]
        b = lambda t: "true" if t else "false"
        return f"(.leaf ({c}) [{', '.join(map(str, l))}] {b(a)} {b(v)} {b(d)})"
    h = size // 2
    return f"(.node {tree(lo, h, top)}\n {tree(lo + h, h, top)})"


parts = ""
if P > CHUNK:
    for k in range(P // CHUNK):
        parts += f"/-- States {k * CHUNK} to {(k + 1) * CHUNK - 1}. -/\ndef part{k} : Table :=\n{tree(k * CHUNK, CHUNK, False)}\n\n"


with open(out, "w", encoding="utf-8", newline="\n") as f:
    f.write(f"""module

public import MusicConjectures.Regions.SweepCount

/-!
# The window machine for steps 4 and 3, {"square" if kind == "sq" else "hexagonal"} pads (generated)

Printed by `scripts/gen_sweep_tables.py` (do not edit by hand): the {N} states of the machine of
`Regions.Sweep` for a window of {W} values, letters `0` to `{L - 1}` (a cell of turn `j - {O}` from
the last cell). The kernel checks that its moves are those of `Regions.Sweep.Spec`; the table
is data, not trusted.
-/

@[expose] public section

namespace {MODNAME}

open Regions.Sweep

set_option maxRecDepth 100000

{parts}/-- The machine: {N} states in a tree of depth {depth}. -/
def machine : Machine where
  size := {N}
  depth := {depth - 1}
  table :=
{tree(0, P)}

end {MODNAME}
""")
print(kind, "states", N, "letters", L, "offset", O)
