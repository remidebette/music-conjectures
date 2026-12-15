# /// script
# requires-python = ">=3.11"
# ///
"""Hexagonal pads with steps 1 and 2: the data that `MusicConjectures/Regions/HexOneTwo.lean`
checks in the kernel.

`scripts/hex12_automaton.py` reads a region along f = a + 2b with a machine of 29 states, and
reads the three stretches of m values side by side by guessing the states where the machine
starts the second and the third (`product`). The Lean proof does not guess: it reads the three
stretches side by side with one deterministic machine whose state is

    (a, f, g): the state of the machine after the first stretch read so far, and for the second
    and the third stretch the map that sends each state to where the machine goes from it on the
    part of that stretch read so far.

The machine accepts the whole word exactly when g(f(a)) accepts. From the state after the first
letter, 142 states can be reached whose three-stretch run is not dead for an evident reason
(`dead`: no state reachable from a leads, through f and g, to a state from which the machine can
still accept). Their numbers of accepted words, V_n, follow one linear recurrence of order 12
for every n: V_12 is a combination of V_0 .. V_11 (`annihilator`).

This script prints:
  --tables: the 30 states of the machine (29 and the dead state), its moves, which states reach
            which, which can still accept, which accept: pasted into `HexOneTwo.lean`;
  --data:   the 142 states, their moves and the vectors V_0 .. V_14: the generated module
            `MusicConjectures/Regions/Data/HexOneTwoData.lean`;
  --check:  the recurrence and the polynomial identities used in the Lean proof.

Usage:
    python scripts/hex12_certificate.py --check
    python scripts/hex12_certificate.py --data > MusicConjectures/Regions/Data/HexOneTwoData.lean
"""

from __future__ import annotations

import argparse
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hex12_automaton import DONE, PLACES, START, accept, live, machine, step  # noqa: E402

LETTERS = (None, *PLACES)  # letter index 0 = no cell, 1 + i = a cell at place i - 1
NVEC = 15  # V_0 .. V_14


def states_in_order() -> list:
    st = machine()
    windows = sorted(st - {START, DONE}, key=str)
    return [START, *windows, DONE, None]  # None: the dead state


Q = states_in_order()
IDX = {q: i for i, q in enumerate(Q)}
DEAD = IDX[None]


def qstep(i: int, x) -> int:
    q = Q[i]
    return IDX[None if q is None else step(q, x)]


TAB = [[qstep(i, x) for x in LETTERS] for i in range(len(Q))]
LIVE = {IDX[q] for q in live(machine())}
ACC = [q is not None and accept(q) for q in Q]


def reach_from(i: int) -> set[int]:
    seen, todo = {i}, [i]
    while todo:
        a = todo.pop()
        for b in TAB[a]:
            if b not in seen:
                seen.add(b)
                todo.append(b)
    return seen


REACH = [reach_from(i) for i in range(len(Q))]


def letter(track: int, k: int, p: int) -> int:
    """The letter index that track `track` reads when the cell goes to track `k`, place `p`."""
    return p + 1 if k == track else 0


def tri_step(s, k: int, p: int):
    a, f, g = s
    return (
        TAB[a][letter(0, k, p)],
        tuple(TAB[j][letter(1, k, p)] for j in f),
        tuple(TAB[j][letter(2, k, p)] for j in g),
    )


def tri_dead(s) -> bool:
    a, f, g = s
    return all(g[r] not in LIVE for q in REACH[a] for r in REACH[f[q]])


def tri_accept(s) -> bool:
    a, f, g = s
    return ACC[g[f[a]]]


TRACK_LETTERS = [(k, p) for k in range(3) for p in range(3)]


def tri_states():
    ident = tuple(range(len(Q)))
    s0 = tri_step((IDX[START], ident, ident), 0, 1)
    states, seen, i = [s0], {s0}, 0
    while i < len(states):
        s = states[i]
        i += 1
        for k, p in TRACK_LETTERS:
            t = tri_step(s, k, p)
            if not tri_dead(t) and t not in seen:
                seen.add(t)
                states.append(t)
    index = {s: j for j, s in enumerate(states)}
    succ = [[index.get(tri_step(s, k, p), len(states)) for k, p in TRACK_LETTERS] for s in states]
    return states, succ


def vectors(states, succ, count: int) -> list[list[int]]:
    n = len(states)
    out = [[1 if tri_accept(s) else 0 for s in states]]
    for _ in range(count - 1):
        v = out[-1]
        out.append([sum(v[j] for j in row if j < n) for row in succ])
    return out


def annihilator(vs: list[list[int]]) -> list[Fraction]:
    """The least K with V_K a combination of V_0 .. V_{K-1}: the coefficients c_0 .. c_K
    (c_K = 1) of sum c_k V_k = 0."""
    basis: list[tuple[int, list[Fraction], dict[int, Fraction]]] = []
    for k, v in enumerate(vs):
        row, comb = [Fraction(x) for x in v], {k: Fraction(1)}
        for piv, brow, bcomb in basis:
            if row[piv]:
                c = row[piv] / brow[piv]
                row = [a - c * b for a, b in zip(row, brow)]
                for j, val in bcomb.items():
                    comb[j] = comb.get(j, 0) - c * val
        nz = [j for j, x in enumerate(row) if x]
        if not nz:
            return [comb.get(j, Fraction(0)) for j in range(k + 1)]
        basis.append((nz[0], row, comb))
    raise ValueError("no annihilator among the vectors given")


def pmul(a: list[int], b: list[int]) -> list[int]:
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


# Low degree first.
P_A = [1, 0, -2, -1, -1, 1]  # x^5 - x^4 - x^3 - 2x^2 + 1
P_LUCAS = [-1, -1, 1]  # x^2 - x - 1
P_C = [-1, -1, -1, 1, 1, 1]  # (x^3 - 1)(x^2 + x + 1) = x^5 + x^4 + x^3 - x^2 - x - 1


def window(q) -> str:
    if q is None:
        return "none"
    if q == START:
        return "some .start"
    if q == DONE:
        return "some .done"
    def cell(c):
        return "none" if c is None else f"some ({c[0]}, {c[1]})"
    return f"some (.win {cell(q[0])} {cell(q[1])} {cell(q[2])})"


def print_tables() -> None:
    print("-- states")
    for i, q in enumerate(Q):
        print(f"  {window(q)},  -- {i}")
    print("-- moves")
    print("  " + ",\n  ".join(str(row) for row in TAB))
    print("-- reach")
    print("  " + ",\n  ".join(str(sorted(r)) for r in REACH))
    print("-- live", sorted(LIVE))
    print("-- accept", [i for i, a in enumerate(ACC) if a])


def print_data() -> None:
    states, succ = tri_states()
    vs = vectors(states, succ, NVEC)
    print("""module

/-!
# Hexagonal pads, steps 1 and 2: the three-stretch machine (generated)

Printed by `scripts/hex12_certificate.py --data` (do not edit by hand): the states of the machine
that reads the three stretches of a region side by side (`HexOneTwo.tri`), as the state of the
first stretch and the maps of the second and the third, each a list of 30 state numbers; for each
state its 9 moves (the index of the next state, or 142 when the next state is dead); and the
numbers `V n i` of words of length `n` accepted from state `i`, for `n` up to 14. The kernel checks
all of it in `HexOneTwo`; it is data, not trusted.
-/

@[expose] public section

namespace HexOneTwo

set_option maxRecDepth 100000
""")
    print(f"/-- The {len(states)} states of the three-stretch machine. -/")
    print("def triStates : List (Nat × List Nat × List Nat) := [")
    print(",\n".join(f"  ({a}, {list(f)}, {list(g)})" for a, f, g in states))
    print("]\n")
    print("/-- The moves: the index of the next state for each letter (track, place), or "
          f"{len(states)}. -/")
    print("def triSucc : List (List Nat) := [")
    print(",\n".join(f"  {row}" for row in succ))
    print("]\n")
    print("/-- `triVec[n][i]`: the words of length `n` accepted from state `i`. -/")
    print("def triVec : List (List Nat) := [")
    print(",\n".join(f"  {v}" for v in vs))
    print("]\n")
    print("end HexOneTwo")


def check() -> int:
    states, succ = tri_states()
    vs = vectors(states, succ, 40)
    print(f"three-stretch machine: {len(states)} states, "
          f"{sum(r.count(len(states)) for r in succ)} moves to a dead state")
    ann = annihilator(vs)
    print("annihilator (low degree first):", [str(c) for c in ann])
    target = pmul(pmul(P_A, P_LUCAS), P_C)
    print("A x Lucas x c:", target)
    ok = [int(c) for c in ann] == target and all(c.denominator == 1 for c in ann)
    print("equal:", ok)
    counts = [v[0] for v in vs]
    print("hexCount (m = 1 ..):", counts[:16])
    # quotients R / P for the linear combinations in Lean
    for name, p in (("A", P_A), ("Lucas", P_LUCAS), ("c", P_C)):
        q = pdiv(target, p)
        print(f"R / {name}:", q, "check", pmul(q, p) == target)
    return 0 if ok else 1


def pdiv(a: list[int], b: list[int]) -> list[int]:
    a = a[:]
    q = [0] * (len(a) - len(b) + 1)
    for i in range(len(q) - 1, -1, -1):
        c = a[i + len(b) - 1] // b[-1]
        q[i] = c
        for j, y in enumerate(b):
            a[i + j] -= c * y
    assert not any(a), "not divisible"
    return q


def main() -> int:
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--tables", action="store_true")
    parser.add_argument("--data", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.tables:
        print_tables()
    if args.data:
        print_data()
    if args.check:
        return check()
    return 0


if __name__ == "__main__":
    sys.exit(main())
