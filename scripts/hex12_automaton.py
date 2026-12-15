# /// script
# requires-python = ">=3.11"
# ///
"""Hexagonal pads with steps 1 and 2: the regions counted by a sweep automaton.

The note of the cell (a, b) is a + 2b on a note clock of m notes; a cell touches its six
neighbours (a ± 1, b), (a, b ± 1), ±(1, 1). The proof in `notes/problems/mo-92966.md`
("Hexagonal pads, steps 1 and 2: the count follows a recurrence of order 13") says:

- give each cell the whole number f = a + 2b. A region has at most one cell for each value
  of f, and two touching cells have values 1, 2 or 3 apart: one row apart for 2 and 3, the
  same row for 1;
- two cells of a region whose values are at most 3 apart sit where touching cells would,
  or one turn of (2, -1) away on either side (three places);
- so a region, read along f, is a word on four letters (no cell, or one of three places
  after the last cell), and a machine of 29 states that remembers the last three values says
  whether the word is a region (`step`, `accept`);
- the values of a region of m cells spread over fewer than 3m numbers. Reading the three
  stretches of m values side by side, with exactly one cell for each note, is a walk in a
  graph of 27 states (`product`): the count N(m) is a sum of entries of the powers of its
  matrix, so N follows a linear recurrence of order at most 27;
- a sequence that follows a recurrence of order 27 and another of order 13 follows one of
  order 40: N equals the conjectured formula as soon as they agree on 40 terms in a row.

This script builds the machine and the graph, prints N, and checks it against the formula
N(m) = A(m) - Lucas(m) + c(m) for m = 4 .. --upto, and against the counts by enumeration
(`scripts/region_count_n.c`, m = 3 .. 29). `--invariant` checks, on the machine that keeps
exact places up to a bound, that a word that leaves the 23 states from which a region can
still be completed never comes back to them (the second point above, as an induction).

A computation: the proof is in the note.

Usage:
    uv run scripts/hex12_automaton.py --upto 90
    uv run scripts/hex12_automaton.py --invariant
"""

from __future__ import annotations

import argparse
import sys

# Rows between two touching cells whose values differ by 1, 2, 3.
ROWS = {1: 0, 2: 1, 3: 1}
START, DONE = "start", "done"
PLACES = (-1, 0, 1)
Cell = tuple[int, int]  # (row, piece of the part read so far)
Window = tuple[Cell | None, Cell | None, Cell | None]

# By enumeration, m = 3 .. 29 (notes/problems/mo-92966.md).
ENUMERATED = [
    4, 10, 21, 47, 96, 196, 409, 822, 1647, 3320, 6613, 13133, 26093, 51647, 102041, 201478,
    397250, 782484, 1540404, 3030473, 5958830, 11712478, 23013848, 45207249, 88783357,
    174330914, 342255478,
]  # fmt: skip


def norm(win: tuple[Cell | None, ...]) -> Window:
    """Rows counted from the last cell, pieces numbered in order of appearance."""
    last = [c for c in win if c][-1][0]
    names: dict[int, int] = {}
    out: list[Cell | None] = []
    for c in win:
        if c is None:
            out.append(None)
        else:
            names.setdefault(c[1], len(names))
            out.append((c[0] - last, names[c[1]]))
    return (out[0], out[1], out[2])


def step(state, letter: int | None, bound: int | None = 1):
    """The state after one more value: `letter` is None (no cell) or the place of the new cell
    after the last one, 0 where it would touch it. None when no region can follow. With
    `bound` 1, a cell more than one turn away from a cell of the window ends the word; with
    another bound the exact machine is followed that far (for `--invariant`)."""
    if state == START:
        if letter is None:
            return START
        return (None, None, (0, 0)) if letter == 0 else None
    if state == DONE:
        return DONE if letter is None else None
    pieces = {c[1] for c in state if c}
    if letter is None:
        new = (state[1], state[2], None)
        left = {c[1] for c in new if c}
        if not left:
            return DONE if len(pieces) == 1 else None
        return norm(new) if left == pieces else None
    last = max(i for i in range(3) if state[i])
    row = state[last][0] + ROWS[3 - last] + letter
    fresh = max(pieces) + 1
    joined = set()
    for i in range(3):
        if state[i]:
            turns = row - state[i][0] - ROWS[3 - i]
            if bound is not None and abs(turns) > bound:
                return None
            if turns == 0:
                joined.add(state[i][1])
    def piece(p: int) -> int:
        return fresh if p in joined else p
    new = (
        None if state[1] is None else (state[1][0], piece(state[1][1])),
        None if state[2] is None else (state[2][0], piece(state[2][1])),
        (row, fresh),
    )
    if {c[1] for c in new if c} != {piece(p) for p in pieces} | {fresh}:
        return None  # a piece is out of reach for good
    return norm(new)


def accept(state) -> bool:
    if state == DONE:
        return True
    return state != START and len({c[1] for c in state if c}) == 1


def closure(start, letters, bound=1) -> set:
    seen, todo = {start}, [start]
    while todo:
        s = todo.pop()
        for letter in letters:
            n = step(s, letter, bound)
            if n is not None and n not in seen:
                seen.add(n)
                todo.append(n)
    return seen


def machine() -> set:
    return closure(START, (None, *PLACES))


def live(states: set) -> set:
    """The states from which some word is accepted."""
    good = {q for q in states if accept(q)}
    grew = True
    while grew:
        grew = False
        for q in states - good:
            if any(step(q, x) in good for x in (None, *PLACES)):
                good.add(q)
                grew = True
    return good


def successors(x):
    """One more note: a cell in exactly one of the three stretches."""
    rest = tuple(step(q, None) for q in x)
    out = []
    for layer in range(3):
        for place in PLACES:
            y = tuple(step(x[i], place) if i == layer else rest[i] for i in range(3))
            if None not in y:
                out.append(y)
    return out


def product(states: set):
    """The walks to count. The values 0 .. 3m - 1 are read as three stretches of m; the
    machine is in START before the first, in q1 before the second, in q2 before the third,
    for every pair (q1, q2); the first stretch starts with a cell (the lowest value is 0).
    Returns the pairs that give a region for some m, each with its first state, and the
    states that lie on a walk from a first state to its end (q1, q2, accepting)."""
    first = (None, None, (0, 0))
    starts, used = [], set()
    for q1 in states - {START}:
        for q2 in states - {START}:
            a1, a2 = step(q1, None), step(q2, None)
            if a1 is None or a2 is None:
                continue
            s = (first, a1, a2)
            forward, todo = {s}, [s]
            while todo:
                for y in successors(todo.pop()):
                    if y not in forward:
                        forward.add(y)
                        todo.append(y)
            before: dict = {}
            for x in forward:
                for y in successors(x):
                    before.setdefault(y, []).append(x)
            back = {x for x in forward if x[0] == q1 and x[1] == q2 and accept(x[2])}
            todo = list(back)
            while todo:
                for x in before.get(todo.pop(), []):
                    if x not in back:
                        back.add(x)
                        todo.append(x)
            if s in back:
                starts.append((q1, q2, s))
                used |= back
    return starts, used


def counts(upto: int, starts, used) -> list[int]:
    """N(1) .. N(upto) as walks of m - 1 steps in the graph of `product`."""
    total = [0] * (upto + 1)
    for q1, q2, s in starts:
        walks = {s: 1}
        for m in range(1, upto + 1):
            total[m] += sum(
                c for x, c in walks.items() if x[0] == q1 and x[1] == q2 and accept(x[2])
            )
            nxt: dict = {}
            for x, c in walks.items():
                for y in successors(x):
                    if y in used:
                        nxt[y] = nxt.get(y, 0) + c
            walks = nxt
    return total[1:]


def formula(upto: int) -> dict[int, int]:
    """The conjecture of the note: N(m) = A(m) - Lucas(m) + c(m) for m >= 4."""
    a = {4: 10, 5: 36, 6: 69, 7: 116, 8: 247}
    lucas = {4: 7, 5: 11}
    for m in range(9, upto + 1):
        a[m] = a[m - 1] + a[m - 2] + 2 * a[m - 3] - a[m - 5]
    for m in range(6, upto + 1):
        lucas[m] = lucas[m - 1] + lucas[m - 2]
    def c(m: int) -> int:
        return (2 * m + 13) // 3 if m % 3 == 1 else -4 if m % 3 == 2 else -2 * m // 3
    return {m: a[m] - lucas[m] + c(m) for m in range(4, upto + 1)}


def invariant(reach: int = 12, far: int = 8) -> bool:
    """On the machine with exact places (new cell up to `reach` places away, windows kept while
    no two cells are more than `far` turns apart): no step from a state outside the live
    states of the 29-state machine leads into them, or ends a region."""
    good = live(machine())
    letters = (None, *range(-reach, reach + 1))
    ok, steps = True, 0
    seen, todo = {(None, None, (0, 0))}, [(None, None, (0, 0))]
    def wide(s) -> bool:
        cells = [(i, c[0]) for i, c in enumerate(s) if c]
        return any(abs(r2 - r1 - ROWS[j - i]) > far for i, r1 in cells for j, r2 in cells if i < j)
    while todo:
        s = todo.pop()
        for letter in letters:
            n = step(s, letter, far)
            if n is None or (n != DONE and wide(n)):
                continue
            if s not in good:
                steps += 1
                if n in good or n == DONE:
                    ok = False
                    print("  comes back:", s, letter, n)
            if n != DONE and n not in seen:
                seen.add(n)
                todo.append(n)
    print(f"exact machine to {far} turns: {len(seen)} states, {steps} steps from states that")
    print(f"  are not live, {'none' if ok else 'SOME'} into a live state")
    return ok


def main() -> int:
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--upto", type=int, default=90, help="largest note clock")
    parser.add_argument("--invariant", action="store_true", help="check the induction instead")
    args = parser.parse_args()
    if args.invariant:
        return 0 if invariant() else 1
    states = machine()
    starts, used = product(states)
    print(f"machine: {len(states)} states, {len(live(states))} live")
    print(f"three stretches side by side: {len(starts)} pairs, {len(used)} states")
    n = counts(args.upto, starts, used)
    print("N(1..):", *n[:24], "...")
    ok = n[2 : 2 + len(ENUMERATED)] == ENUMERATED[: max(0, args.upto - 2)]
    print("enumeration, m = 3 .. 29:", "agrees" if ok else "DISAGREES")
    wrong = [m for m, v in formula(args.upto).items() if n[m - 1] != v]
    print(f"formula, m = 4 .. {args.upto}:", "agrees" if not wrong else f"DISAGREES at {wrong}")
    need = len(used) + 13
    print(f"terms in a row needed: {need}; checked: {args.upto - 3}")
    return 0 if ok and not wrong and args.upto - 3 >= need else 1


if __name__ == "__main__":
    sys.exit(main())
