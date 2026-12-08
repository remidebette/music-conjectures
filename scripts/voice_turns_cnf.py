"""DIMACS CNF for "3 voices in turn" (round-robin tours), one file per voice order and start
pattern. Plain Python, no SAT library.

The question (notes/problems/voice-leading-tours.md, "Voices in turn"): on the clock of n notes,
play every chord of 3 distinct notes once, each step moving one voice a half step onto a free
note, the voices moving strictly in turn. In Lean this is `VoiceTurns.IsRoundRobinTour n d tour`:
C(n, 3) labelled chords (voice i at note v_i, the voices 0, 1, 2 in this order round the clock,
gaps g_i = v_{i+1} - v_i mod n all positive), step t moves voice d*t mod 3 by +1 or -1, the
chords as note sets pairwise distinct; d = 1 or -1 (the two orders).

What one CNF says, for n, order d and a start pattern P (the parities of g_0, g_1, g_2 in the
first chord): there are T = C(n, 3) labelled chords c_0, ..., c_{T-1} with
  * c_0 has voice 0 on note 0 and gap parities P;
  * c_{t+1} is c_t with voice d*t mod 3 moved by +1 or -1 onto a free note;
  * every step holds exactly one labelled chord, and every note set occurs exactly once.
Variables: x(t, s) "step t holds the labelled chord s", only for the s whose gap parities are the
ones step t must have (moving voice i flips the parities of g_{i-1} and g_i, so the pattern of
step t is fixed by P and t; leaving out the other s is the same as stating them false, a
consequence of the moves). Exactly-one constraints: one clause for "at least one", Sinz's
sequential counter for "at most one" (auxiliary variables). Moves: x(t, s) implies the
disjunction of x(t + 1, s') over the moves s' of s, and x(t + 1, s') implies the disjunction of
x(t, s) over the chords s it comes from.

Why it covers every tour (so UNSAT of all the files written means none exists): given a round-robin tour
that starts by moving voice f, relabel the voices i -> i - f (the order round the clock is kept)
so that step t moves voice d*t; transpose every chord by -v_0 of the first chord (moves commute
with transposition) so that voice 0 starts on note 0. Its first pattern is one of the four with an
odd number of odd gaps (the gaps add up to n; for n odd: 100, 010, 001, 111). The four patterns
and both orders are all tried, so no other symmetry is used. Two of the eight need no CNF: for
d = 1 and P = 001 (d = -1 and P = 100) the pattern of a step only takes the values 001, 100, 010,
never 111, so the chords with all three gaps odd (which have pattern 111 however labelled) are never
played; the script says so and writes the other six files.

Usage:
    python scripts/voice_turns_cnf.py --n 11 --out out/sat11
writes out/sat11/rr11_d+1_p100.cnf, ... (6 files for n = 11).
"""

from __future__ import annotations

import argparse
import itertools
import os
from math import comb


def labelled_chords(n: int) -> list[tuple[int, int, int]]:
    """Positions (v0, v1, v2), distinct, met in this order going up round the clock."""
    out = []
    for v0 in range(n):
        for a in range(1, n):
            for b in range(a + 1, n):
                out.append((v0, (v0 + a) % n, (v0 + b) % n))
    return out


def gaps(n: int, v: tuple[int, int, int]) -> tuple[int, int, int]:
    return tuple((v[(i + 1) % 3] - v[i]) % n for i in range(3))


def pattern(n: int, v: tuple[int, int, int]) -> tuple[int, int, int]:
    return tuple(g % 2 for g in gaps(n, v))


def moves(n: int, v: tuple[int, int, int], i: int) -> list[tuple[int, int, int]]:
    out = []
    for e in (1, -1):
        w = (v[i] + e) % n
        if w not in v:
            out.append(v[:i] + (w,) + v[i + 1:])
    return out


class Cnf:
    def __init__(self) -> None:
        self.nvars = 0
        self.clauses: list[list[int]] = []

    def var(self) -> int:
        self.nvars += 1
        return self.nvars

    def add(self, clause: list[int]) -> None:
        self.clauses.append(clause)

    def at_most_one(self, xs: list[int]) -> None:
        """Sinz's sequential counter."""
        m = len(xs)
        if m <= 1:
            return
        s = [self.var() for _ in range(m - 1)]
        self.add([-xs[0], s[0]])
        for i in range(1, m - 1):
            self.add([-xs[i], s[i]])
            self.add([-s[i - 1], s[i]])
            self.add([-xs[i], -s[i - 1]])
        self.add([-xs[m - 1], -s[m - 2]])

    def exactly_one(self, xs: list[int]) -> None:
        self.add(list(xs))
        self.at_most_one(xs)


def build(n: int, d: int, start: tuple[int, int, int]) -> tuple[Cnf, int] | None:
    """The CNF, or None when some note set gets no variable at all (no step has a pattern
    that one of its labellings has): then no tour, without SAT."""
    total = comb(n, 3)
    chords = labelled_chords(n)
    pats = [start]
    for t in range(total - 1):
        i = (d * t) % 3
        p = list(pats[-1])
        p[(i - 1) % 3] ^= 1
        p[i] ^= 1
        pats.append(tuple(p))
    cnf = Cnf()
    x: list[dict[tuple[int, int, int], int]] = []
    for t in range(total):
        layer = {}
        for v in chords:
            if pattern(n, v) == pats[t] and (t > 0 or v[0] == 0):
                layer[v] = cnf.var()
        x.append(layer)
    for t in range(total):
        cnf.exactly_one(list(x[t].values()))
    for t in range(total - 1):
        i = (d * t) % 3
        back: dict[tuple[int, int, int], list[int]] = {w: [] for w in x[t + 1]}
        for v, var in x[t].items():
            succ = [x[t + 1][w] for w in moves(n, v, i) if w in x[t + 1]]
            cnf.add([-var] + succ)
            for w in moves(n, v, i):
                if w in back:
                    back[w].append(var)
        for w, var in x[t + 1].items():
            cnf.add([-var] + back[w])
    by_set: dict[frozenset[int], list[int]] = {}
    for t in range(total):
        for v, var in x[t].items():
            by_set.setdefault(frozenset(v), []).append(var)
    if len(by_set) < total:
        return None
    for xs in by_set.values():
        cnf.exactly_one(xs)
    return cnf, total


def write(cnf: Cnf, path: str, comments: list[str]) -> None:
    with open(path, "w", newline="\n") as f:
        for c in comments:
            f.write(f"c {c}\n")
        f.write(f"p cnf {cnf.nvars} {len(cnf.clauses)}\n")
        for cl in cnf.clauses:
            f.write(" ".join(map(str, cl)) + " 0\n")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--n", type=int, default=11)
    parser.add_argument("--out", default="out/sat11")
    args = parser.parse_args()
    n = args.n
    os.makedirs(args.out, exist_ok=True)
    starts = [p for p in itertools.product((0, 1), repeat=3) if sum(p) % 2 == n % 2]
    for d in (1, -1):
        for p in starts:
            name = f"rr{n}_d{d:+d}_p{''.join(map(str, p))}.cnf"
            built = build(n, d, p)
            if built is None:
                print(f"{name}: not written, some chords never get their gap pattern (no tour)")
                continue
            cnf, total = built
            write(cnf, os.path.join(args.out, name), [
                f"3 voices in turn on {n} notes: no round-robin tour of the {total} chords",
                f"step t moves voice {d}*t mod 3; first chord: voice 0 on note 0,"
                f" gap parities {''.join(map(str, p))}",
                "written by scripts/voice_turns_cnf.py (music-conjectures)"])
            print(f"{name}: {cnf.nvars} variables, {len(cnf.clauses)} clauses")


if __name__ == "__main__":
    main()
