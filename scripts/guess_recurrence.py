# /// script
# requires-python = ">=3.11"
# ///
"""Guess a linear recurrence with constant coefficients for a list of integers, exactly.

For each order d = 1, 2, ... it solves, in rational numbers (fractions, no rounding), for
c_1 .. c_d with a(n) = c_1 a(n-1) + ... + c_d a(n-d), from the first 2d terms after the start;
the guess is reported only if it then predicts every further term, and the number of terms it
predicted beyond those used to fit is printed. A guess that predicts few terms is weak
evidence; one that predicts none is no evidence at all. Option --const also allows a constant
term (a(n) = ... + c_0).

Guessing, not a proof.

Usage:
    uv run scripts/guess_recurrence.py 13 18 44 84 137 270 506 880
    uv run scripts/guess_recurrence.py --skip 2 ...   # ignore the first 2 terms
    uv run scripts/guess_recurrence.py --stride 2 ... # each parity class separately
"""

from __future__ import annotations

import argparse
from fractions import Fraction


def solve(rows: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction] | None:
    """Gaussian elimination over Q; None if the system is singular."""
    n = len(rows)
    a = [row[:] + [r] for row, r in zip(rows, rhs)]
    for col in range(n):
        piv = next((i for i in range(col, n) if a[i][col] != 0), None)
        if piv is None:
            return None
        a[col], a[piv] = a[piv], a[col]
        for i in range(n):
            if i != col and a[i][col] != 0:
                f = a[i][col] / a[col][col]
                a[i] = [x - f * y for x, y in zip(a[i], a[col])]
    return [a[i][n] / a[i][i] for i in range(n)]


def guess(seq: list[int], const: bool = False, max_order: int | None = None):
    """Least order d with a recurrence fitted on 2d (+1 with const) terms that predicts all the
    rest. Returns (d, coefficients, terms used, terms predicted) or None."""
    s = [Fraction(x) for x in seq]
    top = max_order or (len(s) - 1) // 2
    for d in range(1, top + 1):
        unknowns = d + (1 if const else 0)
        first = d  # first index with d terms before it
        if first + unknowns > len(s):
            break
        rows, rhs = [], []
        for n in range(first, first + unknowns):
            rows.append([s[n - j] for j in range(1, d + 1)] + ([Fraction(1)] if const else []))
            rhs.append(s[n])
        c = solve(rows, rhs)
        if c is None:
            continue
        used = first + unknowns
        ok = all(
            sum(c[j - 1] * s[n - j] for j in range(1, d + 1)) + (c[d] if const else 0) == s[n]
            for n in range(used, len(s))
        )
        if ok:
            return d, c, used, len(s) - used
    return None


def show(label: str, seq: list[int], const: bool) -> None:
    g = guess(seq, const)
    if g is None:
        print(f"{label}: no recurrence fitted on 2d terms predicts the rest ({len(seq)} terms)")
        return
    d, c, used, pred = g
    cs = ", ".join(str(x) for x in c)
    print(f"{label}: order {d}, coefficients [{cs}], fitted on {used} terms, "
          f"predicts {pred} more" + ("  (NO EVIDENCE)" if pred == 0 else ""))


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("terms", type=int, nargs="+")
    p.add_argument("--skip", type=int, default=0)
    p.add_argument("--stride", type=int, default=1)
    p.add_argument("--const", action="store_true")
    a = p.parse_args()
    seq = a.terms[a.skip:]
    if a.stride == 1:
        show("whole", seq, a.const)
    else:
        for r in range(a.stride):
            show(f"class {r} mod {a.stride}", seq[r::a.stride], a.const)


if __name__ == "__main__":
    main()
