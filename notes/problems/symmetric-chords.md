# Which chords have all their notes interchangeable? (symmetric-chords)

| | |
|---|---|
| Id | ours; not found on Left to Solve or in formal-conjectures (searched 2026-12-17) |
| Lean | `MusicConjectures/Paths/SymmetricChords.lean` (`SymmetricChords.PrimeChordConjecture`) |
| Kind | open |
| Tag | B: chords, and the triad graph of P, L, R |
| State | proved for 3 notes; 5 notes should follow from a published classification; open from 7 |

## The general problem

Join each transposition of a chord `S` on `n` notes to the notes it contains. The graph is
*arc-transitive* when its symmetries carry any step along an edge to any other, so that no note of
the chord plays a special part. Which chords have such a graph? More generally, which Cayley graphs of
dihedral groups are arc-transitive? A complete list is not known ([arXiv:2604.04366](https://arxiv.org/abs/2604.04366)
says so in 2026). For Cayley graphs of cyclic groups it is: Kovács and Li,
`KnownResultsPaperLib/Combinatorics/CirculantList.lean`.

Asking for a list is not a statement that can be proved or refuted, so we conjecture one for a
prime number of notes.

## The conjecture

Let `p` be prime and `S` a chord of `p` notes whose intervals generate all `n` notes. If its graph is
arc-transitive, then

- an affine map `x ↦ r x + t` goes round the `p` notes of the chord (this is always enough, proved:
  `IsAffineOrbit.isArcTransitive`), or
- `n = (p + 1) r` with `r` a divisor of `p − 1`, or
- `n = 1 + q + ... + q^m` and `p = 1 + q + ... + q^(m−1)`, with `q` a prime power and `m ≥ 2`.

So for each `p` only finitely many `n` are exceptional.

Example: `{0, 1, 4}` on 13 notes. The map `x ↦ 3x + 1` goes `0 → 1 → 4 → 13 = 0`.

**Why a prime number.** With a composite number of notes there are more reasons. A chord may be a
product: on 28 notes, the product of a symmetric chord of 3 notes on 7 and one of 2 notes on 4 has 6
notes. Multiplying an exceptional chord by `{0, 1}` on `l` notes, `l` coprime to `n`, gives infinitely
many exceptions. We have no statement to propose there.

## What supports it

- **3 notes**: proved (`primeChordConjecture_three`), from D. Marušič and T. Pisanski, Croat. Chem.
  Acta 73 (2000) 969–981, Theorem 1 (`KnownResults/Combinatorics/Graph/ArcTransitiveHaar.lean`).
- **5 notes**: I. Antončič, A. Hujdurović, K. Kutnar, J. Algebraic Combin. 41 (2015) 643–668,
  [doi:10.1007/s10801-014-0548-z](https://doi.org/10.1007/s10801-014-0548-z), classify the graphs, with
  seven exceptions (they include graphs that are not of our kind). The comparison is not done.
- **Any prime**: A. Devillers, M. Giudici, W. Jin, "Arc-transitive bicirculants",
  [arXiv:1904.06467](https://arxiv.org/abs/1904.06467), Corollary 6.1, p. 19: such a graph is a normal
  cover of one in a short list. Which covers occur is not said: that is what the conjecture adds.
- **Computed, not proved** (`scripts/symmetric_chords.js`, then `scripts/symmetric_chords.py`): no
  counterexample, and every exceptional `n` in the range has a chord.

| Notes | `n` up to | Exceptional `n` found | Allowed by the conjecture |
|---|---|---|---|
| 3 | 200 | 4, 8 (7 is also affine) | 4, 7, 8 |
| 5 | 100 | 6, 12, 21, 24 | 6, 12, 21, 24 |
| 7 | 49 | 8, 15, 16, 24, 48 | 8, 15, 16, 24, 48 |
| 11 | 26 | 12, 24 | 12, 24, 60, 120 |
| 13 | 28 | 14, 28 | 14, 28, 40, 42, 56, 84, 168 |

## A possible way to a proof

The symmetries that fix a vertex permute its `p` neighbours, and `p` is prime, so by a theorem of
Burnside they act 2-transitively or as affine maps modulo `p`. In the first case the graph is
2-arc-transitive, and W. Jin, "Two-arc-transitive bicirculants",
[arXiv:2211.14520](https://arxiv.org/abs/2211.14520), lists those; the exceptional `n` should be read off
that list. What would be left is to show, in the second case, that the `n` transpositions form a
normal subgroup. None of this is checked.
