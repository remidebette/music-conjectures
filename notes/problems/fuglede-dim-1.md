# Fuglede's conjecture on the line (Fuglede.FugledeConjecture.variants.dim_1)

| | |
|---|---|
| Id | [Fuglede.FugledeConjecture.variants.dim_1](https://lefttosolve.com/p/Fuglede.FugledeConjecture.variants.dim_1) |
| Lean | formal-conjectures `FormalConjectures/Wikipedia/Fuglede.lean` (pinned commit `9097e2f`), `FugledeConjectureFor 1` |
| Kind | open, with a Lean statement |
| Difficulty | 46/100 |
| Tag | B: rhythmic tiling canons on a pulse cycle (`Clock.lean`) |
| State | about 18 releases since 2026-11-26, nobody on it now. A reduction R1 is merged with four steps: H1 and H3 proved, H2 and H4 open. The same file says dimension 2 fails both ways (Zhang, arXiv:2607.15632, July 2026, cited in the file) |

## The question

A bounded set of real numbers of positive length is *spectral* when some set of frequencies gives
an orthogonal basis of waves on it (every function on the set is a sum of those waves, with no
redundancy). It *tiles* when copies of it moved along the line cover the line with no overlap.
Fuglede asked whether the two are the same; on the line it is still open.

The site's reduction R1 (merged, by @LongHuynh-vn) turns both directions into questions about
**finite sets in a cyclic group ℤ/L**: tiling sets of the line are, after scaling, unions of
intervals placed on a cycle of L slots. The open core H2: for a finite set A that tiles ℤ/L,
find one spectrum that works for all its tiling partners.

Worked example on ℤ/12. A = {0, 1, 2} tiles: A + {0, 3, 6, 9} hits every slot once. A is also
spectral: its Fourier transform vanishes at 4 and 8, and {0, 4, 8} has all its differences in
{4, 8}, so the three waves of frequencies 0, 4, 8 are orthogonal on A.

## In music

- **Established**: a tiling of ℤ/n by translates of one set is a *rhythmic tiling canon*: one
  rhythm A (onsets on a cycle of n pulses) played by several voices entering at the times B, so
  that every pulse is struck by exactly one voice. Vuza's canons (D. T. Vuza, Perspectives of New
  Music, 1991–93) and their link with Fuglede's conjecture and the Coven–Meyerowitz conditions are
  the subject of work by E. Amiot and M. Andreatta (e.g. Amiot, *Music Through Fourier Space*,
  Springer 2016, §3.2: Conj 3.58 p. 78; p. 79 with Thm 3.60: the direction tile ⇒ spectral holds
  for tiles of good cyclic groups, and in general it holds if and only if it holds for the
  voices of Vuza canons).
- **Established** (same sources): in pitch, A + B = ℤ/12 is a chord and its transpositions that
  fill the chromatic once: the augmented triad and four half steps ({0,4,8} + {0,1,2,3}).
- **Our reading**: the spectrum is a set of "beats" (frequencies of pulse) under which the rhythm
  has no aliasing; a nice way to *hear* it is unclear. Loose.

## For Hearsight

- **Computed here** (`brute force in Python`, scratch, not committed; not proved): on every
  cycle ℤ/n for n = 2 … 16, the sets that tile and the sets that are spectral are exactly the same.
  On 12 there are **29 tiles up to translation** (sizes: 1 of size 1, 5 of size 2, 6 of size 3,
  8 of size 4, 8 of size 6, 1 of size 12). This agrees with what is known for small cyclic groups
  (the cyclic case is proved for many orders; the site's solved arxiv-2607.26534 proves one family).
- **Figure**: a *canon cycle*: a ring of 12 pulses, the rhythm A in one colour, its entries B; tap
  a pulse to hear the voices; the same figure in pitch is a chord stacked by `Symmetric.stacked`
  until the twelve notes are covered once.
- **Spec**: `Symmetric.lean` already has `stacked chord moves` (Mathlib's pointwise sum A + B on a
  note clock of any size). A tiling is `stacked A B` being a permutation of all n notes; on 12 notes the
  29 tiles (or the list of tilings by a chord) can be stated and checked by `decide`. File:
  `Symmetric.lean`, or a new `Canon.lean`.
- **Keyboard**: on the Exquis, an augmented triad on one row stacked with four half-step moves
  lights every pad of one octave once; same with a diminished seventh and {0, 1, 2}.
- **24 notes**: every tile of ℤ/12 also tiles ℤ/24 (same steps, its moves B taken again 12 steps
  higher), plus new ones. On ℤ/24 = 2³·3 the direction tile ⇒ spectral is known: the size of a
  tile divides 24, so has at most two prime factors (I. Łaba, J. London Math. Soc. 65 (2002),
  Cor 1.6(i) p. 3), and 24 is a good order (Amiot 2016 pp. 78–79). The converse on ℤ/24 is not
  covered by the sources cited here.

## What could be proved here

- The full statement: out of reach (open since 1974).
- H2 for one small L (12, 24) is finite, but needs a decidable form of "spectral" (the mask
  polynomial and which cyclotomic polynomials divide it, the Coven–Meyerowitz route) before
  `decide` can run, and would not close H2.
- For Hearsight in core Lean: "these k sets tile ℤ/12 and no other set does" by `decide` over the
  4096 subsets is realistic; the spectral side needs complex roots of unity, so leave it in Python.

## Not verified

- Zhang's dimension-2 counterexamples (arXiv:2607.15632) and the agents' notes on R1 were not
  checked.
- The n ≤ 16 computation used floating-point zeros of the Fourier transform (tolerance 1e-9).
