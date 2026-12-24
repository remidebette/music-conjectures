# Learning rhythmic canons that fill the cycle, and their spectra

Start here to learn two questions about a rhythm that turn out to have the same answer on 12, 16, 24,
36, 48, 72, 96 and 144 pulses: can voices playing it in canon strike every pulse once, and does it have a
*spectrum*? Alone, or with a tutor (a person or a program). What is known for which cycle is in
[`../problems/fuglede-dim-1.md`](../problems/fuglede-dim-1.md), and the results on canons are in
[`../known/tiling-canons.md`](../known/tiling-canons.md). Both are references, not introductions.

The sources:

- **CM**: E. M. Coven, A. Meyerowitz, *Tiling the integers with translates of one finite set*,
  J. Algebra 212 (1999), [arXiv:math/9802122](https://arxiv.org/abs/math/9802122).
- **Ł**: I. Łaba, *The spectral set conjecture and multiplicative properties of roots of polynomials*,
  J. London Math. Soc. 65 (2002), [arXiv:math/0010169](https://arxiv.org/abs/math/0010169).
- **MK**: R. D. Malikiosis, M. N. Kolountzakis, *Fuglede's conjecture on cyclic groups of order p^n q*,
  Discrete Analysis 2017:12, [arXiv:1612.01328](https://arxiv.org/abs/1612.01328).
- **KMSV**: G. Kiss, R. D. Malikiosis, G. Somlai, M. Vizer, *On the discrete Fuglede and Pompeiu
  problems*, Analysis & PDE 13 (2020), [arXiv:1807.02844](https://arxiv.org/abs/1807.02844).
- **A**: E. Amiot, *Music Through Fourier Space*, Springer 2016.

## For the tutor

- Take the steps in order. Each has an idea, something to play, where to read, the Lean file, and a
  question with its answer. Move on when the question is answered without help.
- Play first, name second: clap, or give each voice its own note on a piano, a guitar or pads.
- Read the docstring at the top of a Lean file before the proofs, and never ask the learner to read
  a proof.
- What something sounds like is for the learner to say. Nothing here claims it.
- Do not give the answer with the question.

Lean paths are from `KnownResultsPaperLib/Combinatorics/Additive/`. Pulses are numbered from 0, and
read round a *pulse cycle*: after the last pulse comes pulse 0 again.

## Step 1. A canon that fills the cycle

**Idea.** A *rhythm* is a set of pulses of the cycle, its onsets. In a *canon* several voices play the
same rhythm, each from its own entry. The rhythm *tiles* the cycle when some choice of entries strikes
every pulse exactly once: no silence, no collision.

**Play.** On 12 pulses, the rhythm 0 1 6 7 with voices entering at 0, 2 and 4. The voices play
0 1 6 7, then 2 3 8 9, then 4 5 10 11.

**Read.** A §3.2 (rhythmic canons). Lean: `IsTiling` in `TilingCanons.lean`.

**Question.** The rhythm 0 2 5 7 tiles 12 pulses with three voices. Where do they enter?
*Answer: at 0, 4 and 8 (0 2 5 7, 4 6 9 11, 8 10 1 3).*

## Step 2. A rhythm that does not

**Idea.** The number of onsets must divide the number of pulses, but that is not enough. Of the
three-onset rhythms on 12 pulses, six tile, up to a shift: 0 1 2, 0 1 5, 0 1 8, 0 2 4, 0 2 7 and 0 4 8.

**Play.** 0 2 7 with entries 0, 3, 6, 9. Then try to fill the cycle with 0 4 7. As pitches on the
note clock these are C D G and the C major triad: four transpositions of the first hold the twelve
notes once each, and no four major triads do.

**Read.** CM Thm A p. 2 gives conditions (T1) and (T2), read off the rhythm's polynomial, that make a
rhythm tile. Lean: `SatisfiesT1`, `SatisfiesT2` in `TilingCanons.lean`.

**Question.** Divide the onsets of 0 2 7 and of 0 4 7 by 3 and keep the remainders. What differs?
*Answer: 0 2 1, all different; 0 1 1, not. With entries 0, 3, 6, 9, different remainders are exactly
what makes a three-onset rhythm fill the cycle.*

## Step 3. Arrows that cancel

**Idea.** Choose a whole number d. Give each onset an arrow of length 1, turned by d times its place in
the cycle: pulse a of 12 points at a·d/12 of a full turn. For some d the arrows cancel: placed end to
end they come back to where they started.

**Play.** For 0 1 2 take d = 4: the arrows point at 0, 1/3 and 2/3 of a turn, and cancel. Tap the
three onsets once more, thinking of them as the three corners of a triangle.

**Read.** Ł p. 3 and the opening of MK. Lean: `sum_stdAddChar_neg_eq_zero_iff` in
`SpectralCoprimeFactor.lean` says that the arrows cancel exactly when one fixed polynomial, which
depends only on the order of d in the cycle, divides the rhythm's polynomial.

**Question.** For which d from 1 to 11 do the arrows of 0 1 2 cancel?
*Answer: 4 and 8 only.*

## Step 4. A spectrum

**Idea.** A rhythm of k onsets is *spectral* when there are k frequencies such that the difference of
any two of them is a d that cancels. Such a set is a *spectrum* of the rhythm. The waves of these
frequencies are then *orthogonal* on the rhythm: none can be mistaken, on the onsets alone, for a mix
of the others.

**Play.** 0 1 2 has the spectrum 0 4 8: its differences are 4 and 8. The rhythm 0 1 6 7 cancels at
1, 3, 5, 6, 7, 9 and 11, and is its own spectrum.

**Read.** Lean: `IsSpectral` in `TilingCanons.lean`, and `isSpectral_iff_zmod_isSpectral`.

**Question.** 0 2 5 7 cancels at 3, 6 and 9 only. Find a spectrum. And for 0 4 7, which never cancels?
*Answer: 0 3 6 9; none, since three frequencies would be needed.*

## Step 5. The same answer twice

**Idea.** On 12 pulses the rhythms that tile are the rhythms that are spectral: 29 up to a shift. That
the two always agree is *Fuglede's conjecture*, here for a cycle. It is proved here in Lean for every
cycle whose length has at most two different prime factors: 12, 16, 24, 36, 48, 72, 96, 144, 216 and so
on, for lengths `p^a·q·r` with `q` and `r` odd (30, 60, 42, 105, …), and for 90 = 2·3²·5. The
first length left out is 180 = 2²·3²·5, where only the rhythms of 15 onsets remain;
a computer search settles them, and the 21-onset rhythms of 252
(`notes/problems/fuglede-36q.md`).

**Play.** Choose any rhythm of 12 pulses. Look for entries that fill the cycle, then for a spectrum.

**Read.** Ł Cor. 1.6 p. 3 (p^k), MK Thm 1.2 p. 2 (p^n q) and KMSV Thm 2.6 p. 5 (p^n q²). Lean: `fugledeOnClock_sixteen` in
`SpectralPrimePower.lean`, `fugledeOnClock_twelve` and `fugledeOnClock_prime_pow_mul_prime` in
`SpectralPrimePowerMulPrime.lean`, `fugledeOnClock_seventyTwo` in
`SpectralPrimePowerMulPrimeSq.lean`. All p^a·q^b: S. Fan, G. Kiss, arXiv:2612.15147v1, Cor. 1.4 p. 3 (a
preprint), and `SpectralTwoPrimes.lean`. For the direction from tiling to spectral: `SpectralCanons.lean`.

**Question.** The empty rhythm is left out. Why must it be?
*Answer: with no onset it needs no frequency, so it is spectral; but it strikes nothing, so it does
not tile.*

## Step 6. The idea of the proof

**Idea.** Take a spectral rhythm A on p^k·q pulses, with spectrum B, and look for a tiling. Call i, from
1 to k, a *level* of A when the arrows cancel at the d of order p^i, and let m be the number of levels.

1. *A shorter cycle, when there is one.* If A repeats inside the cycle, or if all the frequencies of B
   leave the same remainder by p or by q, the question is the same one on a shorter cycle.
2. *Otherwise q divides the number of onsets.* This comes from comparing the onsets four at a time, at
   the corners of a rectangle with sides n/p and n/q, n being the number of pulses.
3. *One size.* Two frequencies of B with the same remainder by q must differ in a base-p digit at some
   level, so there are at most p^m of them for each remainder. And p^m divides the number of onsets. So
   there are exactly q·p^m onsets.
4. *Reflection.* A and B have the same number of levels. Exchanging the roles of rhythm and spectrum
   sends level i of B to level k + 1 − i of A, and does so inside each class of A modulo q at once. This
   gives (T1) and (T2), and these give a tiling, by CM Thm A.

These are steps of KMSV (Lemma 4.4 p. 12, Props 4.6 and 4.8 p. 13, Lemma 6.1 pp. 17–18), there for
p^n q² pulses, where step 2 leaves four cases to settle (§6 pp. 19–21). MK prove the case p^n q
differently (§5 pp. 9–14).

**Play.** On 12 = 2²·3 pulses, the six onsets 0 2 4 6 8 10, then their spectrum 0 1 2 3 4 5 as a rhythm.

**Read.** The outlines at the top of `SpectralPrimePowerMulPrime.lean` and `SpectralCoprimeFactor.lean`;
then the four cases in `SpectralPrimePowerMulPrimeSq.lean`.

**Question.** The orders 2 and 4 are the possible levels 1 and 2; they belong to d = 6 and d = 3. Which
level has 0 2 4 6 8 10, and which has 0 1 2 3 4 5?
*Answer: d = 3 cancels for the first (level 2) and d = 6 does not; d = 6 cancels for the second
(level 1) and d = 3 does not. The reflection sends 1 to 2 + 1 − 1 = 2.*

## Step 7. All cycles of p^a·q^b pulses

**Idea.** With a higher power of both primes the count of step 6 no longer gives the size. Fan and Kiss
keep less of the spectrum: only how many pairs of frequencies have a difference of each order. This
table is a *weight*, and it is enough.

1. *A weight survives.* When, among the onsets, one base-q digit is determined by the lower ones, that
   digit can be deleted, and the rhythm obtained has a weight on a cycle q times shorter. The weight need
   no longer come from a spectrum.
2. *A digit is determined.* When no simpler reduction applies, the rhythm meets every class modulo p·q,
   then modulo p·q², and so on, up to the first level that is missing for q. There the weight allows
   only one value of the digit.
3. *Down to a prime power.* Deleting digits ends on a cycle of p^a or q^b pulses, where counting is
   enough; (T1) and (T2) then climb back up.

**Read.** The outlines at the top of `SpectralTwoPrimes.lean`, `TwoPrimeWeightReduction.lean` and
`TwoPrimeWeightDigit.lean`.

**Question.** On 12 = 4·3 pulses, 0 3 6 9 leaves the remainders 0 0 0 0 by 3. Which digit is determined,
and what is left when it is deleted?
*Answer: the base-3 digit, always 0. What is left is 0 3 2 1 by 4: every pulse of a cycle of 4.*

## What stays open

- On the line, and on cycles of every length, Fuglede's question is open. The table in
  [`../problems/fuglede-dim-1.md`](../problems/fuglede-dim-1.md) says which lengths are settled and by
  whom.
- 72 is also the first length with a *Vuza canon*, where neither the rhythm nor the entries repeat
  inside the cycle (A pp. 67–70; `isVuzaCanon_seventytwo` in `TilingCanons.lean`). Both its voices are spectral
  (`isSpectral_vuzaRhythm`).
- What a spectrum sounds like, if it can be heard in a rhythm at all, is not claimed here.
