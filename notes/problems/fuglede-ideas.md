# Fuglede on pulse cycles: ideas tried, and what became of each

A record of the statements that were tried for "a spectral rhythm tiles" on a pulse cycle, with a verdict for each, so
that none is tried twice without a new ingredient. Nothing here is in Lean unless a file is named. The arguments written
out below were checked by programs on small lengths; they are not a substitute for a proof in Lean.

Words. A **pulse cycle** is the `N` pulses of a loop, the cyclic group `ℤ/N`. A **rhythm** is a set `A` of onsets on
it. Its **mask polynomial** is the sum of `x^a` over its onsets. A **zero order** of a set is a divisor `d > 1` of `N`
whose cyclotomic polynomial `Φ_d` divides its mask polynomial. `S(L)` is the set of prime powers that are zero orders
of `L`. `(A, L)` is a **spectral pair** when `L` has as many elements as `A` and every difference of two elements of
`L` has, as its order in `ℤ/N`, a zero order of `A`. (T1) and (T2) are the conditions of E. M. Coven and
A. Meyerowitz, *Tiling the integers with translates of one finite set*, J. Algebra 212 (1999), p. 2.

The state of the problem, and the Lean files, are in `fuglede-dim-1.md` and `fuglede-single-prime.md`.

## A condition on pairs of onsets

**(W).** `(A, L)` a spectral pair on `N` pulses. For every two onsets `a ≠ a'` of `A`, let `e` be the order of
`a - a'` in `ℤ/N`. Then some prime `q` dividing `e` has its whole power in `e` (the `q^b` with `q^b ∣ e` and
`q^(b+1) ∤ e`) in `S(L)`.

**(W) gives a tiling.** Write `ℤ/N` as the product of the `ℤ/q^E` over the primes `q` of `N`, and write the numbers
of `ℤ/q^E` in base `q`: a number whose lowest non-zero digit is at place `j` has order `q^(E-j)`. Let `C_q` be the
numbers with digit 0 at every place `j` with `q^(E-j)` in `S(L)`, and `C` the product of the `C_q`. A difference of
two elements of `C` has an order none of whose whole prime-power parts is in `S(L)`. By (W) no non-zero difference of
`A` is a difference of `C`, so the sums `a + c` are all different. `C` has `N / ∏ q` elements, the product over the
prime powers `q^b` of `S(L)`. For a nonempty `L`, the product of the `Φ_{q^b}(1) = q` over `S(L)` divides the size of
`L` (the mask polynomial is monic times these factors, evaluated at 1), so `A` has at least `∏ q` onsets and `A + C`
has at least `N` elements: it is all of `ℤ/N`. So `A` tiles with `C`, and `L` satisfies (T1).

**What (W) is.**
- It is stronger than "spectral implies tiles": it names the complement, built from `L` alone.
- For one pair it says: `Φ_e` divides the mask polynomial of `L`, hence `Φ` of a whole prime-power part of `e` does
  too. This is a converse of (T2), only for the orders that occur as differences of a rhythm with spectrum `L`.
- "That occur as differences" cannot be dropped. On 30 pulses `L = {0, 1, 2, 4, 28}` has the zero orders 5 and 6 and
  neither 2 nor 3; the rhythm `{0, 6, 12, 18, 24}` has this spectrum and its differences have order 5 only. So (W) is
  a statement on the pair, and no test of `L` alone gives it.
- Conversely, if `A` tiles with `C`, then (W) holds, by the theorem of A. D. Sands on the gcds of differences in a
  tiling (*On Keller's conjecture for certain cyclic groups*, Proc. Edinburgh Math. Soc. 22 (1979) 17-21; the theorem
  number is to be added). So (W) is equivalent to "`A` tiles with `C`".

**Two primes.** When `N` has at most two primes, (W) follows from known results. The mirror law
(`SpectralMirror.lean`) says that `q^b` is in `S(L)` exactly when `q^(E-b+1)` is in `S(A)`, so `C` is the standard
complement of `A` of Coven and Meyerowitz; a spectral rhythm tiles there, hence has (T1) and (T2) (Theorem B2, p. 2),
hence tiles with the standard complement (Theorem A, p. 2, and its proof); then Sands' theorem gives (W).

**Three primes or more.** (W) contains "spectral implies (T1) for the spectrum" and the mirror law, the two walls met
everywhere else. It is a clean form of the target, one test per pair, and not an easier one.

**Checked by program.** Every spectral pair (rhythm and spectrum containing 0, at most 20,000 spectra per rhythm) on
6, 10, 12, 14, 15, 18, 20, 21, 22, 24, 26 and 28 pulses, sizes up to 10 on 30 pulses and up to 9 on 36 pulses: no
failure of (W). On these lengths every spectral rhythm is known to tile, so this does not reach the open case.

## Statements that are still alive, with no proof

- **A bound in cosets.** For a divisor `h` of `N`, a coset of the subgroup of order `h` holds at most `T_h(L)` onsets
  of `A`, where `T_h(L)` is the product, over the primes `q`, of `q` to the number of `j` with `q^j ∣ h` and `q^j`
  in `S(L)`. No failure in 61,077 tests (every `N ≤ 36`, and 40 to 72). At `h = N / p`, for a prime `p` that occurs
  once, it says that the classes of `A` modulo `p` have equal sizes; at `h = N` it is "spectral implies (T1)". The
  first open case is `h = q^b r` with `r` not a zero order of `L`.
- **Half.** If the classes of `A` modulo a prime `p` that occurs once do not have equal sizes, no set of frequencies
  orthogonal for `A` has more than half the size of `A`. The worst ratios found: 1/2 for `p = 2`, 5/11 for odd `p`;
  the rhythms that reach them are unions of two subgroups of coprime orders.
- **Opposite of a spectrum.** Every rhythm `A` tested had a set `B`, all of whose differences have orders outside the
  zero orders of `A`, with at least `N / |A|` elements, and exactly `N / |A|` only when `A` tiles. Every rhythm on 12
  to 24 pulses. A guess stronger than the conjecture.
- **Built by three moves.** Every spectral rhythm on at most 72 pulses is built from single onsets by repeating
  (adding a subgroup), layering (a union of shifted copies in different cosets) and, only for the six rhythms of
  Vuza type on 72 pulses, interleaving.
- **Unused zero orders.** A spectrum can have zero orders that no rhythm with that spectrum uses as a difference (36
  cases). A method that takes the zero orders of `L` as the allowed differences of `A` works with too large a set.

## Statements that died, and why

- **Each prime-power level is a zero order of the rhythm or of its spectrum.** False on 12 pulses. What holds is the
  mirror law.
- **The spectrum alone gives the standard complement.** False on 30 pulses (`L = {0, 1, 2, 4, 28}` above).
- **A spectral pair in which nothing repeats exists only on lengths of Vuza type, so an induction on repetitions
  would do.** On 900 pulses there is a spectral pair of 30 onsets where neither side repeats nor lies in a coset; the
  same recipe works for every `p² q² r²`.
- **What the known steps leave is a thin family.** It is not: on `2^10 · 3^6 · 5^4` pulses, 229 of the 385 sizes are
  left. The sizes left follow an exact rule in the co-size `m = N / k`: `N` has at least three primes, every odd
  prime of `N` divides `k`, `m` is not a prime power, and for every odd prime `p` the part of `m` prime to `p` is at
  least `p` (`scripts/fuglede_next_lengths.py`).
- **A counterexample among rhythms with few non-zero Fourier coefficients**, on lengths with three squared primes up
  to 2700 pulses: none found.
- **Reading the pair modulo a prime above `p`.** Pairs exist that pass this test and are not spectral (24 pulses,
  `A = {0, 4, 12}`, `L = {0, 6, 12}`): the test sees the class sizes modulo `p` only.
- **The rank of the reduced matrix.** It follows from the statement to prove and gives, alone, only "no class above
  `2k/p`".
- **Frobenius and short sums of roots of unity.** They give the facts that the Galois group gives, nothing more; "a
  class is full or empty" is false on 20 pulses.
- **The published proofs for three primes** close by counting `|A| = |L|`, induction on subgroups and inequalities
  between the primes; none of their lemmas gives the bound in cosets.
- Further verdicts on the step for a prime that occurs once are in `fuglede-single-prime.md`.

## Proved on paper, for a prime `p` that occurs once (`N = p M`, `p ∣ k`)

These are small and were checked against programs; several are now covered by the Lean files on the same step.

- The classes of `A` modulo `p` have equal sizes when `M` is a prime power.
- They have equal sizes when every prime power dividing the part of `M` prime to one prime `q` is a zero order of
  `L`. For 720 pulses: when 3 and 9, or 2, 4, 8 and 16, are zero orders of `L`.
- Some class is empty exactly when there is a spectral pair of size `k` on `M` pulses. So the classes are all nonempty
  when `k = p` on every `M` where spectral rhythms tile.
- In a counterexample every class that is not a smallest one has at least `p` onsets.
- (Largest part of `A` in a coset of order `h`) × (largest part of `L` in a coset of order `N / h`) ≤ `k`.

## The obstacle, in one sentence

Two onsets of one class can differ by a mixed order `q^i r^j`; that order being a zero order of `L` says nothing on
`q^i` or `r^j` alone, and every local argument stops there. On 30 pulses the five onsets `{0, 2, 5, 8, 10}` have the
single zero order 6, and the pair of frequencies `{0, 25}` is orthogonal for them although no set of five is: only the
count `|A| = |L|` excludes it.
