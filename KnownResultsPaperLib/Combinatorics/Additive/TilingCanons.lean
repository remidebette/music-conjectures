module

public import PaperLib.Combinatorics.IntegerTiling.StandardSet
public import PaperLib.Combinatorics.IntegerTiling.Tijdeman
public import PaperLib.Combinatorics.IntegerTiling.RealMask
public import PaperLib.Analysis.Fourier.SpectralMeasure.TileSpectrum
public import KnownResults.Analysis.Fourier.ZModPeriodicSet
public import Mathlib.Analysis.Fourier.ZMod

/-!
# Rhythmic tiling canons, Vuza canons and the pulse cycle of 72 pulses

A *rhythmic tiling canon* on a pulse cycle of `n` pulses is a rhythm `A` (the pulses one voice plays)
and a set of entries `B` (when each voice comes in) such that every pulse is played by exactly
one voice: `A ⊕ B = ℤ/n`. This is PaperLib's `ZMod.IsTiling A B`
([`Defs.lean`](https://github.com/google-deepmind/formal-papers/blob/v4.36.0/PaperLib/Combinatorics/IntegerTiling/Defs.lean)),
used here as it is. A canon is *periodic* in a voice when that set is kept by a nonzero
transposition (`IsPeriodic`); on 12 pulses, a periodic set of notes is one of Messiaen's modes of
limited transposition (E. Amiot, *Music Through Fourier Space*, Springer 2016). A *Vuza canon* is
one where neither the rhythm nor the entries are periodic (`IsVuzaCanon`); a pulse cycle is *good*
when it has none (`IsGoodClock`: the Lean names keep the older word "clock"; the Hajós property of
the cyclic group).

## What is proved here

* `isTiling_vuzaRhythm_vuzaEntries`, `isVuzaCanon_seventytwo`, `not_isGoodClock_seventytwo`:
  a Vuza canon on 72 pulses, rhythm `{0, 8, 10, 18, 26, 64}` (6 onsets) and entries
  `{0, 3, 6, 12, 23, 27, 36, 42, 47, 48, 51, 71}` (12 voices), checked by the kernel
  (`decide +kernel`); `isVuzaCanon_seventytwo'` is the other one, entries
  `{0, 4, 5, 11, 24, 28, 35, 41, 47, 48, 52, 71}`. These are the two Vuza canons of ℤ/72 up to
  affine maps in E. Amiot, *Music Through Fourier Space*, Springer 2016,
  doi:10.1007/978-3-319-45581-5, p. 70 (Def 3.29 p. 68 for Vuza canons); the same
  pair ends §5 of E. Amiot, Gazette des mathématiciens 106 (2005),
  p. 10. The canons themselves go back to D. T. Vuza, *Supplementary sets and regular
  complementary unending canons*, Perspectives of New Music 29–31 (1991–93), in four parts
  (doi:10.2307/833429, 10.2307/833290, 10.2307/3090628, 10.2307/833054): the construction is
  Prop 2.2 of part 1, p. 34, and part 3, Example 7.11 pp. 120–122, builds by it a canon on 72
  pulses that becomes this one when both voices are multiplied by 7 and each is translated (our
  computation).
* `satisfiesT1_vuzaRhythm` … `satisfiesT2_vuzaEntries`: both voices of that canon meet the
  Coven–Meyerowitz conditions (T1) and (T2), from PaperLib's B1 and B2: the conditions say which
  rhythms tile, not whether a tiling can avoid periods.
* `tiles_iff_satisfiesT1_and_satisfiesT2`: a rhythm whose number of onsets has at most two prime
  factors tiles some pulse cycle of `n` pulses exactly when it meets (T1) and (T2). This is Coven and
  Meyerowitz, *Tiling the integers with translates of one finite set*, J. Algebra 212 (1999)
  161–174, doi:10.1006/jabr.1998.7628, arXiv math/9802122: Thm A p. 2 (T1 and T2 give a tiling),
  Thm B1 and B2 p. 2 (a tile meets T1, and T2 when its size has at most two prime factors);
  here in the cyclic form PaperLib proves. All of the
  proof is PaperLib's (`ZMod.IsTiling.satisfiesT1_left`,
  `ZMod.IsTiling.satisfiesT2_of_card_primeFactors_le_two`,
  `ZMod.isTiling_complementStandardSet_of_satisfiesT1_of_satisfiesT2`); PaperLib also has the
  forms on ℤ (`Finset.coven_meyerowitz_int_sufficient` and the two after it in
  [`IntegerBridge.lean`](https://github.com/google-deepmind/formal-papers/blob/v4.36.0/PaperLib/Combinatorics/IntegerTiling/IntegerBridge.lean))
  and the periodicity lemma (Newman; Coven–Meyerowitz Lemma 1.2 p. 3:
  `Int.exists_pos_periodic_of_isComplement_finset` in
  [`NewmanTijdeman.lean`](https://github.com/google-deepmind/formal-papers/blob/v4.36.0/PaperLib/Combinatorics/IntegerTiling/NewmanTijdeman.lean)).
  PaperLib is AI-written and agent-reviewed only: the statements used were read for this file.
* `not_isGoodClock_iff`, `isLeast_of_seventyTwoIsSmallest`: a pulse cycle is not good exactly when
  it has a Vuza canon; if every pulse cycle below 72 is good (`SeventyTwoIsSmallest`, stated), then
  72 is the least cycle length that is not.
* `isVuzaCanon_seventytwo_rhythm'`: the rhythm `{0, 8, 16, 18, 26, 34}` that Amiot pairs with
  the same entries on p. 67 also gives a Vuza canon.
* `vadd_eq_self_of_forall_cyclotomic_dvd`: `t` is a period of `B` when, at every frequency `ξ`
  with `t ξ ≠ 0`, the cyclotomic polynomial of the order of `ξ` divides the mask polynomial of `B`
  (Amiot's Thm 3.28; used again in `GoodClocks.lean`).
* `vadd_eq_self_of_cyclotomic_dvd`, `isGoodClock_prime_pow`: pulse cycles of `p^k` pulses are good,
  the rhythm or the entries repeating after `p^(k-1)` pulses. The proof: in a canon one voice's
  mask polynomial is divisible by `Φ_n` (PaperLib's `ZMod.IsTiling.cyclotomic_dvd_or`), so its
  Fourier transform vanishes at every unit (PaperLib's
  `ZMod.dft_setRealWeight_eq_zero_iff_cyclotomic_dvd`), so it lives on `pℤ/p^k`, and Amiot's
  Thm 3.28 (`ZMod.vadd_finset_eq_self_iff_dft` in `KnownResults`) gives the period. The result is
  the prime-power case of the good cyclic groups (Amiot 2016, Thm 3.30, `p^α` on the list; it
  follows from A. D. Sands, Acta Math. Acad. Sci. Hungar. 8 (1957), Thm 2 p. 69, and from Vuza,
  part 1, Thm 2.1 p. 33, whose proof in part 4, pp. 292–294, also works with Fourier transforms);
  this proof is ours, built from Amiot's Thm 3.28 and Coven–Meyerowitz.
* `isVuzaCanon_hundredEight`, `isVuzaCanon_hundredTwenty`: Vuza canons on 108 and 120 pulses, the
  next two bad orders, from Jedrzejewski's construction: for `n = p₁ p₂ n₁ n₂ n₃` with
  `gcd(n₁ p₁, n₂ p₂) = 1`, `S = p₂n₂n₃·{0..n₁−1} ⊕ p₁n₁n₃·{0..n₂−1}` tiles with
  `R = ({1..n₃−1} ⊕ B) ∪ A`, where `A = n₂n₃·{0..p₂−1} ⊕ p₂n₁n₂n₃·{0..p₁−1}` and
  `B = n₁n₃·{0..p₁−1} ⊕ p₁n₁n₂n₃·{0..p₂−1}` (Amiot 2016 p. 69; Gazette 106 p. 11, with a slightly
  different hypothesis). One operator in `R` is hard to make out in the book; the union above is
  our reading, and `scripts/canons.py --jedrzejewski` checks that
  it gives Vuza canons on 72, 108, 120, 144, 168, 180 and 200 pulses (with `n₃ ≥ 2`). Only the two
  instances are proved here, not the construction. Jedrzejewski's own statement (arXiv
  1304.6609v2, Thm 12 p. 4) is this one with the indices 1 and 2 exchanged:
  `KnownResultsPaperLib.Combinatorics.Additive.VuzaConstruction`. On 72 pulses it gives the rhythm
  `{0, 8, 16, 18, 26, 34}` with entries `{0, 1, 5, 6, 12, 25, 29, 36, 42, 48, 49, 53}`.
* A Mathlib-only version of the 72-pulse canon is in `KnownResults`
  (`ZMod.exists_isComplement_aperiodic_seventyTwo`).
* `isTiling_twelve`, `isPeriodic_twelve_entries`: a canon on 12 pulses, rhythm `{0, 2, 4}`,
  entries `{0, 1, 6, 7}`, whose entries repeat at the tritone (found by `scripts/canons.py`).

## Stated, not proved

* `HajosSandsClassification`: for `n > 1`, the pulse cycle of `n` pulses is good exactly when `n`
  is `p^α`, `p^α q`, `p² q²`, `p² q r` or `p q r s` for distinct primes; we write it as `n`
  dividing one of `p^k q`, `p² q²`, `p² q r`, `p q r s` (`IsHajosOrder`), the same list since a
  divisor of a listed order is listed. Amiot 2016, Thm 3.30 pp. 68–69, and Amiot,
  Gazette 106 (2005) p. 11, crediting G. Hajós, L. Rédei, N. G. de Bruijn and A. D. Sands.
  A. D. Sands, *On the factorisation of finite abelian groups*, Acta Math. Acad. Sci. Hungar. 8
  (1957) 65–86, doi:10.1007/BF02025232, completes the cyclic case: p. 65 gives `p^λ q`, `p q r`
  and their divisors as already known to be good and every other cyclic order as known to be bad
  (both with a footnote to de Bruijn 1953, p. 259); Thm 2 p. 69 (a factor with a prime-power
  number of elements forces a periodic factor) gives `p^α`, `p^α q`, `p q r` again (p. 73);
  Thm 3 p. 74, Thm 4 p. 75 and Thm 5 p. 78 prove `p² q²`, `p² q r`, `p q r s`. Its sequel (II,
  Acta Math. Acad. Sci. Hungar. 13 (1962) 153–169, doi:10.1007/BF02033634) treats non-cyclic
  groups and ends with the list of all good finite abelian groups (Thm 7 and the list, p. 169).
  The same classification of cyclic groups is Vuza's part 1, Thm 2.2 p. 33, proved without
  reference to that literature (the bad side by Prop 2.2 pp. 34–37, the good side in part 4,
  pp. 295–303). The bad orders begin 72, 108, 120, 144, 168, 180 (Amiot 2016 p. 69; OEIS
  A102562).
* `SeventyTwoIsSmallest`: every pulse cycle of 2 to 71 pulses is good (Amiot 2005, §6 pp. 10–11;
  Amiot 2016 p. 69; it follows from the classification, e.g. Vuza's Thm 2.2).
* `IsSpectral`, `FugledeOnClock`: Fuglede's question in one dimension, on a pulse cycle: a set
  tiles exactly when it is spectral (has as many frequencies as points, pairwise orthogonal on
  it). Kolountzakis and Matolcsi, *Algorithms for translational tiling*, J. Math. Music 3 (2009)
  85–97, doi:10.1080/17459730903040899: Thm 2.1 p. 5 decides (T1) and (T2) in time polynomial
  in the diameter, and p. 11 notes that the only non-periodic tilings of ℤ/72 have tiles of 6
  and 12.

## Łaba's theorem, from PaperLib

* `labaSpectral`, `isSpectral_of_isTiling_of_card_primeFactors_le_two`: (T1) and (T2) make a set
  of the pulse cycle spectral, so a rhythm that tiles and whose number of onsets has at most two
  prime factors is spectral. I. Łaba, *The spectral set conjecture and multiplicative properties
  of roots of polynomials*, J. London Math. Soc. 65 (2002) 661–671,
  doi:10.1112/S0024610702003149, arXiv math/0010169, Thm 1.5(i) and Cor 1.6(i) p. 3, stated
  there for finite sets of integers; ours, like PaperLib's, is the form on `ℤ/M`. The proof is
  PaperLib's:
  `ZMod.isSpectral_of_satisfiesT1_satisfiesT2` and `ZMod.IsTiling.isSpectral_of_satisfiesT2` in
  [`TileSpectrum.lean`](https://github.com/google-deepmind/formal-papers/blob/v4.36.0/PaperLib/Analysis/Fourier/SpectralMeasure/TileSpectrum.lean),
  which builds Łaba's dual spectrum (`ZMod.t2DualSpectrum`). PaperLib's `ZMod.IsSpectral` is our
  `IsSpectral` with the equation of sizes written the other way round
  (`isSpectral_iff_zmod_isSpectral`). The same file lifts tilings and spectra of `ℤ/M` to unions
  of unit intervals of `ℝ` (`MeasureTheory.isSpectralSet_intTileUnion_of_isTiling_of_satisfiesT2`),
  which is how the cyclic form meets Fuglede's question on the line. PaperLib is AI-written and
  agent-reviewed only: the statements used were read for this file.

Ours: the music names, the statements in Lean, the 12-pulse example and the proofs of the
small lemmas; the 72-pulse sets are the literature's.
-/

@[expose] public section

open scoped Pointwise

namespace TilingCanons

open ZMod

variable {n : ℕ}

/-- A set of pulses (or notes) is *periodic* when a nonzero transposition keeps it. -/
def IsPeriodic (A : Finset (ZMod n)) : Prop :=
  ∃ t : ZMod n, t ≠ 0 ∧ t +ᵥ A = A

/-- A *Vuza canon*: a rhythmic tiling canon `A ⊕ B = ℤ/n` with neither the rhythm `A` nor the
entries `B` periodic. -/
def IsVuzaCanon (A B : Finset (ZMod n)) : Prop :=
  IsTiling A B ∧ ¬ IsPeriodic A ∧ ¬ IsPeriodic B

/-- A pulse cycle of `n` pulses is *good* (its cyclic group has the Hajós property) when every
rhythmic tiling canon on it is periodic in the rhythm or in the entries. -/
def IsGoodClock (n : ℕ) : Prop :=
  ∀ A B : Finset (ZMod n), IsTiling A B → IsPeriodic A ∨ IsPeriodic B

/-- A pulse cycle is not good exactly when it carries a Vuza canon. -/
theorem not_isGoodClock_iff : ¬ IsGoodClock n ↔ ∃ A B : Finset (ZMod n), IsVuzaCanon A B := by
  constructor
  · intro h
    by_contra hne
    apply h
    intro A B hAB
    by_contra hper
    exact hne ⟨A, B, hAB, fun hA => hper (Or.inl hA), fun hB => hper (Or.inr hB)⟩
  · rintro ⟨A, B, hAB, hA, hB⟩ h
    rcases h A B hAB with h' | h'
    · exact hA h'
    · exact hB h'

/-! ### Coven–Meyerowitz, cyclic form (all of it PaperLib's) -/

/-- Coven–Meyerowitz Thm A, B1 and B2 (J. Algebra 212 (1999), p. 2), cyclic form: a rhythm whose
number of onsets has at most two prime factors tiles the pulse cycle exactly when it meets (T1) and
(T2). -/
theorem tiles_iff_satisfiesT1_and_satisfiesT2 [NeZero n] {A : Finset (ZMod n)}
    (hA : A.card.primeFactors.card ≤ 2) :
    (∃ B, IsTiling A B) ↔ SatisfiesT1 A ∧ SatisfiesT2 A :=
  ⟨fun ⟨_, h⟩ => ⟨h.satisfiesT1_left, h.satisfiesT2_of_card_primeFactors_le_two hA⟩,
    fun ⟨h1, h2⟩ => ⟨_, isTiling_complementStandardSet_of_satisfiesT1_of_satisfiesT2 h1 h2⟩⟩

/-! ### The Vuza canon on 72 pulses -/

/-- The rhythm of the Vuza canon on 72 pulses: 6 onsets. -/
def vuzaRhythm : Finset (ZMod 72) := {0, 8, 10, 18, 26, 64}

/-- The entries of the Vuza canon on 72 pulses: 12 voices. -/
def vuzaEntries : Finset (ZMod 72) := {0, 3, 6, 12, 23, 27, 36, 42, 47, 48, 51, 71}

/-- The entries of the second Vuza canon on 72 pulses (Amiot 2016 p. 70). -/
def vuzaEntries' : Finset (ZMod 72) := {0, 4, 5, 11, 24, 28, 35, 41, 47, 48, 52, 71}

/-- The rhythm Amiot pairs with the same entries on p. 67. -/
def vuzaRhythm' : Finset (ZMod 72) := {0, 8, 16, 18, 26, 34}

theorem card_vuzaRhythm : vuzaRhythm.card = 6 := by decide +kernel

theorem card_vuzaEntries : vuzaEntries.card = 12 := by decide +kernel

/-- Every pulse of the 72 is played by exactly one voice. -/
theorem isTiling_vuzaRhythm_vuzaEntries : IsTiling vuzaRhythm vuzaEntries := by
  rw [isTiling_iff_weightConv_setWeight, funext_iff]
  decide +kernel

theorem not_isPeriodic_vuzaRhythm : ¬ IsPeriodic vuzaRhythm := by
  unfold IsPeriodic
  decide +kernel

theorem not_isPeriodic_vuzaEntries : ¬ IsPeriodic vuzaEntries := by
  unfold IsPeriodic
  decide +kernel

theorem isVuzaCanon_seventytwo : IsVuzaCanon vuzaRhythm vuzaEntries :=
  ⟨isTiling_vuzaRhythm_vuzaEntries, not_isPeriodic_vuzaRhythm, not_isPeriodic_vuzaEntries⟩

theorem isVuzaCanon_seventytwo' : IsVuzaCanon vuzaRhythm vuzaEntries' := by
  refine ⟨?_, not_isPeriodic_vuzaRhythm, ?_⟩
  · rw [isTiling_iff_weightConv_setWeight, funext_iff]
    decide +kernel
  · unfold IsPeriodic
    decide +kernel

theorem isVuzaCanon_seventytwo_rhythm' : IsVuzaCanon vuzaRhythm' vuzaEntries := by
  refine ⟨?_, ?_, not_isPeriodic_vuzaEntries⟩
  · rw [isTiling_iff_weightConv_setWeight, funext_iff]
    decide +kernel
  · unfold IsPeriodic
    decide +kernel

/-- The pulse cycle of 72 pulses is not good. -/
theorem not_isGoodClock_seventytwo : ¬ IsGoodClock 72 :=
  not_isGoodClock_iff.mpr ⟨_, _, isVuzaCanon_seventytwo⟩

private theorem primeFactors_six : (6 : ℕ).primeFactors = {2, 3} := by
  rw [show (6 : ℕ) = 2 ^ 1 * 3 ^ 1 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
  decide

private theorem primeFactors_twelve : (12 : ℕ).primeFactors = {2, 3} := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
  decide

theorem satisfiesT1_vuzaRhythm : SatisfiesT1 vuzaRhythm :=
  isTiling_vuzaRhythm_vuzaEntries.satisfiesT1_left

theorem satisfiesT1_vuzaEntries : SatisfiesT1 vuzaEntries :=
  isTiling_vuzaRhythm_vuzaEntries.satisfiesT1_right

theorem satisfiesT2_vuzaRhythm : SatisfiesT2 vuzaRhythm :=
  isTiling_vuzaRhythm_vuzaEntries.satisfiesT2_of_card_primeFactors_le_two
    (by rw [card_vuzaRhythm, primeFactors_six]; decide)

theorem satisfiesT2_vuzaEntries : SatisfiesT2 vuzaEntries :=
  isTiling_vuzaRhythm_vuzaEntries.satisfiesT2_right_of_card_primeFactors_le_two
    (by rw [card_vuzaEntries, primeFactors_twelve]; decide)

/-! ### Vuza canons on 108 and 120 pulses (Jedrzejewski's construction) -/

/-- Rhythm of a Vuza canon on 108 pulses: Jedrzejewski's `S` with `p₁ = 2, p₂ = 3, n₁ = 2,
n₂ = 3, n₃ = 3` (computed by `scripts/canons.py --jedrzejewski`). -/
def vuzaRhythm108 : Finset (ZMod 108) := {0, 12, 24, 27, 39, 51}

/-- Its entries, Jedrzejewski's `R`. -/
def vuzaEntries108 : Finset (ZMod 108) :=
  {0, 1, 2, 7, 8, 9, 18, 37, 38, 43, 44, 54, 63, 72, 73, 74, 79, 80}

/-- Rhythm of a Vuza canon on 120 pulses: Jedrzejewski's `S` with `p₁ = 2, p₂ = 5, n₁ = 2,
n₂ = 3, n₃ = 2`. -/
def vuzaRhythm120 : Finset (ZMod 120) := {0, 8, 16, 30, 38, 46}

/-- Its entries, Jedrzejewski's `R`. -/
def vuzaEntries120 : Finset (ZMod 120) :=
  {0, 1, 5, 6, 12, 18, 24, 25, 29, 49, 53, 60, 66, 72, 73, 77, 78, 84, 97, 101}

theorem isVuzaCanon_hundredEight : IsVuzaCanon vuzaRhythm108 vuzaEntries108 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isTiling_iff_weightConv_setWeight, funext_iff]
    decide +kernel
  · unfold IsPeriodic
    decide +kernel
  · unfold IsPeriodic
    decide +kernel

theorem isVuzaCanon_hundredTwenty : IsVuzaCanon vuzaRhythm120 vuzaEntries120 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isTiling_iff_weightConv_setWeight, funext_iff]
    decide +kernel
  · unfold IsPeriodic
    decide +kernel
  · unfold IsPeriodic
    decide +kernel

theorem not_isGoodClock_hundredEight : ¬ IsGoodClock 108 :=
  not_isGoodClock_iff.mpr ⟨_, _, isVuzaCanon_hundredEight⟩

theorem not_isGoodClock_hundredTwenty : ¬ IsGoodClock 120 :=
  not_isGoodClock_iff.mpr ⟨_, _, isVuzaCanon_hundredTwenty⟩

/-! ### A periodic canon on 12 pulses -/

/-- Rhythm `{0, 2, 4}` (three onsets a whole step apart) with entries `{0, 1, 6, 7}`. -/
theorem isTiling_twelve : IsTiling ({0, 2, 4} : Finset (ZMod 12)) {0, 1, 6, 7} := by
  rw [isTiling_iff_weightConv_setWeight, funext_iff]
  decide +kernel

/-- The entries `{0, 1, 6, 7}` repeat at the tritone. -/
theorem isPeriodic_twelve_entries : IsPeriodic ({0, 1, 6, 7} : Finset (ZMod 12)) :=
  ⟨6, by decide, by decide +kernel⟩

/-! ### Pulse cycles of prime-power size are good -/

/-- The indicator of `B` with complex values, written as PaperLib writes it. -/
theorem indicator_eq_ofReal_setRealWeight [NeZero n] (B : Finset (ZMod n)) :
    (B : Set (ZMod n)).indicator (1 : ZMod n → ℂ) = Complex.ofReal ∘ setRealWeight B := by
  funext x
  by_cases hx : x ∈ B <;> simp [setRealWeight_apply, hx]

/-- `t` is a period of `B` when, at every frequency `ξ` with `t ξ ≠ 0`, the cyclotomic polynomial
of the order of `ξ` divides the mask polynomial of `B`. -/
theorem vadd_eq_self_of_forall_cyclotomic_dvd [NeZero n] {B : Finset (ZMod n)} {t : ZMod n}
    (h : ∀ ξ : ZMod n, t * ξ ≠ 0 →
      Polynomial.cyclotomic (n / Nat.gcd ξ.val n) ℤ ∣ setMaskPoly B) :
    t +ᵥ B = B := by
  rw [vadd_finset_eq_self_iff_dft]
  intro ξ hξ
  by_contra ht
  apply hξ
  have hg : Nat.gcd ξ.val n ∣ n := Nat.gcd_dvd_right _ _
  have hgpos : 0 < Nat.gcd ξ.val n := Nat.gcd_pos_of_pos_right _ (NeZero.pos n)
  have hd : n / Nat.gcd ξ.val n ∣ n := Nat.div_dvd_of_dvd hg
  have hd0 : n / Nat.gcd ξ.val n ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hg) hgpos).ne'
  have hmem : ξ ∈ gcdStratum n (n / (n / Nat.gcd ξ.val n)) := by
    rw [Nat.div_div_self hg (NeZero.ne n), mem_gcdStratum_iff]
  rw [indicator_eq_ofReal_setRealWeight]
  exact (dft_setRealWeight_eq_zero_iff_cyclotomic_dvd hd hd0 B hmem).mpr (h ξ ht)

/-- If `Φ_n` divides the mask polynomial of `B`, every `t` that kills the non-units is a period
of `B`. -/
theorem vadd_eq_self_of_cyclotomic_dvd [NeZero n] {B : Finset (ZMod n)}
    (hB : Polynomial.cyclotomic n ℤ ∣ setMaskPoly B) {t : ZMod n}
    (ht : ∀ ξ : ZMod n, Nat.gcd ξ.val n ≠ 1 → t * ξ = 0) : t +ᵥ B = B :=
  vadd_eq_self_of_forall_cyclotomic_dvd fun ξ hξ ↦ by
    rwa [show Nat.gcd ξ.val n = 1 from by_contra fun h ↦ hξ (ht ξ h), Nat.div_one]

/-- On a pulse cycle of `p^k` pulses (`k ≥ 1`) every canon repeats, in its rhythm or in its entries,
after `p^(k-1)` pulses. -/
theorem isGoodClock_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) : IsGoodClock (p ^ k) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  intro A B hAB
  have hM1 : p ^ k ≠ 1 := (Nat.one_lt_pow hk hp.one_lt).ne'
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)
  have ht0 : ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hle := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
    have hlt : p ^ (k - 1) < p ^ k := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  have ht : ∀ ξ : ZMod (p ^ k), Nat.gcd ξ.val (p ^ k) ≠ 1 →
      ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) * ξ = 0 := by
    intro ξ hg
    have hdvd : p ∣ ξ.val := by
      by_contra hnd
      apply hg
      have hc : Nat.Coprime p ξ.val := (Nat.Prime.coprime_iff_not_dvd hp).mpr hnd
      exact Nat.Coprime.pow_right k hc.symm
    obtain ⟨c, hc⟩ := hdvd
    calc ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) * ξ
        = ((p ^ (k - 1) * ξ.val : ℕ) : ZMod (p ^ k)) := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      _ = ((p ^ k * c : ℕ) : ZMod (p ^ k)) := by
          rw [hc, ← mul_assoc, ← pow_succ, hk1]
      _ = 0 := by
          rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rcases hAB.cyclotomic_dvd_or (dvd_refl _) hM1 with hA | hB
  · exact Or.inl ⟨_, ht0, vadd_eq_self_of_cyclotomic_dvd hA ht⟩
  · exact Or.inr ⟨_, ht0, vadd_eq_self_of_cyclotomic_dvd hB ht⟩

/-! ### Stated, not proved -/

/-- Orders of the good cyclic groups (Amiot 2016, Thm 3.30; Vuza 1991, part 1, Thm 2.2 p. 33,
which notes on the same page that the list is closed under divisors): divisors of `p^k q`,
`p² q²`, `p² q r` or `p q r s` for primes `p, q, r, s` (equal primes allowed: the forms then fall
into each other). -/
def IsHajosOrder (n : ℕ) : Prop :=
  ∃ p q r s k : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
    (n ∣ p ^ k * q ∨ n ∣ p ^ 2 * q ^ 2 ∨ n ∣ p ^ 2 * q * r ∨ n ∣ p * q * r * s)

/-- Hajós, de Bruijn, Rédei, Sands: the good cycle lengths are those of Hajós order (see the
module docstring). A pulse cycle of one pulse is left out: its only canon has no nonzero period. -/
def HajosSandsClassification : Prop :=
  ∀ n : ℕ, 1 < n → (IsGoodClock n ↔ IsHajosOrder n)

/-- Every pulse cycle of 2 to 71 pulses is good (Amiot, Gazette des mathématiciens 106 (2005), §6;
it follows from Vuza, Perspectives of New Music 29(2) (1991), Thm 2.2 p. 33). -/
def SeventyTwoIsSmallest : Prop :=
  ∀ n : ℕ, 1 < n → n < 72 → IsGoodClock n

/-- If every pulse cycle below 72 is good, 72 is the least cycle length with a Vuza canon. -/
theorem isLeast_of_seventyTwoIsSmallest (h : SeventyTwoIsSmallest) :
    IsLeast {m : ℕ | 1 < m ∧ ¬ IsGoodClock m} 72 := by
  refine ⟨⟨by norm_num, not_isGoodClock_seventytwo⟩, ?_⟩
  rintro m ⟨hm1, hm⟩
  by_contra hlt
  exact hm (h m hm1 (Nat.lt_of_not_le hlt))

/-- A set of pulses is *spectral* when it has as many frequencies as points, pairwise orthogonal
on it: for two distinct frequencies the sum of `e^{2πi a (l - l') / n}` over the set vanishes. -/
def IsSpectral [NeZero n] (A : Finset (ZMod n)) : Prop :=
  ∃ Λ : Finset (ZMod n), Λ.card = A.card ∧
    ∀ l ∈ Λ, ∀ l' ∈ Λ, l ≠ l' → ∑ a ∈ A, stdAddChar (a * (l - l')) = 0

/-- Fuglede's question on the pulse cycle of `n` pulses: the rhythms that tile are the spectral ones. -/
def FugledeOnClock (n : ℕ) [NeZero n] : Prop :=
  ∀ A : Finset (ZMod n), (∃ B, IsTiling A B) ↔ IsSpectral A

/-- Our cyclic form of Łaba's theorem (J. London Math. Soc. 65 (2002), Thm 1.5(i) p. 3): (T1)
and (T2) make a set spectral. -/
def LabaSpectral : Prop :=
  ∀ (n : ℕ) [NeZero n] (A : Finset (ZMod n)), SatisfiesT1 A → SatisfiesT2 A → IsSpectral A

/-! ### Łaba's theorem (all of it PaperLib's) -/

/-- Our `IsSpectral` is PaperLib's `ZMod.IsSpectral` (`TileSpectrum.lean`), whose equation of
sizes reads `A.card = L.card`. -/
theorem isSpectral_iff_zmod_isSpectral [NeZero n] (A : Finset (ZMod n)) :
    TilingCanons.IsSpectral A ↔ ZMod.IsSpectral A := by
  simp only [TilingCanons.IsSpectral, ZMod.isSpectral_iff, ZMod.isSpectralPair_iff]
  constructor <;> rintro ⟨Λ, hc, h⟩ <;> exact ⟨Λ, hc.symm, h⟩

/-- **Łaba's theorem**, cyclic form (J. London Math. Soc. 65 (2002), Thm 1.5(i) p. 3): (T1) and
(T2) make a set spectral. PaperLib's `ZMod.isSpectral_of_satisfiesT1_satisfiesT2`. -/
theorem labaSpectral : LabaSpectral := fun _ _ _ h1 h2 =>
  (isSpectral_iff_zmod_isSpectral _).mpr (ZMod.isSpectral_of_satisfiesT1_satisfiesT2 h1 h2)

/-- A rhythm that tiles the pulse cycle and meets (T2) is spectral (PaperLib's
`ZMod.IsTiling.isSpectral_of_satisfiesT2`). -/
theorem isSpectral_of_isTiling_of_satisfiesT2 [NeZero n] {A B : Finset (ZMod n)}
    (h : IsTiling A B) (hT2 : SatisfiesT2 A) : TilingCanons.IsSpectral A :=
  (isSpectral_iff_zmod_isSpectral A).mpr (h.isSpectral_of_satisfiesT2 hT2)

/-- A rhythm that tiles the pulse cycle, with a number of onsets that has at most two prime
factors, is spectral: Łaba 2002, Cor 1.6(i) p. 3, cyclic form (B2 of Coven–Meyerowitz gives
(T2)). -/
theorem isSpectral_of_isTiling_of_card_primeFactors_le_two [NeZero n] {A B : Finset (ZMod n)}
    (h : IsTiling A B) (hA : A.card.primeFactors.card ≤ 2) : TilingCanons.IsSpectral A :=
  isSpectral_of_isTiling_of_satisfiesT2 h (h.satisfiesT2_of_card_primeFactors_le_two hA)

/-- Both voices of the Vuza canon on 72 pulses are spectral. -/
theorem isSpectral_vuzaRhythm : TilingCanons.IsSpectral vuzaRhythm :=
  isSpectral_of_isTiling_of_satisfiesT2 isTiling_vuzaRhythm_vuzaEntries satisfiesT2_vuzaRhythm

end TilingCanons
