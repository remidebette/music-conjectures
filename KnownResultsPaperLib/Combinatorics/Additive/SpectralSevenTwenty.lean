module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyLinks
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat00
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat01
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat02
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat03
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat04
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat05
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat06
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat07
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat08
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat09
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat10
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat11
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat12
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat13
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat14
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat15
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat16
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat17
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat18
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat19
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat20
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat21
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat22
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat23
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat24
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat25
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat26
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat27
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat28
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat29
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat30
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat31
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat32
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat34
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTrees.Pat36
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralTwoPowOddPrimeSq

/-!
# Fuglede's conjecture on 720 pulses: the assembly

A nonempty rhythm on `720 = 2⁴ · 3² · 5` pulses tiles if and only if it is spectral, **if** the
statement `TilingCanons.EqualThirds720` holds: a spectral pair of 60 onsets, one side with 20 onsets in
each class modulo `3` and the other not, tiles on both sides. That statement is proved, with other means, in
`SpectralSevenTwentyEqualThirds.lean`, which has the theorem without the hypothesis.

* `TilingCanons.exists_isTiling_of_card_eq_sixty`: 60 onsets on 720 pulses, under that hypothesis.
* `TilingCanons.fugledeOnClock_sevenTwenty_of_equalThirds`: all the sizes, under that hypothesis.

**The proof for 60 onsets.** If one side does not tile, both places in base 3 are linked, and the numbers of
differences divisible by `3` and `9` are in one of 38 patterns (`SpectralSevenTwentyLinks.lean`). For
35 of them a case tree checked by the kernel ends the proof, in both orders. In the other three
`pairsDvd B 3 = 1200`: that is `EqualThirds720`.

**The other sizes** are those of `hasCommonComplement_of_forall_size`: `15 m` with `m ≤ 5`.
-/

@[expose] public section

namespace TilingCanons

open ZMod

/-- **The step that these case trees do not give.** In a spectral pair of 60 onsets, let `B` have 20 onsets in each
class modulo `3` (`1200 = 3 · 20²` pairs with a difference divisible by `3`), and `A` not. Then both sides
tile. It is a hypothesis in this file, proved as `TilingCanons.equalThirds720`. -/
def EqualThirds720 : Prop :=
  ∀ A B : Finset (ZMod 720), ZMod.IsSpectralPair A B → A.card = 60 →
    pairsDvd B 3 = 1200 → pairsDvd A 3 ≠ 1200 → (∃ C, IsTiling A C) ∧ ∃ C, IsTiling B C

/-- No spectral pair of 60 onsets on 720 pulses, one side of which does not tile, is in a pattern. -/
theorem not_inPattern_720 (hE : EqualThirds720) {A B : Finset (ZMod 720)}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = 60)
    (hnt : ¬ ((∃ C, IsTiling A C) ∧ ∃ C, IsTiling B C)) :
    ∀ p ∈ patterns720,
      ¬ InPattern p (pairsDvd A 3) (pairsDvd A 9) (pairsDvd B 3) (pairsDvd B 9) := by
  have hE' : pairsDvd B 3 = 1200 → pairsDvd A 3 = 1200 := fun hb =>
    by_contra fun ha => hnt (hE A B h hA hb ha)
  simp only [patterns720, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true, InPattern]
  exact ⟨SevenTwentyTrees.Pat00.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat01.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat02.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat03.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat04.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat05.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat06.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat07.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat08.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat09.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat10.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat11.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat12.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat13.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat14.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat15.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat16.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat17.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat18.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat19.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat20.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat21.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat22.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat23.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat24.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat25.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat26.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat27.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat28.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat29.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat30.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat31.false_of_bounds h hA hnt,
    SevenTwentyTrees.Pat32.false_of_bounds h hA hnt,
    fun hM => by have := hE' hM.2.1; lia,
    SevenTwentyTrees.Pat34.false_of_bounds h hA hnt,
    fun hM => by have := hE' hM.2.1; lia,
    SevenTwentyTrees.Pat36.false_of_bounds h hA hnt,
    fun hM => by have := hE' hM.2.1; lia⟩

/-- **60 onsets on 720 pulses**: a spectral rhythm tiles, under `EqualThirds720`. -/
theorem exists_isTiling_of_card_eq_sixty (hE : EqualThirds720) {A B : Finset (ZMod 720)}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = 60) : ∃ C, IsTiling A C := by
  by_contra hT
  obtain ⟨p, hp, hin | hin⟩ := exists_inPattern_of_not_isTiling (A := A) (B := B) h hA hT
  · exact not_inPattern_720 hE h hA (fun hC => hT hC.1) p hp hin
  · exact not_inPattern_720 hE h.symm (h.card_eq.symm.trans hA) (fun hC => hT hC.2) p hp hin

/-- The sizes other than 60 on 720 pulses. -/
theorem exists_isTiling_of_card_ne_sixty {A B : Finset (ZMod (2 ^ 4 * 5 * 3 ^ 2))} (hA0 : A.Nonempty)
    (h : ZMod.IsSpectralPair A B) (hA : A.card ≠ 60) : ∃ C, IsTiling A C := by
  refine HasCommonComplement.exists_isTiling (hasCommonComplement_of_forall_size Nat.prime_five
    Nat.prime_three (by norm_num) (by norm_num) (by norm_num) fun v m hv0 hv hm0 hm hc => ?_) hA0 h
  obtain rfl : v = 1 := by lia
  have hm5 : m ≤ 5 := by lia
  have hB : B.card = A.card := h.card_eq.symm
  interval_cases m
  · exact absurd rfl hm0
  · exact hasCommonComplement_of_card_eq_prime_mul_prime Nat.prime_five Nat.prime_three
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  · exact hasCommonComplement_of_card_eq_mul_mul (p := 2) (q := 3) (r := 5) (a := 4) (b := 2)
      (c := 1) (by norm_num) Nat.prime_two Nat.prime_three Nat.prime_five (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [hc]; norm_num)
  · exact hasCommonComplement_of_dvd_card (p := 2) (a := 4) (r := 45) (by norm_num) Nat.prime_two
      (by norm_num) (by rw [hc]; norm_num)
  · exact absurd (hB.symm.trans hc) hA
  · -- 75 points would be different modulo 45
    exfalso
    have : NeZero (2 ^ 4 * 45) := ⟨by norm_num⟩
    have hinj : Set.InjOn (fun b : ZMod (2 ^ 4 * 45) => b.val % 45)
        (B : Finset (ZMod (2 ^ 4 * 45))) := fun b hb b' hb' hbb =>
      eq_of_mod_eq_of_not_dvd_card (p := 2) (k := 4) (m := 45) (A := B) (B := A) Nat.prime_two
        (by norm_num) h.symm (by rw [hc]; norm_num) hb hb' hbb
    have hle := Finset.card_le_card_of_injOn (t := Finset.range 45) _
      (fun b _ => by simpa using Nat.mod_lt _ (by norm_num)) hinj
    rw [Finset.card_range] at hle
    exact absurd (hc ▸ hle) (by norm_num)

/-- **Fuglede's conjecture on 720 pulses**, under `EqualThirds720`. -/
theorem fugledeOnClock_sevenTwenty_of_equalThirds (hE : EqualThirds720) : FugledeOnClock 720 := by
  refine fugledeOnClock_of_spectral_of_sq ?_ fun A B hA0 h => ?_
  · exact card_sq_primeFactors_pow_two_mul_prime_mul_prime_pow_le (a := 4) (p := 5) (q := 3) (b := 2)
      Nat.prime_five Nat.prime_three
  · by_cases hA : A.card = 60
    · exact exists_isTiling_of_card_eq_sixty hE h hA
    · exact exists_isTiling_of_card_ne_sixty (A := A) (B := B) hA0 h hA

end TilingCanons
