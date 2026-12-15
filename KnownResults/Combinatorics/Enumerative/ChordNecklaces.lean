module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination

/-!
# Counting chord types and necklaces up to transposition (Burnside's lemma)

Two chords on an `n`-note clock are equivalent up to transposition (two binary rhythms of `k`
onsets on a pulse cycle of `n` pulses are the same necklace) when one is `t +ᵥ s` for some
`t : ZMod n`. By Burnside's lemma (`MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`),
`n` times the number of transposition classes of `k`-note chords equals

`∑ d ∈ n.divisors, if d ∣ k then φ d * (n / d).choose (k / d) else 0`

(`ChordNecklaces.mul_transpositionClassCount`), because a transposition of additive order `d`
permutes `ZMod n` in `n / d` coset cycles of length `d` (`AddSubgroup.zmultiples t`) and fixes a
`k`-note chord iff the chord picks `k / d` of those cosets (possible only when `d ∣ k`), while
there are `Nat.totient d` shifts `t` of order `d` (`IsAddCyclic.card_addOrderOf_eq_totient`).

Concrete musical counts follow at once:
* 5 three-note chord classes on 7 scale degrees (`transpositionClassCount_seven_three`);
* 19 trichords, 43 tetrachords, 66 pentachords, and **80** hexachords on 12 notes up to
  transposition (`transpositionClassCount_twelve_six`, `oeis-a032191`);
* **5620** hexachords on 24 quarter-tone notes (`transpositionClassCount_twentyFour_six`).

## Sources

* [OEIS A032191](https://oeis.org/A032191) and Left to Solve
  [`oeis-a032191`](https://lefttosolve.com/p/oeis-a032191) (`@xor2k`,
  `lefttosolve2/open-math-agents` PR `#39754`, 2026-11-28, binary necklaces with 6 black beads
  via Burnside's lemma and `card_orderOf_eq_totient`); notes in `notes/problems/oeis-a032191.md`.
* P. A. MacMahon, "Applications of a theory of permutations in circular procession to the theory
  of numbers", *Proc. London Math. Soc.* s1-23 (1892), 305–313,
  https://doi.org/10.1112/plms/s1-23.1.305: the count with a fixed number of beads of each colour,
  p. 305, after Jablonski and Moreau.
* G. T. Toussaint, *The Geometry of Musical Rhythm*, 2nd ed., CRC Press (2019),
  doi:10.1201/9781351247771, ch. 14, p. 65: necklaces as cyclic rhythms.

## Lean: what exists

* Mathlib provides Burnside's lemma (`MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`)
  and `IsAddCyclic.card_addOrderOf_eq_totient`, without necklace enumeration; Tau Ceti has none.
* PaperLib (v4.36.0, AI-written and agent-reviewed, not importable from `KnownResults`) formalizes
  unconstrained `n`-bead necklaces and Burnside–Moreau–MacMahon enumeration in
  `PaperLib/Combinatorics/Words/Necklace.lean` (`Necklace`, `card_fixedByWordRotate`), and in
  `PaperLib/Combinatorics/Words/NecklacePeriod.lean` the aperiodic necklaces of a fixed weight
  (`Necklace.card_weight_isAperiodic_mul`, Möbius form) and the necklaces of a fixed weight as a
  sum of aperiodic counts (`Necklace.card_weight_freq_dvd`). The totient formula for all
  necklaces of a fixed weight, which is what counts chords, is not there.

Ours: the standalone Mathlib-only Burnside theorem for fixed-cardinality (`k`-note chord) orbits
on `ZMod n` and corollaries on note clocks of 7, 12, and 24 notes.

## Related files

* `MusicConjectures/Chords/ChordTypeCount.lean` counts the same chord types when `k` is coprime
  to `n` (D. Flieder's primitive covers, arXiv:2604.02373, Definition 3.2, p. 9), where every
  class has `n` chords and the count is `C(n, k) / n`; the formula here covers every `k`. That
  file also shows the coprime count equal to PaperLib's aperiodic necklaces of weight `k`.
-/

@[expose] public section

open scoped Pointwise

namespace ChordNecklaces

/-- A `k`-note chord on the `n`-note clock `ZMod n`. -/
abbrev ChordCard (n k : ℕ) : Type := {s : Finset (ZMod n) // s.card = k}

instance instMulActionTransposition (n k : ℕ) :
    MulAction (Multiplicative (ZMod n)) (ChordCard n k) where
  smul g s := ⟨Multiplicative.toAdd g +ᵥ s.1, by rw [Finset.card_vadd_finset, s.2]⟩
  one_smul s := Subtype.ext (by
    show Multiplicative.toAdd (1 : Multiplicative (ZMod n)) +ᵥ s.1 = s.1
    rw [toAdd_one, zero_vadd])
  mul_smul g₁ g₂ s := Subtype.ext (by
    show Multiplicative.toAdd (g₁ * g₂) +ᵥ s.1 =
      Multiplicative.toAdd g₁ +ᵥ (Multiplicative.toAdd g₂ +ᵥ s.1)
    rw [toAdd_mul, vadd_vadd])

/-- The number of transposition classes of `k`-note chords on the `n`-note clock (binary
necklaces of `n` beads with `k` black beads). -/
noncomputable def transpositionClassCount (n k : ℕ) [NeZero n] : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (Multiplicative (ZMod n)) (ChordCard n k))

private theorem fixedBy_iff_quotient {n : ℕ} (t : ZMod n) (s : Finset (ZMod n)) :
    t +ᵥ s = s ↔
      ∀ x y : ZMod n,
        (QuotientAddGroup.mk x : ZMod n ⧸ AddSubgroup.zmultiples t) = QuotientAddGroup.mk y →
        (x ∈ s ↔ y ∈ s) := by
  let H := AddSubgroup.zmultiples t
  constructor
  · intro h x y hxy
    have hdiff : -x + y ∈ H := QuotientAddGroup.eq.mp hxy
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hdiff
    have hstep : ∀ a : ZMod n, a ∈ s ↔ t + a ∈ s := fun a => by
      constructor
      · intro ha
        rw [← h]
        exact (Finset.vadd_mem_vadd_finset_iff t).mpr ha
      · intro hta
        rw [← vadd_eq_add, ← h] at hta
        exact (Finset.vadd_mem_vadd_finset_iff t).mp hta
    have hstep_neg : ∀ a : ZMod n, a ∈ s ↔ -t + a ∈ s := fun a => by
      have ha := (hstep (-t + a)).symm
      rwa [← add_assoc, add_neg_cancel, zero_add] at ha
    have hsmul : ∀ (kz : ℤ) (a : ZMod n), a ∈ s ↔ kz • t + a ∈ s := by
      intro kz a
      induction kz using Int.induction_on with
      | zero => simp
      | succ i ih =>
        rw [add_smul, one_smul, add_comm _ t, add_assoc]
        exact ih.trans (hstep _)
      | pred i ih =>
        rw [sub_smul, one_smul, sub_eq_neg_add, add_assoc]
        exact ih.trans (hstep_neg _)
    have hy : y = m • t + x := by
      calc
        y = (-x + y) + x := by abel
        _ = m • t + x := by rw [hm]
    rw [hy]
    exact hsmul m x
  · intro h
    ext y
    rw [Finset.mem_vadd_finset]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine (h x (t +ᵥ x) ?_).mp hx
      rw [QuotientAddGroup.eq]
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp [vadd_eq_add]⟩
    · intro hy
      refine ⟨y - t, (h y (y - t) ?_).mp hy, by simp [vadd_eq_add]⟩
      rw [QuotientAddGroup.eq]
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-1, by simp [sub_eq_add_neg]⟩

/-- For any shift `t` of additive order `d = addOrderOf t`, the `k`-note chords fixed by `t` are
in bijection with `(k / d)`-subsets of `ZMod n ⧸ ⟨t⟩`, so there are `(n / d).choose (k / d)` of
them when `d ∣ k` and `0` otherwise. -/
theorem card_fixedBy_transposition (n k : ℕ) [NeZero n] (t : ZMod n) :
    Nat.card (MulAction.fixedBy (ChordCard n k) (Multiplicative.ofAdd t)) =
      if addOrderOf t ∣ k then (n / addOrderOf t).choose (k / addOrderOf t) else 0 := by
  classical
  let H : AddSubgroup (ZMod n) := AddSubgroup.zmultiples t
  set d := addOrderOf t
  have hd_pos : 0 < d := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite t)
  have hd_card : Fintype.card H = d := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zmultiples t]
  have hQ_card : Fintype.card (ZMod n ⧸ H) = n / d := by
    have hidx := AddSubgroup.index_mul_card H
    rw [Nat.card_zmod, Nat.card_eq_fintype_card, hd_card] at hidx
    have hq : Nat.card (ZMod n ⧸ H) = H.index := (AddSubgroup.index_eq_card H).symm
    rw [Nat.card_eq_fintype_card] at hq
    rw [hq]
    exact Nat.eq_div_of_mul_eq_left hd_pos.ne' hidx
  let pre : Finset (ZMod n ⧸ H) → Finset (ZMod n) := fun B =>
    Finset.univ.filter fun x => (QuotientAddGroup.mk x : ZMod n ⧸ H) ∈ B
  have hpre_card : ∀ B : Finset (ZMod n ⧸ H), (pre B).card = B.card * d := by
    intro B
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := fun x : ZMod n => (QuotientAddGroup.mk x : ZMod n ⧸ H))
      (s := pre B) (t := B) (fun x hx => (Finset.mem_filter.mp hx).2)
    rw [hpart]
    have hfib : ∀ q ∈ B,
        (pre B |>.filter fun x => (QuotientAddGroup.mk x : ZMod n ⧸ H) = q).card = d := by
      intro q hq
      obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective q
      rw [← hd_card, ← Finset.card_univ (α := H)]
      refine Finset.card_bij (fun x hx => ⟨-x₀ + x, QuotientAddGroup.eq.mp
        (Finset.mem_filter.mp hx).2.symm⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ _ x₂ _ heq
        have := congrArg Subtype.val heq
        dsimp at this
        linear_combination this
      · intro h _
        have hmk : (QuotientAddGroup.mk (x₀ + h.1) : ZMod n ⧸ H) = QuotientAddGroup.mk x₀ := by
          rw [QuotientAddGroup.eq]
          simp [h.2]
        refine ⟨x₀ + h.1, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk ▸ hq⟩, hmk⟩, by simp⟩
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hpre_inj : Function.Injective pre := by
    intro B₁ B₂ hB
    ext q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hx := Finset.ext_iff.mp hB x
    simpa [pre] using hx
  have hfix_pre : ∀ (s : Finset (ZMod n)), t +ᵥ s = s ↔ ∃ B : Finset (ZMod n ⧸ H), s = pre B := by
    intro s
    constructor
    · intro hs
      have hq := (fixedBy_iff_quotient t s).mp hs
      refine ⟨Finset.univ.filter fun q : ZMod n ⧸ H => Quotient.out q ∈ s, ?_⟩
      ext x
      simp only [pre, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hq x _ (Quotient.out_eq (QuotientAddGroup.mk x : ZMod n ⧸ H)).symm
    · rintro ⟨B, rfl⟩
      rw [fixedBy_iff_quotient]
      intro x y hxy
      simp only [pre, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hxy]
  rw [Nat.card_eq_fintype_card]
  split_ifs with hdk
  · rw [← hQ_card, ← Finset.card_univ (α := (ZMod n ⧸ H)), ← Finset.card_powersetCard,
      ← Fintype.card_coe]
    refine (Fintype.card_of_bijective (f :=
      fun (B : ((Finset.univ : Finset (ZMod n ⧸ H)).powersetCard (k / d))) =>
        (⟨⟨pre B.1, by
          rw [hpre_card, (Finset.mem_powersetCard.mp B.2).2, Nat.div_mul_cancel hdk]⟩, by
          rw [MulAction.mem_fixedBy]
          apply Subtype.ext
          show t +ᵥ pre B.1 = pre B.1
          exact (hfix_pre (pre B.1)).mpr ⟨B.1, rfl⟩⟩ :
          MulAction.fixedBy (ChordCard n k) (Multiplicative.ofAdd t))) ?_).symm
    constructor
    · intro B₁ B₂ heq
      apply Subtype.ext
      exact hpre_inj (congrArg (fun u => u.1.1) heq)
    · rintro ⟨⟨s, hs⟩, hfix⟩
      have hfix' : t +ᵥ s = s := by
        simpa [MulAction.mem_fixedBy, HSMul.hSMul, SMul.smul] using hfix
      obtain ⟨B, rfl⟩ := (hfix_pre s).mp hfix'
      have hBcard : B.card = k / d := by
        rw [hpre_card] at hs
        have := congrArg (· / d) hs
        rwa [Nat.mul_div_cancel _ hd_pos] at this
      exact ⟨⟨B, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBcard⟩⟩, rfl⟩
  · rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨⟨s, hs⟩, hfix⟩ => ?_⟩
    have hfix' : t +ᵥ s = s := by
      simpa [MulAction.mem_fixedBy, HSMul.hSMul, SMul.smul] using hfix
    obtain ⟨B, rfl⟩ := (hfix_pre s).mp hfix'
    rw [hpre_card] at hs
    exact hdk ⟨B.card, by rw [← hs, mul_comm]⟩

/-- **Burnside's formula for chord and necklace transposition classes.** On the `n`-note clock,
`n` times the number of transposition classes of `k`-note chords equals
`∑ d ∈ n.divisors, if d ∣ k then φ d * (n / d).choose (k / d) else 0`. -/
theorem mul_transpositionClassCount (n k : ℕ) [NeZero n] :
    n * transpositionClassCount n k =
      ∑ d ∈ n.divisors, if d ∣ k then Nat.totient d * (n / d).choose (k / d) else 0 := by
  classical
  let : Fintype (Multiplicative (ZMod n)) := Fintype.ofEquiv (ZMod n) Multiplicative.toAdd.symm
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (G := Multiplicative (ZMod n)) (X := ChordCard n k)
  have hGcard : Fintype.card (Multiplicative (ZMod n)) = n := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  have hLHS : n * transpositionClassCount n k =
      ∑ g : Multiplicative (ZMod n),
        Nat.card (MulAction.fixedBy (ChordCard n k) g) := by
    rw [transpositionClassCount, ← Fintype.card_eq_nat_card]
    have h1 : n * Fintype.card (MulAction.orbitRel.Quotient (Multiplicative (ZMod n))
        (ChordCard n k)) = ∑ g : Multiplicative (ZMod n),
          Fintype.card (MulAction.fixedBy (ChordCard n k) g) := by
      simpa [hGcard, mul_comm] using hburn.symm
    rw [h1]
    refine Finset.sum_congr rfl fun g _ => (Nat.card_eq_fintype_card).symm
  rw [hLHS]
  have hsumG :
      ∑ g : Multiplicative (ZMod n), Nat.card (MulAction.fixedBy (ChordCard n k) g) =
      ∑ t : ZMod n,
        if addOrderOf t ∣ k then (n / addOrderOf t).choose (k / addOrderOf t) else 0 :=
    Fintype.sum_equiv Multiplicative.toAdd _ _ fun g => by
      simpa using card_fixedBy_transposition n k (Multiplicative.toAdd g)
  rw [hsumG]
  have hmaps : ∀ t ∈ (Finset.univ : Finset (ZMod n)), addOrderOf t ∈ n.divisors := fun t _ =>
    Nat.mem_divisors.mpr ⟨by
      have h := addOrderOf_dvd_card (x := t)
      rwa [ZMod.card] at h, NeZero.ne n⟩
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps
    (fun t : ZMod n =>
      if addOrderOf t ∣ k then (n / addOrderOf t).choose (k / addOrderOf t) else 0)
  rw [← hfib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdvd : d ∣ Fintype.card (ZMod n) := by
    rw [ZMod.card]; exact (Nat.mem_divisors.mp hd).1
  have hcnt : (Finset.univ.filter fun t : ZMod n => addOrderOf t = d).card = Nat.totient d :=
    IsAddCyclic.card_addOrderOf_eq_totient hdvd
  rw [Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2],
    Finset.sum_const, hcnt, smul_eq_mul]
  split_ifs <;> simp

private theorem transpositionClassCount_of_eq {n k ans : ℕ} [NeZero n]
    (hsum : (∑ d ∈ n.divisors, if d ∣ k then Nat.totient d * (n / d).choose (k / d) else 0) =
      n * ans) :
    transpositionClassCount n k = ans := by
  have h := mul_transpositionClassCount n k
  rw [hsum] at h
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos n) h

/-- On 7 scale degrees, there are 5 three-note chord classes up to transposition. -/
theorem transpositionClassCount_seven_three : transpositionClassCount 7 3 = 5 :=
  transpositionClassCount_of_eq (by decide)

/-- On 12 notes, there are 19 trichord classes up to transposition. -/
theorem transpositionClassCount_twelve_three : transpositionClassCount 12 3 = 19 :=
  transpositionClassCount_of_eq (by decide)

/-- On 12 notes, there are 43 tetrachord classes up to transposition. -/
theorem transpositionClassCount_twelve_four : transpositionClassCount 12 4 = 43 :=
  transpositionClassCount_of_eq (by decide)

/-- On 12 notes, there are 66 pentachord classes up to transposition. -/
theorem transpositionClassCount_twelve_five : transpositionClassCount 12 5 = 66 :=
  transpositionClassCount_of_eq (by decide)

/-- On 12 notes (`oeis-a032191`), there are **80** hexachord classes up to transposition. -/
theorem transpositionClassCount_twelve_six : transpositionClassCount 12 6 = 80 :=
  transpositionClassCount_of_eq (by decide)

/-- On 24 quarter-tone notes (`oeis-a032191`), there are **5620** hexachord classes up to
transposition. -/
theorem transpositionClassCount_twentyFour_six : transpositionClassCount 24 6 = 5620 :=
  transpositionClassCount_of_eq (by decide)

end ChordNecklaces
