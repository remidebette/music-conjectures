module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Arithmetic lemmas for `≥ 54` classes in `N` and one class on the line

Pure `ZMod p` lemmas complementing `BoardPacking.lean` and `ManyStepsDual.lean`:

* `four_mul_card_le_of_no_conj`: if `p` is an odd prime, `r : ZMod p` satisfies `r ≠ 1` and
  `r ^ q = 1` (`q` odd), and `U : Finset (ZMod p)` avoids `0` and is disjoint from `U.image (r * ·)`,
  then `2 * U.card + 1 ≤ p`. (When `U` is the union of `A` pairs `{s, -s}`, this gives
  `4 * A + 1 ≤ p`, so `A ≥ 54` implies `p ≥ 217`, hence `p ≥ 218` for prime `p`.)
* `exists_allowed_pair`: in any `10`-element set `T` of disjoint pairs `{s, -s}` in `(ZMod p)ˣ`
  (`p ≥ 5` prime) and any `r : ZMod p`, `r ≠ 0`, there exist `u ∈ T, v ∈ T` (allowing `u = v`)
  with representatives `s₁ ∈ u, s₂ ∈ v` such that `x * s₁ + y * (r * s₂) ≠ 0` for all
  `|x| ≤ 3, |y| ≤ 4` not both zero.
* `board_injective`: under the same non-vanishing condition for `(α, β)`, the map
  `(x, y) ↦ b + x * α + y * β` is injective on `Fin 4 × Fin 5`.

Ours (no source): the Lean formalization.
-/

@[expose] public section

namespace ManyStepsArith

open Finset

/-- If `U ⊆ (ZMod p) \ {0}` is disjoint from `r • U` (`r ≠ 0`), then `2 * U.card + 1 ≤ p`. -/
theorem two_mul_card_add_one_le {p : ℕ} [Fact p.Prime] {r : ZMod p} (hr : r ≠ 0)
    {U : Finset (ZMod p)} (h0 : (0 : ZMod p) ∉ U)
    (hdisj : Disjoint U (U.image (fun x => r * x))) :
    2 * U.card + 1 ≤ p := by
  have hinj : Function.Injective (fun x : ZMod p => r * x) :=
    mul_right_injective₀ hr
  have hcard_img : (U.image (fun x => r * x)).card = U.card :=
    card_image_of_injective U hinj
  have h0_img : (0 : ZMod p) ∉ U.image (fun x => r * x) := by
    intro hmem
    obtain ⟨x, hx, hrx⟩ := mem_image.1 hmem
    have : x = 0 := (mul_eq_zero.1 hrx).resolve_left hr
    exact h0 (this ▸ hx)
  have hsub : U ∪ U.image (fun x => r * x) ⊆ univ.erase 0 := by
    intro x hx
    refine mem_erase.2 ⟨?_, mem_univ x⟩
    rcases mem_union.1 hx with h | h
    · exact fun he => h0 (he ▸ h)
    · exact fun he => h0_img (he ▸ h)
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hcard_img, card_erase_of_mem (mem_univ 0),
    card_univ, ZMod.card p] at hcard
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  omega

/-- The `9` positive rational ratios `x / y` with `1 ≤ x ≤ 3` and `1 ≤ y ≤ 4` (reduced). -/
def posRatios (p : ℕ) : Finset (ZMod p) :=
  {1, 2, 3, (2 : ZMod p)⁻¹, (3 : ZMod p)⁻¹, 2 * (3 : ZMod p)⁻¹,
    3 * (2 : ZMod p)⁻¹, (4 : ZMod p)⁻¹, 3 * (4 : ZMod p)⁻¹}

lemma card_posRatios_le (p : ℕ) : (posRatios p).card ≤ 9 := by
  unfold posRatios
  exact (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (Nat.succ_le_succ
          ((card_insert_le _ _).trans (Nat.succ_le_succ
            ((card_insert_le _ _).trans (Nat.succ_le_succ
              ((card_insert_le _ _).trans (Nat.succ_le_succ
                ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)))))))))))))))

/-- Every reduced ratio `x / y` (`1 ≤ x ≤ 3, 1 ≤ y ≤ 4`) lies in `posRatios p`. -/
lemma nat_div_mem_posRatios {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {x y : ℕ} (hx1 : 1 ≤ x) (hx3 : x ≤ 3) (hy1 : 1 ≤ y) (hy4 : y ≤ 4) :
    (x : ZMod p) * (y : ZMod p)⁻¹ ∈ posRatios p := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h; have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h; have := (ZMod.natCast_eq_zero_iff 3 p).1 (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  have h4ne : (4 : ZMod p) ≠ 0 := by
    intro h; have := (ZMod.natCast_eq_zero_iff 4 p).1 (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  have h24 : (2 : ZMod p) * (4 : ZMod p)⁻¹ = (2 : ZMod p)⁻¹ := by
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this, mul_inv, ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
  unfold posRatios
  interval_cases x <;> interval_cases y <;>
    simp [mul_inv_cancel₀ h2ne, mul_inv_cancel₀ h3ne, h24]

/-- **Allowed pair from `10` classes.** Given `10` pairwise disjoint pairs `{s, -s}` in
`(ZMod p) \ {0}` (`p ≥ 5` prime) and `r : ZMod p`, `r ≠ 0`, there exist `u, v ∈ T` (possibly
`u = v`) with `s₁ ∈ u, s₂ ∈ v` such that `x * s₁ + y * (r * s₂) ≠ 0` for all `x, y : ℤ` with
`|x| ≤ 3, |y| ≤ 4, (x, y) ≠ (0, 0)`. -/
theorem exists_allowed_pair {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {r : ZMod p} (hr : r ≠ 0)
    (T : Finset (Finset (ZMod p))) (hTcard : T.card = 10)
    (hTpair : ∀ u ∈ T, ∃ s : ZMod p, s ≠ 0 ∧ u = {s, -s})
    (hTdisj : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → Disjoint u v) :
    ∃ u ∈ T, ∃ v ∈ T, ∃ s₁ ∈ u, ∃ s₂ ∈ v,
      ∀ x y : ℤ, -3 ≤ x → x ≤ 3 → -4 ≤ y → y ≤ 4 → (x ≠ 0 ∨ y ≠ 0) →
        (x : ZMod p) * s₁ + (y : ZMod p) * (r * s₂) ≠ 0 := by
  classical
  have hTne : T.Nonempty := card_pos.1 (by omega)
  obtain ⟨u, hu⟩ := hTne
  obtain ⟨s₁, hs₁0, hu_eq⟩ := hTpair u hu
  have hs₁u : s₁ ∈ u := by rw [hu_eq]; exact mem_insert_self _ _
  -- Each bad class `v ∈ T` contains `± (q * s₁ * r⁻¹)` for some `q ∈ posRatios p`.
  let badVals : Finset (ZMod p) := (posRatios p).image fun q => q * s₁ * r⁻¹
  have hbad_le : badVals.card ≤ 9 := card_image_le.trans (card_posRatios_le p)
  -- For each `z ∈ badVals`, at most one `v ∈ T` contains `z` or `-z`.
  let badClasses : Finset (Finset (ZMod p)) :=
    T.filter fun v => ∃ z ∈ badVals, z ∈ v ∨ -z ∈ v
  have hbad_classes_le : badClasses.card ≤ 9 := by
    let f : Finset (ZMod p) → ZMod p := fun v =>
      if h : ∃ z ∈ badVals, z ∈ v ∨ -z ∈ v then h.choose else 0
    have hmaps : ∀ v ∈ badClasses, f v ∈ badVals := fun v hv => by
      have h1 : ∃ z ∈ badVals, z ∈ v ∨ -z ∈ v := (mem_filter.1 hv).2
      simp only [f, dite_eq_left h1]; exact h1.choose_spec.1
    have hinj : Set.InjOn f (badClasses : Set (Finset (ZMod p))) := by
      intro v₁ hv₁ v₂ hv₂ heq
      have h1 : ∃ z ∈ badVals, z ∈ v₁ ∨ -z ∈ v₁ := (mem_filter.1 hv₁).2
      have h2 : ∃ z ∈ badVals, z ∈ v₂ ∨ -z ∈ v₂ := (mem_filter.1 hv₂).2
      have hfeq : h1.choose = h2.choose := by
        simpa only [f, dite_eq_left h1, dite_eq_left h2] using heq
      have hm1 := h1.choose_spec.2
      have hm2 := h2.choose_spec.2
      rw [← hfeq] at hm2
      by_contra hne
      have hd := hTdisj v₁ (mem_filter.1 hv₁).1 v₂ (mem_filter.1 hv₂).1 hne
      obtain ⟨s, -, hv₁_eq⟩ := hTpair v₁ (mem_filter.1 hv₁).1
      obtain ⟨t, -, hv₂_eq⟩ := hTpair v₂ (mem_filter.1 hv₂).1
      have hsym : ∀ (w : Finset (ZMod p)) (a : ZMod p), (∃ b, w = {b, -b}) → a ∈ w → -a ∈ w := by
        rintro w a ⟨b, rfl⟩ ha
        simp only [mem_insert, mem_singleton] at ha ⊢
        rcases ha with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (neg_neg b)
      have h1' : h1.choose ∈ v₁ := by
        rcases hm1 with h | h
        · exact h
        · simpa using hsym v₁ _ ⟨s, hv₁_eq⟩ h
      have h2' : h1.choose ∈ v₂ := by
        rcases hm2 with h | h
        · exact h
        · simpa using hsym v₂ _ ⟨t, hv₂_eq⟩ h
      exact disjoint_left.1 hd h1' h2'
    calc badClasses.card
        ≤ badVals.card := card_le_card_of_injOn f hmaps hinj
      _ ≤ 9 := hbad_le
  -- Since `T.card = 10` and `badClasses.card ≤ 9`, some `v ∈ T \ badClasses` exists.
  have hdiff_ne : (T \ badClasses).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (filter_subset _ _)]
    change 0 < T.card - badClasses.card
    omega
  obtain ⟨v, hv⟩ := hdiff_ne
  obtain ⟨hvT, hv_nbad⟩ := mem_sdiff.1 hv
  obtain ⟨s₂, hs₂0, hv_eq⟩ := hTpair v hvT
  have hs₂v : s₂ ∈ v := by rw [hv_eq]; exact mem_insert_self _ _
  have hns₂v : -s₂ ∈ v := by rw [hv_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  refine ⟨u, hu, v, hvT, s₁, hs₁u, s₂, hs₂v, ?_⟩
  intro x y hx1 hx2 hy1 hy2 hxy heq
  have hne_z : ∀ n : ℕ, 1 ≤ n → n ≤ 4 → (n : ZMod p) ≠ 0 := by
    intro n hn1 hn4 h
    have := (ZMod.natCast_eq_zero_iff n p).1 h
    exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
  by_cases hx0 : x = 0
  · subst hx0
    have hy0 : y ≠ 0 := hxy.resolve_left (by simp)
    have hyn : 1 ≤ y.natAbs ∧ y.natAbs ≤ 4 := by omega
    have hyz : (y : ZMod p) ≠ 0 := by
      rcases Int.natAbs_eq y with h | h
      · rw [h, Int.cast_natCast]; exact hne_z y.natAbs hyn.1 hyn.2
      · rw [h, Int.cast_neg, Int.cast_natCast]; exact neg_ne_zero.2 (hne_z y.natAbs hyn.1 hyn.2)
    simp only [Int.cast_zero, zero_mul, zero_add] at heq
    rcases mul_eq_zero.1 heq with h | h
    · exact hyz h
    · rcases mul_eq_zero.1 h with h' | h'
      · exact hr h'
      · exact hs₂0 h'
  · by_cases hy0 : y = 0
    · subst hy0
      have hxn : 1 ≤ x.natAbs ∧ x.natAbs ≤ 3 := by omega
      have hxz : (x : ZMod p) ≠ 0 := by
        rcases Int.natAbs_eq x with h | h
        · rw [h, Int.cast_natCast]; exact hne_z x.natAbs hxn.1 (by omega)
        · rw [h, Int.cast_neg, Int.cast_natCast]; exact neg_ne_zero.2 (hne_z x.natAbs hxn.1 (by omega))
      simp only [Int.cast_zero, zero_mul, add_zero] at heq
      rcases mul_eq_zero.1 heq with h | h
      · exact hxz h
      · exact hs₁0 h
    · -- Both `x ≠ 0` and `y ≠ 0`: derive a contradiction with `v ∉ badClasses`.
      have hxn : 1 ≤ x.natAbs ∧ x.natAbs ≤ 3 := by omega
      have hyn : 1 ≤ y.natAbs ∧ y.natAbs ≤ 4 := by omega
      have hynz : (y.natAbs : ZMod p) ≠ 0 := hne_z y.natAbs hyn.1 hyn.2
      let q : ZMod p := (x.natAbs : ZMod p) * (y.natAbs : ZMod p)⁻¹
      have hq_mem : q ∈ posRatios p := nat_div_mem_posRatios hp5 hxn.1 hxn.2 hyn.1 hyn.2
      have hz_mem : q * s₁ * r⁻¹ ∈ badVals := mem_image.2 ⟨q, hq_mem, rfl⟩
      have hcontra : q * s₁ * r⁻¹ ∈ v ∨ -(q * s₁ * r⁻¹) ∈ v := by
        have hrel : (y : ZMod p) * (r * s₂) = -(x : ZMod p) * s₁ := by
          linear_combination heq
        have hy_cases : (y : ZMod p) = (y.natAbs : ZMod p) ∨ (y : ZMod p) = -(y.natAbs : ZMod p) := by
          rcases Int.natAbs_eq y with h | h
          · left; conv_lhs => rw [h]; exact Int.cast_natCast _
          · right; conv_lhs => rw [h]; rw [Int.cast_neg, Int.cast_natCast]
        have hx_cases : (x : ZMod p) = (x.natAbs : ZMod p) ∨ (x : ZMod p) = -(x.natAbs : ZMod p) := by
          rcases Int.natAbs_eq x with h | h
          · left; conv_lhs => rw [h]; exact Int.cast_natCast _
          · right; conv_lhs => rw [h]; rw [Int.cast_neg, Int.cast_natCast]
        rcases hx_cases with hx_eq | hx_eq <;> rcases hy_cases with hy_eq | hy_eq
        · right
          have : -(q * s₁ * r⁻¹) = s₂ := by
            dsimp only [q]
            have h1 : (y.natAbs : ZMod p) * r * s₂ = -((x.natAbs : ZMod p) * s₁) := by
              rw [hx_eq, hy_eq] at hrel; linear_combination hrel
            field_simp [hynz, hr]
            linear_combination -h1
          exact this ▸ hs₂v
        · left
          have : q * s₁ * r⁻¹ = s₂ := by
            dsimp only [q]
            have h1 : (y.natAbs : ZMod p) * r * s₂ = (x.natAbs : ZMod p) * s₁ := by
              rw [hx_eq, hy_eq] at hrel; linear_combination -hrel
            field_simp [hynz, hr]
            linear_combination -h1
          exact this ▸ hs₂v
        · left
          have : q * s₁ * r⁻¹ = s₂ := by
            dsimp only [q]
            have h1 : (y.natAbs : ZMod p) * r * s₂ = (x.natAbs : ZMod p) * s₁ := by
              rw [hx_eq, hy_eq] at hrel; linear_combination hrel
            field_simp [hynz, hr]
            linear_combination -h1
          exact this ▸ hs₂v
        · right
          have : -(q * s₁ * r⁻¹) = s₂ := by
            dsimp only [q]
            have h1 : (y.natAbs : ZMod p) * r * s₂ = -((x.natAbs : ZMod p) * s₁) := by
              rw [hx_eq, hy_eq] at hrel; linear_combination -hrel
            field_simp [hynz, hr]
            linear_combination -h1
          exact this ▸ hs₂v
      exact hv_nbad (mem_filter.2 ⟨hvT, q * s₁ * r⁻¹, hz_mem, hcontra⟩)

/-- **Injectivity of a `4 × 5` board** when `x * α + y * β ≠ 0` for `|x| ≤ 3, |y| ≤ 4`, not
both zero. -/
theorem board_injective {p : ℕ} {α β : ZMod p}
    (havoid : ∀ x y : ℤ, -3 ≤ x → x ≤ 3 → -4 ≤ y → y ≤ 4 → (x ≠ 0 ∨ y ≠ 0) →
      (x : ZMod p) * α + (y : ZMod p) * β ≠ 0)
    (b : ZMod p) :
    Function.Injective (fun xy : Fin 4 × Fin 5 =>
      b + (xy.1.val : ZMod p) * α + (xy.2.val : ZMod p) * β) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
  simp only at heq
  by_contra hne
  have hdiff : ((x₁.val : ℤ) - (x₂.val : ℤ) ≠ 0) ∨ ((y₁.val : ℤ) - (y₂.val : ℤ) ≠ 0) := by
    by_contra h
    push Not at h
    exact hne (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  have h0 : (((x₁.val : ℤ) - (x₂.val : ℤ) : ℤ) : ZMod p) * α +
      (((y₁.val : ℤ) - (y₂.val : ℤ) : ℤ) : ZMod p) * β = 0 := by
    push_cast
    linear_combination heq
  exact havoid ((x₁.val : ℤ) - (x₂.val : ℤ)) ((y₁.val : ℤ) - (y₂.val : ℤ))
    (by omega) (by omega) (by omega) (by omega) hdiff h0

end ManyStepsArith
