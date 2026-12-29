module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSharedComplement
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralDigitErasure

/-!
# Common complements from the base-`p` digits

Let `p` be an odd prime, `b` prime to `p`, and let `ℤ/b` have common complements
(`TilingCanons.HasCommonComplements`). In `ℤ/p^a b` all the sets with one spectrum `Λ` of size
`p ^ v * c`, with `p ∤ c` and `b < p c`, have a complement in common
(`TilingCanons.hasCommonComplement_of_card_eq_pow_mul`). It is `C × D`: `C` is a set of residues
modulo `p ^ a` in which no difference has the order of a level of `Λ`
(`exists_card_of_not_hasOrder`), and `D` is the common complement for a set of `ℤ/b` read off `Λ`.

**Source.** A. Uyar, *Fuglede's conjecture on cyclic groups of orders p^n m and p^n q^a m*,
preprint (not refereed), doi:10.5281/zenodo.25109611, Proposition 7 pp. 7-8. The
steps are in `SpectralDigits.lean` and `SpectralDigitErasure.lean`; this file goes back to the cycle.
-/

@[expose] public section

namespace TilingCanons

open ZMod UnusedPrime UnusedPrimePow Digits

/-- The pairs of residues: `t ↦ (t mod P, t mod b)` is a bijection of `ℤ/P b`. -/
theorem card_filter_modP_modB {P b : ℕ} [NeZero P] [NeZero b] (hPb : P.Coprime b)
    (C : Finset (ZMod P)) (D : Finset (ZMod b)) :
    (Finset.univ.filter fun t : ZMod (P * b) => modP P b t ∈ C ∧ modB P b t ∈ D).card =
      C.card * D.card := by
  classical
  set φ : ZMod (P * b) → ZMod P × ZMod b := fun t => (modP P b t, modB P b t)
  have hφ : Function.Injective φ := fun t t' h =>
    (eq_iff_modP_modB hPb).2 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hbij : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).2
    ⟨hφ, by simp [ZMod.card]⟩
  rw [← Finset.card_product, ← Finset.card_image_of_injective _ hφ]
  congr 1
  ext q
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ht
  · intro hq
    obtain ⟨t, rfl⟩ := hbij.2 q
    exact ⟨t, hq, rfl⟩

/-- **One digit left free for each level that is missing.** For `v` places `J`, a set of
`p ^ (n + 1 - v)` residues modulo `p ^ (n + 1)` with no difference of order `p ^ j`, `j ∈ J`. -/
theorem exists_card_of_not_hasOrder {p n : ℕ} [hp : Fact p.Prime] {J : Finset ℕ}
    (hJ : J ⊆ Finset.Icc 1 (n + 1)) : ∃ C : Finset (ZMod (p ^ (n + 1))),
      p ^ J.card * C.card = p ^ (n + 1) ∧ ∀ s ∈ C, ∀ t ∈ C, ∀ j ∈ J, ¬ HasOrder j (s - t) := by
  classical
  have hle : J.card ≤ n + 1 := by simpa using Finset.card_le_card hJ
  obtain ⟨f, -, hf⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := (Finset.univ : Finset (ZMod (p ^ (n + 1))))) (t := Finset.univ) (n := p ^ (n + 1 - J.card))
    (f := fun t (j : J) => (⟨t.val / p ^ (n + 1 - j) % p, Nat.mod_lt _ hp.out.pos⟩ : Fin p))
    (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty (by
      simp [ZMod.card, ← pow_add, Nat.add_sub_cancel' hle])
  obtain ⟨C, hC, hCc⟩ := Finset.exists_subset_card_eq hf
  refine ⟨C, by rw [hCc, ← pow_add, Nat.add_sub_cancel' hle], fun s hs t ht j hj ho => ?_⟩
  have hd := congrArg Fin.val (congrFun ((Finset.mem_filter.1 (hC hs)).2.trans
    (Finset.mem_filter.1 (hC ht)).2.symm) ⟨j, hj⟩)
  exact ho.2.2.2 (pow_succ_dvd_val_sub_of_digit_eq
    (pow_dvd_pow p (by have := ho.1; have := ho.2.1; lia)) ho.2.2.1 hd)

/-- **Any number of base-`p` digits.** On `n = p ^ a * b` pulses, `p` an odd prime prime to `b`, let
`ℤ/b` have common complements. A spectrum of size `p ^ v * c`, with `p ∤ c` and `b < p c`, has a
common complement. -/
theorem hasCommonComplement_of_card_eq_pow_mul {n p a b v c : ℕ} [NeZero n] [NeZero b]
    (hn : n = p ^ a * b) (hp : p.Prime) (hp2 : p ≠ 2) (hpb : p.Coprime b)
    (hF : HasCommonComplements b) {Λ : Finset (ZMod n)} (hΛ : Λ.card = p ^ v * c) (hc : ¬ p ∣ c)
    (hb : b < p * c) : HasCommonComplement Λ := by
  classical
  have := Fact.mk hp
  obtain _ | m := a
  · obtain rfl : n = b := by rw [hn, pow_zero, one_mul]
    exact hF Λ
  subst hn
  set z := modP (p ^ (m + 1)) b
  set x := modB (p ^ (m + 1)) b
  set w : ZMod (p ^ (m + 1) * b) → ZMod (p ^ (m + 1)) := fun t =>
    modP (p ^ (m + 1)) b t * (invB p (m + 1) b : ZMod (p ^ (m + 1)))
  set y : ZMod (p ^ (m + 1) * b) → ZMod b := fun t =>
    modB (p ^ (m + 1)) b t * (invP (p ^ (m + 1)) b : ZMod b)
  have hc0 : 0 < c := Nat.pos_of_ne_zero fun h0 => hc (h0 ▸ dvd_zero p)
  -- the spectrum `B₀.image y` in `ℤ/b`, and its common complement `D`
  obtain ⟨B₀, hB₀⟩ := exists_isSpectralPair hc hb hp2 x y z w v Λ hΛ
  obtain ⟨D, hD⟩ := hF (B₀.image y)
  obtain ⟨C, hCc, hC⟩ := exists_card_of_not_hasOrder (p := p) (n := m) (J := pl Λ w)
    (Finset.filter_subset _ _)
  refine ⟨Finset.univ.filter fun t => z t ∈ C ∧ x t ∈ D, fun A hA h => ?_⟩
  have hAc := h.card_eq.trans hΛ
  have hrow := (rowOrth_of_isSpectralPair (e := m + 1) hpb h).1
  have hX : ∀ X : Finset (ZMod b), X.card = c → ZMod.IsSpectralPair X (B₀.image y) →
      IsTiling X D := fun X hXc hX => hD X (Finset.card_pos.1 (hXc ▸ hc0)) hX
  refine isTiling_of_card_of_inj ?_ fun a ha a' ha' t ht t' ht' he => ?_
  · obtain ⟨a₀, ha₀⟩ := hA
    obtain ⟨X, hXc, -, -, -, hXs⟩ := hB₀ A hAc hrow a₀ ha₀ a₀ ha₀ fun j _ ho => ho.2.2.2 (by simp)
    rw [card_filter_modP_modB (hpb.pow_left _), hAc]
    rw [card_pl hrow hAc hΛ hc hb] at hCc
    calc p ^ v * c * (C.card * D.card) = p ^ v * C.card * (c * D.card) := by ring
      _ = p ^ (m + 1) * b := by rw [hCc, ← hXc, (hX X hXc hXs).card_mul_card]
  · obtain ⟨htC, htD⟩ := (Finset.mem_filter.1 ht).2
    obtain ⟨ht'C, ht'D⟩ := (Finset.mem_filter.1 ht').2
    have hd : a - a' = t' - t := by linear_combination he
    have hz : z a - z a' = z t' - z t := by rw [← map_sub, ← map_sub, hd]
    have hx : x a - x a' = x t' - x t := by rw [← map_sub, ← map_sub, hd]
    obtain ⟨X, hXc, hxa, hxa', hxx, hXs⟩ := hB₀ A hAc hrow a ha a' ha' (by
      rw [hz]; exact hC _ ht'C _ htC)
    have h1 := (hX X hXc hXs).injective (a₁ := (⟨x a, hxa⟩, ⟨x t, htD⟩))
      (a₂ := (⟨x a', hxa'⟩, ⟨x t', ht'D⟩)) (by linear_combination hx)
    exact hxx (congrArg (fun u => (u.1 : ZMod b)) h1)

end TilingCanons
