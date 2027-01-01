module

public import Cui.Triple.SpectralCuts
public import Cui.Triple.NoMix

/-! Vanishing restricted to each reflected child on an irrelevant odd axis. -/

@[expose] public section

namespace TriplePriority
open Finset Matrix ZMod
variable {N p s t M d : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem colProj_integral (A C : Finset (ZMod N)) (x y : A) :
    IsIntegral ℤ ((A.card : ℂ) * colProj A C x y) := by
  have hA : (A.card : ℂ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr ⟨x.val, x.property⟩).ne'
  rw [colProj_apply, ← mul_assoc, mul_inv_cancel₀ hA, one_mul]
  unfold mask
  exact IsIntegral.sum _ fun _ _ ↦ (primitive_value _).isIntegral (addOrderOf_pos _)

theorem inactive_colProj (hs : SpectralPair A B) (hp : p.Prime) (hm : ¬ p ∣ A.card)
    (S : Finset A) (C : Finset (ZMod N)) (hC : C ⊆ B)
    (hpq : (cutGram S (colProj A C) - (p : ℂ)⁻¹ • 1) *
      (cutGram S (colProj A C) - cutGram S (colProj A C) * cutGram S (colProj A C)) = 0) :
    ∀ x ∈ S, ∀ y ∉ S, colProj A C x y = 0 :=
  no_mixing hp hm S (colProj A C) (colProj_hermitian A C)
    (colProj_idempotent hs hC) (colProj_integral A C) hpq

theorem inactive_mask (hs : SpectralPair A B) (hp : p.Prime) (hm : ¬ p ∣ A.card)
    (S : Finset A) (C : Finset (ZMod N)) (hC : C ⊆ B)
    (hpq : (cutGram S (colProj A C) - (p : ℂ)⁻¹ • 1) *
      (cutGram S (colProj A C) - cutGram S (colProj A C) * cutGram S (colProj A C)) = 0)
    (x y : A) (hx : x ∈ S) (hy : y ∉ S) : mask C (x.val - y.val) = 0 := by
  have he := inactive_colProj hs hp hm S C hC hpq x hx y hy
  rw [colProj_apply] at he
  have ha : (A.card : ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨x.val,x.property⟩).ne'
  exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero ha)

theorem reflected_child_polynomial (hs : SpectralPair A B) (hp : p.Prime) (ho : 2 < p)
    (hN : N = p^(t+1) * (p^s*M)) (hM : ¬ p ∣ M) (a b : ℕ) (hb : b < p^(t+1)) :
    let S := rowFibre A (p^(s+1)) a
    let Q := colProj A (prefixSet B (p^(t+1)) b)
    (cutGram S Q - (p : ℂ)⁻¹ • 1) * (cutGram S Q - cutGram S Q * cutGram S Q) = 0 := by
  let i : Fin p := ⟨b / p^t, (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr
    (by rwa [← pow_succ'])⟩
  have he : b % p^t + i.val * p^t = b := by
    rw [mul_comm i.val]; exact Nat.mod_add_div b (p^t)
  have hh := (spectral_reflected_structure hs hp ho hN hM a
    (Nat.mod_lt b (pow_pos hp.pos t))).1 i
  simp only [childProj, he] at hh
  exact hh

theorem spectral_reflected_zero (hs : SpectralPair A B) (hp : p.Prime) (ho : 2 < p)
    (hN : N = p^(t+1) * (p^s*M)) (hM : ¬ p ∣ M) (hm : ¬ p ∣ A.card)
    {x y : ZMod N} (hx : x ∈ A) (hy : y ∈ A) (hne : ¬p^(s+1) ∣ (x-y).val)
    (b : ℕ) (hb : b < p^(t+1)) :
    mask (prefixSet B (p^(t+1)) b) (x-y) = 0 := by
  let a := x.val % p^(s+1)
  have hsub : prefixSet B (p^(t+1)) b ⊆ B := filter_subset _ _
  apply inactive_mask hs hp hm (rowFibre A (p^(s+1)) a) _ hsub
    (reflected_child_polynomial hs hp ho hN hM a b hb) ⟨x,hx⟩ ⟨y,hy⟩
  · rw [mem_rowFibre]
  · rw [mem_rowFibre]
    exact Ne.symm ((residue_dvd_iff (reflected_step_dvd hN) x y).not.mp hne)

/-- A vanishing partition fine enough that the omitted factor is constant
on each part. Depth zero handles a trivial component without a special model. -/
theorem spectral_vanishing_partition (hs : SpectralPair A B)
    (hp : p.Prime) (ho : 2 < p) (hN : N = p^d * M) (hM : ¬ p ∣ M)
    (hm : ¬ p ∣ A.card) {u v : ZMod N} (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) :
    ∃ t ≤ d, p^d ∣ p^t * (u-v).val ∧
      ∀ b < p^t, mask (prefixSet A (p^t) b) (u-v) = 0 := by
  by_cases h : p^d ∣ (u-v).val
  · refine ⟨0, Nat.zero_le d, by simpa using h, ?_⟩
    intro b hb
    rw [pow_zero] at hb
    have hb' : b = 0 := by omega
    simpa [hb', prefixSet, mask, Nat.mod_one] using hs.2 u hu v hv hne
  have hx : (u-v).val ≠ 0 := fun hv' ↦ h (hv' ▸ dvd_zero _)
  let s := (u-v).val.factorization p
  have hlt : s < d := lt_of_not_ge ((hp.pow_dvd_iff_le_factorization hx).not.mp h)
  let t := d - s - 1
  have he : t+1+s = d := by unfold t; omega
  have hpow : p^d = p^(t+1)*p^s := by rw [← pow_add, he]
  have hd : N = p^(t+1)*(p^s*M) := hN.trans (by rw [hpow, mul_assoc])
  have hnot : ¬ p^(s+1) ∣ (u-v).val :=
    (hp.pow_dvd_iff_le_factorization hx).not.mpr (Nat.not_succ_le_self s)
  refine ⟨t+1, by omega, ?_, ?_⟩
  · rw [hpow]
    exact Nat.mul_dvd_mul_left _ (Nat.ordProj_dvd _ _)
  · exact spectral_reflected_zero hs.symm hp ho hd hM (by rwa [← hs.1]) hu hv hnot

end TriplePriority
