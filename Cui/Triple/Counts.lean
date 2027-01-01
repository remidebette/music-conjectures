module

public import Cui.Triple.Children
public import Cui.Triple.Reduction

/-! Concrete sibling identities for spectral pairs. -/

@[expose] public section

namespace TriplePriority
open ZMod Polynomial Finset
variable {N D p s c : ℕ} [NeZero N] [NeZero D] {A B : Finset (ZMod N)}

def residueCount (A : Finset (ZMod N)) (t : ZMod D) : ℕ :=
  (A.filter fun x ↦ (x.val : ZMod D) = t).card

omit [NeZero N] in
theorem group_by_residue {K : Type*} [Field K] {ζ : K} (hz : IsPrimitiveRoot ζ D)
    (he : (aeval ζ) (intMask A) = 0) :
    ∑ t : ZMod D, (residueCount A t : K) * ζ^t.val = 0 := by
  have he' : ∑ a ∈ A, ζ ^ a.val = 0 := by
    simpa only [intMask, map_sum, map_pow, aeval_X] using he
  have h (t : ZMod D) : (residueCount A t : K) * ζ^t.val =
      ∑ x ∈ A, if (x.val : ZMod D) = t then ζ^t.val else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  simp_rw [h]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ZMod.val_natCast]
  have heq (a : ℕ) : ζ ^ (a % D) = ζ ^ a := by rw [hz.eq_orderOf, pow_mod_orderOf]
  simpa only [heq] using he'

theorem integral_mask_at_root {K : Type*} [Field K] {ζ : K} {k : ZMod N}
    (hk : mask A k = 0) (hr : (cyclotomic (addOrderOf k) K).IsRoot ζ) :
    (aeval ζ) (intMask A) = 0 := by
  have hd : (cyclotomic (addOrderOf k) ℤ).map (algebraMap ℤ K) ∣ (intMask A).map (algebraMap ℤ K) :=
    Polynomial.map_dvd (algebraMap ℤ K) (cyclotomic_dvd_of_mask hk)
  rw [map_cyclotomic] at hd
  rw [← eval_map_algebraMap]
  exact hr.dvd hd

/-- A pure prime-power difference imposes exact integer sibling equality. -/
theorem spectral_siblings (hs : SpectralPair A B) (hp : p.Prime)
    (hD : D = p^(s+1)) {u v : ZMod N} (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v)
    (hd : addOrderOf (u-v) = D) (x : ZMod D) (i j : ℕ) :
    residueCount A (x + (↑(i*p^s) : ZMod D)) = residueCount A (x + (↑(j*p^s) : ZMod D)) := by
  have hz : IsPrimitiveRoot (stdAddChar (u-v)) D := hd ▸ primitive_value (u-v)
  have ht : ∀ ζ : ℂ, IsPrimitiveRoot ζ D → ∑ t : ZMod D, (residueCount A t : ℂ) * ζ^t.val = 0 := by
    intro ζ hζ
    apply group_by_residue hζ
    apply integral_mask_at_root (k := u-v) (hs.2 u hu v hv hne)
    rw [hd]
    exact hζ.isRoot_cyclotomic (NeZero.pos D)
  exact_mod_cast Children.siblings hp hD (NeZero.ne (D : ℂ)) hz
    (fun t ↦ (residueCount A t : ℂ)) ht x i j

/-- A binary part in a difference is allowed, but then we use parity.
No integrality equality between child populations is inferred. -/
theorem spectral_sibling_parity (hs : SpectralPair A B) (hp : p.Prime)
    (hD : D = p^(s+1)) (ho : Odd D) {u v : ZMod N}
    (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v)
    (hd : addOrderOf (u-v) = 2^c * D) (x : ZMod D) (i j : ℕ) :
    residueCount A (x + (↑(i*p^s) : ZMod D)) % 2 = residueCount A (x + (↑(j*p^s) : ZMod D)) % 2 := by
  obtain ⟨w, hw⟩ := exists_binary_root ho
  let K := AlgebraicClosure (ZMod 2)
  let _ : NeZero (D : K) := ⟨fun h ↦ Nat.not_even_iff_odd.mpr ho
    (even_iff_two_dvd.mpr ((CharP.cast_eq_zero_iff K 2 D).mp h))⟩
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply Children.sibling_parity hp hD (NeZero.ne (D : K)) hw (residueCount A) _ x i j
  intro ζ hζ
  apply group_by_residue hζ
  apply integral_mask_at_root (k := u-v) (hs.2 u hu v hv hne)
  rw [hd]
  exact isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mpr hζ

end TriplePriority
