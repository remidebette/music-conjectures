module

public import Cui.Triple.PrefixPhase

/-!
# Sibling congruences modulo an arbitrary prime

For order p^c q^(s+1), reduce the integral mask at p and test every
primitive q^(s+1)-th root. The last result supplies such an order directly
from a pair of columns agreeing at the r-coordinate.
-/

@[expose] public section

namespace TriplePriority
open Finset ZMod Polynomial

variable {N p q r a b s c D : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem spectral_sibling_mod [NeZero D] (hs : SpectralPair A B)
    (hp : p.Prime) (hq : q.Prime) (hD : D = q^(s+1)) (hcop : ¬p ∣ D)
    {u v : ZMod N} (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v)
    (hd : addOrderOf (u-v) = p^c * D) (x : ZMod D) (i j : ℕ) :
    residueCount A (x + (↑(i*q^s) : ZMod D)) % p =
      residueCount A (x + (↑(j*q^s) : ZMod D)) % p := by
  let _ : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  let _ : NeZero (D : K) := ⟨fun h => hcop ((CharP.cast_eq_zero_iff K p D).mp h)⟩
  obtain ⟨w,hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K D
  let ψ := ZMod.castHom (dvd_refl p) K
  apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
  apply ψ.injective
  rw [map_natCast, map_natCast]
  refine Children.siblings hq hD (NeZero.ne (D : K)) hw
    (fun t => (residueCount A t : K)) ?_ x i j
  intro ζ hζ
  apply group_by_residue hζ
  apply integral_mask_at_root (k := u-v) (hs.2 u hu v hv hne)
  rw [hd]
  exact isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mpr hζ

omit [NeZero N] in
theorem residueCount_prefix [NeZero D] (A : Finset (ZMod N)) {z : ℕ} (hz : z < D) :
    residueCount A (↑z : ZMod D) = (prefixSet A D z).card := by
  unfold residueCount prefixSet
  apply congrArg Finset.card
  ext x
  simp only [mem_filter, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hz]

theorem order_of_same_r (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hN : N = q^a*(p^b*r))
    {u v : ZMod N} (he : u.val % r = v.val % r) (hne : u.val % q^a ≠ v.val % q^a) :
    ∃ h < a, ∃ j ≤ b, addOrderOf (u-v) = p^j * q^(h+1) := by
  have hqN : q^a ∣ N := (dvd_mul_right _ _).trans hN.symm.dvd
  have hrN : r ∣ N :=
    (dvd_mul_of_dvd_right (dvd_mul_left r (p^b)) (q^a)).trans hN.symm.dvd
  have h1 := (residue_dvd_iff hrN u v).mpr he
  have h2 := (residue_dvd_iff hqN u v).not.mpr hne
  have hd : addOrderOf (u-v) ∣ p^b * q^a := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [nsmul_eq_mul]
    conv_lhs => rhs; rw [← ZMod.natCast_zmod_val (u-v)]
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    have hN' : N = p^b * q^a * r := hN.trans (by ac_rfl)
    exact hN'.dvd.trans (Nat.mul_dvd_mul_left _ h1)
  have hnd : ¬ addOrderOf (u-v) ∣ p^b*r := by
    intro h
    have ht := addOrderOf_dvd_iff_nsmul_eq_zero.mp h
    rw [nsmul_eq_mul] at ht
    have hmul : N ∣ p^b*r*(u-v).val := by
      rwa [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
    have hcop : Nat.Coprime (q^a) (p^b*r) :=
      ((((Nat.coprime_primes hq hp).mpr (Ne.symm hpq.ne)).pow_right b).mul_right
        ((Nat.coprime_primes hq hr).mpr hqr.ne)).pow_left a
    exact h2 (hcop.dvd_of_dvd_mul_left (hqN.trans hmul))
  obtain ⟨d,e,hd',he',hde⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd'
  obtain ⟨l,hl,rfl⟩ := (Nat.dvd_prime_pow hq).mp he'
  cases l with
  | zero =>
    rw [pow_zero,mul_one] at hde
    exact (hnd (hde.dvd.trans (dvd_mul_of_dvd_left (pow_dvd_pow p hj) r))).elim
  | succ h => exact ⟨h,hl,j,hj,hde⟩

theorem spectral_sibling_mod_of_same_r (hs : SpectralPair A B) (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hN : N = q^a*(p^b*r)) {u v : ZMod N} (hu : u ∈ B) (hv : v ∈ B)
    (he : u.val % r = v.val % r) (hne : u.val % q^a ≠ v.val % q^a) :
    ∃ h < a, ∀ z < q^h, ∀ i j : Fin q,
      (prefixSet A (q^(h+1)) (z+i.val*q^h)).card % p =
        (prefixSet A (q^(h+1)) (z+j.val*q^h)).card % p := by
  obtain ⟨h,hh,k,_,hd⟩ := order_of_same_r hp hq hr hpq hqr hN he hne
  let _ : NeZero (q^(h+1)) := ⟨(pow_pos hq.pos _).ne'⟩
  have hc : ¬ p ∣ q^(h+1) :=
    fun w => hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow w))
  have huv : u ≠ v := fun e => hne (by rw [e])
  refine ⟨h,hh,fun z hz i j => ?_⟩
  rw [← residueCount_prefix A (child_lt hz i), ← residueCount_prefix A (child_lt hz j),
    Nat.cast_add, Nat.cast_add]
  exact spectral_sibling_mod hs hp hq rfl hc hu hv huv hd z i.val j.val

end TriplePriority
