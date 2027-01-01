module

public import Cui.Triple.LeafOrder

/-!
# Character sums on a partial q-prefix

If the two column labels already agree through digit s, a row prefix of
length b−s suffices to make the removed q-phase constant. The binary
coordinate is discarded only in the conclusion over characteristic two.
-/

@[expose] public section

namespace TriplePriority
open Finset ZMod

variable {N p q r a b c t s : ℕ} [NeZero N] {F : Finset (ZMod N)}
    {u v : ZMod N}

theorem line_component (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : 2 < p) (hpq : p < q) (hqr : q < r) (hN : N = 2^c*(q^b*(p^a*r)))
    (hadd : t+s = b) (he : u.val % r = v.val % r)
    (hprefix : u.val % q^s = v.val % q^s) :
    ∃ y : ZMod N, (↑(q^t) : ZMod N) * ((u-v)-y) = 0 ∧
      ∀ k, q^b*(p^a*r) ∣ y.val*k ↔ p^pDepth p a u v ∣ k := by
  obtain ⟨y,hk,ht⟩ := leaf_has_component hp hq hr hp2 hpq hqr hN u v
  simp only [ite_eq_left he,mul_one] at ht
  refine ⟨y,?_,ht⟩
  let M := 2^c*(p^a*r)
  have hfac : N = q^b*M := hN.trans (Nat.mul_left_comm ..)
  have hsN : q^s ∣ N :=
    (pow_dvd_pow q (show s ≤ b by omega)).trans ((dvd_mul_right _ _).trans hfac.symm.dvd)
  have hqp := (Nat.coprime_primes hq hp).mpr hpq.ne'
  have hy : q^b ∣ y.val :=
    ((hqp.pow_left b).pow_right (pDepth p a u v)).dvd_of_dvd_mul_right
      ((dvd_mul_right _ _).trans ((ht _).mpr dvd_rfl))
  have hys : q^s ∣ y.val := (pow_dvd_pow q (show s ≤ b by omega)).trans hy
  have h1 : q^s ∣ ((u-v)-y).val := by
    rw [residue_dvd_iff hsN, Nat.mod_eq_zero_of_dvd hys]
    exact Nat.mod_eq_zero_of_dvd ((residue_dvd_iff hsN u v).mpr hprefix)
  have h2 := (step_mul_eq_zero_iff (hfac.trans (mul_comm ..)) _).mp hk
  have hc : (q^s).Coprime M :=
    ((((Nat.coprime_primes hq Nat.prime_two).mpr (hp2.trans hpq).ne').pow_right c).mul_right
      ((hqp.pow_right a).mul_right ((Nat.coprime_primes hq hr).mpr hqr.ne))).pow_left s
  have hNt : N = (q^s*M)*q^t := by rw [hfac,← hadd,pow_add]; ac_rfl
  exact (step_mul_eq_zero_iff hNt _).mpr (hc.mul_dvd_of_dvd_of_dvd h1 h2)

theorem line_leaf_same_r (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : 2 < p) (hpq : p < q) (hqr : q < r) (hN : N = 2^c*(q^b*(p^a*r)))
    (hadd : t+s = b) {z : ℕ} (hleaf : ∀ x ∈ F, x.val % q^t = z)
    (he : u.val % r = v.val % r) (hprefix : u.val % q^s = v.val % q^s)
    (hz : mask F (u-v) = 0) : ModZero F (p^pDepth p a u v) := by
  obtain ⟨y,hk,ht⟩ := line_component hp hq hr hp2 hpq hqr hN hadd he hprefix
  obtain ⟨l,hl⟩ := leaf_complex_order hN (pow_pos hp.pos _) ht
  have hf : prefixSet F (q^t) z = F := filter_true_of_mem hleaf
  apply modZero_of_mask (hp.odd_of_ne_two hp2.ne').pow _ hl
  rw [← hf]
  apply prefix_unshift _ _ _ _ _ hk
  rw [hf,add_sub_cancel,hz]

theorem line_leaf_reduced_zero (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : 2 < p) (hpq : p < q) (hqr : q < r) (hN : N = 2^c*(q^b*(p^a*r)))
    (hadd : t+s = b) {z : ℕ} (hleaf : ∀ x ∈ F, x.val % q^t = z)
    (he : u.val % r = v.val % r) (hprefix : u.val % q^s = v.val % q^s)
    (hz : ModZero F (p^pDepth p a u v)) {w : FTwo}
    (hw : IsPrimitiveRoot w (q^b*(p^a*r))) :
    ∑ x ∈ F, w^(x*(u-v)).val = 0 := by
  obtain ⟨y,hk,ht⟩ := line_component hp hq hr hp2 hpq hqr hN hadd he hprefix
  have hn : w^N = 1 := (hw.pow_eq_one_iff_dvd _).mpr
    ((dvd_mul_left _ _).trans hN.symm.dvd)
  have hroot : IsPrimitiveRoot (w^y.val) (p^pDepth p a u v) := by
    constructor
    · rw [← pow_mul, hw.pow_eq_one_iff_dvd]
      exact (ht _).mpr dvd_rfl
    · intro k h
      rw [← pow_mul, hw.pow_eq_one_iff_dvd] at h
      exact (ht _).mp h
  have hmod (n) : w^(n % N) = w^n := by
    calc
      _ = w^(n%N + N*(n/N)) := by rw [pow_add,pow_mul,hn,one_pow,mul_one]
      _ = w^n := by rw [Nat.mod_add_div]
  calc
    _ = (∑ x ∈ F, (w^y.val)^x.val) * w^((z : ZMod N)*((u-v)-y)).val := by
      rw [Finset.sum_mul]
      refine sum_congr rfl fun x hx => ?_
      have hv : x.val = z + q^t*(x.val / q^t) := by rw [← hleaf x hx,Nat.mod_add_div]
      have hconst : x*((u-v)-y) = (z : ZMod N)*((u-v)-y) := by
        conv_lhs => lhs; rw [← ZMod.natCast_zmod_val x,hv]
        rw [Nat.cast_add,Nat.cast_mul,add_mul,mul_comm (↑(q^t) : ZMod N),
          mul_assoc,hk,mul_zero,add_zero]
      rw [show x*(u-v) = x*y + x*((u-v)-y) by rw [← mul_add,add_sub_cancel],
        phase_add _ _ hn,hconst,ZMod.val_mul,hmod,pow_mul']
    _ = 0 := by rw [hz _ hroot,zero_mul]

end TriplePriority
