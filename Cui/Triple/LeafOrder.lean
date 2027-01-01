module

public import Cui.Triple.ShiftTransfer
public import Cui.Triple.MixedMod

/-!
# Orders on an exact leaf

The depth records the exponent of the order of the difference in the
p-component. At coinciding labels it is zero, even for a zero difference.
-/

@[expose] public section

namespace TriplePriority
open Finset ZMod

variable {N p q r a b c D M : ℕ} [NeZero N]
    {u v w : ZMod N} {F : Finset (ZMod N)}

def pDepth (p a : ℕ) (u v : ZMod N) : ℕ :=
  if p^a ∣ (u-v).val then 0 else a - (u-v).val.factorization p

omit [NeZero N] in
theorem pDepth_bound (p a : ℕ) (u v : ZMod N) : pDepth p a u v ≤ a := by
  unfold pDepth
  split <;> omega

theorem pDepth_iff (hp : p.Prime) (hd : p^a ∣ N) (e : ℕ) :
    pDepth p a u v ≤ e ↔ u.val % p^(a-e) = v.val % p^(a-e) := by
  rw [← residue_dvd_iff ((pow_dvd_pow p (Nat.sub_le a e)).trans hd)]
  unfold pDepth
  split
  next h => exact iff_of_true (Nat.zero_le e) ((pow_dvd_pow p (Nat.sub_le a e)).trans h)
  next h =>
    have hn : (u-v).val ≠ 0 := fun he => h (he ▸ dvd_zero _)
    rw [hp.pow_dvd_iff_le_factorization hn]
    omega

theorem pDepth_pos (hp : p.Prime) (hd : p^a ∣ N)
    (hne : u.val % p^a ≠ v.val % p^a) : 0 < pDepth p a u v := by
  rw [← not_le, pDepth_iff hp hd, Nat.sub_zero]
  exact hne

theorem pDepth_symm (hp : p.Prime) (hd : p^a ∣ N) (u v : ZMod N) :
    pDepth p a u v = pDepth p a v u := by
  apply le_antisymm
  · rw [pDepth_iff hp hd]
    exact ((pDepth_iff hp hd _).mp (le_refl (pDepth p a v u))).symm
  · rw [pDepth_iff hp hd]
    exact ((pDepth_iff hp hd _).mp (le_refl (pDepth p a u v))).symm

theorem pDepth_le (hp : p.Prime) (hd : p^a ∣ N) {u v w : ZMod N} :
    pDepth p a v w ≤ max (pDepth p a u v) (pDepth p a u w) := by
  rw [pDepth_iff hp hd]
  exact ((pDepth_iff hp hd _).mp (le_max_left (pDepth p a u v) _)).symm.trans
    ((pDepth_iff hp hd _).mp (le_max_right _ (pDepth p a u w)))

theorem pDepth_ultra (hp : p.Prime) (hd : p^a ∣ N)
    (hlt : pDepth p a u v < pDepth p a u w) :
    pDepth p a v w = pDepth p a u w := by
  have h := pDepth_le (u := u) (v := v) (w := w) hp hd
  have h' := pDepth_le (u := v) (v := u) (w := w) hp hd
  rw [pDepth_symm hp hd v u] at h'
  omega

omit [NeZero N] in
theorem pDepth_kill_iff (hp : p.Prime) (a : ℕ) (u v : ZMod N) (k : ℕ) :
    p^a ∣ (u-v).val*k ↔ p^pDepth p a u v ∣ k := by
  unfold pDepth
  split
  next h => exact iff_of_true (dvd_mul_of_dvd_left h k) (by simp)
  next h =>
    have hn : (u-v).val ≠ 0 := fun he => h (he ▸ dvd_zero _)
    let s := (u-v).val.factorization p
    have hl : s < a := lt_of_not_ge ((hp.pow_dvd_iff_le_factorization hn).not.mp h)
    have hnot : ¬p^(s+1) ∣ (u-v).val :=
      (hp.pow_dvd_iff_le_factorization hn).not.mpr (Nat.not_succ_le_self _)
    have hd : p^s ∣ (u-v).val := Nat.ordProj_dvd _ _
    obtain ⟨x,hx⟩ := hd
    have hx' : ¬p ∣ x := by
      intro hd'
      exact hnot (by rw [hx,pow_succ]; exact Nat.mul_dvd_mul_left _ hd')
    change p^a ∣ (u-v).val*k ↔ p^(a-s) ∣ k
    have he : p^a = p^s*p^(a-s) := by rw [← pow_add,Nat.add_sub_of_le hl.le]
    rw [he,hx,mul_assoc,Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)]
    exact ⟨((hp.coprime_iff_not_dvd.mpr hx').pow_left _).dvd_of_dvd_mul_left,
      fun h => dvd_mul_of_dvd_right h x⟩

/-- Split off the character component that is constant on one D-prefix. -/
theorem leaf_component (hN : N = D*M) (hcop : D.Coprime M) (z : ZMod N) :
    ∃ y : ZMod N, D ∣ y.val ∧ (D : ZMod N) * (z-y) = 0 ∧ y.val % M = z.val % M := by
  let _ : NeZero M := ⟨fun h => NeZero.ne N (by rw [hN,h,mul_zero])⟩
  have hM : M ∣ N := (dvd_mul_left _ _).trans hN.symm.dvd
  let π := ZMod.castHom hM (ZMod M)
  obtain ⟨x,hx⟩ := ((ZMod.isUnit_iff_coprime D M).mpr hcop).exists_right_inv
  let y := (D : ZMod N) * (x.val : ZMod N) * z
  have hy : π y = π z := by
    unfold y
    rw [map_mul,map_mul,map_natCast,map_natCast,natCast_zmod_val,hx,one_mul]
  have hd : M ∣ (z-y).val := by
    rw [← natCast_eq_zero_iff, ← map_natCast π,natCast_zmod_val,map_sub,hy,sub_self]
  refine ⟨y,?_,(step_mul_eq_zero_iff (hN.trans (mul_comm ..)) _).mpr hd,
    ((residue_dvd_iff hM z y).mp hd).symm⟩
  have hD : D ∣ N := (dvd_mul_right _ _).trans hN.symm.dvd
  let ρ := ZMod.castHom hD (ZMod D)
  unfold y
  rw [← natCast_eq_zero_iff, ← map_natCast ρ, natCast_zmod_val, map_mul, map_mul,
    map_natCast, natCast_self,zero_mul,zero_mul]


private theorem leaf_mul_dvd {d x y : ℕ} (h : x % d = y % d) (k : ℕ) :
    d ∣ x*k ↔ d ∣ y*k := by
  rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,Nat.mul_mod,
    Nat.mul_mod y k,h]

private theorem leaf_pair_dvd {j k l : ℕ} (h : j.Coprime k) :
    j*k ∣ l ↔ j ∣ l ∧ k ∣ l := by
  exact ⟨fun d => ⟨(dvd_mul_right _ _).trans d,(dvd_mul_left _ _).trans d⟩,
    fun a => h.mul_dvd_of_dvd_of_dvd a.1 a.2⟩

/-- Removing the q-component keeps the p- and r-components. The order
test is phrased by divisibility to work in both characteristics. -/
theorem leaf_order_test (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hN : N = 2^c*(q^b*(p^a*r)))
    {y : ZMod N} (hD : q^b ∣ y.val)
    (hy : y.val % (2^c*(p^a*r)) = (u-v).val % (2^c*(p^a*r))) (k : ℕ) :
    q^b*(p^a*r) ∣ y.val*k ↔
      p^pDepth p a u v * (if u.val % r = v.val % r then 1 else r) ∣ k := by
  have hpr := (Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne
  have hcop := ((((Nat.coprime_primes hq hp).mpr hpq.ne').pow_right a).mul_right
    ((Nat.coprime_primes hq hr).mpr hqr.ne)).pow_left b
  have hsub (d) (hd : d ∣ p^a*r) : y.val % d = (u-v).val % d := by
    have h := dvd_mul_of_dvd_right hd (2^c)
    rw [← Nat.mod_mod_of_dvd y.val h,hy,Nat.mod_mod_of_dvd _ h]
  have hrN : r ∣ N :=
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left _ (p^a)) (q^b)) (2^c)).trans
      hN.symm.dvd
  rw [leaf_pair_dvd hcop, leaf_pair_dvd (hpr.pow_left a),
    iff_true_intro (dvd_mul_of_dvd_left hD k), true_and,
    leaf_mul_dvd (hsub (p^a) (dvd_mul_right _ _)),
    leaf_mul_dvd (hsub r (dvd_mul_left _ _)),
    pDepth_kill_iff hp, hr.dvd_mul, residue_dvd_iff hrN]
  by_cases h : u.val % r = v.val % r
  · simp [h]
  · rw [ite_eq_right h, leaf_pair_dvd (hpr.pow_left _)]
    simp [h]

/-- A divisibility test at the odd conductor determines the complex
order up to a power of two. -/
theorem leaf_complex_order (hN : N = 2^c*D) {y : ZMod N} {d : ℕ} (hd : 0 < d)
    (h : ∀ k, D ∣ y.val*k ↔ d ∣ k) :
    ∃ j, addOrderOf y = 2^j*d := by
  have order (k) : addOrderOf y ∣ k ↔ N ∣ y.val*k := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,nsmul_eq_mul,← ZMod.natCast_eq_zero_iff,
      Nat.cast_mul,ZMod.natCast_zmod_val,mul_comm]
  have hlo : d ∣ addOrderOf y :=
    (h _).mp (((dvd_mul_left D _).trans hN.symm.dvd).trans ((order _).mp dvd_rfl))
  have hhi : addOrderOf y ∣ 2^c*d := by
    rw [order,mul_left_comm]
    exact hN.dvd.trans (Nat.mul_dvd_mul_left _ ((h _).mpr dvd_rfl))
  obtain ⟨n,hn⟩ := hlo
  rw [hn,mul_comm (2^c)] at hhi
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (Nat.dvd_of_mul_dvd_mul_left hd hhi)
  exact ⟨j,hn.trans (by rw [hj,mul_comm])⟩

private theorem leaf_const {z : ℕ} (hleaf : ∀ x ∈ F, x.val % D = z)
    {y : ZMod N} (hk : (D : ZMod N) * y = 0) (x) (hx : x ∈ F) :
    x*y = (z : ZMod N) * y := by
  have hv : x.val = z + D * (x.val/D) := by rw [← hleaf x hx,Nat.mod_add_div]
  conv_lhs => lhs; rw [← ZMod.natCast_zmod_val x,hv]
  rw [Nat.cast_add,Nat.cast_mul,add_mul,mul_comm (D : ZMod N),mul_assoc,hk,mul_zero,add_zero]

private theorem leaf_remove_phase {z : ℕ} (hleaf : ∀ x ∈ F, x.val % D = z)
    {y : ZMod N} (hk : (D : ZMod N) * (u-y) = 0) (hz : mask F u = 0) :
    mask F y = 0 := by
  have he : mask F u = mask F y * stdAddChar ((z : ZMod N) * (u-y)) := by
    unfold mask
    rw [Finset.sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [← leaf_const hleaf hk x hx, ← AddChar.map_add_eq_mul, ← mul_add, add_sub_cancel]
  rw [he] at hz
  exact (mul_eq_zero.mp hz).resolve_right ((primitive_value _).ne_zero (addOrderOf_pos _).ne')


theorem leaf_has_component (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : 2 < p) (hpq : p < q) (hqr : q < r) (hN : N = 2^c*(q^b*(p^a*r)))
    (u v : ZMod N) :
    ∃ y : ZMod N, (↑(q^b) : ZMod N) * ((u-v)-y) = 0 ∧
      ∀ k, q^b*(p^a*r) ∣ y.val*k ↔
        p^pDepth p a u v * (if u.val % r = v.val % r then 1 else r) ∣ k := by
  have hc : (q^b).Coprime (2^c*(p^a*r)) :=
    ((((Nat.coprime_primes hq Nat.prime_two).mpr (hp2.trans hpq).ne').pow_right c).mul_right
      ((((Nat.coprime_primes hq hp).mpr hpq.ne').pow_right a).mul_right
        ((Nat.coprime_primes hq hr).mpr hqr.ne))).pow_left b
  obtain ⟨y,hD,hk,hy⟩ := leaf_component (hN.trans (Nat.mul_left_comm ..)) hc (u-v)
  exact ⟨y,hk,leaf_order_test hp hq hr hpq hqr hN hD hy⟩

theorem leaf_same_r (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : 2 < p) (hpq : p < q) (hqr : q < r) (hN : N = 2^c*(q^b*(p^a*r)))
    {z : ℕ} (hleaf : ∀ x ∈ F, x.val % q^b = z)
    (he : u.val % r = v.val % r) (hz : mask F (u-v) = 0) :
    ModZero F (p^pDepth p a u v) := by
  obtain ⟨y,hk,ht⟩ := leaf_has_component hp hq hr hp2 hpq hqr hN u v
  simp only [ite_eq_left he,mul_one] at ht
  obtain ⟨l,hl⟩ := leaf_complex_order hN (pow_pos hp.pos _) ht
  exact modZero_of_mask (hp.odd_of_ne_two hp2.ne').pow (leaf_remove_phase hleaf hk hz) hl

theorem leaf_diff_r (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : 2 < p) (hpq : p < q) (hqr : q < r) (hN : N = 2^c*(q^b*(p^a*r)))
    {z : ℕ} (hleaf : ∀ x ∈ F, x.val % q^b = z)
    (he : u.val % r ≠ v.val % r) (hz : mask F (u-v) = 0) :
    ModZero F (p^pDepth p a u v * r) := by
  obtain ⟨y,hk,ht⟩ := leaf_has_component hp hq hr hp2 hpq hqr hN u v
  simp only [ite_eq_right he] at ht
  obtain ⟨l,hl⟩ := leaf_complex_order hN (Nat.mul_pos (pow_pos hp.pos _) hr.pos) ht
  have ho : Odd (p^pDepth p a u v*r) :=
    (hp.odd_of_ne_two hp2.ne').pow.mul (hr.odd_of_ne_two ((hp2.trans hpq).trans hqr).ne')
  exact modZero_of_mask ho (leaf_remove_phase hleaf hk hz) hl

/-- Restore the original odd phase on a leaf. Equality of r-labels
is used here, with all primitive substitutions available from ModZero. -/
theorem leaf_reduced_zero (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : 2 < p) (hpq : p < q) (hqr : q < r) (hN : N = 2^c*(q^b*(p^a*r)))
    {z : ℕ} (hleaf : ∀ x ∈ F, x.val % q^b = z)
    (he : u.val % r = v.val % r) (hz : ModZero F (p^pDepth p a u v))
    {w : FTwo} (hw : IsPrimitiveRoot w (q^b*(p^a*r))) :
    ∑ x ∈ F, w^(x*(u-v)).val = 0 := by
  obtain ⟨y,hk,ht⟩ := leaf_has_component hp hq hr hp2 hpq hqr hN u v
  simp only [ite_eq_left he,mul_one] at ht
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
      rw [show x*(u-v) = x*y + x*((u-v)-y) by rw [← mul_add,add_sub_cancel],
        phase_add _ _ hn, leaf_const hleaf hk x hx, ZMod.val_mul, hmod, pow_mul']
    _ = 0 := by rw [hz _ hroot, zero_mul]

end TriplePriority
