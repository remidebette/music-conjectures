module

public import Cui.Triple.MixedMod

/-!
# Cancellation on full lines of the odd projection

The p and q labels and the r-coordinate determine each point of F
even though it can carry an additional binary label. Translation along
the lines is a permutation in the odd projection only.
-/

@[expose] public section

namespace TriplePriority
open Finset ZMod

variable {N p q r a b c : ℕ} [NeZero N]

theorem mod_eq_of_three (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hN : N = 2^c*(q^b*(p^a*r)))
    {x y : ZMod N} (heP : x.val%p^a = y.val%p^a)
    (heQ : x.val%q^b = y.val%q^b) (heR : x.val%r = y.val%r) :
    x.val%(q^b*(p^a*r)) = y.val%(q^b*(p^a*r)) := by
  have hR : q^b*(p^a*r) ∣ N := (dvd_mul_left _ _).trans hN.symm.dvd
  have h1 := (dvd_mul_of_dvd_right (dvd_mul_right (p^a) r) (q^b)).trans hR
  have h2 := (dvd_mul_right (q^b) _).trans hR
  have h3 := (dvd_mul_of_dvd_right (dvd_mul_left r (p^a)) (q^b)).trans hR
  have hcop : (q^b).Coprime (p^a*r) := ((((Nat.coprime_primes hq hp).mpr hpq.ne').pow_right a).mul_right
    ((Nat.coprime_primes hq hr).mpr hqr.ne)).pow_left b
  have hcop' := ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne).pow_left a
  rw [← residue_dvd_iff hR]
  exact hcop.mul_dvd_of_dvd_of_dvd ((residue_dvd_iff h2 x y).mpr heQ)
    (hcop'.mul_dvd_of_dvd_of_dvd ((residue_dvd_iff h1 x y).mpr heP)
      ((residue_dvd_iff h3 x y).mpr heR))

private theorem line_phase_eq {R : ℕ} (hd : R ∣ N)
    {w : FTwo} (hw : IsPrimitiveRoot w R) (u x z : ZMod N)
    (he : R ∣ (x-z).val * u.val) :
    w^(x*u).val = w^(z*u).val := by
  have h : (x*u).val%R = (z*u).val%R := by
    rw [← residue_dvd_iff hd, ← sub_mul, val_mul, Nat.dvd_iff_mod_eq_zero,
      Nat.mod_mod_of_dvd _ hd]
    exact Nat.mod_eq_zero_of_dvd he
  have hpow (n : ℕ) : w^(n % R) = w^n := by rw [hw.eq_orderOf, pow_mod_orderOf]
  exact (hpow _).symm.trans ((congrArg (fun n => w^n) h).trans (hpow _))

private theorem shift_mod {R D : ℕ} (hd : R ∣ N) (hD : R ∣ D) (x : ZMod N) :
    (x+(D : ZMod N)).val % R = x.val % R := by
  rw [← residue_dvd_iff hd, add_sub_cancel_left,val_natCast, Nat.dvd_iff_mod_eq_zero,
    Nat.mod_mod_of_dvd _ hd]
  exact Nat.mod_eq_zero_of_dvd hD

section

variable (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hN : N = 2^c*(q^b*(p^a*r)))
    {w : FTwo} (hw : IsPrimitiveRoot w (q^b*(p^a*r)))
    (F : Finset (ZMod N))
    (hinj : ∀ x ∈ F, ∀ y ∈ F, x.val%p^a = y.val%p^a →
      x.val%q^b = y.val%q^b → x.val%r = y.val%r → x = y)
    (hline : ∀ x ∈ F, ∀ k < r, ∃ y ∈ F, y.val%p^a = x.val%p^a ∧
      y.val%q^b = x.val%q^b ∧ y.val%r = k)

include hp hq hr hpq hqr hN hw hinj hline

/-- A line rotation multiplies the sum by a nontrivial r-character. -/
theorem line_cross_zero (y z : ZMod N) (hne : y.val%r ≠ z.val%r) :
    (∑ x ∈ F, w^(x*(y-z)).val) = 0 := by
  let R := q^b*(p^a*r)
  let J := q^b*p^a
  have hR : R ∣ N := (dvd_mul_left _ _).trans hN.symm.dvd
  have he : R = J*r := (mul_assoc (q^b) (p^a) r).symm
  have hJ : J ∣ N := (dvd_mul_right J r).trans (he.symm.dvd.trans hR)
  have hrN : r ∣ N := (dvd_mul_left r J).trans (he.symm.dvd.trans hR)
  have hpJ : p^a ∣ J := dvd_mul_left _ _
  have hqJ : q^b ∣ J := dvd_mul_right _ _
  have hstep : w^((J : ZMod N)*(y-z)).val ≠ 1 := by
    intro h
    have hu : R ∣ ((J : ZMod N)*(y-z)).val := (hw.pow_eq_one_iff_dvd _).mp h
    rw [val_mul, Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ hR,
      ← Nat.dvd_iff_mod_eq_zero] at hu
    have hJpos : 0 < J := Nat.mul_pos (pow_pos hq.pos _) (pow_pos hp.pos _)
    have hlt : J < N := by
      have hJlt : J < J*r := by simpa using Nat.mul_lt_mul_of_pos_left hr.one_lt hJpos
      exact hJlt.trans_le (Nat.le_of_dvd (NeZero.pos N) (he.symm.dvd.trans hR))
    rw [ZMod.val_natCast_of_lt hlt, he] at hu
    exact hne ((residue_dvd_iff hrN _ _).mp (Nat.dvd_of_mul_dvd_mul_left hJpos hu))
  have hnext (x : F) : ∃ t : F, t.val.val % R = (x.val+(J : ZMod N)).val % R := by
    obtain ⟨t,ht,htp,htq,htr⟩ := hline x.val x.property _ (Nat.mod_lt (x.val+(J : ZMod N)).val hr.pos)
    exact ⟨⟨t,ht⟩, mod_eq_of_three hp hq hr hpq hqr hN
      (htp.trans (shift_mod (hpJ.trans hJ) hpJ x.val).symm)
      (htq.trans (shift_mod (hqJ.trans hJ) hqJ x.val).symm) htr⟩
  choose f hf using hnext
  have hin : Function.Injective f := by
    intro x t h
    have hx := hf x
    rw [h,hf t] at hx
    rw [← residue_dvd_iff hR, add_sub_add_right_eq_sub, residue_dvd_iff hR] at hx
    have hres (D : ℕ) (hd : D ∣ R) : x.val.val%D = t.val.val%D := by
      rw [← Nat.mod_mod_of_dvd x.val.val hd,← hx,Nat.mod_mod_of_dvd t.val.val hd]
    exact Subtype.ext (hinj _ x.property _ t.property
      (hres _ (hpJ.trans ((dvd_mul_right J r).trans he.symm.dvd)))
      (hres _ (hqJ.trans ((dvd_mul_right J r).trans he.symm.dvd)))
      (hres _ ((dvd_mul_left r J).trans he.symm.dvd)))
  let e : F ≃ F := Equiv.ofBijective f (Fintype.bijective_iff_injective_and_card f |>.mpr ⟨hin,rfl⟩)
  have hwN := (hw.pow_eq_one_iff_dvd _).mpr hR
  have ht (x : F) :
      w^((e x).val*(y-z)).val = w^(x.val*(y-z)).val * w^((J : ZMod N)*(y-z)).val := by
    rw [← phase_add _ _ hwN,← add_mul]
    exact line_phase_eq hR hw _ _ _ (dvd_mul_of_dvd_left
      ((residue_dvd_iff hR _ _).mpr (hf x)) _)
  have hsum := Equiv.sum_comp e (fun x : F => w^(x.val*(y-z)).val)
  simp only [ht, ← Finset.sum_mul] at hsum
  rw [Finset.sum_coe_sort F (fun x => w^(x*(y-z)).val)] at hsum
  exact (mul_eq_zero.mp (show (∑ x ∈ F, w^(x*(y-z)).val) *
      (w^((J : ZMod N)*(y-z)).val-1) = 0 by
    rw [mul_sub,hsum,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr hstep)

omit hqr hr in
/-- All slices have the same sum when the frequency is trivial on r. -/
theorem line_slice_compare (y z : ZMod N) (he : y.val%r = z.val%r)
    {k l : ℕ} (hk : k < r) (hl : l < r) :
    (∑ x ∈ prefixSet F r k, w^(x*(y-z)).val) =
      ∑ x ∈ prefixSet F r l, w^(x*(y-z)).val := by
  let C := fun j => prefixSet F r j
  have hit (i j : ℕ) (hj : j < r) (u : C i) :
      ∃ v : C j, v.val.val%p^a = u.val.val%p^a ∧ v.val.val%q^b = u.val.val%q^b := by
    obtain ⟨t,ht,hp',hq',hr'⟩ := hline u.val (mem_filter.mp u.property).1 j hj
    exact ⟨⟨t,mem_filter.mpr ⟨ht,hr'⟩⟩,hp',hq'⟩
  have ext (i) (u v : C i) (hP : u.val.val%p^a = v.val.val%p^a)
      (hQ : u.val.val%q^b = v.val.val%q^b) : u = v := by
    obtain ⟨hu,hu'⟩ := mem_filter.mp u.property
    obtain ⟨hv,hv'⟩ := mem_filter.mp v.property
    exact Subtype.ext (hinj _ hu _ hv hP hQ (hu'.trans hv'.symm))
  choose f hf using hit k l hl
  choose g hg using hit l k hk
  let e : C k ≃ C l :=
    ⟨f,g,fun x => ext _ _ x (((hg _).1).trans (hf x).1) (((hg _).2).trans (hf x).2),
      fun u => ext _ _ u (((hf _).1).trans (hg u).1) (((hf _).2).trans (hg u).2)⟩
  have hR : q^b*(p^a*r) ∣ N := (dvd_mul_left _ _).trans hN.symm.dvd
  have hP := (dvd_mul_of_dvd_right (dvd_mul_right (p^a) r) (q^b)).trans hR
  have hQ := (dvd_mul_right (q^b) _).trans hR
  have hrN := (dvd_mul_of_dvd_right (dvd_mul_left r (p^a)) (q^b)).trans hR
  have hcop := (((Nat.coprime_primes hq hp).mpr hpq.ne').pow_left b).pow_right a
  rw [← sum_coe_sort (prefixSet F r k),← sum_coe_sort (prefixSet F r l)]
  refine Fintype.sum_equiv e (fun x => w^(x.val*(y-z)).val)
    (fun x => w^(x.val*(y-z)).val) fun x => ?_
  apply line_phase_eq hR hw
  rw [← mul_assoc]
  exact Nat.mul_dvd_mul (hcop.mul_dvd_of_dvd_of_dvd
    ((residue_dvd_iff hQ _ _).mpr (hf x).2.symm)
    ((residue_dvd_iff hP _ _).mpr (hf x).1.symm)) ((residue_dvd_iff hrN _ _).mpr he)

end

/-- Across distinct r-labels the whole line cancels. At equal r-labels
any one slice suffices, since r is odd in characteristic two. -/
theorem line_cancel (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : 2 < p) (hpq : p < q) (hqr : q < r)
    (hN : N = 2^c*(q^b*(p^a*r))) {w : FTwo} (hw : IsPrimitiveRoot w (q^b*(p^a*r)))
    (F : Finset (ZMod N))
    (hinj : ∀ x ∈ F, ∀ y ∈ F, x.val%p^a = y.val%p^a →
      x.val%q^b = y.val%q^b → x.val%r = y.val%r → x = y)
    (hline : ∀ x ∈ F, ∀ k < r, ∃ y ∈ F, y.val%p^a = x.val%p^a ∧
      y.val%q^b = x.val%q^b ∧ y.val%r = k)
    (y z : ZMod N) {k : ℕ} (hk : k < r) :
    (∑ x ∈ F, w^(x*(y-z)).val) = if y.val%r = z.val%r then
      ∑ x ∈ prefixSet F r k, w^(x*(y-z)).val else 0 := by
  by_cases he : y.val%r = z.val%r
  swap
  · rw [ite_eq_right he]
    exact line_cross_zero hp hq hr hpq hqr hN hw F hinj hline y z he
  rw [ite_eq_left he]
  have hm : ∀ x ∈ F, x.val%r ∈ range r := fun x _ => mem_range.mpr (Nat.mod_lt _ hr.pos)
  rw [← sum_fiberwise_of_maps_to (g := fun x : ZMod N => x.val % r) hm]
  have hodd := hr.odd_of_ne_two ((hp2.trans hpq).trans hqr).ne'
  have hcast : (r : FTwo) = 1 := by
    rw [CharP.cast_eq_mod FTwo 2,Nat.odd_iff.mp hodd,Nat.cast_one]
  calc
    _ = ∑ _j ∈ range r, ∑ x ∈ prefixSet F r k, w^(x*(y-z)).val := by
      refine sum_congr rfl fun j hj => ?_
      exact line_slice_compare hp hq hpq hN hw F hinj hline y z he (mem_range.mp hj) hk
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,hcast,one_mul]

end TriplePriority
