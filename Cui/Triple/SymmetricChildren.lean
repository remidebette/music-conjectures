module

public import Cui.Triple.OddMiddleFamily
public import Cui.Triple.AbsentLargest
public import Cui.Triple.EndpointRange

/-!
# Symmetric differences in a last q-parent

Independent primitive q-frequencies give exact equalities over the complex
numbers after the q-phase is removed. On a parent with a fixed r-label,
a common scalar can also be removed. Testing the resulting difference at
all primitive p-power roots in characteristic two makes a symmetric
difference constant on each last p-parent.
-/

@[expose] public section

namespace TriplePriority

open Finset ZMod AddChar Polynomial

variable {N p q r a b c β κ : ℕ} [NeZero N] {A B : Finset (ZMod N)}

/-- A p-label occurs in one specified child of the q-parent β. -/
def ChildHas (B : Finset (ZMod N)) (p q a b β : ℕ) (j : Fin q) (v : ℕ) : Prop :=
  ∃ y ∈ B, y.val % q^b = β + j.val * q^(b-1) ∧ y.val % p^a = v

/-- Change the unit on the other axes independently of the q-unit.
The complex mask in each child is evaluated at the dephased frequency. -/
theorem dephased_children {E α : ℕ} (hq : q.Prime) (hb : 0 < b)
    (hN : N = q^b * E) (hE : ¬ q ∣ E) (hα : α.Coprime E)
    {u : ZMod N} (hu : ¬ q ∣ u.val) (hz : mask B u = 0)
    (hβ : β < q^(b-1)) (j j' : Fin q) :
    mask (prefixSet B (q^b) (β+j.val*q^(b-1))) ((↑(q^b*α) : ZMod N)*u) =
    mask (prefixSet B (q^b) (β+j'.val*q^(b-1))) ((↑(q^b*α) : ZMod N)*u) := by
  let D := q^b
  have hd : 0 < D := pow_pos hq.pos b
  let _ : NeZero D := ⟨hd.ne'⟩
  have hDN : D ∣ N := (dvd_mul_right _ _).trans hN.symm.dvd
  have hDE : D.Coprime E := (hq.coprime_iff_not_dvd.mpr hE).pow_left b
  have hω : IsPrimitiveRoot (stdAddChar ((E : ZMod N)*u)) D := by
    have ho := order_of_step hDN
    rw [show N / D = E by rw [hN]; exact Nat.mul_div_cancel_left _ hd] at ho
    have hw : IsPrimitiveRoot (stdAddChar (E : ZMod N)) D :=
      ho ▸ primitive_value (E : ZMod N)
    have hw' := hw.pow_of_coprime u.val ((hq.coprime_iff_not_dvd.mpr hu).symm.pow_right b)
    rwa [← map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm] at hw'
  let W (v : ZMod D) := mask (prefixSet B D v.val) ((↑(D*α) : ZMod N)*u)
  have hvanish (ξ : ℂ) (hξ : IsPrimitiveRoot ξ D) :
      ∑ v : ZMod D, W v * ξ^v.val = 0 := by
    obtain ⟨k, _, hk, rfl⟩ := hω.isPrimitiveRoot_iff.mp hξ
    have hunit : (D*α+k*E).Coprime N := by
      rw [hN, Nat.coprime_mul_iff_right]
      constructor
      · rw [add_comm, Nat.coprime_add_mul_left_left]
        exact hk.mul_left hDE.symm
      · rw [Nat.coprime_add_mul_right_left]
        exact hDE.mul_left hα
    have hz' := mask_eq_zero_of_order B hz (shift_unit_order _ hunit u)
    refine Eq.trans ?_ hz'
    unfold mask
    rw [← sum_prefix_zmod (D := D) B]
    refine sum_congr rfl fun v _ => ?_
    unfold W mask
    rw [Finset.sum_mul]
    refine sum_congr rfl fun y hy => ?_
    have he : (stdAddChar ((E : ZMod N)*u) ^ k) ^ v.val =
        (stdAddChar ((E : ZMod N)*u) ^ k) ^ y.val := by
      rw [← (show y.val % D = v.val from (mem_filter.mp hy).2)]
      exact (pow_eq_pow_mod _ hξ.pow_eq_one).symm
    rw [he, ← map_nsmul_eq_pow, ← map_nsmul_eq_pow, nsmul_eq_mul, nsmul_eq_mul,
      ZMod.natCast_zmod_val, ← map_add_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    congr 2
    ring
  have hD : D = q^(b-1+1) := by rw [Nat.sub_add_cancel hb]
  have hh := Children.siblings hq hD (NeZero.ne (D : ℂ)) hω W hvanish (↑β) j.val j'.val
  have hlt (i : Fin q) : β+i.val*q^(b-1) < D := hD.symm ▸ child_lt hβ i
  unfold W at hh
  rw [← Nat.cast_add, ← Nat.cast_add, ZMod.val_cast_of_lt (hlt j),
    ZMod.val_cast_of_lt (hlt j')] at hh
  exact hh

/-- Remove one more phase when all contributing labels have the
same residue. -/
private theorem mask_fixed_phase {F : Finset (ZMod N)} (z δ : ZMod N)
    (hδ : (r : ZMod N) * δ = 0) (hκ : ∀ y ∈ F, y.val % r = κ) :
    mask F (z+δ) = mask F z * stdAddChar ((κ : ZMod N) * δ) := by
  unfold mask
  rw [Finset.sum_mul]
  refine sum_congr rfl fun y hy => ?_
  have he : y * δ = (κ : ZMod N) * δ := by
    have hv : y.val = κ + r * (y.val / r) := by rw [← hκ y hy, Nat.mod_add_div]
    conv_lhs => lhs; rw [← ZMod.natCast_zmod_val y, hv]
    rw [Nat.cast_add, Nat.cast_mul, add_mul, mul_comm (r : ZMod N), mul_assoc, hδ, mul_zero,
      add_zero]
  rw [mul_add, he, map_add_eq_mul]

omit [NeZero N] in
private theorem siblings_r_const
    (hκ : ∀ y ∈ prefixSet B (q^(b-1)) β, y.val % r = κ)
    (hβ : β < q^(b-1)) (j : Fin q) :
    ∀ y ∈ prefixSet B (q^b) (β+j.val*q^(b-1)), y.val % r = κ := by
  intro y hy
  obtain ⟨hy, he⟩ := mem_filter.mp hy
  apply hκ y
  have hD : q^(b-1) ∣ q^b := Nat.pow_dvd_pow q (Nat.sub_le _ _)
  exact mem_filter.mpr ⟨hy, by rw [← Nat.mod_mod_of_dvd y.val hD, he,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hβ]⟩

theorem symmetric_child_mask (h : BadMiddle A B p q r b) (hAp : FullFirst A p)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hN : N = 2^c*(q^b*(p^a*r))) (hβ : β < q^(b-1))
    (hκ : ∀ y ∈ prefixSet B (q^(b-1)) β, y.val % r = κ)
    (j j' : Fin q) :
    ∃ (z : ZMod N) (l : ℕ), addOrderOf z = 2^l*p^a ∧
      mask (prefixSet B (q^b) (β+j.val*q^(b-1))) z =
      mask (prefixSet B (q^b) (β+j'.val*q^(b-1))) z := by
  obtain ⟨x,y,hp',hq'⟩ := Star.vary_together
    (fun x : A => x.val.val % p) (fun x : A => x.val.val % q)
    (fullFirst_varies hp hAp) (fullFirst_varies hq h.first_left)
  let u := x.val - y.val
  have hne : x.val ≠ y.val := fun he => hp' (by rw [he])
  have hzero : mask B u = 0 := h.pair.symm.2 _ x.property _ y.property hne
  let W := 2^c*p^a
  have hN' : N = q^b*(W*r) := by unfold W; rw [hN]; ac_rfl
  have hN'' : N = q^b*r*(2^c*p^a) := by rw [hN]; ac_rfl
  have hqN : q ∣ N := (dvd_pow_self q (by omega : b ≠ 0)).trans
    ((dvd_mul_right _ _).trans hN'.symm.dvd)
  have hpN : p ∣ N := (dvd_pow_self p (by omega : a ≠ 0)).trans
    ((dvd_mul_of_dvd_right (dvd_mul_left _ _) _).trans hN''.symm.dvd)
  have hqu : ¬ q ∣ u.val := (residue_dvd_iff hqN x.val y.val).not.mpr hq'
  have hpu : ¬ p ∣ u.val := (residue_dvd_iff hpN x.val y.val).not.mpr hp'
  have hqW : ¬ q ∣ W*r := hq.coprime_iff_not_dvd.mp
    (((((Nat.coprime_primes hq Nat.prime_two).mpr (hp2.trans hpq).ne').pow_right c).mul_right
      (((Nat.coprime_primes hq hp).mpr hpq.ne').pow_right a)).mul_right
      ((Nat.coprime_primes hq hr).mpr hqr.ne))
  have hrW : r.Coprime W :=
    (((Nat.coprime_primes hr Nat.prime_two).mpr ((hp2.trans hpq).trans hqr).ne').pow_right c).mul_right
      (((Nat.coprime_primes hr hp).mpr (hpq.trans hqr).ne').pow_right a)
  have hu : (r+W).Coprime (W*r) := by
    rw [Nat.coprime_mul_iff_right, Nat.coprime_add_self_left, Nat.coprime_self_add_left]
    exact ⟨hrW, hrW.symm⟩
  have hchild := dephased_children hq (by omega : 0 < b) hN' hqW hu hqu hzero hβ j j'
  have hpr : ¬ p ∣ q^b*r := hp.coprime_iff_not_dvd.mp
    ((((Nat.coprime_primes hp hq).mpr hpq.ne).pow_right b).mul_right
      ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne))
  obtain ⟨l, hl⟩ := full_order_after_shift hp (by omega : 1 ≤ a) hN'' hpr hpu
  let z := (↑(q^b*r) : ZMod N)*u
  let δ := (↑(q^b*W) : ZMod N)*u
  have hδ : (r : ZMod N)*δ = 0 := by
    unfold δ
    rw [← mul_assoc, ← Nat.cast_mul, show r*(q^b*W) = N by rw [hN']; ac_rfl,
      ZMod.natCast_self, zero_mul]
  have he : (↑(q^b*(r+W)) : ZMod N)*u = z+δ := by
    unfold z δ
    rw [mul_add, Nat.cast_add, add_mul]
  rw [he, mask_fixed_phase z δ hδ (siblings_r_const hκ hβ j),
      mask_fixed_phase z δ hδ (siblings_r_const hκ hβ j')] at hchild
  exact ⟨z, l, hl, mul_right_cancel₀
    ((primitive_value _).ne_zero (addOrderOf_pos _).ne') hchild⟩

/-- Simplicity of labels follows from projection on the entire odd
part. The binary label need not be constant on this parent. -/
theorem child_simple_label (h : BadMiddle A B p q r b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (hN : N = 2^c*(q^b*(p^a*r)))
    (hβ : β < q^(b-1)) (hκ : ∀ y ∈ prefixSet B (q^(b-1)) β, y.val % r = κ)
    (j : Fin q) (v : ℕ) :
    (prefixSet (prefixSet B (q^b) (β+j.val*q^(b-1))) (p^a) v).card ≤ 1 := by
  let D := q^b*(p^a*r)
  let _ : NeZero D := ⟨fun hd => NeZero.ne N (by unfold D at hd; rw [hN, hd, mul_zero])⟩
  have hd : D ∣ N := (dvd_mul_left _ _).trans hN.symm.dvd
  have hm : Odd B.card := by
    rw [← h.pair.1, h.size]
    exact ((hp.odd_of_ne_two hp2.ne').mul (hq.odd_of_ne_two (hp2.trans hpq).ne')).mul
      (hr.odd_of_ne_two ((hp2.trans hpq).trans hqr).ne')
  have h2 : ¬ 2 ∣ B.card :=
    fun h0 => Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr h0)
  have hcop : (p^a).Coprime r :=
    ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne).pow_left a
  have hcop' : (q^b).Coprime (p^a*r) :=
    ((((Nat.coprime_primes hq hp).mpr hpq.ne').pow_right a).mul_right
      ((Nat.coprime_primes hq hr).mpr hqr.ne)).pow_left b
  let π := ZMod.castHom hd (ZMod D)
  have hd' : p^a*r ∣ N := (dvd_mul_left _ _).trans hd
  apply card_le_one_iff.mpr
  intro x y hx hy
  obtain ⟨hxF, hxp⟩ := mem_filter.mp hx
  obtain ⟨hyF, hyp⟩ := mem_filter.mp hy
  have hxyr := (siblings_r_const hκ hβ j x hxF).trans (siblings_r_const hκ hβ j y hyF).symm
  obtain ⟨hxB, hxq⟩ := mem_filter.mp hxF
  obtain ⟨hyB, hyq⟩ := mem_filter.mp hyF
  have hdiv : D ∣ (x-y).val := hcop'.mul_dvd_of_dvd_of_dvd
    ((residue_dvd_iff ((dvd_mul_right _ _).trans hd) x y).mpr (hxq.trans hyq.symm))
    (hcop.mul_dvd_of_dvd_of_dvd
      ((residue_dvd_iff ((dvd_mul_right _ _).trans hd') x y).mpr (hxp.trans hyp.symm))
      ((residue_dvd_iff ((dvd_mul_left _ _).trans hd') x y).mpr hxyr))
  rw [← ZMod.natCast_eq_zero_iff, ← map_natCast π, ZMod.natCast_zmod_val, map_sub,
    sub_eq_zero] at hdiv
  exact spectral_inj Nat.prime_two hN h2 h.pair.symm hxB hyB hdiv

omit [NeZero N] in
private theorem group_mask_eval {K : Type*} [Field K] {D : ℕ} [NeZero D]
    (F : Finset (ZMod N)) {w : K} (hw : IsPrimitiveRoot w D) :
    ∑ t : ZMod D, (residueCount F t : K) * w ^ t.val = aeval w (intMask F) := by
  simp only [intMask, map_sum, map_pow, aeval_X]
  rw [← sum_prefix_zmod (D := D) F (fun y => w ^ y.val)]
  refine sum_congr rfl fun t _ => ?_
  have he : residueCount F t = (prefixSet F D t.val).card := by
    simpa only [ZMod.natCast_zmod_val] using residueCount_prefix F t.val_lt
  rw [he, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun y hy => ?_
  rw [← (show y.val % D = t.val from (mem_filter.mp hy).2)]
  exact (pow_eq_pow_mod _ hw.pow_eq_one).symm

/-- A difference of integral masks with a common complex value becomes
zero at every primitive root of the odd part of the frequency order. -/
theorem mask_difference_reduce {F G : Finset (ZMod N)} {D : ℕ} [NeZero D]
    {z : ZMod N} (he : mask F z = mask G z) (hz : addOrderOf z = 2^c*D)
    (ho : Odd D) {K : Type*} [Field K] [CharP K 2] {w : K} (hw : IsPrimitiveRoot w D) :
    ∑ t : ZMod D, ((residueCount F t : K) - (residueCount G t : K)) * w ^ t.val = 0 := by
  let P := intMask F - intMask G
  have hd : cyclotomic (addOrderOf z) ℤ ∣ P := by
    rw [cyclotomic_eq_minpoly (primitive_value z) (addOrderOf_pos z)]
    apply minpoly.isIntegrallyClosed_dvd ((primitive_value z).isIntegral (addOrderOf_pos z))
    simp only [P, intMask, map_sub, map_sum, map_pow, aeval_X, ← map_nsmul_eq_pow,
      nsmul_eq_mul, ZMod.natCast_zmod_val]
    exact sub_eq_zero.mpr he
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : NeZero (D : K) := ⟨fun h0 => Nat.not_even_iff_odd.mpr ho
    (even_iff_two_dvd.mpr ((CharP.cast_eq_zero_iff K 2 D).mp h0))⟩
  have hroot : (cyclotomic (addOrderOf z) K).IsRoot w := by
    rw [hz]
    exact isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mpr hw
  have hd' : (cyclotomic (addOrderOf z) ℤ).map (algebraMap ℤ K) ∣ P.map (algebraMap ℤ K) :=
    Polynomial.map_dvd (algebraMap ℤ K) hd
  rw [map_cyclotomic] at hd'
  have hsum : aeval w P = 0 := by
    rw [← eval_map_algebraMap]
    exact hroot.dvd hd'
  simp only [sub_mul, sum_sub_distrib, group_mask_eval F hw, group_mask_eval G hw,
    ← map_sub]
  exact hsum

/-- If one label of a last p-parent belongs to precisely one of two q
children, then the same is true of every sibling. -/
theorem symmetric_children (h : BadMiddle A B p q r b) (hAp : FullFirst A p)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hN : N = 2^c*(q^b*(p^a*r))) (hβ : β < q^(b-1))
    (hκ : ∀ y ∈ prefixSet B (q^(b-1)) β, y.val % r = κ)
    {w : ℕ} (hw : w < p^(a-1)) (j j' : Fin q) (l : Fin p)
    (hn : ChildHas B p q a b β j (w+l.val*p^(a-1)) ≠
      ChildHas B p q a b β j' (w+l.val*p^(a-1))) (l' : Fin p) :
    ChildHas B p q a b β j (w+l'.val*p^(a-1)) ≠
      ChildHas B p q a b β j' (w+l'.val*p^(a-1)) := by
  classical
  let D := p^a
  let _ : NeZero D := ⟨(pow_pos hp.pos _).ne'⟩
  let K := AlgebraicClosure (ZMod 2)
  have ho : Odd D := (hp.odd_of_ne_two hp2.ne').pow
  obtain ⟨ξ, hξ⟩ := exists_binary_root ho
  let _ : NeZero (D : K) := ⟨fun h0 => Nat.not_even_iff_odd.mpr ho
    (even_iff_two_dvd.mpr ((CharP.cast_eq_zero_iff K 2 D).mp h0))⟩
  let F (i : Fin q) := prefixSet B (q^b) (β+i.val*q^(b-1))
  let f (v : ZMod D) : K := (residueCount (F j) v : K) - (residueCount (F j') v : K)
  obtain ⟨z,k,hz,he⟩ := symmetric_child_mask h hAp hp hq hr hp2 hpq hqr ha hb hN hβ hκ j j'
  have hd : D = p^(a-1+1) := by rw [Nat.sub_add_cancel (show 1 ≤ a by omega)]
  have hs := Children.siblings hp hd (NeZero.ne (D : K)) hξ f
    (fun _ hη => mask_difference_reduce he hz ho hη) w l.val l'.val
  rw [← Nat.cast_add, ← Nat.cast_add] at hs
  have hval (i : Fin q) (u : ℕ) (hu : u < D) :
      (residueCount (F i) (↑u : ZMod D) : K) =
        if ChildHas B p q a b β i u then 1 else 0 := by
    rw [residueCount_prefix _ hu]
    have hle : (prefixSet (F i) D u).card ≤ 1 :=
      child_simple_label h hp hq hr hp2 hpq hqr hN hβ hκ i u
    have hpos : 0 < (prefixSet (F i) D u).card ↔ ChildHas B p q a b β i u := by
      simp only [card_pos, Finset.Nonempty, F, D, prefixSet, mem_filter, ChildHas, and_assoc]
    split
    · rename_i hv
      rw [le_antisymm hle (hpos.mpr hv), Nat.cast_one]
    · rename_i hv
      rw [Nat.eq_zero_of_not_pos (fun h0 => hv (hpos.mp h0)), Nat.cast_zero]
  have htest (i : Fin p) :
      f (↑(w+i.val*p^(a-1)) : ZMod D) ≠ 0 ↔
      ChildHas B p q a b β j (w+i.val*p^(a-1)) ≠
      ChildHas B p q a b β j' (w+i.val*p^(a-1)) := by
    have hlt : w+i.val*p^(a-1) < D := hd.symm ▸ child_lt hw i
    unfold f
    rw [hval j _ hlt, hval j' _ hlt]
    by_cases hj : ChildHas B p q a b β j (w+i.val*p^(a-1)) <;>
      by_cases hj' : ChildHas B p q a b β j' (w+i.val*p^(a-1)) <;> simp [hj, hj']
  exact (htest l').mp (hs ▸ (htest l).mpr hn)

end TriplePriority
