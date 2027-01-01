module

public import Cui.Triple.ModSibling

/-!
# Mixed orders and slices over the algebraic closure at two

Vanishing is tested at every primitive substitution. Equalities of
sibling counts use this whole family of roots.
-/

@[expose] public section

namespace TriplePriority
open Finset ZMod Polynomial

noncomputable abbrev FTwo := AlgebraicClosure (ZMod 2)

/-- Vanishing of the integral mask reduced at all primitive roots of order d. -/
def ModZero {N : ℕ} (F : Finset (ZMod N)) (d : ℕ) : Prop :=
  ∀ w : FTwo, IsPrimitiveRoot w d → ∑ x ∈ F, w ^ x.val = 0

/-- Remove a binary part of a zero order only in characteristic two. -/
theorem modZero_of_mask {N d c : ℕ} [NeZero N] (hd : Odd d)
    {F : Finset (ZMod N)} {k : ZMod N} (hz : mask F k = 0)
    (ho : addOrderOf k = 2^c*d) : ModZero F d := by
  let _ : NeZero (d : FTwo) := ⟨fun h => Nat.not_even_iff_odd.mpr hd
    (even_iff_two_dvd.mpr ((CharP.cast_eq_zero_iff FTwo 2 d).mp h))⟩
  intro w hw
  have hroot : (cyclotomic (addOrderOf k) FTwo).IsRoot w := by
    rw [ho]
    exact isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mpr hw
  have he := integral_mask_at_root hz hroot
  simpa only [intMask, map_sum, map_pow, aeval_X] using he

/-- A mixed zero forces the d-character sum on every r-slice to equal
the global sum. The odd multiplicity r becomes one in characteristic two. -/
theorem mixed_slice_sum {N d r : ℕ} (hr : r.Prime) (ho : Odd r) (hcop : ¬ r ∣ d)
    (F : Finset (ZMod N)) (h : ModZero F (d*r)) (k : ℕ) (hk : k < r)
    (w : FTwo) (hw : IsPrimitiveRoot w d) :
    (∑ x ∈ prefixSet F r k, w^x.val) = ∑ x ∈ F, w^x.val := by
  let _ : NeZero r := ⟨hr.ne_zero⟩
  have hr1 : (r : FTwo) = 1 := by
    rw [CharP.cast_eq_mod FTwo 2, Nat.odd_iff.mp ho, Nat.cast_one]
  obtain ⟨u,hu⟩ := exists_binary_root ho
  let f (t : ZMod r) := ∑ x ∈ F with (x.val : ZMod r) = t, w^x.val
  have hz (ξ : FTwo) (hξ : IsPrimitiveRoot ξ r) :
      (∑ t : ZMod r, f t * ξ^t.val) = 0 := by
    have hroot : IsPrimitiveRoot (w*ξ) (d*r) := by
      rw [IsPrimitiveRoot.iff_orderOf,
        (Commute.all w ξ).orderOf_mul_eq_mul_orderOf_of_coprime,
        ← hw.eq_orderOf, ← hξ.eq_orderOf]
      rw [← hw.eq_orderOf, ← hξ.eq_orderOf]
      exact (hr.coprime_iff_not_dvd.mpr hcop).symm
    have hpow (i : ℕ) : ξ^(i % r) = ξ^i := by rw [hξ.eq_orderOf,pow_mod_orderOf]
    simp only [f, Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ite_true, val_natCast, hpow]
    simpa only [mul_pow] using h _ hroot
  have he (t : ZMod r) : f t = f (↑k : ZMod r) := by
    have heq := Children.siblings (s := 0) hr (by simp : r = r^(0+1))
      (show (r : FTwo) ≠ 0 by rw [hr1]; exact one_ne_zero) hu f hz 0 t.val k
    simpa only [pow_zero,mul_one,zero_add,natCast_zmod_val] using heq
  have hs : (∑ t, f t) = ∑ x ∈ F, w^x.val :=
    sum_fiberwise F (fun x => (x.val : ZMod r)) (fun x => w^x.val)
  calc
    _ = f (↑k : ZMod r) := by
      simp only [f, prefixSet, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hk]
    _ = ∑ _t : ZMod r, f (↑k : ZMod r) := by
      rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,hr1,one_mul]
    _ = ∑ t, f t := sum_congr rfl fun t _ => (he t).symm
    _ = _ := hs

theorem mixed_slice_zero {N d r : ℕ} (hr : r.Prime) (ho : Odd r) (hcop : ¬ r ∣ d)
    (F : Finset (ZMod N)) (h : ModZero F (d*r)) (k : ℕ) (hk : k < r) :
    ModZero F d ↔ ModZero (prefixSet F r k) d := by
  constructor
  · intro hz w hw
    exact (mixed_slice_sum hr ho hcop F h k hk w hw).trans (hz w hw)
  intro hz w hw
  exact (mixed_slice_sum hr ho hcop F h k hk w hw).symm.trans (hz w hw)

/-- A zero at a prime power forces equal sibling residues in the whole
field of characteristic two. -/
theorem modZero_siblings {N p s : ℕ} (hp : p.Prime) (ho : 2 < p)
    [NeZero (p^(s+1))] (F : Finset (ZMod N)) (h : ModZero F (p^(s+1)))
    (t : ZMod (p^(s+1))) (i j : ℕ) :
    (residueCount F (t + (↑(i*p^s) : ZMod (p^(s+1)))) : FTwo) =
      (residueCount F (t + (↑(j*p^s) : ZMod (p^(s+1)))) : FTwo) := by
  have hodd : Odd (p^(s+1)) := (hp.odd_of_ne_two ho.ne').pow
  have hcast : ((p^(s+1) : ℕ) : FTwo) = 1 := by
    rw [CharP.cast_eq_mod FTwo 2,Nat.odd_iff.mp hodd,Nat.cast_one]
  obtain ⟨u,hu⟩ := exists_binary_root hodd
  refine Children.siblings hp rfl (show ((p^(s+1) : ℕ) : FTwo) ≠ 0 by
    rw [hcast];exact one_ne_zero) hu (fun z => (residueCount F z : FTwo)) ?_ t i j
  intro ξ hξ
  apply group_by_residue hξ
  simpa only [intMask,map_sum,map_pow,aeval_X] using h ξ hξ

/-- If the total size is less than p, every residue count at a zero
of order p^(s+1) is even. -/
theorem small_slice_even_counts {N p s : ℕ} (hp : p.Prime) (ho : 2 < p)
    [NeZero (p^(s+1))] (F : Finset (ZMod N)) (hsize : F.card < p)
    (h : ModZero F (p^(s+1))) (t : ZMod (p^(s+1))) :
    (residueCount F t : FTwo) = 0 := by
  by_contra hn
  let g : Fin p → ZMod (p^(s+1)) := fun i => t + ↑(i.val*p^s)
  have hlt (i : Fin p) : i.val*p^s < p^(s+1) := by
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_right i.isLt (pow_pos hp.pos s)
  have hi : Function.Injective g := by
    intro i j he
    have h' := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (add_left_cancel he)
    rw [Nat.mod_eq_of_lt (hlt i),Nat.mod_eq_of_lt (hlt j)] at h'
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos s) h')
  have hs : univ.image g ⊆ F.image (fun x => (x.val : ZMod (p^(s+1)))) := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    have he : (residueCount F (g i) : FTwo) = (residueCount F t : FTwo) := by
      simpa only [g,zero_mul,Nat.cast_zero,add_zero] using modZero_siblings hp ho F h t i.val 0
    have hpos : 0 < residueCount F (g i) := Nat.pos_of_ne_zero fun hzero =>
      hn (he.symm.trans (by rw [hzero,Nat.cast_zero]))
    obtain ⟨x,hx⟩ := card_pos.mp hpos
    exact mem_image.mpr ⟨x,mem_filter.mp hx⟩
  have hle := (card_le_card hs).trans card_image_le
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at hle
  exact hsize.not_ge hle

theorem small_slice_lower {N p m : ℕ} (hp : p.Prime) (ho : 2 < p) (hm : 0 < m)
    (F : Finset (ZMod N)) (hsize : F.card < p) (h : ModZero F (p^m)) :
    ∀ n ≤ m, ModZero F (p^n) := by
  cases m with
  | zero => omega
  | succ s =>
    let _ : NeZero (p^(s+1)) := ⟨(pow_pos hp.pos _).ne'⟩
    intro n hn w hw
    have hw' := (hw.pow_eq_one_iff_dvd _).mpr (Nat.pow_dvd_pow p hn)
    have hpow (j : ℕ) : w^(j % p^(s+1)) = w^j := by
      calc
        _ = w^(j % p^(s+1) + p^(s+1) * (j / p^(s+1))) := by
          rw [pow_add w, pow_mul w,hw',one_pow,mul_one]
        _ = _ := by rw [Nat.mod_add_div]
    rw [← sum_fiberwise F (fun x => (x.val : ZMod (p^(s+1))))]
    refine sum_eq_zero fun t _ => ?_
    calc
      _ = ∑ _x ∈ F with (_x.val : ZMod (p^(s+1))) = t, w^t.val := by
        refine sum_congr rfl fun x hx => ?_
        have he := congrArg ZMod.val (mem_filter.mp hx).2
        rw [ZMod.val_natCast] at he
        rw [← he, hpow]
      _ = 0 := by
        rw [sum_const,nsmul_eq_mul]
        change (residueCount F t : FTwo) * w^t.val = 0
        rw [small_slice_even_counts hp ho F hsize h,zero_mul]

end TriplePriority
