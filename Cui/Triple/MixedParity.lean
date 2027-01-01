module

public import Cui.Triple.MixedMod

/-!
# Mixed-order parity and simultaneous first-digit support

For every primitive p-power substitution the sums on all r-slices agree.
Apply sibling inversion to the difference between any two of these slices.
This retains the full set of primitive substitutions throughout.
-/

@[expose] public section

namespace TriplePriority
open Finset ZMod

variable {N p r a D : ℕ}

/-- Group a character sum by its exponent residues. -/
theorem group_mod_sum [NeZero D] (F : Finset (ZMod N))
    (w : FTwo) (hw : IsPrimitiveRoot w D) :
    (∑ t : ZMod D, (residueCount F t : FTwo) * w^t.val) = ∑ x ∈ F, w^x.val := by
  have hpow (j : ℕ) : w^(j % D) = w^j := by rw [hw.eq_orderOf, pow_mod_orderOf]
  rw [← sum_fiberwise F (fun x => (x.val : ZMod D))]
  refine sum_congr rfl fun t _ => ?_
  unfold residueCount
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun x hx => ?_
  have he := congrArg ZMod.val (mem_filter.mp hx).2
  rw [val_natCast] at he
  rw [← he,hpow]

/-- Two lists of counts agreeing at every primitive p-power root
have constant difference across each group of siblings. -/
theorem mod_difference_siblings (hp : p.Prime) (hp2 : 2 < p) (ha : 1 ≤ a)
    (F G : Finset (ZMod N))
    (h : ∀ w : FTwo, IsPrimitiveRoot w (p^a) →
      (∑ x ∈ F, w^x.val) = ∑ x ∈ G, w^x.val)
    {u v : ℕ} (hu : u < p^a) (hv : v < p^a) (he : u%p^(a-1) = v%p^(a-1)) :
    ((prefixSet F (p^a) u).card : FTwo) - (prefixSet G (p^a) u).card =
      ((prefixSet F (p^a) v).card : FTwo) - (prefixSet G (p^a) v).card := by
  let _ : NeZero (p^a) := ⟨(pow_pos hp.pos _).ne'⟩
  let f (z : ZMod (p^a)) := (residueCount F z : FTwo) - (residueCount G z : FTwo)
  have hz (w : FTwo) (hw : IsPrimitiveRoot w (p^a)) :
      (∑ t : ZMod (p^a), f t * w^t.val) = 0 := by
    simp only [f,sub_mul,sum_sub_distrib]
    rw [group_mod_sum F w hw,group_mod_sum G w hw,h w hw,sub_self]
  have ho : Odd (p^a) := (hp.odd_of_ne_two hp2.ne').pow
  obtain ⟨w,hw⟩ := exists_binary_root ho
  have hpow : ((p^a : ℕ) : FTwo) ≠ 0 := by
    rw [CharP.cast_eq_mod FTwo 2,Nat.odd_iff.mp ho,Nat.cast_one]
    exact one_ne_zero
  let L := p^(a-1)
  have hstep := Children.siblings (s := a-1) hp
    (by rw [Nat.sub_add_cancel ha] : p^a = p^(a-1+1)) hpow hw f hz
    (↑(u%L)) (u/L) (v/L)
  have he1 : u % L + u / L * p^(a-1) = u := by rw [mul_comm]; exact Nat.mod_add_div _ _
  have he2 : u % L + v / L * p^(a-1) = v := by
    change u % L + v/L * L = v
    rw [show u%L=v%L from he,mul_comm]
    exact Nat.mod_add_div _ _
  rw [← Nat.cast_add,← Nat.cast_add,he1,he2] at hstep
  simpa only [f,residueCount_prefix F hu,residueCount_prefix G hu,
    residueCount_prefix F hv,residueCount_prefix G hv] using hstep

private theorem commute_prefix (F : Finset (ZMod N)) (D E i j : ℕ) :
    prefixSet (prefixSet F D i) E j = prefixSet (prefixSet F E j) D i := by
  ext x
  simp only [prefixSet,mem_filter]
  tauto

/-- Every rectangle inside a single last p-parent has zero alternating sum. -/
theorem mixed_parity (hp : p.Prime) (hr : r.Prime) (hp2 : 2 < p) (hr2 : 2 < r)
    (hpr : p ≠ r) (ha : 1 ≤ a) (F : Finset (ZMod N)) (h : ModZero F (p^a*r))
    {u v k l : ℕ} (hu : u < p^a) (hv : v < p^a) (he : u%p^(a-1) = v%p^(a-1))
    (hk : k < r) (hl : l < r) :
    ((prefixSet (prefixSet F (p^a) u) r k).card : FTwo) +
        (prefixSet (prefixSet F (p^a) v) r l).card =
      ((prefixSet (prefixSet F (p^a) u) r l).card : FTwo) +
        (prefixSet (prefixSet F (p^a) v) r k).card := by
  have hrp : ¬r ∣ p^a := hr.coprime_iff_not_dvd.mp
    (((Nat.coprime_primes hr hp).mpr (Ne.symm hpr)).pow_right a)
  have ho := hr.odd_of_ne_two hr2.ne'
  have hd := mod_difference_siblings hp hp2 ha (prefixSet F r k) (prefixSet F r l)
    (fun w hw => (mixed_slice_sum hr ho hrp F h k hk w hw).trans
      (mixed_slice_sum hr ho hrp F h l hl w hw).symm) hu hv he
  rw [commute_prefix F (p^a) r u k, commute_prefix F (p^a) r v l,
    commute_prefix F (p^a) r u l, commute_prefix F (p^a) r v k]
  exact (sub_eq_sub_iff_add_eq_add.mp hd).trans (add_comm ..)

/-- In characteristic two the size of any first-digit slice at a pure
prime zero equals the total size. -/
theorem modZero_first_count (hp : p.Prime) (hp2 : 2 < p) (F : Finset (ZMod N))
    (h : ModZero F p) {i : ℕ} (hi : i < p) :
    ((prefixSet F p i).card : FTwo) = (F.card : FTwo) := by
  have h1 : IsPrimitiveRoot (1 : FTwo) 1 := by simp
  have hh := mixed_slice_sum hp (hp.odd_of_ne_two hp2.ne') hp.not_dvd_one F
    (by simpa using h : ModZero F (1*p)) i hi 1 h1
  simpa using hh

/-- With the two pure zeros and a mixed zero, each joint low class
has odd cardinality. -/
theorem joint_first_count (hp : p.Prime) (hr : r.Prime) (hp2 : 2 < p) (hr2 : 2 < r)
    (hpr : p ≠ r) (F : Finset (ZMod N)) (hprzero : ModZero F (p*r))
    (hpzero : ModZero F p) (hrzero : ModZero F r) (hodd : Odd F.card)
    {i k : ℕ} (hi : i < p) (hk : k < r) :
    ((prefixSet (prefixSet F p i) r k).card : FTwo) = 1 := by
  have hrp := hr.coprime_iff_not_dvd.mp ((Nat.coprime_primes hr hp).mpr (Ne.symm hpr))
  have hz := (mixed_slice_zero hr (hr.odd_of_ne_two hr2.ne') hrp F hprzero k hk).mp hpzero
  rw [commute_prefix F p r i k,modZero_first_count hp hp2 _ hz hi,
    modZero_first_count hr hr2 F hrzero hk,CharP.cast_eq_mod FTwo 2,Nat.odd_iff.mp hodd,
    Nat.cast_one]

theorem joint_first_exists (hp : p.Prime) (hr : r.Prime) (hp2 : 2 < p) (hr2 : 2 < r)
    (hpr : p ≠ r) (F : Finset (ZMod N)) (hprzero : ModZero F (p*r))
    (hpzero : ModZero F p) (hrzero : ModZero F r) (hodd : Odd F.card)
    {i k : ℕ} (hi : i < p) (hk : k < r) :
    ∃ x ∈ F, x.val%p = i ∧ x.val%r = k := by
  have hh := joint_first_count hp hr hp2 hr2 hpr F hprzero hpzero hrzero hodd hi hk
  have hn : (prefixSet (prefixSet F p i) r k).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero] at hh
    exact zero_ne_one hh
  obtain ⟨x,hx⟩ := hn
  obtain ⟨hx,hk'⟩ := mem_filter.mp hx
  obtain ⟨hx,hi'⟩ := mem_filter.mp hx
  exact ⟨x,hx,hi',hk'⟩

end TriplePriority
