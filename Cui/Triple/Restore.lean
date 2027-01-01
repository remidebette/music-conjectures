module

public import Cui.Triple.MinorAction
public import Cui.Triple.LineMinor
public import Cui.Triple.RSupport
public import Cui.Triple.Lines
public import Cui.Triple.Inactive

/-! Recover scalar action on the original complex matrix using the lifted
minor, after establishing support of the cross-block in characteristic zero. -/

@[expose] public section

namespace TriplePriority
open Finset Matrix ZMod
variable {N p q r a b c k : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem line_scalar (h : CriticalPair A B p q r a b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : 2<p) (hpq : p<q) (hqr : q<r) (ha : 2≤a) (hb : 2≤b)
    (hN : N=2^c*(q^b*(p^a*r))) (i : Fin q)
    (hline : ∀ x ∈ prefixSet A q i.val, ∀ j < r, ∃ y ∈ prefixSet A q i.val,
      y.val%p^a=x.val%p^a ∧ y.val%q^b=x.val%q^b ∧ y.val%r=j)
    (hk : k < r) (t : ℕ) (ht : t < r)
    (hcross : ∀ x∈A, ∀ y∈A, x.val%q≠y.val%q → x.val%r≠y.val%r →
      mask (prefixSet B r k) (x-y)=0) :
    ∀ x ∈ rowFibre A r t, ∀ y ∈ sliceRows A q r i.val t,
      colProj A (prefixSet B r k) x y = if x=y then (r:ℂ)⁻¹ else 0 := by
  let L := 2^c*(q^b*p^a)
  have hr2 := (hp2.trans hpq).trans hqr
  have hR : ¬ r ∣ L := hr.coprime_iff_not_dvd.mp
    ((((Nat.coprime_primes hr Nat.prime_two).mpr hr2.ne').pow_right c).mul_right
      ((((Nat.coprime_primes hr hq).mpr hqr.ne').pow_right b).mul_right
        (((Nat.coprime_primes hr hp).mpr (hpq.trans hqr).ne').pow_right a)))
  have he : N = r^(0+1)*(r^0*L) := by rw [hN,pow_zero,pow_one];unfold L;ring
  have hpoly := reflected_child_polynomial h.middle.pair hr hr2 he hR t k (by simpa using hk)
  simp only [zero_add,pow_one] at hpoly
  obtain ⟨t',ht',hnt⟩ : ∃ u < r, u ≠ t := by
    by_cases e : t=0
    · exact ⟨1,hr.one_lt,by omega⟩
    exact ⟨0,hr.pos,Ne.symm e⟩
  obtain ⟨φ,hφ,hdet⟩ := line_minor h hp hq hr hp2 hpq hqr ha hb hN i hline k t t' hk ht ht'
  apply minor_action _ _ _ _ (colProj_hermitian _ _)
    (colProj_idempotent h.middle.pair (filter_subset _ _)) hpoly φ _ _ _ hdet
  · intro x
    exact (mem_rowFibre _ _ _ _).mpr (mem_filter.mp x.property).2
  · intro y hyt
    exact hnt ((mem_filter.mp (hφ y)).2.symm.trans ((mem_rowFibre _ _ _ _).mp hyt))
  · intro z hz hzu y
    obtain ⟨hyq,hyr⟩ := mem_filter.mp (hφ y)
    have hzrt := (mem_rowFibre _ _ _ _).mp hz
    have hzq : z.val.val%q ≠ i.val := fun h' ↦
      hzu (mem_filter.mpr ⟨(mem_rowFibre _ _ _ _).mpr h',hzrt⟩)
    rw [colProj_apply]
    have heq := (mem_rowFibre _ _ _ _).mp hyq
    exact mul_eq_zero_of_right _ (hcross _ z.property _ (φ y).property (by rwa [heq])
      (by rw [hzrt,hyr];exact hnt.symm))

theorem restored_cells (h : CriticalPair A B p q r a b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : 2<p) (hpq : p<q) (hqr : q<r) (ha : 2≤a) (hb : 2≤b)
    (hN : N=2^c*(q^b*(p^a*r))) (i : Fin q)
    (hline : ∀ x ∈ prefixSet A q i.val, ∀ j < r, ∃ y ∈ prefixSet A q i.val,
      y.val%p^a=x.val%p^a ∧ y.val%q^b=x.val%q^b ∧ y.val%r=j)
    (hpar : ∀ u∈B,∀ v∈B,u.val%r=v.val%r → u.val%q^(b-1)=v.val%q^(b-1))
    (hk : k<r) :
    (prefixSet B r k).card = p*q ∧
      ∀ x∈prefixSet A q i.val,∀ y∈A,x≠y →
        (y∉prefixSet A q i.val ∨ x.val%r=y.val%r) → mask (prefixSet B r k) (y-x)=0 := by
  have hcross := r_support h hp hq hr hp2 hpq hqr ha hb hN hpar k hk
  have hd (x) (hx:x∈prefixSet A q i.val) (y) (hy:y∈A) (he:y.val%r=x.val%r) :
      (A.card:ℂ)⁻¹ * mask (prefixSet B r k) (y-x) = if y=x then (r:ℂ)⁻¹ else 0 := by
    obtain ⟨hxA,hxi⟩ := mem_filter.mp hx
    have hty : (⟨y,hy⟩:A) ∈ rowFibre A r (x.val%r) := (mem_rowFibre _ _ _ _).mpr he
    have htx : (⟨x,hxA⟩:A) ∈ sliceRows A q r i.val (x.val%r) :=
      mem_filter.mpr ⟨(mem_rowFibre _ _ _ _).mpr hxi,rfl⟩
    have hv := line_scalar h hp hq hr hp2 hpq hqr ha hb hN i hline hk _ (Nat.mod_lt _ hr.pos)
      hcross _ hty _ htx
    simpa only [colProj_apply,Subtype.mk.injEq] using hv
  have hn : (A.card:ℂ) ≠ 0 := by
    rw [h.middle.size];exact_mod_cast (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos).ne'
  constructor
  · obtain ⟨x,hx⟩ := card_pos.mp (h.middle.first_left i)
    have he := hd x hx x (mem_filter.mp hx).1 rfl
    simp only [ite_true,sub_self,mask,mul_zero,AddChar.map_zero_eq_one,
      sum_const,nsmul_eq_mul,mul_one] at he
    have he' := congrArg (fun z : ℂ ↦ (A.card:ℂ)*z) he
    change (A.card:ℂ) * ((A.card:ℂ)⁻¹ * ((prefixSet B r k).card:ℂ)) =
      (A.card:ℂ) * (r:ℂ)⁻¹ at he'
    rw [← mul_assoc,mul_inv_cancel₀ hn,one_mul] at he'
    rw [h.middle.size,Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_inv_cancel₀
      (show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne_zero), mul_one] at he'
    exact_mod_cast he'
  intro x hx y hy hxy hor
  by_cases he : y.val%r=x.val%r
  · have h0 := hd x hx y hy he
    rw [ite_eq_right hxy.symm] at h0
    exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hn)
  have hu := hor.resolve_right (Ne.symm he)
  obtain ⟨hx,hxi⟩ := mem_filter.mp hx
  apply hcross y hy x hx _ he
  exact fun hf ↦ hu (mem_filter.mpr ⟨hy,hf.trans hxi⟩)

omit [NeZero N] in
theorem cross_pair_row (hA : FullFirst A p) (hA' : FullFirst A q)
    (hp2 : 2<p) (hq2 : 2<q) (i : Fin q) :
    ∃ x ∈ prefixSet A q i.val, ∃ y∈A, y∉prefixSet A q i.val ∧ x.val%p≠y.val%p := by
  obtain ⟨x,hx⟩ := card_pos.mp (hA' i)
  obtain ⟨y,hy,_⟩ := full_avoids_two hA' hq2 i.val i.val
  have hy' : y.val∉prefixSet A q i.val := fun h ↦ hy (mem_filter.mp h).2
  by_cases hxy : x.val%p=y.val.val%p
  swap
  · exact ⟨x,hx,y.val,y.property,hy',hxy⟩
  obtain ⟨z,hz,_⟩ := full_avoids_two hA hp2 (x.val%p) (x.val%p)
  by_cases he : z.val∈prefixSet A q i.val
  · exact ⟨z.val,he,y.val,y.property,hy',fun h ↦ hz (h.trans hxy.symm)⟩
  exact ⟨x,hx,z.val,z.property,he,hz.symm⟩

end TriplePriority
