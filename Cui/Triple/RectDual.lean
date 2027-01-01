module

public import Cui.Triple.RectLines
public import Cui.Triple.WeightedRect
public import Cui.Triple.MixedParity
public import Cui.Triple.ThreeWay

/-! The three kinds of row differences forced by a diagonal rectangle
produce a joint cover on the column side. -/

@[expose] public section

namespace TriplePriority
open Finset ZMod AddChar
variable {N p q r a b c : ℕ} [NeZero N] {A B F : Finset (ZMod N)}

theorem last_p_depth (hp : p.Prime) (hd : p^a ∣ N) {x y : ZMod N}
    (he : x.val % p^(a-1) = y.val % p^(a-1)) (hn : x.val % p^a ≠ y.val % p^a) :
    pDepth p a x y = 1 :=
  le_antisymm ((pDepth_iff hp hd 1).mpr he) (pDepth_pos hp hd hn)

theorem low_p_depth (hp : p.Prime) (hd : p^a ∣ N) {x y : ZMod N}
    (hn : x.val % p ≠ y.val % p) : pDepth p a x y = a := by
  apply le_antisymm (pDepth_bound ..)
  by_contra! h
  have hd' : p ∣ p^(a-pDepth p a x y) := dvd_pow_self _ (by omega)
  have h' := (pDepth_iff hp hd _).mp (le_refl (pDepth p a x y))
  exact hn (by rw [← Nat.mod_mod_of_dvd x.val hd',h',Nat.mod_mod_of_dvd _ hd'])

theorem dual_rect_zero (hs : SpectralPair A B)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2<p)
    (hpq : p<q) (hqr : q<r) (hN : N=2^c*(q^b*(p^a*r)))
    {x y : ZMod N} (hx : x∈A) (hy : y∈A) (hne : x≠y) (he : x.val%q^b=y.val%q^b) :
    ModZero B (p^pDepth p a x y * (if x.val%r=y.val%r then 1 else r)) := by
  have hd : q^b ∣ N := (dvd_mul_right _ _).trans ((dvd_mul_left _ _).trans hN.symm.dvd)
  have htest := leaf_order_test (u:=x) (v:=y) hp hq hr hpq hqr hN
    ((residue_dvd_iff hd x y).mpr he) rfl
  have hodd : Odd (p^pDepth p a x y * (if x.val%r=y.val%r then 1 else r)) := by
    apply (hp.odd_of_ne_two hp2.ne').pow.mul
    split
    · exact odd_one
    · exact hr.odd_of_ne_two ((hp2.trans hpq).trans hqr).ne'
  obtain ⟨k,hk⟩ := leaf_complex_order hN hodd.pos htest
  exact modZero_of_mask hodd (hs.symm.2 x hx y hy hne) hk

theorem rect_joint (hs : SpectralPair A B) (hm : Odd B.card)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2<p)
    (hpq : p<q) (hqr : q<r) (ha : 2≤a) (hN : N=2^c*(q^b*(p^a*r)))
    (hf : F ⊆ A) {z : ℕ} (hleaf : ∀ x ∈ F, x.val%q^b=z)
    (he : RectEven F p a r) (hd : RectDiagonal F p a r) :
    ∀ i < p, ∀ k < r, ∃ y ∈ B, y.val%p=i ∧ y.val%r=k := by
  have hpr := hpq.trans hqr
  obtain ⟨⟨x,hx,y,hy,hL,hP,hR⟩,⟨u,hu,v,hv,hU,hV⟩,⟨g,hg,j,hj,hl,hp',hr'⟩⟩ :=
    rect_witnesses hp2 (hp2.trans hpr) (by omega) he hd
  have hz (m) (hm : m ∈ F) (n) (hn : n ∈ F) (hne : m≠n) :=
    dual_rect_zero hs hp hq hr hp2 hpq hqr hN (hf hm) (hf hn) hne
      ((hleaf m hm).trans (hleaf n hn).symm)
  have hpN : p^a ∣ N := (dvd_mul_right _ r).trans
    ((dvd_mul_left _ _).trans ((dvd_mul_left _ _).trans hN.symm.dvd))
  have h1 := hz x hx y hy (fun he ↦ hP (by rw [he]))
  rw [last_p_depth hp hpN hL hP,ite_eq_left hR,pow_one,mul_one] at h1
  have h2 := hz u hu v hv (fun he ↦ hV (by rw [he]))
  have h0 : pDepth p a u v=0 :=
    Nat.eq_zero_of_le_zero ((pDepth_iff hp hpN 0).mpr (by simpa using hU))
  rw [h0,ite_eq_right hV,pow_zero,one_mul] at h2
  have h3 := hz g hg j hj (fun he ↦ hp' (by rw [he]))
  rw [last_p_depth hp hpN hl hp',ite_eq_right hr',pow_one] at h3
  exact fun _ hi _ hk ↦ joint_first_exists hp hr hp2 (hp2.trans hpr) hpr.ne B h3 h1 h2 hm hi hk

theorem rect_opposite_phase (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : 2<p) (hpq : p<q) (hqr : q<r) (ha : 2≤a) (hb : 2≤b)
    (hN : N=2^c*(q^b*(p^a*r)))
    (hinj : ∀ x∈F, ∀ y∈F,x.val%p^a=y.val%p^a → x.val%r=y.val%r → x=y)
    (hd : RectDiagonal F p a r) :
    ∃ θ : ZMod N, ∀ y z : ZMod N, y.val%p ≠ z.val%p → y.val%r ≠ z.val%r →
      mask F (y-z) = 0 → stdAddChar (θ*(y-z)) = -1 := by
  obtain ⟨u,hu,i,j,k,l,hij,hkl,⟨x,hx,hxi,hxk⟩,⟨v,hv,hvj,hvl⟩,hil,hjk⟩ := hd
  have h1 : x.val%p^(a-1)=v.val%p^(a-1) :=
    ((star_child_iff hp (by omega) hu x i).mp hxi).1.trans
      ((star_child_iff hp (by omega) hu v j).mp hvj).1.symm
  refine weighted_opposite hp hq hr hp2 hpq hqr ha hb hN hinj hx hv h1 ?_ ?_ ?_ ?_
  · rw [hxi,hvj]
    exact fun he ↦ hij (Fin.ext (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) (Nat.add_left_cancel he)))
  · rw [hxk,hvl]
    exact fun he ↦ hkl (Fin.ext he)
  · intro y hy hyx hyv
    exact hil ⟨y,hy,hyx.trans hxi,hyv.trans hvl⟩
  · intro y hy hyv hyx
    exact hjk ⟨y,hy,hyv.trans hvj,hyx.trans hxk⟩

theorem three_phase_conflict (hp2 : 2 < p) (hq2 : 2 < q)
    (hf : FullFirst B q)
    (hall : ∀ i < p, ∀ k < r, ∃ y ∈ B, y.val%p=i ∧ y.val%r=k)
    (hforbid : ∀ y ∈ B, ∀ z ∈ B, y.val%p≠z.val%p → y.val%q≠z.val%q → y.val%r≠z.val%r)
    (hcut : ∀ y ∈ B, ∀ z ∈ B, y.val%q≠z.val%q → mask F (y-z)=0)
    (hr : r.Prime)
    (hphase : ∃ θ : ZMod N, ∀ y z : ZMod N, y.val%p ≠ z.val%p → y.val%r ≠ z.val%r →
      mask F (y-z)=0 → stdAddChar (θ*(y-z)) = -1) : False := by
  have chooseCol (i : Fin p) (j : Fin q) : ∃ y ∈ B, y.val%p=i.val ∧ y.val%q=j.val := by
    obtain ⟨x,hx⟩ := card_pos.mp (hf j)
    obtain ⟨hxB,hxq⟩ := mem_filter.mp hx
    by_cases he : x.val%p = i.val
    · exact ⟨_,hxB,he,hxq⟩
    obtain ⟨y,hy,hyp,hyr⟩ := hall i.val i.isLt (x.val%r) (Nat.mod_lt _ hr.pos)
    have heq : x.val%q=y.val%q := by_contra fun hn ↦
      hforbid _ hxB _ hy (by rwa [hyp]) hn hyr.symm
    exact ⟨y,hy,hyp,heq.symm.trans hxq⟩
  obtain ⟨u,hu,hu0,hu0'⟩ := chooseCol ⟨0,by omega⟩ ⟨0,by omega⟩
  obtain ⟨v,hv,hv1,hv1'⟩ := chooseCol ⟨1,by omega⟩ ⟨1,by omega⟩
  obtain ⟨z,hz,hz2,hz2'⟩ := chooseCol ⟨2,hp2⟩ ⟨2,hq2⟩
  obtain ⟨θ,hθ⟩ := hphase
  have eq (x) (hx:x∈B) (y) (hy:y∈B) (hp:x.val%p≠y.val%p) (hq:x.val%q≠y.val%q) :=
    hθ x y hp (hforbid _ hx _ hy hp hq) (hcut _ hx _ hy hq)
  have huv := eq u hu v hv (by rw [hu0,hv1];simp) (by rw [hu0',hv1'];simp)
  have hvz := eq v hv z hz (by rw [hv1,hz2];simp) (by rw [hv1',hz2'];simp)
  have huz := eq u hu z hz (by rw [hu0,hz2];simp) (by rw [hu0',hz2'];simp)
  have he : (-1 : ℂ) = 1 := by
    rw [← huz,← sub_add_sub_cancel u v z,mul_add,map_add_eq_mul,huv,hvz]
    norm_num
  exact (by norm_num : (-1 : ℂ) ≠ 1) he

end TriplePriority
