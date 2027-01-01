module

public import Cui.Triple.LeafOrder
public import Cui.Triple.LastCases

/-! Exact-label separation on the three-line support. -/

@[expose] public section

namespace TriplePriority
open ZMod Finset
variable {N p q r a b c M : ℕ} [NeZero N] {A B : Finset (ZMod N)}

omit [NeZero N] in
theorem full_avoids_two (hf : FullFirst B p) (hp : 2 < p) (i j : ℕ) :
    ∃ x : B, x.val.val % p ≠ i ∧ x.val.val % p ≠ j := by
  obtain ⟨k,hk,hki,hkj⟩ : ∃ k : ℕ, k<p ∧ k ≠ i ∧ k ≠ j := by
    by_cases h : i=0 ∨ j=0
    · by_cases g : i=1 ∨ j=1
      · exact ⟨2,hp,by omega⟩
      · exact ⟨1,by omega⟩
    · exact ⟨0,by omega⟩
  obtain ⟨x,hx⟩ := card_pos.mp (hf ⟨k,hk⟩)
  obtain ⟨h1,h2⟩ := mem_filter.mp hx
  exact ⟨⟨x,h1⟩,by change x.val%p ≠ i ∧ x.val%p ≠ j; rw [h2]; exact ⟨hki,hkj⟩⟩

theorem restricted_nonzero (hs : SpectralPair A B) (hm : Odd A.card)
    (hN : N=2^c*M) (ho : Odd M) {w : FTwo} (hw : IsPrimitiveRoot w M)
    {D l : ℕ} (hF : (prefixSet A D l).Nonempty) {u : ZMod N} (hu : u ∈ B) :
    ∃ v ∈ B, (∑ x ∈ prefixSet A D l, w^(x*(v-u)).val) ≠ 0 := by
  obtain ⟨x,hx⟩ := hF
  obtain ⟨hxA,hxl⟩ := mem_filter.mp hx
  let L := fun (x : A) (v : B) ↦ w^(x.val*v.val).val
  let R := fun (v : B) (x : A) ↦ w^(-(x.val*v.val)).val
  have hn : w^N=1 := (hw.pow_eq_one_iff_dvd _).mpr ((dvd_mul_left _ _).trans hN.symm.dvd)
  have hm' : (⟨x,hxA⟩:A) ∈ rowFibre A D l := (mem_rowFibre _ _ _ _).mpr hxl
  obtain ⟨v,hv⟩ := Star.restricted_row L R (reduced_orthogonality hs hm hN ho hw)
    (rowFibre A D l) ⟨u,hu⟩ ⟨_,hm',pow_ne_zero _ (hw.ne_zero ho.pos.ne')⟩
  refine ⟨v.val,v.property,?_⟩
  simp only [R,L,← phase_add _ _ hn,neg_add_eq_sub,← mul_sub] at hv
  unfold rowFibre at hv
  unfold prefixSet
  rw [sum_filter] at hv ⊢
  rw [Finset.sum_coe_sort A (fun x ↦ if x.val%D=l then w^(x*(v.val-u)).val else 0)] at hv
  exact hv

theorem small_leaf (h : BadMiddle A B p q r b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2<p) (hpq : p<q)
    (hqr : q<r) (hb : 2 ≤ b) (hN : N=2^c*(q^b*(p^a*r))) :
    ∃ l : ℕ, (prefixSet A (q^b) l).Nonempty ∧
      (prefixSet A (q^b) l).card < r*p ∧
      (∀ y ∈ B, ∀ z ∈ B, y.val%q ≠ z.val%q → mask (prefixSet A (q^b) l) (y-z)=0) := by
  obtain ⟨i,u,_,hup,hu,_,hsp⟩ := h.sparse.small
  obtain ⟨x,hx⟩ := card_pos.mp (h.first_left i)
  obtain ⟨hxA,hxi⟩ := mem_filter.mp hx
  let l := x.val%q^b
  have hl : l%q=i.val := (Nat.mod_mod_of_dvd _ (dvd_pow_self q (by omega : b≠0))).trans hxi
  have hsub : prefixSet A (q^b) l ⊆ prefixSet A q i.val := by
    intro y hy
    obtain ⟨hy,hyl⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,by rw [← Nat.mod_mod_of_dvd y.val (dvd_pow_self q (by omega : b≠0)),hyl,hl]⟩
  refine ⟨l,⟨x,mem_filter.mpr ⟨hxA,rfl⟩⟩,?_,?_⟩
  · exact (card_le_card hsub).trans_lt (hu.trans_lt (Nat.mul_lt_mul_of_pos_left hup hr.pos))
  intro y hy z hz hne
  have he : N=q^(b-1+1)*(q^0*(2^c*(p^a*r))) := by
    rw [Nat.sub_add_cancel (by omega : 1≤b),pow_zero,one_mul,hN,mul_left_comm]
  have hM : ¬q ∣ 2^c*(p^a*r) := hq.coprime_iff_not_dvd.mp
    ((((Nat.coprime_primes hq Nat.prime_two).mpr (hp2.trans hpq).ne').pow_right c).mul_right
      ((((Nat.coprime_primes hq hp).mpr hpq.ne').pow_right a).mul_right
        ((Nat.coprime_primes hq hr).mpr hqr.ne)))
  have h' := sparse_cut_zero (k:=i.val) h.pair hq he hM (by omega)
    (by rw [Nat.sub_add_cancel (by omega : 1≤b)]; exact hsp)
    hy hz (by simpa using hne) (w:=l)
    (by rw [Nat.sub_add_cancel (by omega : 1≤b)]; exact Nat.mod_lt _ (pow_pos hq.pos b)) hl
  rwa [Nat.sub_add_cancel (by omega : 1≤b)] at h'

theorem star_separation (h : BadMiddle A B p q r b) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hp2 : 2<p) (hpq : p<q) (hqr : q<r)
    (hb : 2 ≤ b) (hN : N=2^c*(q^b*(p^a*r)))
    {o κ : ℕ} (hQ : ∀ x ∈ B, x.val%q ≠ o → x.val%r=κ)
    {u z : ZMod N} (hu : u∈B) (huq : u.val%q ≠ o) (hz : z∈B)
    (hpz : u.val%p^a = z.val%p^a) : z.val%r = κ := by
  by_contra hzr
  have hzo : z.val%q=o := by_contra fun hn ↦ hzr (hQ z hz hn)
  obtain ⟨l,hF,hsize,hcut⟩ := small_leaf h hp hq hr hp2 hpq hqr hb hN
  let F := prefixSet A (q^b) l
  have hleaf : ∀ x ∈ F, x.val%q^b=l := fun _ hx ↦ (mem_filter.mp hx).2
  have hpN : p^a ∣ N := (dvd_mul_right _ r).trans
    ((dvd_mul_left _ _).trans ((dvd_mul_left _ _).trans hN.symm.dvd))
  have hpo := hp.odd_of_ne_two hp2.ne'
  have hqo := hq.odd_of_ne_two (hp2.trans hpq).ne'
  have hro := hr.odd_of_ne_two ((hp2.trans hpq).trans hqr).ne'
  have hm : Odd A.card := h.size.symm ▸ (hpo.mul hqo).mul hro
  have ho : Odd (q^b*(p^a*r)) := hqo.pow.mul (hpo.pow.mul hro)
  have hqM : ¬q ∣ 2^c*(p^a*r) := hq.coprime_iff_not_dvd.mp
    ((((Nat.coprime_primes hq Nat.prime_two).mpr (hp2.trans hpq).ne').pow_right c).mul_right
      ((((Nat.coprime_primes hq hp).mpr hpq.ne').pow_right a).mul_right
        ((Nat.coprime_primes hq hr).mpr hqr.ne)))
  obtain ⟨v,hvq,hvu⟩ := full_avoids_two h.first_right (hp2.trans hpq) o (u.val%q)
  have hvp : u.val%p^a ≠ v.val.val%p^a := by
    intro he
    have hpr := ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne).pow_left a
    have hpd := (dvd_mul_left (p^a*r) (q^b)).trans ((dvd_mul_left _ _).trans hN.symm.dvd)
    have hL := (residue_dvd_iff hpd u v.val).mp (hpr.mul_dvd_of_dvd_of_dvd
      ((residue_dvd_iff ((dvd_mul_right _ r).trans hpd) _ _).mpr he)
      ((residue_dvd_iff ((dvd_mul_left r _).trans hpd) _ _).mpr
        ((hQ u hu huq).trans (hQ _ v.property hvq).symm)))
    obtain ⟨i,_,_,_,_,_,hsp⟩ := h.sparse.small
    have ht := sparse_parent_unique h.pair hm hq hN ho hqM i.val
      (card_pos.mp (h.first_left i)) hsp hu v.property hL
    exact hvu ((Nat.mod_mod_of_dvd _ (dvd_pow_self q (by omega : b-1≠0))).symm.trans
      ((congrArg (· % q) ht.symm).trans (Nat.mod_mod_of_dvd _ (dvd_pow_self q (by omega : b-1≠0)))))
  obtain ⟨k,hk⟩ : ∃ k:Fin r, (prefixSet F r k.val).card < p := by
    by_contra! hn
    have he : (∑ _i:Fin r,p) ≤ ∑ i:Fin r,(prefixSet F r i.val).card :=
      sum_le_sum fun i _ ↦ hn i
    rw [prefix_card_total F hr.pos, sum_const, card_univ,Fintype.card_fin,smul_eq_mul] at he
    exact hsize.not_ge he
  have hdepth (y : ZMod N) : pDepth p a z y = pDepth p a u y := by
    have h0 : pDepth p a z u = 0 := Nat.eq_zero_of_le_zero
      ((pDepth_iff hp hpN 0).mpr (by simpa using hpz.symm))
    have h1 := pDepth_le (u:=u) (v:=z) (w:=y) hp hpN
    have h2 := pDepth_le (u:=z) (v:=u) (w:=y) hp hpN
    rw [pDepth_symm hp hpN u z,h0] at h1
    rw [h0] at h2
    omega
  have hsl (y) (hy : y ∈ B) (hyq : y.val%q ≠ o) :
      ModZero F (p^pDepth p a u y) ↔ ModZero (prefixSet F r k.val) (p^pDepth p a u y) := by
    have hh := leaf_diff_r hp hq hr hp2 hpq hqr hN hleaf
      (show z.val%r ≠ y.val%r by rwa [hQ _ hy hyq]) (hcut z hz y hy (by rwa [hzo,ne_comm]))
    rw [hdepth] at hh
    exact mixed_slice_zero hr hro
      (hr.coprime_iff_not_dvd.mp (((Nat.coprime_primes hr hp).mpr (hpq.trans hqr).ne').pow_right _))
      F hh _ k.isLt
  have h0 := leaf_same_r hp hq hr hp2 hpq hqr hN hleaf
    ((hQ u hu huq).trans (hQ _ v.property hvq).symm) (hcut _ hu _ v.property hvu.symm)
  have hsmall := small_slice_lower hp hp2 (pDepth_pos hp hpN hvp) _ hk
    ((hsl v.val v.property hvq).mp h0)
  obtain ⟨w,hw⟩ := exists_binary_root ho
  obtain ⟨y,hy,hyn⟩ := restricted_nonzero h.pair hm hN ho hw hF hu
  by_cases hq' : y.val%q = u.val%q
  swap
  · exact hyn (reduce_sum _ _ hN ho (hcut _ hy _ hu hq') hw)
  have hyo : y.val%q ≠ o := hq' ▸ huq
  have hZ : ModZero F (p^pDepth p a u y) := by
    by_cases he : pDepth p a u y ≤ pDepth p a u v.val
    · exact (hsl _ hy hyo).mpr (hsmall _ he)
    rw [← pDepth_ultra hp hpN (lt_of_not_ge he)]
    exact leaf_same_r hp hq hr hp2 hpq hqr hN hleaf
      ((hQ _ v.property hvq).trans (hQ _ hy hyo).symm)
      (hcut _ v.property _ hy (by rwa [hq']))
  rw [pDepth_symm hp hpN u y] at hZ
  exact hyn (leaf_reduced_zero hp hq hr hp2 hpq hqr hN hleaf
    ((hQ _ hy hyo).trans (hQ _ hu huq).symm) hZ hw)

end TriplePriority
