module

public import Cui.Triple.RectDual
public import Cui.Triple.RectParity

/-! Every small class of a critical pair is a union of complete r-lines
on the odd projection. The complex phases exclude the two-rectangle case. -/

@[expose] public section

namespace TriplePriority
open Finset ZMod
variable {N p q r a b c : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem odd_three_inj (hs : SpectralPair A B) (hm : Odd A.card)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p<q) (hqr : q<r)
    (hN : N=2^c*(q^b*(p^a*r))) {x y : ZMod N} (hx : x ∈ A) (hy : y ∈ A)
    (he : x.val%p^a=y.val%p^a) (hf : x.val%q^b=y.val%q^b)
    (hg : x.val%r=y.val%r) : x=y := by
  let L := q^b*(p^a*r)
  let _ : NeZero L := ⟨fun h ↦ NeZero.ne N (by rw [hN,show q^b*(p^a*r)=0 from h,mul_zero])⟩
  have hd : L ∣ N := (dvd_mul_left _ _).trans hN.symm.dvd
  have hd1 := (dvd_mul_right (q^b) (p^a*r)).trans hd
  have hd2 := (dvd_mul_left (p^a*r) (q^b)).trans hd
  have hc := ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne).pow_left a
  have hc' := ((((Nat.coprime_primes hq hp).mpr hpq.ne').pow_right a).mul_right
    ((Nat.coprime_primes hq hr).mpr hqr.ne)).pow_left b
  have hh := hc'.mul_dvd_of_dvd_of_dvd ((residue_dvd_iff hd1 x y).mpr hf)
    (hc.mul_dvd_of_dvd_of_dvd ((residue_dvd_iff ((dvd_mul_right _ _).trans hd2) x y).mpr he)
      ((residue_dvd_iff ((dvd_mul_left _ _).trans hd2) x y).mpr hg))
  let π := castHom hd (ZMod L)
  change L ∣ (x-y).val at hh
  rw [← natCast_eq_zero_iff, ← map_natCast π, natCast_zmod_val, map_sub, sub_eq_zero] at hh
  exact spectral_inj Nat.prime_two hN
    (fun h ↦ Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr h)) hs hx hy hh

theorem critical_leaf_lines (h : CriticalPair A B p q r a b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hN : N = 2^c*(q^b*(p^a*r))) {l : ℕ}
    (hne : (prefixSet A (q^b) l).Nonempty) (hsize : (prefixSet A (q^b) l).card < r*p)
    (hcut : ∀ y ∈ B, ∀ z ∈ B, y.val%q≠z.val%q → mask (prefixSet A (q^b) l) (y-z)=0) :
    ∀ x ∈ prefixSet A (q^b) l, ∀ k < r, Supports (prefixSet A (q^b) l) (p^a) r (x.val%p^a) k := by
  let F := prefixSet A (q^b) l
  have hpr := hpq.trans hqr
  have hr2 := hp2.trans hpr
  have hm : Odd A.card := h.middle.size.symm ▸ ((hp.odd_of_ne_two hp2.ne').mul
    (hq.odd_of_ne_two (hp2.trans hpq).ne')).mul (hr.odd_of_ne_two hr2.ne')
  have hf : F ⊆ A := filter_subset _ _
  have hleaf (x) (hx:x∈F) : x.val%q^b=l := (mem_filter.mp hx).2
  have hinj (x) (hx:x∈F) (y) (hy:y∈F) (h1:x.val%p^a=y.val%p^a) (h2:x.val%r=y.val%r) :=
    odd_three_inj h.middle.pair hm hp hq hr hpq hqr hN (hf hx) (hf hy) h1
      ((hleaf x hx).trans (hleaf y hy).symm) h2
  have hd : p^a ∣ N := (dvd_mul_right _ r).trans
    ((dvd_mul_left _ _).trans ((dvd_mul_left _ _).trans hN.symm.dvd))
  obtain ⟨u,hu,v,hv,hup,huq,hur⟩ := critical_three_way h hp hq hr hp2 hpq hqr ha hb hN
  have hmix := leaf_diff_r hp hq hr hp2 hpq hqr hN hleaf hur (hcut u hu v hv huq)
  rw [low_p_depth hp hd hup] at hmix
  have he := rect_even_of_mixed hp hr hp2 hr2 hpr (by omega) hinj hmix
  obtain ⟨α,hα⟩ := h.middle.sparse.leaf_dvd l
  have hlt := (Nat.mul_lt_mul_left hr.pos).mp (hα.symm.trans_lt hsize)
  apply rect_lines hp hr hpr (by omega) hlt hα hinj he
  intro hdiag
  have hall := rect_joint h.middle.pair (h.middle.pair.1 ▸ hm) hp hq hr hp2 hpq hqr ha
    hN hf hleaf he hdiag
  have hphase := rect_opposite_phase hp hq hr hp2 hpq hqr ha hb hN hinj hdiag
  refine three_phase_conflict hp2 (hp2.trans hpq) h.middle.first_right hall ?_ hcut hr hphase
  intro y hy z hz hpy hqy hry
  have hz' := leaf_same_r hp hq hr hp2 hpq hqr hN hleaf hry (hcut y hy z hz hqy)
  rw [low_p_depth hp hd hpy] at hz'
  have hdv := mixed_pure_dvd hp hr hp2 hr2 hpr (by omega) hinj hmix hz'
  have hv' := ((Nat.coprime_primes hp hr).mpr hpr.ne).mul_dvd_of_dvd_of_dvd
    hdv (h.middle.sparse.leaf_dvd l)
  rw [Nat.mul_comm r p] at hsize
  exact hsize.not_ge (Nat.le_of_dvd (card_pos.mpr hne) hv')

theorem small_lines (h : CriticalPair A B p q r a b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hN : N = 2^c*(q^b*(p^a*r))) (i : Fin q)
    (hsp : ((prefixSet A q i.val).image (fun x ↦ x.val%q^b)).card < q)
    (hsize : (prefixSet A q i.val).card < r*p) :
    ∀ x∈prefixSet A q i.val,∀ k<r,∃ y∈prefixSet A q i.val,
      y.val%p^a=x.val%p^a ∧ y.val%q^b=x.val%q^b ∧ y.val%r=k := by
  intro x hx k hk
  obtain ⟨hxA,hxi⟩ := mem_filter.mp hx
  let l := x.val%q^b
  have hl : l%q=i.val := (Nat.mod_mod_of_dvd _ (dvd_pow_self q (by omega : b≠0))).trans hxi
  have hsub : prefixSet A (q^b) l ⊆ prefixSet A q i.val := by
    intro y hy
    obtain ⟨hy,hyl⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,by rw [← Nat.mod_mod_of_dvd y.val (dvd_pow_self q (by omega : b≠0)),hyl,hl]⟩
  have hcut (y) (hy:y∈B) (z) (hz:z∈B) (hne:y.val%q≠z.val%q) :
      mask (prefixSet A (q^b) l) (y-z)=0 := by
    have he : N=q^(b-1+1)*(q^0*(2^c*(p^a*r))) := by
      rw [Nat.sub_add_cancel (by omega : 1≤b),pow_zero,one_mul,hN,mul_left_comm]
    have hM : ¬q ∣ 2^c*(p^a*r) := hq.coprime_iff_not_dvd.mp
      ((((Nat.coprime_primes hq Nat.prime_two).mpr (hp2.trans hpq).ne').pow_right c).mul_right
        ((((Nat.coprime_primes hq hp).mpr hpq.ne').pow_right a).mul_right
          ((Nat.coprime_primes hq hr).mpr hqr.ne)))
    have h' := sparse_cut_zero (k:=i.val) h.middle.pair hq he hM (by omega)
      (by rw [Nat.sub_add_cancel (by omega : 1≤b)]; exact hsp)
      hy hz (by simpa using hne) (w:=l)
      (by rw [Nat.sub_add_cancel (by omega : 1≤b)]; exact Nat.mod_lt _ (pow_pos hq.pos b)) hl
    rwa [Nat.sub_add_cancel (by omega : 1≤b)] at h'
  have hxF : x ∈ prefixSet A (q^b) l := mem_filter.mpr ⟨hxA,rfl⟩
  obtain ⟨y,hy,hp',hr'⟩ := critical_leaf_lines h hp hq hr hp2 hpq hqr ha hb hN
    ⟨x,hxF⟩ ((card_le_card hsub).trans_lt hsize) hcut x hxF k hk
  exact ⟨y,hsub hy,hp',(mem_filter.mp hy).2,hr'⟩

end TriplePriority
