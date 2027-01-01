module

public import Cui.Triple.StarSeparation
public import Cui.Triple.LineCancel
public import Cui.Triple.LineOrder

/-!
# Last q-parent of columns sharing the r-label

The sparse first-q class is assumed to be a union of complete r-lines
in the odd projection. A maximal q-difference order detects the first
split in a column fibre. A single cross-colour witness then suffices on
the p-axis, by the ultrametric inequality for its difference orders.
-/

@[expose] public section

namespace TriplePriority
open Finset ZMod

variable {N p q r a b c s t k : ℕ} [NeZero N]
    {A B F : Finset (ZMod N)} {u v : ZMod N}

/-- Locate the first split of the whole column fibre containing u.
Here s is the common prefix length and t+1 the reflected row depth. -/
theorem line_first_split (hq : q.Prime) (hd : q^b ∣ N)
    (hu : u ∈ B) (hv : v ∈ B) (hrv : u.val % r = v.val % r)
    (hne : u.val % q^(b-1) ≠ v.val % q^(b-1)) :
    ∃ s t : ℕ, 1 ≤ t ∧ t+1+s = b ∧
      (∀ y ∈ B, y.val % r = u.val % r → y.val % q^s = u.val % q^s) ∧
      ∃ z ∈ B, z.val % r = u.val % r ∧ z.val % q^(s+1) ≠ u.val % q^(s+1) := by
  let S := prefixSet B r (u.val % r)
  have hU : u ∈ S := mem_filter.mpr ⟨hu, rfl⟩
  have hV : v ∈ S := mem_filter.mpr ⟨hv, hrv.symm⟩
  obtain ⟨z, hz, hmax⟩ := S.exists_max_image (fun y => pDepth q b u y) ⟨u, hU⟩
  let d := pDepth q b u z
  have hlt : 1 < d := lt_of_lt_of_le
    (lt_of_not_ge ((pDepth_iff hq hd 1).not.mpr hne)) (hmax v hV)
  have hbd : d ≤ b := pDepth_bound q b u z
  refine ⟨b-d, d-1, by omega, by omega, ?_, z, (mem_filter.mp hz).1, (mem_filter.mp hz).2, ?_⟩
  · intro y hy he
    exact ((pDepth_iff hq hd d).mp (hmax y (mem_filter.mpr ⟨hy, he⟩))).symm
  · intro he
    have hbad : d ≤ d-1 := (pDepth_iff hq hd _).mpr (by
      rw [show b-(d-1) = b-d+1 by omega]; exact he.symm)
    omega

/-- At a fixed row prefix contained in the sparse class, every pair of
columns crossing the selected depth is orthogonal on that prefix. -/
theorem line_prefix_cut (h : BadMiddle A B p q r b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (hN : N = 2^c*(q^b*(p^a*r)))
    {i : Fin q} (hsp : ((prefixSet A q i.val).image (fun x => x.val % q^b)).card < q)
    (ht : 1 ≤ t) (he : t+1+s = b) :
    ∃ l : ℕ, (prefixSet A (q^(t+1)) l).Nonempty ∧
      prefixSet A (q^(t+1)) l ⊆ prefixSet A q i.val ∧
      ∀ y ∈ B, ∀ z ∈ B, y.val % q^(s+1) ≠ z.val % q^(s+1) →
        mask (prefixSet A (q^(t+1)) l) (y-z) = 0 := by
  let M := 2^c*(p^a*r)
  have hqM : ¬ q ∣ M := hq.coprime_iff_not_dvd.mp
    ((((Nat.coprime_primes hq Nat.prime_two).mpr (hp2.trans hpq).ne').pow_right c).mul_right
      ((((Nat.coprime_primes hq hp).mpr hpq.ne').pow_right a).mul_right
        ((Nat.coprime_primes hq hr).mpr hqr.ne)))
  have hn : N = q^(t+1)*(q^s*M) := by
    rw [← mul_assoc, ← pow_add, he, hN, mul_left_comm]
  obtain ⟨x,hx⟩ := card_pos.mp (h.first_left i)
  obtain ⟨hxA,hxi⟩ := mem_filter.mp hx
  let l := x.val % q^(t+1)
  have hd := dvd_pow_self q (Nat.succ_ne_zero t)
  have hl : l % q = i.val := (Nat.mod_mod_of_dvd _ hd).trans hxi
  refine ⟨l, ⟨x, mem_filter.mpr ⟨hxA, rfl⟩⟩, ?_, ?_⟩
  · intro y hy
    obtain ⟨hy, hyl⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy, by rw [← Nat.mod_mod_of_dvd y.val hd, hyl, hl]⟩
  · intro y hy z hz hne
    exact sparse_cut_zero h.pair hq hn hqM ht (k := i.val) (by rwa [he]) hy hz hne
      (Nat.mod_lt _ (pow_pos hq.pos _)) hl

/-- A restriction of the row set has simple triples of odd labels. -/
theorem line_labels_inj (hs : SpectralPair A B) (hm : Odd A.card)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hN : N = 2^c*(q^b*(p^a*r))) (hF : F ⊆ A) :
    ∀ x ∈ F, ∀ y ∈ F, x.val % p^a = y.val % p^a →
      x.val % q^b = y.val % q^b → x.val % r = y.val % r → x = y := by
  let D := q^b*(p^a*r)
  let _ : NeZero D := ⟨fun h => NeZero.ne N (by unfold D at h; rw [hN,h,mul_zero])⟩
  have hd : D ∣ N := (dvd_mul_left _ _).trans hN.symm.dvd
  have h2 : ¬ 2 ∣ A.card := fun h0 => Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr h0)
  have hcop : (p^a).Coprime r :=
    ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne).pow_left a
  have hcop' : (q^b).Coprime (p^a*r) :=
    ((((Nat.coprime_primes hq hp).mpr hpq.ne').pow_right a).mul_right
      ((Nat.coprime_primes hq hr).mpr hqr.ne)).pow_left b
  let π := ZMod.castHom hd (ZMod D)
  have hd' : p^a*r ∣ N := (dvd_mul_left _ _).trans hd
  intro x hx y hy hxp hxq hxr
  have hdiv : D ∣ (x-y).val := hcop'.mul_dvd_of_dvd_of_dvd
    ((residue_dvd_iff ((dvd_mul_right _ _).trans hd) x y).mpr hxq)
    (hcop.mul_dvd_of_dvd_of_dvd
      ((residue_dvd_iff ((dvd_mul_right _ _).trans hd') x y).mpr hxp)
      ((residue_dvd_iff ((dvd_mul_left _ _).trans hd') x y).mpr hxr))
  rw [← ZMod.natCast_eq_zero_iff, ← map_natCast π, ZMod.natCast_zmod_val, map_sub,
    sub_eq_zero] at hdiv
  exact spectral_inj Nat.prime_two hN h2 hs (hF hx) (hF hy) hdiv

/-- Transfer a pure p-zero to a slice through evaluation at one fixed
primitive root of the whole odd conductor. Multiples of a suitable step
realize every primitive p-root, including the trivial character. -/
theorem line_slice_modZero {e : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hN : N = 2^c*(q^b*(p^a*r))) (he : e ≤ a)
    {w : FTwo} (hw : IsPrimitiveRoot w (q^b*(p^a*r)))
    (hs : ∀ v : ZMod N, v.val % r = 0 →
      (∑ x ∈ F, w ^ (x*v).val) = ∑ x ∈ prefixSet F r k, w ^ (x*v).val)
    (hz : ModZero F (p^e)) : ModZero (prefixSet F r k) (p^e) := by
  let _ : NeZero (p^e) := ⟨(pow_pos hp.pos e).ne'⟩
  let d := q^b*(p^(a-e)*r)
  have hd : 0 < d := Nat.mul_pos (pow_pos hq.pos _) (Nat.mul_pos (pow_pos hp.pos _) hr.pos)
  have hfac : q^b*(p^a*r) = d*p^e := by
    calc
      _ = q^b*(p^(a-e+e)*r) := by rw [Nat.sub_add_cancel he]
      _ = _ := by unfold d; rw [pow_add]; ac_rfl
  have hroot : IsPrimitiveRoot (w^d) (p^e) := by
    constructor
    · rw [← pow_mul, ← hfac, hw.pow_eq_one]
    · intro i hi
      rw [← pow_mul, hw.pow_eq_one_iff_dvd, hfac] at hi
      exact Nat.dvd_of_mul_dvd_mul_left hd hi
  have hwN : w ^ N = 1 := (hw.pow_eq_one_iff_dvd _).mpr ((dvd_mul_left _ _).trans hN.symm.dvd)
  have hrN : r ∣ N := (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _).trans hN.symm.dvd
  intro ξ hξ
  obtain ⟨j, _, _, hj⟩ := hroot.isPrimitiveRoot_iff.mp hξ
  let v : ZMod N := ↑(d*j)
  have hv : v.val % r = 0 := by
    unfold v
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ hrN]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_mul_left r _) _) _)
  have hphase (x : ZMod N) : w ^ (x*v).val = ξ ^ x.val := by
    have hx : x*v = (↑(x.val*(d*j)) : ZMod N) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [hx, ZMod.val_natCast, ← pow_eq_pow_mod _ hwN, mul_comm x.val, pow_mul, pow_mul, hj]
  have hc := hs v hv
  simp only [hphase] at hc
  exact hc.symm.trans (hz ξ hξ)

/-- Comparing one cross-colour pair gives every smaller order. A larger
target order is unchanged on switching to the other member of the pair. -/
theorem slice_orders_from_one_pair (hp : p.Prime) (hp2 : 2 < p) (hpN : p^a ∣ N)
    (hsize : F.card < p) (hu : u ∈ B) (hv : v ∈ B)
    (hvr : v.val % r = u.val % r) (hvq : v.val % q^(s+1) ≠ u.val % q^(s+1))
    (hzero : ∀ y ∈ B, ∀ z ∈ B, y.val % r = u.val % r → z.val % r = u.val % r →
      y.val % q^(s+1) ≠ z.val % q^(s+1) → ModZero F (p^pDepth p a y z))
    {y : ZMod N} (hy : y ∈ B) (hyr : y.val % r = u.val % r)
    (hyq : y.val % q^(s+1) = u.val % q^(s+1)) :
    ModZero F (p^pDepth p a y u) := by
  have hv0 := hzero u hu v hv rfl hvr (Ne.symm hvq)
  rw [pDepth_symm hp hpN y u]
  by_cases hle : pDepth p a u y ≤ pDepth p a u v
  · by_cases he : pDepth p a u v = 0
    · rw [show pDepth p a u y = pDepth p a u v by omega]
      exact hv0
    exact small_slice_lower hp hp2 (Nat.pos_of_ne_zero he) F hsize hv0 _ hle
  · rw [← pDepth_ultra hp hpN (lt_of_not_ge hle)]
    exact hzero v hv y hy hvr hyr (by rwa [hyq])

omit [NeZero N] in
/-- Transfer complete r-lines from a first class to a deeper prefix. -/
private theorem restrict_lines {G : Finset (ZMod N)} {l : ℕ}
    (hsub : prefixSet A (q^(t+1)) l ⊆ G) (hGA : G ⊆ A) (he : t+1+s=b)
    (hline : ∀ x ∈ G, ∀ k < r, ∃ y ∈ G,
      y.val % p^a = x.val % p^a ∧ y.val % q^b = x.val % q^b ∧ y.val % r = k) :
    ∀ x ∈ prefixSet A (q^(t+1)) l, ∀ k < r, ∃ y ∈ prefixSet A (q^(t+1)) l,
      y.val % p^a = x.val % p^a ∧ y.val % q^b = x.val % q^b ∧ y.val % r = k := by
  intro x hx k hk
  obtain ⟨y, hy, hyp, hyq, hyr⟩ := hline x (hsub hx) k hk
  have hd : q^(t+1) ∣ q^b := Nat.pow_dvd_pow _ (by omega)
  refine ⟨y, mem_filter.mpr ⟨hGA hy, ?_⟩, hyp, hyq, hyr⟩
  rw [← Nat.mod_mod_of_dvd y.val hd, hyq, Nat.mod_mod_of_dvd _ hd]
  exact (mem_filter.mp hx).2

/-- A fixed column r-label determines a single last q-parent. The full
matrix is used only to obtain one nonzero restricted pairing. -/
theorem line_parent (h : BadMiddle A B p q r b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (_hb : 2 ≤ b)
    (hN : N = 2^c*(q^b*(p^a*r)))
    {i : Fin q} (hsp : ((prefixSet A q i.val).image (fun x => x.val % q^b)).card < q)
    (hsize : (prefixSet A q i.val).card < r*p)
    (hline : ∀ x ∈ prefixSet A q i.val, ∀ k < r, ∃ y ∈ prefixSet A q i.val,
      y.val % p^a = x.val % p^a ∧ y.val % q^b = x.val % q^b ∧ y.val % r = k)
    (hu : u ∈ B) (hv : v ∈ B) (hrv : u.val % r = v.val % r) :
    u.val % q^(b-1) = v.val % q^(b-1) := by
  by_contra hne
  have hqN : q^b ∣ N := (dvd_mul_right _ _).trans ((dvd_mul_left _ _).trans hN.symm.dvd)
  have hpN : p^a ∣ N := (dvd_mul_right _ r).trans
    ((dvd_mul_left _ _).trans ((dvd_mul_left _ _).trans hN.symm.dvd))
  obtain ⟨s,t,ht,he,hpre,z,hz,hzr,hzq⟩ := line_first_split hq hqN hu hv hrv hne
  obtain ⟨l,hF,hsub,hcut⟩ := line_prefix_cut h hp hq hr hp2 hpq hqr hN hsp ht he
  let F := prefixSet A (q^(t+1)) l
  have hleaf : ∀ x ∈ F, x.val % q^(t+1) = l := fun _ hx => (mem_filter.mp hx).2
  have hpo := hp.odd_of_ne_two hp2.ne'
  have hqo := hq.odd_of_ne_two (hp2.trans hpq).ne'
  have hro := hr.odd_of_ne_two ((hp2.trans hpq).trans hqr).ne'
  have hm : Odd A.card := h.size.symm ▸ (hpo.mul hqo).mul hro
  have ho : Odd (q^b*(p^a*r)) := hqo.pow.mul (hpo.pow.mul hro)
  have hinj := line_labels_inj h.pair hm hp hq hr hpq hqr hN (F := F) (filter_subset _ _)
  have hlines := restrict_lines hsub (filter_subset _ _) he hline
  obtain ⟨k,hk⟩ : ∃ k : Fin r, (prefixSet F r k.val).card < p := by
    by_contra! hn
    have hh : (∑ _j : Fin r, p) ≤ ∑ j : Fin r, (prefixSet F r j.val).card :=
      sum_le_sum fun j _ => hn j
    rw [prefix_card_total F hr.pos, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hh
    exact hsize.not_ge (hh.trans (card_le_card hsub))
  obtain ⟨w, hw⟩ := exists_binary_root ho
  have hcancel := fun y z => line_cancel hp hq hr hp2 hpq hqr hN hw F hinj hlines y z k.isLt
  have hfix (v : ZMod N) (hvr : v.val % r = 0) :
      (∑ x ∈ F, w^(x*v).val) = ∑ x ∈ prefixSet F r k.val, w^(x*v).val := by
    simpa only [sub_zero, ZMod.val_zero, Nat.zero_mod, ite_eq_left hvr] using hcancel v 0
  have hzslice (y) (hy : y ∈ B) (z') (hz' : z' ∈ B)
      (hyr : y.val % r = u.val % r) (hzr' : z'.val % r = u.val % r)
      (hyz : y.val % q^(s+1) ≠ z'.val % q^(s+1)) :
      ModZero (prefixSet F r k.val) (p^pDepth p a y z') := by
    refine line_slice_modZero hp hq hr hN (pDepth_bound p a y z') hw hfix ?_
    exact line_leaf_same_r hp hq hr hp2 hpq hqr hN he hleaf (hyr.trans hzr'.symm)
      ((hpre y hy hyr).trans (hpre z' hz' hzr').symm) (hcut y hy z' hz' hyz)
  obtain ⟨y, hy, hyn⟩ := restricted_nonzero h.pair hm hN ho hw hF hu
  apply hyn
  by_cases hyr : y.val % r = u.val % r
  swap
  · exact (hcancel y u).trans (ite_eq_right hyr)
  by_cases hyq : y.val % q^(s+1) = u.val % q^(s+1)
  swap
  · exact reduce_sum _ _ hN ho (hcut y hy u hu hyq) hw
  have hz' := slice_orders_from_one_pair hp hp2 hpN hk hu hz hzr hzq hzslice hy hyr hyq
  refine (hcancel y u).trans ?_
  rw [ite_eq_left hyr]
  exact line_leaf_reduced_zero hp hq hr hp2 hpq hqr hN he
    (fun x hx => hleaf x (mem_filter.mp hx).1) hyr (hpre y hy hyr) hz' hw

end TriplePriority
