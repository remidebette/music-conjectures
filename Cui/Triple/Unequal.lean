module

public import Cui.Triple.ExcludeSingle
public import Cui.Triple.Cell

/-!
# Distinct last children in a fixed r-class

An equal pair would make distinct columns orthogonal on any single
r-slice of the small class after reduction. A nonempty slice of size
less than p suffices for the rectangular Gram contradiction.
-/

@[expose] public section

namespace TriplePriority
open Finset ZMod Matrix

variable {N p q r a b c k β : ℕ} [NeZero N]
    {A B F S : Finset (ZMod N)} {x y z : ZMod N}

theorem pDepth_eq_of_label (hp : p.Prime) (hd : p^a ∣ N)
    (he : y.val % p^a = z.val % p^a) (x : ZMod N) :
    pDepth p a x y = pDepth p a x z := by
  have h (e) : pDepth p a x y ≤ e ↔ pDepth p a x z ≤ e := by
    have hdiv := pow_dvd_pow p (show a-e ≤ a from Nat.sub_le a e)
    rw [pDepth_iff hp hd,pDepth_iff hp hd,
      ← Nat.mod_mod_of_dvd y.val hdiv,he,Nat.mod_mod_of_dvd z.val hdiv]
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

private theorem unequal_coprime_dvd {i j n : ℕ} (h : i.Coprime j) :
    i*j ∣ n ↔ i ∣ n ∧ j ∣ n :=
  ⟨fun hd => ⟨(dvd_mul_right _ _).trans hd,(dvd_mul_left _ _).trans hd⟩,
    fun h' => h.mul_dvd_of_dvd_of_dvd h'.1 h'.2⟩

/-- A true zero with an order-q component and fixed r-coordinate
supplies a mixed reduced zero. -/
theorem last_mixed_zero (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (hN : N = 2^c*(q^b*(p^a*r)))
    (hrx : x.val % r = y.val % r)
    (hparent : x.val % q^(b-1) = y.val % q^(b-1))
    (hnext : x.val % q^b ≠ y.val % q^b) (hm : mask F (x-y) = 0) :
    ModZero F (p^pDepth p a x y * q) := by
  have hodd : q^b*(p^a*r) ∣ N := (dvd_mul_left _ _).trans hN.symm.dvd
  have hqN := (dvd_mul_right (q^b) (p^a*r)).trans hodd
  have hrN := (dvd_mul_left r (p^a)).trans ((dvd_mul_left _ _).trans hodd)
  have hq' : pDepth q b x y = 1 :=
    le_antisymm ((pDepth_iff hq hqN 1).mpr hparent) (pDepth_pos hq hqN hnext)
  have hco := ((((Nat.coprime_primes hq hp).mpr hpq.ne').pow_right a).mul_right
    ((Nat.coprime_primes hq hr).mpr hqr.ne)).pow_left b
  have hpr := ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne).pow_left a
  have hpq' := ((Nat.coprime_primes hp hq).mpr hpq.ne).pow_left (pDepth p a x y)
  have hd (n : ℕ) : q^b*(p^a*r) ∣ (x-y).val*n ↔ p^pDepth p a x y * q ∣ n := by
    have hrv := dvd_mul_of_dvd_left ((residue_dvd_iff hrN x y).mpr hrx) n
    rw [unequal_coprime_dvd hco, unequal_coprime_dvd hpr, iff_true_intro hrv, and_true,
      pDepth_kill_iff hq, pDepth_kill_iff hp,hq',pow_one,unequal_coprime_dvd hpq',and_comm]
  obtain ⟨l,hl⟩ := leaf_complex_order hN (Nat.mul_pos (pow_pos hp.pos _) hq.pos) hd
  exact modZero_of_mask
    ((hp.odd_of_ne_two hp2.ne').pow.mul (hq.odd_of_ne_two (hp2.trans hpq).ne')) hm hl

/-- The pure and mixed differences jointly give a zero in every low
q-class. The second witness need only have the same exact p-label. -/
theorem repeated_label_zero (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (hN : N = 2^c*(q^b*(p^a*r)))
    (hxy : x.val % q^b = y.val % q^b) (hry : x.val % r = y.val % r)
    (hrz : x.val % r = z.val % r)
    (hparent : x.val % q^(b-1) = z.val % q^(b-1))
    (hnext : x.val % q^b ≠ z.val % q^b)
    (hpz : y.val % p^a = z.val % p^a)
    (hm : mask A (x-y) = 0) (hm' : mask A (x-z) = 0) (i : Fin q) :
    ModZero (prefixSet A q i.val) (p^pDepth p a x y) := by
  have hpN : p^a ∣ N := (dvd_mul_right _ r).trans
    ((dvd_mul_left _ (q^b)).trans ((dvd_mul_left _ _).trans hN.symm.dvd))
  have hN' : N = 2^c*(p^a*(q^b*r)) := hN.trans (by ac_rfl)
  have hL : ¬ p ∣ q^b*r := hp.coprime_iff_not_dvd.mp
    ((((Nat.coprime_primes hp hq).mpr hpq.ne).pow_right b).mul_right
      ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne))
  have hco := ((Nat.coprime_primes hq hr).mpr hqr.ne).pow_left b
  have hpure := modZero_same_cofactor hp hp2 hN' hL
    (cofactor_eq_of_parts hco x y hxy hry) hm
  have hmix := last_mixed_zero hp hq hr hp2 hpq hqr hN hrz hparent hnext hm'
  rw [← pDepth_eq_of_label hp hpN hpz x] at hmix
  have hq' := hq.coprime_iff_not_dvd.mp
    (((Nat.coprime_primes hq hp).mpr hpq.ne').pow_right (pDepth p a x y))
  exact (mixed_slice_zero hq (hq.odd_of_ne_two (hp2.trans hpq).ne') hq'
    A hmix i.val i.isLt).mp hpure


omit [NeZero N] in
private theorem reindex_field (X : Finset (ZMod N)) (e : Fin X.card ≃ X)
    (f : ZMod N → FTwo) : ∑ i, f (e i).val = ∑ x ∈ X, f x :=
  (Equiv.sum_comp e (fun x : X => f x.val)).trans (sum_coe_sort X f)

/-- A proper nonempty rectangular submatrix with an odd number of
columns cannot have orthogonal rows and orthogonal columns after
simultaneous reduction of both root directions. -/
theorem unequal_gram {w : FTwo} (hw : w^N = 1)
    (F S : Finset (ZMod N)) (hf : 0 < F.card) (hlt : F.card < S.card) (hs : Odd S.card)
    (hrow : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∑ z ∈ S, w^(z*(x-y)).val = 0)
    (hcol : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → ∑ x ∈ F, w^(x*(y-z)).val = 0) : False := by
  let e : Fin F.card ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let f : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let G : Matrix (Fin F.card) (Fin S.card) FTwo :=
    Matrix.of fun i j => w^((e i).val * (f j).val).val
  let T : Matrix (Fin S.card) (Fin F.card) FTwo :=
    Matrix.of fun j i => w^(-((e i).val * (f j).val)).val
  have hinv (j i) : T j i * G i j = 1 := by
    simp only [T,G,Matrix.of_apply,← phase_add _ _ hw,neg_add_cancel,val_zero,pow_zero]
  refine Nonstar.impossible_orthogonal_columns G T hf hlt ?_ hinv ?_
  · ext i l
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases h : i = l
    · subst l
      have hcast : (S.card : FTwo) = 1 := by
        rw [CharP.cast_eq_mod FTwo 2,Nat.odd_iff.mp hs,Nat.cast_one]
      simp only [mul_comm (G i _),hinv,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        hcast,mul_one,ite_true]
    have hneq : (e i).val ≠ (e l).val := fun h' => h (e.injective (Subtype.ext h'))
    rw [ite_eq_right h]
    refine Eq.trans ?_ ((reindex_field S f (fun z => w^(z*((e i).val-(e l).val)).val)).trans
      (hrow _ (e i).property _ (e l).property hneq))
    refine sum_congr rfl fun j _ => ?_
    simp only [G,T,Matrix.of_apply,← phase_add _ _ hw,← sub_eq_add_neg,← sub_mul,
      mul_comm ((e i).val-(e l).val)]
  · intro j l hne
    have hneq : (f l).val ≠ (f j).val := fun h' => hne (f.injective (Subtype.ext h'.symm))
    refine Eq.trans ?_ ((reindex_field F e (fun z => w^(z*((f l).val-(f j).val)).val)).trans
      (hcol _ (f l).property _ (f j).property hneq))
    refine sum_congr rfl fun i _ => ?_
    simp only [G,T,Matrix.of_apply,← phase_add _ _ hw,neg_add_eq_sub,← mul_sub]

/-- Equality of two column sets gives two forms of each difference and
hence reduced orthogonality on the whole prescribed low q-class. -/
theorem repeated_child_columns (hs : SpectralPair A B) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (hN : N = 2^c*(q^b*(p^a*r)))
    (hb : 2 ≤ b) (hβ : β < q^(b-1)) {j l : Fin q} (hjl : j ≠ l)
    (he : cellLabels B p q r a b k β j = cellLabels B p q r a b k β l)
    (i : Fin q) {w : FTwo} (hw : IsPrimitiveRoot w (q^b*(p^a*r)))
    (x : ZMod N) (hx : x ∈ cellGroup B q r b k β j)
    (y : ZMod N) (hy : y ∈ cellGroup B q r b k β j) (hne : x ≠ y) :
    ∑ u ∈ prefixSet A q i.val, w^(u*(x-y)).val = 0 := by
  have hy' : (↑y.val : ZMod (p^a)) ∈ cellLabels B p q r a b k β l := by
    rw [← he]
    exact mem_image_of_mem _ hy
  obtain ⟨z,hz,hpz⟩ := mem_image.mp hy'
  obtain ⟨hxB,hxr,hxq⟩ := mem_cellGroup.mp hx
  obtain ⟨hyB,hyr,hyq⟩ := mem_cellGroup.mp hy
  obtain ⟨hzB,hzr,hzq⟩ := mem_cellGroup.mp hz
  have hqxy := hxq.trans hyq.symm
  have hqy : x.val % q^(b-1) = y.val % q^(b-1) := by
    have hd := pow_dvd_pow q (Nat.sub_le b 1)
    rw [← Nat.mod_mod_of_dvd x.val hd, hqxy,Nat.mod_mod_of_dvd y.val hd]
  have hstage (u : ZMod N) (v : Fin q) (h : u.val % q^b = β + v.val*q^(b-1)) :
      u.val % q^(b-1) = β := by
    have h' := child_residue_iff hq.pos hβ u.val v
    rw [Nat.sub_add_cancel (show 1 ≤ b by omega)] at h'
    exact (h'.mp h).1
  have hqxz := (hstage x j hxq).trans (hstage z l hzq).symm
  have hnext : x.val % q^b ≠ z.val % q^b := by
    rw [hxq,hzq]
    exact fun h => hjl (Fin.ext (Nat.eq_of_mul_eq_mul_right (pow_pos hq.pos _)
      (Nat.add_left_cancel h)))
  have hxz : x ≠ z := fun h => hnext (by rw [h])
  have hmod := repeated_label_zero hp hq hr hp2 hpq hqr hN hqxy
    (hxr.trans hyr.symm) (hxr.trans hzr.symm) hqxz hnext
    ((ZMod.natCast_eq_natCast_iff' _ _ _).mp hpz.symm)
    (hs.2 _ hxB _ hyB hne) (hs.2 _ hxB _ hzB hxz) i
  exact line_leaf_reduced_zero hp hq hr hp2 hpq hqr hN
    (show 1+(b-1) = b by omega) (z := i.val)
    (fun u hu => by rw [pow_one];exact (mem_filter.mp hu).2)
    (hxr.trans hyr.symm) hqy hmod hw


/-- Distinct child indices give distinct sets of p-labels. -/
theorem unequal_cells (h : CriticalPair A B p q r a b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (_ha : 2 ≤ a) (hb : 2 ≤ b)
    (hN : N = 2^c*(q^b*(p^a*r))) (i : Fin q)
    (hline : ∀ x ∈ prefixSet A q i.val, ∀ l < r, ∃ y ∈ prefixSet A q i.val,
      y.val % p^a = x.val % p^a ∧ y.val % q^b = x.val % q^b ∧ y.val % r = l)
    {u : ℕ} (hsize : (prefixSet A q i.val).card = r*u) (hu : 0 < u) (hup : u < p)
    {k β : ℕ} (_hk : k < r) (hβ : β < q^(b-1))
    (hcard : ∀ j : Fin q, (cellGroup B q r b k β j).card = p)
    (hort : ∀ j : Fin q, ∀ x ∈ prefixSet A q i.val, ∀ y ∈ prefixSet A q i.val,
      x ≠ y → x.val % r = y.val % r → mask (cellGroup B q r b k β j) (x-y) = 0) :
    Function.Injective (cellLabels B p q r a b k β) := by
  let X := prefixSet A q i.val
  have hpo := hp.odd_of_ne_two hp2.ne'
  have hqo := hq.odd_of_ne_two (hp2.trans hpq).ne'
  have hro := hr.odd_of_ne_two ((hp2.trans hpq).trans hqr).ne'
  have hm : Odd A.card := h.middle.size.symm ▸ (hpo.mul hqo).mul hro
  have ho : Odd (q^b*(p^a*r)) := hqo.pow.mul (hpo.pow.mul hro)
  have hinj := line_labels_inj h.middle.pair hm hp hq hr hpq hqr hN (F := X)
    (filter_subset _ _)
  obtain ⟨t,ht⟩ : ∃ t : Fin r, (prefixSet X r t.val).card < p := by
    by_contra! hn
    have hle : (∑ _j : Fin r, p) ≤ ∑ j : Fin r, (prefixSet X r j.val).card :=
      sum_le_sum fun j _ => hn j
    rw [prefix_card_total X hr.pos,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hle
    exact (Nat.mul_lt_mul_of_pos_left hup hr.pos).not_ge (hle.trans_eq hsize)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by
    unfold X
    rw [hsize]
    exact Nat.mul_pos hr.pos hu)
  obtain ⟨y,hy,_,_,hyt⟩ := hline x hx t.val t.isLt
  have hpos : 0 < (prefixSet X r t.val).card := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hyt⟩⟩
  obtain ⟨w,hw⟩ := exists_binary_root ho
  have hn := (hw.pow_eq_one_iff_dvd N).mpr ((dvd_mul_left _ _).trans hN.symm.dvd)
  intro j l he
  by_contra hjl
  refine unequal_gram hn (prefixSet X r t.val) (cellGroup B q r b k β j)
    hpos (by rw [hcard];exact ht) (by rw [hcard];exact hpo) ?_ ?_
  · intro x hx y hy hne
    obtain ⟨hx,hxr⟩ := mem_filter.mp hx
    obtain ⟨hy,hyr⟩ := mem_filter.mp hy
    exact reduce_sum _ (fun z => z*(x-y)) hN ho (hort j x hx y hy hne (hxr.trans hyr.symm)) hw
  · intro x hx y hy hne
    have hxy := (mem_cellGroup.mp hx).2.1.trans (mem_cellGroup.mp hy).2.1.symm
    have hcan := line_cancel hp hq hr hp2 hpq hqr hN hw X hinj hline x y t.isLt
    rw [ite_eq_left hxy] at hcan
    rw [← hcan]
    exact repeated_child_columns h.middle.pair hp hq hr hp2 hpq hqr hN hb hβ hjl he i hw
      x hx y hy hne

end TriplePriority
