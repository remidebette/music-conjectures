module

public import Cui.Triple.LineCancel
public import Cui.Triple.LastCases
public import Cui.Triple.RankReduction

/-!
# A nonsingular block across rows on complete r-lines

A finite Fourier sum along each complete line isolates a single column
r-label in characteristic two. The selected minor is diagonal there.
Lifting the nonzero determinant uses one common primitive substitution.
-/

@[expose] public section

namespace TriplePriority
open Finset ZMod Matrix AddChar Polynomial

variable {N p q r a b c R : ℕ} [NeZero N] {A B : Finset (ZMod N)}

def sliceRows (A : Finset (ZMod N)) (q r i t : ℕ) : Finset A :=
  (rowFibre A q i).filter fun x => x.val.val%r = t

private theorem gram_row_sum (hs : SpectralPair A B) (hm : Odd A.card)
    (hN : N = 2^c*R) (ho : Odd R) {w : FTwo} (hw : IsPrimitiveRoot w R)
    (x : A) (v : ZMod N) (hv : v ∈ A) :
    (∑ z ∈ B, w^(z*(x.val-v)).val) = if x.val = v then 1 else 0 := by
  have hwN := (hw.pow_eq_one_iff_dvd _).mpr ((dvd_mul_left _ _).trans hN.symm.dvd)
  let v' : A := ⟨v,hv⟩
  have h := reduced_orthogonality hs hm hN ho hw x v'
  have he : x = v' ↔ x.val = v := Subtype.ext_iff
  rw [if_congr he rfl rfl] at h
  simp only [← phase_add _ _ hwN,← sub_eq_add_neg,← sub_mul] at h
  change (∑ z : B, w^((x.val-v)*z.val).val) = _ at h
  rw [sum_coe_sort B (fun z => w^((x.val-v)*z).val)] at h
  simpa only [mul_comm (x.val-v)] using h

/-- The column projection onto label k, evaluated against a row u on one
chosen line F, vanishes off F and has a nonzero phase on F. -/
theorem line_projector_entry (hs : SpectralPair A B) (hm : Odd A.card)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (hN : N=2^c*(q^b*(p^a*r)))
    (ho : Odd (q^b*(p^a*r))) {w : FTwo} (hw : IsPrimitiveRoot w (q^b*(p^a*r)))
    (F : Finset (ZMod N)) (hF : F ⊆ A)
    (hinj : ∀ x ∈ F, ∀ y ∈ F, x.val%p^a = y.val%p^a →
      x.val%q^b = y.val%q^b → x.val%r = y.val%r → x = y)
    (hline : ∀ x ∈ F, ∀ k < r, ∃ y ∈ F, y.val%p^a = x.val%p^a ∧
      y.val%q^b = x.val%q^b ∧ y.val%r = k)
    (x : A) (u : ZMod N) {k t : ℕ} (hk : k < r) (ht : t < r)
    (hsingle : prefixSet F r t = {u}) :
    (∑ z ∈ prefixSet B r k, w^(z*(x.val-u)).val) =
      if x.val ∈ F then w^((x.val-u)*(k : ZMod N)).val else 0 := by
  have hRN := (dvd_mul_left (q^b*(p^a*r)) _).trans hN.symm.dvd
  have hrN := (dvd_mul_of_dvd_right (dvd_mul_left r (p^a)) (q^b)).trans hRN
  have hkr : (k : ZMod N).val%r=k := by
    rw [val_natCast,Nat.mod_mod_of_dvd _ hrN,Nat.mod_eq_of_lt hk]
  have hwN := (hw.pow_eq_one_iff_dvd _).mpr hRN
  let f (v z : ZMod N) := w^((v-u)*↑k).val * w^(z*(x.val-v)).val
  have hinner (z : ZMod N) :
      (∑ v ∈ F, f v z) = if z.val%r = k then w^(z*(x.val-u)).val else 0 := by
    calc
      _ = w^(z*x.val-u*(k : ZMod N)).val * ∑ v ∈ F, w^(v*((k : ZMod N)-z)).val := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun v _ => ?_
        unfold f
        rw [← phase_add _ _ hwN, ← phase_add _ _ hwN]
        congr 2
        ring
      _ = _ := by
        rw [line_cancel hp hq hr hp2 hpq hqr hN hw F hinj hline _ _ ht, hkr,hsingle,
          sum_singleton]
        by_cases h : z.val % r = k
        · rw [ite_eq_left h.symm,ite_eq_left h,← phase_add _ _ hwN]
          congr 2
          ring
        rw [ite_eq_right (Ne.symm h),ite_eq_right h,mul_zero]
  calc
    _ = ∑ z ∈ B, ∑ v ∈ F, f v z := by
      unfold prefixSet
      rw [sum_filter]
      exact sum_congr rfl fun z _ => (hinner z).symm
    _ = ∑ v ∈ F, if x.val = v then w^((v-u)*(k : ZMod N)).val else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun v hv => ?_
      unfold f
      rw [← Finset.mul_sum,gram_row_sum hs hm hN ho hw x v (hF hv),mul_ite,mul_one,mul_zero]
    _ = _ := sum_ite_eq F x.val (fun v => w^((v-u)*(k : ZMod N)).val)

private theorem lift_diagonal_minor {I : Type*} [Fintype I] [DecidableEq I]
    (hN : N = 2^c*R) (ho : Odd R) {w : FTwo} (hw : IsPrimitiveRoot w R)
    (hA : 0 < A.card) (C : Finset (ZMod N)) (u v : I → A) (g : I → FTwo)
    (hg : ∀ i, g i ≠ 0)
    (hdiag : ∀ i j, (∑ z ∈ C, w^(z*((u i).val-(v j).val)).val) =
      if i = j then g i else 0) :
    IsUnit (Matrix.of fun i j => colProj A C (u i) (v j)).det := by
  let W : Matrix I I ℤ[X] := Matrix.of fun i j =>
    ∑ z ∈ C, (Polynomial.X : ℤ[X]) ^ (z*((u i).val-(v j).val)).val
  let f : ℤ[X] →+* ℂ := (aeval (stdAddChar (1 : ZMod N))).toRingHom
  let k : ℤ[X] →+* FTwo := (aeval w).toRingHom
  have hred : k.mapMatrix W = Matrix.diagonal g := by
    ext i j
    change aeval w (W i j) = _
    simpa only [W, Matrix.of_apply, map_sum,map_pow,aeval_X,diagonal_apply] using hdiag i j
  have hn : (f.mapMatrix W).det ≠ 0 := by
    rw [← RingHom.map_det]
    intro h
    have hh : k W.det = 0 := odd_aeval_zero hN ho hw W.det h
    rw [RingHom.map_det,hred,Matrix.det_diagonal] at hh
    exact (Finset.prod_ne_zero_iff.mpr (fun i _ => hg i)) hh
  have he : (Matrix.of fun i j => colProj A C (u i) (v j)) =
      (A.card : ℂ)⁻¹ • f.mapMatrix W := by
    ext i j
    rw [Matrix.of_apply,colProj_apply,Matrix.smul_apply,smul_eq_mul]
    apply congrArg ((A.card : ℂ)⁻¹ * ·)
    change mask C _ = aeval (stdAddChar (1 : ZMod N)) (W i j)
    simp only [W,Matrix.of_apply,map_sum,map_pow,aeval_X,← map_nsmul_eq_pow,
      nsmul_eq_mul,mul_one,natCast_zmod_val,mask]
  rw [he,Matrix.det_smul]
  have hcard : (A.card : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hcard)) hn)

/-- For two arbitrary r-slices, choose on the second slice the partner
of each row on its complete odd line. The resulting complex minor is a unit. -/
theorem line_minor (h : CriticalPair A B p q r a b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (_ha : 2 ≤ a) (_hb : 2 ≤ b)
    (hN : N=2^c*(q^b*(p^a*r))) (i : Fin q)
    (hline : ∀ x ∈ prefixSet A q i.val, ∀ j < r, ∃ y ∈ prefixSet A q i.val,
      y.val%p^a = x.val%p^a ∧ y.val%q^b = x.val%q^b ∧ y.val%r = j)
    (k t t' : ℕ) (hk : k < r) (_ht : t < r) (ht' : t' < r) :
    ∃ φ : (sliceRows A q r i.val t) → A,
      (∀ x, φ x ∈ sliceRows A q r i.val t') ∧
      IsUnit (Matrix.of (fun (x y : sliceRows A q r i.val t) =>
        colProj A (prefixSet B r k) x.val (φ y))).det := by
  let X := prefixSet A q i.val
  let I := ↥(sliceRows A q r i.val t)
  let R := q^b*(p^a*r)
  have hR : R ∣ N := (dvd_mul_left _ _).trans hN.symm.dvd
  let _ : NeZero R := ⟨(Nat.pos_of_dvd_of_pos hR (NeZero.pos N)).ne'⟩
  have hpo := hp.odd_of_ne_two hp2.ne'
  have hqo := hq.odd_of_ne_two (hp2.trans hpq).ne'
  have hro := hr.odd_of_ne_two ((hp2.trans hpq).trans hqr).ne'
  have ho : Odd R := hqo.pow.mul (hpo.pow.mul hro)
  have hm : Odd A.card := h.middle.size.symm ▸ (hpo.mul hqo).mul hro
  have h2 : ¬ 2 ∣ A.card := fun hd => Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr hd)
  have hinj (x) (hx : x ∈ A) (y) (hy : y ∈ A) (h1 : x.val%p^a = y.val%p^a)
      (h2' : x.val%q^b = y.val%q^b) (h3 : x.val%r = y.val%r) : x = y := by
    have hh := mod_eq_of_three hp hq hr hpq hqr hN h1 h2' h3
    have he : R ∣ (x-y).val := (residue_dvd_iff hR x y).mpr hh
    let π := ZMod.castHom hR (ZMod R)
    rw [← ZMod.natCast_eq_zero_iff,← map_natCast π,natCast_zmod_val,map_sub,sub_eq_zero] at he
    exact spectral_inj Nat.prime_two hN h2 h.middle.pair hx hy he
  have hx (x : I) : x.val.val ∈ X :=
    mem_filter.mpr ⟨x.val.property,(mem_rowFibre _ _ _ _).mp (mem_filter.mp x.property).1⟩
  have choose_row (x : I) : ∃ u : A, u ∈ sliceRows A q r i.val t' ∧
      u.val.val%p^a = x.val.val.val%p^a ∧ u.val.val%q^b = x.val.val.val%q^b := by
    obtain ⟨u,hu,hu1,hu2,hu3⟩ := hline _ (hx x) t' ht'
    obtain ⟨huA,huq⟩ := mem_filter.mp hu
    exact ⟨⟨u,huA⟩,mem_filter.mpr ⟨(mem_rowFibre _ _ _ _).mpr huq,hu3⟩,hu1,hu2⟩
  choose φ hφ using choose_row
  refine ⟨φ,fun x => (hφ x).1,?_⟩
  obtain ⟨w,hw⟩ := exists_binary_root ho
  let g (x : I) := w^((x.val.val-(φ x).val)*(k : ZMod N)).val
  apply lift_diagonal_minor hN ho hw hm.pos (prefixSet B r k) (fun x : I => x.val) φ g
  · exact fun _ => pow_ne_zero _ (hw.ne_zero ho.pos.ne')
  intro x y
  let F := X.filter fun v =>
    v.val%p^a = y.val.val.val%p^a ∧ v.val%q^b = y.val.val.val%q^b
  have hFA : F ⊆ A := (filter_subset _ _).trans (filter_subset _ _)
  have hφ' : (φ y).val ∈ F := by
    have hq' := (mem_rowFibre _ _ _ _).mp (mem_filter.mp (hφ y).1).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(φ y).property,hq'⟩,(hφ y).2⟩
  have hu : prefixSet F r t' = {(φ y).val} := by
    ext v
    rw [mem_singleton]
    constructor
    · intro hv
      obtain ⟨hv,hvr⟩ := mem_filter.mp hv
      have he := (mem_filter.mp hv).2
      exact hinj _ (hFA hv) _ (φ y).property (he.1.trans (hφ y).2.1.symm)
        (he.2.trans (hφ y).2.2.symm) (hvr.trans (mem_filter.mp (hφ y).1).2.symm)
    · rintro rfl
      exact mem_filter.mpr ⟨hφ',(mem_filter.mp (hφ y).1).2⟩
  have hline' : ∀ v ∈ F, ∀ j < r, ∃ z ∈ F, z.val%p^a=v.val%p^a ∧
      z.val%q^b=v.val%q^b ∧ z.val%r=j := by
    intro v hv j hj
    obtain ⟨hv,hv1,hv2⟩ := mem_filter.mp hv
    obtain ⟨z,hz,hz1,hz2,hz3⟩ := hline _ hv j hj
    exact ⟨z,mem_filter.mpr ⟨hz,hz1.trans hv1,hz2.trans hv2⟩,hz1,hz2,hz3⟩
  have hxF : x.val.val ∈ F ↔ x = y := by
    constructor
    · intro h'
      obtain ⟨_,h1,h2'⟩ := mem_filter.mp h'
      have hr' := ((mem_filter.mp x.property).2).trans (mem_filter.mp y.property).2.symm
      exact Subtype.ext (Subtype.ext (hinj _ x.val.property _ y.val.property h1 h2' hr'))
    · rintro rfl
      exact mem_filter.mpr ⟨hx _,rfl,rfl⟩
  have he := line_projector_entry h.middle.pair hm hp hq hr hp2 hpq hqr hN ho hw F hFA
    (fun z hz v hv => hinj z (hFA hz) v (hFA hv)) hline' x.val (φ y).val hk ht' hu
  rw [he, if_congr hxF rfl rfl]
  by_cases hxy : x = y
  · subst y
    simp [g]
  simp [hxy]

end TriplePriority
