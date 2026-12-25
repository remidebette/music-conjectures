module

public import KnownResults.LinearAlgebra.Matrix.CompanionCokernel
public import MusicConjectures.Chords.SandpileGeneral
public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.LinearAlgebra.Matrix.CriticalGroup
import TauCeti.Algebra.Ring.Pi

/-!
# The note graph along a chain of one interval

The note graph joins each note of the note clock to the notes a major third, a minor third and a
fifth away. On `n` notes its Laplacian has size `n`, and its steps look unrelated from one tuning
to the next. Renamed along a chain of one well-chosen interval, the steps become small numbers
which are the same for a whole family of tunings:

| family | what closes | chain of | steps | some `n` |
| --- | --- | --- | --- | --- |
| meantone | four fifths make a major third | fifths | 1, 3, 4 | 12, 19, 31, 43, 50 |
| magic | five major thirds make a fifth | major thirds | 1, 4, 5 | 19, 22, 41 |
| hanson | six minor thirds make a fifth | minor thirds | 1, 5, 6 | 15, 19, 34, 53 |

(all up to octaves). Then one integer matrix `C`, of size 8, 10 or 12, serves the whole family: the
cokernel of the note graph's Laplacian on `n` notes is that of `Cⁿ - 1`. The tunings of a family
differ by the power only.

## Main results

* `Sandpile.nonempty_intCokernel_lapNote_equiv`: the statement for any shape that a chain brings to
  the offsets `0, t, t + s`; the matrix has size `2 (t + s)`.
* `Sandpile.nonempty_meantone`, `Sandpile.nonempty_magic`, `Sandpile.nonempty_hanson`.
* `Sandpile.nonempty_twelve`: the sandpile group of the note graph on twelve notes is
  `Z/2 × Z/2 × Z/8 × Z/736 × Z/2208`, read off the `8 × 8` matrix of meantone.

## Sources

The passage from the Laplacian of a circulant graph to `Cⁿ - 1` is Theorem 11.1 p. 537 of
A. D. Mednykh, I. A. Mednykh, "Cyclic coverings of graphs. Counting rooted spanning forests and
trees, Kirchhoff index, and Jacobians", Russian Math. Surveys 78(3) (2023); for graphs it is in
`KnownResults/Combinatorics/Graph/CirculantCokernel.lean`. The reading by families of tunings is
ours.
-/

@[expose] public section

open Polynomial
open scoped Matrix

namespace Sandpile

variable {n : ℕ} [NeZero n]

/-! ### The matrix of a chain -/

/-- The recurrence polynomial of the offsets `0, t, t + s`, whose steps are `t`, `s` and `t + s`. -/
noncomputable def chainPoly (t s : ℕ) : ℤ[X] :=
  (1 + X ^ t + X ^ (t + s)) * (1 + X ^ s + X ^ (t + s)) - 9 * X ^ (t + s)

/-- The matrix of the chain, a companion matrix: it does not depend on the number of notes. -/
noncomputable def chainMatrix (t s : ℕ) : Matrix (Fin (2 * (t + s))) (Fin (2 * (t + s))) ℤ :=
  PaperLib.Matrix.companion (2 * (t + s)) (chainPoly t s)

theorem noteSymbol_eq (t s : ℕ) : noteSymbol t (t + s) = X ^ t * chainPoly t s := by
  rw [noteSymbol, chainPoly]
  ring

theorem chainPoly_monic {t s : ℕ} (ht : 0 < t) (hs : 0 < s) :
    (chainPoly t s).Monic ∧ (chainPoly t s).natDegree = 2 * (t + s) := by
  have hcoeff (m : ℕ) (hm : 2 * (t + s) ≤ m) :
      (chainPoly t s).coeff m = if m = 2 * (t + s) then 1 else 0 := by
    have h : chainPoly t s = 1 + X ^ s + X ^ (t + s) + X ^ t + X ^ (t + s) + X ^ (t + (t + s)) +
        X ^ (t + s) + X ^ (t + s + s) + X ^ (2 * (t + s)) - C 9 * X ^ (t + s) := by
      rw [chainPoly, show (C 9 : ℤ[X]) = 9 from rfl]
      ring
    rw [h]
    simp only [coeff_sub, coeff_add, coeff_one, coeff_X_pow, coeff_C_mul]
    split_ifs <;> omega
  have h1 := hcoeff _ le_rfl
  rw [ite_eq_left rfl] at h1
  have hdeg : (chainPoly t s).natDegree ≤ 2 * (t + s) :=
    natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
      rw [hcoeff m hm.le, ite_eq_right (by omega)]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hdeg h1,
    natDegree_eq_of_le_of_coeff_ne_zero hdeg (by rw [h1]; exact one_ne_zero)⟩

/-- The cokernel of `q` in the companion matrix of `g`, for PaperLib's companion matrix, whose size
is given apart from `g`. -/
private theorem nonempty_intCokernel_aeval_companion {g : ℤ[X]} (hg : g.Monic) (q : ℤ[X]) {d : ℕ}
    (hd : g.natDegree = d) :
    Nonempty (Matrix.intCokernel (aeval (PaperLib.Matrix.companion d g) q) ≃+
      ℤ[X] ⧸ Ideal.span {g, q}) := by
  subst hd
  have h : PaperLib.Matrix.companion g.natDegree g = g.companion := by
    ext i j
    rw [PaperLib.Matrix.companion_apply, companion_apply]
    split_ifs <;> first | rfl | omega
  rw [h]
  exact ⟨(cokernelAevalCompanionMatrixEquiv hg q).toAddEquiv⟩

/-- The note graph of the offsets `0, t, t + s`, from the matrix of the chain. -/
theorem nonempty_intCokernel_lapNote_offsets {t s : ℕ} (ht : 0 < t) (hs : 0 < s) :
    Nonempty (Matrix.intCokernel (lapNote ![0, (t : ZMod n), ((t + s : ℕ) : ZMod n)]) ≃+
      Matrix.intCokernel (chainMatrix t s ^ n - 1)) := by
  obtain ⟨hg, hd⟩ := chainPoly_monic ht hs
  have hspan : Ideal.span {X ^ n - 1, noteSymbol t (t + s)} =
      Ideal.span {chainPoly t s, X ^ n - 1} := by
    have hu : Ideal.Quotient.mk (cycIdeal n) (X ^ (-(t : ZMod n)).val) *
        Ideal.Quotient.mk _ (X ^ t) = 1 := mk_X_pow_neg_mul t
    rw [Ideal.span_pair_comm (x := chainPoly t s)]
    refine span_pair_eq_of_mk (u := X ^ (-(t : ZMod n)).val) (v := X ^ t) ?_ ?_
    · rw [noteSymbol_eq, ← mul_assoc, map_mul, map_mul, hu, one_mul]
    · rw [noteSymbol_eq]
  have hC : chainMatrix t s ^ n - 1 = aeval (chainMatrix t s) (X ^ n - 1 : ℤ[X]) := by simp
  obtain ⟨e⟩ := nonempty_intCokernel_aeval_companion hg (X ^ n - 1) hd
  rw [hC]
  refine ⟨(intCokernelEquivOfIsCircSymbol (isCircSymbol_lapNote _)).trans
    ((Ideal.quotEquivOfEq ((span_lapNote_eq t (t + s)).trans hspan)).toAddEquiv.trans
      e.symm)⟩

/-! ### Renaming the notes along a chain -/

omit [NeZero n] in
/-- Multiplying the names of the notes by a unit multiplies the offsets of the shape. -/
theorem lapNote_submatrix_unit (u : (ZMod n)ˣ) (c : Fin 3 → ZMod n) :
    (lapNote fun i => u * c i).submatrix u.mulLeft u.mulLeft = lapNote c := by
  ext a b
  have h (s : ZMod n) : shift (u * s) (u * a) (u * b) = shift s a b := by
    rw [shift_apply, shift_apply, ← mul_add]
    exact if_congr u.mulLeft.injective.eq_iff rfl rfl
  simp only [lapNote, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.sum_apply, Units.mulLeft_apply, ← mul_sub, h, Matrix.one_apply, Units.mul_right_inj]

/-- **The note graph along a chain**: if the unit `u`, a translation `a` and a permutation `σ` of
the three offsets bring the shape `c` to `0, t, t + s`, then the cokernel of the note graph's
Laplacian on `n` notes is that of `Cⁿ - 1`, for `C = chainMatrix t s` of size `2 (t + s)`. -/
theorem nonempty_intCokernel_lapNote_equiv {t s : ℕ} (ht : 0 < t) (hs : 0 < s) (u : (ZMod n)ˣ)
    (a : ZMod n) (σ : Equiv.Perm (Fin 3)) {c : Fin 3 → ZMod n}
    (hc : ∀ i, c i = u * ![0, (t : ZMod n), ((t + s : ℕ) : ZMod n)] (σ i) + a) :
    Nonempty (Matrix.intCokernel (lapNote c) ≃+
      Matrix.intCokernel (chainMatrix t s ^ n - 1)) := by
  obtain ⟨e⟩ := nonempty_intCokernel_lapNote_offsets (n := n) ht hs
  have h1 : lapNote c =
      lapNote fun i => u * ![0, (t : ZMod n), ((t + s : ℕ) : ZMod n)] i := by
    rw [← lapNote_comp_perm (fun i => u * ![0, (t : ZMod n), ((t + s : ℕ) : ZMod n)] i) σ]
    simp only [lapNote, hc, add_sub_add_right_eq_sub, Function.comp_apply]
  rw [h1]
  rw [← lapNote_submatrix_unit u] at e
  exact ⟨(Matrix.intCokernelEquivSubmatrix u.mulLeft _).symm.trans e⟩

/-! ### Three families of tunings -/

/-- **Meantone**: when four fifths make a major third and the fifths reach every note, the note
graph on `n` notes comes from one `8 × 8` matrix, whatever `n`. The offsets are those of the
triads, `0`, the third and the third less the fifth. -/
theorem nonempty_meantone (f : (ZMod n)ˣ) {t : ZMod n} (ht : t = 4 * f) :
    Nonempty (Matrix.intCokernel (lapNote ![0, t, t - f]) ≃+
      Matrix.intCokernel (chainMatrix 3 1 ^ n - 1)) := by
  refine nonempty_intCokernel_lapNote_equiv (by simp) (by simp) f 0 (Equiv.swap 1 2) fun i => ?_
  subst ht
  fin_cases i <;> simp [Equiv.swap_apply_def] <;> ring

/-- **Magic**: when five major thirds make a fifth and the thirds reach every note, the note graph
comes from one `10 × 10` matrix. -/
theorem nonempty_magic (t : (ZMod n)ˣ) {f : ZMod n} (hf : f = 5 * t) :
    Nonempty (Matrix.intCokernel (lapNote ![0, (t : ZMod n), t - f]) ≃+
      Matrix.intCokernel (chainMatrix 4 1 ^ n - 1)) := by
  refine nonempty_intCokernel_lapNote_equiv (by simp) (by simp) t (-4 * t) (finRotate 3)
    fun i => ?_
  subst hf
  fin_cases i <;> simp <;> ring

/-- **Hanson**: when six minor thirds make a fifth and the minor thirds reach every note, the note
graph comes from one `12 × 12` matrix. -/
theorem nonempty_hanson (m : (ZMod n)ˣ) {f : ZMod n} (hf : f = 6 * m) :
    Nonempty (Matrix.intCokernel (lapNote ![0, f - m, f - m - f]) ≃+
      Matrix.intCokernel (chainMatrix 1 5 ^ n - 1)) := by
  refine nonempty_intCokernel_lapNote_equiv (by simp) (by simp) m (-m) (finRotate 3)
    fun i => ?_
  subst hf
  fin_cases i <;> simp
  ring

/-! ### Twelve notes -/

/-- The matrix of meantone, with its entries. -/
def meantoneMatrix : Matrix (Fin 8) (Fin 8) ℤ := !![
    0, 0, 0, 0, 0, 0, 0, -1;
    1, 0, 0, 0, 0, 0, 0, -1;
    0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, -1;
    0, 0, 0, 1, 0, 0, 0, 6;
    0, 0, 0, 0, 1, 0, 0, -1;
    0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, -1]

theorem chainMatrix_three_one : chainMatrix 3 1 = meantoneMatrix := by
  have h : chainPoly 3 1 = X ^ 8 + X ^ 7 + X ^ 5 - C 6 * X ^ 4 + X ^ 3 + X ^ 1 + 1 := by
    rw [chainPoly, show (C 6 : ℤ[X]) = 6 from rfl]
    ring
  refine Matrix.ext fun (i : Fin 8) (j : Fin 8) => ?_
  change PaperLib.Matrix.companion 8 (chainPoly 3 1) i j = _
  rw [PaperLib.Matrix.companion_apply, h]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_one]
  fin_cases i <;> fin_cases j <;> simp [meantoneMatrix]

/-- Row operations for the twelve-note group. -/
def left12 : Matrix (Fin 8) (Fin 8) ℤ := !![
    0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, -254, 0, 1, 0, 22, 0;
    0, 0, 977343, 0, -3853, 1, -84649, -17;
    1, 0, 3739302893, 0, -14741533, 3825, -323866086, -65042;
    -11037, 139, -41291259528115, 0, 162783407062, -42237618, 3576291889597, 718226373;
    -505842, 6376, -1892445220245379, 0, 7460626877222, -1935818359, 163907242598446, 32917476536;
    -758928, 9601, -2839319706707497, 0, 11193510221743, -2904394351, 245917323789960, 49387553641;
    1, 1, 1, 1, 1, 1, 1, 1]

/-- The inverse of `left12`. -/
def left12Inv : Matrix (Fin 8) (Fin 8) ℤ := !![
    -10, -25573, 3284098, 11529991, -11979688, 328575, -44768, 0;
    -7, -23242, 2975673, 10437087, -10844009, 297426, -40524, 0;
    1, 0, 0, 0, 0, 0, 0, 0;
    -9, -17445, 2241454, 7860650, -8166963, 224001, -30520, 1;
    56, 126721, -16237232, -56961762, 59182838, -1623248, 221166, 0;
    -23, -14008, 1811812, 6351648, -6599430, 181007, -24662, 0;
    9, -5760, 738056, 2589171, -2690129, 73784, -10053, 0;
    -17, -40693, 5186139, 18193215, -18902619, 518455, -70639, 0]

/-- Column operations for the twelve-note group. -/
def right12 : Matrix (Fin 8) (Fin 8) ℤ := !![
    1, 4067, -1056212, -3723987, 15477955, -39056183, 15964004, -1;
    0, 1, -1, 4277, -17462, 44122, -18129, -2;
    0, -580, 144520, 508121, -2111086, 5327045, -2177483, -2;
    0, 0, 1, 4277, -18604, 46888, -19076, -3;
    0, 0, 1938, 10278, -43333, 109297, -44600, 3;
    0, 0, 0, 0, -470, 1146, -405, 2;
    0, 0, 0, -6, -202, 493, -175, 2;
    0, 0, 0, 0, 0, 0, 0, 1]

/-- The inverse of `right12`. -/
def right12Inv : Matrix (Fin 8) (Fin 8) ℤ := !![
    1, -7, 7, -9, 23, -73, 137, -223;
    0, 1161, 2, -1055, -148, 6979, -8590, 2827;
    0, -2233580, -3851, 2029453, 284976, -13426740, 16526363, -5440677;
    0, -8545650980, -14733881, 7764663468, 1090314844, -51370550340, 63229671701, -20815966572;
    0, 23591341925640, 40674727458, -21435327892494, -3009950950677, 141814850713759,
      -174553443434391, 57465087922009;
    0, 11752493083800, 20262919110, -10678432095960, -1499466534880, 70647869775571,
      -86957246568775, 28627368908988;
    0, 5877595972800, 10133786160, -5340442154316, -749905437418, 35332046734167,
      -43488607786796, 14316971472484;
    0, 0, 0, 0, 0, 0, 0, 1]

/-- The invariant factors on twelve notes; the last one is the free part. -/
def factors12 : Fin 8 → ℤ := ![1, 1, 2, 2, 8, 736, 2208, 0]

theorem certificate12 :
    left12 * (meantoneMatrix ^ 12 - 1) * right12 = Matrix.diagonal factors12 := by
  decide +kernel

/-- A product of cyclic groups does not see its trivial factors: `e` lists the positions of the
others. -/
private theorem nonempty_pi_zmod {ι κ : Type*} (d : ι → ℤ) (m : κ → ℕ) (e : κ → ι)
    (he : Function.Injective e) (hm : ∀ j, (d (e j)).natAbs = m j) (h0 : ∀ j, d (e j) ≠ 0)
    (hm1 : ∀ j, m j ≠ 1) (h1 : ∀ i, d i ≠ 0 → (∃ j, e j = i) ∨ (d i).natAbs = 1) :
    Nonempty ((∀ i : {i : ι // d i ≠ 0}, ZMod (d i.val).natAbs) ≃+ ∀ j, ZMod (m j)) := by
  let A (i : {i : ι // d i ≠ 0}) : Type := ZMod (d i.val).natAbs
  let ε : κ ≃ {i // Nontrivial (A i)} := Equiv.ofBijective
    (fun j => ⟨⟨e j, h0 j⟩, ZMod.nontrivial_iff.2 (hm j ▸ hm1 j)⟩)
    ⟨fun i j h => he (congrArg (·.1.1) h), fun ⟨⟨i, hi⟩, h⟩ => by
      obtain ⟨j, rfl⟩ := (h1 i hi).resolve_right (ZMod.nontrivial_iff.1 h)
      exact ⟨j, rfl⟩⟩
  exact ⟨((RingEquiv.piNontrivial A).trans ((RingEquiv.piCongrLeft (fun i => A i.1) ε).symm.trans
    (RingEquiv.piCongrRight fun j => ZMod.ringEquivCongr (hm j)))).toAddEquiv⟩

/-- **The sandpile group of the note graph on twelve notes** is
`Z/2 × Z/2 × Z/8 × Z/736 × Z/2208`. -/
theorem nonempty_twelve :
    Nonempty (Matrix.intCriticalGroup (lapNote ![(0 : ZMod 12), 4, 4 - 7]) ≃+
      (∀ j : Fin 5, ZMod (![2, 2, 8, 736, 2208] j))) := by
  obtain ⟨e⟩ := nonempty_meantone (n := 12) ⟨7, 7, by decide, by decide⟩ (t := 4) (by decide)
  obtain ⟨e'⟩ := nonempty_pi_zmod factors12 ![2, 2, 8, 736, 2208] ![2, 3, 4, 5, 6]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hU : IsUnit left12.det :=
    Matrix.isUnit_det_of_right_inverse (B := left12Inv) (by decide +kernel)
  have hV : IsUnit right12.det :=
    Matrix.isUnit_det_of_right_inverse (B := right12Inv) (by decide +kernel)
  rw [chainMatrix_three_one] at e
  exact ⟨e.toIntLinearEquiv.mapTorsion.toAddEquiv.trans
    ((Matrix.intCriticalGroupEquivOfIsUnitDet hU hV certificate12).toAddEquiv.trans
      ((Matrix.intCriticalGroupDiagonalAddEquivZMod factors12).trans e'))⟩

end Sandpile
