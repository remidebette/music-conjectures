module

public import Cui.Triple.RankReduction

/-!
# Branch endpoints lie in the reduced cross-block range

The fixed odd root is shared by all blocks. There is one column per
prefix and source row. For an endpoint and its witness, only columns
indexed by that witness are needed in the linear combination.
-/

@[expose] public section

namespace TriplePriority

open Finset ZMod Matrix

variable {N p s t c L : ℕ} {K : Type*} [Field K]

noncomputable def reducedCross (A B : Finset (ZMod N)) (p s t : ℕ) (w : K) :
    Matrix A (ZMod (p^(t+1)) × A) K :=
  Matrix.of fun x bz =>
    if x.val.val % p^(s+1) ≠ bz.2.val.val % p^(s+1) then
      ∑ y ∈ prefixSet B (p^(t+1)) bz.1.val, w ^ (y * (x.val - bz.2.val)).val
    else 0

/-- The odd phase paired with z only depends on the length-D residue
when multiplication by D kills z in the odd quotient. -/
theorem reduced_phase_prefix [NeZero N] {R D b : ℕ} (hRN : R ∣ N) {z y : ZMod N}
    (hz : R ∣ D*z.val) (hy : y.val % D = b)
    {w : K} (hw : IsPrimitiveRoot w R) :
    w ^ (y*z).val = w ^ ((b : ZMod N)*z).val := by
  let π := ZMod.castHom hRN (ZMod R)
  have hd : (D : ZMod R) * π z = 0 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ← map_natCast π z.val,
      ZMod.natCast_zmod_val] at hz
    exact hz
  have he : π (y*z) = π ((b : ZMod N)*z) := by
    rw [map_mul, map_mul, map_natCast]
    conv_lhs =>
      lhs
      rw [← ZMod.natCast_zmod_val y, map_natCast, ← Nat.mod_add_div y.val D, hy,
        Nat.cast_add, Nat.cast_mul]
    rw [add_mul, mul_comm (D : ZMod R), mul_assoc, hd, mul_zero, add_zero]
  have hm : (y*z).val % R = ((b : ZMod N)*z).val % R := by
    apply (ZMod.natCast_eq_natCast_iff _ _ R).mp
    rw [← map_natCast π, ← map_natCast π, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, he]
  exact (pow_eq_pow_mod _ hw.pow_eq_one).trans
    ((congrArg (fun i : ℕ => w ^ i) hm).trans (pow_eq_pow_mod _ hw.pow_eq_one).symm)

theorem sum_prefix_zmod {D : ℕ} [NeZero D] (B : Finset (ZMod N)) (f : ZMod N → K) :
    (∑ b : ZMod D, ∑ y ∈ prefixSet B D b.val, f y) = ∑ y ∈ B, f y := by
  let u : ZMod N → ZMod D := fun y => ↑y.val
  have hmem : ∀ y ∈ B, u y ∈ univ := fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to (g := u) hmem]
  refine sum_congr rfl fun b _ => sum_congr ?_ (fun _ _ => rfl)
  ext y
  rw [prefixSet, mem_filter, mem_filter, ← (ZMod.val_injective D).eq_iff]
  simp only [u, ZMod.val_natCast]

variable [NeZero N] [CharP K 2] {A B : Finset (ZMod N)}

/-- One comparison for the whole cross matrix, not a separate comparison
of the ranks of its individual column prefixes. -/
theorem reducedCross_rank_le [NeZero p] {R : ℕ} (hN : N = 2^c*R) (ho : Odd R)
    {w : K} (hw : IsPrimitiveRoot w R) (A B : Finset (ZMod N)) (s t : ℕ) :
    (reducedCross A B p s t w).rank ≤
      (Matrix.of fun (x : A) (bz : ZMod (p^(t+1)) × A) =>
        if x.val.val % p^(s+1) ≠ bz.2.val.val % p^(s+1) then
          mask (prefixSet B (p^(t+1)) bz.1.val) (x.val - bz.2.val)
        else 0).rank :=
  rank_reduced_masks_le hN ho hw (fun (_ : A) (bz : ZMod (p^(t+1)) × A) =>
      prefixSet B (p^(t+1)) bz.1.val)
    (fun x bz => x.val - bz.2.val)
    (fun x bz => x.val.val % p^(s+1) ≠ bz.2.val.val % p^(s+1))

/-- A branch in the odd projection produces an actual coordinate vector
in the range. The binary labels of the witness rows can be different. -/
theorem reducedCross_endpoint [NeZero p]
    (hs : SpectralPair A B) (hm : Odd A.card) (hp : p.Prime)
    (hN : N = 2^c*(p^(t+1+s)*L)) (ho : Odd (p^(t+1+s)*L))
    (hcop : ¬ p ∣ 2^c*L) {w : K} (hw : IsPrimitiveRoot w (p^(t+1+s)*L))
    (x x' : A)
    (hdiff : x.val.val % p^(s+1) ≠ x'.val.val % p^(s+1))
    (hsame : x.val.val % p^s = x'.val.val % p^s)
    (hL : x.val.val % L = x'.val.val % L) :
    Pi.single x (1 : K) ∈ (reducedCross A B p s t w).mulVecLin.range := by
  let D := p^(t+1)
  let R := p^(t+1+s)*L
  let z := x'.val - x.val
  have hRN : R ∣ N := (dvd_mul_left _ _).trans hN.symm.dvd
  have hcomp : p^s * L ∣ R := by
    unfold R
    rw [pow_add, mul_assoc]
    exact dvd_mul_left _ _
  have hsN : p^s ∣ N := (dvd_mul_right _ _).trans (hcomp.trans hRN)
  have hLN : L ∣ N := (dvd_mul_left _ _).trans hRN
  have hdz : R ∣ D * z.val := by
    have ha : p^s ∣ z.val := (residue_dvd_iff hsN _ _).mpr hsame.symm
    have hb : L ∣ z.val := (residue_dvd_iff hLN _ _).mpr hL.symm
    have hc : p.Coprime L :=
      hp.coprime_iff_not_dvd.mpr fun h => hcop (dvd_mul_of_dvd_right h _)
    unfold R D
    rw [pow_add, mul_assoc]
    exact Nat.mul_dvd_mul_left _ ((hc.pow_left s).mul_dvd_of_dvd_of_dvd ha hb)
  have hwN : w ^ N = 1 := (hw.pow_eq_one_iff_dvd _).mpr hRN
  let χ (b : ZMod D) := w ^ ((b.val : ZMod N) * z).val
  let v (bz : ZMod D × A) : K := if bz.2 = x' then χ bz.1 else 0
  refine ⟨v, ?_⟩
  funext y
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply]
  simp only [v, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  by_cases hy : y.val.val % p^(s+1) = x'.val.val % p^(s+1)
  · have hne : y ≠ x := fun he => hdiff (he ▸ hy)
    simp [reducedCross, hy, hne]
  have hgram := reduced_orthogonality hs hm hN ho hw y x
  simp only [← phase_add _ _ hwN, ← sub_eq_add_neg, ← sub_mul] at hgram
  rw [Finset.sum_coe_sort B (fun u => w ^ ((y.val - x.val)*u).val)] at hgram
  rw [← hgram, ← sum_prefix_zmod (D := p^(t+1)) B (fun u => w ^ ((y.val - x.val) * u).val)]

  refine sum_congr rfl fun b _ => ?_
  simp only [reducedCross, Matrix.of_apply, ite_eq_left hy, Finset.sum_mul]
  refine sum_congr rfl fun u hu => ?_
  have hu' : u.val % D = b.val := (mem_filter.mp hu).2
  change w ^ (u * (y.val - x'.val)).val * w ^ ((b.val : ZMod N)*z).val = _
  rw [← reduced_phase_prefix hRN hdz hu' hw, ← phase_add _ _ hwN, ← mul_add]
  unfold z
  rw [sub_add_sub_cancel, mul_comm]

omit [CharP K 2] in
/-- Restrict a family of preimages to the designated rows. This gives
a right inverse on those coordinates and hence a lower rank bound. -/
theorem card_le_rank_of_single_range {I J : Type*} [DecidableEq I] [Fintype J]
    (W : Matrix I J K) (E : Finset I)
    (hs : ∀ x ∈ E, Pi.single x (1 : K) ∈ W.mulVecLin.range) :
    E.card ≤ W.rank := by
  classical
  have hex (x : E) : ∃ v, W.mulVecLin v = Pi.single x.val (1 : K) := hs x.val x.property
  choose v hv using hex
  let C : Matrix J E K := Matrix.of fun j x => v x j
  have hid : (W*C).submatrix (fun x : E => x.val) id = 1 := by
    ext x y
    have h := congrFun (hv y) x.val
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply] at h
    rw [Matrix.one_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    simpa only [C, Matrix.of_apply, id_eq, Subtype.val_inj] using h
  calc
    E.card = Fintype.card E := (Fintype.card_coe E).symm
    _ = (1 : Matrix E E K).rank := Matrix.rank_one.symm
    _ = ((W*C).submatrix (fun x : E => x.val) id).rank := by rw [hid]
    _ ≤ (W*C).rank := Matrix.rank_submatrix_le _ _ _
    _ ≤ W.rank := Matrix.rank_mul_le_left _ _

/-- The same root and the same rectangular matrix account for all
endpoints at this level, with no loss from overlapping witnesses. -/
theorem endpoint_card_rank_le [NeZero p]
    (hs : SpectralPair A B) (hm : Odd A.card) (hp : p.Prime)
    (hN : N = 2^c*(p^(t+1+s)*L)) (ho : Odd (p^(t+1+s)*L))
    (hcop : ¬ p ∣ 2^c*L) {w : K} (hw : IsPrimitiveRoot w (p^(t+1+s)*L))
    (E : Finset A)
    (hE : ∀ x ∈ E, ∃ x' : A, x.val.val % p^(s+1) ≠ x'.val.val % p^(s+1) ∧
      x.val.val % p^s = x'.val.val % p^s ∧ x.val.val % L = x'.val.val % L) :
    E.card ≤ (reducedCross A B p s t w).rank := by
  apply card_le_rank_of_single_range
  intro x hx
  obtain ⟨y, hd, he, hL⟩ := hE x hx
  exact reducedCross_endpoint hs hm hp hN ho hcop hw x y hd he hL

end TriplePriority
