module

public import Cui.Triple.PrimePower
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Reduction of the actual complex Gram identities at 2. -/

@[expose] public section

namespace TriplePriority
open AddChar ZMod Finset Polynomial Matrix
variable {N M c : ℕ} [NeZero N] {K : Type*} [Field K] [CharP K 2]
variable {A B : Finset (ZMod N)}

/-- A vanishing sum of phases: the cyclotomic polynomial divides its mask. -/
private theorem cyclotomic_dvd_mask {I : Type*} (s : Finset I) (f : I → ZMod N)
    (hz : (∑ i ∈ s, stdAddChar (f i)) = 0) :
    cyclotomic N ℤ ∣ ∑ i ∈ s, (X : ℤ[X]) ^ (f i).val := by
  have hprim : IsPrimitiveRoot (stdAddChar (1 : ZMod N)) N := by
    simpa only [ZMod.addOrderOf_one] using primitive_value (1 : ZMod N)
  rw [cyclotomic_eq_minpoly hprim (NeZero.pos N)]
  apply minpoly.isIntegrallyClosed_dvd (hprim.isIntegral (NeZero.pos N))
  simpa only [map_sum, map_pow, aeval_X, ← map_nsmul_eq_pow, nsmul_eq_mul,
    mul_one, ZMod.natCast_zmod_val] using hz

omit [NeZero N] in
private theorem isRoot_cyclotomic_of_odd (hN : N = 2^c * M) (ho : Odd M) {w : K}
    (hw : IsPrimitiveRoot w M) : (cyclotomic N K).IsRoot w := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : NeZero (M : K) := ⟨fun h ↦ Nat.not_even_iff_odd.mpr ho
    (even_iff_two_dvd.mpr ((CharP.cast_eq_zero_iff K 2 M).mp h))⟩
  rw [hN]
  exact isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mpr hw

omit [NeZero N] [CharP K 2] in
private theorem eval_eq_zero_of_dvd {P : ℤ[X]} (hd : cyclotomic N ℤ ∣ P) {w : K}
    (hr : (cyclotomic N K).IsRoot w) : aeval w P = 0 := by
  have hd' := map_dvd (mapRingHom (algebraMap ℤ K)) hd
  rw [coe_mapRingHom, map_cyclotomic] at hd'
  have hz' := hr.dvd hd'
  rwa [Polynomial.IsRoot.def, eval_map_algebraMap] at hz'

/-- The argument works for any finite list of phases, including sums
over a restricted rectangle once the complex vanishing is known. -/
theorem reduce_sum {I : Type*} (s : Finset I) (f : I → ZMod N)
    (hN : N = 2^c * M) (ho : Odd M)
    (hz : (∑ i ∈ s, stdAddChar (f i)) = 0) {w : K} (hw : IsPrimitiveRoot w M) :
    (∑ i ∈ s, w ^ (f i).val) = 0 := by
  simpa only [map_sum, map_pow, aeval_X] using
    eval_eq_zero_of_dvd (cyclotomic_dvd_mask s f hz) (isRoot_cyclotomic_of_odd hN ho hw)

omit [CharP K 2] in
theorem phase_add (x y : ZMod N) {w : K} (hn : w^N = 1) :
    w ^ (x+y).val = w ^ x.val * w ^ y.val := by
  rw [ZMod.val_add, ← pow_add]
  have e (d : ℕ) : w ^ (d % N) = w ^ d := by
    calc
      _ = w ^ (d % N + N * (d / N)) := by rw [pow_add, pow_mul, hn, one_pow, mul_one]
      _ = w ^ d := by rw [Nat.mod_add_div]
  exact e _

theorem reduced_orthogonality (hs : SpectralPair A B) (hm : Odd A.card)
    (hN : N = 2^c * M) (ho : Odd M) {w : K} (hw : IsPrimitiveRoot w M)
    (x y : A) :
    ∑ i : B, w ^ (x.val * i.val).val * w ^ (-(y.val * i.val)).val =
      if x = y then 1 else 0 := by
  have hn : w ^ N = 1 := (hw.pow_eq_one_iff_dvd N).mpr (by rw [hN]; exact dvd_mul_left _ _)
  simp only [← phase_add _ _ hn, ← sub_eq_add_neg, ← sub_mul]
  rw [Finset.sum_coe_sort B (fun i ↦ w ^ ((x.val - y.val) * i).val)]
  by_cases he : x = y
  · have hm' : (B.card : K) = 1 := by
      rw [CharP.cast_eq_mod K 2, ← hs.1, Nat.odd_iff.mp hm, Nat.cast_one]
    simp [he, hm']
  rw [ite_eq_right he]
  apply reduce_sum B (fun i ↦ (x.val-y.val)*i) hN ho _ hw
  simpa only [mul_comm (x.val-y.val)] using
    hs.symm.2 x x.property y y.property (fun h ↦ he (Subtype.ext h))

/-- Both matrix products, for every primitive substitution at the odd
conductor. The transpose uses the inverse phase in its exponent. -/
theorem reduced_gram (hs : SpectralPair A B) (hm : Odd A.card)
    (hN : N = 2^c * M) (ho : Odd M) {w : K} (hw : IsPrimitiveRoot w M) :
    let U : Matrix A B K := Matrix.of fun x y ↦ w ^ (x.val * y.val).val
    let V : Matrix B A K := Matrix.of fun y x ↦ w ^ (-(x.val * y.val)).val
    U * V = 1 ∧ V * U = 1 := by
  intro U V
  have he : U * V = 1 := by
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact reduced_orthogonality hs hm hN ho hw x y
  exact ⟨he, (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (by simpa using hs.1)).mp he⟩

theorem exists_binary_root (ho : Odd M) :
    ∃ w : AlgebraicClosure (ZMod 2), IsPrimitiveRoot w M := by
  let _ : NeZero (M : AlgebraicClosure (ZMod 2)) := ⟨fun h ↦ Nat.not_even_iff_odd.mpr ho
    (even_iff_two_dvd.mpr ((CharP.cast_eq_zero_iff _ 2 M).mp h))⟩
  exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot _ M

end TriplePriority
