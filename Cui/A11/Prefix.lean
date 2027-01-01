module

public import Cui.A11.PrefixBase
public import Cui.Triple.Reduction

/-!
# Primitive substitutions from a genuine complex spectral pair

Passing to a field of characteristic two only uses the cyclotomic
reduction theorem. It never assumes complex orthogonality after dropping
the binary axis. We keep the original indices even after reduction.
-/

@[expose] public section

namespace A11.Prefix
open TriplePriority ZMod Finset Polynomial AddChar Matrix

variable {N M p r q s : ℕ} {K I J : Type*} [Field K]

/-- Full conductor, or reduction modulo two to the odd conductor. -/
inductive Conductor (K : Type*) [Field K] (N M : ℕ) : Prop where
  | full (h : N = M)
  | binary [CharP K 2] (c : ℕ) (h : N = 2 ^ c * M) (ho : Odd M)

theorem Conductor.dvd (hc : Conductor K N M) : M ∣ N := by
  cases hc with
  | full h => rw [h]
  | binary c h _ => rw [h]; exact dvd_mul_left _ _

theorem primitive_product {a b : K} (ha : IsPrimitiveRoot a (p ^ r))
    (hb : IsPrimitiveRoot b (q ^ s)) (co : p.Coprime q) :
    IsPrimitiveRoot (a * b) (p ^ r * q ^ s) := by
  have ha' := IsPrimitiveRoot.iff_orderOf.mp ha
  have hb' := IsPrimitiveRoot.iff_orderOf.mp hb
  apply IsPrimitiveRoot.iff_orderOf.mpr
  rw [(Commute.all a b).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha', hb']; exact co.pow r s),
    ha', hb']

/-- Primitive specialization of any original zero sum. The full-conductor
case also holds in other characteristics whenever the root exists. -/
theorem Conductor.specialize [NeZero N] (hc : Conductor K N M)
    (S : Finset I) (f : I → ZMod N)
    (hz : (∑ i ∈ S, stdAddChar (f i)) = 0) {w : K} (hw : IsPrimitiveRoot w M) :
    (∑ i ∈ S, w ^ (f i).val) = 0 := by
  cases hc with
  | binary c h ho => exact reduce_sum S f h ho hz hw
  | full h =>
    subst M
    let P : ℤ[X] := ∑ i ∈ S, (X : ℤ[X]) ^ (f i).val
    have hp : IsPrimitiveRoot (stdAddChar (1 : ZMod N)) N := by
      simpa only [ZMod.addOrderOf_one] using primitive_value (1 : ZMod N)
    have hd : cyclotomic N ℤ ∣ P := by
      rw [cyclotomic_eq_minpoly hp (NeZero.pos N)]
      apply minpoly.isIntegrallyClosed_dvd (hp.isIntegral (NeZero.pos N))
      simpa only [P, map_sum, map_pow, aeval_X, ← map_nsmul_eq_pow, nsmul_eq_mul,
        mul_one, ZMod.natCast_zmod_val] using hz
    have hd' : (cyclotomic N ℤ).map (algebraMap ℤ K) ∣ P.map (algebraMap ℤ K) :=
      Polynomial.map_dvd (algebraMap ℤ K) hd
    rw [map_cyclotomic] at hd'
    have hz' := (hw.isRoot_cyclotomic (NeZero.pos N)).dvd hd'
    rw [Polynomial.IsRoot.def, eval_map_algebraMap] at hz'
    simpa only [P, map_sum, map_pow, aeval_X] using hz'

/-- The label always uses the original representative. -/
def label (A : Finset (ZMod N)) (x : A) : ℕ := x.val.val

theorem pow_mod {w : K} (h : w ^ N = 1) (n : ℕ) : w ^ (n % N) = w ^ n := by
  calc
    _ = w ^ (n % N + N * (n / N)) := by rw [pow_add, pow_mul, h, one_pow, mul_one]
    _ = w ^ n := by rw [Nat.mod_add_div]

theorem wave_pair [NeZero N] {a b : K} (h : (a * b) ^ N = 1) (x z y : ZMod N) :
    wave a b x.val y.val * wave a⁻¹ b⁻¹ y.val z.val =
      (a * b) ^ (y * (x - z)).val := by
  have neg (u : ZMod N) : (a * b) ^ (-u).val = ((a * b) ^ u.val)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← phase_add _ _ h, neg_add_cancel, ZMod.val_zero, pow_zero]
  rw [mul_sub, sub_eq_add_neg, phase_add _ _ h, neg, ZMod.val_mul, ZMod.val_mul, pow_mod h,
    pow_mod h, Nat.mul_comm y.val x.val]
  simp only [wave, mul_pow, inv_pow, mul_inv]

theorem rows_of_spectral [NeZero N] {A B : Finset (ZMod N)}
    (hs : SpectralPair A B) (co : p.Coprime q) (hc : Conductor K N (p ^ r * q ^ s)) :
    Rows K (label A) (label B) p r q s := by
  intro a b ha hb x z hx
  have hw := primitive_product ha hb co
  have h : (a * b) ^ N = 1 := (hw.pow_eq_one_iff_dvd N).mpr hc.dvd
  simp only [matrix_apply, label, wave_pair h]
  rw [sum_coe_sort B (fun y => (a * b) ^ (y * (x.val - z.val)).val)]
  exact hc.specialize B (fun y => y * (x.val - z.val))
    (hs.symm.2 x x.property z z.property fun he => hx (Subtype.ext he)) hw

variable {X : I → ℕ} {Y : J → ℕ} {a b : K}

theorem Rows.gram [Fintype I] [Fintype J] [DecidableEq I]
    (h : Rows K X Y p r q s) (hp : p.Prime) (hq : q.Prime)
    (ha : IsPrimitiveRoot a (p ^ r)) (hb : IsPrimitiveRoot b (q ^ s)) :
    matrix X Y a b * matrix Y X a⁻¹ b⁻¹ = (Fintype.card J : K) • (1 : Matrix I I K) := by
  ext x z
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases he : x = z
  · subst z
    have hunit (j : J) : matrix X Y a b x j * matrix Y X a⁻¹ b⁻¹ j x = 1 := by
      rw [matrix_apply, matrix_apply, wave, wave, Nat.mul_comm (Y j), mul_mul_mul_comm]
      rw [inv_pow, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (ha.ne_zero (pow_pos hp.pos r).ne')),
        mul_inv_cancel₀ (pow_ne_zero _ (hb.ne_zero (pow_pos hq.pos s).ne')), one_mul]
    simp [hunit]
  rw [ite_eq_right he, mul_zero, h a b ha hb x z he]

theorem Rows.swap {X : I → ℕ} {Y : J → ℕ} [Fintype J] (h : Rows K X Y p r q s) :
    Rows K X Y q s p r := by
  intro a b ha hb x z hx
  exact Eq.trans (sum_congr rfl fun i _ => by
    simp only [matrix_apply, wave, mul_comm (a ^ _), mul_comm (a⁻¹ ^ _)]) (h b a hb ha x z hx)

end A11.Prefix
