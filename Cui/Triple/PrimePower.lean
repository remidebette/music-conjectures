module

public import Cui.Triple.Fourier
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Pure differences, injectivity and the saturated projection case. -/

@[expose] public section

namespace TriplePriority
open AddChar ZMod Finset Polynomial Matrix
variable {N : ℕ} [NeZero N] {A B : Finset (ZMod N)}

/-- Row orthogonality follows from the column definition for a square matrix. -/
theorem SpectralPair.symm (hs : SpectralPair A B) : SpectralPair B A := by
  classical
  refine ⟨hs.1.symm, ?_⟩
  intro x hx y hy hxy
  have hpos : 0 < A.card := card_pos.mpr ⟨x, hx⟩
  have hn : (A.card : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  let L : Matrix A B ℂ := Matrix.of fun a b ↦ stdAddChar (a.val * b.val)
  let R : Matrix B A ℂ := Matrix.of fun b a ↦ stdAddChar (-(a.val * b.val))
  have hRL : R * L = (A.card : ℂ) • (1 : Matrix B B ℂ) := by
    ext u v
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [R, L, Matrix.of_apply, ← map_add_eq_mul, neg_add_eq_sub, ← mul_sub]
    rw [Finset.sum_coe_sort A (fun a ↦ stdAddChar (a * (v.val - u.val)))]
    by_cases he : u = v
    · simp [he]
    rw [ite_eq_right he, hs.2 v v.property u u.property (fun h ↦ he (Subtype.ext h.symm)), smul_zero]
  have heq : Fintype.card A = Fintype.card B := by simpa using hs.1
  have hLR : L * ((A.card : ℂ)⁻¹ • R) = 1 := by
    apply (Matrix.mul_eq_one_comm_of_card_eq _ _ _ heq).mpr
    rw [Matrix.smul_mul, hRL, inv_smul_smul₀ hn]
  rw [Matrix.mul_smul] at hLR
  have he := congrArg (fun M : Matrix A A ℂ ↦ M ⟨x,hx⟩ ⟨y,hy⟩) hLR
  have hne : (⟨x,hx⟩ : A) ≠ ⟨y,hy⟩ := fun h ↦ hxy (congrArg Subtype.val h)
  simp only [Matrix.smul_apply, Matrix.mul_apply, L, R, Matrix.of_apply,
    ← map_add_eq_mul, ← sub_eq_add_neg, ← sub_mul, Matrix.one_apply, ite_eq_right hne,
    smul_eq_mul] at he
  rw [Finset.sum_coe_sort B (fun b ↦ stdAddChar ((x - y) * b))] at he
  simpa only [mul_comm (x-y)] using (mul_eq_zero.mp he).resolve_left (inv_ne_zero hn)

theorem primitive_value (k : ZMod N) :
    IsPrimitiveRoot (stdAddChar k) (addOrderOf k) := by
  constructor
  · rw [← map_nsmul_eq_pow, addOrderOf_nsmul_eq_zero, map_zero_eq_one]
  intro i hi
  rw [← map_nsmul_eq_pow, ← (stdAddChar (N := N)).map_zero_eq_one,
    ZMod.injective_stdAddChar.eq_iff] at hi
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr hi

noncomputable def intMask (A : Finset (ZMod N)) : ℤ[X] :=
  ∑ a ∈ A, (X : ℤ[X]) ^ a.val

theorem cyclotomic_dvd_of_mask {k : ZMod N} (h : mask A k = 0) :
    cyclotomic (addOrderOf k) ℤ ∣ intMask A := by
  rw [cyclotomic_eq_minpoly (primitive_value k) (addOrderOf_pos k)]
  apply minpoly.isIntegrallyClosed_dvd ((primitive_value k).isIntegral (addOrderOf_pos k))
  simpa only [intMask, map_sum, map_pow, aeval_X, ← map_nsmul_eq_pow,
    nsmul_eq_mul, ZMod.natCast_zmod_val] using (show (∑ a ∈ A, stdAddChar (a * k)) = 0 from h)

theorem prime_dvd_card_of_zero {p a : ℕ} (hp : p.Prime) {k : ZMod N}
    (ho : addOrderOf k = p^(a+1)) (hz : mask A k = 0) : p ∣ A.card := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have hd := cyclotomic_dvd_of_mask hz
  rw [ho] at hd
  have he : eval (1 : ℤ) (cyclotomic (p^(a+1)) ℤ) ∣ eval (1 : ℤ) (intMask A) :=
    map_dvd (evalRingHom (1 : ℤ)) hd
  rw [eval_one_cyclotomic_prime_pow] at he
  simp [intMask, eval_finsetSum] at he
  exact_mod_cast he

/-- Projection along a prime-power kernel is injective on each side when
the prime misses the cardinality. This says nothing about preservation of
complex orthogonality in the smaller group. -/
theorem spectral_inj {M p a : ℕ} [NeZero M] (hp : p.Prime) (hn : N = p^a * M)
    (hm : ¬ p ∣ A.card) (hs : SpectralPair A B) :
    Set.InjOn (ZMod.castHom (show M ∣ N by rw [hn]; exact dvd_mul_left _ _) (ZMod M))
      (A : Set (ZMod N)) := by
  intro x hx y hy he
  by_contra hxy
  have hl : M ∣ N := hn ▸ dvd_mul_left M (p ^ a)
  let π := ZMod.castHom hl (ZMod M)
  have hπ : π (x - y) = 0 := (map_sub π x y).trans (sub_eq_zero.mpr he)
  have hdiv : M ∣ (x - y).val := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast π, ZMod.natCast_zmod_val, hπ]
  have hker : p^a • (x - y) = 0 := by
    rw [nsmul_eq_mul]
    conv_lhs => rhs; rw [← ZMod.natCast_zmod_val (x - y)]
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact hn.dvd.trans (Nat.mul_dvd_mul_left _ hdiv)
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hker)
  cases j with
  | zero =>
    have hz := addOrderOf_nsmul_eq_zero (x-y)
    rw [hj, pow_zero, one_smul] at hz
    exact hxy (sub_eq_zero.mp hz)
  | succ i =>
    exact hm (hs.1.symm ▸ prime_dvd_card_of_zero hp hj (A := B) (hs.symm.2 x hx y hy hxy))

/-- Includes the full extra binary power when the odd part has size m.
More generally the group left after projection can have size at most m. -/
theorem common_prime_power_kernel {M p a m : ℕ} [NeZero M] (hp : p.Prime)
    (hn : N = p^a * M) (hm : ¬ p ∣ m) (hsz : M ≤ m) : CommonAt N m := by
  have hl : M ∣ N := by rw [hn]; exact dvd_mul_left _ _
  let π := (ZMod.castHom hl (ZMod M)).toAddMonoidHom
  intro B hB
  refine ⟨π ⁻¹' {0}, ?_⟩
  intro A hA hs
  have hi : Set.InjOn π (A : Set (ZMod N)) :=
    spectral_inj hp hn (by rwa [hA]) hs
  apply lift_tiles π A {0} hi
  have hfi : Function.Injective (fun x : A ↦ π x) :=
    fun x y h ↦ Subtype.ext (hi x.property y.property h)
  have hcard : Fintype.card A = Fintype.card (ZMod M) := by
    apply le_antisymm (Fintype.card_le_of_injective _ hfi)
    rwa [Fintype.card_coe, ZMod.card, hA]
  have hb := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hfi, hcard⟩
  intro x
  obtain ⟨a, ha⟩ := hb.2 x
  refine ⟨(x,0), ⟨⟨a.val,a.property,ha⟩,rfl,add_zero _⟩, ?_⟩
  rintro ⟨b,c⟩ ⟨_,hc,hbc⟩
  change c = 0 at hc
  change b + c = x at hbc
  rw [hc, add_zero] at hbc
  exact Prod.ext hbc hc

theorem odd_triple_binary {p q r c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (h2 : 2 < p) (hpq : p < q) (hqr : q < r)
    (hN : N = 2^c * (p*q*r)) : CommonAt N (p*q*r) := by
  have hn : Odd (p*q*r) := ((hp.odd_of_ne_two (by omega)).mul
    (hq.odd_of_ne_two (by omega))).mul (hr.odd_of_ne_two (by omega))
  let _ : NeZero (p*q*r) := ⟨(Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos).ne'⟩
  exact common_prime_power_kernel Nat.prime_two hN
    (fun h ↦ Nat.not_even_iff_odd.mpr hn (even_iff_two_dvd.mpr h)) le_rfl

end TriplePriority
