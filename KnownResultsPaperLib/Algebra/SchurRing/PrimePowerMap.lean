module

public import PaperLib.Algebra.SchurRing.Defs
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.ZMod

/-!
# Schur's theorem on `p`-th powers

Let `D` be a union of basic sets of a Schur ring over a commutative group, in characteristic 0, and
`p` a prime, which may divide the order of the group. **The number of elements of `D` with a given
`p`-th power, modulo `p`, is constant on every basic set**
(`Algebra.SchurRing.card_pow_eq_modEq`). So the elements for which this number is not a multiple of
`p` form a union of basic sets (`Algebra.SchurRing.isASet_card_pow_ne_zero`).

It completes the multiplier theorem, in which `p` does not divide the order of the group.

**Sources.** H. Wielandt, *Finite Permutation Groups* (Academic Press, 1964), Theorem 23.9. The Lean
rests on PaperLib's Schur rings (`PaperLib/Algebra/SchurRing/Defs.lean`, release v4.36.0; PaperLib
is AI-written and agent-reviewed).
-/

@[expose] public section

open Finset

namespace Algebra.SchurRing

variable {F G : Type*} [Field F] [CharZero F] [CommGroup G] [DecidableEq G]

omit [DecidableEq G] in
/-- The formal sum of `D`, with integer coefficients, has the formal sum of `D` as its image. -/
theorem mapRingHom_simpleQuantity {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (D : Finset G) :
    MonoidAlgebra.mapRingHom G f (simpleQuantity R D) = simpleQuantity S D := by
  simp only [simpleQuantity_def, map_sum, MonoidAlgebra.mapRingHom_single, map_one]

/-- The coefficients of the `p`-th power of the formal sum of `D`, modulo `p`. -/
theorem coeff_simpleQuantity_pow_prime {p : ℕ} (hp : p.Prime) (D : Finset G) (h : G) :
    (((simpleQuantity ℤ D ^ p).coeff h : ℤ) : ZMod p) = #{y ∈ D | y ^ p = h} := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (MonoidAlgebra (ZMod p) G) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (MonoidAlgebra (ZMod p) G)).injective p
  have h1 : simpleQuantity (ZMod p) D ^ p = ∑ y ∈ D, MonoidAlgebra.single (y ^ p) 1 := by
    rw [simpleQuantity_def, sum_pow_char]
    exact sum_congr rfl fun y _ => by rw [MonoidAlgebra.single_pow, one_pow]
  have h2 := congrArg (fun a => a.coeff h) h1
  rw [← mapRingHom_simpleQuantity (Int.castRingHom (ZMod p)), ← map_pow, MonoidAlgebra.coeff_mapRingHom] at h2
  simpa [MonoidAlgebra.coeff_sum, Finsupp.single_apply, eq_comm] using h2

/-- **Schur's theorem on `p`-th powers**: modulo `p`, the number of elements of `D` with `p`-th
power `g` is the same for all `g` of one basic set. -/
theorem card_pow_eq_modEq (A : SchurRing F G) {p : ℕ} (hp : p.Prime) {D : Finset G}
    (hD : A.IsASet (D : Set G)) {g h : G} (hg : h ∈ A.basicSet g) :
    #{y ∈ D | y ^ p = g} ≡ #{y ∈ D | y ^ p = h} [MOD p] := by
  have hmem : simpleQuantity F D ^ p ∈ A :=
    A.mem_toSubalgebra.mp (A.toSubalgebra.pow_mem
      (A.mem_toSubalgebra.mpr ((A.isASet_finset_iff_simpleQuantity_mem D).mp hD)) p)
  have hc := A.mem_iff_coeff_eq_basicSet.mp hmem g h hg
  rw [← mapRingHom_simpleQuantity (Int.castRingHom F), ← map_pow, MonoidAlgebra.coeff_mapRingHom,
    MonoidAlgebra.coeff_mapRingHom] at hc
  have hc' : (simpleQuantity ℤ D ^ p).coeff g = (simpleQuantity ℤ D ^ p).coeff h :=
    (Int.cast_injective hc).symm
  rw [← ZMod.natCast_eq_natCast_iff, ← coeff_simpleQuantity_pow_prime hp,
    ← coeff_simpleQuantity_pow_prime hp, hc']

/-- The `g` that are the `p`-th power of a number of elements of `D` not divisible by `p` form a
union of basic sets. -/
theorem isASet_card_pow_ne_zero (A : SchurRing F G) {p : ℕ} (hp : p.Prime) {D : Finset G}
    (hD : A.IsASet (D : Set G)) : A.IsASet {g | ¬ p ∣ #{y ∈ D | y ^ p = g}} := by
  intro g hg h hh hdvd
  exact hg (((A.card_pow_eq_modEq hp hD (mem_coe.mp hh)).dvd_iff dvd_rfl).mpr hdvd)

end Algebra.SchurRing
