module

public import KnownResults.Combinatorics.Additive.SidonNoteClock
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Sidon sets from a subgroup or a quotient

A Sidon set in the sense of Babai and Sós that is found in a subgroup, or in a quotient, gives one
with as many elements in the whole group. So a bound `c √|K|` for a subgroup or a quotient `K`
becomes a bound `c √(|K| / |G|) √|G|` for `G`. Since every note clock has large Sidon sets, so has
every finite abelian group with an element of large order.

* `Finset.exists_isBabaiSosSidon_of_addSubgroup`, `Finset.exists_isBabaiSosSidon_of_quotient`: the
  two forms of the principle;
* `Finset.exists_isBabaiSosSidon_exponent_le`: a finite abelian group of exponent `e` has a Sidon
  set `S` with `e ≤ 8 |S| ^ 2`;
* `Finset.exists_isBabaiSosSidon_sqrt_le_of_exponent`: so one with at least `0.01 √|G|` elements
  when `|G|` is at most `1250` times the exponent. This covers a cyclic subgroup of index at most `1250`,
  and a cyclic quotient by a subgroup of order at most `1250`.

## Sources

* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114, [doi:10.1016/S0195-6698(85)80001-9](https://doi.org/10.1016/S0195-6698(85)80001-9),
  Corollary 5.7 p. 107. The constants are written here.
* B. Green, *100 open problems*, problem 31, for the question with `0.01 √n` in every finite abelian
  group.
-/

@[expose] public section

namespace Finset

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- **From a subgroup.** If a subgroup `K` has a Sidon set in the sense of Babai and Sós with at
least `c √|K|` elements, then `G` has one with at least `c / √[G : K] * √|G|` elements. -/
theorem exists_isBabaiSosSidon_of_addSubgroup (K : AddSubgroup G) {c : ℝ} {S : Finset K}
    (hS : S.IsBabaiSosSidon) (hc : c * √(Nat.card K : ℝ) ≤ #S) :
    ∃ T : Finset G, T.IsBabaiSosSidon ∧ #T = #S ∧
      c / √(K.index : ℝ) * √(Nat.card G : ℝ) ≤ #T := by
  classical
  refine ⟨S.image K.subtype, hS.image_of_injective _ K.subtype_injective,
    card_image_of_injective _ K.subtype_injective, ?_⟩
  rw [card_image_of_injective _ K.subtype_injective, ← K.card_mul_index, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg _)]
  have : √(K.index : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero K.index_ne_zero_of_finite))).ne'
  convert hc using 1
  field_simp

/-- **From a quotient.** If the quotient of `G` by a subgroup `N` has a Sidon set in the sense of
Babai and Sós with at least `c √|G / N|` elements, then `G` has one with at least `c / √|N| * √|G|`
elements. -/
theorem exists_isBabaiSosSidon_of_quotient (N : AddSubgroup G) {c : ℝ} {S : Finset (G ⧸ N)}
    (hS : S.IsBabaiSosSidon) (hc : c * √(Nat.card (G ⧸ N) : ℝ) ≤ #S) :
    ∃ T : Finset G, T.IsBabaiSosSidon ∧ #T = #S ∧
      c / √(Nat.card N : ℝ) * √(Nat.card G : ℝ) ≤ #T := by
  classical
  obtain ⟨T, hT, hcard, -⟩ := hS.exists_lift (QuotientAddGroup.mk' N)
    (QuotientAddGroup.mk'_surjective N)
  refine ⟨T, hT, hcard, ?_⟩
  rw [hcard, N.card_eq_card_quotient_mul_card_addSubgroup, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg _)]
  have : √(Nat.card N : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 Nat.card_pos)).ne'
  convert hc using 1
  field_simp

/-- **Groups with a long cycle.** Every finite abelian group `G` of exponent `e` has a Sidon set `S`
in the sense of Babai and Sós with `e ≤ 8 |S| ^ 2`. -/
theorem exists_isBabaiSosSidon_exponent_le (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ S : Finset G, S.IsBabaiSosSidon ∧ AddMonoid.exponent G ≤ 8 * #S ^ 2 := by
  classical
  obtain ⟨g, hg⟩ := AddMonoid.exists_addOrderOf_eq_exponent
    (AddMonoid.ExponentExists.of_finite (G := G))
  have : NeZero (addOrderOf g) := ⟨(addOrderOf_pos g).ne'⟩
  obtain ⟨S, hS, h⟩ := ZMod.exists_isBabaiSosSidon_le_eight_mul_sq (addOrderOf g)
  let f : ZMod (addOrderOf g) →+ G := ZMod.lift _ ⟨zmultiplesHom G g, by simp⟩
  have hf : Function.Injective f := by
    refine (ZMod.lift_injective _).2 fun m hm => ?_
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.2 (by simpa using hm)
  exact ⟨S.image f, hS.image_of_injective f hf, by
    rwa [card_image_of_injective _ hf, ← hg]⟩

/-- If the order of `G` is at most `1250` times its exponent, then `G` has a Sidon set in the sense
of Babai and Sós with at least `0.01 √|G|` elements. -/
theorem exists_isBabaiSosSidon_sqrt_le_of_exponent
    (hG : Nat.card G ≤ 1250 * AddMonoid.exponent G) :
    ∃ S : Finset G, S.IsBabaiSosSidon ∧ 0.01 * √(Nat.card G : ℝ) ≤ #S := by
  obtain ⟨S, hS, h⟩ := exists_isBabaiSosSidon_exponent_le G
  refine ⟨S, hS, ?_⟩
  have : √(Nat.card G : ℝ) ≤ 100 * #S := Real.sqrt_le_iff.2 ⟨by positivity, by
    exact_mod_cast (show Nat.card G ≤ (100 * #S) ^ 2 by nlinarith)⟩
  linarith

end Finset
