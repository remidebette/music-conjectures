module

public import KnownResults.Combinatorics.Additive.BabaiSosSidon
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.LinearCombination

/-!
# The cubic curve in characteristic two is a Sidon set

Over a field `F` of characteristic two, the points `(x, x ^ 3)` form a Sidon set of `F × F` in the
sense of Babai and Sós. When `F` is finite it has `|F|` elements in a group of order `|F| ^ 2`. The
parabola `(x, x ^ 2)` does not work there, since `x ↦ x ^ 2` is additive.

If `a + b = c + d = u` and `a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3`, then `u a b = u c d`. Either `u = 0`, so
`a = b` and `c = d`, or the two pairs have the same sum and the same product, so they are equal.

## Sources

* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114, [doi:10.1016/S0195-6698(85)80001-9](https://doi.org/10.1016/S0195-6698(85)80001-9),
  Proposition 5.1 p. 106.
-/

@[expose] public section

namespace Finset

variable (F : Type*) [Fintype F] [DecidableEq F]

/-- The points `(x, x ^ 3)` of `F × F`. -/
def cubicSidonFinset [Monoid F] : Finset (F × F) :=
  univ.image fun x => (x, x ^ 3)

/-- The curve `{(x, x ^ 3)}` has `|F|` points. -/
theorem card_cubicSidonFinset [Monoid F] : #(cubicSidonFinset F) = Fintype.card F :=
  card_image_of_injective _ fun _ _ h => congrArg Prod.fst h

/-- **Babai and Sós, characteristic two.** Over a finite field `F` of characteristic two, the curve
`{(x, x ^ 3)}` is a Sidon set of `F × F` in the sense of Babai and Sós. -/
theorem isBabaiSosSidon_cubicSidonFinset [Field F] [CharP F 2] :
    (cubicSidonFinset F).IsBabaiSosSidon := by
  simp only [IsBabaiSosSidon, cubicSidonFinset, forall_mem_image, Prod.mk_add_mk, Prod.mk.injEq]
  -- Two points of the curve are equal when their first coordinates are.
  suffices H : ∀ a b c d : F, a + b = c + d → a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 →
      a = c ∧ b = d ∨ a = d ∧ b = c ∨ a = b ∧ c = d by
    intro a _ b _ c _ d _ ⟨h1, h3⟩
    rcases H a b c d h1 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  intro a b c d h1 h3
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hprod : (a + b) * (a * b - c * d) = 0 := by
    linear_combination -h3 + ((a + b) ^ 2 + (a + b) * (c + d) + (c + d) ^ 2 - 3 * (c * d)) * h1 -
      (a + b) * (a * b - c * d) * h2
  rcases mul_eq_zero.1 hprod with hu | hp
  · have hab : a = b := CharTwo.add_eq_zero.1 hu
    have hcd : c = d := CharTwo.add_eq_zero.1 (h1 ▸ hu)
    exact .inr (.inr ⟨hab, hcd⟩)
  · have hfac : (a - c) * (a - d) = 0 := by linear_combination a * h1 - hp
    rcases mul_eq_zero.1 hfac with h | h
    · obtain rfl := sub_eq_zero.1 h
      exact .inl ⟨rfl, add_left_cancel h1⟩
    · obtain rfl := sub_eq_zero.1 h
      exact .inr (.inl ⟨rfl, add_left_cancel (h1.trans (add_comm _ _))⟩)

end Finset
