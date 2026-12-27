module

public import KnownResults.Combinatorics.Additive.BabaiSosSidon
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.LinearCombination

/-!
# Sidon sets by a pairing coordinate

The product `X ×ˢ Y` of two Sidon sets `X ⊆ K`, `Y ⊆ H` (chords in which no interval occurs
twice) is not a Sidon set of `K × H`: `(x, y) + (x', y') = (x, y') + (x', y)`. A third coordinate
`β x y` in a group `M` removes these exchanges, at the price of the factor `M` in the order of the
group. Throughout, *Sidon set* is in the sense of Babai and Sós (`Finset.IsBabaiSosSidon`), which
allows `a + a = c + c`.

* `Finset.IsBabaiSosSidon.image_pairing`: the points `(x, y, β x y)` over `X ×ˢ Y` form a Sidon
  set of `K × H × M` when `β` separates the exchanges (`β x y + β x' y' ≠ β x y' + β x' y` for
  `x ≠ x'`, `y ≠ y'`), and the two analogous sums where `x + x = x' + x'`, or `y + y = y' + y'`,
  holds for two different elements.
* `Finset.card_image_pairing`: this set has `|X| * |Y|` elements.
* `Finset.IsBabaiSosSidon.image_mul_pairing`: the usual choice `β x y = i x * j y` in a
  commutative ring without zero divisors, with `i`, `j` injective on `X`, `Y`. If two different
  elements of `X` have the same double, the values of `j` on `Y` must hold no two opposite
  elements, and symmetrically.
* `Finset.IsBabaiSosSidon.image_mul_pairing_of_injective`: no further condition when doubling is
  injective in `K` and in `H` (groups of odd order).

## Sources

* `notes/problems/green31-above-cube-root.md`, theorem 1 (the statement, its proof and what it
  gives in groups of odd order).
* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114, Definition 1.1 p. 102 (the notion of Sidon set).
-/

@[expose] public section

namespace Finset

/-- **A pairing coordinate.** Let `X`, `Y` be Sidon sets in the sense of Babai and Sós and
`β : K → H → M`. Suppose that for `x ≠ x'` in `X` and `y ≠ y'` in `Y`:

* `β x y + β x' y' ≠ β x y' + β x' y`;
* if `x + x = x' + x'`, then `β x y + β x y' ≠ β x' y + β x' y'`;
* if `y + y = y' + y'`, then `β x y + β x' y ≠ β x y' + β x' y'`.

Then the points `(x, y, β x y)` with `x ∈ X`, `y ∈ Y` form a Sidon set of `K × H × M`. -/
theorem IsBabaiSosSidon.image_pairing {K H M : Type*} [Add K] [Add H] [AddCommMagma M]
    [DecidableEq K] [DecidableEq H] [DecidableEq M] {X : Finset K} {Y : Finset H}
    (hX : IsBabaiSosSidon X) (hY : IsBabaiSosSidon Y) (β : K → H → M)
    (h₁ : ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ Y, ∀ y' ∈ Y, x ≠ x' → y ≠ y' →
      β x y + β x' y' ≠ β x y' + β x' y)
    (h₂ : ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ Y, ∀ y' ∈ Y, x ≠ x' → y ≠ y' → x + x = x' + x' →
      β x y + β x y' ≠ β x' y + β x' y')
    (h₃ : ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ Y, ∀ y' ∈ Y, x ≠ x' → y ≠ y' → y + y = y' + y' →
      β x y + β x' y ≠ β x y' + β x' y') :
    IsBabaiSosSidon ((X ×ˢ Y).image fun p : K × H => (p.1, p.2, β p.1 p.2)) := by
  simp only [IsBabaiSosSidon, forall_mem_image]
  intro a ha b hb c hc d hd h
  rw [mem_product] at ha hb hc hd
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at h
  obtain ⟨hx, hy, hβ⟩ := h
  -- the four points of `X ×ˢ Y` already satisfy the conclusion
  have key : a = c ∧ b = d ∨ a = d ∧ b = c ∨ a = b ∧ c = d := by
    rcases hX a.1 ha.1 b.1 hb.1 c.1 hc.1 d.1 hd.1 hx with ⟨x1, x2⟩ | ⟨x1, x2⟩ | ⟨x1, x2⟩ <;>
      rcases hY a.2 ha.2 b.2 hb.2 c.2 hc.2 d.2 hd.2 hy with ⟨y1, y2⟩ | ⟨y1, y2⟩ | ⟨y1, y2⟩
    · exact .inl ⟨Prod.ext x1 y1, Prod.ext x2 y2⟩
    · -- first coordinates in order, second coordinates exchanged
      rw [← x1, ← x2, ← y1, ← y2] at hβ
      by_cases hab1 : a.1 = b.1
      · exact .inr (.inl ⟨Prod.ext (hab1.trans x2) y1, Prod.ext (hab1.symm.trans x1) y2⟩)
      by_cases hab2 : a.2 = b.2
      · exact .inl ⟨Prod.ext x1 (hab2.trans y2), Prod.ext x2 (hab2.symm.trans y1)⟩
      exact absurd hβ (h₁ a.1 ha.1 b.1 hb.1 a.2 ha.2 b.2 hb.2 hab1 hab2)
    · -- first coordinates in order, second coordinates two doubles
      have hyy : a.2 + a.2 = c.2 + c.2 := by
        rw [← y1, ← y2] at hy
        exact hy
      rw [← x1, ← x2, ← y1, ← y2] at hβ
      by_cases hab1 : a.1 = b.1
      · exact .inr (.inr ⟨Prod.ext hab1 y1, Prod.ext (x1.symm.trans (hab1.trans x2)) y2⟩)
      by_cases hac2 : a.2 = c.2
      · exact .inl ⟨Prod.ext x1 hac2, Prod.ext x2 (y1.symm.trans (hac2.trans y2))⟩
      exact absurd hβ (h₃ a.1 ha.1 b.1 hb.1 a.2 ha.2 c.2 hc.2 hab1 hac2 hyy)
    · -- first coordinates exchanged, second coordinates in order
      rw [← x1, ← x2, ← y1, ← y2, add_comm (β b.1 a.2)] at hβ
      by_cases hab1 : a.1 = b.1
      · exact .inl ⟨Prod.ext (hab1.trans x2) y1, Prod.ext (hab1.symm.trans x1) y2⟩
      by_cases hab2 : a.2 = b.2
      · exact .inr (.inl ⟨Prod.ext x1 (hab2.trans y2), Prod.ext x2 (hab2.symm.trans y1)⟩)
      exact absurd hβ (h₁ a.1 ha.1 b.1 hb.1 a.2 ha.2 b.2 hb.2 hab1 hab2)
    · exact .inr (.inl ⟨Prod.ext x1 y1, Prod.ext x2 y2⟩)
    · -- first coordinates exchanged, second coordinates two doubles
      have hyy : a.2 + a.2 = c.2 + c.2 := by
        rw [← y1, ← y2] at hy
        exact hy
      rw [← x1, ← x2, ← y1, ← y2, add_comm (β b.1 c.2)] at hβ
      by_cases hab1 : a.1 = b.1
      · exact .inr (.inr ⟨Prod.ext hab1 y1, Prod.ext (x2.symm.trans (hab1.symm.trans x1)) y2⟩)
      by_cases hac2 : a.2 = c.2
      · exact .inr (.inl ⟨Prod.ext x1 (hac2.trans y2), Prod.ext x2 (y1.symm.trans hac2)⟩)
      exact absurd hβ (h₃ a.1 ha.1 b.1 hb.1 a.2 ha.2 c.2 hc.2 hab1 hac2 hyy)
    · -- first coordinates two doubles, second coordinates in order
      have hxx : a.1 + a.1 = c.1 + c.1 := by
        rw [← x1, ← x2] at hx
        exact hx
      rw [← x1, ← x2, ← y1, ← y2] at hβ
      by_cases hac1 : a.1 = c.1
      · exact .inl ⟨Prod.ext hac1 y1, Prod.ext (x1.symm.trans (hac1.trans x2)) y2⟩
      by_cases hab2 : a.2 = b.2
      · exact .inr (.inr ⟨Prod.ext x1 hab2, Prod.ext x2 (y1.symm.trans (hab2.trans y2))⟩)
      exact absurd hβ (h₂ a.1 ha.1 c.1 hc.1 a.2 ha.2 b.2 hb.2 hac1 hab2 hxx)
    · -- first coordinates two doubles, second coordinates exchanged
      have hxx : a.1 + a.1 = c.1 + c.1 := by
        rw [← x1, ← x2] at hx
        exact hx
      rw [← x1, ← x2, ← y1, ← y2, add_comm (β c.1 b.2)] at hβ
      by_cases hac1 : a.1 = c.1
      · exact .inr (.inl ⟨Prod.ext (hac1.trans x2) y1, Prod.ext (x1.symm.trans hac1) y2⟩)
      by_cases hab2 : a.2 = b.2
      · exact .inr (.inr ⟨Prod.ext x1 hab2, Prod.ext x2 (y2.symm.trans (hab2.symm.trans y1))⟩)
      exact absurd hβ (h₂ a.1 ha.1 c.1 hc.1 a.2 ha.2 b.2 hb.2 hac1 hab2 hxx)
    · exact .inr (.inr ⟨Prod.ext x1 y1, Prod.ext x2 y2⟩)
  rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr ⟨rfl, rfl⟩)

/-- The set of `Finset.IsBabaiSosSidon.image_pairing` has `|X| * |Y|` elements. -/
theorem card_image_pairing {K H M : Type*} [DecidableEq K] [DecidableEq H] [DecidableEq M]
    (X : Finset K) (Y : Finset H) (β : K → H → M) :
    #((X ×ˢ Y).image fun p : K × H => (p.1, p.2, β p.1 p.2)) = #X * #Y := by
  rw [card_image_of_injective, card_product]
  intro p q h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 h.2.1

/-- **The usual pairing coordinate: a product in a ring without zero divisors.** Let `X`, `Y` be
Sidon sets in the sense of Babai and Sós, and `i`, `j` maps to a commutative ring without zero
divisors, injective on `X` and on `Y`. If two different elements of `X` have the same double,
suppose that `j y + j y' ≠ 0` for `y ≠ y'` in `Y`; if two different elements of `Y` have the same
double, suppose that `i x + i x' ≠ 0` for `x ≠ x'` in `X`. Then the points `(x, y, i x * j y)`
form a Sidon set of `K × H × F`. -/
theorem IsBabaiSosSidon.image_mul_pairing {K H F : Type*} [Add K] [Add H] [CommRing F]
    [NoZeroDivisors F] [DecidableEq K] [DecidableEq H] [DecidableEq F] {X : Finset K}
    {Y : Finset H} (hX : IsBabaiSosSidon X) (hY : IsBabaiSosSidon Y) {i : K → F} {j : H → F}
    (hi : Set.InjOn i X) (hj : Set.InjOn j Y)
    (hj' : (∃ x ∈ X, ∃ x' ∈ X, x ≠ x' ∧ x + x = x' + x') →
      ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → j y + j y' ≠ 0)
    (hi' : (∃ y ∈ Y, ∃ y' ∈ Y, y ≠ y' ∧ y + y = y' + y') →
      ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → i x + i x' ≠ 0) :
    IsBabaiSosSidon ((X ×ˢ Y).image fun p : K × H => (p.1, p.2, i p.1 * j p.2)) := by
  refine hX.image_pairing hY (fun x y => i x * j y) ?_ ?_ ?_
  · intro x hx x' hx' y hy y' hy' hxx hyy h
    have h' : i x * j y + i x' * j y' = i x * j y' + i x' * j y := h
    have h0 : (i x - i x') * (j y - j y') = 0 := by linear_combination h'
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact hxx (hi hx hx' (sub_eq_zero.1 h0))
    · exact hyy (hj hy hy' (sub_eq_zero.1 h0))
  · intro x hx x' hx' y hy y' hy' hxx hyy h2 h
    have h' : i x * j y + i x * j y' = i x' * j y + i x' * j y' := h
    have h0 : (i x - i x') * (j y + j y') = 0 := by linear_combination h'
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact hxx (hi hx hx' (sub_eq_zero.1 h0))
    · exact hj' ⟨x, hx, x', hx', hxx, h2⟩ y hy y' hy' hyy h0
  · intro x hx x' hx' y hy y' hy' hxx hyy h2 h
    have h' : i x * j y + i x' * j y = i x * j y' + i x' * j y' := h
    have h0 : (i x + i x') * (j y - j y') = 0 := by linear_combination h'
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact hi' ⟨y, hy, y', hy', hyy, h2⟩ x hx x' hx' hxx h0
    · exact hyy (hj hy hy' (sub_eq_zero.1 h0))

/-- When doubling is injective in `K` and in `H` (two groups of odd order), the points
`(x, y, i x * j y)` over two Sidon sets form a Sidon set as soon as `i` and `j` are injective on
them. -/
theorem IsBabaiSosSidon.image_mul_pairing_of_injective {K H F : Type*} [Add K] [Add H]
    [CommRing F] [NoZeroDivisors F] [DecidableEq K] [DecidableEq H] [DecidableEq F]
    {X : Finset K} {Y : Finset H} (hX : IsBabaiSosSidon X) (hY : IsBabaiSosSidon Y)
    (hK : Function.Injective fun x : K => x + x) (hH : Function.Injective fun y : H => y + y)
    {i : K → F} {j : H → F} (hi : Set.InjOn i X) (hj : Set.InjOn j Y) :
    IsBabaiSosSidon ((X ×ˢ Y).image fun p : K × H => (p.1, p.2, i p.1 * j p.2)) :=
  hX.image_mul_pairing hY hi hj (fun ⟨_, _, _, _, hne, h⟩ => (hne (hK h)).elim)
    (fun ⟨_, _, _, _, hne, h⟩ => (hne (hH h)).elim)

end Finset
