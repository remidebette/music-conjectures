module

public import KnownResults.Combinatorics.Additive.BabaiSosSidon
public import KnownResults.Combinatorics.Additive.SidonCubes
public import KnownResultsPaperLib.Combinatorics.Additive.ParabolaSidon
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Set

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
* `Finset.IsBabaiSosSidon.exists_pairing_field`: with a finite field `F` as third factor and
  doubling injective in `H`, a Sidon set of `|X| * |Y|` elements in `K × H × F` as soon as
  `|X| ≤ |F|` and `2 * |Y| ≤ |F| + 1`.
* `Finset.exists_isBabaiSosSidon_cubic_parabola`: for finite fields `A` of characteristic two and
  `B`, `C` of odd characteristic with `|A| ≤ |C|` and `2 * |B| ≤ |C| + 1`, a Sidon set of
  `|A| * |B|` elements in `A ^ 2 × B ^ 2 × C`. With `|A| = 2 ^ m`, `|B| = 3 ^ u`, `|C| = 3 ^ c`,
  `2 u + c = 2 m`, the group is `(ℤ / 2) ^ (2 m) × (ℤ / 3) ^ (2 m)` (this identification is not
  made here).
* `Finset.IsBabaiSosSidon.exists_pairing_field_of_injective`,
  `Finset.exists_isBabaiSosSidon_parabola_parabola`: with doubling injective on both sides,
  `|X| ≤ |F|` and `|Y| ≤ |F|` are enough; for finite fields of odd characteristic, `|A| * |B|`
  elements in `A ^ 2 × B ^ 2 × C`, so `q ^ 2` elements in a group of order `q ^ 5`.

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

/-- A finite set of an abelian group has a subset with at least half of its elements and no two
different opposite elements. -/
theorem exists_subset_forall_add_eq_zero {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) :
    ∃ H ⊆ S, (∀ P ∈ H, ∀ Q ∈ H, P + Q = 0 → P = Q) ∧ #S ≤ 2 * #H := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hS : S = ∅
    · exact ⟨∅, empty_subset _, by simp, by simp [hS]⟩
    obtain ⟨P, hP⟩ := (Finset.ne_empty_iff_nonempty).1 hS
    set S' := (S.erase P).erase (-P)
    have hlt : S' ⊂ S := (erase_subset _ _).trans_ssubset (erase_ssubset hP)
    obtain ⟨H', hH'sub, hH'inv, hH'card⟩ := ih S' hlt
    refine ⟨insert P H', insert_subset hP (hH'sub.trans ((erase_subset _ _).trans
      (erase_subset _ _))), ?_, ?_⟩
    · intro x hx y hy hxy
      rw [mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · rfl
      · exfalso
        have hyneg : y = -x := eq_neg_of_add_eq_zero_right hxy
        have hyS' : y ∈ S' := hH'sub hy
        rw [hyneg] at hyS'
        exact (notMem_erase _ _) hyS'
      · exfalso
        have hxneg : x = -y := eq_neg_of_add_eq_zero_left hxy
        have hxS' : x ∈ S' := hH'sub hx
        rw [hxneg] at hxS'
        exact (notMem_erase _ _) hxS'
      · exact hH'inv x hx y hy hxy
    · have hP_not : P ∉ H' := fun h => (notMem_erase P S) (erase_subset (-P) _ (hH'sub h))
      have hcard_ins : #(insert P H') = #H' + 1 := card_insert_of_notMem hP_not
      have hcard_S' : #S ≤ #S' + 2 := by
        have h1 : #(S.erase P) = #S - 1 := card_erase_of_mem hP
        have h2 : #S' ≥ #(S.erase P) - 1 := by
          by_cases hmem : -P ∈ S.erase P
          · rw [show S' = (S.erase P).erase (-P) from rfl, card_erase_of_mem hmem]
          · rw [show S' = (S.erase P).erase (-P) from rfl, erase_eq_of_notMem hmem]; omega
        have hpos : 1 ≤ #S := card_pos.2 ⟨P, hP⟩
        omega
      omega

/-- A set with at most as many elements as `T` maps into `T` by a map injective on it. -/
theorem exists_injOn_of_card_le {α β : Type*} [DecidableEq α] (X : Finset α)
    (T : Finset β) (b₀ : β) (h : #X ≤ #T) :
    ∃ i : α → β, Set.InjOn i X ∧ ∀ x ∈ X, i x ∈ T := by
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset (α := {x // x ∈ X}) (s := T)
    (by rw [Fintype.card_coe]; exact h)
  refine ⟨fun x => if hx : x ∈ X then e ⟨x, hx⟩ else b₀, ?_, ?_⟩
  · intro x hx x' hx' hxx
    rw [mem_coe] at hx hx'
    simp only [hx, hx', ↓reduceDIte] at hxx
    exact congrArg Subtype.val (e.injective hxx)
  · intro x hx
    simp only [hx, ↓reduceDIte]
    exact mem_coe.1 (he (Set.mem_range_self _))

/-- **A finite field as pairing coordinate.** Let `X ⊆ K` and `Y ⊆ H` be Sidon sets in the sense
of Babai and Sós, with doubling injective in `H`, and `F` a finite field with `|X| ≤ |F|` and
`2 * |Y| ≤ |F| + 1`. Then `K × H × F` has a Sidon set of `|X| * |Y|` elements: the points
`(x, y, i x * j y)`, where `i` is injective on `X` and `j` is injective on `Y` with values in a
half of `F` without two different opposite elements. -/
theorem IsBabaiSosSidon.exists_pairing_field {K H F : Type*} [Add K] [Add H] [Field F]
    [Fintype F] [DecidableEq K] [DecidableEq H] [DecidableEq F] {X : Finset K} {Y : Finset H}
    (hX : IsBabaiSosSidon X) (hY : IsBabaiSosSidon Y)
    (hH : Function.Injective fun y : H => y + y) (hXF : #X ≤ Fintype.card F)
    (hYF : 2 * #Y ≤ Fintype.card F + 1) :
    ∃ S : Finset (K × H × F), IsBabaiSosSidon S ∧ #S = #X * #Y := by
  obtain ⟨T, -, hT, hTcard⟩ := exists_subset_forall_add_eq_zero (univ : Finset F)
  rw [card_univ] at hTcard
  obtain ⟨i, hi, -⟩ := exists_injOn_of_card_le X (univ : Finset F) 0
    (by rw [card_univ]; exact hXF)
  obtain ⟨j, hj, hjT⟩ := exists_injOn_of_card_le Y T 0 (by omega)
  refine ⟨_, hX.image_mul_pairing hY hi hj ?_ ?_, card_image_pairing X Y fun x y => i x * j y⟩
  · intro _ y hy y' hy' hne h0
    exact hne (hj hy hy' (hT _ (hjT y hy) _ (hjT y' hy') h0))
  · rintro ⟨y, _, y', _, hne, h⟩
    exact (hne (hH h)).elim

/-- With doubling injective in `K` and in `H`, a finite field `F` with `|X| ≤ |F|` and `|Y| ≤ |F|`
is enough: `K × H × F` has a Sidon set of `|X| * |Y|` elements. -/
theorem IsBabaiSosSidon.exists_pairing_field_of_injective {K H F : Type*} [Add K] [Add H]
    [Field F] [Fintype F] [DecidableEq K] [DecidableEq H] [DecidableEq F] {X : Finset K}
    {Y : Finset H} (hX : IsBabaiSosSidon X) (hY : IsBabaiSosSidon Y)
    (hK : Function.Injective fun x : K => x + x) (hH : Function.Injective fun y : H => y + y)
    (hXF : #X ≤ Fintype.card F) (hYF : #Y ≤ Fintype.card F) :
    ∃ S : Finset (K × H × F), IsBabaiSosSidon S ∧ #S = #X * #Y := by
  obtain ⟨i, hi, -⟩ := exists_injOn_of_card_le X (univ : Finset F) 0
    (by rw [card_univ]; exact hXF)
  obtain ⟨j, hj, -⟩ := exists_injOn_of_card_le Y (univ : Finset F) 0
    (by rw [card_univ]; exact hYF)
  exact ⟨_, hX.image_mul_pairing_of_injective hY hK hH hi hj,
    card_image_pairing X Y fun x y => i x * j y⟩

/-- The same when no two elements of `X`, and no two of `Y`, have the same double, with where the
points lie: `K × H × F` has a Sidon set of `|X| * |Y|` elements over `X ×ˢ Y`. -/
theorem IsBabaiSosSidon.exists_pairing_field_of_forall {K H F : Type*} [Add K] [Add H]
    [Field F] [Fintype F] [DecidableEq K] [DecidableEq H] [DecidableEq F] {X : Finset K}
    {Y : Finset H} (hX : IsBabaiSosSidon X) (hY : IsBabaiSosSidon Y)
    (hX2 : ∀ x ∈ X, ∀ x' ∈ X, x + x = x' + x' → x = x')
    (hY2 : ∀ y ∈ Y, ∀ y' ∈ Y, y + y = y' + y' → y = y')
    (hXF : #X ≤ Fintype.card F) (hYF : #Y ≤ Fintype.card F) :
    ∃ S : Finset (K × H × F), IsBabaiSosSidon S ∧ #S = #X * #Y ∧
      ∀ p ∈ S, p.1 ∈ X ∧ p.2.1 ∈ Y := by
  obtain ⟨i, hi, -⟩ := exists_injOn_of_card_le X (univ : Finset F) 0
    (by rw [card_univ]; exact hXF)
  obtain ⟨j, hj, -⟩ := exists_injOn_of_card_le Y (univ : Finset F) 0
    (by rw [card_univ]; exact hYF)
  refine ⟨_, hX.image_mul_pairing hY hi hj ?_ ?_,
    card_image_pairing X Y fun x y => i x * j y, ?_⟩
  · rintro ⟨x, hx, x', hx', hne, h⟩
    exact (hne (hX2 x hx x' hx' h)).elim
  · rintro ⟨y, hy, y', hy', hne, h⟩
    exact (hne (hY2 y hy y' hy' h)).elim
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
    exact mem_product.1 hq

/-- Doubling is injective in `B × B` for a field `B` of odd characteristic. -/
private theorem injective_add_self_prod (B : Type*) [Field B] (hB : ringChar B ≠ 2) :
    Function.Injective fun y : B × B => y + y := by
  have h2 : (2 : B) ≠ 0 := Ring.two_ne_zero hB
  have key : ∀ s t : B, s + s = t + t → s = t := fun s t hst =>
    mul_left_cancel₀ h2 (by rw [two_mul, two_mul, hst])
  intro y y' h
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h
  exact Prod.ext (key _ _ h.1) (key _ _ h.2)

/-- **Two parabolas and a pairing coordinate.** Let `A`, `B`, `C` be finite fields of odd
characteristic with `|A| ≤ |C|` and `|B| ≤ |C|`. Then `(A × A) × (B × B) × C` has a Sidon set, in
the sense of Babai and Sós, of `|A| * |B|` elements: the points
`((a, a ^ 2), (b, b ^ 2), i a * j b)`. For `A = B = C` these are `|C| ^ 2` elements in a group of
order `|C| ^ 5`. -/
theorem exists_isBabaiSosSidon_parabola_parabola (A B C : Type*) [Field A] [Fintype A]
    [DecidableEq A] [Field B] [Fintype B] [DecidableEq B] [Field C] [Fintype C] [DecidableEq C]
    (hA : ringChar A ≠ 2) (hB : ringChar B ≠ 2) (hAC : Fintype.card A ≤ Fintype.card C)
    (hBC : Fintype.card B ≤ Fintype.card C) :
    ∃ S : Finset ((A × A) × (B × B) × C),
      IsBabaiSosSidon S ∧ #S = Fintype.card A * Fintype.card B := by
  obtain ⟨hX, hXcard⟩ := isBabaiSosSidon_parabolaSidonFinset A hA
  obtain ⟨hY, hYcard⟩ := isBabaiSosSidon_parabolaSidonFinset B hB
  obtain ⟨S, hS, hcard⟩ := hX.exists_pairing_field_of_injective (F := C) hY
    (injective_add_self_prod A hA) (injective_add_self_prod B hB) (by rw [hXcard]; exact hAC)
    (by rw [hYcard]; exact hBC)
  exact ⟨S, hS, by rw [hcard, hXcard, hYcard]⟩

/-- **Mixing characteristic two with an odd characteristic.** Let `A` be a finite field of
characteristic two and `B`, `C` finite fields, `B` of odd characteristic, with `|A| ≤ |C|` and
`2 * |B| ≤ |C| + 1`. Then `(A × A) × (B × B) × C` has a Sidon set, in the sense of Babai and Sós,
of `|A| * |B|` elements: the points `((a, a ^ 3), (b, b ^ 2), i a * j b)`. -/
theorem exists_isBabaiSosSidon_cubic_parabola (A B C : Type*) [Field A] [Fintype A]
    [DecidableEq A] [CharP A 2] [Field B] [Fintype B] [DecidableEq B] [Field C] [Fintype C]
    [DecidableEq C] (hB : ringChar B ≠ 2) (hAC : Fintype.card A ≤ Fintype.card C)
    (hBC : 2 * Fintype.card B ≤ Fintype.card C + 1) :
    ∃ S : Finset ((A × A) × (B × B) × C),
      IsBabaiSosSidon S ∧ #S = Fintype.card A * Fintype.card B := by
  have hdouble := injective_add_self_prod B hB
  obtain ⟨hY, hYcard⟩ := isBabaiSosSidon_parabolaSidonFinset B hB
  obtain ⟨S, hS, hcard⟩ := (isBabaiSosSidon_cubicSidonFinset A).exists_pairing_field (F := C) hY
    hdouble (by rw [card_cubicSidonFinset]; exact hAC) (by rw [hYcard]; exact hBC)
  exact ⟨S, hS, by rw [hcard, card_cubicSidonFinset, hYcard]⟩

end Finset
