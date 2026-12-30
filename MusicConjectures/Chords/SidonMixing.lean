module

public import Mathlib.Combinatorics.Additive.FreimanHom
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import MusicConjectures.Chords.SidonWittSections

/-!
# Sidon sets by mixing: sections with collisions in one direction, and embeddings

Let `F` be a field of characteristic two with an automorphism `σ` of order at most two, for
instance `F` with `h ^ 2` elements and `σ y = y ^ h`. Let `c : F` with `c * σ c = 1` and `c ≠ 1`.
The first part studies the section `z = (x, y) ↦ (⟨x, x * y⟩, y, y * σ y + c * x * σ y)` of
`WittTwo F × F × F`, a group of order `|F| ^ 4`, which is `(ℤ / 4) ^ a × (ℤ / 2) ^ (2 a)` when
`|F| = 2 ^ a`.

* `WittTwo.fst_eq_zero_of_normSection`: a *bad pair* of the section (two nonzero `v, w : F × F`
  where both components of the polarisation criterion vanish) has `v.1 = w.1 = 0`.
* `WittTwo.isBabaiSosSidon_image_normSection`: so the points of the section over a set `T` form a
  Sidon set in the sense of Babai and Sós as soon as `T` holds no *bad parallelogram*
  `(x, y), (x, y + v), (x, y + w), (x, y + v + w)` with `v ≠ w` nonzero and
  `v * σ w + σ v * w = 0`, that is, with `w / v` fixed by `σ`.
* `WittTwo.exists_isBabaiSosSidon_normSection`: for a finite `F` and a set `W` of `F` with no such
  parallelogram, a Sidon set of `|F| * |W|` elements.

For `|F| = 4` the condition is empty and the section is a Sidon set of `16 = √n` elements. For
`|F| = 16` the largest `W` has 9 elements, which gives `144` of the `256 = √n` points
(`notes/problems/green31-mixing-testbed.md`). The fraction `|W| / |F|` tends to zero with `|F|`.

The last section is on another route, embedding a dense part `A` of a group `G` in a group `H`
with a known Sidon set, by an injective Freiman homomorphism of order 2:

* `IsAddFreimanHom.card_filter_two_nsmul_le`, `IsAddFreimanHom.card_mul_card_two_torsion_le`: `H`
  has at least `|A| / |G|` times as many elements with `2 • h = 0` as `G`;
* `IsAddFreimanHom.card_filter_three_nsmul_le`: `H` has at least as many elements with `3 • h = 0`
  as `A` has lines of 3-torsion direction through one of its points.

## Sources

* `notes/problems/green31-mixing-testbed.md` (how the family was found, and the counts).
* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114 (the notion of Sidon set).
-/

@[expose] public section

open Finset

namespace WittTwo

variable {F : Type*} [Field F] [CharP F 2]

/-- In a field of characteristic two with an involution `σ`, if `c * σ c = 1` and `c ≠ 1`, then
`T * n ^ 2 + T * n * s + s ^ 2 = 0` with `T = c + σ c` has only the zero solution in elements
fixed by `σ`: a nonzero one makes `c / T` fixed by `σ`. -/
private theorem eq_zero_of_fixed_quadratic (σ : F →+* F) {c : F}
    (hc : c * σ c = 1) (hc1 : c ≠ 1) {n s : F} (hn : σ n = n) (hs : σ s = s)
    (h : (c + σ c) * n ^ 2 + (c + σ c) * n * s + s ^ 2 = 0) : s = 0 := by
  by_contra hs0
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  -- `y = c * s ^ 2` and `x = (c + σ c) * n ^ 2` satisfy `(x + y) * (x + y + (c + σ c) * s ^ 2) = 0`
  have key : ((c + σ c) * n ^ 2 + c * s ^ 2) * ((c + σ c) * n ^ 2 + σ c * s ^ 2) = 0 := by
    grind
  have hσσ : σ (σ c) = c := by
    have h1 : σ c * σ (σ c) = 1 := by rw [← map_mul, hc, map_one]
    have h0 : σ c ≠ 0 := fun h0 => by simp [h0] at hc
    exact mul_left_cancel₀ h0 (by rw [h1, mul_comm, hc])
  have fixed : c * s ^ 2 = σ c * s ^ 2 := by
    rcases mul_eq_zero.1 key with h0 | h0
    · have h1 := congrArg σ h0
      simp only [map_add, map_mul, map_pow, hn, hs, hσσ, map_zero] at h1
      grind
    · have h1 := congrArg σ h0
      simp only [map_add, map_mul, map_pow, hn, hs, hσσ, map_zero] at h1
      grind
  have hcc : c = σ c := mul_right_cancel₀ (pow_ne_zero 2 hs0) fixed
  have : (c - 1) ^ 2 = 0 := by grind
  exact hc1 (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))

/-- **The bad pairs of the section lie on the line `x = 0`.** If both components of the
polarisation criterion of the section `g = x * y`, `h = y * σ y + c * x * σ y` vanish at two nonzero
points `(x₁, y₁)`, `(x₂, y₂)`, then `x₁ = x₂ = 0`. -/
theorem fst_eq_zero_of_normSection (σ : F →+* F) (hσ : ∀ x, σ (σ x) = x) {c : F}
    (hc : c * σ c = 1) (hc1 : c ≠ 1) {v w : F × F} (hv : v ≠ 0) (hw : w ≠ 0)
    (hg : v.1 * w.1 + (v.1 * w.2 + w.1 * v.2) = 0)
    (hh : v.2 * σ w.2 + σ v.2 * w.2 + c * (v.1 * σ w.2 + w.1 * σ v.2) = 0) :
    v.1 = 0 ∧ w.1 = 0 := by
  obtain ⟨x₁, y₁⟩ := v
  obtain ⟨x₂, y₂⟩ := w
  simp only at hg hh ⊢
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hc0 : c ≠ 0 := fun h0 => by simp [h0] at hc
  have hsc0 : σ c ≠ 0 := fun h0 => by simp [h0] at hc
  by_cases hy1 : y₁ = 0
  · subst hy1
    have hx1 : x₁ ≠ 0 := fun h => hv (by simp [h])
    have hy2 : σ y₂ = 0 := by simpa [hc0, hx1] using hh
    have hy2' : y₂ = 0 := by simpa using hy2
    have hx2 : x₂ = 0 := by simpa [hy2', hx1] using hg
    exact absurd (by simp [hx2, hy2']) hw
  by_cases hy2 : y₂ = 0
  · subst hy2
    have hx2 : x₂ ≠ 0 := fun h => hw (by simp [h])
    have hsy : σ y₁ = 0 := by simpa [hc0, hx2] using hh
    exact absurd (by simpa using hsy) hy1
  -- the ratios `a = x₁ / y₁`, `b = x₂ / y₂`
  obtain ⟨a, rfl⟩ : ∃ a, x₁ = a * y₁ := ⟨x₁ / y₁, (div_mul_cancel₀ _ hy1).symm⟩
  obtain ⟨b, rfl⟩ : ∃ b, x₂ = b * y₂ := ⟨x₂ / y₂, (div_mul_cancel₀ _ hy2).symm⟩
  have hab : a * b + a + b = 0 := by
    have : (y₁ * y₂) * (a * b + a + b) = 0 := by linear_combination hg
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hy1 hy2)
  suffices ha : a = 0 by
    have hb : b = 0 := by simpa [ha] using hab
    simp [ha, hb]
  have hsy1 : σ y₁ ≠ 0 := by simpa using hy1
  have hsy2 : σ y₂ ≠ 0 := by simpa using hy2
  -- compare the two sides of `y₁ * σ y₂ * (a + σ c) = σ y₁ * y₂ * (b + σ c)` through `σ`
  have e1 : y₁ * σ y₂ * (1 + c * a) + σ y₁ * y₂ * (1 + c * b) = 0 := by linear_combination hh
  have e2 : σ y₁ * y₂ * (1 + σ c * σ a) + y₁ * σ y₂ * (1 + σ c * σ b) = 0 := by
    have := congrArg σ e1
    simpa only [map_add, map_mul, map_one, map_zero, hσ] using this
  have hab' : σ a * σ b + σ a + σ b = 0 := by
    have := congrArg σ hab
    simpa only [map_add, map_mul, map_zero] using this
  have hN : (1 + c * a) * (1 + σ c * σ a) + (1 + c * b) * (1 + σ c * σ b) = 0 := by
    have h0 : (y₁ * σ y₂) * (σ y₁ * y₂) *
        ((1 + c * a) * (1 + σ c * σ a) + (1 + c * b) * (1 + σ c * σ b)) = 0 := by
      linear_combination (σ y₁ * y₂ * (1 + σ c * σ a)) * e1 -
        (σ y₁ * y₂ * (1 + c * b)) * e2 +
        (y₁ * σ y₂) * (σ y₁ * y₂) * (1 + c * b) * (1 + σ c * σ b) * h2
    exact (mul_eq_zero.1 h0).resolve_left
      (mul_ne_zero (mul_ne_zero hy1 hsy2) (mul_ne_zero hsy1 hy2))
  have hb : (a + 1) * b = a := by linear_combination hab - a * h2
  have hb' : (σ a + 1) * σ b = σ a := by linear_combination hab' - σ a * h2
  -- in terms of the fixed elements `n = a * σ a`, `s = a + σ a + c * a + σ c * σ a`
  set n := a * σ a with hn
  set s := a + σ a + (c * a + σ c * σ a) with hs
  have hN2 : (1 + c * a) * (1 + σ c * σ a) * ((a + 1) * (σ a + 1)) =
      ((a + 1) + c * a) * ((σ a + 1) + σ c * σ a) := by
    linear_combination ((a + 1) * (σ a + 1)) * hN -
      (1 + a + c * a) * σ c * hb' - (σ a + 1) * (1 + σ c * σ b) * c * hb -
      ((a + 1) + c * a) * ((σ a + 1) + σ c * σ a) * h2
  have hquad : (c + σ c) * n ^ 2 + (c + σ c) * n * s + s ^ 2 = 0 := by
    grind
  have hσn : σ n = n := by simp only [hn, map_mul, hσ, mul_comm]
  have hσs : σ s = s := by simp only [hs, map_add, map_mul, hσ]; ring
  have hs0 : s = 0 := eq_zero_of_fixed_quadratic σ hc hc1 hσn hσs hquad
  have ht : c + σ c ≠ 0 := fun h0 => hc1 (by
    have : (c - 1) ^ 2 = 0 := by grind
    exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this))
  have hn0 : n = 0 := by simpa [hs0, ht] using hquad
  rcases mul_eq_zero.1 hn0 with h0 | h0
  · exact h0
  · simpa using h0

/-- The points of the section `(x, y) ↦ (⟨x, x * y⟩, y, y * σ y + c * x * σ y)` over a set `T`
form a Sidon set in the sense of Babai and Sós when `T` holds no bad parallelogram: no
`(x, y), (x, y + v), (x, y + w), (x, y + v + w)` with `v ≠ w` nonzero and
`v * σ w + σ v * w = 0`. -/
theorem isBabaiSosSidon_image_normSection [DecidableEq F] (σ : F →+* F) (hσ : ∀ x, σ (σ x) = x)
    {c : F} (hc : c * σ c = 1) (hc1 : c ≠ 1) (T : Finset (F × F))
    (hT : ∀ x y v w : F, v ≠ 0 → w ≠ 0 → v ≠ w → v * σ w + σ v * w = 0 → (x, y) ∈ T →
      (x, y + v) ∈ T → (x, y + w) ∈ T → (x, y + v + w) ∉ T) :
    (T.image (sectionPt (fun z : F × F => z.1 * z.2)
      (fun z : F × F => z.2 * σ z.2 + c * z.1 * σ z.2))).IsBabaiSosSidon := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  simp only [Finset.IsBabaiSosSidon, forall_mem_image]
  rintro ⟨x₁, y₁⟩ m₁ ⟨x₂, y₂⟩ m₂ ⟨x₃, y₃⟩ m₃ ⟨x₄, y₄⟩ m₄ heq
  have hx : x₁ + x₂ = x₃ + x₄ := congrArg (fun p => p.1.fst) heq
  have hy : y₁ + y₂ = y₃ + y₄ := congrArg (fun p => p.2.1) heq
  have hg : x₁ * y₁ + x₂ * y₂ + x₁ * x₂ = x₃ * y₃ + x₄ * y₄ + x₃ * x₄ :=
    congrArg (fun p => p.1.snd) heq
  have hh : y₁ * σ y₁ + c * x₁ * σ y₁ + (y₂ * σ y₂ + c * x₂ * σ y₂) =
      y₃ * σ y₃ + c * x₃ * σ y₃ + (y₄ * σ y₄ + c * x₄ * σ y₄) := congrArg (fun p => p.2.2) heq
  have hsy : σ y₁ + σ y₂ = σ y₃ + σ y₄ := by rw [← map_add, hy, map_add]
  by_cases h13 : (x₁ + x₃, y₁ + y₃) = (0 : F × F)
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h13
    have e1' : x₁ = x₃ := CharTwo.add_eq_zero.1 e1
    have e2' : y₁ = y₃ := CharTwo.add_eq_zero.1 e2
    subst e1' e2'
    exact .inl ⟨rfl, by rw [add_left_cancel hx, add_left_cancel hy]⟩
  by_cases h14 : (x₁ + x₄, y₁ + y₄) = (0 : F × F)
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h14
    have e1' : x₁ = x₄ := CharTwo.add_eq_zero.1 e1
    have e2' : y₁ = y₄ := CharTwo.add_eq_zero.1 e2
    subst e1' e2'
    rw [add_comm x₃] at hx
    rw [add_comm y₃] at hy
    exact .inr (.inl ⟨rfl, by rw [add_left_cancel hx, add_left_cancel hy]⟩)
  have hg0 : (x₁ + x₃) * (x₁ + x₄) + ((x₁ + x₃) * (y₁ + y₄) + (x₁ + x₄) * (y₁ + y₃)) = 0 := by
    obtain rfl : x₂ = x₁ + x₃ + x₄ := by linear_combination hx - x₁ * h2
    obtain rfl : y₂ = y₁ + y₃ + y₄ := by linear_combination hy - y₁ * h2
    grind
  have hh0 : (y₁ + y₃) * σ (y₁ + y₄) + σ (y₁ + y₃) * (y₁ + y₄) +
      c * ((x₁ + x₃) * σ (y₁ + y₄) + (x₁ + x₄) * σ (y₁ + y₃)) = 0 := by
    obtain rfl : x₂ = x₁ + x₃ + x₄ := by linear_combination hx - x₁ * h2
    obtain rfl : y₂ = y₁ + y₃ + y₄ := by linear_combination hy - y₁ * h2
    simp only [map_add] at hh ⊢
    grind
  obtain ⟨e3, e4⟩ := fst_eq_zero_of_normSection σ hσ hc hc1 h13 h14 hg0 hh0
  simp only at e3 e4
  obtain rfl : x₁ = x₃ := CharTwo.add_eq_zero.1 e3
  obtain rfl : x₁ = x₄ := CharTwo.add_eq_zero.1 e4
  obtain rfl : x₂ = x₁ := add_left_cancel hx
  by_cases h34 : y₃ = y₄
  · subst h34
    have : y₁ = y₂ := by linear_combination hy + (y₃ - y₂) * h2
    subst this
    exact .inr (.inr ⟨rfl, rfl⟩)
  · exfalso
    refine hT x₂ y₁ (y₁ + y₃) (y₁ + y₄) (fun h => h13 (by simp [h, h2, ← two_mul]))
      (fun h => h14 (by simp [h, ← two_mul, h2])) (fun h => h34 (add_left_cancel h))
      (by simpa [← two_mul, h2] using hh0) m₁ ?_ ?_ ?_
    · convert m₃ using 2; linear_combination y₁ * h2
    · convert m₄ using 2; linear_combination y₁ * h2
    · convert m₂ using 2; linear_combination 2 * y₁ * h2 - hy

/-- **A Sidon set of `|F| * |W|` elements in `WittTwo F × F × F`**, a group of order `|F| ^ 4`, for
a finite field `F` of characteristic two with an involution `σ` and an element `c ≠ 1` with
`c * σ c = 1`, and any set `W` of `F` with no `y, y + v, y + w, y + v + w` for `v ≠ w` nonzero
with `v * σ w + σ v * w = 0`. -/
theorem exists_isBabaiSosSidon_normSection [Fintype F] [DecidableEq F] (σ : F →+* F)
    (hσ : ∀ x, σ (σ x) = x) {c : F} (hc : c * σ c = 1) (hc1 : c ≠ 1) (W : Finset F)
    (hW : ∀ y v w : F, v ≠ 0 → w ≠ 0 → v ≠ w → v * σ w + σ v * w = 0 → y ∈ W → y + v ∈ W →
      y + w ∈ W → y + v + w ∉ W) :
    ∃ S : Finset (WittTwo F × F × F), S.IsBabaiSosSidon ∧ #S = Fintype.card F * #W := by
  refine ⟨_, isBabaiSosSidon_image_normSection σ hσ hc hc1 (univ ×ˢ W) ?_, ?_⟩
  · intro x y v w hv hw hvw h0 m1 m2 m3 m4
    simp only [mem_product, mem_univ, true_and] at m1 m2 m3 m4
    exact hW y v w hv hw hvw h0 m1 m2 m3 m4
  · rw [card_image_of_injective _ (sectionPt_injective _ _), card_product, card_univ]

end WittTwo

/-! ### Freiman homomorphisms and small torsion

A map `f` on a set `A` of an abelian group that respects the equations `a + b = c + d`
(`IsAddFreimanHom 2`) and is injective on `A` carries Sidon sets back to `A`. The two bounds below
say that its target has about as much 2-torsion and 3-torsion as `A` has room for. -/

section Freiman

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] {A : Finset G} {B : Set H} {f : G → H}

/-- An injective Freiman homomorphism of order 2 on `A` maps the points of `A` in one coset of the
2-torsion of `G` into one coset of the 2-torsion of `H`: if `2 • a = 2 • b` then
`2 • f a = 2 • f b`. So `H` has at least as many elements with `2 • h = 0` as that coset has points
of `A`. -/
theorem _root_.IsAddFreimanHom.card_filter_two_nsmul_le [DecidableEq G] [Fintype H] [DecidableEq H]
    (hf : IsAddFreimanHom 2 (A : Set G) B f) (hinj : Set.InjOn f A) (x : G) :
    #{a ∈ A | 2 • a = 2 • x} ≤ #{h : H | 2 • h = 0} := by
  rcases Finset.eq_empty_or_nonempty {a ∈ A | 2 • a = 2 • x} with h0 | ⟨b, hb⟩
  · simp [h0]
  rw [mem_filter] at hb
  refine card_le_card_of_injOn (fun a => f a - f b) (fun a ha => ?_) (fun a ha a' ha' h => ?_)
  · rw [mem_coe, mem_filter] at ha
    have h := hf.add_eq_add ha.1 ha.1 hb.1 hb.1 (by rw [← two_nsmul, ← two_nsmul, ha.2, hb.2])
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    rw [nsmul_sub, two_nsmul, two_nsmul, h, sub_self]
  · rw [mem_coe, mem_filter] at ha ha'
    exact hinj ha.1 ha'.1 (sub_left_injective h)

/-- **Density form of the 2-torsion bound.** If a set `A` of a finite abelian group `G` has an
injective Freiman homomorphism of order 2 to `H`, then `|A| * |G[2]| ≤ |G| * |H[2]|`. For a dense
`A`, the 2-torsion of `H` is at least a constant part of that of `G`. -/
theorem _root_.IsAddFreimanHom.card_mul_card_two_torsion_le [Fintype G] [DecidableEq G] [Fintype H]
    [DecidableEq H] (hf : IsAddFreimanHom 2 (A : Set G) B f) (hinj : Set.InjOn f A) :
    #A * #{g : G | 2 • g = 0} ≤ Fintype.card G * #{h : H | 2 • h = 0} := by
  have h1 : ∀ a ∈ A, #{x : G | 2 • a = 2 • x} = #{g : G | 2 • g = 0} := fun a _ =>
    card_bij (fun x _ => x - a) (fun x hx => by
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        rw [nsmul_sub, hx, sub_self])
      (fun _ _ _ _ h => sub_left_injective h)
      (fun g hg => ⟨g + a, by
        simp only [mem_filter, mem_univ, true_and] at hg ⊢
        rw [nsmul_add, hg, zero_add], add_sub_cancel_right g a⟩)
  calc #A * #{g : G | 2 • g = 0} = ∑ a ∈ A, #{x : G | 2 • a = 2 • x} := by
        rw [sum_congr rfl h1, sum_const, smul_eq_mul]
    _ = ∑ x : G, #{a ∈ A | 2 • a = 2 • x} :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun a x => 2 • a = 2 • x)
    _ ≤ ∑ _x : G, #{h : H | 2 • h = 0} := sum_le_sum fun x _ => hf.card_filter_two_nsmul_le hinj x
    _ = Fintype.card G * #{h : H | 2 • h = 0} := by rw [sum_const, card_univ, smul_eq_mul]

/-- An injective Freiman homomorphism of order 2 on `A` maps a line `b, b + d, b + 2 • d` of `A`
with `3 • d = 0` into one coset of the 3-torsion of `H`. So `H` has at least as many elements with
`3 • h = 0` as there are such lines (with direction, `d = 0` included) through one point `b` of
`A`. In particular, if `A` holds a coset of a subgroup `K` of exponent 3, then
`|K| ≤ |H[3]|`. -/
theorem _root_.IsAddFreimanHom.card_filter_three_nsmul_le [Fintype G] [DecidableEq G] [Fintype H]
    [DecidableEq H] (hf : IsAddFreimanHom 2 (A : Set G) B f) (hinj : Set.InjOn f A) {b : G}
    (hb : b ∈ A) :
    #{d : G | 3 • d = 0 ∧ b + d ∈ A ∧ b + 2 • d ∈ A} ≤ #{h : H | 3 • h = 0} := by
  refine card_le_card_of_injOn (fun d => f (b + d) - f b) (fun d hd => ?_) (fun d hd e he h => ?_)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hd ⊢
    obtain ⟨h3, h1, h2⟩ := hd
    have e1 := hf.add_eq_add hb hb h1 h2 (by
      calc b + b = b + b + 3 • d := by rw [h3, add_zero]
        _ = b + d + (b + 2 • d) := by abel)
    have e2 := hf.add_eq_add h1 h1 hb h2 (by abel)
    have : 3 • (f (b + d) - f b) = (f (b + d) + f (b + d) - (f b + f (b + 2 • d))) -
        (f b + f b - (f (b + d) + f (b + 2 • d))) := by abel
    rw [this, e1, e2, sub_self, sub_self, sub_self]
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hd he
    exact add_left_cancel (hinj hd.2.1 he.2.1 (sub_left_injective h))

end Freiman
