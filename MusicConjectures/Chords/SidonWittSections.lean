module

public import KnownResults.Combinatorics.Additive.SidonClocksOfFour
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Tactic.Ring

/-!
# Quadratic sections of `W₂(F) × V × W` that are Sidon sets

For a finite field `F` of characteristic two and elementary abelian `2`-groups `V`, `W`, the group
`WittTwo F × V × W` has order `|F|² |V| |W|`. When `V = W = F`, it is isomorphic to
`(ℤ / 4) ^ a × (ℤ / 2) ^ (2 a)` (`|F| = 2 ^ a`, order `n = |F| ^ 4`).

A *section* takes the form `z = (x, y) ↦ (⟨x, g z⟩, y, h z)`. When `g` and `h` are quadratic
(meaning `g 0 = 0`, `h 0 = 0`, and `g (u + v) = g u + g v + Bg u v`,
`h (u + v) = h u + h v + Bh u v` for symmetric biadditive polarisations `Bg`, `Bh`), the section
has a clean exact criterion for being a Babai–Sós Sidon set:

* `WittTwo.isBabaiSosSidon_sectionFinset_iff`: the section is a Babai–Sós Sidon set if and only if
  `Bg z₁ z₂ + z₁.1 * z₂.1 ≠ 0 ∨ Bh z₁ z₂ ≠ 0` for all nonzero distinct `z₁, z₂ : F × V`.
* `WittTwo.isBabaiSosSidon_sectionY3Y5`: for any finite field `F` of characteristic two with
  `r ^ 2 + r + 1 ≠ 0` and `w ^ 2 + w ≠ r / (r ^ 2 + r + 1)` for all `r ≠ 0, 1` and `w`, the section
  `g (x, y) = y ^ 3`, `h (x, y) = y ^ 5 + x ^ 2 * y ^ 2` is a Babai–Sós Sidon set of `|F| ^ 2 = √n`
  elements in `WittTwo F × F × F`.
* `WittTwo.exists_isBabaiSosSidon_pi_zmod_four_three_prod_two_six`: instantiating at `F₈` gives a
  Babai–Sós Sidon set of `64` elements in `(ℤ / 4) ^ 3 × (ℤ / 2) ^ 6`.

## Sources

* `notes/problems/green31-sidon-open-region.md` and `scripts/sidon_witt_sections.py` (the
  polarisation criterion, the formula `(x, y ^ 3, y, y ^ 5 + x ^ 2 y ^ 2)`, and the trace reason
  for `F₈`).
-/

@[expose] public section

open Finset

namespace WittTwo

section General

/-- A section point `(⟨x, g (x, y)⟩, y, h (x, y))` of `WittTwo F × V × W`. -/
def sectionPt {F V W : Type*} (g : F × V → F) (h : F × V → W) (z : F × V) :
    WittTwo F × V × W :=
  (⟨z.1, g z⟩, z.2, h z)

theorem sectionPt_injective {F V W : Type*} (g : F × V → F) (h : F × V → W) :
    Function.Injective (sectionPt g h) := by
  intro z₁ z₂ heq
  exact Prod.ext (congrArg (fun p => p.1.fst) heq) (congrArg (fun p => p.2.1) heq)

/-- The image of `sectionPt g h` over all of `F × V`. -/
def sectionFinset {F V W : Type*} [Fintype F] [Fintype V] [DecidableEq F] [DecidableEq V]
    [DecidableEq W] (g : F × V → F) (h : F × V → W) : Finset (WittTwo F × V × W) :=
  univ.image (sectionPt g h)

theorem card_sectionFinset {F V W : Type*} [Fintype F] [Fintype V] [DecidableEq F] [DecidableEq V]
    [DecidableEq W] (g : F × V → F) (h : F × V → W) :
    #(sectionFinset g h) = Fintype.card F * Fintype.card V := by
  rw [sectionFinset, card_image_of_injective _ (sectionPt_injective g h), card_univ,
    Fintype.card_prod]

private theorem eq_of_add_eq_zero_of_two {A : Type*} [AddCommGroup A]
    (h2 : ∀ x : A, x + x = 0) {a b : A} (h : a + b = 0) : a = b := by
  calc a = a + 0 := (add_zero a).symm
    _ = a + (b + b) := by rw [h2 b]
    _ = (a + b) + b := (add_assoc a b b).symm
    _ = b := by rw [h, zero_add]

private theorem biadd_diff {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hA2 : ∀ x : A, x + x = 0) (hB2 : ∀ y : B, y + y = 0)
    (q : A → B) (Bq : A → A → B)
    (hq : ∀ u v, q (u + v) = q u + q v + Bq u v)
    (haddR : ∀ u v₁ v₂, Bq u (v₁ + v₂) = Bq u v₁ + Bq u v₂)
    {z₁ z₂ z₃ z₄ : A} (hsum : z₁ + z₂ = z₃ + z₄) :
    (q z₁ + q z₂) + (q z₃ + q z₄) = Bq (z₁ + z₃) (z₁ + z₄) := by
  set d := z₁ + z₃
  set e := z₁ + z₄
  have hz3 : z₃ = z₁ + d := by
    symm
    calc z₁ + (z₁ + z₃) = (z₁ + z₁) + z₃ := (add_assoc _ _ _).symm
      _ = z₃ := by rw [hA2 z₁, zero_add]
  have hz4 : z₄ = z₁ + e := by
    symm
    calc z₁ + (z₁ + z₄) = (z₁ + z₁) + z₄ := (add_assoc _ _ _).symm
      _ = z₄ := by rw [hA2 z₁, zero_add]
  have hz2 : z₂ = z₁ + (d + e) := by
    have h1 : z₁ + z₂ + z₁ = z₃ + z₄ + z₁ := congrArg (· + z₁) hsum
    have h2 : z₁ + z₂ + z₁ = z₂ := by
      rw [add_comm (z₁ + z₂) z₁, ← add_assoc, hA2 z₁, zero_add]
    have h3 : z₃ + z₄ + z₁ = z₁ + (d + e) := by
      rw [hz3, hz4]
      calc (z₁ + d) + (z₁ + e) + z₁
          = (z₁ + z₁) + z₁ + (d + e) := by abel
        _ = z₁ + (d + e) := by rw [hA2 z₁, zero_add]
    rw [← h2, h1, h3]
  have h12 : q z₁ + q z₂ = q (d + e) + Bq z₁ (d + e) := by
    rw [hz2, hq z₁ (d + e)]
    calc q z₁ + (q z₁ + q (d + e) + Bq z₁ (d + e))
        = (q z₁ + q z₁) + (q (d + e) + Bq z₁ (d + e)) := by abel
      _ = q (d + e) + Bq z₁ (d + e) := by rw [hB2 (q z₁), zero_add]
  have h34 : q z₃ + q z₄ = q d + q e + (Bq z₁ d + Bq z₁ e) := by
    rw [hz3, hz4, hq z₁ d, hq z₁ e]
    calc (q z₁ + q d + Bq z₁ d) + (q z₁ + q e + Bq z₁ e)
        = (q z₁ + q z₁) + (q d + q e + (Bq z₁ d + Bq z₁ e)) := by abel
      _ = q d + q e + (Bq z₁ d + Bq z₁ e) := by rw [hB2 (q z₁), zero_add]
  rw [h12, h34, hq d e, haddR z₁ d e]
  calc (q d + q e + Bq d e + (Bq z₁ d + Bq z₁ e)) + (q d + q e + (Bq z₁ d + Bq z₁ e))
      = Bq d e + ((q d + q d) + (q e + q e) + (Bq z₁ d + Bq z₁ d) + (Bq z₁ e + Bq z₁ e)) := by
        abel
    _ = Bq d e := by simp [hB2]

variable {F V W : Type*} [Field F] [CharP F 2]
  [AddCommGroup V] [AddCommGroup W]

private theorem char2_carry_eq {z₁ z₂ z₃ z₄ : F} (h : z₁ + z₂ = z₃ + z₄) :
    z₁ * z₂ + z₃ * z₄ = (z₁ + z₃) * (z₁ + z₄) := by
  have hF2 : ∀ x : F, x + x = 0 := CharTwo.add_self_eq_zero
  have hz2 : z₂ = z₁ + z₃ + z₄ := by
    calc z₂ = (z₁ + z₁) + z₂ := by rw [hF2 z₁, zero_add]
      _ = z₁ + (z₁ + z₂) := add_assoc _ _ _
      _ = z₁ + (z₃ + z₄) := by rw [h]
      _ = z₁ + z₃ + z₄ := (add_assoc _ _ _).symm
  rw [hz2]
  apply eq_of_add_eq_zero_of_two hF2
  have : z₁ * (z₁ + z₃ + z₄) + z₃ * z₄ + (z₁ + z₃) * (z₁ + z₄) = 0 := by
    ring_nf
    simp [CharTwo.two_eq_zero]
  exact this

/-- **Exact criterion for quadratic sections.** A quadratic section `z ↦ (⟨z.1, g z⟩, z.2, h z)`
of `WittTwo F × V × W` (with `F` of characteristic two and `V`, `W` of exponent dividing two) is a
Babai–Sós Sidon set if and only if `Bg z₁ z₂ + z₁.1 * z₂.1 ≠ 0 ∨ Bh z₁ z₂ ≠ 0` for all nonzero
distinct `z₁, z₂ : F × V`. -/
theorem isBabaiSosSidon_sectionFinset_iff
    [Fintype F] [Fintype V] [DecidableEq F] [DecidableEq V] [DecidableEq W]
    (hV2 : ∀ v : V, v + v = 0) (hW2 : ∀ w : W, w + w = 0)
    (g : F × V → F) (h : F × V → W)
    (Bg : F × V → F × V → F) (Bh : F × V → F × V → W)
    (hg : ∀ u v, g (u + v) = g u + g v + Bg u v)
    (hh : ∀ u v, h (u + v) = h u + h v + Bh u v)
    (hBgR : ∀ u v₁ v₂, Bg u (v₁ + v₂) = Bg u v₁ + Bg u v₂)
    (hBhR : ∀ u v₁ v₂, Bh u (v₁ + v₂) = Bh u v₁ + Bh u v₂) :
    (sectionFinset g h).IsBabaiSosSidon ↔
      ∀ z₁ z₂ : F × V, z₁ ≠ 0 → z₂ ≠ 0 → z₁ ≠ z₂ →
        Bg z₁ z₂ + z₁.1 * z₂.1 ≠ 0 ∨ Bh z₁ z₂ ≠ 0 := by
  have hFV2 : ∀ z : F × V, z + z = 0 := fun z => Prod.ext (CharTwo.add_self_eq_zero z.1) (hV2 z.2)
  have hF2 : ∀ x : F, x + x = 0 := CharTwo.add_self_eq_zero
  have hsum_eq : ∀ z₁ z₂ z₃ z₄ : F × V,
      sectionPt g h z₁ + sectionPt g h z₂ = sectionPt g h z₃ + sectionPt g h z₄ ↔
        z₁ + z₂ = z₃ + z₄ ∧
          Bg (z₁ + z₃) (z₁ + z₄) + (z₁ + z₃).1 * (z₁ + z₄).1 = 0 ∧
          Bh (z₁ + z₃) (z₁ + z₄) = 0 := by
    intro z₁ z₂ z₃ z₄
    constructor
    · intro heq
      have h1 : z₁.1 + z₂.1 = z₃.1 + z₄.1 := congrArg (fun p => p.1.fst) heq
      have h2 : z₁.2 + z₂.2 = z₃.2 + z₄.2 := congrArg (fun p => p.2.1) heq
      have hsum : z₁ + z₂ = z₃ + z₄ := Prod.ext h1 h2
      have hcg : g z₁ + g z₂ + z₁.1 * z₂.1 = g z₃ + g z₄ + z₃.1 * z₄.1 :=
        congrArg (fun p => p.1.snd) heq
      have hch : h z₁ + h z₂ = h z₃ + h z₄ := congrArg (fun p => p.2.2) heq
      have hdg := biadd_diff hFV2 hF2 g Bg hg hBgR hsum
      have hdh := biadd_diff hFV2 hW2 h Bh hh hBhR hsum
      have hcarry : z₁.1 * z₂.1 + z₃.1 * z₄.1 = (z₁ + z₃).1 * (z₁ + z₄).1 := char2_carry_eq h1
      refine ⟨hsum, ?_, ?_⟩
      · have h0 : (g z₁ + g z₂ + z₁.1 * z₂.1) + (g z₃ + g z₄ + z₃.1 * z₄.1) = 0 := by
          rw [hcg, hF2]
        rw [← hdg, ← hcarry]
        calc (g z₁ + g z₂) + (g z₃ + g z₄) + (z₁.1 * z₂.1 + z₃.1 * z₄.1)
            = (g z₁ + g z₂ + z₁.1 * z₂.1) + (g z₃ + g z₄ + z₃.1 * z₄.1) := by abel
          _ = 0 := h0
      · rw [← hdh, hch, hW2]
    · rintro ⟨hsum, hcg0, hch0⟩
      have hdg := biadd_diff hFV2 hF2 g Bg hg hBgR hsum
      have hdh := biadd_diff hFV2 hW2 h Bh hh hBhR hsum
      have h1 : z₁.1 + z₂.1 = z₃.1 + z₄.1 := congrArg Prod.fst hsum
      have h2 : z₁.2 + z₂.2 = z₃.2 + z₄.2 := congrArg Prod.snd hsum
      have hcarry : z₁.1 * z₂.1 + z₃.1 * z₄.1 = (z₁ + z₃).1 * (z₁ + z₄).1 := char2_carry_eq h1
      have hcg : g z₁ + g z₂ + z₁.1 * z₂.1 = g z₃ + g z₄ + z₃.1 * z₄.1 := by
        apply eq_of_add_eq_zero_of_two hF2
        rw [← hdg, ← hcarry] at hcg0
        calc (g z₁ + g z₂ + z₁.1 * z₂.1) + (g z₃ + g z₄ + z₃.1 * z₄.1)
            = (g z₁ + g z₂) + (g z₃ + g z₄) + (z₁.1 * z₂.1 + z₃.1 * z₄.1) := by abel
          _ = 0 := hcg0
      have hch : h z₁ + h z₂ = h z₃ + h z₄ := by
        apply eq_of_add_eq_zero_of_two hW2
        rw [← hdh] at hch0
        exact hch0
      refine Prod.ext (WittTwo.ext h1 hcg) (Prod.ext h2 hch)
  constructor
  · intro hS u v hu hv huv
    by_contra hcon
    push Not at hcon
    have heq : sectionPt g h 0 + sectionPt g h (u + v) =
        sectionPt g h u + sectionPt g h v := by
      rw [hsum_eq]
      refine ⟨by simp, ?_, ?_⟩
      · simpa using hcon.1
      · simpa using hcon.2
    have hmem : ∀ z : F × V, sectionPt g h z ∈ sectionFinset g h :=
      fun z => mem_image_of_mem _ (mem_univ z)
    rcases hS _ (hmem 0) _ (hmem (u + v)) _ (hmem u) _ (hmem v) heq with
      ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hu (sectionPt_injective g h h1).symm
    · exact hv (sectionPt_injective g h h1).symm
    · exact huv (eq_of_add_eq_zero_of_two hFV2 (sectionPt_injective g h h1).symm)
  · intro hC
    simp only [Finset.IsBabaiSosSidon, sectionFinset, forall_mem_image]
    intro z₁ _ z₂ _ z₃ _ z₄ _ heq
    obtain ⟨hsum, hcg, hch⟩ := (hsum_eq z₁ z₂ z₃ z₄).1 heq
    by_cases h13 : z₁ + z₃ = 0
    · have e13 : z₁ = z₃ := eq_of_add_eq_zero_of_two hFV2 h13
      subst e13
      exact .inl ⟨rfl, congrArg (sectionPt g h) (add_left_cancel hsum)⟩
    by_cases h14 : z₁ + z₄ = 0
    · have e14 : z₁ = z₄ := eq_of_add_eq_zero_of_two hFV2 h14
      subst e14
      exact .inr (.inl ⟨rfl, congrArg (sectionPt g h)
        (add_left_cancel (by rwa [add_comm z₃] at hsum))⟩)
    by_cases hde : z₁ + z₃ = z₁ + z₄
    · have e34 : z₃ = z₄ := add_left_cancel hde
      subst e34
      have h12 : z₁ + z₂ = 0 := by rwa [hFV2 z₃] at hsum
      exact .inr (.inr ⟨congrArg (sectionPt g h) (eq_of_add_eq_zero_of_two hFV2 h12), rfl⟩)
    · exfalso
      rcases hC (z₁ + z₃) (z₁ + z₄) h13 h14 hde with h' | h'
      · exact h' hcg
      · exact h' hch

/-- **The section `g = y ^ 3, h = y ^ 5 + x ^ 2 y ^ 2` of `WittTwo F × F × F`.** Over any finite
field `F` of characteristic two where `r ^ 2 + r + 1 ≠ 0` and `w ^ 2 + w ≠ r / (r ^ 2 + r + 1)`
for all `r ≠ 0, 1` and `w` (for instance `F₈`, where `Tr(r / (r ^ 2 + r + 1)) = 1`), this section
is a Babai–Sós Sidon set of `|F| ^ 2` elements. -/
theorem isBabaiSosSidon_sectionY3Y5 [Fintype F] [DecidableEq F]
    (hno3 : ∀ r : F, r ^ 2 + r + 1 ≠ 0)
    (hquad : ∀ r w : F, r ≠ 0 → r ≠ 1 → w ^ 2 + w ≠ r / (r ^ 2 + r + 1)) :
    (sectionFinset (fun z : F × F => z.2 ^ 3)
      (fun z : F × F => z.2 ^ 5 + z.1 ^ 2 * z.2 ^ 2)).IsBabaiSosSidon := by
  have hF2 : ∀ x : F, x + x = 0 := CharTwo.add_self_eq_zero
  have hsq_add : ∀ a b : F, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    apply eq_of_add_eq_zero_of_two hF2; ring_nf; simp [CharTwo.two_eq_zero]
  rw [isBabaiSosSidon_sectionFinset_iff hF2 hF2
    (fun z : F × F => z.2 ^ 3)
    (fun z : F × F => z.2 ^ 5 + z.1 ^ 2 * z.2 ^ 2)
    (fun u v : F × F => u.2 * v.2 * (u.2 + v.2))
    (fun u v : F × F => u.2 * v.2 * (u.2 ^ 3 + v.2 ^ 3) + (u.1 * v.2 + v.1 * u.2) ^ 2)]
  · intro z₁ z₂ hz1 hz2 hz12
    by_contra hcon
    push Not at hcon
    rcases z₁ with ⟨x₁, y₁⟩
    rcases z₂ with ⟨x₂, y₂⟩
    rcases hcon with ⟨hg, hh⟩
    simp only at hg hh
    have hprod : y₁ * y₂ * (y₁ + y₂) = x₁ * x₂ := eq_of_add_eq_zero_of_two hF2 hg
    have hsq : y₁ * y₂ * (y₁ ^ 3 + y₂ ^ 3) = (x₁ * y₂ + x₂ * y₁) ^ 2 :=
      eq_of_add_eq_zero_of_two hF2 hh
    by_cases hy1 : y₁ = 0
    · subst hy1
      have hx1 : x₁ ≠ 0 := fun hx => hz1 (Prod.ext hx rfl)
      have hx2 : x₂ = 0 := (mul_eq_zero.1 (by simpa using hprod.symm)).resolve_left hx1
      have hy2 : y₂ ≠ 0 := fun hy => hz2 (Prod.ext hx2 hy)
      have : (x₁ * y₂) ^ 2 = 0 := by simpa [hx2] using hsq.symm
      exact (mul_ne_zero hx1 hy2) (eq_zero_of_pow_eq_zero this)
    by_cases hy2 : y₂ = 0
    · subst hy2
      have hx2 : x₂ ≠ 0 := fun hx => hz2 (Prod.ext hx rfl)
      have hx1 : x₁ = 0 := (mul_eq_zero.1 (by simpa using hprod.symm)).resolve_right hx2
      have : (x₂ * y₁) ^ 2 = 0 := by simpa [hx1] using hsq.symm
      exact (mul_ne_zero hx2 hy1) (eq_zero_of_pow_eq_zero this)
    by_cases hy12 : y₁ = y₂
    · subst hy12
      have h0 : (x₁ + x₂) * y₁ = 0 := eq_zero_of_pow_eq_zero (n := 2) (by
        simpa [add_mul, hF2] using hsq.symm)
      have hx12 : x₁ = x₂ :=
        eq_of_add_eq_zero_of_two hF2 ((mul_eq_zero.1 h0).resolve_right hy1)
      exact hz12 (Prod.ext hx12 rfl)
    · set r : F := y₂ / y₁
      have hr0 : r ≠ 0 := div_ne_zero hy2 hy1
      have hr1 : r ≠ 1 := fun h => hy12 ((div_eq_one_iff_eq hy1).1 h).symm
      have hden : r ^ 2 + r + 1 ≠ 0 := hno3 r
      set S : F := x₁ * y₂ + x₂ * y₁
      have hS2 : S ^ 2 = y₁ * y₂ * (y₁ ^ 3 + y₂ ^ 3) := hsq.symm
      have hy3 : y₁ ^ 3 + y₂ ^ 3 = (y₁ + y₂) * (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2) := by
        apply eq_of_add_eq_zero_of_two hF2; ring_nf; simp [CharTwo.two_eq_zero]
      have hfact : y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2 ≠ 0 := by
        intro h0
        apply hden
        have : y₁ ^ 2 * (r ^ 2 + r + 1) = y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2 := by
          simp only [r]; field_simp [hy1]; ring
        exact (mul_eq_zero.1 (by rwa [h0] at this)).resolve_left (pow_ne_zero 2 hy1)
      have h12 : y₁ + y₂ ≠ 0 := fun h => hy12 (eq_of_add_eq_zero_of_two hF2 h)
      have hS_ne : S ≠ 0 := by
        intro h0
        have : y₁ * y₂ * ((y₁ + y₂) * (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2)) = 0 := by
          rw [← hy3, ← hS2, h0]; ring
        exact (mul_ne_zero (mul_ne_zero hy1 hy2) (mul_ne_zero h12 hfact)) this
      have hP : (x₁ * y₂) * (x₂ * y₁) = y₁ ^ 2 * y₂ ^ 2 * (y₁ + y₂) := by
        calc (x₁ * y₂) * (x₂ * y₁) = (x₁ * x₂) * (y₁ * y₂) := by ring
          _ = (y₁ * y₂ * (y₁ + y₂)) * (y₁ * y₂) := by rw [← hprod]
          _ = y₁ ^ 2 * y₂ ^ 2 * (y₁ + y₂) := by ring
      set w : F := (x₁ * y₂) / S
      have hw : w ^ 2 + w = (x₁ * y₂) * (x₂ * y₁) / S ^ 2 := by
        simp only [w]
        field_simp [hS_ne]
        apply eq_of_add_eq_zero_of_two hF2
        simp only [S]; ring_nf; simp [CharTwo.two_eq_zero]
      have hrat : (x₁ * y₂) * (x₂ * y₁) / S ^ 2 = r / (r ^ 2 + r + 1) := by
        rw [hP, hS2, hy3]
        simp only [r]
        field_simp [hy1, hy2, h12, hfact, hden]
        ring
      exact hquad r w hr0 hr1 (hw.trans hrat)
  · intro u v
    apply eq_of_add_eq_zero_of_two hF2; dsimp; ring_nf
    simp [CharTwo.two_eq_zero, (by rw [show (4 : F) = 2 * 2 by norm_num, CharTwo.two_eq_zero, mul_zero] : (4 : F) = 0)]
  · intro u v
    apply eq_of_add_eq_zero_of_two hF2; dsimp; ring_nf
    simp [CharTwo.two_eq_zero,
      (by rw [show (6 : F) = 2 * 3 by norm_num, CharTwo.two_eq_zero, zero_mul] : (6 : F) = 0),
      (by rw [show (10 : F) = 2 * 5 by norm_num, CharTwo.two_eq_zero, zero_mul] : (10 : F) = 0)]
  · intro u v₁ v₂
    apply eq_of_add_eq_zero_of_two hF2; dsimp; ring_nf; simp [CharTwo.two_eq_zero]
  · intro u v₁ v₂
    apply eq_of_add_eq_zero_of_two hF2; dsimp; ring_nf
    simp [CharTwo.two_eq_zero,
      (by rw [show (4 : F) = 2 * 2 by norm_num, CharTwo.two_eq_zero, zero_mul] : (4 : F) = 0),
      (by rw [show (6 : F) = 2 * 3 by norm_num, CharTwo.two_eq_zero, zero_mul] : (6 : F) = 0)]

end General

/-! ### Explicit instantiation at `F₈ = 𝔽₂[α] / (α³ + α + 1)` -/

/-- The field of `8` elements as `𝔽₂[α] / (α³ + α + 1)`, represented by `Bool` triples so kernel
reduction via `decide` is instantaneous. -/
@[ext]
private structure F8 where
  a : Bool
  b : Bool
  c : Bool
deriving DecidableEq

private def f8Equiv : F8 ≃ Bool × Bool × Bool where
  toFun x := (x.a, x.b, x.c)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Fintype F8 := Fintype.ofEquiv _ f8Equiv.symm

private def f8Add (x y : F8) : F8 := ⟨xor x.a y.a, xor x.b y.b, xor x.c y.c⟩

private def f8Mul (x y : F8) : F8 :=
  ⟨xor (x.a && y.a) (xor (x.b && y.c) (x.c && y.b)),
   xor (x.a && y.b) (xor (x.b && y.a) (xor (x.b && y.c) (xor (x.c && y.b) (x.c && y.c)))),
   xor (x.a && y.c) (xor (x.b && y.b) (xor (x.c && y.a) (x.c && y.c)))⟩

private def f8Inv (x : F8) : F8 :=
  let x2 := f8Mul x x
  let x4 := f8Mul x2 x2
  f8Mul x2 x4

private instance : Zero F8 := ⟨⟨false, false, false⟩⟩
private instance : One F8 := ⟨⟨true, false, false⟩⟩
private instance : Add F8 := ⟨f8Add⟩
private instance : Neg F8 := ⟨id⟩
private instance : Mul F8 := ⟨f8Mul⟩
private instance : Inv F8 := ⟨f8Inv⟩
private instance : Div F8 := ⟨fun x y => f8Mul x (f8Inv y)⟩

private instance : CommRing F8 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  neg_add_cancel := by decide
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide

private instance : Field F8 where
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := by decide
  inv_zero := by decide
  div_eq_mul_inv _ _ := rfl
  nnqsmul := _
  qsmul := _
  nnratCast_def _ := rfl
  ratCast_def _ := rfl

private instance : CharP F8 2 where
  cast_eq_zero_iff n := by
    have h2 : (2 : F8) = 0 := by decide
    have h1 : (1 : F8) ≠ 0 := by decide
    constructor
    · intro h
      by_contra hnd
      have hodd : n % 2 = 1 := by omega
      have hn : (n : F8) = ((n % 2 : ℕ) : F8) := by
        conv_lhs => rw [← Nat.div_add_mod n 2]
        push_cast [h2]
        simp
      rw [hodd, Nat.cast_one] at hn
      exact h1 (hn.symm.trans h)
    · rintro ⟨k, rfl⟩
      push_cast [h2]
      simp

private theorem f8_no3 : ∀ r : F8, f8Add (f8Add (f8Mul r r) r) 1 ≠ 0 := by decide

private theorem f8_quad : ∀ r w : F8, r ≠ 0 → r ≠ 1 →
    f8Add (f8Mul w w) w ≠ f8Mul r (f8Inv (f8Add (f8Add (f8Mul r r) r) 1)) := by decide

private theorem f8_card : Fintype.card F8 = 8 := by decide

private def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem boolToZMod2_xor (x y : Bool) :
    boolToZMod2 (xor x y) = boolToZMod2 x + boolToZMod2 y := by
  cases x <;> cases y <;> decide

private theorem boolToZMod2_inj : Function.Injective boolToZMod2 := by
  intro x y h; cases x <;> cases y <;> simp_all [boolToZMod2]

private theorem boolToZMod2_surj : Function.Surjective boolToZMod2 := by
  intro z; fin_cases z
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

private noncomputable def f8AddEquivPi : F8 ≃+ (Fin 3 → ZMod 2) :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun x : F8 => fun i : Fin 3 =>
      match i with
      | 0 => boolToZMod2 x.a
      | 1 => boolToZMod2 x.b
      | 2 => boolToZMod2 x.c)
      (by intro x y; ext i; fin_cases i <;> exact boolToZMod2_xor _ _))
    ⟨by
      intro x y h
      exact F8.ext (boolToZMod2_inj (congrFun h 0))
        (boolToZMod2_inj (congrFun h 1)) (boolToZMod2_inj (congrFun h 2)),
     by
      intro v
      obtain ⟨a, ha⟩ := boolToZMod2_surj (v 0)
      obtain ⟨b, hb⟩ := boolToZMod2_surj (v 1)
      obtain ⟨c, hc⟩ := boolToZMod2_surj (v 2)
      exact ⟨⟨a, b, c⟩, by ext i; fin_cases i <;> assumption⟩⟩

private noncomputable def f8ProdAddEquivPi : F8 × F8 ≃+ (Fin 6 → ZMod 2) :=
  (f8AddEquivPi.prodCongr f8AddEquivPi).trans
    (AddEquiv.ofBijective
      (AddMonoidHom.mk' (fun p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) =>
        fun i : Fin 6 => if h : i.val < 3 then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - 3, by omega⟩)
        (by
          intro p q; ext i
          change (if h : i.val < 3 then (p + q).1 ⟨i.val, h⟩ else (p + q).2 ⟨i.val - 3, by omega⟩) =
            (if h : i.val < 3 then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - 3, by omega⟩) +
            (if h : i.val < 3 then q.1 ⟨i.val, h⟩ else q.2 ⟨i.val - 3, by omega⟩)
          split_ifs <;> rfl))
      ⟨by
        intro p q h
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · have := congrFun h ⟨i.val, by omega⟩; simpa [i.isLt] using this
        · have := congrFun h ⟨i.val + 3, by omega⟩
          simpa [show ¬ (i.val + 3 < 3) by omega] using this,
       by
        intro v
        refine ⟨(fun i => v ⟨i.val, by omega⟩, fun i => v ⟨i.val + 3, by omega⟩), ?_⟩
        ext i
        change (if h : i.val < 3 then v ⟨i.val, by omega⟩ else v ⟨i.val - 3 + 3, by omega⟩) = v i
        split_ifs with h
        · rfl
        · congr 1; ext; dsimp; omega⟩)

/-- **A Babai–Sós Sidon set of `64 = √n` elements in `(ℤ / 4) ^ 3 × (ℤ / 2) ^ 6`**, from the
section `(x, y ^ 3, y, y ^ 5 + x ^ 2 y ^ 2)` of `WittTwo F₈ × F₈ × F₈`. -/
theorem exists_isBabaiSosSidon_pi_zmod_four_three_prod_two_six :
    ∃ S : Finset ((Fin 3 → ZMod 4) × (Fin 6 → ZMod 2)), S.IsBabaiSosSidon ∧ #S = 64 := by
  classical
  let : Module (ZMod 2) F8 := AddCommGroup.zmodModule (fun x : F8 => by
    rw [two_nsmul]; exact by revert x; decide)
  have hfin : Module.finrank (ZMod 2) F8 = 3 := by
    have hcard := Module.card_eq_pow_finrank (K := ZMod 2) (V := F8)
    rw [f8_card, ZMod.card] at hcard
    have : 2 ^ 3 = 2 ^ Module.finrank (ZMod 2) F8 := by norm_num; exact hcard
    exact (Nat.pow_right_injective (by norm_num : 1 < 2) this).symm
  let e1 : WittTwo F8 ≃+ (Fin 3 → ZMod 4) := (WittTwo.addEquivPiZModFour hfin).symm
  let e : WittTwo F8 × F8 × F8 ≃+ (Fin 3 → ZMod 4) × (Fin 6 → ZMod 2) :=
    e1.prodCongr f8ProdAddEquivPi
  have hno3' : ∀ r : F8, r ^ 2 + r + 1 ≠ 0 := by
    intro r; rw [sq]; exact f8_no3 r
  have hquad' : ∀ r w : F8, r ≠ 0 → r ≠ 1 → w ^ 2 + w ≠ r / (r ^ 2 + r + 1) := by
    intro r w hr0 hr1; rw [sq, sq, div_eq_mul_inv]; exact f8_quad r w hr0 hr1
  let S₀ := sectionFinset (fun z : F8 × F8 => z.2 ^ 3)
    (fun z : F8 × F8 => z.2 ^ 5 + z.1 ^ 2 * z.2 ^ 2)
  refine ⟨S₀.image e,
    (isBabaiSosSidon_sectionY3Y5 hno3' hquad').image_of_injective e e.injective, ?_⟩
  rw [card_image_of_injective _ e.injective, card_sectionFinset, f8_card]

end WittTwo
