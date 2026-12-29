module

public import MusicConjectures.Chords.SidonTwoOrbits

/-!
# Three-orbit Babai–Sós Sidon sets in `(ℤ / 8) ^ d` for every `d` with a suitable twist

`SidonThreeOrbits.lean` shows that `T* ∪ 5 T* ∪ 6 T*` is a Sidon set in the sense of Babai and Sós
in `(ℤ / 8) ^ d` for odd `d`, where `T*` is the Teichmüller set of the Galois ring of `8 ^ d`
elements without `0`. That set fails for even `d`. This file gives a second family, which does not
depend on the parity of `d`:

  `T* ∪ (1 + 4 c) T* ∪ 2 T*`,

of `3 · (2 ^ d - 1)` elements. In the Witt coordinates of `SidonTwoOrbits.WittEight` over the field
`F` of `2 ^ d` elements, the three orbits are `(t, 0, 0)`, `(t, 0, γ t ^ 4)` and `(0, t, 0)` for
`t ≠ 0`, where `γ ∈ F` is the fourth power of the residue of `c`. The set is a Sidon set in the
sense of Babai and Sós as soon as `γ ≠ 0` and

* `γ a ^ 2 + a b + γ b ^ 2 ≠ 0` for `a, b ≠ 0` (that is, `x ^ 2 + x + γ ^ 2` has no root in `F`:
  `γ` has absolute trace `1`);
* `γ a ^ 4 + a ^ 3 b + a b ^ 3 ≠ 0` for `a, b ≠ 0` (that is, `x ^ 3 + x + γ` has no root in `F`).

The existence of such a `γ` is not proved in Lean. The program
`scripts/sidon_three_orbits_twist.py` counts them: none for `d = 2, 3`, and
4, 6, 12, 22, 32, 90, 180, 342, 696 for `d = 4, …, 12`, near `2 ^ d / 6`. For even `d ≥ 4` the
note `notes/problems/green31-above-cube-root.md` proves on paper that one exists: `γ = w + 1 / w`
for a suitable `w` that is not a cube.

## Main statements

* `SidonTwoOrbits.WittEight.isBabaiSosSidon_twistOrbitFinset`: the three orbits form a Sidon set
  in the sense of Babai and Sós, under the conditions above;
* `SidonTwoOrbits.WittEight.card_twistOrbitFinset`: it has `3 · (|F| - 1)` elements;
* `SidonTwoOrbits.exists_isBabaiSosSidon_pi_zmod_eight_of_twist`: given such a `γ` in the field of
  `2 ^ d` elements, a Sidon set in the sense of Babai and Sós of `3 · (2 ^ d - 1)` elements in
  `(ℤ / 8) ^ d`.

## Sources

* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114, Definition 1.1 p. 102 (the notion of Sidon set).
* `notes/problems/green31-above-cube-root.md`, "The other direction" (the list of all unions of
  three orbits for `d ≤ 7`, where this family was read off).
-/

@[expose] public section

open Finset

namespace SidonTwoOrbits

namespace WittEight

/-- The three-orbit set `{(t, 0, 0)} ∪ {(t, 0, γ t ^ 4)} ∪ {(0, t, 0)}`, `t ≠ 0`, in
`WittEight F` (that is `T* ∪ (1 + 4 c) T* ∪ 2 T*`). -/
def twistOrbitFinset (F : Type*) [Field F] [Fintype F] [DecidableEq F] (γ : F) :
    Finset (WittEight F) :=
  ((univ.erase 0).image fun t : F => WittEight.mk t 0 0) ∪
  ((univ.erase 0).image fun t : F => WittEight.mk t 0 (γ * t ^ 4)) ∪
  ((univ.erase 0).image fun t : F => WittEight.mk 0 t 0)

/-- The three-orbit set has `3 (|F| - 1)` elements. -/
theorem card_twistOrbitFinset (F : Type*) [Field F] [Fintype F] [DecidableEq F] {γ : F}
    (hγ : γ ≠ 0) : #(twistOrbitFinset F γ) = 3 * (Fintype.card F - 1) := by
  have hA : #((univ.erase 0).image fun t : F => WittEight.mk t 0 0) = Fintype.card F - 1 := by
    have hinj : Function.Injective fun t : F => WittEight.mk t 0 0 :=
      fun _ _ h => congrArg c0 h
    rw [card_image_of_injective _ hinj, card_erase_of_mem (mem_univ 0), card_univ]
  have hB : #((univ.erase 0).image fun t : F => WittEight.mk t 0 (γ * t ^ 4)) =
      Fintype.card F - 1 := by
    have hinj : Function.Injective fun t : F => WittEight.mk t 0 (γ * t ^ 4) :=
      fun _ _ h => congrArg c0 h
    rw [card_image_of_injective _ hinj, card_erase_of_mem (mem_univ 0), card_univ]
  have hC : #((univ.erase 0).image fun t : F => WittEight.mk 0 t 0) = Fintype.card F - 1 := by
    have hinj : Function.Injective fun t : F => WittEight.mk 0 t 0 :=
      fun _ _ h => congrArg c1 h
    rw [card_image_of_injective _ hinj, card_erase_of_mem (mem_univ 0), card_univ]
  have hAB : Disjoint ((univ.erase 0).image fun t : F => WittEight.mk t 0 0)
      ((univ.erase 0).image fun t : F => WittEight.mk t 0 (γ * t ^ 4)) := by
    refine Finset.disjoint_left.2 fun p hp hq => ?_
    obtain ⟨_, _, rfl⟩ := mem_image.1 hp
    obtain ⟨u, hu, hEq⟩ := mem_image.1 hq
    have h : γ * u ^ 4 = 0 := congrArg c2 hEq
    rcases mul_eq_zero.1 h with h | h
    · exact hγ h
    · exact (mem_erase.1 hu).1 (eq_zero_of_pow_eq_zero h)
  have hABC : Disjoint (((univ.erase 0).image fun t : F => WittEight.mk t 0 0) ∪
      ((univ.erase 0).image fun t : F => WittEight.mk t 0 (γ * t ^ 4)))
      ((univ.erase 0).image fun t : F => WittEight.mk 0 t 0) := by
    refine Finset.disjoint_left.2 fun p hp hq => ?_
    obtain ⟨_, _, rfl⟩ := mem_image.1 hq
    rcases mem_union.1 hp with hp | hp
    · obtain ⟨t, ht, hEq⟩ := mem_image.1 hp
      have h : t = 0 := congrArg c0 hEq
      exact (mem_erase.1 ht).1 h
    · obtain ⟨t, ht, hEq⟩ := mem_image.1 hp
      have h : t = 0 := congrArg c0 hEq
      exact (mem_erase.1 ht).1 h
  rw [twistOrbitFinset, card_union_of_disjoint hABC, card_union_of_disjoint hAB, hA, hB, hC]
  omega

/-- In characteristic `2`, if `a + b = c + d` with `a, c ∈ {0, x}` and `b, d ∈ {0, y}`, then the
two pairs match in order, or `x = y` and they match crosswise or inside each pair. -/
private theorem pair_cases {F : Type*} [Field F] [CharP F 2] {x y a b c d : F}
    (ha : a = 0 ∨ a = x) (hb : b = 0 ∨ b = y) (hc : c = 0 ∨ c = x) (hd : d = 0 ∨ d = y)
    (h : a + b = c + d) :
    (a = c ∧ b = d) ∨ (x = y ∧ a = d ∧ b = c) ∨ (x = y ∧ a = b ∧ c = d) := by
  by_cases hac : a = c
  · have hb' : a + b = a + d := by rw [h, hac]
    exact .inl ⟨hac, add_left_cancel hb'⟩
  by_cases hbd : b = d
  · have ha' : a + b = c + b := by rw [h, hbd]
    exact .inl ⟨add_right_cancel ha', hbd⟩
  have hax : a + c = x := by
    rcases ha with ha | ha <;> rcases hc with hc | hc
    · exact absurd (ha.trans hc.symm) hac
    · rw [ha, hc, zero_add]
    · rw [ha, hc, add_zero]
    · exact absurd (ha.trans hc.symm) hac
  have hby : b + d = y := by
    rcases hb with hb | hb <;> rcases hd with hd | hd
    · exact absurd (hb.trans hd.symm) hbd
    · rw [hb, hd, zero_add]
    · rw [hb, hd, add_zero]
    · exact absurd (hb.trans hd.symm) hbd
  have hxy : x = y := by
    apply CharTwo.add_eq_zero.1
    calc x + y = (a + c) + (b + d) := by rw [hax, hby]
      _ = (a + b) + (c + d) := by ring
      _ = (c + d) + (c + d) := by rw [h]
      _ = 0 := CharTwo.add_self_eq_zero _
  by_cases had : a = d
  · have hbc : a + b = a + c := by rw [h, had, add_comm]
    exact .inr (.inl ⟨hxy, had, add_left_cancel hbc⟩)
  · have hcd : c = d := by
      rcases ha with ha | ha <;> rcases hc with hc | hc <;> rcases hd with hd | hd
      · exact absurd (ha.trans hc.symm) hac
      · exact absurd (ha.trans hc.symm) hac
      · exact absurd (ha.trans hd.symm) had
      · rw [hc, hd, hxy]
      · rw [hc, hd]
      · exact absurd (ha.trans (hxy.trans hd.symm)) had
      · exact absurd (ha.trans hc.symm) hac
      · exact absurd (ha.trans hc.symm) hac
    have hab : a = b :=
      CharTwo.add_eq_zero.1 (by rw [h, hcd]; exact CharTwo.add_self_eq_zero d)
    exact .inr (.inr ⟨hxy, hab, hcd⟩)

/-- Equal sums of two elements of the first two orbits: the pairs are equal up to order, or each
pair is one element twice. -/
private theorem eq_of_add_eq_add_first {F : Type*} [Field F] [CharP F 2] {γ : F} (hγ : γ ≠ 0)
    {t₁ t₂ t₃ t₄ e₁ e₂ e₃ e₄ : F}
    (he₁ : e₁ = 0 ∨ e₁ = γ * t₁ ^ 4) (he₂ : e₂ = 0 ∨ e₂ = γ * t₂ ^ 4)
    (he₃ : e₃ = 0 ∨ e₃ = γ * t₃ ^ 4) (he₄ : e₄ = 0 ∨ e₄ = γ * t₄ ^ 4)
    (heq : WittEight.mk t₁ 0 e₁ + WittEight.mk t₂ 0 e₂ =
      WittEight.mk t₃ 0 e₃ + WittEight.mk t₄ 0 e₄) :
    (WittEight.mk t₁ 0 e₁ = WittEight.mk t₃ 0 e₃ ∧ WittEight.mk t₂ 0 e₂ = WittEight.mk t₄ 0 e₄) ∨
    (WittEight.mk t₁ 0 e₁ = WittEight.mk t₄ 0 e₄ ∧ WittEight.mk t₂ 0 e₂ = WittEight.mk t₃ 0 e₃) ∨
    (WittEight.mk t₁ 0 e₁ = WittEight.mk t₂ 0 e₂ ∧
      WittEight.mk t₃ 0 e₃ = WittEight.mk t₄ 0 e₄) := by
  have h2' : (2 : F) = 0 := CharTwo.two_eq_zero
  have h0r := congrArg c0 heq
  have h1r := congrArg c1 heq
  have hcr := congrArg c2 heq
  simp only [add_c0] at h0r
  simp only [add_c1] at h1r
  simp only [add_c2] at hcr
  have hsum : t₁ + t₂ = t₃ + t₄ := by linear_combination h0r
  have hprod : t₁ * t₂ = t₃ * t₄ := by linear_combination h1r
  have he : e₁ + e₂ = e₃ + e₄ := by
    linear_combination hcr - (t₁ + t₂) ^ 2 * hprod - t₃ * t₄ * (t₁ + t₂ + t₃ + t₄) * hsum
  have h4eq : γ * t₁ ^ 4 = γ * t₂ ^ 4 → t₁ = t₂ := by
    intro hxy
    have h4 : t₁ ^ 4 = t₂ ^ 4 := mul_left_cancel₀ hγ hxy
    have hz : (t₁ + t₂) ^ 4 = 0 := by
      linear_combination h4 +
        (2 * t₁ ^ 3 * t₂ + 3 * t₁ ^ 2 * t₂ ^ 2 + 2 * t₁ * t₂ ^ 3 + t₂ ^ 4) * h2'
    exact CharTwo.add_eq_zero.1 (eq_zero_of_pow_eq_zero hz)
  have hfac : (t₁ - t₃) * (t₁ - t₄) = 0 := by linear_combination t₁ * hsum - hprod
  rcases mul_eq_zero.1 hfac with h | h
  · have h13 : t₁ = t₃ := sub_eq_zero.1 h
    have h24 : t₂ = t₄ := by linear_combination hsum - h13
    rw [← h13] at he₃
    rw [← h24] at he₄
    rcases pair_cases he₁ he₂ he₃ he₄ he with ⟨a, b⟩ | ⟨hxy, a, b⟩ | ⟨hxy, a, b⟩
    · exact .inl ⟨by rw [h13, a], by rw [h24, b]⟩
    · have h12 := h4eq hxy
      exact .inr (.inl ⟨by rw [h12, h24, a], by rw [← h12, h13, b]⟩)
    · have h12 := h4eq hxy
      exact .inr (.inr ⟨by rw [h12, a], by rw [← h13, h12, h24, b]⟩)
  · have h14 : t₁ = t₄ := sub_eq_zero.1 h
    have h23 : t₂ = t₃ := by linear_combination hsum - h14
    have he' : e₁ + e₂ = e₄ + e₃ := by rw [he, add_comm]
    rw [← h14] at he₄
    rw [← h23] at he₃
    rcases pair_cases he₁ he₂ he₄ he₃ he' with ⟨a, b⟩ | ⟨hxy, a, b⟩ | ⟨hxy, a, b⟩
    · exact .inr (.inl ⟨by rw [h14, a], by rw [h23, b]⟩)
    · have h12 := h4eq hxy
      exact .inl ⟨by rw [h12, h23, a], by rw [← h12, h14, b]⟩
    · have h12 := h4eq hxy
      exact .inr (.inr ⟨by rw [h12, a], by rw [← h23, ← h12, h14, ← b]⟩)

/-- Two elements of the first two orbits and an element of each kind never have equal sums. -/
private theorem false_of_add_eq_add_third {F : Type*} [Field F] [CharP F 2] {γ : F}
    (Hq : ∀ a b : F, a ≠ 0 → b ≠ 0 → γ * a ^ 2 + a * b + γ * b ^ 2 ≠ 0)
    (Hc : ∀ a b : F, a ≠ 0 → b ≠ 0 → γ * a ^ 4 + a ^ 3 * b + a * b ^ 3 ≠ 0)
    {t u t' s e₁ e₂ e₃ : F} (ht : t ≠ 0) (hu : u ≠ 0) (ht' : t' ≠ 0)
    (he₁ : e₁ = 0 ∨ e₁ = γ * t ^ 4) (he₂ : e₂ = 0 ∨ e₂ = γ * u ^ 4)
    (he₃ : e₃ = 0 ∨ e₃ = γ * t' ^ 4)
    (heq : WittEight.mk t 0 e₁ + WittEight.mk u 0 e₂ =
      WittEight.mk t' 0 e₃ + WittEight.mk 0 s 0) : False := by
  have h2' : (2 : F) = 0 := CharTwo.two_eq_zero
  have h0r := congrArg c0 heq
  have h1r := congrArg c1 heq
  have hcr := congrArg c2 heq
  simp only [add_c0] at h0r
  simp only [add_c1] at h1r
  simp only [add_c2] at hcr
  have h0 : t' = t + u := by linear_combination (-1 : F) * h0r
  have h1 : s = t * u := by linear_combination (-1 : F) * h1r
  subst h0 h1
  have hP : e₁ + e₂ + e₃ + t * u * (t + u) ^ 2 = 0 := by
    linear_combination hcr + e₃ * h2'
  have hN := mul_ne_zero (mul_ne_zero ht hu) (pow_ne_zero 2 ht')
  have hQ := mul_ne_zero (pow_ne_zero 2 ht') (Hq t u ht hu)
  have hCt := Hc t u ht hu
  have hCu := Hc u t hu ht
  rcases he₁ with rfl | rfl
  · rcases he₂ with rfl | rfl
    · rcases he₃ with rfl | rfl
      · exact hN (by linear_combination hP)
      · exact hQ (by linear_combination hP - γ * t * u * (t + u) ^ 2 * h2')
    · rcases he₃ with rfl | rfl
      · exact hCu (by linear_combination hP - t ^ 2 * u ^ 2 * h2')
      · exact hCt (by
          linear_combination hP -
            u * (2 * γ * t ^ 3 + 3 * γ * t ^ 2 * u + 2 * γ * t * u ^ 2 + γ * u ^ 3 + t ^ 2 * u) *
              h2')
  · rcases he₂ with rfl | rfl
    · rcases he₃ with rfl | rfl
      · exact hCt (by linear_combination hP - t ^ 2 * u ^ 2 * h2')
      · exact hCu (by
          linear_combination hP -
            t * (γ * t ^ 3 + 2 * γ * t ^ 2 * u + 3 * γ * t * u ^ 2 + 2 * γ * u ^ 3 + t * u ^ 2) *
              h2')
    · rcases he₃ with rfl | rfl
      · exact hQ (by linear_combination hP + γ * t * u * (t ^ 2 + t * u + u ^ 2) * h2')
      · exact hN (by linear_combination hP - γ * (t ^ 2 + t * u + u ^ 2) ^ 2 * h2')

/-- Two elements of the first two orbits and two of the third never have equal sums. -/
private theorem false_of_add_eq_third_add_third {F : Type*} [Field F] [CharP F 2] {γ : F}
    (Hq : ∀ a b : F, a ≠ 0 → b ≠ 0 → γ * a ^ 2 + a * b + γ * b ^ 2 ≠ 0)
    {t u s r e₁ e₂ : F} (hs : s ≠ 0) (hr : r ≠ 0)
    (he₁ : e₁ = 0 ∨ e₁ = γ * t ^ 4) (he₂ : e₂ = 0 ∨ e₂ = γ * u ^ 4)
    (heq : WittEight.mk t 0 e₁ + WittEight.mk u 0 e₂ =
      WittEight.mk 0 s 0 + WittEight.mk 0 r 0) : False := by
  have h2' : (2 : F) = 0 := CharTwo.two_eq_zero
  have h0r := congrArg c0 heq
  have h1r := congrArg c1 heq
  have hcr := congrArg c2 heq
  simp only [add_c0] at h0r
  simp only [add_c1] at h1r
  simp only [add_c2] at hcr
  have h0 : t + u = 0 := by linear_combination h0r
  have hut : u = t := (CharTwo.add_eq_zero.1 h0).symm
  rw [hut] at h1r hcr he₂
  rcases he₁ with rfl | rfl
  · rcases he₂ with rfl | rfl
    · exact mul_ne_zero hs hr (by linear_combination (-1 : F) * hcr + 2 * t ^ 4 * h2')
    · exact Hq s r hs hr (by
        linear_combination hcr - γ * (t ^ 2 + s + r) * h1r +
          (s * r - γ * s * r - 2 * t ^ 4) * h2')
  · rcases he₂ with rfl | rfl
    · exact Hq s r hs hr (by
        linear_combination hcr - γ * (t ^ 2 + s + r) * h1r +
          (s * r - γ * s * r - 2 * t ^ 4) * h2')
    · exact mul_ne_zero hs hr (by
        linear_combination (-1 : F) * hcr + (γ * t ^ 4 + 2 * t ^ 4) * h2')

/-- A sum of an element of the first two orbits and one of the third determines both. -/
private theorem eq_and_eq_of_add_third_eq {F : Type*} [Field F]
    {t s t' s' e e' : F}
    (heq : WittEight.mk t 0 e + WittEight.mk 0 s 0 =
      WittEight.mk t' 0 e' + WittEight.mk 0 s' 0) :
    WittEight.mk t 0 e = WittEight.mk t' 0 e' ∧
      WittEight.mk 0 s (0 : F) = WittEight.mk 0 s' 0 := by
  have h0r := congrArg c0 heq
  have h1r := congrArg c1 heq
  have hcr := congrArg c2 heq
  simp only [add_c0] at h0r
  simp only [add_c1] at h1r
  simp only [add_c2] at hcr
  have h0 : t = t' := by linear_combination h0r
  have h1 : s = s' := by linear_combination h1r
  have he : e = e' := by linear_combination hcr
  exact ⟨by rw [h0, he], by rw [h1]⟩

/-- A sum of two elements of the third orbit determines them up to order. -/
private theorem eq_or_eq_of_third_add_third_eq {F : Type*} [Field F]
    {s r s' r' : F}
    (heq : WittEight.mk (0 : F) s 0 + WittEight.mk 0 r 0 =
      WittEight.mk 0 s' 0 + WittEight.mk 0 r' 0) :
    (s = s' ∧ r = r') ∨ (s = r' ∧ r = s') := by
  have h1r := congrArg c1 heq
  have hcr := congrArg c2 heq
  simp only [add_c1] at h1r
  simp only [add_c2] at hcr
  have hfac : (s - s') * (s - r') = 0 := by
    linear_combination s * h1r - hcr
  rcases mul_eq_zero.1 hfac with h | h
  · have hs : s = s' := sub_eq_zero.1 h
    exact .inl ⟨hs, by linear_combination h1r - hs⟩
  · have hs : s = r' := sub_eq_zero.1 h
    exact .inr ⟨hs, by linear_combination h1r - hs⟩

/-- **Three orbits with a twist.** Over a finite field `F` of characteristic `2`, for `γ ≠ 0` such
that `γ a ^ 2 + a b + γ b ^ 2` and `γ a ^ 4 + a ^ 3 b + a b ^ 3` do not vanish at `a, b ≠ 0`,
`twistOrbitFinset F γ` is a Sidon set in the sense of Babai and Sós. -/
theorem isBabaiSosSidon_twistOrbitFinset (F : Type*) [Field F] [CharP F 2] [Fintype F]
    [DecidableEq F] {γ : F} (hγ : γ ≠ 0)
    (Hq : ∀ a b : F, a ≠ 0 → b ≠ 0 → γ * a ^ 2 + a * b + γ * b ^ 2 ≠ 0)
    (Hc : ∀ a b : F, a ≠ 0 → b ≠ 0 → γ * a ^ 4 + a ^ 3 * b + a * b ^ 3 ≠ 0) :
    (twistOrbitFinset F γ).IsBabaiSosSidon := by
  have hmem : ∀ p ∈ twistOrbitFinset F γ,
      (∃ t e : F, t ≠ 0 ∧ (e = 0 ∨ e = γ * t ^ 4) ∧ p = WittEight.mk t 0 e) ∨
      (∃ s : F, s ≠ 0 ∧ p = WittEight.mk 0 s 0) := by
    intro p hp
    unfold twistOrbitFinset at hp
    rcases mem_union.1 hp with hp | hp
    · rcases mem_union.1 hp with hp | hp
      · obtain ⟨t, ht, rfl⟩ := mem_image.1 hp
        exact .inl ⟨t, 0, (mem_erase.1 ht).1, .inl rfl, rfl⟩
      · obtain ⟨t, ht, rfl⟩ := mem_image.1 hp
        exact .inl ⟨t, γ * t ^ 4, (mem_erase.1 ht).1, .inr rfl, rfl⟩
    · obtain ⟨s, hs, rfl⟩ := mem_image.1 hp
      exact .inr ⟨s, (mem_erase.1 hs).1, rfl⟩
  intro p₁ hp₁ p₂ hp₂ p₃ hp₃ p₄ hp₄ heq
  rcases hmem p₁ hp₁ with ⟨t₁, e₁, ht₁, he₁, rfl⟩ | ⟨s₁, hs₁, rfl⟩
  · rcases hmem p₂ hp₂ with ⟨t₂, e₂, ht₂, he₂, rfl⟩ | ⟨s₂, _, rfl⟩
    · rcases hmem p₃ hp₃ with ⟨t₃, e₃, ht₃, he₃, rfl⟩ | ⟨s₃, hs₃, rfl⟩
      · rcases hmem p₄ hp₄ with ⟨t₄, e₄, _, he₄, rfl⟩ | ⟨s₄, _, rfl⟩
        · exact eq_of_add_eq_add_first hγ he₁ he₂ he₃ he₄ heq
        · exact (false_of_add_eq_add_third Hq Hc ht₁ ht₂ ht₃ he₁ he₂ he₃ heq).elim
      · rcases hmem p₄ hp₄ with ⟨t₄, e₄, ht₄, he₄, rfl⟩ | ⟨s₄, hs₄, rfl⟩
        · exact (false_of_add_eq_add_third Hq Hc ht₁ ht₂ ht₄ he₁ he₂ he₄
            (heq.trans (add_comm _ _))).elim
        · exact (false_of_add_eq_third_add_third Hq hs₃ hs₄ he₁ he₂ heq).elim
    · rcases hmem p₃ hp₃ with ⟨t₃, e₃, ht₃, he₃, rfl⟩ | ⟨s₃, _, rfl⟩
      · rcases hmem p₄ hp₄ with ⟨t₄, e₄, ht₄, he₄, rfl⟩ | ⟨s₄, _, rfl⟩
        · exact (false_of_add_eq_add_third Hq Hc ht₃ ht₄ ht₁ he₃ he₄ he₁ heq.symm).elim
        · exact .inl (eq_and_eq_of_add_third_eq heq)
      · rcases hmem p₄ hp₄ with ⟨t₄, e₄, _, _, rfl⟩ | ⟨s₄, _, rfl⟩
        · exact .inr (.inl (eq_and_eq_of_add_third_eq (heq.trans (add_comm _ _))))
        · have h : t₁ = 0 := by simpa using congrArg c0 heq
          exact (ht₁ h).elim
  · rcases hmem p₂ hp₂ with ⟨t₂, e₂, ht₂, he₂, rfl⟩ | ⟨s₂, hs₂, rfl⟩
    · rcases hmem p₃ hp₃ with ⟨t₃, e₃, ht₃, he₃, rfl⟩ | ⟨s₃, _, rfl⟩
      · rcases hmem p₄ hp₄ with ⟨t₄, e₄, ht₄, he₄, rfl⟩ | ⟨s₄, _, rfl⟩
        · exact (false_of_add_eq_add_third Hq Hc ht₃ ht₄ ht₂ he₃ he₄ he₂
            (heq.symm.trans (add_comm _ _))).elim
        · have h := eq_and_eq_of_add_third_eq ((add_comm _ _).trans heq)
          exact .inr (.inl ⟨h.2, h.1⟩)
      · rcases hmem p₄ hp₄ with ⟨t₄, e₄, _, _, rfl⟩ | ⟨s₄, _, rfl⟩
        · have h := eq_and_eq_of_add_third_eq
            (((add_comm _ _).trans heq).trans (add_comm _ _))
          exact .inl ⟨h.2, h.1⟩
        · have h : t₂ = 0 := by simpa using congrArg c0 heq
          exact (ht₂ h).elim
    · rcases hmem p₃ hp₃ with ⟨t₃, e₃, ht₃, he₃, rfl⟩ | ⟨s₃, _, rfl⟩
      · rcases hmem p₄ hp₄ with ⟨t₄, e₄, _, he₄, rfl⟩ | ⟨s₄, _, rfl⟩
        · exact (false_of_add_eq_third_add_third Hq hs₁ hs₂ he₃ he₄ heq.symm).elim
        · have h : t₃ = 0 := by simpa using congrArg c0 heq.symm
          exact (ht₃ h).elim
      · rcases hmem p₄ hp₄ with ⟨t₄, e₄, ht₄, _, rfl⟩ | ⟨s₄, _, rfl⟩
        · have h : t₄ = 0 := by simpa using congrArg c0 heq.symm
          exact (ht₄ h).elim
        · rcases eq_or_eq_of_third_add_third_eq heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact .inl ⟨by rw [h1], by rw [h2]⟩
          · exact .inr (.inl ⟨by rw [h1], by rw [h2]⟩)

end WittEight

/-- **Three-orbit theorem for `(ℤ / 8) ^ d` with a twist:** given `γ` in the field of `2 ^ d`
elements satisfying the two conditions of `WittEight.isBabaiSosSidon_twistOrbitFinset`, there is a
Sidon set in the sense of Babai and Sós of `3 · (2 ^ d - 1)` elements. -/
theorem exists_isBabaiSosSidon_pi_zmod_eight_of_twist (d : ℕ) (hd : d ≠ 0) (γ : GaloisField 2 d)
    (hγ : γ ≠ 0)
    (Hq : ∀ a b : GaloisField 2 d, a ≠ 0 → b ≠ 0 → γ * a ^ 2 + a * b + γ * b ^ 2 ≠ 0)
    (Hc : ∀ a b : GaloisField 2 d, a ≠ 0 → b ≠ 0 → γ * a ^ 4 + a ^ 3 * b + a * b ^ 3 ≠ 0) :
    ∃ S : Finset (Fin d → ZMod 8), S.IsBabaiSosSidon ∧ #S = 3 * (2 ^ d - 1) := by
  classical
  have := Fintype.ofFinite (GaloisField 2 d)
  have hrank : Module.finrank (ZMod 2) (GaloisField 2 d) = d := GaloisField.finrank 2 hd
  have hcard : Fintype.card (GaloisField 2 d) = 2 ^ d := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 d hd]
  have hS := WittEight.isBabaiSosSidon_twistOrbitFinset (GaloisField 2 d) hγ Hq Hc
  let e := (WittEight.addEquivPiZModEight hrank).symm
  refine ⟨(WittEight.twistOrbitFinset (GaloisField 2 d) γ).image e,
    hS.image_of_injective e.toAddMonoidHom e.injective, ?_⟩
  rw [card_image_of_injective _ e.injective, WittEight.card_twistOrbitFinset _ hγ, hcard]

end SidonTwoOrbits
