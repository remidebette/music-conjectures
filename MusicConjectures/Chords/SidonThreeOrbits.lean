module

public import MusicConjectures.Chords.SidonTwoOrbits

/-!
# Three-orbit Babai–Sós Sidon sets of size `3 · (2 ^ d - 1)` in `(ℤ / 8) ^ d`, for odd `d`

A set `S` of a commutative group is a Sidon set in the sense of Babai and Sós when `a + b = c + d`
with `a, b, c, d ∈ S` forces the two pairs to be equal up to order, or `a = b` and `c = d`
(`Finset.IsBabaiSosSidon`). The group `(ℤ / 8) ^ d` has order `n = 8 ^ d`, and a set of
`2 ^ d = n ^ (1 / 3)` elements is the Teichmüller set `T` of the Galois ring of `8 ^ d` elements.
`SidonTwoOrbits.lean` adds a second copy of it, `5 T`. This file adds a third one, `6 T`, when `d`
is odd:

  `T* ∪ 5 T* ∪ 6 T*` is a Sidon set in the sense of Babai and Sós, of `3 · (2 ^ d - 1)` elements,

where `T*` is `T` without `0`. In the Witt coordinates of `SidonTwoOrbits.WittEight` over the field
`F` of `2 ^ d` elements, the three orbits are `(t, 0, 0)`, `(t, 0, t ^ 4)` and `(0, t, t ^ 2)` for
`t ≠ 0`. The proof compares the sums of two elements by how many of them are in the third orbit.
Two facts about `F` are used, and both hold when `d` is odd:

* `a ^ 2 + a * b + b ^ 2 ≠ 0` for `a, b ≠ 0`: no element of order `3`, that is `3 ∤ 2 ^ d - 1`;
* `a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 ≠ 0` for `a ≠ b`: no element of order
  `5`, that is `5 ∤ 2 ^ d - 1`.

For even `d` the first fact fails, and the set is not a Sidon set: when `ω ^ 2 + ω + 1 = 0`,
`(ω, 0, 0) + (ω, 0, 0) = (0, ω ^ 2, 0) = (0, 1, 1) + (0, ω, ω ^ 2)`.

The count is a constant factor above the cube root, `3 · n ^ (1 / 3) - 3`, not a better exponent.
The zero element cannot be added: `0 + (0, t ^ 2, t ^ 4) = (t, 0, 0) + (t, 0, t ^ 4)`.

## Main statements

* `SidonTwoOrbits.WittEight.isBabaiSosSidon_threeOrbitFinset`: the three orbits form a Sidon set
  in the sense of Babai and Sós, under the two facts above;
* `SidonTwoOrbits.WittEight.card_threeOrbitFinset`: it has `3 · (|F| - 1)` elements;
* `SidonTwoOrbits.exists_isBabaiSosSidon_pi_zmod_eight_of_odd`: for odd `d`, a Sidon set in the
  sense of Babai and Sós of `3 · (2 ^ d - 1)` elements in `(ℤ / 8) ^ d`.

## Sources

* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114, Definition 1.1 p. 102 (the notion of Sidon set).
* `notes/problems/green31-above-cube-root.md`, "The other direction" (the computer searches that
  found unions of three orbits, and the count of all of them for `d ≤ 7`).
-/

@[expose] public section

open Finset

namespace SidonTwoOrbits

/-! ### Fields of `2 ^ d` elements, `d` odd, have no element of order `3` or `5` -/

/-- In a finite field, `p`-th powers determine the element when the prime `p` does not divide the
order of the multiplicative group. -/
theorem eq_of_pow_eq_pow_of_not_dvd {F : Type*} [Field F] [Fintype F] {p : ℕ} (hp : p.Prime)
    (hnd : ¬ p ∣ Fintype.card F - 1) {a b : F} (hb : b ≠ 0) (h : a ^ p = b ^ p) : a = b := by
  have hx : (a / b) ^ p = 1 := by rw [div_pow, h, div_self (pow_ne_zero p hb)]
  have hx0 : a / b ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne_zero] at hx
    exact zero_ne_one hx
  have hq : (a / b) ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one _ hx0
  have hc : Nat.gcd p (Fintype.card F - 1) = 1 := (Nat.Prime.coprime_iff_not_dvd hp).2 hnd
  have hdvd : orderOf (a / b) ∣ Nat.gcd p (Fintype.card F - 1) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hx) (orderOf_dvd_of_pow_eq_one hq)
  rw [hc] at hdvd
  exact (div_eq_one_iff_eq hb).1 (orderOf_eq_one_iff.1 (Nat.dvd_one.1 hdvd))

/-- In a finite field of characteristic `2` without element of order `3`, the form
`a ^ 2 + a * b + b ^ 2` vanishes only at `b = 0`. -/
theorem sq_add_mul_add_sq_ne_zero {F : Type*} [Field F] [CharP F 2] [Fintype F]
    (h3 : ¬ 3 ∣ Fintype.card F - 1) {a b : F} (hb : b ≠ 0) : a ^ 2 + a * b + b ^ 2 ≠ 0 := by
  intro h
  have h2' : (2 : F) = 0 := CharTwo.two_eq_zero
  have hab : a = b :=
    eq_of_pow_eq_pow_of_not_dvd Nat.prime_three h3 hb (by linear_combination (a - b) * h)
  rw [hab] at h
  exact pow_ne_zero 2 hb (by linear_combination h - b ^ 2 * h2')

/-- In a finite field without element of order `5`, the form
`a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4` does not vanish at `a ≠ b`. -/
theorem quartic_ne_zero {F : Type*} [Field F] [Fintype F]
    (h5 : ¬ 5 ∣ Fintype.card F - 1) {a b : F} (hab : a ≠ b) :
    a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 ≠ 0 := by
  intro h
  have h5' : a ^ 5 = b ^ 5 := by linear_combination (a - b) * h
  by_cases hb : b = 0
  · have h05 : (5 : ℕ) ≠ 0 := by norm_num
    rw [hb, zero_pow h05] at h5'
    exact hab ((eq_zero_of_pow_eq_zero h5').trans hb.symm)
  · exact hab (eq_of_pow_eq_pow_of_not_dvd Nat.prime_five h5 hb h5')

/-- `3` does not divide `2 ^ d - 1` for odd `d`. -/
theorem not_three_dvd_two_pow_sub_one {d : ℕ} (hd : Odd d) : ¬ 3 ∣ 2 ^ d - 1 := by
  obtain ⟨m, rfl⟩ := hd
  have h4 : ∀ k : ℕ, 4 ^ k % 3 = 1 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih => rw [pow_succ]; omega
  have h22 : (2 : ℕ) ^ 2 = 4 := by norm_num
  have e : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, pow_mul, h22, mul_comm]
  have h := h4 m
  rw [e]
  omega

/-- `5` does not divide `2 ^ d - 1` for odd `d`. -/
theorem not_five_dvd_two_pow_sub_one {d : ℕ} (hd : Odd d) : ¬ 5 ∣ 2 ^ d - 1 := by
  obtain ⟨m, rfl⟩ := hd
  have h4 : ∀ k : ℕ, 4 ^ k % 5 = 1 ∨ 4 ^ k % 5 = 4 := by
    intro k
    induction k with
    | zero => left; norm_num
    | succ k ih => rw [pow_succ]; omega
  have h22 : (2 : ℕ) ^ 2 = 4 := by norm_num
  have e : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, pow_mul, h22, mul_comm]
  have h := h4 m
  rw [e]
  omega

namespace WittEight

/-! ### The three orbits -/

/-- The three-orbit set `{(t, 0, 0)} ∪ {(t, 0, t ^ 4)} ∪ {(0, t, t ^ 2)}`, `t ≠ 0`, in
`WittEight F` (that is `T* ∪ 5 T* ∪ 6 T*`). -/
def threeOrbitFinset (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Finset (WittEight F) :=
  ((univ.erase 0).image fun t : F => WittEight.mk t 0 0) ∪
  ((univ.erase 0).image fun t : F => WittEight.mk t 0 (t ^ 4)) ∪
  ((univ.erase 0).image fun t : F => WittEight.mk 0 t (t ^ 2))

/-- The three-orbit set has `3 (|F| - 1)` elements. -/
theorem card_threeOrbitFinset (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    #(threeOrbitFinset F) = 3 * (Fintype.card F - 1) := by
  have hA : #((univ.erase 0).image fun t : F => WittEight.mk t 0 0) = Fintype.card F - 1 := by
    have hinj : Function.Injective fun t : F => WittEight.mk t 0 0 :=
      fun _ _ h => congrArg c0 h
    rw [card_image_of_injective _ hinj, card_erase_of_mem (mem_univ 0), card_univ]
  have hB : #((univ.erase 0).image fun t : F => WittEight.mk t 0 (t ^ 4)) =
      Fintype.card F - 1 := by
    have hinj : Function.Injective fun t : F => WittEight.mk t 0 (t ^ 4) :=
      fun _ _ h => congrArg c0 h
    rw [card_image_of_injective _ hinj, card_erase_of_mem (mem_univ 0), card_univ]
  have hC : #((univ.erase 0).image fun t : F => WittEight.mk 0 t (t ^ 2)) =
      Fintype.card F - 1 := by
    have hinj : Function.Injective fun t : F => WittEight.mk 0 t (t ^ 2) :=
      fun _ _ h => congrArg c1 h
    rw [card_image_of_injective _ hinj, card_erase_of_mem (mem_univ 0), card_univ]
  have hAB : Disjoint ((univ.erase 0).image fun t : F => WittEight.mk t 0 0)
      ((univ.erase 0).image fun t : F => WittEight.mk t 0 (t ^ 4)) := by
    refine Finset.disjoint_left.2 fun p hp hq => ?_
    obtain ⟨_, _, rfl⟩ := mem_image.1 hp
    obtain ⟨u, hu, hEq⟩ := mem_image.1 hq
    have h : u ^ 4 = 0 := congrArg c2 hEq
    exact (mem_erase.1 hu).1 (eq_zero_of_pow_eq_zero h)
  have hABC : Disjoint (((univ.erase 0).image fun t : F => WittEight.mk t 0 0) ∪
      ((univ.erase 0).image fun t : F => WittEight.mk t 0 (t ^ 4)))
      ((univ.erase 0).image fun t : F => WittEight.mk 0 t (t ^ 2)) := by
    refine Finset.disjoint_left.2 fun p hp hq => ?_
    obtain ⟨_, _, rfl⟩ := mem_image.1 hq
    rcases mem_union.1 hp with hp | hp
    · obtain ⟨t, ht, hEq⟩ := mem_image.1 hp
      have h : t = 0 := congrArg c0 hEq
      exact (mem_erase.1 ht).1 h
    · obtain ⟨t, ht, hEq⟩ := mem_image.1 hp
      have h : t = 0 := congrArg c0 hEq
      exact (mem_erase.1 ht).1 h
  rw [threeOrbitFinset, card_union_of_disjoint hABC, card_union_of_disjoint hAB, hA, hB, hC]
  omega

/-- An element of one of the first two orbits is in the two-orbit set. -/
private theorem mk_mem_twoOrbitFinset {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {t e : F} (he : e = 0 ∨ e = t ^ 4) : WittEight.mk t 0 e ∈ twoOrbitFinset F := by
  unfold twoOrbitFinset
  rcases he with rfl | rfl
  · exact mem_union_left _ (mem_image.2 ⟨t, mem_univ t, rfl⟩)
  · exact mem_union_right _ (mem_image.2 ⟨t, mem_univ t, rfl⟩)

/-- Two elements of the first two orbits and an element of each kind never have equal sums. -/
private theorem false_of_add_eq_add_third {F : Type*} [Field F] [CharP F 2]
    (H1 : ∀ a b : F, a ≠ 0 → b ≠ 0 → a ^ 2 + a * b + b ^ 2 ≠ 0)
    (H2 : ∀ a b : F, a ≠ b → a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 ≠ 0)
    {t u t' s e₁ e₂ e₃ : F} (ht : t ≠ 0) (hu : u ≠ 0) (ht' : t' ≠ 0)
    (he₁ : e₁ = 0 ∨ e₁ = t ^ 4) (he₂ : e₂ = 0 ∨ e₂ = u ^ 4) (he₃ : e₃ = 0 ∨ e₃ = t' ^ 4)
    (heq : WittEight.mk t 0 e₁ + WittEight.mk u 0 e₂ =
      WittEight.mk t' 0 e₃ + WittEight.mk 0 s (s ^ 2)) : False := by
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
  have hne : t ≠ u := fun h => ht' (by rw [h]; exact CharTwo.add_self_eq_zero u)
  have hP : e₁ + e₂ + e₃ + t * u * (t ^ 2 + t * u + u ^ 2) = 0 := by
    linear_combination hcr + e₃ * h2'
  have hH := mul_ne_zero (mul_ne_zero ht hu) (H1 t u ht hu)
  have hT := mul_ne_zero ht (pow_ne_zero 3 ht')
  have hU := mul_ne_zero hu (pow_ne_zero 3 ht')
  have hQ := H2 t u hne
  rcases he₁ with rfl | rfl
  · rcases he₂ with rfl | rfl
    · rcases he₃ with rfl | rfl
      · exact hH (by linear_combination hP)
      · exact hQ (by
          linear_combination hP - (2 * t ^ 3 * u + 3 * t ^ 2 * u ^ 2 + 2 * t * u ^ 3) * h2')
    · rcases he₃ with rfl | rfl
      · exact hU (by linear_combination hP + (t ^ 2 * u ^ 2 + t * u ^ 3) * h2')
      · exact hT (by
          linear_combination hP -
            (t ^ 3 * u + 2 * t ^ 2 * u ^ 2 + 2 * t * u ^ 3 + u ^ 4) * h2')
  · rcases he₂ with rfl | rfl
    · rcases he₃ with rfl | rfl
      · exact hT (by linear_combination hP + (t ^ 3 * u + t ^ 2 * u ^ 2) * h2')
      · exact hU (by
          linear_combination hP -
            (t ^ 4 + 2 * t ^ 3 * u + 2 * t ^ 2 * u ^ 2 + t * u ^ 3) * h2')
    · rcases he₃ with rfl | rfl
      · exact hQ (by linear_combination hP)
      · exact hH (by
          linear_combination hP -
            (t ^ 4 + 2 * t ^ 3 * u + 3 * t ^ 2 * u ^ 2 + 2 * t * u ^ 3 + u ^ 4) * h2')

/-- Two elements of the first two orbits and two of the third never have equal sums. -/
private theorem false_of_add_eq_third_add_third {F : Type*} [Field F] [CharP F 2]
    (H1 : ∀ a b : F, a ≠ 0 → b ≠ 0 → a ^ 2 + a * b + b ^ 2 ≠ 0)
    {t u s r e₁ e₂ : F} (hs : s ≠ 0) (hr : r ≠ 0)
    (he₁ : e₁ = 0 ∨ e₁ = t ^ 4) (he₂ : e₂ = 0 ∨ e₂ = u ^ 4)
    (heq : WittEight.mk t 0 e₁ + WittEight.mk u 0 e₂ =
      WittEight.mk 0 s (s ^ 2) + WittEight.mk 0 r (r ^ 2)) : False := by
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
    · exact H1 s r hs hr (by linear_combination (-1 : F) * hcr + 2 * t ^ 4 * h2')
    · exact mul_ne_zero hs hr (by
        linear_combination (-1 : F) * hcr + (t ^ 2 + s + r) * h1r + (2 * t ^ 4 + s * r) * h2')
  · rcases he₂ with rfl | rfl
    · exact mul_ne_zero hs hr (by
        linear_combination (-1 : F) * hcr + (t ^ 2 + s + r) * h1r + (2 * t ^ 4 + s * r) * h2')
    · exact H1 s r hs hr (by linear_combination (-1 : F) * hcr + 3 * t ^ 4 * h2')

/-- A sum of an element of the first two orbits and one of the third determines both. -/
private theorem eq_and_eq_of_add_third_eq {F : Type*} [Field F]
    {t s t' s' e e' : F}
    (heq : WittEight.mk t 0 e + WittEight.mk 0 s (s ^ 2) =
      WittEight.mk t' 0 e' + WittEight.mk 0 s' (s' ^ 2)) :
    WittEight.mk t 0 e = WittEight.mk t' 0 e' ∧
      WittEight.mk 0 s (s ^ 2) = WittEight.mk 0 s' (s' ^ 2) := by
  have h0r := congrArg c0 heq
  have h1r := congrArg c1 heq
  have hcr := congrArg c2 heq
  simp only [add_c0] at h0r
  simp only [add_c1] at h1r
  simp only [add_c2] at hcr
  have h0 : t = t' := by linear_combination h0r
  have h1 : s = s' := by linear_combination h1r
  have he : e = e' := by linear_combination hcr - (s + s') * h1
  exact ⟨by rw [h0, he], by rw [h1]⟩

/-- A sum of two elements of the third orbit determines them up to order. -/
private theorem eq_or_eq_of_third_add_third_eq {F : Type*} [Field F]
    {s r s' r' : F}
    (heq : WittEight.mk 0 s (s ^ 2) + WittEight.mk 0 r (r ^ 2) =
      WittEight.mk 0 s' (s' ^ 2) + WittEight.mk 0 r' (r' ^ 2)) :
    (s = s' ∧ r = r') ∨ (s = r' ∧ r = s') := by
  have h1r := congrArg c1 heq
  have hcr := congrArg c2 heq
  simp only [add_c1] at h1r
  simp only [add_c2] at hcr
  have hfac : (s - s') * (s - r') = 0 := by
    linear_combination hcr - (r + s' + r') * h1r
  rcases mul_eq_zero.1 hfac with h | h
  · have hs : s = s' := sub_eq_zero.1 h
    exact .inl ⟨hs, by linear_combination h1r - hs⟩
  · have hs : s = r' := sub_eq_zero.1 h
    exact .inr ⟨hs, by linear_combination h1r - hs⟩

/-- **Three orbits.** Over a finite field `F` of characteristic `2` in which `a ^ 2 + a * b + b ^ 2`
and `a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4` have no zero other than the evident
ones, `threeOrbitFinset F` is a Sidon set in the sense of Babai and Sós. -/
theorem isBabaiSosSidon_threeOrbitFinset (F : Type*) [Field F] [CharP F 2] [Fintype F]
    [DecidableEq F]
    (H1 : ∀ a b : F, a ≠ 0 → b ≠ 0 → a ^ 2 + a * b + b ^ 2 ≠ 0)
    (H2 : ∀ a b : F, a ≠ b → a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 ≠ 0) :
    (threeOrbitFinset F).IsBabaiSosSidon := by
  have hmem : ∀ p ∈ threeOrbitFinset F,
      (∃ t e : F, t ≠ 0 ∧ (e = 0 ∨ e = t ^ 4) ∧ p = WittEight.mk t 0 e) ∨
      (∃ s : F, s ≠ 0 ∧ p = WittEight.mk 0 s (s ^ 2)) := by
    intro p hp
    unfold threeOrbitFinset at hp
    rcases mem_union.1 hp with hp | hp
    · rcases mem_union.1 hp with hp | hp
      · obtain ⟨t, ht, rfl⟩ := mem_image.1 hp
        exact .inl ⟨t, 0, (mem_erase.1 ht).1, .inl rfl, rfl⟩
      · obtain ⟨t, ht, rfl⟩ := mem_image.1 hp
        exact .inl ⟨t, t ^ 4, (mem_erase.1 ht).1, .inr rfl, rfl⟩
    · obtain ⟨s, hs, rfl⟩ := mem_image.1 hp
      exact .inr ⟨s, (mem_erase.1 hs).1, rfl⟩
  intro p₁ hp₁ p₂ hp₂ p₃ hp₃ p₄ hp₄ heq
  rcases hmem p₁ hp₁ with ⟨t₁, e₁, ht₁, he₁, rfl⟩ | ⟨s₁, hs₁, rfl⟩
  · rcases hmem p₂ hp₂ with ⟨t₂, e₂, ht₂, he₂, rfl⟩ | ⟨s₂, _, rfl⟩
    · rcases hmem p₃ hp₃ with ⟨t₃, e₃, ht₃, he₃, rfl⟩ | ⟨s₃, hs₃, rfl⟩
      · rcases hmem p₄ hp₄ with ⟨t₄, e₄, _, he₄, rfl⟩ | ⟨s₄, _, rfl⟩
        · exact isBabaiSosSidon_twoOrbitFinset F _ (mk_mem_twoOrbitFinset he₁) _
            (mk_mem_twoOrbitFinset he₂) _ (mk_mem_twoOrbitFinset he₃) _
            (mk_mem_twoOrbitFinset he₄) heq
        · exact (false_of_add_eq_add_third H1 H2 ht₁ ht₂ ht₃ he₁ he₂ he₃ heq).elim
      · rcases hmem p₄ hp₄ with ⟨t₄, e₄, ht₄, he₄, rfl⟩ | ⟨s₄, hs₄, rfl⟩
        · exact (false_of_add_eq_add_third H1 H2 ht₁ ht₂ ht₄ he₁ he₂ he₄
            (heq.trans (add_comm _ _))).elim
        · exact (false_of_add_eq_third_add_third H1 hs₃ hs₄ he₁ he₂ heq).elim
    · rcases hmem p₃ hp₃ with ⟨t₃, e₃, ht₃, he₃, rfl⟩ | ⟨s₃, _, rfl⟩
      · rcases hmem p₄ hp₄ with ⟨t₄, e₄, ht₄, he₄, rfl⟩ | ⟨s₄, _, rfl⟩
        · exact (false_of_add_eq_add_third H1 H2 ht₃ ht₄ ht₁ he₃ he₄ he₁ heq.symm).elim
        · exact .inl (eq_and_eq_of_add_third_eq heq)
      · rcases hmem p₄ hp₄ with ⟨t₄, e₄, _, _, rfl⟩ | ⟨s₄, _, rfl⟩
        · exact .inr (.inl (eq_and_eq_of_add_third_eq (heq.trans (add_comm _ _))))
        · have h : t₁ = 0 := by simpa using congrArg c0 heq
          exact (ht₁ h).elim
  · rcases hmem p₂ hp₂ with ⟨t₂, e₂, ht₂, he₂, rfl⟩ | ⟨s₂, hs₂, rfl⟩
    · rcases hmem p₃ hp₃ with ⟨t₃, e₃, ht₃, he₃, rfl⟩ | ⟨s₃, _, rfl⟩
      · rcases hmem p₄ hp₄ with ⟨t₄, e₄, ht₄, he₄, rfl⟩ | ⟨s₄, _, rfl⟩
        · exact (false_of_add_eq_add_third H1 H2 ht₃ ht₄ ht₂ he₃ he₄ he₂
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
        · exact (false_of_add_eq_third_add_third H1 hs₁ hs₂ he₃ he₄ heq.symm).elim
        · have h : t₃ = 0 := by simpa using congrArg c0 heq.symm
          exact (ht₃ h).elim
      · rcases hmem p₄ hp₄ with ⟨t₄, e₄, ht₄, _, rfl⟩ | ⟨s₄, _, rfl⟩
        · have h : t₄ = 0 := by simpa using congrArg c0 heq.symm
          exact (ht₄ h).elim
        · rcases eq_or_eq_of_third_add_third_eq heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact .inl ⟨by rw [h1], by rw [h2]⟩
          · exact .inr (.inl ⟨by rw [h1], by rw [h2]⟩)

end WittEight

/-- **Three-orbit theorem for `(ℤ / 8) ^ d`, `d` odd:** there is a Sidon set in the sense of Babai
and Sós of `3 · (2 ^ d - 1)` elements (against `2 · 2 ^ d - 1` from two orbits). -/
theorem exists_isBabaiSosSidon_pi_zmod_eight_of_odd (d : ℕ) (hd : Odd d) :
    ∃ S : Finset (Fin d → ZMod 8), S.IsBabaiSosSidon ∧ #S = 3 * (2 ^ d - 1) := by
  classical
  have hd0 : d ≠ 0 := by
    obtain ⟨m, hm⟩ := hd
    omega
  let F := GaloisField 2 d
  have := Fintype.ofFinite F
  have hrank : Module.finrank (ZMod 2) F = d := GaloisField.finrank 2 hd0
  have hcard : Fintype.card F = 2 ^ d := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 d hd0]
  have h3 : ¬ 3 ∣ Fintype.card F - 1 := by
    rw [hcard]; exact not_three_dvd_two_pow_sub_one hd
  have h5 : ¬ 5 ∣ Fintype.card F - 1 := by
    rw [hcard]; exact not_five_dvd_two_pow_sub_one hd
  have hS := WittEight.isBabaiSosSidon_threeOrbitFinset F
    (fun _ _ _ hb => sq_add_mul_add_sq_ne_zero h3 hb) (fun _ _ hab => quartic_ne_zero h5 hab)
  let e := (WittEight.addEquivPiZModEight hrank).symm
  refine ⟨(WittEight.threeOrbitFinset F).image e,
    hS.image_of_injective e.toAddMonoidHom e.injective, ?_⟩
  rw [card_image_of_injective _ e.injective, WittEight.card_threeOrbitFinset, hcard]

end SidonTwoOrbits
