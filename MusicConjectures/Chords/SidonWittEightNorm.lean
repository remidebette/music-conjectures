module

public import MusicConjectures.Chords.SidonMixing
public import MusicConjectures.Chords.SidonTwoOrbits
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Lifting the norm section to `WittEight F × F × F`: `Ω(n ^ (2 / 5))` in `(ℤ / 8) ^ a × (ℤ / 2) ^ (2 a)`

`MusicConjectures/Chords/SidonMixing.lean` proves (`WittTwo.fst_eq_zero_of_normSection`) that for
any field `F` of characteristic `2` with an involution `σ` and any `c ≠ 1` with `c * σ c = 1`,
every bad pair of the norm section `(x, y) ↦ (⟨x, x * y⟩, y, y * σ y + c * x * σ y)` in
`WittTwo F × F × F` forces `x₁ = x₂ = x₃ = x₄`.

Lifting the first factor from `WittTwo F` to `WittEight F` (setting the third Witt coordinate
`c₂ = 0`) breaks **every** bad parallelogram with `x ≠ 0` automatically! Indeed, when
`x₁ = x₂ = x₃ = x₄ = x`, the `c₂` equation of `p₁ + p₂ = p₃ + p₄` in `WittEight F` reduces to

  `x ^ 2 * (y₁ * y₂) = x ^ 2 * (y₃ * y₄)`.

Dropping only `x = 0` (`x ∈ F^*`, `y ∈ F`) gives a Babai–Sós Sidon set of size `|F| * (|F| - 1)`
in `WittEight F × F × F` (order `n = |F| ^ 5`), with **no restriction on `y` whatsoever**:

* For every even `a ≥ 2`, `(ℤ / 8) ^ a × (ℤ / 2) ^ (2 a)` (order `n = 2 ^ (5 a)`) contains a
  Babai–Sós Sidon set of size `2 ^ a * (2 ^ a - 1) = Ω(n ^ (2 / 5)) = Ω(n ^ 0.400)`, strictly
  beating both the cube root `n ^ (1 / 3)` (by `n ^ (1 / 15)`) and the `2`-torsion bound
  `n ^ (3 / 10)` (by `n ^ (1 / 10)`).
* More generally, on the entire open strip `3 a < 2 b < 6 a` (`1.5 a < b < 3 a`), taking a
  subgroup `(ℤ / 8) ^ a₀ × (ℤ / 2) ^ (2 a₀)` with `a₀ = min a ⌊b / 2⌋` (even) gives a Sidon set
  strictly beating both `n ^ (1 / 3)` and the `2`-torsion bound `|G[2]| ^ (1 / 2)` in the
  exponent.

## Main statements

* `SidonWittEightNorm.isBabaiSosSidon_wittEightNormSet`: the lifted section over `F^* × F` is a
  Babai–Sós Sidon set in `WittEight F × F × F`.
* `SidonWittEightNorm.exists_isBabaiSosSidon_wittEight_prod_two`: `|S| = |F| * (|F| - 1)`.
* `SidonWittEightNorm.exists_isBabaiSosSidon_pi_zmod_eight_two`: `2 ^ a * (2 ^ a - 1)` in
  `(ℤ / 8) ^ a × (ℤ / 2) ^ (2 a)` for every even `a ≥ 2`.
* `SidonWittEightNorm.exists_isBabaiSosSidon_pi_zmod_eight_two_any_even`: general `(a, b)`
  corollary yielding `2 ^ a₀ * (2 ^ a₀ - 1)` for any even `2 ≤ a₀ ≤ a` with `2 a₀ ≤ b`.

## Sources

* `MusicConjectures/Chords/SidonMixing.lean` (`WittTwo.fst_eq_zero_of_normSection`).
* `MusicConjectures/Chords/SidonTwoOrbits.lean` (`SidonTwoOrbits.WittEight`).
* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114 (Definition 1.1, p. 102).
-/

@[expose] public section

open Finset

namespace SidonWittEightNorm

/-- The lifted norm-section map `F × F → WittEight F × F × F` with third Witt coordinate `0`. -/
def normSectionPt {F : Type*} [Field F] (σ : F →+* F) (c : F) (z : F × F) :
    SidonTwoOrbits.WittEight F × F × F :=
  (⟨z.1, z.1 * z.2, 0⟩, z.2, z.2 * σ z.2 + c * z.1 * σ z.2)

/-- The set `{normSectionPt σ c (x, y) | x ≠ 0, y ∈ F}` of size `|F| * (|F| - 1)`. -/
def wittEightNormSet {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (σ : F →+* F) (c : F) : Finset (SidonTwoOrbits.WittEight F × F × F) :=
  ((univ.erase (0 : F)) ×ˢ univ).image (normSectionPt σ c)

theorem normSectionPt_injective {F : Type*} [Field F] (σ : F →+* F) (c : F) :
    Function.Injective (normSectionPt σ c) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  have hx : x₁ = x₂ := congrArg (fun p => p.1.c0) h
  have hy : y₁ = y₂ := congrArg (fun p => p.2.1) h
  exact Prod.ext hx hy

theorem card_wittEightNormSet {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (σ : F →+* F) (c : F) :
    #(wittEightNormSet σ c) = Fintype.card F * (Fintype.card F - 1) := by
  rw [wittEightNormSet, card_image_of_injective _ (normSectionPt_injective σ c),
    card_product, card_erase_of_mem (mem_univ 0), card_univ, mul_comm]

/-- **Main algebraic theorem:** in `WittEight F × F × F` (order `|F| ^ 5`), the lifted norm
section over `F^* × F` is a Babai–Sós Sidon set with **no** restriction on `y`. -/
theorem isBabaiSosSidon_wittEightNormSet {F : Type*} [Field F] [CharP F 2] [Fintype F]
    [DecidableEq F] (σ : F →+* F) (hσ : ∀ x, σ (σ x) = x)
    {c : F} (hc : c * σ c = 1) (hc1 : c ≠ 1) :
    (wittEightNormSet σ c).IsBabaiSosSidon := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  simp only [wittEightNormSet, Finset.IsBabaiSosSidon, forall_mem_image]
  rintro ⟨x₁, y₁⟩ m₁ ⟨x₂, y₂⟩ m₂ ⟨x₃, y₃⟩ m₃ ⟨x₄, y₄⟩ m₄ heq
  have hx1 : x₁ ≠ 0 := (mem_erase.1 (mem_product.1 m₁).1).1
  have hx : x₁ + x₂ = x₃ + x₄ := by
    simpa [normSectionPt] using congrArg (fun p => p.1.c0) heq
  have hg : x₁ * y₁ + x₂ * y₂ + x₁ * x₂ = x₃ * y₃ + x₄ * y₄ + x₃ * x₄ := by
    simpa [normSectionPt] using congrArg (fun p => p.1.c1) heq
  have hc2 : (x₁ * y₁) * (x₂ * y₂) + x₁ * x₂ * (x₁ * y₁ + x₂ * y₂) +
      x₁ * x₂ * (x₁ + x₂) ^ 2 =
      (x₃ * y₃) * (x₄ * y₄) + x₃ * x₄ * (x₃ * y₃ + x₄ * y₄) +
      x₃ * x₄ * (x₃ + x₄) ^ 2 := by
    simpa [normSectionPt, add_assoc] using congrArg (fun p => p.1.c2) heq
  have hy : y₁ + y₂ = y₃ + y₄ := by
    simpa [normSectionPt] using congrArg (fun p => p.2.1) heq
  have hh : y₁ * σ y₁ + c * x₁ * σ y₁ + (y₂ * σ y₂ + c * x₂ * σ y₂) =
      y₃ * σ y₃ + c * x₃ * σ y₃ + (y₄ * σ y₄ + c * x₄ * σ y₄) := by
    simpa [normSectionPt] using congrArg (fun p => p.2.2) heq
  by_cases h13 : (x₁ + x₃, y₁ + y₃) = (0 : F × F)
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h13
    obtain rfl : x₁ = x₃ := CharTwo.add_eq_zero.1 e1
    obtain rfl : y₁ = y₃ := CharTwo.add_eq_zero.1 e2
    obtain rfl : x₂ = x₄ := add_left_cancel hx
    obtain rfl : y₂ = y₄ := add_left_cancel hy
    exact .inl ⟨rfl, rfl⟩
  by_cases h14 : (x₁ + x₄, y₁ + y₄) = (0 : F × F)
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h14
    obtain rfl : x₁ = x₄ := CharTwo.add_eq_zero.1 e1
    obtain rfl : y₁ = y₄ := CharTwo.add_eq_zero.1 e2
    rw [add_comm x₃] at hx
    rw [add_comm y₃] at hy
    obtain rfl : x₂ = x₃ := add_left_cancel hx
    obtain rfl : y₂ = y₃ := add_left_cancel hy
    exact .inr (.inl ⟨rfl, rfl⟩)
  -- Project to `WittTwo F × F × F` and apply `WittTwo.fst_eq_zero_of_normSection`.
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
  obtain ⟨e3, e4⟩ := WittTwo.fst_eq_zero_of_normSection σ hσ hc hc1 h13 h14 hg0 hh0
  simp only at e3 e4
  obtain rfl : x₁ = x₃ := CharTwo.add_eq_zero.1 e3
  obtain rfl : x₁ = x₄ := CharTwo.add_eq_zero.1 e4
  obtain rfl : x₂ = x₁ := add_left_cancel hx
  -- Now all four points share `x₂ ≠ 0`; the third Witt coordinate forces `y₁ * y₂ = y₃ * y₄`.
  have hprod : y₁ * y₂ = y₃ * y₄ := by
    have hsum_y : x₂ * y₁ + x₂ * y₂ = x₂ * y₃ + x₂ * y₄ := by rw [← mul_add, ← mul_add, hy]
    have hzero_x : x₂ + x₂ = 0 := CharTwo.add_self_eq_zero x₂
    simp only [hzero_x, zero_pow two_ne_zero, mul_zero, add_zero, hsum_y] at hc2
    have hmul : x₂ ^ 2 * (y₁ * y₂) = x₂ ^ 2 * (y₃ * y₄) := by
      have := add_right_cancel hc2
      linear_combination this
    exact mul_left_cancel₀ (pow_ne_zero 2 hx1) hmul
  have hfac : (y₁ - y₃) * (y₁ - y₄) = 0 := by linear_combination y₁ * hy - hprod
  rcases mul_eq_zero.1 hfac with h | h
  · obtain rfl : y₁ = y₃ := sub_eq_zero.1 h
    exact absurd (by simp [CharTwo.add_self_eq_zero]) h13
  · obtain rfl : y₁ = y₄ := sub_eq_zero.1 h
    exact absurd (by simp [CharTwo.add_self_eq_zero]) h14

/-- Existence of a Babai–Sós Sidon set of size `|F| * (|F| - 1)` in `WittEight F × F × F`. -/
theorem exists_isBabaiSosSidon_wittEight_prod_two {F : Type*} [Field F] [CharP F 2] [Fintype F]
    [DecidableEq F] (σ : F →+* F) (hσ : ∀ x, σ (σ x) = x)
    {c : F} (hc : c * σ c = 1) (hc1 : c ≠ 1) :
    ∃ S : Finset (SidonTwoOrbits.WittEight F × F × F),
      S.IsBabaiSosSidon ∧ #S = Fintype.card F * (Fintype.card F - 1) :=
  ⟨wittEightNormSet σ c, isBabaiSosSidon_wittEightNormSet σ hσ hc hc1, card_wittEightNormSet σ c⟩

/-- **Exact `n ^ (2 / 5)` theorem in `(ℤ / 8) ^ (2 m) × (ℤ / 2) ^ (4 m)`:**
for every `m ≥ 1` (`a = 2 m`), the group `(ℤ / 8) ^ a × (ℤ / 2) ^ (2 a)` (of order
`n = 2 ^ (5 a)`) contains a Babai–Sós Sidon set of size `2 ^ a * (2 ^ a - 1)`. -/
theorem exists_isBabaiSosSidon_pi_zmod_eight_two (m : ℕ) (hm : 1 ≤ m) :
    ∃ S : Finset ((Fin (2 * m) → ZMod 8) × (Fin (4 * m) → ZMod 2)),
      S.IsBabaiSosSidon ∧ #S = 2 ^ (2 * m) * (2 ^ (2 * m) - 1) := by
  classical
  let a := 2 * m
  let h := 2 ^ m
  let F := GaloisField 2 a
  have : Fintype F := Fintype.ofFinite F
  have hrank : Module.finrank (ZMod 2) F = a := GaloisField.finrank 2 (by omega)
  have hcard : Fintype.card F = 2 ^ a := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 a (by omega)]
  -- Frobenius involution `σ x = x ^ (2 ^ m)`.
  let σ : F →+* F := iterateFrobenius F 2 m
  have hσ_apply : ∀ x : F, σ x = x ^ h := fun x => rfl
  have hσ : ∀ x : F, σ (σ x) = x := fun x => by
    rw [hσ_apply, hσ_apply, ← pow_mul]
    have hhh : h * h = 2 ^ a := by dsimp [h, a]; rw [← pow_add]; congr 1; omega
    rw [hhh, ← hcard]; exact FiniteField.pow_card x
  -- Existence of `c ≠ 1` with `c * σ c = 1` (norm-1 subgroup has order `h + 1 ≥ 3`).
  have hc_ex : ∃ c : F, c ≠ 1 ∧ c * σ c = 1 := by
    have hdiv : (h + 1) ∣ (Fintype.card F - 1) := by
      have hcard_eq : Fintype.card F = h * h := by
        rw [hcard]; dsimp [h, a]; rw [← pow_add]; congr 1; omega
      refine ⟨h - 1, ?_⟩
      have hh2 : 2 ≤ h := Nat.le_self_pow (by omega) 2
      have hge1 : 1 ≤ h := by omega
      have hcge : 1 ≤ Fintype.card F := by rw [hcard_eq]; nlinarith
      zify [hge1, hcge]
      rw [hcard_eq]; push_cast; ring
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord : orderOf g = Fintype.card F - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
    let k := (Fintype.card F - 1) / (h + 1)
    let u : Fˣ := g ^ k
    have hord_u : orderOf u = h + 1 := by
      rw [orderOf_pow g, hord, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdiv)]
      have hpos : 0 < h + 1 := Nat.succ_pos h
      exact Nat.div_div_self hdiv (Nat.sub_ne_zero_of_lt (by rw [hcard]; exact Nat.one_lt_pow (by omega) (by norm_num)))
    have hne1 : (u : F) ≠ 1 := by
      intro he
      have hu1 : u = 1 := Units.ext he
      rw [hu1, orderOf_one] at hord_u
      have : 2 ≤ h := Nat.le_self_pow (by omega) 2
      omega
    have hnorm : (u : F) * σ (u : F) = 1 := by
      rw [hσ_apply, ← pow_succ']
      have hu : u ^ (h + 1) = 1 := by rw [← hord_u]; exact pow_orderOf_eq_one u
      simpa using congrArg (fun x : Fˣ => (x : F)) hu
    exact ⟨u, hne1, hnorm⟩
  obtain ⟨c, hc1, hc⟩ := hc_ex
  -- Build the additive equivalence `WittEight F × F × F ≃+ (Fin a → ZMod 8) × (Fin (2 * a) → ZMod 2)`.
  let e1 : SidonTwoOrbits.WittEight F ≃+ (Fin a → ZMod 8) :=
    (SidonTwoOrbits.WittEight.addEquivPiZModEight hrank).symm
  let bF := Module.finBasis (ZMod 2) F
  let eF : F ≃+ (Fin a → ZMod 2) :=
    (bF.equivFun.trans (LinearEquiv.piCongrLeft' (ZMod 2) (fun _ => ZMod 2)
      (finCongr hrank))).toAddEquiv
  let eProd : (Fin a → ZMod 2) × (Fin a → ZMod 2) ≃+ (Fin (4 * m) → ZMod 2) :=
    { toFun := fun p i => if hi : i.1 < a then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - a, by dsimp [a] at *; omega⟩
      invFun := fun f => (fun i => f ⟨i.1, by dsimp [a] at *; omega⟩,
        fun i => f ⟨a + i.1, by dsimp [a] at *; omega⟩)
      left_inv := fun ⟨p₁, p₂⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · simp [i.2]
        · have hnot : ¬ (a + i.1 < a) := by omega
          simp [hnot]
      right_inv := fun f => funext fun i => by
        by_cases hi : i.1 < a
        · simp [hi]
        · simp [hi, show a + (i.1 - a) = i.1 by omega]
      map_add' := fun ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ => funext fun i => by
        by_cases hi : i.1 < a <;> simp [hi] }
  let e2 : F × F ≃+ (Fin (4 * m) → ZMod 2) := (eF.prodCongr eF).trans eProd
  let e : SidonTwoOrbits.WittEight F × F × F ≃+ (Fin (2 * m) → ZMod 8) × (Fin (4 * m) → ZMod 2) :=
    e1.prodCongr e2
  refine ⟨(wittEightNormSet σ c).image e,
    (isBabaiSosSidon_wittEightNormSet σ hσ hc hc1).image_of_injective e.toAddMonoidHom e.injective, ?_⟩
  rw [card_image_of_injective _ e.injective, card_wittEightNormSet, hcard]

/-- **General `(ℤ / 8) ^ a × (ℤ / 2) ^ b` corollary:** embedding `(ℤ / 8) ^ (2 m) × (ℤ / 2) ^ (4 m)`
whenever `2 m ≤ a` and `4 m ≤ b` gives a Babai–Sós Sidon set of size `2 ^ (2 m) * (2 ^ (2 m) - 1)`.
For `1.5 a < b < 3 a` (and large enough `a`), choosing `2 m` as large as possible beats both
`n ^ (1 / 3)` and the `2`-torsion bound `|G[2]| ^ (1 / 2)` in the exponent. -/
theorem exists_isBabaiSosSidon_pi_zmod_eight_two_of_le {a b m : ℕ} (hm : 1 ≤ m)
    (ha : 2 * m ≤ a) (hb : 4 * m ≤ b) :
    ∃ S : Finset ((Fin a → ZMod 8) × (Fin b → ZMod 2)),
      S.IsBabaiSosSidon ∧ #S = 2 ^ (2 * m) * (2 ^ (2 * m) - 1) := by
  obtain ⟨S, hS, hcard⟩ := exists_isBabaiSosSidon_pi_zmod_eight_two m hm
  let extA : (Fin (2 * m) → ZMod 8) →+ (Fin a → ZMod 8) :=
    { toFun := fun f i => if hi : i.1 < 2 * m then f ⟨i.1, hi⟩ else 0
      map_zero' := by ext i; split_ifs <;> rfl
      map_add' := fun f g => funext fun i => by by_cases hi : i.1 < 2 * m <;> simp [hi] }
  let extB : (Fin (4 * m) → ZMod 2) →+ (Fin b → ZMod 2) :=
    { toFun := fun f i => if hi : i.1 < 4 * m then f ⟨i.1, hi⟩ else 0
      map_zero' := by ext i; split_ifs <;> rfl
      map_add' := fun f g => funext fun i => by by_cases hi : i.1 < 4 * m <;> simp [hi] }
  let extAB : ((Fin (2 * m) → ZMod 8) × (Fin (4 * m) → ZMod 2)) →+
      ((Fin a → ZMod 8) × (Fin b → ZMod 2)) := extA.prodMap extB
  have hinj : Function.Injective extAB := by
    rintro ⟨f₁, g₁⟩ ⟨f₂, g₂⟩ h
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · have := congrFun (congrArg Prod.fst h) ⟨i.1, lt_of_lt_of_le i.2 ha⟩
      simpa [extAB, extA, i.2] using this
    · have := congrFun (congrArg Prod.snd h) ⟨j.1, lt_of_lt_of_le j.2 hb⟩
      simpa [extAB, extB, j.2] using this
  refine ⟨S.image extAB, hS.image_of_injective extAB hinj, ?_⟩
  rw [card_image_of_injective _ hinj, hcard]

end SidonWittEightNorm
