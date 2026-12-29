module

public import KnownResults.Combinatorics.Additive.SidonClocksOfFour
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Two-orbit Babai–Sós Sidon sets of size `2 · 2 ^ d - 1` in `(ℤ / 4) ^ d × (ℤ / 2) ^ d` and `(ℤ / 8) ^ d`

On both of the cube-root wall families (order `n = 2 ^ (3 d)`, cube root `n ^ (1 / 3) = 2 ^ d`),
a single Teichmüller set gives `2 ^ d` elements and Godsil–Imrich gives `~ 1.26 · 2 ^ d`.
This file constructs explicit **two-orbit** Babai–Sós Sidon sets of size **`2 · 2 ^ d - 1`**
for every `d ≥ 1` (nearly `2×` the cube-root bound):

1. **In `WittTwo F × F ≃+ (ℤ / 4) ^ d × (ℤ / 2) ^ d`:**
   `S = {(τ t, 0) : t ∈ F} ∪ {(τ t, t) : t ∈ F \ {0}}`.
   The `WittTwo` coordinates fix `{t₁, t₂} = {t₃, t₄}`, and the `F` coordinate forces
   `(c₁ + c₃) t₁ = (c₂ + c₄) t₂` with `cᵢ ∈ {0, 1}`, leaving only trivial pairs or doubles.

2. **In `WittEight F ≃+ (ℤ / 8) ^ d` (characteristic-2 Witt vectors of length `3`):**
   `S = {(t, 0, 0) : t ∈ F} ∪ {(t, 0, t ^ 4) : t ∈ F \ {0}}` (i.e. `T* ∪ 5 T* ∪ {0}`).
   The first two coordinates fix `{t₁, t₂} = {t₃, t₄}`, so all carries cancel identically, and
   the third coordinate forces `(c₁ + c₃) t₁ ^ 4 = (c₂ + c₄) t₂ ^ 4` with `cᵢ ∈ {0, 1}`.

These are constant-factor improvements (`2 · n ^ (1 / 3) - 1`), not an exponent gain above `1 / 3`.

## Sources

* `notes/problems/green31-above-cube-root.md` (notes `2 (q - 1)` for `q = 8, 16` numerically).
* `notes/problems/green31-exotic-directions.md` (the two-orbit construction and `odd-d` probes).
* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114.
-/

@[expose] public section

open Finset

namespace SidonTwoOrbits

/-! ### Part 1: `2 · 2 ^ d - 1` in `(ℤ / 4) ^ d × (ℤ / 2) ^ d` -/

/-- The two-orbit set `{(τ t, 0) : t ∈ F} ∪ {(τ t, t) : t ∈ F \ {0}}` in `WittTwo F × F`. -/
def wittTwoProdTwoOrbit (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Finset (WittTwo F × F) :=
  (univ.image fun t : F => (WittTwo.teichmuller t, (0 : F))) ∪
  (univ.image fun t : F => (WittTwo.teichmuller t, t))

/-- The two-orbit set in `WittTwo F × F` has `2 |F| - 1` elements. -/
theorem card_wittTwoProdTwoOrbit (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    #(wittTwoProdTwoOrbit F) = 2 * Fintype.card F - 1 := by
  let S₀ : Finset (WittTwo F × F) := univ.image fun t : F => (WittTwo.teichmuller t, (0 : F))
  let S₁ : Finset (WittTwo F × F) := univ.image fun t : F => (WittTwo.teichmuller t, t)
  have h0 : #S₀ = Fintype.card F :=
    card_image_of_injective _ fun a b h => congrArg (fun p => p.1.fst) h
  have h1 : #S₁ = Fintype.card F :=
    card_image_of_injective _ fun a b h => congrArg (fun p => p.1.fst) h
  have hinter : S₀ ∩ S₁ = {(0, 0)} := by
    ext ⟨⟨x, y⟩, z⟩
    simp only [S₀, S₁, mem_inter, mem_image, mem_univ, true_and, mem_singleton,
      Prod.mk.injEq, WittTwo.teichmuller]
    constructor
    · rintro ⟨⟨t₁, ht₁, hz0⟩, ⟨t₂, ht₂, hzt⟩⟩
      have h1' : x = t₁ ∧ y = 0 := ⟨(congrArg WittTwo.fst ht₁).symm, (congrArg WittTwo.snd ht₁).symm⟩
      have h2' : x = t₂ ∧ y = 0 := ⟨(congrArg WittTwo.fst ht₂).symm, (congrArg WittTwo.snd ht₂).symm⟩
      have ht : t₁ = t₂ := h1'.1.symm.trans h2'.1
      have hz : z = 0 := hz0.symm
      have ht2 : t₂ = 0 := hzt.trans hz
      exact ⟨by ext <;> simp [h2'.1, h2'.2, ht2], hz⟩
    · rintro ⟨hxy, rfl⟩
      have hx : x = 0 := congrArg WittTwo.fst hxy
      have hy : y = 0 := congrArg WittTwo.snd hxy
      subst hx hy
      exact ⟨⟨0, rfl, rfl⟩, ⟨0, rfl, rfl⟩⟩
  have hcard := card_union_add_card_inter S₀ S₁
  rw [h0, h1, hinter, card_singleton] at hcard
  change #(S₀ ∪ S₁) = 2 * Fintype.card F - 1
  omega

/-- In a field of characteristic `2`, if `a + b = c + d` with `a, c ∈ {0, x}` and `b, d ∈ {0, y}`,
then the two pairs match up to order, or `x = y` and `a = b, c = d`. -/
private theorem bool_pair_cases {F : Type*} [Field F] [CharP F 2] (x y : F) (b₁ b₂ b₃ b₄ : Bool)
    (h : (if b₁ then x else 0) + (if b₂ then y else 0) =
      (if b₃ then x else 0) + (if b₄ then y else 0)) :
    ((if b₁ then x else 0) = (if b₃ then x else 0) ∧
      (if b₂ then y else 0) = (if b₄ then y else 0)) ∨
    (x = y ∧ (if b₁ then x else 0) = (if b₄ then y else 0) ∧
      (if b₂ then y else 0) = (if b₃ then x else 0)) ∨
    (x = y ∧ (if b₁ then x else 0) = (if b₂ then y else 0) ∧
      (if b₃ then x else 0) = (if b₄ then y else 0)) := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  set a := if b₁ then x else 0
  set b := if b₂ then y else 0
  set c := if b₃ then x else 0
  set d := if b₄ then y else 0
  by_cases hac : a = c
  · exact .inl ⟨hac, add_left_cancel (hac ▸ h)⟩
  by_cases hbd : b = d
  · exact .inl ⟨add_right_cancel (hbd ▸ h), hbd⟩
  have hax : a + c = x := by
    dsimp only [a, c] at hac ⊢; cases b₁ <;> cases b₃ <;> simp_all
  have hby : b + d = y := by
    dsimp only [b, d] at hbd ⊢; cases b₂ <;> cases b₄ <;> simp_all
  have hxy : x = y := by
    apply CharTwo.add_eq_zero.1
    calc x + y = (a + c) + (b + d) := by rw [hax, hby]
      _ = (a + b) + (c + d) := by ring
      _ = (c + d) + (c + d) := by rw [h]
      _ = 0 := CharTwo.add_self_eq_zero _
  subst hxy
  by_cases had : a = d
  · exact .inr (.inl ⟨rfl, had, add_left_cancel (by rw [had, add_comm c] at h; exact h)⟩)
  · have hab : a = b := by
      have ha : a = 0 ∨ a = x := by dsimp only [a]; cases b₁ <;> simp
      have hb : b = 0 ∨ b = x := by dsimp only [b]; cases b₂ <;> simp
      have hd : d = 0 ∨ d = x := by dsimp only [d]; cases b₄ <;> simp
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hd with hd | hd <;>
        simp_all
    exact .inr (.inr ⟨rfl, hab, by
      have : c + d = 0 := by rw [← h, hab, CharTwo.add_self_eq_zero]
      exact CharTwo.add_eq_zero.1 this⟩)

/-- Over a finite field `F` of characteristic `2`, `wittTwoProdTwoOrbit F` is a Babai–Sós Sidon
set in `WittTwo F × F`. -/
theorem isBabaiSosSidon_wittTwoProdTwoOrbit (F : Type*) [Field F] [CharP F 2] [Fintype F]
    [DecidableEq F] :
    (wittTwoProdTwoOrbit F).IsBabaiSosSidon := by
  have hmem : ∀ p ∈ wittTwoProdTwoOrbit F,
      ∃ (t : F) (c : Bool), p = (WittTwo.teichmuller t, if c then t else 0) := by
    intro p hp
    simp only [wittTwoProdTwoOrbit, mem_union, mem_image, mem_univ, true_and] at hp
    rcases hp with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t, false, rfl⟩
    · exact ⟨t, true, rfl⟩
  intro p₁ hp₁ p₂ hp₂ p₃ hp₃ p₄ hp₄ heq
  obtain ⟨t₁, c₁, rfl⟩ := hmem p₁ hp₁
  obtain ⟨t₂, c₂, rfl⟩ := hmem p₂ hp₂
  obtain ⟨t₃, c₃, rfl⟩ := hmem p₃ hp₃
  obtain ⟨t₄, c₄, rfl⟩ := hmem p₄ hp₄
  have hsum : t₁ + t₂ = t₃ + t₄ := congrArg (fun p => p.1.fst) heq
  have hprod : t₁ * t₂ = t₃ * t₄ := by
    have := congrArg (fun p => p.1.snd) heq
    simpa [WittTwo.teichmuller] using this
  have hpair : (t₁ = t₃ ∧ t₂ = t₄) ∨ (t₁ = t₄ ∧ t₂ = t₃) := by
    have hfac : (t₁ - t₃) * (t₁ - t₄) = 0 := by linear_combination t₁ * hsum - hprod
    rcases mul_eq_zero.1 hfac with h | h
    · exact .inl ⟨sub_eq_zero.1 h, add_left_cancel (sub_eq_zero.1 h ▸ hsum)⟩
    · exact .inr ⟨sub_eq_zero.1 h, add_left_cancel (by rw [sub_eq_zero.1 h, add_comm t₃] at hsum; exact hsum)⟩
  have hz : (if c₁ then t₁ else 0) + (if c₂ then t₂ else 0) =
      (if c₃ then t₃ else 0) + (if c₄ then t₄ else 0) := congrArg Prod.snd heq
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases bool_pair_cases t₁ t₂ c₁ c₂ c₃ c₄ hz with ⟨e1, e2⟩ | ⟨rfl, e1, e2⟩ | ⟨rfl, e1, e2⟩
    · exact .inl ⟨Prod.ext rfl e1, Prod.ext rfl e2⟩
    · exact .inr (.inl ⟨Prod.ext rfl e1, Prod.ext rfl e2⟩)
    · exact .inr (.inr ⟨Prod.ext rfl e1, Prod.ext rfl e2⟩)
  · rw [add_comm (if c₃ then t₂ else 0) (if c₄ then t₁ else 0)] at hz
    rcases bool_pair_cases t₁ t₂ c₁ c₂ c₄ c₃ hz with ⟨e1, e2⟩ | ⟨rfl, e1, e2⟩ | ⟨rfl, e1, e2⟩
    · exact .inr (.inl ⟨Prod.ext rfl e1, Prod.ext rfl e2⟩)
    · exact .inl ⟨Prod.ext rfl e1, Prod.ext rfl e2⟩
    · exact .inr (.inr ⟨Prod.ext rfl e1, Prod.ext rfl e2.symm⟩)

/-- **Two-orbit theorem for `(ℤ / 4) ^ d × (ℤ / 2) ^ d`:** for every `d ≥ 1`, there is a
Babai–Sós Sidon set of size `2 · 2 ^ d - 1` (vs. `2 ^ d` from the quotient `(ℤ / 4) ^ d` and
`~ 1.26 · 2 ^ d` from Godsil–Imrich). -/
theorem exists_isBabaiSosSidon_pi_zmod_four_prod_two (d : ℕ) (hd : 1 ≤ d) :
    ∃ S : Finset ((Fin d → ZMod 4) × (Fin d → ZMod 2)),
      S.IsBabaiSosSidon ∧ #S = 2 * 2 ^ d - 1 := by
  classical
  let F := GaloisField 2 d
  have := Fintype.ofFinite F
  have hrank : Module.finrank (ZMod 2) F = d := GaloisField.finrank 2 (by omega)
  have hcard : Fintype.card F = 2 ^ d := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 d (by omega)]
  let bF := Module.finBasisOfFinrankEq (ZMod 2) F hrank
  let e : (WittTwo F × F) ≃+ ((Fin d → ZMod 4) × (Fin d → ZMod 2)) :=
    (WittTwo.addEquivPiZModFour hrank).symm.prodCongr bF.equivFun.toAddEquiv
  refine ⟨(wittTwoProdTwoOrbit F).image e,
    (isBabaiSosSidon_wittTwoProdTwoOrbit F).image_of_injective e.toAddMonoidHom e.injective, ?_⟩
  rw [card_image_of_injective _ e.injective, card_wittTwoProdTwoOrbit, hcard]

/-! ### Part 2: `WittEight F` (char-2 Witt vectors of length `3`) and `2 · 2 ^ d - 1` in `(ℤ / 8) ^ d` -/

/-- Witt vectors of length `3` over a field `F` of characteristic `2`, forming an abelian group
isomorphic to `(ℤ / 8) ^ d` when `|F| = 2 ^ d`. -/
@[ext]
structure WittEight (F : Type*) where
  c0 : F
  c1 : F
  c2 : F
deriving DecidableEq

namespace WittEight

variable {F : Type*} [Field F] [CharP F 2]

/-- The Witt addition carry formula in characteristic `2`. -/
def add (a b : WittEight F) : WittEight F :=
  ⟨a.c0 + b.c0,
   a.c1 + b.c1 + a.c0 * b.c0,
   a.c2 + b.c2 + a.c1 * b.c1 + a.c0 * b.c0 * (a.c1 + b.c1) +
     a.c0 * b.c0 * (a.c0 + b.c0) ^ 2⟩

def neg (a : WittEight F) : WittEight F :=
  ⟨a.c0, a.c1 + a.c0 ^ 2, a.c2 + a.c1 ^ 2 + a.c0 ^ 4 + a.c1 * a.c0 ^ 2⟩

instance : Zero (WittEight F) := ⟨⟨0, 0, 0⟩⟩
instance : Add (WittEight F) := ⟨add⟩
instance : Neg (WittEight F) := ⟨neg⟩

omit [CharP F 2] in @[simp] theorem zero_c0 : (0 : WittEight F).c0 = 0 := rfl
omit [CharP F 2] in @[simp] theorem zero_c1 : (0 : WittEight F).c1 = 0 := rfl
omit [CharP F 2] in @[simp] theorem zero_c2 : (0 : WittEight F).c2 = 0 := rfl
omit [CharP F 2] in @[simp] theorem add_c0 (a b : WittEight F) : (a + b).c0 = a.c0 + b.c0 := rfl
omit [CharP F 2] in @[simp] theorem add_c1 (a b : WittEight F) : (a + b).c1 = a.c1 + b.c1 + a.c0 * b.c0 := rfl
omit [CharP F 2] in @[simp] theorem add_c2 (a b : WittEight F) :
    (a + b).c2 = a.c2 + b.c2 + a.c1 * b.c1 + a.c0 * b.c0 * (a.c1 + b.c1) +
      a.c0 * b.c0 * (a.c0 + b.c0) ^ 2 := rfl

instance : AddCommGroup (WittEight F) where
  add_assoc a b c := by
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    ext
    · simp; ring
    · simp; ring
    · simp only [add_c0, add_c1, add_c2]
      apply sub_eq_zero.1
      ring_nf
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  neg_add_cancel a := by
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    ext
    · change a.c0 + a.c0 = 0; exact CharTwo.add_self_eq_zero _
    · change (a.c1 + a.c0 ^ 2) + a.c1 + a.c0 * a.c0 = 0
      apply sub_eq_zero.1; ring_nf; simp [h2]
    · change (a.c2 + a.c1 ^ 2 + a.c0 ^ 4 + a.c1 * a.c0 ^ 2) + a.c2 +
        (a.c1 + a.c0 ^ 2) * a.c1 + a.c0 * a.c0 * ((a.c1 + a.c0 ^ 2) + a.c1) +
        a.c0 * a.c0 * (a.c0 + a.c0) ^ 2 = 0
      apply sub_eq_zero.1; ring_nf
      have h4 : (4 : F) = 0 := by rw [show (4 : F) = 2 * 2 by norm_num, h2, zero_mul]
      have h6 : (6 : F) = 0 := by rw [show (6 : F) = 2 * 3 by norm_num, h2, zero_mul]
      simp [h2, h4, h6]
  nsmul := nsmulRec
  zsmul := zsmulRec

omit [CharP F 2] in
def equivProd : WittEight F ≃ F × F × F where
  toFun a := (a.c0, a.c1, a.c2)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [CharP F 2] in
instance [Fintype F] : Fintype (WittEight F) := Fintype.ofEquiv _ equivProd.symm

omit [Field F] [CharP F 2] in
theorem card [Fintype F] : Fintype.card (WittEight F) = Fintype.card F ^ 3 := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod, Fintype.card_prod]
  ring

theorem two_nsmul_eq (a : WittEight F) : 2 • a = ⟨0, a.c0 ^ 2, a.c1 ^ 2⟩ := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  rw [two_nsmul]; ext
  · simp [CharTwo.add_self_eq_zero]
  · simp [CharTwo.add_self_eq_zero, sq]
  · simp [CharTwo.add_self_eq_zero, sq]

theorem four_nsmul_eq (a : WittEight F) : 4 • a = ⟨0, 0, a.c0 ^ 4⟩ := by
  rw [show 4 = 2 * 2 from rfl, mul_nsmul, two_nsmul_eq, two_nsmul_eq]
  ext
  · simp
  · simp
  · simp; ring

theorem eight_nsmul_eq_zero (a : WittEight F) : 8 • a = 0 := by
  rw [show 8 = 2 * 4 from rfl, mul_nsmul, four_nsmul_eq, two_nsmul_eq]
  ext <;> simp

/-- `WittEight F` is isomorphic to `(ℤ / 8) ^ d` when `[Module.finrank (ZMod 2) F = d]`. -/
noncomputable def addEquivPiZModEight [Fintype F] [Module (ZMod 2) F] {d : ℕ}
    (hd : Module.finrank (ZMod 2) F = d) :
    (Fin d → ZMod 8) ≃+ WittEight F := by
  classical
  letI : Module (ZMod 8) (WittEight F) := AddCommGroup.zmodModule eight_nsmul_eq_zero
  have : Module.Finite (ZMod 2) F := Module.Finite.of_finite
  let b := Module.finBasisOfFinrankEq (ZMod 2) F hd
  let τ : F → WittEight F := fun x => ⟨x, 0, 0⟩
  let φ := Fintype.linearCombination (ZMod 8) fun i => τ (b i)
  let c0Hom : WittEight F →+ F :=
    { toFun := c0, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h0 : ∀ n, (φ n).c0 = ∑ i, (n i).val • b i := fun n => by
    change c0Hom (φ n) = _
    simp only [φ, Fintype.linearCombination_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_nsmul c0Hom (n i).val (τ (b i))
  have hA : ∀ x : F, ∃ n, (φ n).c0 = x := fun x => by
    refine ⟨fun i => ((b.repr x i).val : ZMod 8), ?_⟩
    rw [h0]
    conv_rhs => rw [← b.sum_repr x]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (b.repr x i).val < 8 := (ZMod.val_lt _).trans (by norm_num)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt h2, ← Nat.cast_smul_eq_nsmul (ZMod 2),
      ZMod.natCast_zmod_val]
  have hC2 : ∀ z : F, ∃ n, φ n = ⟨0, 0, z⟩ := fun z => by
    have hsurj : Function.Surjective (fun x : F => x ^ 4) :=
      (Finite.injective_iff_surjective.1 fun x y hxy => by
        have h1 : (x ^ 2) ^ 2 = (y ^ 2) ^ 2 := by simpa [← pow_mul] using hxy
        exact frobenius_inj F 2 (frobenius_inj F 2 h1))
    obtain ⟨s, rfl⟩ := hsurj z
    obtain ⟨n, hn⟩ := hA s
    exact ⟨4 • n, by rw [map_nsmul, four_nsmul_eq, hn]⟩
  have hC1 : ∀ y z : F, ∃ n, φ n = ⟨0, y, z⟩ := fun y z => by
    obtain ⟨s, rfl⟩ := (Finite.injective_iff_surjective.1 (frobenius_inj F 2)) y
    obtain ⟨n₁, hn₁⟩ := hA s
    have h2n : (2 • n₁ |> φ) = ⟨0, s ^ 2, (φ n₁).c1 ^ 2⟩ := by
      rw [map_nsmul, two_nsmul_eq, hn₁]
    obtain ⟨n₂, hn₂⟩ := hC2 (z + (φ n₁).c1 ^ 2)
    refine ⟨2 • n₁ + n₂, ?_⟩
    rw [map_add, h2n, hn₂]
    ext
    · simp
    · simp [frobenius_def]
    · dsimp
      have hsq : ∀ x : F, x + (z + x) = z := fun x => by
        rw [← add_assoc, add_comm x z, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      simp [hsq]
  have hsurj : Function.Surjective φ := fun g => by
    obtain ⟨n₁, hn₁⟩ := hA g.c0
    obtain ⟨n₂, hn₂⟩ := hC1 (g - φ n₁).c1 (g - φ n₁).c2
    have hdiff : g - φ n₁ = ⟨0, (g - φ n₁).c1, (g - φ n₁).c2⟩ := by
      ext
      · change c0Hom (g - φ n₁) = 0; rw [map_sub, sub_eq_zero]; exact hn₁.symm
      · rfl
      · rfl
    refine ⟨n₁ + n₂, ?_⟩
    rw [map_add, hn₂, ← hdiff, add_sub_cancel]
  have hcard : Fintype.card (Fin d → ZMod 8) = Fintype.card (WittEight F) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, card,
      Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hd, ← pow_mul, mul_comm, pow_mul]
    norm_num
  exact AddEquiv.ofBijective φ.toAddMonoidHom
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, hcard⟩)

/-- The two-orbit set `{(t, 0, 0) : t ∈ F} ∪ {(t, 0, t ^ 4) : t ∈ F \ {0}}` in `WittEight F`
(i.e. `T* ∪ 5 T* ∪ {0}`). -/
def twoOrbitFinset (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Finset (WittEight F) :=
  (univ.image fun t : F => (⟨t, 0, 0⟩ : WittEight F)) ∪
  (univ.image fun t : F => (⟨t, 0, t ^ 4⟩ : WittEight F))

theorem card_twoOrbitFinset (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    #(twoOrbitFinset F) = 2 * Fintype.card F - 1 := by
  let S₀ : Finset (WittEight F) := univ.image fun t : F => ⟨t, 0, 0⟩
  let S₁ : Finset (WittEight F) := univ.image fun t : F => ⟨t, 0, t ^ 4⟩
  have h0 : #S₀ = Fintype.card F := card_image_of_injective _ fun _ _ h => congrArg c0 h
  have h1 : #S₁ = Fintype.card F := card_image_of_injective _ fun _ _ h => congrArg c0 h
  have hinter : S₀ ∩ S₁ = {⟨0, 0, 0⟩} := by
    ext ⟨x, y, z⟩
    simp only [S₀, S₁, mem_inter, mem_image, mem_univ, true_and, mem_singleton,
      WittEight.mk.injEq]
    constructor
    · rintro ⟨⟨t₁, ht₁, hy, hz⟩, ⟨t₂, ht₂, _, hz₂⟩⟩
      have ht : t₁ = t₂ := ht₁.trans ht₂.symm
      subst ht ht₂
      have ht0 : t₁ = 0 := eq_zero_of_pow_eq_zero (hz₂.trans hz.symm)
      subst ht0; exact ⟨rfl, hy.symm, by simpa using hz.symm⟩
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨⟨0, rfl, rfl, rfl⟩, ⟨0, rfl, rfl, by simp⟩⟩
  have hc := card_union_add_card_inter S₀ S₁
  rw [h0, h1, hinter, card_singleton] at hc
  change #(S₀ ∪ S₁) = 2 * Fintype.card F - 1
  omega

theorem isBabaiSosSidon_twoOrbitFinset (F : Type*) [Field F] [CharP F 2] [Fintype F]
    [DecidableEq F] :
    (twoOrbitFinset F).IsBabaiSosSidon := by
  have hmem : ∀ p ∈ twoOrbitFinset F,
      ∃ (t : F) (c : Bool), p = ⟨t, 0, if c then t ^ 4 else 0⟩ := by
    intro p hp
    simp only [twoOrbitFinset, mem_union, mem_image, mem_univ, true_and] at hp
    rcases hp with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t, false, rfl⟩
    · exact ⟨t, true, rfl⟩
  intro p₁ hp₁ p₂ hp₂ p₃ hp₃ p₄ hp₄ heq
  obtain ⟨t₁, c₁, rfl⟩ := hmem p₁ hp₁
  obtain ⟨t₂, c₂, rfl⟩ := hmem p₂ hp₂
  obtain ⟨t₃, c₃, rfl⟩ := hmem p₃ hp₃
  obtain ⟨t₄, c₄, rfl⟩ := hmem p₄ hp₄
  have hsum : t₁ + t₂ = t₃ + t₄ := congrArg c0 heq
  have hprod : t₁ * t₂ = t₃ * t₄ := by simpa using congrArg c1 heq
  have hpair : (t₁ = t₃ ∧ t₂ = t₄) ∨ (t₁ = t₄ ∧ t₂ = t₃) := by
    have hfac : (t₁ - t₃) * (t₁ - t₄) = 0 := by linear_combination t₁ * hsum - hprod
    rcases mul_eq_zero.1 hfac with h | h
    · exact .inl ⟨sub_eq_zero.1 h, add_left_cancel (sub_eq_zero.1 h ▸ hsum)⟩
    · exact .inr ⟨sub_eq_zero.1 h, add_left_cancel (by rw [sub_eq_zero.1 h, add_comm t₃] at hsum; exact hsum)⟩
  have h4eq : ∀ x y : F, x ^ 4 = y ^ 4 → x = y := fun x y hxy =>
    frobenius_inj F 2 (frobenius_inj F 2 (by
      change (x ^ 2) ^ 2 = (y ^ 2) ^ 2; rwa [← pow_mul, ← pow_mul]))
  have h2eq : (if c₁ then t₁ ^ 4 else 0) + (if c₂ then t₂ ^ 4 else 0) =
      (if c₃ then t₃ ^ 4 else 0) + (if c₄ then t₄ ^ 4 else 0) := by
    have := congrArg c2 heq
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [add_c2, hsum, hprod] using this
    · simp only [add_c2, add_zero, mul_zero] at this
      rw [hsum, hprod] at this
      linear_combination this
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases bool_pair_cases (t₁ ^ 4) (t₂ ^ 4) c₁ c₂ c₃ c₄ h2eq with ⟨e1, e2⟩ | ⟨heq4, e1, e2⟩ | ⟨heq4, e1, e2⟩
    · exact .inl ⟨by ext <;> simp [e1], by ext <;> simp [e2]⟩
    · obtain rfl := h4eq t₁ t₂ heq4
      exact .inr (.inl ⟨by ext <;> simp [e1], by ext <;> simp [e2]⟩)
    · obtain rfl := h4eq t₁ t₂ heq4
      exact .inr (.inr ⟨by ext <;> simp [e1], by ext <;> simp [e2]⟩)
  · rw [add_comm (if c₃ then t₂ ^ 4 else 0) (if c₄ then t₁ ^ 4 else 0)] at h2eq
    rcases bool_pair_cases (t₁ ^ 4) (t₂ ^ 4) c₁ c₂ c₄ c₃ h2eq with ⟨e1, e2⟩ | ⟨heq4, e1, e2⟩ | ⟨heq4, e1, e2⟩
    · exact .inr (.inl ⟨by ext <;> simp [e1], by ext <;> simp [e2]⟩)
    · obtain rfl := h4eq t₁ t₂ heq4
      exact .inl ⟨by ext <;> simp [e1], by ext <;> simp [e2]⟩
    · obtain rfl := h4eq t₁ t₂ heq4
      exact .inr (.inr ⟨by ext <;> simp [e1], by ext <;> simp [e2]⟩)

end WittEight

/-- **Two-orbit theorem for `(ℤ / 8) ^ d`:** for every `d ≥ 1`, there is a Babai–Sós Sidon set
of size `2 · 2 ^ d - 1` (vs. `2 ^ d` from the Teichmüller set and `~ 1.26 · 2 ^ d` from
Godsil–Imrich). -/
theorem exists_isBabaiSosSidon_pi_zmod_eight (d : ℕ) (hd : 1 ≤ d) :
    ∃ S : Finset (Fin d → ZMod 8), S.IsBabaiSosSidon ∧ #S = 2 * 2 ^ d - 1 := by
  classical
  let F := GaloisField 2 d
  have := Fintype.ofFinite F
  have hrank : Module.finrank (ZMod 2) F = d := GaloisField.finrank 2 (by omega)
  have hcard : Fintype.card F = 2 ^ d := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 d (by omega)]
  let e := (WittEight.addEquivPiZModEight hrank).symm
  refine ⟨(WittEight.twoOrbitFinset F).image e,
    (WittEight.isBabaiSosSidon_twoOrbitFinset F).image_of_injective e.toAddMonoidHom e.injective, ?_⟩
  rw [card_image_of_injective _ e.injective, WittEight.card_twoOrbitFinset, hcard]

end SidonTwoOrbits
