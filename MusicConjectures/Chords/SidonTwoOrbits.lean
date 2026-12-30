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

/-! ### Part 3: Exact optimality inside `T × F` and `T + 4 G`, and the general `T × H` bound

In `WittTwo F × F` (and `WittEight F`), the two-orbit sets above lie inside the `q ^ 2`-element
slice `T × F` (respectively `T + 4 G`), where every element has zero `2 G` coordinate.
We prove a general fiber-packing Cauchy–Schwarz bound showing that inside `T × H` (for any finite
elementary abelian `2`-group `H`), every Babai–Sós Sidon set obeys
`#S ^ 2 ≤ |F| * (#S + 2 * (|H| - 1))`.

Consequences:
* When `|H| = |F|`, this forces `#S ≤ 2 * |F| - 1`, so **both** two-orbit constructions in this
  file attain the **exact maximum** inside `T × F` and `T + 4 G`.
* When `|H| = |F| ^ 2` (the group `(ℤ / 4) ^ a × (ℤ / 2) ^ (2 a)` of order `n = |F| ^ 4`), any
  Sidon set in `T × H` obeys `#S ^ 2 ≤ |F| * (#S + 2 * |F| ^ 2 - 2)` (exponent `3 / 8`), showing
  that varying the `2 G` coordinate — as `SidonHermitian.lean` does to reach `n ^ (13 / 32)` — is
  strictly necessary. -/

/-- **Fiber-packing Cauchy–Schwarz bound.** Let `H` be a finite elementary abelian `2`-group
(`∀ x : H, x + x = 0`), and let `S : Finset (K × H)` have the property that:
1. every fiber `{v ∈ H | (t, v) ∈ S}` is Babai–Sós Sidon in `H`;
2. for distinct `t₁ ≠ t₂`, if `(t₁, v₁), (t₂, v₂), (t₁, v₃), (t₂, v₄) ∈ S` and
   `v₁ + v₂ = v₃ + v₄`, then `v₁ = v₃ ∧ v₂ = v₄`.

Then `#S ^ 2 ≤ |K| * (#S + 2 * (|H| - 1))`. -/
theorem card_sq_le_of_fiber_sidon_disjoint_diffs {K H : Type*} [Fintype K] [DecidableEq K]
    [AddCommGroup H] [Fintype H] [DecidableEq H]
    (h2 : ∀ x : H, x + x = 0) (S : Finset (K × H))
    (hfib : ∀ t : K, ∀ v₁ v₂ v₃ v₄ : H,
      (t, v₁) ∈ S → (t, v₂) ∈ S → (t, v₃) ∈ S → (t, v₄) ∈ S →
      v₁ + v₂ = v₃ + v₄ →
      (v₁ = v₃ ∧ v₂ = v₄) ∨ (v₁ = v₄ ∧ v₂ = v₃) ∨ (v₁ = v₂ ∧ v₃ = v₄))
    (hcross : ∀ t₁ t₂ : K, t₁ ≠ t₂ → ∀ v₁ v₂ v₃ v₄ : H,
      (t₁, v₁) ∈ S → (t₂, v₂) ∈ S → (t₁, v₃) ∈ S → (t₂, v₄) ∈ S →
      v₁ + v₂ = v₃ + v₄ → v₁ = v₃ ∧ v₂ = v₄) :
    #S ^ 2 ≤ Fintype.card K * (#S + 2 * (Fintype.card H - 1)) := by
  let V : K → Finset H := fun t => (S.filter fun p => p.1 = t).image Prod.snd
  let D : K → Finset H := fun t => (V t).offDiag.image fun p => p.1 + p.2
  have hmemV : ∀ t v, v ∈ V t ↔ (t, v) ∈ S := by
    intro t v
    simp only [V, mem_image, mem_filter, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩; exact hab
    · intro h; exact ⟨t, v, ⟨h, rfl⟩, rfl⟩
  have hD_card : ∀ t : K, 2 * #(D t) = #(V t) * (#(V t) - 1) := by
    intro t
    have hsum_eq : ∑ d ∈ D t, #(((V t).offDiag).filter fun p => p.1 + p.2 = d) =
        #((V t).offDiag) := by
      rw [← card_biUnion]
      · congr 1
        ext p
        simp only [D, mem_biUnion, mem_image, mem_filter, mem_offDiag]
        constructor
        · rintro ⟨d, _, hp, _⟩; exact hp
        · intro hp; exact ⟨p.1 + p.2, ⟨p, hp, rfl⟩, hp, rfl⟩
      · intro d₁ _ d₂ _ hne
        exact Finset.disjoint_left.2 fun p h1 h2 =>
          hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
    have htwo : ∀ d ∈ D t, #(((V t).offDiag).filter fun p => p.1 + p.2 = d) = 2 := by
      intro d hd
      simp only [D, mem_image, mem_offDiag] at hd
      obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩ := hd
      have hpair : ((V t).offDiag).filter (fun p => p.1 + p.2 = a + b) = {(a, b), (b, a)} := by
        ext ⟨c, e⟩
        simp only [mem_filter, mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hc, he, hce⟩, hsum⟩
          rcases hfib t c e a b ((hmemV t c).1 hc) ((hmemV t e).1 he)
              ((hmemV t a).1 ha) ((hmemV t b).1 hb) hsum with h | h | h
          · exact .inl h
          · exact .inr h
          · exact absurd h.1 hce
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨ha, hb, hab⟩, rfl⟩
          · exact ⟨⟨hb, ha, hab.symm⟩, add_comm _ _⟩
      rw [hpair, card_pair (fun h => hab (congrArg Prod.fst h))]
    rw [sum_congr rfl htwo, sum_const, smul_eq_mul, mul_comm] at hsum_eq
    have hoff : #((V t).offDiag) = #(V t) * (#(V t) - 1) := by
      rw [offDiag_card]
      exact (Nat.mul_sub_one #(V t) #(V t)).symm
    exact hsum_eq.trans hoff
  have hD_nz : ∀ t : K, (0 : H) ∉ D t := by
    intro t h0
    simp only [D, mem_image, mem_offDiag] at h0
    obtain ⟨⟨a, b⟩, ⟨_, _, hab⟩, hsum⟩ := h0
    have heq : a = b := by
      calc a = a + 0 := (add_zero a).symm
        _ = a + (b + b) := by rw [h2 b]
        _ = (a + b) + b := by rw [add_assoc]
        _ = b := by rw [hsum, zero_add]
    exact hab heq
  have hD_disj : Set.PairwiseDisjoint ((univ : Finset K) : Set K) D := by
    intro t₁ _ t₂ _ hne
    refine Finset.disjoint_left.2 fun d hd₁ hd₂ => ?_
    simp only [D, mem_image, mem_offDiag] at hd₁ hd₂
    obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, h1⟩ := hd₁
    obtain ⟨⟨c, e⟩, ⟨hc, he, _⟩, h2'⟩ := hd₂
    have hadd : a + c = b + e := by
      have hce : a + b = c + e := h1.trans h2'.symm
      calc a + c = a + b + b + c := by rw [add_assoc a b b, h2 b, add_zero]
        _ = (a + b) + (b + c) := by abel
        _ = (c + e) + (b + c) := by rw [hce]
        _ = b + e + (c + c) := by abel
        _ = b + e := by rw [h2 c, add_zero]
    exact hab (hcross t₁ t₂ hne a c b e ((hmemV t₁ a).1 ha) ((hmemV t₂ c).1 hc)
      ((hmemV t₁ b).1 hb) ((hmemV t₂ e).1 he) hadd).1
  have hsum_V : ∑ t : K, #(V t) = #S := by
    have hcard_fib : ∀ t : K, #(V t) = #(S.filter fun p => p.1 = t) := fun t =>
      card_image_of_injOn fun p hp q hq h =>
        Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm) h
    simp_rw [hcard_fib]
    rw [← card_biUnion]
    · congr 1; ext p; simp
    · intro t₁ _ t₂ _ hne
      exact Finset.disjoint_left.2 fun p h1 h2 =>
        hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
  have hsum_D : ∑ t : K, #(D t) ≤ Fintype.card H - 1 := by
    rw [← card_biUnion hD_disj]
    have hsub : univ.biUnion D ⊆ univ.erase 0 := by
      intro d hd
      simp only [mem_biUnion, mem_univ, true_and] at hd
      obtain ⟨t, ht⟩ := hd
      exact mem_erase.2 ⟨fun h0 => hD_nz t (h0 ▸ ht), mem_univ d⟩
    exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ 0), card_univ])
  have hsum_sq : ∑ t : K, #(V t) ^ 2 = #S + 2 * ∑ t : K, #(D t) := by
    rw [← hsum_V, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [hD_card t]
    cases #(V t) with
    | zero => simp
    | succ m => rw [Nat.add_sub_cancel]; ring
  have hcs : (∑ t : K, #(V t)) ^ 2 ≤ Fintype.card K * ∑ t : K, #(V t) ^ 2 := by
    have hnn : (0 : ℤ) ≤ ∑ a : K, ∑ b : K, ((#(V a) : ℤ) - (#(V b) : ℤ)) ^ 2 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ a : K, ∑ b : K, ((#(V a) : ℤ) - (#(V b) : ℤ)) ^ 2 =
        2 * ((Fintype.card K : ℤ) * ∑ a : K, (#(V a) : ℤ) ^ 2 - (∑ a : K, (#(V a) : ℤ)) ^ 2) := by
      simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
        ← mul_sum, ← sum_mul]
      rw [← mul_sum]
      ring
    have hz : (∑ t : K, (#(V t) : ℤ)) ^ 2 ≤ (Fintype.card K : ℤ) * ∑ t : K, (#(V t) : ℤ) ^ 2 := by
      linarith
    exact_mod_cast hz
  rw [hsum_V, hsum_sq] at hcs
  calc #S ^ 2 ≤ Fintype.card K * (#S + 2 * ∑ t : K, #(D t)) := hcs
    _ ≤ Fintype.card K * (#S + 2 * (Fintype.card H - 1)) := by gcongr

/-- When `|H| = |K|`, the fiber-packing bound gives `#S ≤ 2 * |K| - 1`. -/
theorem card_le_two_mul_sub_one_of_fiber_sidon_disjoint_diffs {K H : Type*} [Fintype K]
    [DecidableEq K] [AddCommGroup H] [Fintype H] [DecidableEq H]
    (h2 : ∀ x : H, x + x = 0) (hcard : Fintype.card H = Fintype.card K)
    (S : Finset (K × H))
    (hfib : ∀ t : K, ∀ v₁ v₂ v₃ v₄ : H,
      (t, v₁) ∈ S → (t, v₂) ∈ S → (t, v₃) ∈ S → (t, v₄) ∈ S →
      v₁ + v₂ = v₃ + v₄ →
      (v₁ = v₃ ∧ v₂ = v₄) ∨ (v₁ = v₄ ∧ v₂ = v₃) ∨ (v₁ = v₂ ∧ v₃ = v₄))
    (hcross : ∀ t₁ t₂ : K, t₁ ≠ t₂ → ∀ v₁ v₂ v₃ v₄ : H,
      (t₁, v₁) ∈ S → (t₂, v₂) ∈ S → (t₁, v₃) ∈ S → (t₂, v₄) ∈ S →
      v₁ + v₂ = v₃ + v₄ → v₁ = v₃ ∧ v₂ = v₄) :
    #S ≤ 2 * Fintype.card K - 1 := by
  have hsq := card_sq_le_of_fiber_sidon_disjoint_diffs h2 S hfib hcross
  rw [hcard] at hsq
  have hpos : 0 < Fintype.card K := hcard ▸ Fintype.card_pos_iff.2 ⟨0⟩
  by_contra hgt
  push Not at hgt
  have hsq' : (#S : ℤ) ^ 2 ≤ (Fintype.card K : ℤ) * ((#S : ℤ) + 2 * ((Fintype.card K : ℤ) - 1)) := by
    have hnat : (Fintype.card K - 1 : ℕ) = ((Fintype.card K : ℤ) - 1).toNat := by omega
    have hcast : ((Fintype.card K - 1 : ℕ) : ℤ) = (Fintype.card K : ℤ) - 1 := by omega
    have := Nat.cast_le (α := ℤ).2 hsq
    push_cast at this
    rwa [hcast] at this
  have h1 : 2 * (Fintype.card K : ℤ) ≤ (#S : ℤ) := by omega
  nlinarith

/-- **No-go inside `T × H` for `WittTwo F × H`:** for any finite elementary abelian `2`-group `H`,
every Babai–Sós Sidon set `S ⊆ T × H` satisfies `#S ^ 2 ≤ |F| * (#S + 2 * (|H| - 1))`. -/
theorem card_sq_le_of_isBabaiSosSidon_wittTwo_prod_two_torsion {F H : Type*} [Field F] [CharP F 2]
    [Fintype F] [DecidableEq F] [AddCommGroup H] [Fintype H] [DecidableEq H]
    (h2H : ∀ x : H, x + x = 0) (S : Finset (WittTwo F × H))
    (hS : S.IsBabaiSosSidon) (hT : ∀ p ∈ S, p.1.snd = 0) :
    #S ^ 2 ≤ Fintype.card F * (#S + 2 * (Fintype.card H - 1)) := by
  let proj : WittTwo F × H → F × H := fun p => (p.1.fst, p.2)
  have hinj : Set.InjOn proj (S : Set _) := by
    intro p hp q hq h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext (by ext; exact h1; exact (hT p hp).trans (hT q hq).symm) h2
  have hcardS : #(S.image proj) = #S := card_image_of_injOn hinj
  rw [← hcardS]
  apply card_sq_le_of_fiber_sidon_disjoint_diffs h2H (S.image proj)
  · intro t v₁ v₂ v₃ v₄ m1 m2 m3 m4 heq
    have hmem' : ∀ v, (t, v) ∈ S.image proj → (WittTwo.teichmuller t, v) ∈ S := by
      intro v hv
      simp only [mem_image, proj] at hv
      obtain ⟨p, hp, hpe⟩ := hv
      have hp1 : p.1.fst = t := congrArg Prod.fst hpe
      have hp2 : p.2 = v := congrArg Prod.snd hpe
      have hpeq : p = (WittTwo.teichmuller t, v) :=
        Prod.ext (by ext; exact hp1; exact hT p hp) hp2
      exact hpeq ▸ hp
    have hsum : (WittTwo.teichmuller t, v₁) + (WittTwo.teichmuller t, v₂) =
        (WittTwo.teichmuller t, v₃) + (WittTwo.teichmuller t, v₄) :=
      Prod.ext rfl heq
    rcases hS _ (hmem' v₁ m1) _ (hmem' v₂ m2) _ (hmem' v₃ m3) _ (hmem' v₄ m4) hsum with
      ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact .inl ⟨congrArg Prod.snd e1, congrArg Prod.snd e2⟩
    · exact .inr (.inl ⟨congrArg Prod.snd e1, congrArg Prod.snd e2⟩)
    · exact .inr (.inr ⟨congrArg Prod.snd e1, congrArg Prod.snd e2⟩)
  · intro t₁ t₂ hne v₁ v₂ v₃ v₄ m1 m2 m3 m4 heq
    have hmem' : ∀ t v, (t, v) ∈ S.image proj → (WittTwo.teichmuller t, v) ∈ S := by
      intro t v hv
      simp only [mem_image, proj] at hv
      obtain ⟨p, hp, hpe⟩ := hv
      have hp1 : p.1.fst = t := congrArg Prod.fst hpe
      have hp2 : p.2 = v := congrArg Prod.snd hpe
      have hpeq : p = (WittTwo.teichmuller t, v) :=
        Prod.ext (by ext; exact hp1; exact hT p hp) hp2
      exact hpeq ▸ hp
    have hsum : (WittTwo.teichmuller t₁, v₁) + (WittTwo.teichmuller t₂, v₂) =
        (WittTwo.teichmuller t₁, v₃) + (WittTwo.teichmuller t₂, v₄) :=
      Prod.ext rfl heq
    rcases hS _ (hmem' t₁ v₁ m1) _ (hmem' t₂ v₂ m2) _ (hmem' t₁ v₃ m3) _ (hmem' t₂ v₄ m4) hsum with
      ⟨e1, e2⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
    · exact ⟨congrArg Prod.snd e1, congrArg Prod.snd e2⟩
    · exact absurd (congrArg (fun p => p.1.fst) e1) hne
    · exact absurd (congrArg (fun p => p.1.fst) e1) hne

/-- **Exact optimality in `WittTwo F × F`:** every Babai–Sós Sidon set contained in `T × F`
has at most `2 * |F| - 1` elements, attained by `wittTwoProdTwoOrbit F`. -/
theorem card_le_of_isBabaiSosSidon_wittTwo_teichmuller {F : Type*} [Field F] [CharP F 2]
    [Fintype F] [DecidableEq F] (S : Finset (WittTwo F × F))
    (hS : S.IsBabaiSosSidon) (hT : ∀ p ∈ S, p.1.snd = 0) :
    #S ≤ 2 * Fintype.card F - 1 := by
  have hsq := card_sq_le_of_isBabaiSosSidon_wittTwo_prod_two_torsion
    (fun x : F => CharTwo.add_self_eq_zero x) S hS hT
  have hpos : 0 < Fintype.card F := Fintype.card_pos
  by_contra hgt
  push Not at hgt
  have hsq' : (#S : ℤ) ^ 2 ≤ (Fintype.card F : ℤ) * ((#S : ℤ) + 2 * ((Fintype.card F : ℤ) - 1)) := by
    have hcast : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 := by omega
    have := Nat.cast_le (α := ℤ).2 hsq
    push_cast at this
    rwa [hcast] at this
  have h1 : 2 * (Fintype.card F : ℤ) ≤ (#S : ℤ) := by omega
  nlinarith

/-- **Exact optimality in `WittEight F`:** every Babai–Sós Sidon set contained in `T + 4 G`
(i.e. `p.c1 = 0`) has at most `2 * |F| - 1` elements, attained by `WittEight.twoOrbitFinset F`. -/
theorem card_le_of_isBabaiSosSidon_wittEight_teichmuller {F : Type*} [Field F] [CharP F 2]
    [Fintype F] [DecidableEq F] (S : Finset (WittEight F))
    (hS : S.IsBabaiSosSidon) (hT : ∀ p ∈ S, p.c1 = 0) :
    #S ≤ 2 * Fintype.card F - 1 := by
  let proj : WittEight F → F × F := fun p => (p.c0, p.c2)
  have hinj : Set.InjOn proj (S : Set _) := by
    intro p hp q hq h
    obtain ⟨h0, h2⟩ := Prod.ext_iff.1 h
    ext
    · exact h0
    · exact (hT p hp).trans (hT q hq).symm
    · exact h2
  have hcardS : #(S.image proj) = #S := card_image_of_injOn hinj
  rw [← hcardS]
  apply card_le_two_mul_sub_one_of_fiber_sidon_disjoint_diffs
    (fun x : F => CharTwo.add_self_eq_zero x) rfl (S.image proj)
  · intro t v₁ v₂ v₃ v₄ m1 m2 m3 m4 heq
    have hmem' : ∀ v, (t, v) ∈ S.image proj → (⟨t, 0, v⟩ : WittEight F) ∈ S := by
      intro v hv
      simp only [mem_image, proj] at hv
      obtain ⟨p, hp, hpe⟩ := hv
      have h0 : p.c0 = t := congrArg Prod.fst hpe
      have h2 : p.c2 = v := congrArg Prod.snd hpe
      have hpeq : p = ⟨t, 0, v⟩ := by ext; exact h0; exact hT p hp; exact h2
      exact hpeq ▸ hp
    have hsum : (⟨t, 0, v₁⟩ : WittEight F) + ⟨t, 0, v₂⟩ = ⟨t, 0, v₃⟩ + ⟨t, 0, v₄⟩ := by
      ext
      · rfl
      · rfl
      · simp [WittEight.add_c2, heq]
    rcases hS _ (hmem' v₁ m1) _ (hmem' v₂ m2) _ (hmem' v₃ m3) _ (hmem' v₄ m4) hsum with
      ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact .inl ⟨congrArg WittEight.c2 e1, congrArg WittEight.c2 e2⟩
    · exact .inr (.inl ⟨congrArg WittEight.c2 e1, congrArg WittEight.c2 e2⟩)
    · exact .inr (.inr ⟨congrArg WittEight.c2 e1, congrArg WittEight.c2 e2⟩)
  · intro t₁ t₂ hne v₁ v₂ v₃ v₄ m1 m2 m3 m4 heq
    have hmem' : ∀ t v, (t, v) ∈ S.image proj → (⟨t, 0, v⟩ : WittEight F) ∈ S := by
      intro t v hv
      simp only [mem_image, proj] at hv
      obtain ⟨p, hp, hpe⟩ := hv
      have h0 : p.c0 = t := congrArg Prod.fst hpe
      have h2 : p.c2 = v := congrArg Prod.snd hpe
      have hpeq : p = ⟨t, 0, v⟩ := by ext; exact h0; exact hT p hp; exact h2
      exact hpeq ▸ hp
    have hsum : (⟨t₁, 0, v₁⟩ : WittEight F) + ⟨t₂, 0, v₂⟩ = ⟨t₁, 0, v₃⟩ + ⟨t₂, 0, v₄⟩ := by
      ext
      · rfl
      · rfl
      · simp [WittEight.add_c2, heq]
    rcases hS _ (hmem' t₁ v₁ m1) _ (hmem' t₂ v₂ m2) _ (hmem' t₁ v₃ m3) _ (hmem' t₂ v₄ m4) hsum with
      ⟨e1, e2⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
    · exact ⟨congrArg WittEight.c2 e1, congrArg WittEight.c2 e2⟩
    · exact absurd (congrArg WittEight.c0 e1) hne
    · exact absurd (congrArg WittEight.c0 e1) hne

end SidonTwoOrbits
