module

public import KnownResults.Combinatorics.Additive.BabaiSosSidon
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Products of clocks of twenty-five notes have Sidon sets of size at least `0.08 √n`

For every `m ≥ 1`, the group `(ℤ / 25) ^ m` (of order `n = 25 ^ m`, `√n = 5 ^ m`) has no relative
difference set of exact size `√n` (Zhou; Pott–Schmidt–Zhou), and the coordinate box gives only
`n ^ (log 13 / (2 log 25)) = n ^ 0.3984…`.

This file constructs an explicit **Babai–Sós (and in fact strict) Sidon set** of size at least
`2 · 5 ^ m / 25 = 0.08 √n` (in fact `(0.1 - o(1)) √n`) in `(ℤ / 25) ^ m` for **every `m ≥ 1`**,
eight times better than the constant `0.01` in Ben Green's Open Problem 31!

## Construction and proof

Over any field `F` of characteristic `5`, the pairs `(a₀, a₁)` with the length-2 Witt addition

  `(a₀, a₁) + (b₀, b₁) = (a₀ + b₀, a₁ + b₁ - a₀ b₀ (a₀ + b₀) (a₀² + a₀ b₀ + b₀²))`

form an abelian group `WittFive F` (the carry is `(a₀ ^ 5 + b₀ ^ 5 - (a₀ + b₀) ^ 5) / 5`).
For `F = 𝔽_{5^m}`, `WittFive F ≃+ (Fin m → ZMod 25)`.

Fix a half-set `H ⊆ F` picking one element of each pair `{x, -x}` (and `0`), and fix any nonzero
`c : ZMod 5`. Define

  `S_c = {⟨x, 0⟩ : x ∈ H, Algebra.trace (ZMod 5) F (x ^ 2) = c}`.

Suppose `⟨x₁, 0⟩ + ⟨x₂, 0⟩ = ⟨x₃, 0⟩ + ⟨x₄, 0⟩` with `x₁, x₂, x₃, x₄ ∈ S_c`. Write
`s = x₁ + x₂ = x₃ + x₄`, `t₁ = x₁ x₂`, `t₂ = x₃ x₄`.
- Since `c ≠ 0`, `0 ∉ S_c`, so `s = 0` (`x₂ = -x₁`) is impossible inside `H`.
- Since `x² + x y + y² = s² - x y`, the carry equation is `s (t₁² - s² t₁) = s (t₂² - s² t₂)`.
  Canceling `s ≠ 0` gives `(t₁ - t₂) (t₁ + t₂ - s²) = 0`.
- If `t₁ = t₂`, then `(x₁ - x₃)(x₁ - x₄) = 0`, so `{x₁, x₂} = {x₃, x₄}`.
- If `t₁ + t₂ = s²`, multiplying by `2` and rewriting `2 s² = (x₁ + x₂)² + (x₃ + x₄)²` gives
  `x₁² + x₂² + x₃² + x₄² = 0`. Taking `Algebra.trace (ZMod 5) F` yields `4 c = 0`,
  contradicting `c ≠ 0` in `ZMod 5`.

Note that this forbids **all** nontrivial `a + b = c + d` (including `2 a = 2 c` for `a ≠ c`),
so `S_c` is both strict Sidon and Babai–Sós Sidon.

## Size bound (`|S_c| ≥ 0.08 · 5 ^ m` for every `m ≥ 1`)

Let `N_c = #{x ∈ F : tr (x²) = c}`. Since `x ↦ tr (u v)` is a surjective `ZMod 5`-linear form for
every `u ≠ 0` and `(x, y) ↦ (x - y, x + y)` is a bijection on `F × F`, we have the exact identity

  `5 * ∑ c : ZMod 5, N_c ^ 2 = q ^ 2 + 4 * q`  (`q = |F| = 5 ^ m`).

Cauchy–Schwarz on the `4` nonzero values `c ≠ 0` gives `(5 N_0 - q)^2 ≤ 16 q`, hence a pigeonhole
choice of `c ≠ 0` with `2 * |S_c| = N_c` satisfies:
- `25 * |S_c| ≥ 2 * 5 ^ m` (`|S_c| ≥ 0.08 · √n`) for **every** `m ≥ 1`, and
- `10 * |S_c| ≥ 5 ^ m - Nat.sqrt (5 ^ m) - 1` (`|S_c| ≥ (0.1 - o(1)) · √n`).

## Main statements

* `WittFive.isBabaiSosSidon_teichmullerTraceSlice`: `S_c` is a Babai–Sós Sidon set in `WittFive F`.
* `WittFive.exists_isBabaiSosSidon_teichmullerTraceSlice_bound`: `25 * #S ≥ 2 * Fintype.card F`.
* `Finset.exists_isBabaiSosSidon_pi_zmod_twentyfive`: for every `m ≥ 1`, `(ℤ / 25) ^ m` has a
  Babai–Sós Sidon set `S` with `25 * #S ≥ 2 * 5 ^ m` (`≥ 0.08 √n`).
* `Finset.exists_isBabaiSosSidon_pi_zmod_twentyfive_asymptotic`: `10 * #S ≥ 5 ^ m - Nat.sqrt (5 ^ m) - 1`.

## Sources

* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114.
* `MusicConjectures/Chords/SidonClocksOfNine.lean` (the `p = 3` twin `WittThree`).
* `notes/problems/green31-sidon-plan.md` (lists `(ℤ / p²) ^ k`, `p ≥ 5`, e.g. `(ℤ / 25) ^ k`,
  as an open family for Green's Problem 31).
-/

@[expose] public section

/-- Witt vectors of length two over a ring of characteristic five, written out: pairs `(fst, snd)`
with addition `(a₀, a₁) + (b₀, b₁) = (a₀ + b₀, a₁ + b₁ - a₀ b₀ (a₀ + b₀) (a₀² + a₀ b₀ + b₀²))`. -/
@[ext]
structure WittFive (F : Type*) where
  /-- The first coordinate, in `F`. -/
  fst : F
  /-- The second coordinate, the carry. -/
  snd : F
deriving DecidableEq

namespace WittFive

variable {F : Type*}

/-- `WittFive F` is `F × F` as a set. -/
def equivProd : WittFive F ≃ F × F where
  toFun a := (a.fst, a.snd)
  invFun p := ⟨p.1, p.2⟩

instance [Fintype F] : Fintype (WittFive F) := Fintype.ofEquiv _ equivProd.symm

theorem card [Fintype F] : Fintype.card (WittFive F) = Fintype.card F ^ 2 := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod, sq]

section CommRing

variable [CommRing F]

/-- The length-2 Witt addition carry polynomial for `p = 5`:
`S₁(x, y) = -x y (x + y) (x² + x y + y²)`. -/
def carry (x y : F) : F :=
  -(x * y * (x + y) * (x ^ 2 + x * y + y ^ 2))

instance : Zero (WittFive F) := ⟨⟨0, 0⟩⟩

instance : Add (WittFive F) :=
  ⟨fun a b => ⟨a.fst + b.fst, a.snd + b.snd + carry a.fst b.fst⟩⟩

instance : Neg (WittFive F) := ⟨fun a => ⟨-a.fst, -a.snd⟩⟩

@[simp] theorem fst_zero : (0 : WittFive F).fst = 0 := rfl
@[simp] theorem snd_zero : (0 : WittFive F).snd = 0 := rfl
@[simp] theorem fst_add (a b : WittFive F) : (a + b).fst = a.fst + b.fst := rfl
@[simp] theorem snd_add (a b : WittFive F) :
    (a + b).snd = a.snd + b.snd + carry a.fst b.fst := rfl
@[simp] theorem fst_neg (a : WittFive F) : (-a).fst = -a.fst := rfl
@[simp] theorem snd_neg (a : WittFive F) : (-a).snd = -a.snd := rfl

/-- The Teichmüller lift `τ x = (x, 0)`. -/
def teichmuller (x : F) : WittFive F := ⟨x, 0⟩

@[simp] theorem fst_teichmuller (x : F) : (teichmuller x).fst = x := rfl
@[simp] theorem snd_teichmuller (x : F) : (teichmuller x).snd = 0 := rfl

theorem teichmuller_injective : Function.Injective (teichmuller : F → WittFive F) :=
  fun _ _ h => congrArg fst h

/-- Two lifts add as `τ a + τ b = (a + b, carry a b)`. -/
theorem teichmuller_add_teichmuller (a b : F) :
    teichmuller a + teichmuller b = ⟨a + b, carry a b⟩ := by
  ext <;> simp

section CharFive

variable [CharP F 5]

theorem five_eq_zero : (5 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 5

omit [CharP F 5] in
theorem carry_eq_sub_div (a b c : F) :
    carry a b + carry (a + b) c = carry b c + carry a (b + c) := by
  unfold carry; ring

instance : AddCommGroup (WittFive F) where
  add_assoc a b c := by
    ext
    · simp [add_assoc]
    · simp only [snd_add, fst_add]
      have h := carry_eq_sub_div a.fst b.fst c.fst
      linear_combination h
  zero_add a := by ext <;> simp [carry]
  add_zero a := by ext <;> simp [carry]
  add_comm a b := by
    ext
    · simp [add_comm]
    · simp only [snd_add, carry]; ring
  neg_add_cancel a := by ext <;> simp [carry]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The first coordinate is additive. -/
def fstHom : WittFive F →+ F where
  toFun := fst
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The carries `(0, y)` add as in `F`. -/
def inr : F →+ WittFive F where
  toFun y := ⟨0, y⟩
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp [carry]

omit [CharP F 5] in
@[simp] theorem fstHom_apply (a : WittFive F) : fstHom a = a.fst := rfl
omit [CharP F 5] in
@[simp] theorem fst_inr (y : F) : (inr y).fst = 0 := rfl
omit [CharP F 5] in
@[simp] theorem snd_inr (y : F) : (inr y).snd = y := rfl

omit [CharP F 5] in
/-- An element with first coordinate `0` is a carry. -/
theorem eq_inr_of_fst_eq_zero {a : WittFive F} (h : a.fst = 0) : a = inr a.snd := by
  ext <;> simp [h]

/-- Multiplying by `5` lands in the carries: `5 • a = (0, a₀ ^ 5)`. -/
theorem five_nsmul_eq (a : WittFive F) : 5 • a = inr (a.fst ^ 5) := by
  have h5 := five_eq_zero (F := F)
  have hcalc : ∀ x y : F,
      y + y + carry x x + y + carry (x + x) x + y + carry (x + x + x) x + y +
        carry (x + x + x + x) x = x ^ 5 := by
    intro x y
    unfold carry
    linear_combination (y - 125 * x ^ 5) * h5
  rw [show 5 = 4 + 1 from rfl, succ_nsmul, show 4 = 3 + 1 from rfl, succ_nsmul,
    show 3 = 2 + 1 from rfl, succ_nsmul, two_nsmul]
  ext
  · simp only [fst_add, fst_inr]
    linear_combination a.fst * h5
  · simp only [snd_add, fst_add, snd_inr]
    exact hcalc a.fst a.snd

/-- Every element of `WittFive F` has order dividing twenty-five. -/
theorem twentyfive_nsmul_eq_zero (a : WittFive F) : 25 • a = 0 := by
  rw [show 25 = 5 * 5 from rfl, mul_nsmul, five_nsmul_eq, five_nsmul_eq]
  ext <;> simp

end CharFive

end CommRing

open Finset

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

section TraceSlice

variable (F) [Field F] [CharP F 5] [Fintype F] [DecidableEq F]

/-- A half set of `F`: one element of each pair `{x, -x}`, and `0`. -/
noncomputable def half : Finset F :=
  univ.filter fun x => Fintype.equivFin F x ≤ Fintype.equivFin F (-x)

variable {F}

omit [CharP F 5] [DecidableEq F] in
theorem mem_half {x : F} : x ∈ half F ↔ Fintype.equivFin F x ≤ Fintype.equivFin F (-x) := by
  simp [half]

omit [DecidableEq F] in
theorem eq_zero_of_mem_half_of_neg_mem_half {x : F} (hx : x ∈ half F) (hx' : -x ∈ half F) :
    x = 0 := by
  rw [mem_half] at hx hx'
  rw [neg_neg] at hx'
  have h : x = -x := (Fintype.equivFin F).injective (le_antisymm hx hx')
  have h5 := five_eq_zero (F := F)
  linear_combination x * h5 - 2 * h

variable [Algebra (ZMod 5) F]

/-- The slice `{x ∈ half F : tr (x²) = c}`. -/
noncomputable def traceHalf (c : ZMod 5) : Finset F :=
  (half F).filter fun x => Algebra.trace (ZMod 5) F (x ^ 2) = c

/-- The Teichmüller lifts of `traceHalf c`. -/
noncomputable def teichmullerTraceSlice (c : ZMod 5) : Finset (WittFive F) :=
  (traceHalf (F := F) c).image teichmuller

omit [CharP F 5] in
theorem card_teichmullerTraceSlice (c : ZMod 5) :
    #(teichmullerTraceSlice (F := F) c) = #(traceHalf (F := F) c) :=
  card_image_of_injective _ teichmuller_injective

theorem two_mul_card_traceHalf {c : ZMod 5} (hc : c ≠ 0) :
    2 * #(traceHalf (F := F) c) =
      #(univ.filter fun x : F => Algebra.trace (ZMod 5) F (x ^ 2) = c) := by
  let S := traceHalf (F := F) c
  let K := S.map (Equiv.neg F).toEmbedding
  have hK : ∀ x, x ∈ K ↔ -x ∈ S := fun x => by simp [K, mem_map_equiv]
  have hdisj : Disjoint S K := by
    rw [disjoint_left]
    intro x hx hx'
    rw [hK] at hx'
    have hx0 : x = 0 := eq_zero_of_mem_half_of_neg_mem_half (mem_filter.1 hx).1 (mem_filter.1 hx').1
    have htr : Algebra.trace (ZMod 5) F (x ^ 2) = c := (mem_filter.1 hx).2
    rw [hx0, zero_pow two_ne_zero, map_zero] at htr
    exact hc htr.symm
  have hunion : S ∪ K = univ.filter fun x : F => Algebra.trace (ZMod 5) F (x ^ 2) = c := by
    ext x
    simp only [mem_union, hK, mem_filter, mem_univ, true_and, S, traceHalf]
    constructor
    · rintro (⟨_, htr⟩ | ⟨_, htr⟩)
      · exact htr
      · rwa [neg_sq] at htr
    · intro htr
      rcases le_total (Fintype.equivFin F x) (Fintype.equivFin F (-x)) with hle | hle
      · exact .inl ⟨mem_half.2 hle, htr⟩
      · exact .inr ⟨by simpa [mem_half] using hle, by rwa [neg_sq]⟩
  have hcard := card_union_of_disjoint hdisj
  rw [hunion, card_map] at hcard
  change _ = #(traceHalf (F := F) c) + #(traceHalf (F := F) c) at hcard
  omega

/-- **Main algebraic theorem:** for any finite field `F` of characteristic `5` and any nonzero
`c : ZMod 5`, the slice `{(x, 0) : x ∈ half F, tr (x²) = c}` is a Babai–Sós (and even strict)
Sidon set in `WittFive F`. -/
theorem isBabaiSosSidon_teichmullerTraceSlice {c : ZMod 5} (hc : c ≠ 0) :
    (teichmullerTraceSlice (F := F) c).IsBabaiSosSidon := by
  simp only [IsBabaiSosSidon, teichmullerTraceSlice, forall_mem_image, teichmuller_add_teichmuller,
    WittFive.mk.injEq]
  intro a ha b hb d hd e he ⟨h1, h2⟩
  have hta : Algebra.trace (ZMod 5) F (a ^ 2) = c := (mem_filter.1 ha).2
  have htb : Algebra.trace (ZMod 5) F (b ^ 2) = c := (mem_filter.1 hb).2
  have htd : Algebra.trace (ZMod 5) F (d ^ 2) = c := (mem_filter.1 hd).2
  have hte : Algebra.trace (ZMod 5) F (e ^ 2) = c := (mem_filter.1 he).2
  by_cases hs : a + b = 0
  · have hb' : b = -a := by linear_combination hs
    have ha0 : a = 0 :=
      eq_zero_of_mem_half_of_neg_mem_half (mem_filter.1 ha).1 (hb' ▸ (mem_filter.1 hb).1)
    rw [ha0, zero_pow two_ne_zero, map_zero] at hta
    exact absurd hta.symm hc
  · -- Rewrite `carry` in terms of `s = a + b = d + e`, `t₁ = a * b`, `t₂ = d * e`.
    have hcar_a : carry a b = (a + b) * ((a * b) ^ 2 - (a + b) ^ 2 * (a * b)) := by
      unfold carry; ring
    have hcar_d : carry d e = (a + b) * ((d * e) ^ 2 - (a + b) ^ 2 * (d * e)) := by
      unfold carry; rw [h1]; ring
    have hfac : (a + b) * (a * b - d * e) * (a * b + d * e - (a + b) ^ 2) = 0 := by
      rw [hcar_a, hcar_d] at h2
      linear_combination h2
    rcases mul_eq_zero.1 hfac with h | h
    · rcases mul_eq_zero.1 h with h0 | h0
      · exact absurd h0 hs
      · have hp : a * b = d * e := sub_eq_zero.1 h0
        have hroot : (a - d) * (a - e) = 0 := by linear_combination a * h1 - hp
        rcases mul_eq_zero.1 hroot with h' | h'
        · obtain rfl := sub_eq_zero.1 h'
          exact .inl ⟨rfl, congrArg teichmuller (by linear_combination h1)⟩
        · obtain rfl := sub_eq_zero.1 h'
          exact .inr (.inl ⟨rfl, congrArg teichmuller (by linear_combination h1)⟩)
    · -- Second factor `a * b + d * e = (a + b) ^ 2` forces `a² + b² + d² + e² = 0`.
      have hsq : a ^ 2 + b ^ 2 + d ^ 2 + e ^ 2 = 0 := by
        linear_combination -2 * h - (a + b + d + e) * h1
      have htr : Algebra.trace (ZMod 5) F (a ^ 2 + b ^ 2 + d ^ 2 + e ^ 2) = 0 := by
        rw [hsq, map_zero]
      simp only [map_add, hta, htb, htd, hte] at htr
      have h4c : (4 : ZMod 5) * c = 0 := by linear_combination htr
      have h4 : (4 : ZMod 5) ≠ 0 := by decide
      exact absurd ((mul_eq_zero.1 h4c).resolve_left h4) hc

end TraceSlice

section SizeBound

variable {F : Type*} [Field F] [CharP F 5] [Fintype F] [DecidableEq F] [Algebra (ZMod 5) F]

/-- Exact second moment of the counts `N_c = #{x ∈ F : tr (x²) = c}`:
`5 * ∑ c : ZMod 5, N_c ^ 2 = |F| ^ 2 + 4 * |F|`. -/
theorem five_mul_sum_sq_trace_sq (htr : ∃ w : F, Algebra.trace (ZMod 5) F w ≠ 0) :
    5 * ∑ c : ZMod 5, (#(univ.filter fun x : F => Algebra.trace (ZMod 5) F (x ^ 2) = c)) ^ 2 =
      Fintype.card F ^ 2 + 4 * Fintype.card F := by
  let q := Fintype.card F
  let N : ZMod 5 → ℕ := fun c => #(univ.filter fun x : F => Algebra.trace (ZMod 5) F (x ^ 2) = c)
  have hsum_sq : ∑ c : ZMod 5, (N c) ^ 2 =
      #(univ.filter fun p : F × F => Algebra.trace (ZMod 5) F (p.1 ^ 2) =
        Algebra.trace (ZMod 5) F (p.2 ^ 2)) := by
    have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (ZMod 5)))
        (fun c => (univ.filter fun x : F => Algebra.trace (ZMod 5) F (x ^ 2) = c) ×ˢ
          (univ.filter fun y : F => Algebra.trace (ZMod 5) F (y ^ 2) = c)) := by
      intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      have e1 : Algebra.trace (ZMod 5) F (x ^ 2) = c₁ := (mem_filter.1 (mem_product.1 h1).1).2
      have e2 : Algebra.trace (ZMod 5) F (x ^ 2) = c₂ := (mem_filter.1 (mem_product.1 h2).1).2
      exact hne (e1.symm.trans e2)
    have hu : (univ : Finset (ZMod 5)).biUnion
        (fun c => (univ.filter fun x : F => Algebra.trace (ZMod 5) F (x ^ 2) = c) ×ˢ
          (univ.filter fun y : F => Algebra.trace (ZMod 5) F (y ^ 2) = c)) =
        univ.filter fun p : F × F => Algebra.trace (ZMod 5) F (p.1 ^ 2) =
          Algebra.trace (ZMod 5) F (p.2 ^ 2) := by
      ext ⟨x, y⟩
      simp only [mem_biUnion, mem_univ, true_and, mem_product, mem_filter]
      constructor
      · rintro ⟨c, hx, hy⟩; exact hx.trans hy.symm
      · intro h; exact ⟨_, rfl, h.symm⟩
    rw [← hu, card_biUnion hdisj]
    exact Finset.sum_congr rfl fun c _ => by rw [card_product, sq]
  -- Bijection `(x, y) ↦ (x - y, x + y)` transforms `tr (x²) = tr (y²)` into `tr (u * v) = 0`.
  have h2ne : (2 : F) ≠ 0 := by
    intro h2
    have h5 := five_eq_zero (F := F)
    have h1 : (1 : F) = 0 := by linear_combination h5 - 2 * h2
    exact one_ne_zero h1
  let e : F × F ≃ F × F :=
    { toFun := fun p => (p.1 - p.2, p.1 + p.2)
      invFun := fun p => ((2 : F)⁻¹ * (p.1 + p.2), (2 : F)⁻¹ * (p.2 - p.1))
      left_inv := fun ⟨x, y⟩ => Prod.ext (by field_simp; ring) (by field_simp; ring)
      right_inv := fun ⟨u, v⟩ => Prod.ext (by field_simp; ring) (by field_simp; ring) }
  have hbij : #(univ.filter fun p : F × F => Algebra.trace (ZMod 5) F (p.1 ^ 2) =
        Algebra.trace (ZMod 5) F (p.2 ^ 2)) =
      #(univ.filter fun p : F × F => Algebra.trace (ZMod 5) F (p.1 * p.2) = 0) := by
    refine card_bij (fun p _ => e p) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · rintro ⟨x, y⟩ hp
      have h := (mem_filter.1 hp).2
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      change Algebra.trace (ZMod 5) F ((x - y) * (x + y)) = 0
      rw [show (x - y) * (x + y) = x ^ 2 - y ^ 2 by ring, map_sub, h, sub_self]
    · rintro ⟨u, v⟩ hp
      have h := (mem_filter.1 hp).2
      refine ⟨e.symm (u, v), ?_, e.apply_symm_apply _⟩
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have hsub : (e.symm (u, v)).1 ^ 2 - (e.symm (u, v)).2 ^ 2 = u * v := by
        dsimp [e]; field_simp; ring
      exact sub_eq_zero.1 (by rw [← map_sub, hsub, h])
  -- For each `u ≠ 0`, `v ↦ tr (u * v)` is a surjective linear map, so all 5 fibers have equal size.
  obtain ⟨w, hw⟩ := htr
  have hfiber : ∀ u : F, u ≠ 0 →
      5 * #(univ.filter fun v : F => Algebra.trace (ZMod 5) F (u * v) = 0) = q := by
    intro u hu
    let φ : F →ₗ[ZMod 5] ZMod 5 :=
      (Algebra.trace (ZMod 5) F).comp (LinearMap.mulLeft (ZMod 5) u)
    have hsurj : ∀ c : ZMod 5, #(univ.filter fun v : F => φ v = c) =
        #(univ.filter fun v : F => φ v = 0) := by
      intro c
      let v₀ : F := (c * (Algebra.trace (ZMod 5) F w)⁻¹) • (u⁻¹ * w)
      have hv0 : φ v₀ = c := by
        simp only [φ, LinearMap.comp_apply, LinearMap.mulLeft_apply, v₀, map_smul,
          smul_eq_mul]
        rw [mul_inv_cancel_left₀ hu, mul_assoc, inv_mul_cancel₀ hw, mul_one]
      refine card_bij (fun v _ => v - v₀) ?_ (fun _ _ _ _ h => sub_left_injective h) ?_
      · intro v hv
        rw [mem_filter] at hv ⊢
        exact ⟨mem_univ _, by rw [map_sub, hv.2, hv0, sub_self]⟩
      · intro v hv
        rw [mem_filter] at hv
        refine ⟨v + v₀, mem_filter.2 ⟨mem_univ _, ?_⟩, add_sub_cancel_right v v₀⟩
        rw [map_add, hv.2, hv0, zero_add]
    have hpart : ∑ c : ZMod 5, #(univ.filter fun v : F => φ v = c) = q := by
      have := card_eq_sum_card_fiberwise (f := φ) (s := univ) (t := univ) (fun _ _ => mem_univ _)
      simpa [q] using this.symm
    have heq : ∑ c : ZMod 5, #(univ.filter fun v : F => φ v = c) =
        5 * #(univ.filter fun v : F => φ v = 0) := by
      rw [Finset.sum_congr rfl fun c _ => hsurj c, sum_const, card_univ, ZMod.card, smul_eq_mul]
    exact heq.symm.trans hpart
  -- Sum over `u : F`.
  have hsplit : #(univ.filter fun p : F × F => Algebra.trace (ZMod 5) F (p.1 * p.2) = 0) =
      ∑ u : F, #(univ.filter fun v : F => Algebra.trace (ZMod 5) F (u * v) = 0) := by
    have := card_eq_sum_card_fiberwise (f := Prod.fst)
      (s := univ.filter fun p : F × F => Algebra.trace (ZMod 5) F (p.1 * p.2) = 0)
      (t := univ) (fun _ _ => mem_univ _)
    rw [this]
    refine Finset.sum_congr rfl fun u _ => ?_
    refine card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      rw [← hp.2]
      exact hp.1
    · rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hv
      simp only [mem_filter, mem_univ, true_and] at h₁ h₂
      exact Prod.ext (h₁.2.trans h₂.2.symm) hv
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv
      exact ⟨(u, v), by simp [hv], rfl⟩
  change 5 * ∑ c : ZMod 5, (N c) ^ 2 = q ^ 2 + 4 * q
  rw [hsum_sq, hbij, hsplit, Finset.mul_sum]
  rw [← add_sum_erase _ _ (mem_univ (0 : F))]
  have hzero : 5 * #(univ.filter fun v : F => Algebra.trace (ZMod 5) F ((0 : F) * v) = 0) =
      5 * q := by
    simp [q]
  have hrest : ∑ u ∈ univ.erase (0 : F),
      5 * #(univ.filter fun v : F => Algebra.trace (ZMod 5) F (u * v) = 0) = (q - 1) * q := by
    rw [Finset.sum_congr rfl fun u hu => hfiber u (mem_erase.1 hu).1, sum_const,
      card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul]
  rw [hzero, hrest]
  have hq : 1 ≤ q := Fintype.card_pos
  zify [hq]
  ring

/-- Existence of a nonzero `c : ZMod 5` with a sharp lower bound on `#{x ∈ half F : tr (x²) = c}`:
for every `q = |F| = 5 ^ m` (`m ≥ 1`), `25 * #S ≥ 2 * q` (`≥ 0.08 * q`) and
`10 * #S ≥ q - Nat.sqrt q - 1`. -/
theorem exists_isBabaiSosSidon_teichmullerTraceSlice_bounds
    (m : ℕ) (hm : 1 ≤ m) (hcard : Fintype.card F = 5 ^ m)
    (htr : ∃ w : F, Algebra.trace (ZMod 5) F w ≠ 0) :
    ∃ S : Finset (WittFive F), S.IsBabaiSosSidon ∧
      25 * #S ≥ 2 * Fintype.card F ∧
      10 * #S + Nat.sqrt (Fintype.card F) + 1 ≥ Fintype.card F := by
  let q := Fintype.card F
  let N : ZMod 5 → ℕ := fun c => #(univ.filter fun x : F => Algebra.trace (ZMod 5) F (x ^ 2) = c)
  have hsum : ∑ c : ZMod 5, N c = q := by
    have := card_eq_sum_card_fiberwise
      (f := fun x : F => Algebra.trace (ZMod 5) F (x ^ 2))
      (s := univ) (t := univ) (fun _ _ => mem_univ _)
    simpa [N, q] using this.symm
  have hsq : 5 * ∑ c : ZMod 5, (N c) ^ 2 = q ^ 2 + 4 * q := five_mul_sum_sq_trace_sq htr
  let NZ : Finset (ZMod 5) := univ.erase 0
  have hNZ_card : #NZ = 4 := by
    rw [card_erase_of_mem (mem_univ 0), card_univ, ZMod.card]
  have hsum_nz : ∑ c ∈ NZ, N c = q - N 0 := by
    have h := add_sum_erase (univ : Finset (ZMod 5)) N (mem_univ 0)
    rw [hsum] at h
    dsimp only [NZ]; omega
  have hsq_nz : 5 * ∑ c ∈ NZ, (N c) ^ 2 = q ^ 2 + 4 * q - 5 * (N 0) ^ 2 := by
    have h := add_sum_erase (univ : Finset (ZMod 5)) (fun c => (N c) ^ 2) (mem_univ 0)
    rw [← h] at hsq
    dsimp only [NZ]; omega
  -- Cauchy–Schwarz on `NZ` (4 elements): `(∑ N c)^2 ≤ 4 * ∑ (N c)^2`.
  have hcs : ((∑ c ∈ NZ, N c : ℕ) : ℤ) ^ 2 ≤ 4 * (∑ c ∈ NZ, (N c : ℤ) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq NZ (fun _ => (1 : ℤ)) (fun c => (N c : ℤ))
    simp only [one_mul, one_pow, sum_const, hNZ_card, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h
  have hN0_le_q : N 0 ≤ q := by
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ 0)
  have hN0_sq : (5 * (N 0 : ℤ) - q) ^ 2 ≤ 16 * (q : ℤ) := by
    have hcsZ : ((q : ℤ) - N 0) ^ 2 ≤ 4 * (∑ c ∈ NZ, (N c : ℤ) ^ 2) := by
      have : ((∑ c ∈ NZ, N c : ℕ) : ℤ) = (q : ℤ) - N 0 := by
        rw [hsum_nz, Nat.cast_sub hN0_le_q]
      rwa [← this]
    have hsqZ : 5 * (∑ c ∈ NZ, (N c : ℤ) ^ 2) = (q : ℤ) ^ 2 + 4 * q - 5 * (N 0 : ℤ) ^ 2 := by
      have h1 : 5 * (N 0) ^ 2 ≤ q ^ 2 + 4 * q := by
        have := add_sum_erase (univ : Finset (ZMod 5)) (fun c => (N c) ^ 2) (mem_univ 0)
        rw [← this] at hsq
        omega
      have : 5 * ∑ c ∈ NZ, (N c : ℤ) ^ 2 = (q ^ 2 + 4 * q - 5 * (N 0) ^ 2 : ℕ) := by
        exact_mod_cast hsq_nz
      rw [this, Nat.cast_sub h1]; push_cast; ring
    nlinarith
  -- Deduce `5 * N 0 ≤ q + 4 * Nat.sqrt q + 3`.
  have hN0_bound : 5 * N 0 ≤ q + 4 * Nat.sqrt q + 3 := by
    have hr : (q : ℤ) < (Nat.sqrt q + 1 : ℤ) ^ 2 := by
      exact_mod_cast (by simpa [sq, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt q : q < (Nat.sqrt q + 1) ^ 2)
    have hdiff : (5 * (N 0 : ℤ) - q) < 4 * (Nat.sqrt q + 1 : ℤ) := by
      nlinarith
    omega
  -- Pigeonhole over `NZ` (card 4) to pick `c ≠ 0` with `4 * N c ≥ ∑_{d ∈ NZ} N d`.
  have hNZ_ne : NZ.Nonempty := Finset.card_pos.1 (by rw [hNZ_card]; norm_num)
  obtain ⟨c, hc_mem, hc_max⟩ := Finset.exists_max_image NZ N hNZ_ne
  have hc_ne : c ≠ 0 := (mem_erase.1 hc_mem).1
  have hmax_bound : 4 * N c ≥ q - N 0 := by
    rw [← hsum_nz]
    calc ∑ d ∈ NZ, N d ≤ ∑ _d ∈ NZ, N c := Finset.sum_le_sum fun d hd => hc_max d hd
      _ = 4 * N c := by rw [sum_const, hNZ_card, smul_eq_mul]
  let S := teichmullerTraceSlice (F := F) c
  have h2S : 2 * #S = N c := by
    rw [show #S = #(traceHalf (F := F) c) from card_teichmullerTraceSlice c,
      two_mul_card_traceHalf hc_ne]
  have hasymp : 10 * #S + Nat.sqrt q + 1 ≥ q := by omega
  have h008 : 25 * #S ≥ 2 * q := by
    by_cases hm4 : 4 ≤ m
    · have hq625 : 625 ≤ q := by
        rw [show q = 5 ^ m from hcard]
        calc 625 = 5 ^ 4 := by norm_num
          _ ≤ 5 ^ m := Nat.pow_le_pow_right (by norm_num) hm4
      have hN0_tight : 25 * (N 0 : ℤ) ≤ 6 * q := by
        nlinarith
      have hN0_tightN : 25 * N 0 ≤ 6 * q := by exact_mod_cast hN0_tight
      omega
    · interval_cases m
      · have hq5 : q = 5 := by simpa using hcard
        have hN0_le : (N 0 : ℤ) ≤ 2 := by nlinarith
        have : N 0 ≤ 2 := by exact_mod_cast hN0_le
        omega
      · have hq25 : q = 25 := by simpa using hcard
        have hN0_le : (N 0 : ℤ) ≤ 9 := by nlinarith
        have : N 0 ≤ 9 := by exact_mod_cast hN0_le
        omega
      · have hq125 : q = 125 := by simpa using hcard
        have hN0_le : (N 0 : ℤ) ≤ 33 := by nlinarith
        have : N 0 ≤ 33 := by exact_mod_cast hN0_le
        omega
  exact ⟨S, isBabaiSosSidon_teichmullerTraceSlice hc_ne, h008, hasymp⟩

end SizeBound

variable {F : Type*} [Field F] [CharP F 5] [Fintype F] [Module (ZMod 5) F] {m : ℕ}

/-- **`WittFive F` is a product of `m` clocks of twenty-five notes**, for a finite field `F` of
characteristic five and dimension `m` over `ZMod 5`. -/
noncomputable def addEquivPiZModTwentyFive (hm : Module.finrank (ZMod 5) F = m) :
    (Fin m → ZMod 25) ≃+ WittFive F := by
  classical
  letI : Module (ZMod 25) (WittFive F) := AddCommGroup.zmodModule twentyfive_nsmul_eq_zero
  have : Module.Finite (ZMod 5) F := Module.Finite.of_finite
  let b := Module.finBasisOfFinrankEq (ZMod 5) F hm
  let φ := Fintype.linearCombination (ZMod 25) fun i => teichmuller (b i)
  have hfst : ∀ n, (φ n).fst = ∑ i, (n i).val • b i := by
    intro n
    change fstHom (φ n) = _
    simp only [φ, Fintype.linearCombination_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_nsmul fstHom (n i).val (teichmuller (b i))
  have hA : ∀ x : F, ∃ n, (φ n).fst = x := by
    intro x
    refine ⟨fun i => ((b.repr x i).val : ZMod 25), ?_⟩
    rw [hfst]
    conv_rhs => rw [← b.sum_repr x]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h5 : (b.repr x i).val < 25 := (ZMod.val_lt _).trans (by norm_num)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt h5, ← Nat.cast_smul_eq_nsmul (ZMod 5),
      ZMod.natCast_zmod_val]
  have hB : ∀ y : F, ∃ n, φ n = inr y := by
    intro y
    obtain ⟨s, rfl⟩ := (Finite.injective_iff_surjective.1 (frobenius_inj F 5)) y
    obtain ⟨n, hn⟩ := hA s
    refine ⟨5 • n, ?_⟩
    rw [map_nsmul, five_nsmul_eq, hn]
    rfl
  have hsurj : Function.Surjective φ := by
    intro g
    obtain ⟨n₁, hn₁⟩ := hA g.fst
    have hd : (g - φ n₁).fst = 0 := by
      change fstHom (g - φ n₁) = 0
      rw [map_sub, fstHom_apply, fstHom_apply, hn₁, sub_self]
    obtain ⟨n₂, hn₂⟩ := hB (g - φ n₁).snd
    refine ⟨n₁ + n₂, ?_⟩
    rw [map_add, hn₂, ← eq_inr_of_fst_eq_zero hd, add_sub_cancel]
  have hcard : Fintype.card (Fin m → ZMod 25) = Fintype.card (WittFive F) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, card,
      Module.card_eq_pow_finrank (K := ZMod 5), ZMod.card, hm, ← pow_mul, mul_comm, pow_mul]
    norm_num
  exact AddEquiv.ofBijective φ.toAddMonoidHom
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, hcard⟩)

end WittFive

namespace Finset

/-- **`(ℤ / 25) ^ m` has a Babai–Sós Sidon set of size at least `0.08 √n` for every `m ≥ 1`.**
This closes the `(ℤ / 25) ^ m` case (`p = 5`) of Ben Green's Open Problem 31 with an explicit
constant `0.08` (eight times better than `0.01`) and zero heavy machinery. -/
theorem exists_isBabaiSosSidon_pi_zmod_twentyfive (m : ℕ) (hm : 1 ≤ m) :
    ∃ S : Finset (Fin m → ZMod 25), S.IsBabaiSosSidon ∧ 25 * #S ≥ 2 * 5 ^ m := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let F := GaloisField 5 m
  have : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 5 ^ m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 5 m (by omega)]
  have htr : ∃ w : F, Algebra.trace (ZMod 5) F w ≠ 0 := by
    by_contra h0
    push Not at h0
    exact one_ne_zero ((traceForm_nondegenerate (ZMod 5) F).1 1 fun y => by
      simpa [Algebra.traceForm_apply] using h0 y)
  obtain ⟨S, hS, h008, _⟩ :=
    WittFive.exists_isBabaiSosSidon_teichmullerTraceSlice_bounds (F := F) m hm hcard htr
  let e := WittFive.addEquivPiZModTwentyFive (F := F) (GaloisField.finrank 5 (by omega))
  refine ⟨S.image e.symm, hS.image_of_injective e.symm e.symm.injective, ?_⟩
  rw [card_image_of_injective _ e.symm.injective]
  rwa [hcard] at h008

/-- **Asymptotic constant `0.1 √n` in `(ℤ / 25) ^ m`:** for every `m ≥ 1`, there is a Babai–Sós
Sidon set `S` in `(ℤ / 25) ^ m` with `10 * #S + Nat.sqrt (5 ^ m) + 1 ≥ 5 ^ m`. -/
theorem exists_isBabaiSosSidon_pi_zmod_twentyfive_asymptotic (m : ℕ) (hm : 1 ≤ m) :
    ∃ S : Finset (Fin m → ZMod 25), S.IsBabaiSosSidon ∧
      10 * #S + Nat.sqrt (5 ^ m) + 1 ≥ 5 ^ m := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let F := GaloisField 5 m
  have : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 5 ^ m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 5 m (by omega)]
  have htr : ∃ w : F, Algebra.trace (ZMod 5) F w ≠ 0 := by
    by_contra h0
    push Not at h0
    exact one_ne_zero ((traceForm_nondegenerate (ZMod 5) F).1 1 fun y => by
      simpa [Algebra.traceForm_apply] using h0 y)
  obtain ⟨S, hS, _, hasymp⟩ :=
    WittFive.exists_isBabaiSosSidon_teichmullerTraceSlice_bounds (F := F) m hm hcard htr
  let e := WittFive.addEquivPiZModTwentyFive (F := F) (GaloisField.finrank 5 (by omega))
  refine ⟨S.image e.symm, hS.image_of_injective e.symm e.symm.injective, ?_⟩
  rw [card_image_of_injective _ e.symm.injective]
  rwa [hcard] at hasymp

end Finset
