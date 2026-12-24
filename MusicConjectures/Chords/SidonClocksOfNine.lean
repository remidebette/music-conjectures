module

public import KnownResults.Combinatorics.Additive.BabaiSosSidon
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.LinearCombination

/-!
# Products of clocks of nine notes have Sidon sets of half square-root size

Over a commutative ring `F`, the pairs `(a₀, a₁)` with the addition

  `(a₀, a₁) + (b₀, b₁) = (a₀ + b₀, a₁ + b₁ - a₀ b₀ (a₀ + b₀))`

form a commutative group, `WittThree F`. The carry `-a₀ b₀ (a₀ + b₀)` is
`(a₀ ^ 3 + b₀ ^ 3 - (a₀ + b₀) ^ 3) / 3`, so when `F` has characteristic three this is the group of
Witt vectors of length two over `F`. The negative is `(-a₀, -a₁)`.

The Teichmüller lifts `τ x = (x, 0)` add as `τ a + τ b = (a + b, -a b (a + b))`. Over a field, a
sum `s = a + b ≠ 0` and the carry give the product `a b`, so the pair `{a, b}`. The sum `s = 0`
gives only `b = -a`, so the full set of lifts is not a Sidon set. Keep one element of each pair
`{x, -x}`: a half set `H` of `(|F| + 1) / 2` elements, with `0 ∈ H`. Then `a + b = 0` in `H` forces
`a = b = 0`, and the lifts of `H` form a Sidon set (`WittThree.isBabaiSosSidon_teichmullerHalf`).

For a finite field `F` of characteristic three and dimension `m` over `ZMod 3`, `WittThree F` is a
product of `m` clocks of nine notes (`WittThree.addEquivPiZModNine`). So `(ℤ / 9) ^ m`, a group of
order `9 ^ m`, has a Sidon set of `(3 ^ m + 1) / 2` elements:
`Finset.exists_isBabaiSosSidon_pi_zmod_nine`.

## Sources

This construction was not found in the literature. The case of characteristic two, the full
Teichmüller set of `GR(4, m)`, is in `KnownResults.Combinatorics.Additive.SidonWittTwo`, with its
sources. The Witt addition polynomials are in Mathlib (`WittVector.wittAdd`).
-/

@[expose] public section

/-- Witt vectors of length two over a ring of characteristic three, written out: the pairs
`(fst, snd)`, with the addition `(a₀, a₁) + (b₀, b₁) = (a₀ + b₀, a₁ + b₁ - a₀ b₀ (a₀ + b₀))`. -/
@[ext]
structure WittThree (F : Type*) where
  /-- The first coordinate, a note of `F`. -/
  fst : F
  /-- The second coordinate, the carry. -/
  snd : F
deriving DecidableEq

namespace WittThree

variable {F : Type*}

/-- `WittThree F` is `F × F` as a set. -/
def equivProd : WittThree F ≃ F × F where
  toFun a := (a.fst, a.snd)
  invFun p := ⟨p.1, p.2⟩

instance [Fintype F] : Fintype (WittThree F) := Fintype.ofEquiv _ equivProd.symm

theorem card [Fintype F] : Fintype.card (WittThree F) = Fintype.card F ^ 2 := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod, sq]

section CommRing

variable [CommRing F]

instance : Zero (WittThree F) := ⟨⟨0, 0⟩⟩

instance : Add (WittThree F) :=
  ⟨fun a b => ⟨a.fst + b.fst, a.snd + b.snd - a.fst * b.fst * (a.fst + b.fst)⟩⟩

instance : Neg (WittThree F) := ⟨fun a => ⟨-a.fst, -a.snd⟩⟩

@[simp] theorem fst_zero : (0 : WittThree F).fst = 0 := rfl
@[simp] theorem snd_zero : (0 : WittThree F).snd = 0 := rfl
@[simp] theorem fst_add (a b : WittThree F) : (a + b).fst = a.fst + b.fst := rfl
@[simp] theorem snd_add (a b : WittThree F) :
    (a + b).snd = a.snd + b.snd - a.fst * b.fst * (a.fst + b.fst) := rfl
@[simp] theorem fst_neg (a : WittThree F) : (-a).fst = -a.fst := rfl
@[simp] theorem snd_neg (a : WittThree F) : (-a).snd = -a.snd := rfl

instance : AddCommGroup (WittThree F) where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  neg_add_cancel a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The first coordinate is additive. -/
def fstHom : WittThree F →+ F where
  toFun := fst
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The carries `(0, y)` add as in `F`. -/
def inr : F →+ WittThree F where
  toFun y := ⟨0, y⟩
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

@[simp] theorem fstHom_apply (a : WittThree F) : fstHom a = a.fst := rfl
@[simp] theorem fst_inr (y : F) : (inr y).fst = 0 := rfl
@[simp] theorem snd_inr (y : F) : (inr y).snd = y := rfl

/-- An element with first coordinate `0` is a carry. -/
theorem eq_inr_of_fst_eq_zero {a : WittThree F} (h : a.fst = 0) : a = inr a.snd := by
  ext <;> simp [h]

/-- The Teichmüller lift `τ x = (x, 0)`. -/
def teichmuller (x : F) : WittThree F := ⟨x, 0⟩

@[simp] theorem fst_teichmuller (x : F) : (teichmuller x).fst = x := rfl
@[simp] theorem snd_teichmuller (x : F) : (teichmuller x).snd = 0 := rfl

theorem teichmuller_injective : Function.Injective (teichmuller : F → WittThree F) :=
  fun _ _ h => congrArg fst h

/-- Two lifts add as `τ a + τ b = (a + b, -a b (a + b))`. -/
theorem teichmuller_add_teichmuller (a b : F) :
    teichmuller a + teichmuller b = ⟨a + b, -(a * b * (a + b))⟩ := by
  ext <;> simp

section CharThree

variable [CharP F 3]

theorem three_eq_zero : (3 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 3

/-- Tripling lands in the carries: `3 a = (0, a₀ ^ 3)`. -/
theorem three_nsmul_eq (a : WittThree F) : 3 • a = inr (a.fst ^ 3) := by
  rw [succ_nsmul, two_nsmul]
  have h3 := three_eq_zero (F := F)
  ext
  · simp only [fst_add, fst_inr]
    linear_combination a.fst * h3
  · simp only [snd_add, fst_add, snd_inr]
    linear_combination (a.snd - 3 * a.fst ^ 3) * h3

/-- Every element of `WittThree F` has order dividing nine. -/
theorem nine_nsmul_eq_zero (a : WittThree F) : 9 • a = 0 := by
  rw [show 9 = 3 * 3 from rfl, mul_nsmul, three_nsmul_eq, three_nsmul_eq]
  ext <;> simp

end CharThree

end CommRing

open Finset

section Half

variable (F) [Field F] [Fintype F]

/-- A half set of `F`: one element of each pair `{x, -x}`, and `0`. It keeps `x` when `x` comes
before `-x` in a fixed numbering of `F`. -/
noncomputable def half : Finset F :=
  univ.filter fun x => Fintype.equivFin F x ≤ Fintype.equivFin F (-x)

variable {F}

theorem mem_half {x : F} : x ∈ half F ↔ Fintype.equivFin F x ≤ Fintype.equivFin F (-x) := by
  simp [half]

theorem zero_mem_half : (0 : F) ∈ half F := by simp [mem_half]

variable [CharP F 3]

/-- The half set has no pair `{x, -x}` with `x ≠ 0`. -/
theorem eq_zero_of_mem_half_of_neg_mem_half {x : F} (hx : x ∈ half F) (hx' : -x ∈ half F) :
    x = 0 := by
  rw [mem_half] at hx hx'
  rw [neg_neg] at hx'
  have h : x = -x := (Fintype.equivFin F).injective (le_antisymm hx hx')
  linear_combination x * three_eq_zero (F := F) - h

variable (F) [DecidableEq F]

/-- The half set has `(|F| + 1) / 2` elements. -/
theorem two_mul_card_half : 2 * #(half F) = Fintype.card F + 1 := by
  let K := (half F).map (Equiv.neg F).toEmbedding
  have hK : ∀ x, x ∈ K ↔ -x ∈ half F := fun x => by simp [K, mem_map_equiv]
  have hu : half F ∪ K = univ := by
    refine eq_univ_of_forall fun x => mem_union.2 ?_
    rw [hK, mem_half, mem_half, neg_neg]
    exact le_total _ _
  have hi : half F ∩ K = {0} := by
    ext x
    rw [mem_inter, hK, mem_singleton]
    refine ⟨fun h => eq_zero_of_mem_half_of_neg_mem_half h.1 h.2, ?_⟩
    rintro rfl
    simpa using zero_mem_half (F := F)
  have := card_union_add_card_inter (half F) K
  rw [hu, hi, card_univ, card_singleton, card_map] at this
  omega

/-- The Teichmüller lifts of the half set. -/
noncomputable def teichmullerHalf : Finset (WittThree F) :=
  (half F).image teichmuller

theorem two_mul_card_teichmullerHalf : 2 * #(teichmullerHalf F) = Fintype.card F + 1 := by
  rw [teichmullerHalf, card_image_of_injective _ teichmuller_injective, two_mul_card_half]

/-- **The Teichmüller half set is a Sidon set.** Over a finite field `F` of characteristic three,
the lifts `τ x = (x, 0)` of a half set form a Sidon set of `WittThree F` in the sense of Babai and
Sós, with `(|F| + 1) / 2` elements. -/
theorem isBabaiSosSidon_teichmullerHalf : (teichmullerHalf F).IsBabaiSosSidon := by
  simp only [IsBabaiSosSidon, teichmullerHalf, forall_mem_image, teichmuller_add_teichmuller,
    WittThree.mk.injEq]
  intro a ha b hb c hc d hd ⟨h1, h2⟩
  by_cases hs : a + b = 0
  · have hb' : b = -a := by linear_combination hs
    have hd' : d = -c := by linear_combination hs - h1
    subst hb' hd'
    obtain rfl := eq_zero_of_mem_half_of_neg_mem_half ha hb
    obtain rfl := eq_zero_of_mem_half_of_neg_mem_half hc hd
    exact .inl ⟨rfl, rfl⟩
  · have hp : (a * b - c * d) * (a + b) = 0 := by
      linear_combination -h2 - c * d * h1
    have hp' : a * b = c * d := sub_eq_zero.1 ((mul_eq_zero.1 hp).resolve_right hs)
    have hfac : (a - c) * (a - d) = 0 := by linear_combination a * h1 - hp'
    rcases mul_eq_zero.1 hfac with h | h
    · obtain rfl := sub_eq_zero.1 h
      exact .inl ⟨rfl, congrArg teichmuller (by linear_combination h1)⟩
    · obtain rfl := sub_eq_zero.1 h
      exact .inr (.inl ⟨rfl, congrArg teichmuller (by linear_combination h1)⟩)

end Half

variable {F : Type*} [Field F] [CharP F 3] [Fintype F] [Module (ZMod 3) F] {m : ℕ}

/-- **`WittThree F` is a product of `m` clocks of nine notes**, for a finite field `F` of
characteristic three and dimension `m` over `ZMod 3`. The lifts `τ (b i)` of a basis are the
independent clocks. -/
noncomputable def addEquivPiZModNine (hm : Module.finrank (ZMod 3) F = m) :
    (Fin m → ZMod 9) ≃+ WittThree F := by
  classical
  letI : Module (ZMod 9) (WittThree F) := AddCommGroup.zmodModule nine_nsmul_eq_zero
  have : Module.Finite (ZMod 3) F := Module.Finite.of_finite
  let b := Module.finBasisOfFinrankEq (ZMod 3) F hm
  let φ := Fintype.linearCombination (ZMod 9) fun i => teichmuller (b i)
  have hfst : ∀ n, (φ n).fst = ∑ i, (n i).val • b i := by
    intro n
    change fstHom (φ n) = _
    simp only [φ, Fintype.linearCombination_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_nsmul fstHom (n i).val (teichmuller (b i))
  have hA : ∀ x : F, ∃ n, (φ n).fst = x := by
    intro x
    refine ⟨fun i => ((b.repr x i).val : ZMod 9), ?_⟩
    rw [hfst]
    conv_rhs => rw [← b.sum_repr x]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 : (b.repr x i).val < 9 := (ZMod.val_lt _).trans (by norm_num)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt h3, ← Nat.cast_smul_eq_nsmul (ZMod 3),
      ZMod.natCast_zmod_val]
  have hB : ∀ y : F, ∃ n, φ n = inr y := by
    intro y
    obtain ⟨s, rfl⟩ := (Finite.injective_iff_surjective.1 (frobenius_inj F 3)) y
    obtain ⟨n, hn⟩ := hA s
    refine ⟨3 • n, ?_⟩
    rw [map_nsmul, three_nsmul_eq, hn]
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
  have hcard : Fintype.card (Fin m → ZMod 9) = Fintype.card (WittThree F) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, card,
      Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card, hm, ← pow_mul, mul_comm, pow_mul]
    norm_num
  exact AddEquiv.ofBijective φ.toAddMonoidHom
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, hcard⟩)

end WittThree

namespace Finset

/-- **Products of clocks of nine notes.** The group `(ℤ / 9) ^ m`, of order `9 ^ m`, has a Sidon
set in the sense of Babai and Sós with `(3 ^ m + 1) / 2` elements. -/
theorem exists_isBabaiSosSidon_pi_zmod_nine (m : ℕ) :
    ∃ S : Finset (Fin m → ZMod 9), S.IsBabaiSosSidon ∧ 2 * #S = 3 ^ m + 1 := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨{0}, by simp [IsBabaiSosSidon], by simp⟩
  let F := GaloisField 3 m
  have := Fintype.ofFinite F
  let e := WittThree.addEquivPiZModNine (F := F) (GaloisField.finrank 3 hm.ne')
  have he : Function.Injective e.symm := e.symm.injective
  refine ⟨(WittThree.teichmullerHalf F).image e.symm,
    (WittThree.isBabaiSosSidon_teichmullerHalf F).image_of_injective e.symm he, ?_⟩
  rw [card_image_of_injective _ he, WittThree.two_mul_card_teichmullerHalf,
    ← Nat.card_eq_fintype_card, GaloisField.card 3 m hm.ne']

end Finset
