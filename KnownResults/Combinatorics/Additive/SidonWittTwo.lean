module

public import KnownResults.Combinatorics.Additive.BabaiSosSidon
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# The Teichmüller set of Witt vectors of length two is a Sidon set

Over a commutative ring `F`, the pairs `(a₀, a₁)` with the addition

  `(a₀, a₁) + (b₀, b₁) = (a₀ + b₀, a₁ + b₁ + a₀ b₀)`

form a commutative group, `WittTwo F`. When `F` has characteristic two, it is the group of Witt
vectors of length two over `F` (the second Witt addition polynomial is `a₁ + b₁ - a₀ b₀`). For a
finite field with `2 ^ m` elements it is the additive group of the Galois ring `GR(4, m)`, a product
of `m` clocks of four notes.

The Teichmüller lifts `τ x = (x, 0)` add as `τ a + τ b = (a + b, a b)`. Over a field the sum and
the product fix the pair `{a, b}`, so the lifts form a Sidon set: `|F|` elements in a group of order
`|F| ^ 2`.

## Sources

* A. R. Hammons, P. V. Kumar, A. R. Calderbank, N. J. A. Sloane, P. Solé, *The `ℤ₄`-linearity of
  Kerdock, Preparata, Goethals, and related codes*, IEEE Trans. Inform. Theory 40 (1994),
  301–319, [doi:10.1109/18.312154](https://doi.org/10.1109/18.312154), properties (P1)–(P3) of the
  Teichmüller set.
* C. Kaspers, A. Pott, J. Combin. Des. 27 (2019), [arXiv:1807.02055](https://arxiv.org/abs/1807.02055),
  Proposition 5.8 pp. 15–16: the Teichmüller set of `GR(4, r)` is a `(2 ^ r, 2 ^ r, 2 ^ r, 1)`
  relative difference set relative to `2 GR(4, r)`.
* S. Eberhard, F. Manners, *The apparent structure of dense Sidon sets*, Electron. J. Combin.
  30(1) (2023), [arXiv:2107.05744](https://arxiv.org/abs/2107.05744), p. 8: a Sidon set of
  `2 ^ d` elements in `C₄ ^ d`.

## Lean: what exists

Mathlib has Witt vectors (`WittVector`, `TruncatedWittVector`, `WittVector.teichmuller`), with the
addition given by structure polynomials and no closed form for the second coefficient. This file
writes the group of length two out by hand.
-/

@[expose] public section

/-- Witt vectors of length two over `F`, written out: the pairs `(fst, snd)`, with the addition
`(a₀, a₁) + (b₀, b₁) = (a₀ + b₀, a₁ + b₁ + a₀ b₀)`. -/
@[ext]
structure WittTwo (F : Type*) where
  /-- The first coordinate, a note of `F`. -/
  fst : F
  /-- The second coordinate, the carry. -/
  snd : F
deriving DecidableEq

namespace WittTwo

variable {F : Type*}

/-- `WittTwo F` is `F × F` as a set. -/
def equivProd : WittTwo F ≃ F × F where
  toFun a := (a.fst, a.snd)
  invFun p := ⟨p.1, p.2⟩

instance [Fintype F] : Fintype (WittTwo F) := Fintype.ofEquiv _ equivProd.symm

theorem card [Fintype F] : Fintype.card (WittTwo F) = Fintype.card F ^ 2 := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod, sq]

section CommRing

variable [CommRing F]

instance : Zero (WittTwo F) := ⟨⟨0, 0⟩⟩

instance : Add (WittTwo F) := ⟨fun a b => ⟨a.fst + b.fst, a.snd + b.snd + a.fst * b.fst⟩⟩

instance : Neg (WittTwo F) := ⟨fun a => ⟨-a.fst, -a.snd + a.fst * a.fst⟩⟩

@[simp] theorem fst_zero : (0 : WittTwo F).fst = 0 := rfl
@[simp] theorem snd_zero : (0 : WittTwo F).snd = 0 := rfl
@[simp] theorem fst_add (a b : WittTwo F) : (a + b).fst = a.fst + b.fst := rfl
@[simp] theorem snd_add (a b : WittTwo F) : (a + b).snd = a.snd + b.snd + a.fst * b.fst := rfl
@[simp] theorem fst_neg (a : WittTwo F) : (-a).fst = -a.fst := rfl
@[simp] theorem snd_neg (a : WittTwo F) : (-a).snd = -a.snd + a.fst * a.fst := rfl

instance : AddCommGroup (WittTwo F) where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  neg_add_cancel a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The first coordinate is additive. -/
def fstHom : WittTwo F →+ F where
  toFun := fst
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The carries `(0, y)` add as in `F`. -/
def inr : F →+ WittTwo F where
  toFun y := ⟨0, y⟩
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

@[simp] theorem fstHom_apply (a : WittTwo F) : fstHom a = a.fst := rfl
@[simp] theorem fst_inr (y : F) : (inr y).fst = 0 := rfl
@[simp] theorem snd_inr (y : F) : (inr y).snd = y := rfl

/-- The Teichmüller lift `τ x = (x, 0)`. -/
def teichmuller (x : F) : WittTwo F := ⟨x, 0⟩

@[simp] theorem fst_teichmuller (x : F) : (teichmuller x).fst = x := rfl
@[simp] theorem snd_teichmuller (x : F) : (teichmuller x).snd = 0 := rfl

theorem teichmuller_injective : Function.Injective (teichmuller : F → WittTwo F) :=
  fun _ _ h => congrArg fst h

/-- Two lifts add as `τ a + τ b = (a + b, a b)`. -/
theorem teichmuller_add_teichmuller (a b : F) :
    teichmuller a + teichmuller b = ⟨a + b, a * b⟩ := by
  ext <;> simp

end CommRing

open Finset

variable (F) [Fintype F] [DecidableEq F]

/-- The Teichmüller set `{τ x}`. -/
def teichmullerFinset [CommRing F] : Finset (WittTwo F) :=
  univ.image teichmuller

theorem card_teichmullerFinset [CommRing F] : #(teichmullerFinset F) = Fintype.card F :=
  card_image_of_injective _ teichmuller_injective

/-- **The Teichmüller set is a Sidon set.** Over a finite field `F`, the lifts `τ x = (x, 0)` form
a Sidon set of `WittTwo F` in the sense of Babai and Sós, with `|F|` elements. -/
theorem isBabaiSosSidon_teichmullerFinset [Field F] : (teichmullerFinset F).IsBabaiSosSidon := by
  simp only [IsBabaiSosSidon, teichmullerFinset, forall_mem_image, teichmuller_add_teichmuller,
    WittTwo.mk.injEq]
  intro a _ b _ c _ d _ ⟨h1, h2⟩
  have hfac : (a - c) * (a - d) = 0 := by linear_combination a * h1 - h2
  rcases mul_eq_zero.1 hfac with h | h
  · obtain rfl := sub_eq_zero.1 h
    exact .inl ⟨rfl, congrArg teichmuller (by simpa using h1)⟩
  · obtain rfl := sub_eq_zero.1 h
    exact .inr (.inl ⟨rfl, congrArg teichmuller (by linear_combination h1)⟩)

/-- Over a finite field `F`, the group `WittTwo F` of order `|F| ^ 2` has a Sidon set in the sense
of Babai and Sós with `|F|` elements. -/
theorem exists_isBabaiSosSidon [Field F] :
    ∃ S : Finset (WittTwo F), S.IsBabaiSosSidon ∧ Fintype.card (WittTwo F) = #S ^ 2 :=
  ⟨_, isBabaiSosSidon_teichmullerFinset F, by rw [card, card_teichmullerFinset]⟩

end WittTwo
