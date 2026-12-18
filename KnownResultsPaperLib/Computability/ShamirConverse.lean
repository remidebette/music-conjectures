module

public import KnownResultsPaperLib.Computability.HardestContextFree

import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fintype.Option

/-!
# The converse of Shamir's theorem

Shamir's theorem (`Language.IsContextFree.exists_shamir`) reads every context-free language off
the Dyck words: there are a finite bracket alphabet `V`, a start bracket `X : V` and, for each
letter `a`, a finite set `φ a` of bracket words, such that a nonempty word `a₁ ⋯ aₙ` is in the
language exactly when one can pick `vᵢ ∈ φ aᵢ` with `.inl X` followed by `v₁ ⋯ vₙ` a Dyck word.
This file shows the converse: over a finite alphabet, every language read off the Dyck words in
this way (`Language.shamirLanguage`) is context-free (`Language.isContextFree_shamirLanguage`).
Together they give a characterisation of the context-free languages over a finite alphabet,
the empty word aside (`Language.isContextFree_iff_exists_shamir`).

The alphabet must be finite: with `α = ℕ` and `φ a = {[.inr X]}` for every letter, the language
is the set of all one-letter words, which no grammar (with finitely many rules) generates.

**Proof.** Pair each letter with one of its bracket words: the alphabet `Σ a, φ a` is finite.
Take the inverse image of the Dyck language under the homomorphism that sends an extra letter
`none` to the opening bracket of `X` and a pair `(a, v)` to `v`, keep the words `none (some _)*`
(a regular language), and erase `none` while sending `(a, v)` to `a`. Context-free languages are
closed under each step. The choices of one word of `φ a` per letter are exactly the words of
pairs over a word of letters (`List.forall₂_mem_iff_exists_sigma`).

**Musical reading.** Any finite table telling which harmonic goals each chord fulfils and opens
gives a context-free grammar of chord progressions: checking that the goals close in order is
all the grammar there is.

**Sources.** E. Shamir, *A representation theorem for algebraic and context-free power series
in noncommuting variables*, Information and Control 11 (1967) 239–254,
doi:10.1016/S0019-9958(67)90529-3, Thm 3.2, p. 248 (the easy direction: a language of this form
is context-free).

The Lean rests on PaperLib (release v4.36.0; PaperLib is AI-written and agent-reviewed):
`RestrictedDyckMonoid.dyckLanguage` and `isContextFree_dyckLanguage`
(`PaperLib/Computability/ContextFree/Dyck.lean`); `Language.IsContextFree.preimage_flatMap`,
`IsContextFree.image_flatMap`, `IsContextFree.inf_isRegular`, `IsContextFree.add`,
`IsContextFree.one` and `IsContextFree.zero`
(`PaperLib/Computability/ContextFree/Closure.lean`). From this repository:
`Language.IsContextFree.exists_shamir` (`KnownResultsPaperLib/Computability/Shamir.lean`);
`Language.isRegular_cons_none_map_some`
(`KnownResultsPaperLib/Computability/HardestContextFree.lean`); `Language.isRegular_ne_nil`
(`KnownResultsPaperLib/Computability/ChomskySchutzenberger.lean`).
-/

@[expose] public section

universe u

open RestrictedDyckMonoid

namespace Language

variable {α : Type u} {V : Type*}

/-- The language read off the Dyck words over `V` by the start bracket `X` and the finite sets
of bracket words `φ a`: the words `a₁ ⋯ aₙ` for which one can pick `vᵢ ∈ φ aᵢ` with `.inl X`
followed by `v₁ ⋯ vₙ` a Dyck word. -/
def shamirLanguage (X : V) (φ : α → Finset (List (V ⊕ V))) : Language α :=
  {u | ∃ ws : List (List (V ⊕ V)),
    List.Forall₂ (fun a v ↦ v ∈ φ a) u ws ∧ .inl X :: ws.flatten ∈ dyckLanguage V}

/-- A choice of one word of `φ a` per letter of `u` is a word of pairs `(a, v)` with `v ∈ φ a`
lying over `u`. -/
theorem _root_.List.forall₂_mem_iff_exists_sigma {β : Type*} {φ : α → Finset β} {u : List α}
    {ws : List β} :
    List.Forall₂ (fun a v ↦ v ∈ φ a) u ws ↔
      ∃ s : List (Σ a, ↥(φ a)), s.map (·.1) = u ∧ s.map (·.2.1) = ws := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨[], rfl, rfl⟩
    | @cons a v u ws hv _ ih =>
      obtain ⟨s, rfl, rfl⟩ := ih
      exact ⟨⟨a, v, hv⟩ :: s, rfl, rfl⟩
  · rintro ⟨s, rfl, rfl⟩
    induction s with
    | nil => exact .nil
    | cons p s ih => exact .cons p.2.2 ih

/-- **The converse of Shamir's theorem**: over a finite alphabet, a language read off the Dyck
words by a start bracket and finite sets of bracket words is context-free. -/
theorem isContextFree_shamirLanguage [Finite α] [Finite V] (X : V)
    (φ : α → Finset (List (V ⊕ V))) : (shamirLanguage X φ).IsContextFree := by
  let ψ : Option (Σ a, ↥(φ a)) → List (V ⊕ V) := fun o ↦ o.elim [.inl X] fun p ↦ p.2.1
  let er : Option (Σ a, ↥(φ a)) → List α := fun o ↦ o.elim [] fun p ↦ [p.1]
  have hψ : ∀ s : List (Σ a, ↥(φ a)),
      (none :: s.map some).flatMap ψ = .inl X :: (s.map (·.2.1)).flatten := by
    intro s; induction s <;> simp_all [ψ]
  have her : ∀ s : List (Σ a, ↥(φ a)), (none :: s.map some).flatMap er = s.map (·.1) := by
    intro s; induction s <;> simp_all [er]
  let S : Language (Option (Σ a, ↥(φ a))) := {v | v.flatMap ψ ∈ dyckLanguage V} ⊓
    {v | ∃ s : List (Σ a, ↥(φ a)), v = none :: s.map some}
  have hK : IsContextFree (List.flatMap er '' S) :=
    (((isContextFree_dyckLanguage V).preimage_flatMap ψ).inf_isRegular
      (isRegular_cons_none_map_some _)).image_flatMap er
  suffices h : shamirLanguage X φ = List.flatMap er '' S by rw [h]; exact hK
  ext u
  constructor
  · rintro ⟨ws, hws, hD⟩
    obtain ⟨s, rfl, rfl⟩ := List.forall₂_mem_iff_exists_sigma.mp hws
    refine ⟨none :: s.map some, ⟨?_, s, rfl⟩, her s⟩
    change (none :: s.map some).flatMap ψ ∈ dyckLanguage V
    rw [hψ]
    exact hD
  · rintro ⟨_, ⟨hv, s, rfl⟩, rfl⟩
    change (none :: s.map some).flatMap ψ ∈ dyckLanguage V at hv
    rw [hψ] at hv
    rw [her]
    exact ⟨_, List.forall₂_mem_iff_exists_sigma.mpr ⟨s, rfl, rfl⟩, hv⟩

/-- **Shamir's characterisation of the context-free languages** over a finite alphabet: a
language is context-free exactly when, apart from the empty word, it is read off the Dyck words
over a finite bracket alphabet by a start bracket and finite sets of bracket words, each word
beginning with a closing bracket. -/
theorem isContextFree_iff_exists_shamir [Finite α] {L : Language α} :
    L.IsContextFree ↔ ∃ (V : Type) (_ : Fintype V) (X : V) (φ : α → Finset (List (V ⊕ V))),
      (∀ a, ∀ v ∈ φ a, ∃ (Y : V) (m : List (V ⊕ V)), v = .inr Y :: m) ∧
      ∀ u : List α, u ∈ L ∧ u ≠ [] ↔ u ∈ shamirLanguage X φ := by
  classical
  refine ⟨fun hL ↦ hL.exists_shamir, ?_⟩
  rintro ⟨V, _, X, φ, -, hLφ⟩
  have hS : (shamirLanguage X φ ⊓ {u | u ≠ []}).IsContextFree :=
    (isContextFree_shamirLanguage X φ).inf_isRegular (isRegular_ne_nil α)
  have hL : L = (if [] ∈ L then 1 else 0) + shamirLanguage X φ ⊓ {u | u ≠ []} := by
    ext u
    rw [mem_add]
    change _ ↔ _ ∨ (u ∈ shamirLanguage X φ ∧ u ≠ [])
    rw [← hLφ]
    by_cases hu : u = []
    · subst hu
      split_ifs with h0 <;> simp [h0, mem_one]
    · split_ifs <;> simp [hu, mem_one]
  rw [hL]
  refine IsContextFree.add ?_ hS
  split_ifs
  exacts [IsContextFree.one, IsContextFree.zero]

end Language
