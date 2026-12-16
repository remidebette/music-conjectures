module

public import Mathlib.Computability.ContextFreeGrammar
public import MusicConjectures.Harmony.HarmonicPractice

/-!
# Chord progressions carried from one harmonic practice to another

D. Flieder, *Mathematical principles of a generalized tonal practice*, arXiv:2609.22975, §6.5.4
(pp. 99–106), defines morphisms between harmonic practices: a map `g` of the functions and a map `f`
of the chords, such that the regions a phrase may start with and the expansions of the regions are
sent into those of the target, and a chord with function `α` is sent to a chord with function `g α`
(Definitions 6.9 and 6.10). The source translates one progression as an example.

* `derives_map` : for any two context-free grammars, renaming the symbols carries derivations to
  derivations when it carries rules to rules.
* `Practice.Morphism.generates` : **every progression the first practice allows is sent, chord by
  chord, to a progression the second allows**, for the part of the grammar made of phrases, regions,
  functions and chords.
* `secondary_not_carried` : the rules for secondary chords are outside this result. In the example
  of the source (pp. 101–106) the dominant chord of the major scale is a transposition of the tonic
  chord, so that it can be the tonic of another key, and its image is not. The source adds an
  altered chord there for this reason (p. 105).
-/

@[expose] public section

open Finset OrbitCover

namespace HarmonicPractice

section Grammar

variable {T T' N N' : Type*}

/-- Rename the symbols of a grammar. -/
def mapSymbol (ψ : T → T') (φ : N → N') : Symbol T N → Symbol T' N'
  | .terminal t => .terminal (ψ t)
  | .nonterminal n => .nonterminal (φ n)

/-- **A renaming that carries rules to rules carries derivations to derivations.** -/
theorem derives_map {g : ContextFreeGrammar T} {g' : ContextFreeGrammar T'} (ψ : T → T')
    (φ : g.NT → g'.NT)
    (h : ∀ r ∈ g.rules, (⟨φ r.input, r.output.map (mapSymbol ψ φ)⟩ : ContextFreeRule T' g'.NT) ∈
      g'.rules) {u v : List (Symbol T g.NT)} (huv : g.Derives u v) :
    g'.Derives (u.map (mapSymbol ψ φ)) (v.map (mapSymbol ψ φ)) := by
  induction huv with
  | refl => exact ContextFreeGrammar.Derives.refl _
  | tail _ hp ih =>
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    refine ih.trans_produces ⟨_, h r hr, ?_⟩
    simpa [mapSymbol] using ContextFreeRule.rewrites_of_exists_parts
      (⟨φ r.input, r.output.map (mapSymbol ψ φ)⟩ : ContextFreeRule T' g'.NT)
      (p.map (mapSymbol ψ φ)) (q.map (mapSymbol ψ φ))

end Grammar

/-- The symbols above the chords: a phrase, the region of a function, and a function. -/
inductive Level (F : Type*)
  | phrase
  | region (α : F)
  | function (α : F)
  deriving DecidableEq

/-- Rename the functions. -/
def Level.map {F F' : Type*} (g : F → F') : Level F → Level F'
  | .phrase => .phrase
  | .region α => .region (g α)
  | .function α => .function (g α)

/-- The part of a harmonic practice that the map of functions and the map of chords see: the
functions of each chord, the regions a phrase may start with, and the expansions of a region into
two symbols. -/
structure Practice (F C : Type*) where
  /-- The functions of a chord. -/
  functions : C → Finset F
  /-- The regions a phrase may be rewritten as. -/
  start : Finset F
  /-- The expansions of a region into two symbols. -/
  expand : Finset (F × Level F × Level F)

namespace Practice

variable {F F' C C' : Type} [Fintype F] [Fintype F'] [Fintype C] [Fintype C']

open Classical in
/-- The rules of a practice: a phrase becomes a region or two phrases, a region becomes two symbols
or its function, and a function becomes one of its chords. -/
noncomputable def rules (P : Practice F C) : Finset (ContextFreeRule C (Level F)) :=
  {⟨.phrase, [.nonterminal .phrase, .nonterminal .phrase]⟩} ∪
  P.start.image (fun α => ⟨.phrase, [.nonterminal (.region α)]⟩) ∪
  univ.image (fun α => ⟨.region α, [.nonterminal (.function α)]⟩) ∪
  P.expand.image (fun e => ⟨.region e.1, [.nonterminal e.2.1, .nonterminal e.2.2]⟩) ∪
  (univ.filter fun e : F × C => e.1 ∈ P.functions e.2).image
    (fun e => ⟨.function e.1, [.terminal e.2]⟩)

/-- The grammar of a practice. -/
noncomputable def grammar (P : Practice F C) : ContextFreeGrammar C where
  NT := Level F
  initial := .phrase
  rules := P.rules

/-- A morphism of practices (Definitions 6.9 and 6.10). -/
structure Morphism (P : Practice F C) (P' : Practice F' C') where
  /-- The map of the functions. -/
  onFunctions : F → F'
  /-- The map of the chords. -/
  onChords : C → C'
  functions_mem : ∀ c, ∀ α ∈ P.functions c, onFunctions α ∈ P'.functions (onChords c)
  start_mem : ∀ α ∈ P.start, onFunctions α ∈ P'.start
  expand_mem : ∀ e ∈ P.expand,
    (onFunctions e.1, e.2.1.map onFunctions, e.2.2.map onFunctions) ∈ P'.expand

theorem Morphism.rules_mem {P : Practice F C} {P' : Practice F' C'} (m : Morphism P P')
    {r : ContextFreeRule C (Level F)} (hr : r ∈ P.rules) :
    ⟨r.input.map m.onFunctions, r.output.map (mapSymbol m.onChords (Level.map m.onFunctions))⟩ ∈
      P'.rules := by
  simp only [rules, mem_union, mem_singleton, mem_image, mem_filter, mem_univ, true_and] at hr ⊢
  rcases hr with (((rfl | ⟨α, hα, rfl⟩) | ⟨α, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
  · exact .inl (.inl (.inl (.inl rfl)))
  · exact .inl (.inl (.inl (.inr ⟨_, m.start_mem α hα, rfl⟩)))
  · exact .inl (.inl (.inr ⟨_, rfl⟩))
  · exact .inl (.inr ⟨_, m.expand_mem e he, rfl⟩)
  · exact .inr ⟨(m.onFunctions e.1, m.onChords e.2), m.functions_mem _ _ he, rfl⟩

/-- **A morphism sends every progression of the first practice to a progression of the second.** -/
theorem Morphism.generates {P : Practice F C} {P' : Practice F' C'} (m : Morphism P P')
    {w : List C} (hw : w ∈ P.grammar.language) : w.map m.onChords ∈ P'.grammar.language := by
  have key := derives_map (g := P.grammar) (g' := P'.grammar) m.onChords (Level.map m.onFunctions)
    (fun _ hr => m.rules_mem hr) hw
  rw [List.map_map] at key
  rw [ContextFreeGrammar.mem_language_iff, List.map_map]
  exact key

end Practice

/-- In the example of the source, G–B–D is a transposition of C–E–G, and its image F♯–A–D–E is not a
transposition of A–C–F♯–G♯, the image of C–E–G. -/
theorem secondary_not_carried :
    (∃ p : ZMod 12, translate p {0, 4, 7} = ({7, 11, 2} : Finset (ZMod 12))) ∧
      ¬ ∃ p : ZMod 12, translate p {9, 0, 6, 8} = ({6, 9, 2, 4} : Finset (ZMod 12)) := by
  decide +kernel

end HarmonicPractice
