module

public import MusicConjectures.Harmony.PracticeMorphism

/-!
# Secondary chords and modulations carried from one harmonic practice to another

D. Flieder, *Mathematical principles of a generalized tonal practice*, arXiv:2609.22975, §6.4.2.3
(pp. 86–88), lets a chord `c` of a key act as the tonic chord of another key `k'`: it may be
preceded by a chord of `k'` (a secondary chord, rule 47), or open a phrase in `k'` (a modulation,
rule 48). Morphisms of practices (Definitions 6.9 and 6.10, pp. 99–101) ask nothing about these two
rules, and need not carry them (`secondary_not_carried`).

`KeyedPractice.Morphism.home_eq` is a condition that is enough: **when a chord `c` of a key is the
tonic chord of `k'`, its image is the tonic chord of the image of `k'`**.

* `KeyedPractice.Morphism.generates` : with it, every progression with secondary chords and
  modulations is sent to one the second practice allows.
* `KeyedPractice.Morphism.pieces` : so is every piece made of several phrases.
* `KeyedPractice.transposeMorphism` : transposing a practice that is the same in every key satisfies
  it.

Each chord of a progression comes with the key it is read in, because the map of the chords in the
source depends on the key.
-/

@[expose] public section

open Finset

namespace HarmonicPractice

/-- The symbols above the chords, read in a key `k`, and the chords before they are played. -/
inductive KeySymbol (K F C : Type*)
  | level (k : K) (l : Level F)
  | chord (k : K) (c : C)
  deriving DecidableEq

/-- A harmonic practice over several keys. -/
structure KeyedPractice (K F C : Type*) where
  /-- The practice of each key. -/
  practice : K → Practice F C
  /-- The chords of each key. -/
  vocabulary : K → Finset C
  /-- The tonic chord of each key. -/
  home : K → C

variable {K K' F F' C C' : Type}

/-- Read a symbol of the practice of a key `k` as a symbol in that key. -/
def inKey (k : K) : Symbol C (Level F) → Symbol (K × C) (KeySymbol K F C)
  | .terminal c => .nonterminal (.chord k c)
  | .nonterminal l => .nonterminal (.level k l)

namespace KeyedPractice

variable [Fintype K] [Fintype K'] [Fintype F] [Fintype F'] [Fintype C] [Fintype C']

/-- The rules of a practice over several keys. -/
inductive IsRule (P : KeyedPractice K F C) : ContextFreeRule (K × C) (KeySymbol K F C) → Prop
  /-- A rule of the practice of a key. -/
  | inside (k : K) (r : ContextFreeRule C (Level F)) (hr : r ∈ (P.practice k).rules) :
      IsRule P ⟨.level k r.input, r.output.map (inKey k)⟩
  /-- A chord is played. -/
  | play (k : K) (c : C) : IsRule P ⟨.chord k c, [.terminal (k, c)]⟩
  /-- A chord that is the tonic chord of `k'` is preceded by a chord of `k'`. -/
  | secondary (k k' : K) (c s : C) (hc : c ∈ P.vocabulary k) (h : P.home k' = c)
      (hs : s ∈ P.vocabulary k') :
      IsRule P ⟨.chord k c, [.terminal (k', s), .nonterminal (.chord k c)]⟩
  /-- A chord that is the tonic chord of `k'` opens a phrase in `k'`. -/
  | modulation (k k' : K) (c : C) (hc : c ∈ P.vocabulary k) (h : P.home k' = c) :
      IsRule P ⟨.chord k c, [.nonterminal (.level k' .phrase)]⟩

theorem finite_rules (P : KeyedPractice K F C) : {r | P.IsRule r}.Finite := by
  classical
  refine ((((Set.finite_iUnion fun k => ((P.practice k).rules.finite_toSet.image fun r =>
    (⟨.level k r.input, r.output.map (inKey k)⟩ : ContextFreeRule (K × C) (KeySymbol K F C)))).union
    (Set.finite_range fun e : K × C => ⟨.chord e.1 e.2, [.terminal e]⟩)).union
    (Set.finite_range fun e : K × K × C × C =>
      ⟨.chord e.1 e.2.2.1, [.terminal (e.2.1, e.2.2.2), .nonterminal (.chord e.1 e.2.2.1)]⟩)).union
    (Set.finite_range fun e : K × K × C =>
      ⟨.chord e.1 e.2.2, [.nonterminal (.level e.2.1 .phrase)]⟩)).subset ?_
  rintro _ (⟨k, r, hr⟩ | ⟨k, c⟩ | ⟨k, k', c, s, -, -, -⟩ | ⟨k, k', c, -, -⟩)
  · exact .inl (.inl (.inl (Set.mem_iUnion.mpr ⟨k, r, hr, rfl⟩)))
  · exact .inl (.inl (.inr ⟨(k, c), rfl⟩))
  · exact .inl (.inr ⟨(k, k', c, s), rfl⟩)
  · exact .inr ⟨(k, k', c), rfl⟩

/-- The grammar of the phrases that start in the key `k`. -/
noncomputable def grammar (P : KeyedPractice K F C) (k : K) : ContextFreeGrammar (K × C) where
  NT := KeySymbol K F C
  initial := .level k .phrase
  rules := P.finite_rules.toFinset

/-- The pieces: one or more phrases in a row, each starting in its own key (rule 40, p. 83). -/
noncomputable def pieces (P : KeyedPractice K F C) : Language (K × C) :=
  (⨆ k, (P.grammar k).language) * KStar.kstar (⨆ k, (P.grammar k).language)

/-- A morphism of practices over several keys. -/
structure Morphism (P : KeyedPractice K F C) (P' : KeyedPractice K' F' C') where
  /-- The map of the keys. -/
  onKeys : K → K'
  /-- The morphism between the practices of a key and of its image. -/
  inside : ∀ k, Practice.Morphism (P.practice k) (P'.practice (onKeys k))
  vocabulary_mem : ∀ k, ∀ c ∈ P.vocabulary k, (inside k).onChords c ∈ P'.vocabulary (onKeys k)
  /-- **The tonic chords of other keys stay tonic chords.** -/
  home_eq : ∀ k k', P.home k' ∈ P.vocabulary k →
    P'.home (onKeys k') = (inside k).onChords (P.home k')

namespace Morphism

variable {P : KeyedPractice K F C} {P' : KeyedPractice K' F' C'}

/-- The map of the chords, each read in its key. -/
def onPlayed (m : Morphism P P') (e : K × C) : K' × C' :=
  (m.onKeys e.1, (m.inside e.1).onChords e.2)

/-- The map of the symbols. -/
def onSymbols (m : Morphism P P') : KeySymbol K F C → KeySymbol K' F' C'
  | .level k l => .level (m.onKeys k) (l.map (m.inside k).onFunctions)
  | .chord k c => .chord (m.onKeys k) ((m.inside k).onChords c)

omit [Fintype K] [Fintype K'] in
theorem isRule (m : Morphism P P') {r : ContextFreeRule (K × C) (KeySymbol K F C)}
    (hr : P.IsRule r) :
    P'.IsRule ⟨m.onSymbols r.input, r.output.map (mapSymbol m.onPlayed m.onSymbols)⟩ := by
  rcases hr with ⟨k, r, hr⟩ | ⟨k, c⟩ | ⟨k, k', c, s, hc, rfl, hs⟩ | ⟨k, k', c, hc, rfl⟩
  · have h := IsRule.inside (P := P') (m.onKeys k) _ ((m.inside k).rules_mem hr)
    have e : inKey (m.onKeys k) ∘
        mapSymbol (m.inside k).onChords (Level.map (m.inside k).onFunctions) =
        mapSymbol m.onPlayed m.onSymbols ∘ inKey k := funext fun x => by cases x <;> rfl
    rw [List.map_map, e, ← List.map_map] at h
    exact h
  · exact .play _ _
  · exact .secondary _ _ _ _ (m.vocabulary_mem _ _ hc) (m.home_eq _ _ hc)
      (m.vocabulary_mem _ _ hs)
  · exact .modulation _ _ _ (m.vocabulary_mem _ _ hc) (m.home_eq _ _ hc)

/-- **Progressions with secondary chords and modulations are carried too.** -/
theorem generates (m : Morphism P P') (k : K) {w : List (K × C)}
    (hw : w ∈ (P.grammar k).language) :
    w.map m.onPlayed ∈ (P'.grammar (m.onKeys k)).language := by
  have key := derives_map (g := P.grammar k) (g' := P'.grammar (m.onKeys k)) m.onPlayed m.onSymbols
    (fun _ hr => P'.finite_rules.mem_toFinset.mpr (m.isRule (P.finite_rules.mem_toFinset.mp hr))) hw
  rw [List.map_map] at key
  rw [ContextFreeGrammar.mem_language_iff, List.map_map]
  exact key

/-- **Pieces are carried too.** -/
theorem pieces (m : Morphism P P') {w : List (K × C)} (hw : w ∈ P.pieces) :
    w.map m.onPlayed ∈ P'.pieces := by
  have le : Language.map m.onPlayed (⨆ k, (P.grammar k).language) ≤
      ⨆ k, (P'.grammar k).language := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨k, hk⟩ := Language.mem_iSup.mp hv
    exact Language.mem_iSup.mpr ⟨_, m.generates k hk⟩
  have h : w.map m.onPlayed ∈ Language.map m.onPlayed P.pieces := ⟨w, hw, rfl⟩
  rw [KeyedPractice.pieces, map_mul, Language.map_kstar] at h
  exact mul_le_mul' le (kstar_mono le) h

end Morphism

/-- A group `G` of transpositions moves the keys and the chords. A practice is the same in every key
when each `t` carries the practice of a key `k` to that of `t +ᵥ k`. -/
structure SameInEveryKey (G : Type*) [VAdd G K] [VAdd G C] (P : KeyedPractice K F C) : Prop where
  functions_vadd : ∀ (t : G) k c, (P.practice (t +ᵥ k)).functions (t +ᵥ c) =
    (P.practice k).functions c
  start_eq : ∀ (t : G) k, (P.practice (t +ᵥ k)).start = (P.practice k).start
  expand_eq : ∀ (t : G) k, (P.practice (t +ᵥ k)).expand = (P.practice k).expand
  vocabulary_vadd : ∀ (t : G) k, ∀ c ∈ P.vocabulary k, t +ᵥ c ∈ P.vocabulary (t +ᵥ k)
  home_vadd : ∀ (t : G) k, P.home (t +ᵥ k) = t +ᵥ P.home k

/-- **Transposing** is a morphism: the key, the chords and the tonic chords move together. -/
def transposeMorphism {G : Type*} [VAdd G K] [VAdd G C] {P : KeyedPractice K F C}
    (h : P.SameInEveryKey G) (t : G) : Morphism P P where
  onKeys k := t +ᵥ k
  inside k :=
    { onFunctions := id
      onChords := fun c => t +ᵥ c
      functions_mem := fun c α hα => by rw [h.functions_vadd]; exact hα
      start_mem := fun α hα => by rw [h.start_eq]; exact hα
      expand_mem := fun e he => by
        rw [h.expand_eq]
        obtain ⟨α, x, y⟩ := e
        cases x <;> cases y <;> exact he }
  vocabulary_mem k := h.vocabulary_vadd t k
  home_eq _ k' _ := h.home_vadd t k'

end KeyedPractice
end HarmonicPractice
