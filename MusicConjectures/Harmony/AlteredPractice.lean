module

public import MusicConjectures.Grammar.FunctionalExpansion
public import MusicConjectures.Harmony.PracticeModulation

/-!
# Altered chords inside the grammar of a harmonic practice

D. Flieder, *Mathematical principles of a generalized tonal practice*, arXiv:2609.22975, §6.2–6.4
(pp. 70–91), builds a harmonic practice from a few choices: the kinds of mode in use, a chord type,
the alterations allowed in each kind of mode, the functions of the plain and altered degrees, and
the rules for the regions. `System` collects them, and `System.practice` is the practice they give,
on the keys `(i, t)`: the kind of mode `i` with its tonic on the note `t`.

A chord is its set of notes, which repairs two steps of the source (see `HarmonicPractice.lean`):

* two keys can share a chord, so that pivot chords exist;
* `System.mem_functions` : a chord has the functions of all the altered degrees that give it, so
  that two alterations that give the same chord never disagree.

Results:

* `System.sameInEveryKey` : **the practice is the same in every key**, so that every progression can
  be transposed, altered chords, secondary chords and modulations included (`System.transpose`).
* `commonPractice` : the major and minor modes with the alterations of Example 6.1 (p. 72), the
  three main functions, and the rules for the regions of M. Rohrmeier, *Towards a generative syntax
  of tonal harmony*, Journal of Mathematics and Music 5 (2011), 35–53,
  doi:10.1080/17459737.2011.573676, rules (4)–(7), p. 40.
* `secondary_dominant_allowed` : it allows the progression A, D, G, C in C major, all four chords
  major. D is the second degree with F raised, and A is a chord of D major that leads to it.
-/

@[expose] public section

open Finset OrbitCover
open scoped Pointwise

namespace HarmonicPractice

/-- The keys: a kind of mode and the note of its tonic. -/
def Key (I : Type*) (N : ℕ) := I × ZMod N

instance {I : Type*} {N : ℕ} [NeZero N] [Fintype I] : Fintype (Key I N) :=
  inferInstanceAs (Fintype (I × ZMod N))

/-- A key moved up by `t` notes. -/
instance {I : Type*} {N : ℕ} : VAdd (ZMod N) (Key I N) := ⟨fun t k => (k.1, t + k.2)⟩

/-- The choices behind a harmonic practice. `I` is the set of kinds of mode. -/
structure System (d N : ℕ) (I F : Type) where
  /-- The notes of each kind of mode, from its tonic. -/
  scale : I → ZMod d → ZMod N
  /-- The degrees of the chord on the first degree. -/
  chord : Finset (ZMod d)
  /-- The alterations allowed in each kind of mode: the change of each degree, in notes. -/
  alterations : I → Finset (ZMod d → ZMod N)
  /-- The functions of each altered degree. -/
  functions : I → (ZMod d → ZMod N) → ZMod d → Finset F
  /-- The regions a phrase may start with. -/
  start : I → Finset F
  /-- The expansions of a region into two symbols. -/
  expand : I → Finset (F × Level F × Level F)

namespace System

variable {d N : ℕ} {I F : Type} (S : System d N I F)

/-- The chord on the degree `m` of the mode `i`, altered by `δ`, in the key whose tonic is `t`. -/
def chordAt (i : I) (δ : ZMod d → ZMod N) (m : ZMod d) (t : ZMod N) : Finset (ZMod N) :=
  translate t (chordOn (fun x => S.scale i x + δ x) S.chord m)

theorem chordAt_add (i : I) (δ : ZMod d → ZMod N) (m : ZMod d) (t u : ZMod N) :
    S.chordAt i δ m (t + u) = t +ᵥ S.chordAt i δ m u := by
  rw [← translate_eq_vadd, chordAt, chordAt, translate_translate, add_comm]

variable [NeZero d] [DecidableEq F]

/-- **The practice of a system.** -/
def practice : KeyedPractice (Key I N) F (Finset (ZMod N)) where
  practice k :=
    { functions := fun c => ((S.alterations k.1 ×ˢ univ).filter
        fun e => S.chordAt k.1 e.1 e.2 k.2 = c).biUnion fun e => S.functions k.1 e.1 e.2
      start := S.start k.1
      expand := S.expand k.1 }
  vocabulary k := (S.alterations k.1 ×ˢ univ).image fun e => S.chordAt k.1 e.1 e.2 k.2
  home k := S.chordAt k.1 0 0 k.2

/-- A chord has the functions of all the altered degrees that give it. -/
theorem mem_functions (k : Key I N) (c : Finset (ZMod N)) (α : F) :
    α ∈ (S.practice.practice k).functions c ↔
      ∃ δ ∈ S.alterations k.1, ∃ m, S.chordAt k.1 δ m k.2 = c ∧ α ∈ S.functions k.1 δ m := by
  simp [practice]; aesop

/-- **The practice of a system is the same in every key.** -/
theorem sameInEveryKey : S.practice.SameInEveryKey (ZMod N) where
  functions_vadd t k c := by
    ext α
    rw [mem_functions, mem_functions]
    change (∃ δ ∈ S.alterations k.1, ∃ m, S.chordAt k.1 δ m (t + k.2) = t +ᵥ c ∧ _) ↔ _
    simp only [chordAt_add, vadd_left_cancel_iff]
    rfl
  start_eq _ _ := rfl
  expand_eq _ _ := rfl
  vocabulary_vadd t k c hc := by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hc
    exact mem_image.mpr ⟨e, he, S.chordAt_add k.1 e.1 e.2 t k.2⟩
  home_vadd t k := S.chordAt_add k.1 0 0 t k.2

variable [NeZero N] [Fintype I] [Fintype F]

/-- **Every progression can be transposed**, altered chords, secondary chords and modulations
included. -/
theorem transpose (t : ZMod N) (k : Key I N) {w : List (Key I N × Finset (ZMod N))}
    (hw : w ∈ (S.practice.grammar k).language) :
    (w.map fun e => (t +ᵥ e.1, t +ᵥ e.2)) ∈ (S.practice.grammar (t +ᵥ k)).language :=
  (KeyedPractice.transposeMorphism S.sameInEveryKey t).generates k hw

end System

namespace KeyedPractice

variable {K F C : Type} [Fintype K] [Fintype F] [Fintype C] (P : KeyedPractice K F C)

/-- The symbol `x` can become the progression `w`. -/
def Yields (x : KeySymbol K F C) (w : List (K × C)) : Prop :=
  ∀ k, (P.grammar k).Derives [.nonterminal x] (w.map .terminal)

variable {P}

theorem IsRule.produces {r : ContextFreeRule (K × C) (KeySymbol K F C)} (h : P.IsRule r) (k : K) :
    (P.grammar k).Produces [.nonterminal r.input] r.output :=
  ⟨r, P.finite_rules.mem_toFinset.mpr h, .input_output⟩

theorem Yields.play (k : K) (c : C) : P.Yields (.chord k c) [(k, c)] :=
  fun k₀ => (IsRule.play k c).produces k₀ |>.single

theorem Yields.one {x y : KeySymbol K F C} {w : List (K × C)}
    (h : P.IsRule ⟨x, [.nonterminal y]⟩) (hy : P.Yields y w) : P.Yields x w :=
  fun k => (h.produces k).trans_derives (hy k)

theorem Yields.two {x y z : KeySymbol K F C} {v w : List (K × C)}
    (h : P.IsRule ⟨x, [.nonterminal y, .nonterminal z]⟩) (hy : P.Yields y v) (hz : P.Yields z w) :
    P.Yields x (v ++ w) := fun k => by
  rw [List.map_append]
  exact (h.produces k).trans_derives (((hy k).append_right _).trans ((hz k).append_left _))

theorem Yields.secondary {k k' : K} {c s : C} (hc : c ∈ P.vocabulary k) (h : P.home k' = c)
    (hs : s ∈ P.vocabulary k') {w : List (K × C)} (hw : P.Yields (.chord k c) w) :
    P.Yields (.chord k c) ((k', s) :: w) := fun k₀ =>
  ((IsRule.secondary k k' c s hc h hs).produces k₀).trans_derives
    ((hw k₀).append_left [.terminal (k', s)])

omit [Fintype K] in
theorem IsRule.phrase {k : K} {α : F} (h : α ∈ (P.practice k).start) :
    P.IsRule ⟨.level k .phrase, [.nonterminal (.level k (.region α))]⟩ :=
  .inside k ⟨.phrase, [.nonterminal (.region α)]⟩ (by simp [Practice.rules, h])

omit [Fintype K] in
theorem IsRule.region (k : K) (α : F) :
    P.IsRule ⟨.level k (.region α), [.nonterminal (.level k (.function α))]⟩ :=
  .inside k ⟨.region α, [.nonterminal (.function α)]⟩ (by simp [Practice.rules])

omit [Fintype K] in
theorem IsRule.split {k : K} {α : F} {x y : Level F} (h : (α, x, y) ∈ (P.practice k).expand) :
    P.IsRule ⟨.level k (.region α), [.nonterminal (.level k x), .nonterminal (.level k y)]⟩ :=
  .inside k ⟨.region α, [.nonterminal x, .nonterminal y]⟩ (by simp [Practice.rules, h])

omit [Fintype K] in
theorem IsRule.function {k : K} {α : F} {c : C} (h : α ∈ (P.practice k).functions c) :
    P.IsRule ⟨.level k (.function α), [.nonterminal (.chord k c)]⟩ :=
  .inside k ⟨.function α, [.terminal c]⟩ (by simp [Practice.rules, h])

/-- A region becomes its function, then a chord, then what the chord becomes. -/
theorem Yields.region {k : K} {α : F} {c : C} (h : α ∈ (P.practice k).functions c)
    {w : List (K × C)} (hw : P.Yields (.chord k c) w) : P.Yields (.level k (.region α)) w :=
  .one (.region k α) (.one (.function h) hw)

end KeyedPractice

section CommonPractice

open FunctionalExpansion

instance : Fintype Core := ⟨{.t, .s, .d}, fun x => by cases x <;> decide⟩

/-- The rules for the regions: `TR → DR T`, `DR → SR D`, `TR → TR DR`, and `XR → XR XR`. -/
def regionRules : Finset (Core × Level Core × Level Core) :=
  {(.t, .region .d, .function .t), (.d, .region .s, .function .d), (.t, .region .t, .region .d),
    (.t, .region .t, .region .t), (.s, .region .s, .region .s), (.d, .region .d, .region .d)}

/-- The major mode (`false`) and the natural minor mode (`true`), with triads. The alterations of
major raise the fourth degree or lower the seventh. Those of minor raise the seventh, the sixth and
seventh, the third, or the fourth and sixth. -/
def commonPractice : System 7 12 Bool Core where
  scale b := bif b then ![0, 2, 3, 5, 7, 8, 10] else ![0, 2, 4, 5, 7, 9, 11]
  chord := tertian
  alterations b := bif b then
      {0, ![0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 1, 1], ![0, 0, 1, 0, 0, 0, 0],
        ![0, 0, 0, 1, 0, 1, 0]}
    else {0, ![0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, -1]}
  functions b _ := bif b then ![{.t}, {.s}, {.t}, {.s}, {.d}, {.s}, {.d}]
    else ![{.t}, {.s}, {.d}, {.s}, {.d}, {.t}, {.d}]
  start _ := {.t}
  expand _ := regionRules

/-- The major key on the note `t`. -/
def majorKey (t : ZMod 12) : Key Bool 12 := (false, t)

/-- The major chord on the note `t`. -/
def majorChord (t : ZMod 12) : Finset (ZMod 12) := {t, t + 4, t + 7}

instance : DecidableEq (Key Bool 12) := inferInstanceAs (DecidableEq (Bool × ZMod 12))

/-- D major is a chord of C major only through the raised fourth degree. -/
theorem altered_second_degree :
    majorChord 2 ∈ commonPractice.practice.vocabulary (majorKey 0) ∧
      ∀ m, commonPractice.chordAt false 0 m 0 ≠ majorChord 2 := by
  decide +kernel

theorem home_D : commonPractice.practice.home (majorKey 2) = majorChord 2 := by decide +kernel

theorem dominant_of_D :
    majorChord 9 ∈ commonPractice.practice.vocabulary (majorKey 2) := by decide +kernel

theorem functions_CDG :
    Core.s ∈ (commonPractice.practice.practice (majorKey 0)).functions (majorChord 2) ∧
      Core.d ∈ (commonPractice.practice.practice (majorKey 0)).functions (majorChord 7) ∧
      Core.t ∈ (commonPractice.practice.practice (majorKey 0)).functions (majorChord 0) := by
  decide +kernel

/-- **The progression A, D, G, C in C major is allowed**: A is read in D major, the others in C
major. -/
theorem secondary_dominant_allowed :
    [(majorKey 2, majorChord 9), (majorKey 0, majorChord 2), (majorKey 0, majorChord 7),
      (majorKey 0, majorChord 0)] ∈ (commonPractice.practice.grammar (majorKey 0)).language := by
  obtain ⟨hD, hG, hC⟩ := functions_CDG
  have yD := KeyedPractice.Yields.region hD
    (.secondary altered_second_degree.1 home_D dominant_of_D (.play _ _))
  have yG := KeyedPractice.Yields.one (.function hG) (.play (majorKey 0) _)
  have yC := KeyedPractice.Yields.one (.function hC) (.play (majorKey 0) _)
  have start : Core.t ∈ (commonPractice.practice.practice (majorKey 0)).start := by decide
  have tdt : (Core.t, Level.region .d, Level.function .t) ∈
      (commonPractice.practice.practice (majorKey 0)).expand := by decide
  have dsd : (Core.d, Level.region .s, Level.function .d) ∈
      (commonPractice.practice.practice (majorKey 0)).expand := by decide
  exact KeyedPractice.Yields.one (.phrase start) (.two (.split tdt) (.two (.split dsd) yD yG) yC)
    (majorKey 0)

end CommonPractice
end HarmonicPractice
