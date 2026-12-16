module

public import MusicConjectures.Harmony.AlteredPractice
public import MusicConjectures.Harmony.ModalSystems

/-!
# From a change of scale to a map between harmonic practices, with two examples

D. Flieder, *Mathematical principles of a generalized tonal practice*, arXiv:2609.22975, carries a
harmonic practice from one scale and chord type to another by moving the degrees. `System.Hom`
collects the choices (the modes, the notes of the tonics, the degrees and the functions) with the
checks they have to pass, all on one key and finite.

* `System.Hom.inside` : **they give a morphism between the practices of each key**, in the sense of
  his Definition 6.10 (p. 101).
* `System.Hom.toMorphism` : with the condition on tonic chords, they give a morphism that also
  carries secondary chords, modulations and pieces.

His Example 6.9 (pp. 101–106), from the major and minor modes with triads to two modes of the
melodic minor scale with the chords of degrees 1, 3, 6, 7:

* `melodicHom` : **all his checks hold**, for both modes.
* `not_homeCompatible_melodicHom` : the condition on tonic chords fails, so that secondary chords
  and modulations are not carried.

His Example 6.6 (pp. 90–92), on the scale G♭ A B♭ C D♭ E𝄫 F with the chords of degrees 1, 4, 7:

* `variations_allowed` : **the progression of his Figure 19 is allowed**, with a secondary chord.
  The tenths he adds to two of the chords are left out.
-/

@[expose] public section

open Finset OrbitCover
open scoped Pointwise

namespace HarmonicPractice

namespace System

variable {d N : ℕ} [NeZero d] {I I' F F' : Type} [DecidableEq F] [DecidableEq F']

/-- The altered degrees of a mode. -/
abbrev Altered (d N : ℕ) := (ZMod d → ZMod N) × ZMod d

/-- The altered degrees in use in a mode. -/
def degrees (S : System d N I F) (i : I) : Finset (Altered d N) := S.alterations i ×ˢ univ

/-- The choices that carry a system to another, with their checks on the keys whose tonic is 0. -/
structure Hom (S : System d N I F) (S' : System d N I' F') where
  /-- The map of the kinds of mode. -/
  onModes : I → I'
  /-- How far the tonic moves, for each kind of mode. -/
  shift : I → ZMod N
  /-- The map of the functions. -/
  onFunctions : F → F'
  /-- The map of the altered degrees. -/
  onDegrees : I → Altered d N → Altered d N
  degrees_mem : ∀ i, ∀ e ∈ S.degrees i, onDegrees i e ∈ S'.degrees (onModes i)
  /-- Two altered degrees that give the same chord go to two that give the same chord. -/
  chord_eq : ∀ i, ∀ e ∈ S.degrees i, ∀ e' ∈ S.degrees i,
    S.chordAt i e.1 e.2 0 = S.chordAt i e'.1 e'.2 0 →
      S'.chordAt (onModes i) (onDegrees i e).1 (onDegrees i e).2 0 =
        S'.chordAt (onModes i) (onDegrees i e').1 (onDegrees i e').2 0
  functions_mem : ∀ i, ∀ e ∈ S.degrees i, ∀ α ∈ S.functions i e.1 e.2,
    onFunctions α ∈ S'.functions (onModes i) (onDegrees i e).1 (onDegrees i e).2
  start_mem : ∀ i, ∀ α ∈ S.start i, onFunctions α ∈ S'.start (onModes i)
  expand_mem : ∀ i, ∀ e ∈ S.expand i,
    (onFunctions e.1, e.2.1.map onFunctions, e.2.2.map onFunctions) ∈ S'.expand (onModes i)

omit [NeZero d] [DecidableEq F] in
/-- A chord of the key on `t` is that of the key on 0 moved up by `t`. -/
theorem chordAt_eq_vadd (S : System d N I F) (i : I) (δ : ZMod d → ZMod N) (m : ZMod d)
    (t : ZMod N) : S.chordAt i δ m t = t +ᵥ S.chordAt i δ m 0 := by
  rw [← chordAt_add, add_zero]

namespace Hom

variable {S : System d N I F} {S' : System d N I' F'} (f : Hom S S')

/-- The map of the keys. -/
def onKeys (k : Key I N) : Key I' N := (f.onModes k.1, k.2 + f.shift k.1)

open Classical in
/-- The map of the chords of a key: that of an altered degree that gives the chord. -/
noncomputable def onChords (k : Key I N) (c : Finset (ZMod N)) : Finset (ZMod N) :=
  if h : ∃ e ∈ S.degrees k.1, S.chordAt k.1 e.1 e.2 k.2 = c then
    S'.chordAt (f.onModes k.1) (f.onDegrees k.1 h.choose).1 (f.onDegrees k.1 h.choose).2
      (k.2 + f.shift k.1)
  else ∅

omit [DecidableEq F] [DecidableEq F'] in
/-- The image of a chord can be read on any altered degree that gives it. -/
theorem onChords_chordAt (k : Key I N) {e : Altered d N} (he : e ∈ S.degrees k.1) :
    f.onChords k (S.chordAt k.1 e.1 e.2 k.2) =
      S'.chordAt (f.onModes k.1) (f.onDegrees k.1 e).1 (f.onDegrees k.1 e).2
        (k.2 + f.shift k.1) := by
  have h : ∃ e' ∈ S.degrees k.1, S.chordAt k.1 e'.1 e'.2 k.2 = S.chordAt k.1 e.1 e.2 k.2 :=
    ⟨e, he, rfl⟩
  rw [onChords, dite_eq_left h]
  obtain ⟨h₁, h₂⟩ := h.choose_spec
  generalize h.choose = e' at h₁ h₂ ⊢
  rw [chordAt_eq_vadd, chordAt_eq_vadd _ _ e.1, vadd_left_cancel_iff] at h₂
  rw [chordAt_eq_vadd, chordAt_eq_vadd _ _ (f.onDegrees k.1 e).1, f.chord_eq k.1 _ h₁ _ he h₂]

/-- **The choices give a morphism between the practices of each key.** -/
noncomputable def inside (k : Key I N) :
    Practice.Morphism (S.practice.practice k) (S'.practice.practice (f.onKeys k)) where
  onFunctions := f.onFunctions
  onChords := f.onChords k
  functions_mem c α h := by
    obtain ⟨δ, hδ, m, rfl, hα⟩ := (S.mem_functions k c α).mp h
    have he : (δ, m) ∈ S.degrees k.1 := mem_product.mpr ⟨hδ, mem_univ m⟩
    have h₁ := mem_product.mp (f.degrees_mem k.1 _ he)
    exact (S'.mem_functions (f.onKeys k) _ _).mpr ⟨_, h₁.1, _, (f.onChords_chordAt k he).symm,
      f.functions_mem k.1 _ he α hα⟩
  start_mem := f.start_mem k.1
  expand_mem := f.expand_mem k.1

/-- The condition on tonic chords, on the keys whose tonic is 0: an altered degree that gives the
tonic chord of a key goes to one that gives the tonic chord of the image of this key. -/
def HomeCompatible : Prop :=
  ∀ i, ∀ e ∈ S.degrees i, ∀ i' t, S.chordAt i' 0 0 t = S.chordAt i e.1 e.2 0 →
    S'.chordAt (f.onModes i') 0 0 (t + f.shift i') =
      S'.chordAt (f.onModes i) (f.onDegrees i e).1 (f.onDegrees i e).2 (f.shift i)

/-- **With the condition on tonic chords, the choices carry secondary chords, modulations and
pieces too.** -/
noncomputable def toMorphism (h : f.HomeCompatible) :
    KeyedPractice.Morphism S.practice S'.practice where
  onKeys := f.onKeys
  inside := f.inside
  vocabulary_mem k c hc := by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hc
    exact mem_image.mpr ⟨_, f.degrees_mem k.1 e he, (f.onChords_chordAt k he).symm⟩
  home_eq k k' hk := by
    obtain ⟨e, he, e₁⟩ := mem_image.mp hk
    have e₂ : S.chordAt k'.1 0 0 (k'.2 - k.2) = S.chordAt k.1 e.1 e.2 0 := by
      refine (vadd_left_cancel_iff k.2).mp ?_
      rw [← chordAt_add, ← chordAt_add, add_zero, add_sub_cancel]
      exact e₁.symm
    have e₃ := h k.1 e he k'.1 _ e₂
    change S'.chordAt (f.onModes k'.1) 0 0 (k'.2 + f.shift k'.1) = f.onChords k (S.practice.home k')
    rw [← e₁]
    rw [f.onChords_chordAt k he]
    refine Eq.trans ?_ (S'.chordAt_add _ _ _ k.2 _).symm
    rw [← e₃, ← chordAt_add]
    congr 1; ring

end Hom
end System

open FunctionalExpansion

section Melodic

/-- The specialised functions of the example: tonic, subdominant and dominant, their relatives (`p`)
and their variants (`v`, starred in the source). -/
inductive Special | t | tp | s | sp | sv | d | dp | dv
  deriving DecidableEq

/-- The main function of a specialised one. -/
def Special.core : Special → Core
  | .t | .tp => .t
  | .s | .sp | .sv => .s
  | .d | .dp | .dv => .d

/-- The functions of the triads, in major (`false`) and minor (`true`). -/
def plainSpecial (b : Bool) : ZMod 7 → Special :=
  bif b then ![.t, .sv, .tp, .s, .d, .sp, .dp] else ![.t, .sp, .dp, .s, .d, .tp, .dv]

/-- The functions of the chords on the two modes of the melodic minor scale. -/
def melodicSpecial (b : Bool) : ZMod 7 → Special :=
  bif b then ![.t, .sp, .s, .sv, .dp, .d, .tp] else ![.t, .tp, .s, .sp, .dv, .d, .dp]

/-- The specialised functions are carried as they are by `m ↦ 3 m` on the degrees. -/
theorem special_carried : ∀ b m, melodicSpecial b (3 * m) = plainSpecial b m := by decide

/-- The major and minor modes with triads, and no alteration. -/
def plain : System 7 12 Bool Core where
  scale := commonPractice.scale
  chord := tertian
  alterations _ := {0}
  functions b _ m := {(plainSpecial b m).core}
  start _ := {.t}
  expand _ := regionRules

/-- The scale A B C D E F♯ G♯ from A (`false`) and from B (`true`), with the chords of degrees 1, 3,
6 and 7. -/
def melodic : System 7 12 Bool Core where
  scale b := bif b then ![0, 1, 3, 5, 7, 9, 10] else ![0, 2, 3, 5, 7, 9, 11]
  chord := {0, 2, 5, 6}
  alterations _ := {0}
  functions b _ m := {(melodicSpecial b m).core}
  start _ := {.t}
  expand _ := regionRules

theorem plain_degrees {i : Bool} {e : System.Altered 7 12} (he : e ∈ plain.degrees i) :
    ∃ m, e = (0, m) :=
  ⟨e.2, Prod.ext (mem_singleton.mp (mem_product.mp he).1) rfl⟩

/-- **Example 6.9.** C major goes to the mode on A, and A minor to the mode on B; the degrees go by
`m ↦ 3 m`, and the functions stay. -/
def melodicHom : System.Hom plain melodic where
  onModes := id
  shift b := bif b then 2 else 9
  onFunctions := id
  onDegrees _ e := (e.1, 3 * e.2)
  degrees_mem i e he := mem_product.mpr ⟨(mem_product.mp he).1, mem_univ _⟩
  chord_eq i e he e' he' := by
    obtain ⟨m, rfl⟩ := plain_degrees he
    obtain ⟨m', rfl⟩ := plain_degrees he'
    revert i m m'; decide +kernel
  functions_mem i e he := by
    obtain ⟨m, rfl⟩ := plain_degrees he
    revert i m; decide +kernel
  start_mem := by decide +kernel
  expand_mem := by decide +kernel

/-- The chords of C major go to the seven chords listed on p. 104. -/
theorem melodicHom_chords :
    (univ : Finset (ZMod 7)).image (fun m => (plain.chordAt false 0 m 0,
        melodic.chordAt false 0 (3 * m) 9)) =
      {({0, 4, 7}, {9, 0, 6, 8}), ({2, 5, 9}, {2, 6, 11, 0}), ({4, 7, 11}, {8, 11, 4, 6}),
        ({5, 9, 0}, {0, 4, 9, 11}), ({7, 11, 2}, {6, 9, 2, 4}), ({9, 0, 4}, {11, 2, 8, 9}),
        ({11, 2, 5}, {4, 8, 0, 2})} := by
  decide +kernel

/-- **The condition on tonic chords fails**: G–B–D, on the fifth degree of C major, is the tonic
chord of G major, and its image is not the tonic chord of the image of G major. -/
theorem not_homeCompatible_melodicHom : ¬ melodicHom.HomeCompatible := fun h =>
  absurd
    (h false (0, 4) (mem_product.mpr ⟨mem_singleton_self _, mem_univ _⟩) false 7
      (by decide +kernel)) (by decide +kernel)

end Melodic

section Variations

/-- The scale G♭ A B♭ C D♭ E𝄫 F, from G♭, with the chords of degrees 1, 4 and 7. The alteration
raises the sixth degree by two semitones. The functions are those of the triads of C major, carried
by `m ↦ 5 m`. -/
def variations : System 7 12 Unit Core where
  scale _ := ![0, 3, 4, 6, 7, 8, 11]
  chord := quartal
  alterations _ := {0, ![0, 0, 0, 0, 0, 2, 0]}
  functions _ _ := ![{.t}, {.s}, {.d}, {.d}, {.t}, {.s}, {.d}]
  start _ := {.t}
  expand _ := regionRules

theorem variations_functions :
    ∀ m, variations.functions () 0 (5 * m) = {(plainSpecial false m).core} := by decide

/-- The key on the note `t`. -/
def variationsKey (t : ZMod 12) : Key Unit 12 := ((), t)

/-- The chords of Figure 19, with G♭ for tonic: degrees I, III, altered III, VI and VII, and their
functions. -/
theorem variations_chords :
    Core.t ∈ (variations.practice.practice (variationsKey 6)).functions {6, 0, 5} ∧
      Core.d ∈ (variations.practice.practice (variationsKey 6)).functions {10, 2, 9} ∧
      Core.d ∈ (variations.practice.practice (variationsKey 6)).functions {10, 4, 9} ∧
      Core.s ∈ (variations.practice.practice (variationsKey 6)).functions {2, 9, 1} ∧
      Core.d ∈ (variations.practice.practice (variationsKey 6)).functions {5, 10, 2} := by
  decide +kernel

/-- The altered chord B♭–E–A is the tonic chord moved up by four semitones, and D–G♭–C♯ is the third
degree of its key. -/
theorem variations_secondary :
    ({10, 4, 9} : Finset (ZMod 12)) ∈ variations.practice.vocabulary (variationsKey 6) ∧
      variations.practice.home (variationsKey 10) = {10, 4, 9} ∧
      ({2, 6, 1} : Finset (ZMod 12)) ∈ variations.practice.vocabulary (variationsKey 10) := by
  decide +kernel

/-- **Example 6.6: the progression of Figure 19 is allowed.** Without the added tenths: I, VII, a
secondary chord, altered III, III, I, VI, VII, I. -/
theorem variations_allowed :
    [(variationsKey 6, {6, 0, 5}), (variationsKey 6, {5, 10, 2}), (variationsKey 10, {2, 6, 1}),
      (variationsKey 6, {10, 4, 9}), (variationsKey 6, {10, 2, 9}), (variationsKey 6, {6, 0, 5}),
      (variationsKey 6, {2, 9, 1}), (variationsKey 6, {5, 10, 2}), (variationsKey 6, {6, 0, 5})] ∈
      (variations.practice.grammar (variationsKey 6)).language := by
  obtain ⟨h₁, h₃, h₃', h₆, h₇⟩ := variations_chords
  obtain ⟨v, home, s⟩ := variations_secondary
  have start : Core.t ∈ (variations.practice.practice (variationsKey 6)).start := by decide
  have rule : ∀ e ∈ regionRules, e ∈ (variations.practice.practice (variationsKey 6)).expand :=
    fun _ h => h
  have y₁ := KeyedPractice.Yields.region h₁ (.play _ _)
  have y₃ := KeyedPractice.Yields.region h₃ (.play _ _)
  have y₆ := KeyedPractice.Yields.region h₆ (.play _ _)
  have y₇ := KeyedPractice.Yields.region h₇ (.play _ _)
  have f₇ := KeyedPractice.Yields.one (.function h₇) (.play (variationsKey 6) _)
  have y₃' := KeyedPractice.Yields.region h₃' (.secondary v home s (.play _ _))
  have dd := KeyedPractice.IsRule.split (rule (.d, .region .d, .region .d) (by decide))
  have sd := KeyedPractice.IsRule.split (rule (.d, .region .s, .function .d) (by decide))
  have td := KeyedPractice.IsRule.split (rule (.t, .region .t, .region .d) (by decide))
  have tt := KeyedPractice.IsRule.split (rule (.t, .region .t, .region .t) (by decide))
  exact KeyedPractice.Yields.one (.phrase start)
    (.two tt (.two td y₁ (.two dd y₇ (.two dd y₃' y₃))) (.two tt (.two td y₁ (.two sd y₆ f₇)) y₁))
    (variationsKey 6)

end Variations
end HarmonicPractice
