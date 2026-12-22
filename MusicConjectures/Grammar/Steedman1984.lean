module

public import MusicConjectures.Harmony.ProgressionClock
public import MusicConjectures.Grammar.GrammarTree
public import MusicConjectures.Grammar.GrammarParse
public import MusicConjectures.Grammar.GrammarCNF
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Relation

/-!
# Steedman's 1984 grammar of the twelve-bar blues

**In music.** Steedman (1984) derives every jazz twelve-bar blues from one skeleton of six
two-bar chords, tonic, tonic seventh, subdominant, tonic, dominant seventh, tonic (`I I⁷ IV I V⁷
I`), by a handful of rewrite rules. Two of them split a chord in two halves of its time: into two
copies of itself (rule 1), or into itself followed by its subdominant (rule 2). The others replace
a chord by another while keeping its time: the chord before a dominant seventh may become that
seventh's own dominant seventh (rule 3, which can run backwards along a chain of dominants, as in
the later jazz blues), a dominant seventh may become the chord a half step above its target (rule
4, the tritone substitute), three equal chords may become the chord, its supertonic minor and its
mediant minor (rule 5), and the second of two equal chords may become a passing diminished seventh
(rule 6). A final layer of optional rules adds the sixths, sevenths and ninths that do not change
a chord's function (his (32)).

## Which rules are context-free

Steedman's rules (31), p. 68, with his numbers. His convention: a chord's time is shared equally
among the chords it is rewritten as (p. 61), down to the beat (the metric tree of his Fig. 2,
p. 59; rules may apply "to a bar, half-bar, or quarter-bar beat", p. 61). An affix in brackets
on the left is optional; an affix in brackets on the right is present exactly when the chord on
the left bore it (p. 68).

* **Rule 0**, `S12(m) → I(m) I⁷ IV(m) I(m) V⁷ I(m)` (pp. 61, 68), each chord two bars:
  context-free.
* **Rules 1 and 2**, `x(m)(7) → x(m) x(m)(7)` and `x(m)(7) → x(m)(7) Sd_x` (pp. 61–62, 67–68):
  context-free, as Steedman says himself (p. 62); the halving of time is a feature on the symbol
  (its level in the metric tree), which keeps the grammar context-free. The metrical condition he
  draws from his examples (4) and (3) (pp. 60–61: the subdominant may replace a chord on a weak,
  right branch, not a strong, left one) is built into rule 2 by the order of its right side.
* **Rules 3a and 3b**, `w x⁷ → D_x(m)⁷ x⁷` and `w xm⁷ → D_x⁷ xm⁷` (pp. 63, 67): **not
  context-free.** They rewrite `w` only when the next chord is a dominant seventh, which stays as it
  is: a right context. They also restrict `w` by its history: it carries no affix and its root
  was not changed by an earlier substitution (p. 63, p. 68), which is not a property of the string
  at all. And `w` and the seventh need not be sisters in the metric tree: in his (12) and (13),
  p. 64, `w` is the last bar of one four-bar line and the seventh the first bar of the next. So
  rule 3 cannot be read as the expansion of a common parent without changing his trees.
* **Rule 4**, `D_x⁷ x(m)(7) → ♭St_x(m)(7) x(m)(7)` (pp. 65, 67): **not context-free**; it rewrites
  the dominant seventh in the right context of its target.
* **Rule 5**, `x x x → x St_xm M_xm`, major chords only (pp. 66, 68): **not context-free**; it
  rewrites two symbols at once, in the left context of a third.
* **Rule 6**, `x(m) x(m) Y → x(m) ♯x°⁷ Y`, `Y` one of `D_x`, `St_xm`, `L_xm⁷` (pp. 68, eq. (30)
  and (31)): **not context-free**; it rewrites the middle chord in a left and a right context. His
  Fig. 1 (g), Bar 6 (`IV ♯IV°⁷ IIIm⁷`), shows `L_x` to be the leading note of `x`, a half step
  below. His (30) writes the context `St_xm` without a seventh, his (31) with one; we read the
  context chord's seventh as optional for `St_xm`.
* **The realisations** (32), p. 69, a chord written with or without its added notes: context-free
  (one chord for one chord).

Every rule is non-contracting (`length_le_of_fire`), so Steedman's grammar is a monotone grammar
(type 1 in Chomsky's hierarchy), with the history mark of rule 3 carried on each chord.

## What is formalised

* **The whole system** (`Step`, `Derives`, `language`): a string-rewriting system on sentential
  forms whose letters are the start symbol, chords with their annotations (minor, seventh,
  diminished seventh), their level in the metric tree (`3` for two bars, down to `0` for a beat in
  4/4) and the mark "root changed by a substitution", and surface chords. One step applies one
  rule (`fire`) to a window of adjacent letters. Mathlib and PaperLib have context-free grammars
  but no unrestricted or context-sensitive grammars, so the relation is defined here, as Mathlib's
  `Relation.ReflTransGen` of one step.
* **The context-free core** (`coreRhs`, `core`): rules 0, 1, 2 and the realisations, in the frame
  of `GrammarTree` (right sides, `PTree`, `grammarOf`). Rule 0 is written through its three
  four-bar lines (`S12 → L₁ L₂ L₃`, `L₁ → I(m) I⁷`, `L₂ → IV(m) I(m)`, `L₃ → V⁷ I(m)`, his
  phrasing of p. 60 and the three parts of Fig. 2), which derives the same skeleton and keeps the
  right sides short enough for the chart parser. **The core is sound for the whole system**
  (`core_subset`): every sequence of the core is one of Steedman's.
* **His derivations**, checked step by step (`Examples`): his examples (1), (2), (8), (12), (13),
  (14), (15), (17), (18), (19), (24) (completed as (12)) and Coker's blues (b) of his Fig. 1, on
  12, 19 and 31 notes. Rules 0–6 all occur in them.
* **The basic twelve-bar blues** (his (1), p. 60) is a sequence of the grammar, major or minor, in
  every key, on every note clock and for every generator (`basic_mem_language`), and of the
  context-free core on every finite clock (`basic_mem_core`).

## Left out

* The ternary versions of rules 1 and 2 for triple metres (his note 10, p. 62).
* His (38), p. 72, which writes the subdominant of rule 2 as `Sd_x(m)`, minor after a minor chord:
  we follow (31) and his note 12, p. 67 (the subdominant is major).
* His extension to the plagal cadence ((43), p. 74), outside the twelve-bar blues.
* The enharmonic changes he allows in (21), (22) and the derivations (34)–(35) (pp. 66, 69–72):
  on the chain of fifths, `♯IV` and `♭V` are different places. On 12 notes they coincide, and the
  rules see one chord; on 19 or 31 notes they do not, and those derivations fail as written.
* The consistency of the realisations (p. 69: if one `I` is written `IΔ`, all are).
* Of the surface additions in (32), those with a quality on our list: `x` as `x`, `xΔ` or `x⁷`,
  `x⁷` as itself, `xm` as `xm` or `xm⁷`, `xm⁷` as itself or `xø`, `x°⁷` as itself.

## Sources

* M. J. Steedman, "A generative grammar for jazz chord sequences", *Music Perception* 2(1) (1984)
  52–77: the skeleton (1) p. 60; rules 0–2 (5)–(6) pp. 61–62 and (28)–(29) pp. 67–68; rule 3
  (11) p. 63 and (26) p. 67; rule 4 (16) p. 65 and (27) p. 67; rule 5 (25) p. 66; rule 6 (30)
  p. 68; the collected grammar (31) p. 68; the realisations (32) p. 69; the restriction on `w`
  pp. 63, 68–69; the examples (1)–(3) p. 60, (8) p. 63, (12)–(15) p. 64, (17)–(19) p. 65, (24)
  p. 66; Fig. 1 (b), p. 54, after J. Coker, *Improvising Jazz* (1964).
* The rewriting system on every note clock, the context-free core and the proofs are ours.
-/

@[expose] public section

namespace Steedman1984

open Progression (Quality)
open ProgressionClock (iv Chord)

variable {n : ℕ}

/-! ## Chords and sentential forms -/

/-- A chord of Steedman's rules: a root and his annotations, minor (`m`), seventh (`7`, a dominant
seventh on a major chord, a minor seventh on a minor one), diminished seventh (`°7`). -/
structure SChord (n : ℕ) where
  root : ZMod n
  minor : Bool
  sev : Bool
  dim : Bool
  deriving DecidableEq

/-- A chord in a sentential form: its level in the metric tree (`3`: two bars, `2`: a bar,
`1`: half a bar, `0`: a beat, in 4/4) and whether its root was changed by a substitution. -/
structure Item (n : ℕ) where
  c : SChord n
  lvl : ℕ
  moved : Bool
  deriving DecidableEq

/-- The letters of a sentential form: the start symbol `S12(m)` in the key of tonic `k`, a chord
of the rules, a surface chord. -/
inductive Form (n : ℕ)
  | start (k : ZMod n) (minor : Bool)
  | item (a : Item n)
  | surface (c : Chord n)
  deriving DecidableEq

variable (g : ZMod n)

/-- The major chord on a root. -/
def SChord.maj (r : ZMod n) : SChord n := ⟨r, false, false, false⟩

/-- A chord with no affix: a major triad. -/
def SChord.plain (c : SChord n) : Bool := !c.minor && !c.sev && !c.dim

/-- The subdominant `Sd_x` of a root, major (rule 2, note 12): a fifth down. -/
def sd (r : ZMod n) : SChord n := ⟨r + iv g (-1), false, false, false⟩

/-- The three four-bar lines of rule 0, two chords each. -/
def lineChords (k : ZMod n) (m : Bool) (i : Fin 3) : SChord n × SChord n :=
  match i with
  | ⟨0, _⟩ => (⟨k, m, false, false⟩, ⟨k, false, true, false⟩)
  | ⟨1, _⟩ => (⟨k + iv g (-1), m, false, false⟩, ⟨k, m, false, false⟩)
  | _ => (⟨k + iv g 1, false, true, false⟩, ⟨k, m, false, false⟩)

/-- **Rule 0**: `S12(m) → I(m) I⁷ IV(m) I(m) V⁷ I(m)`. -/
def skeleton (k : ZMod n) (m : Bool) : List (SChord n) :=
  [(lineChords g k m 0).1, (lineChords g k m 0).2, (lineChords g k m 1).1,
    (lineChords g k m 1).2, (lineChords g k m 2).1, (lineChords g k m 2).2]

/-- **The realisations** (32): the surface qualities that write a chord of the rules. -/
def realize (c : SChord n) : List Quality :=
  if c.dim then [.dim7] else
  match c.minor, c.sev with
  | false, false => [.maj, .maj7, .dom7]
  | false, true => [.dom7]
  | true, false => [.min, .min7]
  | true, true => [.min7, .hdim]

/-- The context chord `Y` of rule 6 after two chords on `r`: `D_x`, `St_xm` or `L_xm⁷`. -/
def target6 (r : ZMod n) (y : SChord n) : Bool :=
  !y.dim &&
    ((!y.minor && decide (y.root = r + iv g 1)) || (y.minor && decide (y.root = r + iv g 2)) ||
      (y.minor && y.sev && decide (y.root = r + iv g 5)))

/-- The rules, by name: `r3a m` writes the new dominant minor if `m`; `real q` writes a chord on
the surface with quality `q`. -/
inductive Move
  | r0 | r1 | r2 | r3a (minor : Bool) | r3b | r4 | r5 | r6 | real (q : Quality)
  deriving DecidableEq

/-- The number of letters a rule reads. -/
def Move.arity : Move → ℕ
  | .r3a _ | .r3b | .r4 => 2
  | .r5 | .r6 => 3
  | _ => 1

/-- The chord `w` of rule 3: no affix, root not changed by a substitution (pp. 63, 68–69). -/
def wOk (w : Item n) : Bool := w.c.plain && !w.moved

/-- **The rules** (31) and (32): what a rule makes of a window of letters, if it applies. -/
def fire : Move → List (Form n) → Option (List (Form n))
  | .r0, [.start k m] => some ((skeleton g k m).map fun c => .item ⟨c, 3, false⟩)
  | .r1, [.item a] =>
    if decide (1 ≤ a.lvl) && !a.c.dim then
      some [.item ⟨{ a.c with sev := false }, a.lvl - 1, a.moved⟩, .item ⟨a.c, a.lvl - 1, a.moved⟩]
    else none
  | .r2, [.item a] =>
    if decide (1 ≤ a.lvl) && !a.c.dim then
      some [.item ⟨a.c, a.lvl - 1, a.moved⟩, .item ⟨sd g a.c.root, a.lvl - 1, false⟩]
    else none
  | .r3a mm, [.item w, .item x] =>
    if wOk w && x.c.sev && !x.c.minor && !x.c.dim then
      some [.item ⟨⟨x.c.root + iv g 1, mm, true, false⟩, w.lvl, true⟩, .item x]
    else none
  | .r3b, [.item w, .item x] =>
    if wOk w && x.c.sev && x.c.minor && !x.c.dim then
      some [.item ⟨⟨x.c.root + iv g 1, false, true, false⟩, w.lvl, true⟩, .item x]
    else none
  | .r4, [.item d, .item x] =>
    if decide (d.c = ⟨x.c.root + iv g 1, false, true, false⟩) && !x.c.dim then
      some [.item ⟨⟨x.c.root + iv g (-5), x.c.minor, x.c.sev, false⟩, d.lvl, true⟩, .item x]
    else none
  | .r5, [.item a, .item b, .item c] =>
    if a.c.plain && decide (b.c = a.c) && decide (c.c = a.c) then
      some [.item a, .item ⟨⟨a.c.root + iv g 2, true, false, false⟩, b.lvl, true⟩,
        .item ⟨⟨a.c.root + iv g 4, true, false, false⟩, c.lvl, true⟩]
    else none
  | .r6, [.item a, .item b, .item y] =>
    if !a.c.sev && !a.c.dim && decide (b.c = a.c) && target6 g a.c.root y.c then
      some [.item a, .item ⟨⟨a.c.root + iv g 7, false, true, true⟩, b.lvl, true⟩, .item y]
    else none
  | .real q, [.item a] =>
    if q ∈ realize a.c then some [.surface ⟨a.c.root, q⟩] else none
  | _, _ => none

/-- **One step** of Steedman's grammar: a rule applied to a window of adjacent letters. -/
def Step (u v : List (Form n)) : Prop :=
  ∃ p l r s, ∃ m : Move, fire g m l = some r ∧ u = p ++ l ++ s ∧ v = p ++ r ++ s

/-- **Derivations**: steps one after the other. -/
abbrev Derives : List (Form n) → List (Form n) → Prop := Relation.ReflTransGen (Step g)

/-- **Steedman's twelve-bar blues** in the key of tonic `k`, major or minor (`m`): the surface
chord sequences derived from `S12(m)`. -/
def language (k : ZMod n) (m : Bool) : Language (Chord n) :=
  {w | Derives g [.start k m] (w.map .surface)}

/-- **Every rule is non-contracting**: Steedman's grammar is monotone (type 1). -/
theorem length_le_of_fire {m : Move} {l r : List (Form n)} (h : fire g m l = some r) :
    l.length ≤ r.length := by
  unfold fire at h
  split at h <;> (try split_ifs at h) <;> simp_all <;> subst h <;> simp [skeleton]

/-! ## Steps in context, and checked derivations -/

variable {g}

theorem Step.single {m : Move} {l r : List (Form n)} (h : fire g m l = some r) : Step g l r :=
  ⟨[], l, r, [], m, h, by simp, by simp⟩

theorem Step.append {u v : List (Form n)} (h : Step g u v) (p s : List (Form n)) :
    Step g (p ++ u ++ s) (p ++ v ++ s) := by
  obtain ⟨p', l, r, s', m, hf, rfl, rfl⟩ := h
  exact ⟨p ++ p', l, r, s' ++ s, m, hf, by simp, by simp⟩

theorem Derives.append {u v : List (Form n)} (h : Derives g u v) (p s : List (Form n)) :
    Derives g (p ++ u ++ s) (p ++ v ++ s) := by
  unfold Derives at *
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (hs.append p s)

theorem Derives.concat {a a' b b' : List (Form n)} (h₁ : Derives g a a') (h₂ : Derives g b b') :
    Derives g (a ++ b) (a' ++ b') := by
  have e₁ := h₁.append [] b
  have e₂ := h₂.append a' []
  simp only [List.nil_append, List.append_nil] at e₁ e₂
  exact e₁.trans e₂

variable (g)

/-- Apply a rule at position `i`, if it applies there. -/
def applyAt (i : ℕ) (m : Move) (u : List (Form n)) : Option (List (Form n)) :=
  (fire g m ((u.drop i).take m.arity)).map fun r => u.take i ++ r ++ (u.drop i).drop m.arity

/-- Apply rules one after the other, each at its position. -/
def run : List (ℕ × Move) → List (Form n) → Option (List (Form n))
  | [], u => some u
  | (i, m) :: ms, u => (applyAt g i m u).bind (run ms)

variable {g}

theorem step_of_applyAt {i : ℕ} {m : Move} {u v : List (Form n)} (h : applyAt g i m u = some v) :
    Step g u v := by
  unfold applyAt at h
  cases hf : fire g m ((u.drop i).take m.arity) with
  | none => simp [hf] at h
  | some r =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    refine ⟨u.take i, _, r, (u.drop i).drop m.arity, m, hf, ?_, h.symm⟩
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]

/-- **A checked derivation is a derivation.** -/
theorem derives_of_run : ∀ (ms : List (ℕ × Move)) (u v : List (Form n)),
    run g ms u = some v → Derives g u v
  | [], u, v, h => by
    simp only [run, Option.some.injEq] at h
    subst h
    exact .refl
  | (i, m) :: ms, u, v, h => by
    simp only [run] at h
    cases h' : applyAt g i m u with
    | none => simp [h'] at h
    | some u' =>
      simp only [h', Option.bind_some] at h
      exact .head (step_of_applyAt h') (derives_of_run ms u' v h)

variable (g)

/-- The moves writing the letters `0, 1, …` of a form on the surface with the given qualities. -/
def surf (qs : List Quality) : List (ℕ × Move) := (List.range qs.length).zip (qs.map .real)

/-! ## The basic twelve-bar blues, on every note clock -/

/-- **The basic twelve-bar blues** (his (1), p. 60) in the key of tonic `k`, minor if `m`:
`I I I I⁷ | IV IV I I | V⁷ V⁷ I I`, one chord a bar. In minor, rule 0 gives `I(m) I⁷ IV(m) I(m)
V⁷ I(m)` (his (29), p. 68): bars 3–4 come from `I⁷`, so bar 3 is a major `I` (`Im I I I⁷`…). -/
def basic (k : ZMod n) (m : Bool) : List (Chord n) :=
  let I : Chord n := ⟨k, if m then .min else .maj⟩
  let IV : Chord n := ⟨k + iv g (-1), if m then .min else .maj⟩
  let I3 : Chord n := ⟨k, .maj⟩
  let I7 : Chord n := ⟨k, .dom7⟩
  let V7 : Chord n := ⟨k + iv g 1, .dom7⟩
  [I, I, I3, I7, IV, IV, I, I, V7, V7, I, I]

/-- Membership in a short literal list, by unfolding. -/
local macro "mem" : tactic => `(tactic| first | exact List.mem_cons_self | exact List.mem_cons_of_mem _ List.mem_cons_self | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- Rule 1 on a chord above the beat, then both halves written on the surface. -/
theorem derives_split (a : SChord n) (hd : a.dim = false) {l : ℕ} (hl : 1 ≤ l) (f : Bool)
    {q₁ q₂ : Quality} (h₁ : q₁ ∈ realize { a with sev := false }) (h₂ : q₂ ∈ realize a) :
    Derives g [.item ⟨a, l, f⟩] [.surface ⟨a.root, q₁⟩, .surface ⟨a.root, q₂⟩] := by
  have s₁ : Step g [.item ⟨a, l, f⟩]
      [.item ⟨{ a with sev := false }, l - 1, f⟩, .item ⟨a, l - 1, f⟩] :=
    Step.single (m := .r1) (by simp [fire, hd, hl])
  have s₂ := (Step.single (g := g) (m := .real q₁) (l := [.item ⟨{ a with sev := false }, l - 1, f⟩]) (r := [.surface ⟨a.root, q₁⟩])
    (by simp [fire, h₁])).append [] [.item ⟨a, l - 1, f⟩]
  have s₃ := (Step.single (g := g) (m := .real q₂) (l := [.item ⟨a, l - 1, f⟩]) (r := [.surface ⟨a.root, q₂⟩])
    (by simp [fire, h₂])).append [.surface ⟨a.root, q₁⟩] []
  simp only [List.nil_append, List.append_nil, List.cons_append] at s₂ s₃
  exact .head s₁ (.head s₂ (.single s₃))

/-- **The basic twelve-bar blues is one of Steedman's**, major or minor, in every key, on every
note clock and for every generator: rule 0, then rule 1 on each two-bar chord, then the surface
(the `V` of bar 9, which rule 1 leaves without its seventh, is written `V⁷` by (32)). -/
theorem basic_mem_language (k : ZMod n) (m : Bool) : basic g k m ∈ language g k m := by
  have h₀ : Derives g [.start k m] ((skeleton g k m).map fun c => .item ⟨c, 3, false⟩) :=
    .single (Step.single (m := .r0) rfl)
  refine h₀.trans ?_
  cases m
  · exact ((((((derives_split g _ rfl (by omega) false (q₁ := .maj) (q₂ := .maj) (by mem)
      (by mem)).concat (derives_split g _ rfl (by omega) false (q₁ := .maj) (q₂ := .dom7)
      (by mem) (by mem))).concat (derives_split g _ rfl (by omega) false (q₁ := .maj)
      (q₂ := .maj) (by mem) (by mem))).concat (derives_split g _ rfl (by omega) false
      (q₁ := .maj) (q₂ := .maj) (by mem) (by mem))).concat (derives_split g _ rfl (by omega)
      false (q₁ := .dom7) (q₂ := .dom7) (by mem) (by mem))).concat (derives_split g _ rfl
      (by omega) false (q₁ := .maj) (q₂ := .maj) (by mem) (by mem)))
  · exact ((((((derives_split g _ rfl (by omega) false (q₁ := .min) (q₂ := .min) (by mem)
      (by mem)).concat (derives_split g _ rfl (by omega) false (q₁ := .maj) (q₂ := .dom7)
      (by mem) (by mem))).concat (derives_split g _ rfl (by omega) false (q₁ := .min)
      (q₂ := .min) (by mem) (by mem))).concat (derives_split g _ rfl (by omega) false
      (q₁ := .min) (q₂ := .min) (by mem) (by mem))).concat (derives_split g _ rfl (by omega)
      false (q₁ := .dom7) (q₂ := .dom7) (by mem) (by mem))).concat (derives_split g _ rfl
      (by omega) false (q₁ := .min) (q₂ := .min) (by mem) (by mem)))

/-! ## The context-free core: rules 0, 1, 2 and the realisations -/

/-- The symbols of the core: the start symbol, the three lines of rule 0, and the chords of the
rules with their level in the metric tree. -/
inductive CSym (n : ℕ)
  | start (k : ZMod n) (minor : Bool)
  | line (i : Fin 3) (k : ZMod n) (minor : Bool)
  | chord (c : SChord n) (lvl : Fin 4)
  deriving DecidableEq

/-- Half the time: one level down the metric tree. -/
def half (l : Fin 4) : Fin 4 := ⟨l.val - 1, by omega⟩

/-- **The right sides of the context-free core**: rule 0 through its lines, rules 1 and 2 above
the beat, and the realisations (32). -/
def coreRhs : CSym n → List (List (Symbol (Chord n) (CSym n)))
  | .start k m => [[.nonterminal (.line 0 k m), .nonterminal (.line 1 k m),
      .nonterminal (.line 2 k m)]]
  | .line i k m => [[.nonterminal (.chord (lineChords g k m i).1 3),
      .nonterminal (.chord (lineChords g k m i).2 3)]]
  | .chord c l =>
    (if l.val = 0 ∨ c.dim = true then [] else
      [[.nonterminal (.chord { c with sev := false } (half l)), .nonterminal (.chord c (half l))],
        [.nonterminal (.chord c (half l)), .nonterminal (.chord (sd g c.root) (half l))]]) ++
    (realize c).map fun q => [.terminal ⟨c.root, q⟩]

instance [NeZero n] : Fintype (SChord n) :=
  Fintype.ofEquiv (ZMod n × Bool × Bool × Bool)
    ⟨fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩, fun c => (c.root, c.minor, c.sev, c.dim),
      fun _ => rfl, fun _ => rfl⟩

instance [NeZero n] : Fintype (CSym n) :=
  Fintype.ofEquiv ((ZMod n × Bool) ⊕ (Fin 3 × ZMod n × Bool) ⊕ (SChord n × Fin 4))
    ⟨fun | .inl p => .start p.1 p.2 | .inr (.inl p) => .line p.1 p.2.1 p.2.2
         | .inr (.inr p) => .chord p.1 p.2,
     fun | .start k m => .inl (k, m) | .line i k m => .inr (.inl (i, k, m))
         | .chord c l => .inr (.inr (c, l)),
     fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl,
     fun | .start _ _ => rfl | .line _ _ _ => rfl | .chord _ _ => rfl⟩

/-- **The context-free core** of Steedman's grammar, for blues in the key of tonic `k`. -/
noncomputable def core [NeZero n] (k : ZMod n) (m : Bool) : ContextFreeGrammar (Chord n) :=
  GrammarTree.grammarOf (coreRhs g) (.start k m)

/-- A derivation tree of the core. -/
abbrev PTree (n : ℕ) := GrammarTree.PTree (Chord n) (CSym n)

/-- The letters of the whole system that a symbol of the core stands for. -/
def embedSym : Symbol (Chord n) (CSym n) → List (Form n)
  | .terminal c => [.surface c]
  | .nonterminal (.start k m) => [.start k m]
  | .nonterminal (.line i k m) =>
    [.item ⟨(lineChords g k m i).1, 3, false⟩, .item ⟨(lineChords g k m i).2, 3, false⟩]
  | .nonterminal (.chord c l) => [.item ⟨c, l.val, false⟩]

/-- A sentential form of the core, as letters of the whole system. -/
def embed (w : List (Symbol (Chord n) (CSym n))) : List (Form n) := w.flatMap (embedSym g)

/-- Each rule of the core is a derivation of the whole system (one step, or none for a line). -/
theorem derives_of_mem_coreRhs {X : CSym n} {o : List (Symbol (Chord n) (CSym n))}
    (h : o ∈ coreRhs g X) : Derives g (embedSym g (.nonterminal X)) (embed g o) := by
  cases X with
  | start k m =>
    simp only [coreRhs, List.mem_singleton] at h
    subst h
    exact .single (Step.single (m := .r0) rfl)
  | line i k m =>
    simp only [coreRhs, List.mem_singleton] at h
    subst h
    exact .refl
  | chord c l =>
    simp only [coreRhs, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨q, hq, rfl⟩
    · split_ifs at h with hl
      · simp at h
      · simp only [not_or, Bool.not_eq_true] at hl
        have h1 : decide (1 ≤ l.val) = true := by simp; omega
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · refine .single (Step.single (m := .r1) ?_)
          simp [fire, h1, hl.2, embed, embedSym, half]
        · refine .single (Step.single (m := .r2) ?_)
          simp [fire, h1, hl.2, embed, embedSym, half]
    · refine .single (Step.single (m := .real q) ?_)
      simp [fire, hq, embed, embedSym]

/-- **The context-free core is sound**: every chord sequence it derives is one of Steedman's. -/
theorem core_subset [NeZero n] (k : ZMod n) (m : Bool) : (core g k m).language ≤ language g k m := by
  intro w (hw : w ∈ (core g k m).language)
  rw [ContextFreeGrammar.mem_language_iff] at hw
  have key : ∀ u v : List (Symbol (Chord n) (CSym n)), (core g k m).Produces u v →
      Derives g (embed g u) (embed g v) := by
    intro u v ⟨r, hr, hrw⟩
    have ho := (GrammarTree.mem_rules (coreRhs g) _ r).1 hr
    let X : CSym n := r.input
    let o : List (Symbol (Chord n) (CSym n)) := r.output
    obtain ⟨p, q, rfl, rfl⟩ : ∃ p q : List (Symbol (Chord n) (CSym n)),
        u = p ++ [(Symbol.nonterminal X : Symbol (Chord n) (CSym n))] ++ q ∧ v = p ++ o ++ q :=
      hrw.exists_parts
    have := (derives_of_mem_coreRhs g ho).append (embed g p) (embed g q)
    simp only [embed, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc] at this ⊢
    exact this
  have gen : ∀ v : List (Symbol (Chord n) (CSym n)), (core g k m).Derives [.nonterminal (.start k m)] v →
      Derives g (embed g [.nonterminal (.start k m)]) (embed g v) := by
    intro v hv
    induction hv with
    | refl => exact .refl
    | tail _ hp ih => exact ih.trans (key _ _ hp)
  have hw' : ∀ w : List (Chord n), embed g (w.map .terminal) = w.map .surface := by
    intro w
    induction w with
    | nil => rfl
    | cons a w ih => simp only [embed, List.map_cons, List.flatMap_cons] at ih ⊢; rw [ih]; rfl
  have := gen (w.map (Symbol.terminal (N := CSym n))) hw
  rw [hw'] at this
  exact this

/-- The chords of a valid core tree topped by `S12(m)` are a sequence of the core. -/
theorem mem_core [NeZero n] (k : ZMod n) (m : Bool) (t : PTree n)
    (ht : t.sym = .nonterminal (.start k m)) (hv : t.valid (coreRhs g)) :
    t.yield ∈ (core g k m).language :=
  GrammarTree.PTree.mem_language (coreRhs g) _ t ht hv

theorem lineChords_zero (k : ZMod n) (m : Bool) :
    lineChords g k m 0 = (⟨k, m, false, false⟩, ⟨k, false, true, false⟩) := rfl
theorem lineChords_one (k : ZMod n) (m : Bool) :
    lineChords g k m 1 = (⟨k + iv g (-1), m, false, false⟩, ⟨k, m, false, false⟩) := rfl
theorem lineChords_two (k : ZMod n) (m : Bool) :
    lineChords g k m 2 = (⟨k + iv g 1, false, true, false⟩, ⟨k, m, false, false⟩) := rfl

/-- The basic twelve-bar blues as a tree of the core: rule 0 over its lines, rule 1 on each
two-bar chord. -/
def basicTree (k : ZMod n) (m : Bool) : PTree n :=
  let L := lineChords g k m
  let q : Quality := if m then .min else .maj
  let s (a : SChord n) (q₁ q₂ : Quality) : PTree n :=
    .node (.chord a 3) [.node (.chord { a with sev := false } 2) [.term ⟨a.root, q₁⟩],
      .node (.chord a 2) [.term ⟨a.root, q₂⟩]]
  .node (.start k m)
    [.node (.line 0 k m) [s (L 0).1 q q, s (L 0).2 .maj .dom7],
     .node (.line 1 k m) [s (L 1).1 q q, s (L 1).2 q q],
     .node (.line 2 k m) [s (L 2).1 .dom7 .dom7, s (L 2).2 q q]]

/-- **The basic twelve-bar blues is a sequence of the context-free core**, major or minor, in
every key, on every finite note clock and for every generator. -/
theorem basic_mem_core [NeZero n] (k : ZMod n) (m : Bool) : basic g k m ∈ (core g k m).language := by
  have hv : (basicTree g k m).valid (coreRhs g) = true := by
    cases m <;> simp [basicTree, GrammarTree.PTree.valid, GrammarTree.PTree.validAll, coreRhs,
      lineChords_zero, lineChords_one, lineChords_two, realize, half, GrammarTree.PTree.sym]
  have hy : (basicTree g k m).yield = basic g k m := by cases m <;> rfl
  rw [← hy]
  exact mem_core g k m _ rfl hv

/-! ## The parser and the recogniser on the core -/

/-- All the chords of the rules on a clock of `n` notes. -/
def allSChords (n : ℕ) : List (SChord n) :=
  (List.range n).flatMap fun (i : ℕ) => [false, true].flatMap fun a => [false, true].flatMap fun b =>
    [false, true].map fun c => ⟨(i : ZMod n), a, b, c⟩

/-- All the symbols of the core. -/
def syms (n : ℕ) : List (CSym n) :=
  ((List.range n).flatMap fun (i : ℕ) => [false, true].map (CSym.start (i : ZMod n))) ++
  ((List.finRange 3).flatMap fun j => (List.range n).flatMap fun (i : ℕ) =>
    [false, true].map (CSym.line j (i : ZMod n))) ++
  ((allSChords n).flatMap fun c => (List.finRange 4).map (CSym.chord c))

/-- A number for each symbol of the core, below `40 n`. -/
def code : CSym n → ℕ
  | .start k m => k.val * 2 + m.toNat
  | .line i k m => 2 * n + (i.val * n + k.val) * 2 + m.toNat
  | .chord c l => 8 * n + ((c.root.val * 8 + c.minor.toNat * 4 + c.sev.toNat * 2 + c.dim.toNat) * 4
      + l.val)

/-- The parser's tables for the core (`GrammarTree.parse`, `GrammarTree.best`). -/
def index : GrammarTree.Index (Chord n) (CSym n) := .build (coreRhs g) (syms n) code (40 * n)

theorem mem_syms [NeZero n] (X : CSym n) : X ∈ syms n := by
  have hr : ∀ r : ZMod n, ∃ i < n, (i : ZMod n) = r :=
    fun r => ⟨r.val, ZMod.val_lt r, ZMod.natCast_zmod_val r⟩
  have hb : ∀ b : Bool, b ∈ [false, true] := fun b => by cases b <;> simp
  cases X with
  | start k m =>
    obtain ⟨i, hi, rfl⟩ := hr k
    exact List.mem_append.2 (.inl (List.mem_append.2 (.inl
      (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨m, hb m, rfl⟩⟩))))
  | line j k m =>
    obtain ⟨i, hi, rfl⟩ := hr k
    exact List.mem_append.2 (.inl (List.mem_append.2 (.inr (List.mem_flatMap.2
      ⟨j, List.mem_finRange j, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
        List.mem_map.2 ⟨m, hb m, rfl⟩⟩⟩))))
  | chord c l =>
    obtain ⟨r, a, b, d⟩ := c
    obtain ⟨i, hi, rfl⟩ := hr r
    refine List.mem_append.2 (.inr (List.mem_flatMap.2 ⟨⟨(i : ZMod n), a, b, d⟩, ?_,
      List.mem_map.2 ⟨l, List.mem_finRange l, rfl⟩⟩))
    exact List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_flatMap.2 ⟨a, hb a,
      List.mem_flatMap.2 ⟨b, hb b, List.mem_map.2 ⟨d, hb d, rfl⟩⟩⟩⟩

theorem nil_notMem_coreRhs (X : CSym n) : [] ∉ coreRhs g X := by
  cases X with
  | chord c l => simp only [coreRhs]; split_ifs <;> simp
  | _ => simp [coreRhs]

/-- **The core is decided**: the recogniser of `GrammarCNF.lean` accepts a chord sequence exactly
when the context-free core derives it from `S12(m)` in the key of tonic `k`. -/
theorem recognise_iff [NeZero n] (k : ZMod n) (m : Bool) (w : List (Chord n)) :
    GrammarTree.recognise (coreRhs g) (syms n) (.start k m) w = true ↔ w ∈ (core g k m).language :=
  GrammarTree.recognise_iff mem_syms (nil_notMem_coreRhs g) _ w

/-! ## Steedman's derivations, checked

Each example is a list of rules with the place where each applies, then the surface; the chords
are written on the chain of fifths from the tonic (`I` 0, `II` 2, `III` 4, `IV` -1, `V` 1, `VI` 3,
`VII` 5, `♭II` -5, `♭III` -3, `♭VI` -4, `♭VII` -2, `♯IV` 6), in the key of tonic `0`. -/

namespace Examples

section
variable {n : ℕ} (g : ZMod n)

/-- The chord with root `p` fifths up. -/
def ch (p : ℤ) (q : Quality) : Chord n := ⟨iv g p, q⟩

/-- A derivation: the rules with their places, and the chords it ends on. -/
structure Ex where
  moves : List (ℕ × Move)
  word : List (ℤ × Quality)

/-- The chords of an example. -/
def Ex.chords (e : Ex) : List (Chord n) := e.word.map fun (p, q) => ch g p q

/-- The derivation runs and ends on the chords, written on the surface. -/
def Ex.check (e : Ex) : Bool :=
  run g (e.moves ++ surf (e.word.map Prod.snd)) [.start (iv g 0) false] ==
    some ((e.chords g).map .surface)

/-- A checked example is a blues of Steedman's grammar. -/
theorem Ex.mem (e : Ex) (h : e.check g = true) : e.chords g ∈ language g (iv g 0) false :=
  derives_of_run _ _ _ (by simpa [Ex.check] using h)

end

open Progression.Quality

/-- Rule 0, then rule 2 on the first two bars and rule 1 on the other two-bar chords. -/
def B : List (ℕ × Move) := [(0, .r0), (5, .r1), (4, .r1), (3, .r1), (2, .r1), (1, .r1), (0, .r2)]

/-- His (1), p. 60: `I I I I⁷ | IV IV I I | V⁷ V⁷ I I`. -/
def ex1 : Ex := ⟨B.dropLast ++ [(0, .r1)],
  [(0, maj), (0, maj), (0, maj), (0, dom7), (-1, maj), (-1, maj), (0, maj), (0, maj), (1, dom7),
    (1, dom7), (0, maj), (0, maj)]⟩

/-- His (2), p. 60: bar 2 becomes the subdominant (rule 2). -/
def ex2 : Ex := ⟨B,
  [(0, maj), (-1, maj), (0, maj), (0, dom7), (-1, maj), (-1, maj), (0, maj), (0, maj), (1, dom7),
    (1, dom7), (0, maj), (0, maj)]⟩

/-- His (8), p. 63: rule 3 puts `II⁷` before the `V⁷` of bar 10. -/
def ex8 : Ex := ⟨B ++ [(8, .r3a false)],
  [(0, maj), (-1, maj), (0, maj), (0, dom7), (-1, maj), (-1, maj), (0, maj), (0, maj), (2, dom7),
    (1, dom7), (0, maj), (0, maj)]⟩

/-- His (12), p. 64: rule 3 again, `VI⁷` in bar 8. -/
def ex12 : Ex := ⟨ex8.moves ++ [(7, .r3a false)],
  [(0, maj), (-1, maj), (0, maj), (0, dom7), (-1, maj), (-1, maj), (0, maj), (3, dom7), (2, dom7),
    (1, dom7), (0, maj), (0, maj)]⟩

/-- His (13), p. 64: `III⁷` in bar 7. -/
def ex13 : Ex := ⟨ex12.moves ++ [(6, .r3a false)],
  [(0, maj), (-1, maj), (0, maj), (0, dom7), (-1, maj), (-1, maj), (4, dom7), (3, dom7), (2, dom7),
    (1, dom7), (0, maj), (0, maj)]⟩

/-- His (14), p. 64: `VII⁷` in bar 6. -/
def ex14 : Ex := ⟨ex13.moves ++ [(5, .r3a false)],
  [(0, maj), (-1, maj), (0, maj), (0, dom7), (-1, maj), (5, dom7), (4, dom7), (3, dom7), (2, dom7),
    (1, dom7), (0, maj), (0, maj)]⟩

/-- His (15), p. 64: `♯IV⁷` in bar 5, a chain of six dominants. -/
def ex15 : Ex := ⟨ex14.moves ++ [(4, .r3a false)],
  [(0, maj), (-1, maj), (0, maj), (0, dom7), (6, dom7), (5, dom7), (4, dom7), (3, dom7), (2, dom7),
    (1, dom7), (0, maj), (0, maj)]⟩

/-- His (17), p. 65: bar 4 split and prepared (`V⁷ I⁷`), the chain of (13), and rule 4 turning the
`VI⁷` of bar 8 into `♭III⁷`. -/
def ex17 : Ex := ⟨B ++ [(3, .r1), (3, .r3a false), (9, .r3a false), (8, .r3a false),
    (7, .r3a false), (8, .r4)],
  [(0, maj), (-1, maj), (0, maj), (1, dom7), (0, dom7), (-1, maj), (-1, maj), (4, dom7), (-3, dom7),
    (2, dom7), (1, dom7), (0, maj), (0, maj)]⟩

/-- His (18), p. 65: rule 4 on the final cadence, `♭II` for `V⁷` (written `♭II⁷` by (32)). -/
def ex18 : Ex := ⟨ex17.moves ++ [(10, .r4)],
  [(0, maj), (-1, maj), (0, maj), (1, dom7), (0, dom7), (-1, maj), (-1, maj), (4, dom7), (-3, dom7),
    (2, dom7), (-5, dom7), (0, maj), (0, maj)]⟩

/-- His (19), p. 65: rule 2 on the `♭III⁷` of (17), `♭III⁷ ♭VI⁷` in bar 8. -/
def ex19 : Ex := ⟨ex17.moves ++ [(8, .r2)],
  [(0, maj), (-1, maj), (0, maj), (1, dom7), (0, dom7), (-1, maj), (-1, maj), (4, dom7), (-3, dom7),
    (-4, dom7), (2, dom7), (1, dom7), (0, maj), (0, maj)]⟩

/-- His (24), p. 66, completed as (12): rule 5 on three `IV`s, `IV Vm VIm`. -/
def ex24 : Ex := ⟨B ++ [(3, .r1), (3, .r3a false), (6, .r1), (5, .r1), (6, .r5), (11, .r3a false),
    (10, .r3a false)],
  [(0, maj), (-1, maj), (0, maj), (1, dom7), (0, dom7), (-1, maj), (-1, maj), (1, min), (3, min),
    (0, maj), (3, dom7), (2, dom7), (1, dom7), (0, maj), (0, maj)]⟩

/-- Coker's blues (b) of his Fig. 1, p. 54: rule 3 with a minor dominant (`Vm⁷ I⁷`, `IIm⁷ V⁷`),
rule 3b (`VI⁷` before `IIm⁷`) and rule 6 (`IV ♯IV°⁷ I`). -/
def figB : Ex := ⟨B ++ [(3, .r1), (3, .r3a true), (5, .r6), (9, .r3a true), (8, .r3b)],
  [(0, maj7), (-1, dom7), (0, maj7), (1, min7), (0, dom7), (-1, dom7), (6, dim7), (0, maj7),
    (3, dom7), (2, min7), (1, dom7), (0, maj7), (0, maj7)]⟩

/-- All the examples. -/
def all : List Ex := [ex1, ex2, ex8, ex12, ex13, ex14, ex15, ex17, ex18, ex19, ex24, figB]

/-- All the derivations check. -/
def allCheck {n : ℕ} (g : ZMod n) : Bool := all.all (·.check g)

/-- Steedman's derivations are derivations of the grammar on 12 notes, and, written on the chain
of fifths, on 19 and 31. -/
theorem allCheck_twelve : allCheck (7 : ZMod 12) = true := by decide +kernel
theorem allCheck_nineteen : allCheck (11 : ZMod 19) = true := by decide +kernel
theorem allCheck_thirtyOne : allCheck (18 : ZMod 31) = true := by decide +kernel

/-- His (15), on 12 notes, is a blues of the grammar. -/
example : ex15.chords (7 : ZMod 12) ∈ language (7 : ZMod 12) (iv 7 0) false :=
  ex15.mem _ (by decide +kernel)

/-! The context-free core: his (1) and (2) as trees. -/

section
variable {n : ℕ} (g : ZMod n)
open GrammarTree.PTree

/-- Rule 1 on a two-bar chord, both bars written with the given qualities. -/
def split1 (a : SChord n) (q₁ q₂ : Quality) : PTree n :=
  binary (.chord a 3) (leaf (.chord { a with sev := false } 2) ⟨a.root, q₁⟩)
    (leaf (.chord a 2) ⟨a.root, q₂⟩)

/-- Rule 2 on a two-bar chord. -/
def split2 (a : SChord n) (q₁ q₂ : Quality) : PTree n :=
  binary (.chord a 3) (leaf (.chord a 2) ⟨a.root, q₁⟩)
    (leaf (.chord (sd g a.root) 2) ⟨a.root + iv g (-1), q₂⟩)

/-- His (1) as a tree of the core. -/
def tree1 (k : ZMod n) : PTree n :=
  let L := lineChords g k false
  ternary (.start k false)
    (binary (.line 0 k false) (split1 (L 0).1 .maj .maj) (split1 (L 0).2 .maj .dom7))
    (binary (.line 1 k false) (split1 (L 1).1 .maj .maj) (split1 (L 1).2 .maj .maj))
    (binary (.line 2 k false) (split1 (L 2).1 .dom7 .dom7) (split1 (L 2).2 .maj .maj))

/-- His (2) as a tree of the core. -/
def tree2 (k : ZMod n) : PTree n :=
  let L := lineChords g k false
  ternary (.start k false)
    (binary (.line 0 k false) (split2 g (L 0).1 .maj .maj) (split1 (L 0).2 .maj .dom7))
    (binary (.line 1 k false) (split1 (L 1).1 .maj .maj) (split1 (L 1).2 .maj .maj))
    (binary (.line 2 k false) (split1 (L 2).1 .dom7 .dom7) (split1 (L 2).2 .maj .maj))

/-- Both trees are valid, and their chords are those of (1) and (2). -/
def coreCheck : Bool :=
  (tree1 g (iv g 0)).valid (coreRhs g) && (tree2 g (iv g 0)).valid (coreRhs g) &&
    (tree1 g (iv g 0)).yield == ex1.chords g && (tree2 g (iv g 0)).yield == ex2.chords g

end

theorem coreCheck_twelve : coreCheck (7 : ZMod 12) = true := by decide +kernel
theorem coreCheck_nineteen : coreCheck (11 : ZMod 19) = true := by decide +kernel
theorem coreCheck_thirtyOne : coreCheck (18 : ZMod 31) = true := by decide +kernel

end Examples

end Steedman1984
