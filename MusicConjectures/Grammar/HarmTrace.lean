module

public import MusicConjectures.Harmony.ProgressionClock
public import MusicConjectures.Grammar.GrammarTree
public import MusicConjectures.Grammar.GrammarParse
public import MusicConjectures.Grammar.GrammarCNF
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

/-!
# HarmTrace's model of tonal harmony, as a context-free grammar

**In music.** HarmTrace (de Haas, Magalhães, Wiering and Veltkamp, 2011) reads a chord sequence,
given its key, as a row of *functional categories*: tonic, dominant, and dominant prepared by a
subdominant. Each category is written as a scale degree (the tonic as `I`, the dominant as `V⁷`,
the subdominant as `IV` or `IIm`, and a few others), and a scale degree may be prepared by its own
dominant or by the minor chord a fifth above (the `ii–V` of jazz), extended along a chain of
diatonic fifths, replaced by its tritone substitute, or written as a diminished seventh. A whole
category may be borrowed from the parallel key. Unlike Rohrmeier's grammars, there is no
modulation and no phrase level: the categories follow each other freely.

HarmTrace writes its model as Haskell datatypes, parametrised by types; the report prints the
model as 25 *specifications* in a grammar-like syntax. Here those specifications are a Mathlib
context-free grammar on every note clock, in the frame of `GrammarTree` (right sides, `PTree`,
`grammarOf`), major and minor.

## The specifications (tech report UU-CS-2011-023, §3.1, pp. 7–10)

The symbols carry the mode `m` of the key (major or minor); a scale degree also carries its root
on the note clock and its *chord class*: major, minor (`m`, any minor or diminished triad),
dominant seventh (`7`), diminished seventh (`0`).

* (1) `Piece → Func⁺`, written `Piece → Func | Func Piece`; (2) `Func → Ton | Dom`;
  (3) `Dom → Sub Dom`.
* (4) `Ton → I | I IV I | IIIm` in major; (5) `Ton → Im | Im IVm Im | ♭III` in minor.
* (6) `Dom → V⁷ | V`; (7) `Dom → VIIm | VII⁰` in major; (8) `Dom → ♭VII` in minor.
* (9) `Sub → IIm`; (10) `Sub → IV | IIIm IV` in major; (11) `Sub → IVm | ♭III IV` in minor (the
  last `IV` is printed without the minor mark, and is kept so).
* (12)–(15) a scale degree is written as a chord on its root whose quality fits its class
  (`Cls.admits`); chords of the same degree and class in a row are one degree (p. 8).
* (16) `X → V/X⁷ X`, every class; (17) `X⁷ → V/Xm X⁷`; (18) `Xm → V/Xm Xm` in major;
  (19) `X → V/X X` (major class) in minor: the secondary dominant, the `ii` of a dominant, and the
  chains of fifths (`V/X` is the root a fifth up).
* (20) `X⁷ → ♭V/X⁷`, the tritone substitution; (21) `X⁰ → ♭III/X⁰`, a diminished seventh moved
  by a minor third; (22) `X⁷ → ♭II/X⁰`, a dominant seventh written as the diminished seventh a half
  step above its root.
* (23) `Func` of major → `Func` of minor, (24) and back: borrowing from the parallel key;
  (25) `Sub → ♭II` in minor, the Neapolitan.

## Left out

* The bound on how often Specs. 16–20 may be applied in a row (p. 9, and p. 10: values 5 to 7):
  the grammar here allows any number, so its language is the union over all bounds.
* The preferences that keep the number of analyses small: Specs. 16–17 only where Specs. 4–11 do
  not apply, the order of the specifications (pp. 6, 9). They choose among trees, which a grammar
  does not do; `GrammarWeight` and `GrammarViterbi` rank trees by cost instead.
* The exception of the minor chain of fifths (footnote 3, p. 9: `♭VI` before `IIm`), and the
  "minor implementation details" the report leaves to the code (p. 10).
* The parser's error correction (p. 10), which deletes and inserts chords.
* Chord qualities outside our list (`m6`, `9`, `13`, altered dominants); the examples write them
  with the nearest quality of `Progression.Quality` (`Cm6` as minor, `G7♯5♯9` as `G7`).

The figures of the report and of the ISMIR paper write the chain of diatonic fifths `V_d/X`, where
the printed Spec. 18 writes `V/X`; on the chords of the figures (`VIIm IIIm VIm IIm`) the two
agree. In the report's text example `I IV VIIm …` (p. 9), the step `IV VIIm` is a diminished fifth,
which the printed specification does not cover.

## Results

* `grammar g k m` is a `ContextFreeGrammar` with finitely many rules on a clock of `n ≠ 0` notes
  (`isContextFree`); `index` wires the chart parser to it, `recognise_iff` the recogniser.
* `Examples`: the trees of the report's Figs. 1 and 2 and of the ISMIR paper's Fig. 2 are valid
  derivation trees, on 12, 19 and 31 notes; the chords of the ISMIR Fig. 2 are a piece of the
  grammar in C minor on 12 notes (`fig2_mem`).

## Sources

* W. B. de Haas, J. P. Magalhães, F. Wiering, R. C. Veltkamp, "HarmTrace: improving harmonic
  similarity estimation using functional harmony analysis", ISMIR 2011, 67–72: §3.1, Specs. 1–17
  pp. 68–70 (a condensed set), Fig. 2 p. 69.
* W. B. de Haas, J. P. Magalhães, F. Wiering, R. C. Veltkamp, "HarmTrace: automatic functional
  harmonic analysis", technical report UU-CS-2011-023, Utrecht University (2011): §3.1, Specs.
  1–25, pp. 7–10; Fig. 1 p. 2, Fig. 2 p. 6. The same model, with minor differences, in *Computer
  Music Journal* 37(4) (2013), "Automatic functional harmonic analysis".
* J. P. Magalhães, W. B. de Haas, "Functional modelling of musical harmony: an experience
  report", ICFP 2011: the Haskell encoding (GADTs, bounded recursion).
* The grammar on every note clock and the proofs are ours.
-/

@[expose] public section

namespace HarmTrace

open Progression (Quality)
open ProgressionClock (iv Chord)

variable {n : ℕ}

/-- The chord classes of HarmTrace: major, minor (`m`), dominant seventh (`7`), diminished
seventh (`0`). -/
inductive Cls | maj | min | dom | dim
  deriving DecidableEq, Repr

/-- The surface qualities of each class (p. 7): a major triad with additions that keep it major,
a minor or diminished triad, a dominant seventh, the diminished seventh. -/
def Cls.admits : Cls → Quality → Bool
  | .maj, .maj | .maj, .six | .maj, .maj7 | .maj, .add9 => true
  | .min, .min | .min, .min7 | .min, .hdim | .min, .dim => true
  | .dom, .dom7 => true
  | .dim, .dim7 => true
  | _, _ => false

/-- The functional categories. -/
inductive Cat | piece | func | ton | dom | sub
  deriving DecidableEq, Repr

/-- **The symbols**: a category in the key of tonic `k`, major or minor; a scale degree, by its
mode, its root and its class; a run of repeated chords of a degree. -/
inductive Sym (n : ℕ)
  | cat (C : Cat) (k : ZMod n) (minor : Bool)
  | deg (minor : Bool) (r : ZMod n) (c : Cls)
  | rep (r : ZMod n) (c : Cls)
  deriving DecidableEq

variable (g : ZMod n)

/-- The degree of the key of tonic `k` that lies `p` fifths up, with its class. -/
def D (k : ZMod n) (m : Bool) (p : ℤ) (c : Cls) : Symbol (Chord n) (Sym n) :=
  .nonterminal (.deg m (k + iv g p) c)

/-- A category. -/
def C (X : Cat) (k : ZMod n) (m : Bool) : Symbol (Chord n) (Sym n) := .nonterminal (.cat X k m)

/-- All the qualities. -/
def allQualities : List Quality :=
  [.maj, .min, .dom7, .min7, .maj7, .dim, .hdim, .dim7, .sus4, .sus2, .six, .add9, .dom7sus4]

/-- **The right sides**, Specs. 1–25. -/
def rhs : Sym n → List (List (Symbol (Chord n) (Sym n)))
  -- (1)
  | .cat .piece k m => [[C .func k m], [C .func k m, C .piece k m]]
  -- (2), (23), (24)
  | .cat .func k m => [[C .ton k m], [C .dom k m], [C .func k !m]]
  -- (4), (5)
  | .cat .ton k m =>
    if m then [[D g k m 0 .min], [D g k m 0 .min, D g k m (-1) .min, D g k m 0 .min],
      [D g k m (-3) .maj]]
    else [[D g k m 0 .maj], [D g k m 0 .maj, D g k m (-1) .maj, D g k m 0 .maj],
      [D g k m 4 .min]]
  -- (3), (6), (7), (8)
  | .cat .dom k m =>
    [[C .sub k m, C .dom k m], [D g k m 1 .dom], [D g k m 1 .maj]] ++
    (if m then [[D g k m (-2) .maj]] else [[D g k m 5 .min], [D g k m 5 .dim]])
  -- (9), (10), (11), (25)
  | .cat .sub k m =>
    [[D g k m 2 .min]] ++
    (if m then [[D g k m (-1) .min], [D g k m (-3) .maj, D g k m (-1) .maj], [D g k m (-5) .maj]]
      else [[D g k m (-1) .maj], [D g k m 4 .min, D g k m (-1) .maj]])
  | .deg m r c =>
    let X : Symbol (Chord n) (Sym n) := .nonterminal (.deg m r c)
    let up (p : ℤ) (c' : Cls) : Symbol (Chord n) (Sym n) := .nonterminal (.deg m (r + iv g p) c')
    -- (16) secondary dominant
    [[up 1 .dom, X]] ++
    -- (17) the minor chord a fifth up before a dominant; (20) tritone; (22) diminished
    (if c = .dom then [[up 1 .min, X], [up (-6) .dom], [up (-5) .dim]] else []) ++
    -- (18), (19) chains of fifths
    (if (!m && c = .min) || (m && c = .maj) then [[up 1 c, X]] else []) ++
    -- (21) a diminished seventh a minor third up
    (if c = .dim then [[up (-3) .dim]] else []) ++
    -- (12)–(15) the surface, a run of chords of the degree
    (allQualities.filter c.admits).flatMap fun q =>
      [[.terminal ⟨r, q⟩], [.terminal ⟨r, q⟩, .nonterminal (.rep r c)]]
  | .rep r c =>
    (allQualities.filter c.admits).flatMap fun q =>
      [[.terminal ⟨r, q⟩], [.terminal ⟨r, q⟩, .nonterminal (.rep r c)]]

/-! ## Finitely many rules on a finite note clock -/

instance : Fintype Cls := ⟨⟨{.maj, .min, .dom, .dim}, by decide⟩, fun c => by cases c <;> decide⟩

instance : Fintype Cat :=
  ⟨⟨{.piece, .func, .ton, .dom, .sub}, by decide⟩, fun c => by cases c <;> decide⟩

instance [NeZero n] : Fintype (Sym n) :=
  Fintype.ofEquiv ((Cat × ZMod n × Bool) ⊕ (Bool × ZMod n × Cls) ⊕ (ZMod n × Cls))
    ⟨fun | .inl p => .cat p.1 p.2.1 p.2.2 | .inr (.inl p) => .deg p.1 p.2.1 p.2.2
         | .inr (.inr p) => .rep p.1 p.2,
     fun | .cat X k m => .inl (X, k, m) | .deg m r c => .inr (.inl (m, r, c))
         | .rep r c => .inr (.inr (r, c)),
     fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl,
     fun | .cat _ _ _ => rfl | .deg _ _ _ => rfl | .rep _ _ => rfl⟩

/-- **HarmTrace's grammar** on a note clock of `n ≠ 0` notes with generator `g`, for pieces in
the key of tonic `k`, minor if `m`. -/
noncomputable def grammar [NeZero n] (k : ZMod n) (m : Bool) : ContextFreeGrammar (Chord n) :=
  GrammarTree.grammarOf (rhs g) (.cat .piece k m)

/-- The pieces of HarmTrace's grammar in a key form a context-free language. -/
theorem isContextFree [NeZero n] (k : ZMod n) (m : Bool) : (grammar g k m).language.IsContextFree :=
  ⟨grammar g k m, rfl⟩

/-- A derivation tree of HarmTrace's grammar. -/
abbrev PTree (n : ℕ) := GrammarTree.PTree (Chord n) (Sym n)

/-- The chords of a valid tree topped by a piece are a piece of the language. -/
theorem mem_language [NeZero n] (k : ZMod n) (m : Bool) (t : PTree n)
    (ht : t.sym = .nonterminal (.cat .piece k m)) (hv : t.valid (rhs g)) :
    t.yield ∈ (grammar g k m).language :=
  GrammarTree.PTree.mem_language (rhs g) _ t ht hv

/-! ## The parser and the recogniser -/

def allCats : List Cat := [.piece, .func, .ton, .dom, .sub]
def allCls : List Cls := [.maj, .min, .dom, .dim]
def catIdx : Cat → ℕ | .piece => 0 | .func => 1 | .ton => 2 | .dom => 3 | .sub => 4
def clsIdx : Cls → ℕ | .maj => 0 | .min => 1 | .dom => 2 | .dim => 3

/-- All the symbols on a clock of `n` notes. -/
def syms (n : ℕ) : List (Sym n) :=
  (allCats.flatMap fun X => (List.range n).flatMap fun (i : ℕ) =>
    [false, true].map (Sym.cat X (i : ZMod n))) ++
  ([false, true].flatMap fun m => (List.range n).flatMap fun (i : ℕ) =>
    allCls.map (Sym.deg m (i : ZMod n))) ++
  ((List.range n).flatMap fun (i : ℕ) => allCls.map (Sym.rep (i : ZMod n)))

/-- A number for each symbol, below `22 n`. -/
def code : Sym n → ℕ
  | .cat X k m => (catIdx X * n + k.val) * 2 + m.toNat
  | .deg m r c => 10 * n + (m.toNat * n + r.val) * 4 + clsIdx c
  | .rep r c => 18 * n + r.val * 4 + clsIdx c

/-- The parser's tables (`GrammarTree.parse`, `GrammarTree.best`). -/
def index : GrammarTree.Index (Chord n) (Sym n) := .build (rhs g) (syms n) code (22 * n)

theorem mem_syms [NeZero n] (X : Sym n) : X ∈ syms n := by
  have hr : ∀ r : ZMod n, ∃ i < n, (i : ZMod n) = r :=
    fun r => ⟨r.val, ZMod.val_lt r, ZMod.natCast_zmod_val r⟩
  have hb : ∀ b : Bool, b ∈ [false, true] := fun b => by cases b <;> simp
  have hc : ∀ c : Cls, c ∈ allCls := fun c => by cases c <;> simp [allCls]
  cases X with
  | cat X k m =>
    obtain ⟨i, hi, rfl⟩ := hr k
    exact List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_flatMap.2
      ⟨X, by cases X <;> simp [allCats], List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
        List.mem_map.2 ⟨m, hb m, rfl⟩⟩⟩))))
  | deg m r c =>
    obtain ⟨i, hi, rfl⟩ := hr r
    exact List.mem_append.2 (.inl (List.mem_append.2 (.inr (List.mem_flatMap.2
      ⟨m, hb m, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨c, hc c, rfl⟩⟩⟩))))
  | rep r c =>
    obtain ⟨i, hi, rfl⟩ := hr r
    exact List.mem_append.2 (.inr (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
      List.mem_map.2 ⟨c, hc c, rfl⟩⟩))

theorem nil_notMem_rhs (X : Sym n) : [] ∉ rhs g X := by
  cases X with
  | cat X k m => cases X <;> cases m <;> simp [rhs]
  | deg m r c => simp only [rhs]; cases c <;> cases m <;> simp [allQualities, Cls.admits]
  | rep r c => simp only [rhs]; cases c <;> simp [allQualities, Cls.admits]

/-- **HarmTrace's language is decided**: the recogniser accepts a chord sequence exactly when the
grammar derives it as a piece in the key of tonic `k`. -/
theorem recognise_iff [NeZero n] (k : ZMod n) (m : Bool) (w : List (Chord n)) :
    GrammarTree.recognise (rhs g) (syms n) (.cat .piece k m) w = true ↔
      w ∈ (grammar g k m).language :=
  GrammarTree.recognise_iff mem_syms (nil_notMem_rhs g) _ w

/-! ## The papers' trees, on the chain of fifths from C (`0`) -/

namespace Examples

open GrammarTree.PTree

section
variable {n : ℕ} (g : ZMod n)

/-- The chord with root `p` fifths up. -/
def ch (p : ℤ) (q : Quality) : Chord n := ⟨iv g p, q⟩

/-- A category over one subtree. -/
abbrev up (X : Sym n) (t : PTree n) : PTree n := unary X t

/-- A scale degree `p` fifths up written as one chord. -/
def dg (m : Bool) (p : ℤ) (c : Cls) (q : Quality) : PTree n := leaf (.deg m (iv g p) c) (ch g p q)

/-- A piece as a row of categories. -/
def piece (k : ZMod n) (m : Bool) : List (PTree n) → PTree n
  | [] => .term ⟨0, .maj⟩
  | [t] => up (.cat .piece k m) t
  | t :: ts => binary (.cat .piece k m) t (piece k m ts)

/-- A tonic, dominant or dominant-with-subdominant category. -/
abbrev F (k : ZMod n) (m : Bool) (t : PTree n) : PTree n := up (.cat .func k m) t

/-- Report, Fig. 1, p. 2: `C F D⁷ G⁷ C` in C major: tonic, then the dominant `G⁷` prepared by
its own dominant `D⁷` (Spec. 16) and by the subdominant `F`, then the tonic. -/
def report1 : PTree n :=
  let k := iv g 0
  piece k false
    [F k false (up (.cat .ton k false) (dg g false 0 .maj .maj)),
     F k false (binary (.cat .dom k false)
       (up (.cat .sub k false) (dg g false (-1) .maj .maj))
       (up (.cat .dom k false)
         (binary (.deg false (iv g 1) .dom) (dg g false 2 .dom .dom7) (dg g false 1 .dom .dom7)))),
     F k false (up (.cat .ton k false) (dg g false 0 .maj .maj))]

/-- Report, Fig. 2, p. 6: `C F Bø Em Am Dm G⁷ C` in C major; the `IIm` of the subdominant is
reached by a chain of fifths (Spec. 18) from `VIIm`. -/
def report2 : PTree n :=
  let k := iv g 0
  let chain : PTree n :=
    binary (.deg false (iv g 2) .min)
      (binary (.deg false (iv g 3) .min)
        (binary (.deg false (iv g 4) .min) (dg g false 5 .min .hdim) (dg g false 4 .min .min))
        (dg g false 3 .min .min))
      (dg g false 2 .min .min)
  piece k false
    [F k false (up (.cat .ton k false) (dg g false 0 .maj .maj)),
     F k false (binary (.cat .dom k false)
       (up (.cat .sub k false) (dg g false (-1) .maj .maj))
       (binary (.cat .dom k false) (up (.cat .sub k false) chain)
         (up (.cat .dom k false) (dg g false 1 .dom .dom7)))),
     F k false (up (.cat .ton k false) (dg g false 0 .maj .maj))]

/-- `IIm V⁷` of the minor key, as a dominant prepared by its subdominant. -/
def twoFive (k : ZMod n) : PTree n :=
  binary (.cat .dom k true) (up (.cat .sub k true) (dg g true 2 .min .hdim))
    (up (.cat .dom k true) (dg g true 1 .dom .dom7))

/-- ISMIR 2011, Fig. 2, p. 69, in C minor: `Cm Fm⁷ Dø G⁷ Cm E♭m⁷ A♭⁷ D♭Δ Dø G⁷ Cm G⁷` (the
`m6` and the altered dominants written as minor triads and plain sevenths). The second
subdominant is the Neapolitan `♭II` (Spec. 25), prepared by its dominant `A♭⁷` (Spec. 16), itself
prepared by `E♭m⁷` (Spec. 17). -/
def ismir2 : PTree n :=
  let k := iv g 0
  let ton : PTree n := F k true (up (.cat .ton k true) (dg g true 0 .min .min))
  piece k true
    [ton,
     F k true (binary (.cat .dom k true) (up (.cat .sub k true) (dg g true (-1) .min .min7))
       (twoFive g k)),
     ton,
     F k true (binary (.cat .dom k true)
       (up (.cat .sub k true)
         (binary (.deg true (iv g (-5)) .maj)
           (binary (.deg true (iv g (-4)) .dom) (dg g true (-3) .min .min7)
             (dg g true (-4) .dom .dom7))
           (dg g true (-5) .maj .maj7)))
       (twoFive g k)),
     ton,
     F k true (up (.cat .dom k true) (dg g true 1 .dom .dom7))]

/-- All three trees are valid. -/
def allValid : Bool :=
  (report1 g).valid (rhs g) && (report2 g).valid (rhs g) && (ismir2 g).valid (rhs g)

end

theorem allValid_twelve : allValid (7 : ZMod 12) = true := by decide +kernel
theorem allValid_nineteen : allValid (11 : ZMod 19) = true := by decide +kernel
theorem allValid_thirtyOne : allValid (18 : ZMod 31) = true := by decide +kernel

/-- **The chords of the ISMIR paper's Fig. 2 are a piece of HarmTrace's grammar** in C minor, on
12 notes. -/
theorem fig2_mem :
    (ismir2 (7 : ZMod 12)).yield ∈ (grammar (7 : ZMod 12) (iv 7 0) true).language :=
  mem_language _ _ _ _ rfl (by decide +kernel)

end Examples

end HarmTrace
