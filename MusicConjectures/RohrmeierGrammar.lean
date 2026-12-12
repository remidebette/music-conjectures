import MusicConjectures.ProgressionClock
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fin.VecNotation

/-!
# Rohrmeier's grammar of jazz harmony, as a context-free grammar

**In music.** Rohrmeier (2020) derives a chord sequence from its final tonic by rewriting, each
step putting a dependent chord *before* the chord it depends on. There are two kinds of
dependency, *prolongation* (a chord extended by itself) and *preparation* (a chord led into by
another: its diatonic fifth, its own dominant, a leading-tone diminished chord, its subdominant),
and one kind of unary step, *substitution* (a chord standing for another: the tritone substitute
of a dominant, the backdoor dominant, a chord borrowed from the parallel key, a degree becoming
the tonic of a new key). Every chord symbol carries a **key**, so `V/V` is "the fifth degree of
the key of `V`", and modulation is a degree of one key turning into the tonic of the next.

Here his rules are written down as a context-free grammar of Mathlib (`ContextFreeGrammar`), on
every note clock: a key is a tonic on `ZMod n` and a mode (major or minor), intervals are counted
on the chain of the generator `g` (`ProgressionClock.iv`: a fifth up is `1`, a major third `4`),
and a surface chord is a root and a quality (`ProgressionClock.Chord`).

## The rules

The symbols (`Sym`) are the seven degrees of every key (`Sym.deg`) and, for the diminished
voice-leading preparations, keyless chords (`Sym.chrom`). For a degree `X` of a key, `keyOn X`
is the key it tonicises (major for a major or dominant chord, minor for a minor one). The right
sides of `X` (`rhs`), with Rohrmeier's numbers (2020, §3.1–3.2, pp. 16–23):

* (1) `X → X X`, prolongation (p. 17). Rules (2)–(3), weak prolongation by another inversion or
  voicing, are (1) here: the surface chords carry no inversion.
* (5) `X → Δ/X X`: the diatonic fifth, the degree four steps up in the same key (p. 18).
* (6) `V → IV V` and (7) `V → ♭VI V`, the ♭VI of the parallel minor (p. 18).
* (8) `X → vii°/X X`, the diminished seventh on the leading tone of `X`; (10) `X → X° X`, the
  auxiliary diminished; (11) `X → ♭ii°/X X`, the diminished chord a half step above;
  (12) `X → iiø/X X`, the half-diminished chord on the second degree of `X` (pp. 18–19).
* (9) `X → V/X X`, the applied dominant, and (13) `X → IV/X X`, the plagal preparation
  (pp. 18–19): the fifth and fourth degrees of `keyOn X`. Rule (17), `V/X_{key=Y} → V_{key=X/Y}`
  (p. 21), is built in: the applied dominant *is* the fifth degree of the key of `X`.
* (14) `X → Sub/X`, substitution (p. 19), with the instance Rohrmeier names there: the relative
  major `♭III` for a minor tonic.
* (15) modulation `X_{key=Y} → I_{key=X/Y}` for a degree other than `I` (p. 21); (16) the change
  of mode of a tonic (p. 21); (20) borrowing from the parallel key, for a degree whose root the two
  modes share (p. 23). (16) is the case of (20) on the tonic.
* (18) the tritone substitution `V/X_{key=Y} → V_{key=♭V/X/Y}` (p. 22) and (19) the backdoor
  dominant `V/X_{key=Y} → V_{key=♭III/X/Y}` (p. 23).
* A degree is written on the surface as a chord on its root whose quality fits the degree: a
  major degree as a major triad, major seventh, sixth or added ninth; the dominant as a dominant
  seventh, major triad or suspended dominant; a minor degree as a minor triad or seventh; the
  half-diminished and diminished as themselves (`Kind.admits`). Rohrmeier's rules "abstract from
  chord additions" (p. 18).

The degrees of a key are those of its scale on the chain of fifths (`ProgressionClock.Mode`): in
major `I ii iii IV V vi viiø`, in minor `i iiø ♭III iv V ♭VI ♭VII`, with the dominant `V` of the
harmonic minor, as in all of Rohrmeier's minor-key trees.

## Results

* `grammar g k` is a `ContextFreeGrammar` with start symbol the tonic of `k`, and its language is
  context-free (`isContextFree`). Rohrmeier writes his rules as schemas over all chords and keys
  and says that, strictly speaking, they make an "abstract" context-free grammar (p. 16): on a
  note clock of `n ≠ 0` notes the instances are finitely many (`rules` is a `Finset`), so they make
  an ordinary one.
* `PTree`: a derivation tree, written the way Rohrmeier draws his, checked by `PTree.valid`;
  `PTree.derives`: a valid tree is a derivation of the grammar, so its chords are in the
  language (`PTree.mem_language`).
* `Examples`: the trees of his Figures 4, 6, 8, 9 (top) and 15 are valid, on 12 notes and also on
  the 19- and 31-note clocks (fifths of 11 and 18 steps), where the same trees, written on the
  chain of fifths, hold unchanged.

## What is left out

* The empty tonic `I → ε` (p. 35), the length features of the form templates (Figs. 14, 17, 21)
  and the relaxed typing of the blues (`I⁷` as a tonic, p. 41), which Rohrmeier gives as
  modifications.
* The 2011 grammar's phrase level and functional regions (tonic and dominant regions), which the
  2020 grammar drops on purpose (p. 28).
* Modes other than major and minor: Rohrmeier lets them follow the closest of the two (p. 16).

## Sources

* M. Rohrmeier, "The syntax of jazz harmony: diatonic tonality, phrase structure, and form",
  *Music Theory and Analysis* 7(1) (2020) 1–62, doi:10.11116/MTA.7.1.1: the rules (1)–(20),
  §3.1–3.2, pp. 16–23; the figures checked here, pp. 15, 23, 27, 29, 39.
* The formal grammar on every note clock, the encoding of keys, and the proofs are ours.
-/

namespace RohrmeierGrammar

open Progression (Quality)
open ProgressionClock (iv Chord)

variable {n : ℕ}

/-- A key: a tonic on the note clock and a mode, major or minor. -/
structure Key (n : ℕ) where
  tonic : ZMod n
  minor : Bool
  deriving DecidableEq

/-- The parallel key: same tonic, other mode. -/
def Key.inv (k : Key n) : Key n := ⟨k.tonic, !k.minor⟩

/-- The kind of a degree: which surface qualities can write it. -/
inductive Kind
  | maj | dom | min | hdim | dim
  deriving DecidableEq, Repr

/-- The surface qualities that write a degree of each kind. -/
def Kind.admits : Kind → Quality → Bool
  | .maj, .maj | .maj, .maj7 | .maj, .six | .maj, .add9 => true
  | .dom, .dom7 | .dom, .maj | .dom, .dom7sus4 => true
  | .min, .min | .min, .min7 => true
  | .hdim, .hdim => true
  | .dim, .dim | .dim, .dim7 => true
  | _, _ => false

/-- The degrees of the major scale, as places on the chain of fifths. -/
def majorChain : Fin 7 → ℤ := ![0, 2, 4, -1, 1, 3, 5]
/-- The degrees of the minor scale, as places on the chain of fifths (`♭VII` at `-2`; the `V`
of the harmonic minor shares its root with the natural minor's). -/
def minorChain : Fin 7 → ℤ := ![0, 2, -3, -1, 1, -4, -2]

/-- The place of a degree on the chain, in a mode. -/
def degChain (minor : Bool) (d : Fin 7) : ℤ := if minor then minorChain d else majorChain d

/-- The kind of each degree, in a mode. -/
def degKind (minor : Bool) (d : Fin 7) : Kind :=
  if minor then ![.min, .hdim, .maj, .min, .dom, .maj, .dom] d
  else ![.maj, .min, .min, .maj, .dom, .min, .hdim] d

/-- **The symbols** of the grammar: a degree `d` (`0` for `I`, …, `6` for `VII`) of a key, and
the keyless diminished chords of the voice-leading preparations. -/
inductive Sym (n : ℕ)
  | deg (d : Fin 7) (k : Key n)
  | chrom (root : ZMod n) (κ : Kind)
  deriving DecidableEq

variable (g : ZMod n)

/-- The root of a symbol. -/
def Sym.root : Sym n → ZMod n
  | .deg d k => k.tonic + iv g (degChain k.minor d)
  | .chrom r _ => r

/-- The kind of a symbol. -/
def Sym.kind : Sym n → Kind
  | .deg d k => degKind k.minor d
  | .chrom _ κ => κ

/-- The key a degree tonicises: major on a major or dominant chord, minor on a minor one. -/
def keyOn : Sym n → Option (Key n)
  | .deg d k => match degKind k.minor d with
    | .maj | .dom => some ⟨(Sym.deg d k).root g, false⟩
    | .min => some ⟨(Sym.deg d k).root g, true⟩
    | _ => none
  | .chrom _ _ => none

/-- The chords that can **prepare** a symbol, rules (5)–(13) of Rohrmeier (2020, pp. 17–19). -/
def preps : Sym n → List (Sym n)
  | .deg d k =>
    let r := (Sym.deg d k).root g
    -- (5) the diatonic fifth
    [Sym.deg (d + 4) k] ++
    -- (6) `V → IV V`, (7) `V → ♭VI V`
    (if d = 4 then [Sym.deg 3 k, Sym.deg 5 ⟨k.tonic, true⟩] else []) ++
    -- (8) leading-tone, (10) auxiliary, (11) `♭ii°`, (12) `iiø`
    [Sym.chrom (r + iv g 5) .dim, Sym.chrom r .dim, Sym.chrom (r + iv g (-5)) .dim,
      Sym.chrom (r + iv g 2) .hdim] ++
    -- (9) applied dominant, (13) plagal
    (match keyOn g (Sym.deg d k) with
      | some k' => [Sym.deg 4 k', Sym.deg 3 k']
      | none => [])
  | .chrom _ _ => []

/-- The symbols a symbol can be **rewritten as**, one for one: rules (14)–(20) of Rohrmeier (2020,
pp. 19–23). -/
def subs : Sym n → List (Sym n)
  | .deg d k =>
    -- (14) the relative major for a minor tonic
    (if k.minor ∧ d = 0 then [Sym.deg 2 k] else []) ++
    -- (15) modulation: a degree other than the tonic becomes the tonic of its own key
    (if d ≠ 0 then ((keyOn g (Sym.deg d k)).map (Sym.deg 0)).toList else []) ++
    -- (16) change of mode of a tonic, and (20) borrowing, on the degrees both modes share
    (if d = 0 ∨ d = 1 ∨ d = 3 ∨ d = 4 then [Sym.deg d k.inv] else []) ++
    -- (18) tritone substitution and (19) backdoor dominant
    (if d = 4 then [Sym.deg 4 ⟨k.tonic + iv g (-6), k.minor⟩,
      Sym.deg 4 ⟨k.tonic + iv g (-3), false⟩] else [])
  | .chrom _ _ => []

/-- All the qualities. -/
def allQualities : List Quality :=
  [.maj, .min, .dom7, .min7, .maj7, .dim, .hdim, .dim7, .sus4, .sus2, .six, .add9, .dom7sus4]

/-- The symbols of the grammar's strings: chords on the surface, `Sym` inside. -/
abbrev GSym (n : ℕ) := Symbol (Chord n) (Sym n)

/-- **The right sides** of a symbol: prolongation (1), the preparations, the substitutions and
the surface chords. -/
def rhs (X : Sym n) : List (List (GSym n)) :=
  [[.nonterminal X, .nonterminal X]] ++
  (preps g X).map (fun Y => [.nonterminal Y, .nonterminal X]) ++
  (subs g X).map (fun Y => [.nonterminal Y]) ++
  (allQualities.filter (X.kind.admits ·)).map (fun q => [.terminal ⟨X.root g, q⟩])

/-! ## Finitely many rules on a finite note clock -/

instance [NeZero n] : Fintype (Key n) :=
  Fintype.ofEquiv (ZMod n × Bool)
    ⟨fun p => ⟨p.1, p.2⟩, fun k => (k.tonic, k.minor), fun _ => rfl, fun _ => rfl⟩

instance : Fintype Kind :=
  ⟨⟨{.maj, .dom, .min, .hdim, .dim}, by decide⟩, fun κ => by cases κ <;> decide⟩

instance [NeZero n] : Fintype (Sym n) :=
  Fintype.ofEquiv ((Fin 7 × Key n) ⊕ (ZMod n × Kind))
    ⟨fun | .inl p => .deg p.1 p.2 | .inr p => .chrom p.1 p.2,
     fun | .deg d k => .inl (d, k) | .chrom r κ => .inr (r, κ),
     fun | .inl _ => rfl | .inr _ => rfl,
     fun | .deg _ _ => rfl | .chrom _ _ => rfl⟩

/-- The instances of the rule schemas on a finite note clock. -/
noncomputable def ruleSet [NeZero n] : Finset (ContextFreeRule (Chord n) (Sym n)) :=
  Finset.univ.biUnion fun X => ((rhs g X).map fun o => ⟨X, o⟩).toFinset

/-- **Rohrmeier's grammar** on a note clock of `n ≠ 0` notes with generator `g`, for pieces in
the key `k`: the instances of his rule schemas, finitely many. -/
noncomputable def grammar [NeZero n] (k : Key n) : ContextFreeGrammar (Chord n) where
  NT := Sym n
  initial := .deg 0 k
  rules := ruleSet g

theorem mem_rules [NeZero n] (k : Key n) (r : ContextFreeRule (Chord n) (Sym n)) :
    r ∈ (grammar g k).rules ↔ r.output ∈ rhs g r.input := by
  show r ∈ ruleSet g ↔ _
  simp only [ruleSet, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨X, o, ho, rfl⟩; exact ho
  · intro h; exact ⟨r.input, r.output, h, rfl⟩

/-- The pieces Rohrmeier's grammar derives in a key form a context-free language. -/
theorem isContextFree [NeZero n] (k : Key n) : (grammar g k).language.IsContextFree :=
  ⟨grammar g k, rfl⟩

/-! ## Derivation trees -/

/-- A derivation tree as Rohrmeier draws them: a symbol written as a surface chord, rewritten as
one symbol, or rewritten as two (the dependent first, then the head). -/
inductive PTree (n : ℕ)
  | leaf (X : Sym n) (c : Chord n)
  | unary (X : Sym n) (t : PTree n)
  | binary (X : Sym n) (l r : PTree n)

namespace PTree

/-- The symbol at the top of a tree. -/
def top : PTree n → Sym n
  | leaf X _ | unary X _ | binary X _ _ => X

/-- The surface chords of a tree, left to right. -/
def yield : PTree n → List (Chord n)
  | leaf _ c => [c]
  | unary _ t => t.yield
  | binary _ l r => l.yield ++ r.yield

/-- Every step of the tree is a rule of the grammar. -/
def valid : PTree n → Bool
  | leaf X c => decide ([.terminal c] ∈ rhs g X)
  | unary X t => decide ([.nonterminal t.top] ∈ rhs g X) && t.valid
  | binary X l r => decide ([.nonterminal l.top, .nonterminal r.top] ∈ rhs g X) && l.valid && r.valid

theorem produces [NeZero n] (k : Key n) {X : Sym n} {o : List (GSym n)} (h : o ∈ rhs g X) :
    (grammar g k).Produces [.nonterminal X] o :=
  ⟨⟨X, o⟩, (mem_rules g k _).2 h, ContextFreeRule.Rewrites.input_output⟩

/-- **A valid tree is a derivation** of the grammar, from its top symbol to its chords. -/
theorem derives [NeZero n] (k : Key n) :
    ∀ t : PTree n, t.valid g →
      (grammar g k).Derives [.nonterminal t.top] (t.yield.map .terminal)
  | leaf X c, h => by
    simp only [valid, decide_eq_true_eq] at h
    exact (produces g k h).single
  | unary X t, h => by
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    exact (produces g k h.1).trans_derives (derives k t h.2)
  | binary X l r, h => by
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    have hl := derives k l h.1.2
    have hr := derives k r h.2
    refine (produces g k h.1.1).trans_derives ?_
    have e : ([.nonterminal l.top, .nonterminal r.top] : List (GSym n)) =
        [.nonterminal l.top] ++ [.nonterminal r.top] := rfl
    rw [e, yield, List.map_append]
    exact (hl.append_right _).trans (hr.append_left _)

/-- The chords of a valid tree topped by the tonic of `k` are a piece of the language. -/
theorem mem_language [NeZero n] (k : Key n) (t : PTree n) (ht : t.top = .deg 0 k)
    (hv : t.valid g) : t.yield ∈ (grammar g k).language := by
  rw [ContextFreeGrammar.mem_language_iff]
  have := derives g k t hv
  rw [ht] at this
  exact this

end PTree

/-! ## Rohrmeier's trees

Each tree is written on the chain of fifths: `K p m` is the key whose tonic is `p` fifths above
the reference note (minor if `m`), `ch p q` the chord whose root is `p` fifths up. On 12 notes with
`g = 7` and the reference note C: C `0`, G `1`, D `2`, A `3`, E `4`, B `5`, F `-1`, B♭ `-2`,
E♭ `-3`, A♭ `-4`, D♭ `-5`. -/

namespace Examples

open PTree

section
variable {n : ℕ} (g : ZMod n)

/-- The key `p` fifths up, minor if `m`. -/
def K (p : ℤ) (m : Bool) : Key n := ⟨iv g p, m⟩
/-- The chord with root `p` fifths up. -/
def ch (p : ℤ) (q : Quality) : Chord n := ⟨iv g p, q⟩

/-- Rohrmeier (2020), Fig. 4 left, p. 15: `I ii V I` in C. -/
def fig4a : PTree n :=
  let C := K g 0 false
  binary (.deg 0 C) (leaf (.deg 0 C) (ch g 0 .maj))
    (binary (.deg 0 C)
      (binary (.deg 4 C) (leaf (.deg 1 C) (ch g 2 .min)) (leaf (.deg 4 C) (ch g 1 .maj)))
      (leaf (.deg 0 C) (ch g 0 .maj)))

/-- Rohrmeier (2020), Fig. 4 right, p. 15: `I ii V/vi vi ii V I` in C. -/
def fig4b : PTree n :=
  let C := K g 0 false
  let Am := K g 3 true
  binary (.deg 0 C) (leaf (.deg 0 C) (ch g 0 .maj))
    (binary (.deg 0 C)
      (binary (.deg 4 C) (leaf (.deg 1 C) (ch g 2 .min))
        (binary (.deg 4 C)
          (binary (.deg 1 C)
            (binary (.deg 5 C) (leaf (.deg 4 Am) (ch g 4 .dom7)) (leaf (.deg 5 C) (ch g 3 .min)))
            (leaf (.deg 1 C) (ch g 2 .min)))
          (leaf (.deg 4 C) (ch g 1 .maj))))
      (leaf (.deg 0 C) (ch g 0 .maj)))

/-- A dominant of D minor written as its tritone substitute E♭⁷, resolving to D minor:
`i → V⁷_{key=i} i`, `V⁷_{key=i} → V⁷_{key=♭v}` (rule 18). -/
def tritoneToDm : PTree n :=
  let Dm := K g 2 true
  binary (.deg 0 Dm)
    (unary (.deg 4 Dm) (leaf (.deg 4 (K g (-4) true)) (ch g (-3) .dom7)))
    (leaf (.deg 0 Dm) (ch g 2 .min))

/-- Rohrmeier (2020), Fig. 6, p. 23: three tritone-substituted dominants, then `iiø V i`, in D
minor. -/
def fig6 : PTree n :=
  let Dm := K g 2 true
  binary (.deg 0 Dm)
    (binary (.deg 0 Dm) (tritoneToDm g) (tritoneToDm g))
    (binary (.deg 0 Dm) (tritoneToDm g)
      (binary (.deg 0 Dm)
        (binary (.deg 4 Dm) (leaf (.deg 1 Dm) (ch g 4 .hdim)) (leaf (.deg 4 Dm) (ch g 3 .dom7)))
        (leaf (.deg 0 Dm) (ch g 2 .min))))

/-- `ii⁷ V⁷` of a key, the dominant prepared by its diatonic fifth. -/
def twoFive (k : Key n) (p : ℤ) : PTree n :=
  binary (.deg 4 k) (leaf (.deg 1 k) (ch g (p + 2) .min7)) (leaf (.deg 4 k) (ch g (p + 1) .dom7))

/-- `ii⁷ V⁷ IΔ` of the major key `p` fifths up. -/
def twoFiveOne (p : ℤ) : PTree n :=
  binary (.deg 0 (K g p false)) (twoFive g (K g p false) p) (leaf (.deg 0 (K g p false)) (ch g p .maj7))

/-- Rohrmeier (2020), Fig. 8, p. 27: three `ii V I` blocks a whole tone apart, in D, then the
`ii V I` home. The block on C is the dominant of the dominant of the ♭VI (B♭) of D, tonicised
(rule 15); the ♭VI comes from the minor key of D (rule 7) and is itself tonicised. -/
def fig8 : PTree n :=
  let D := K g 2 false
  let Bb := K g (-2) false
  binary (.deg 0 D) (twoFiveOne g 2)
    (binary (.deg 0 D)
      (binary (.deg 4 D)
        (unary (.deg 5 (K g 2 true))
          (binary (.deg 0 Bb)
            (binary (.deg 4 Bb)
              (unary (.deg 4 (K g (-1) false)) (twoFiveOne g 0))
              (twoFive g Bb (-2)))
            (leaf (.deg 0 Bb) (ch g (-2) .maj7))))
        (twoFive g D 2))
      (leaf (.deg 0 D) (ch g 2 .maj7)))

/-- Rohrmeier (2020), Fig. 9 top, p. 29, a 32-bar form in C up to its last A part (the triangle,
written here as its tonic): `C D⁷ Dm⁷ G⁷ C F D⁷ Dm⁷ G⁷ G⁷ C`. -/
def fig9 : PTree n :=
  let C := K g 0 false
  let G := K g 1 false
  let V := Sym.deg 4 C
  binary (.deg 0 C)
    (binary (.deg 0 C) (leaf (.deg 0 C) (ch g 0 .maj))
      (binary (.deg 0 C)
        (binary V (leaf (.deg 4 G) (ch g 2 .dom7)) (twoFive g C 0))
        (leaf (.deg 0 C) (ch g 0 .maj))))
    (binary (.deg 0 C)
      (binary V (leaf (.deg 3 C) (ch g (-1) .maj))
        (binary V (leaf (.deg 4 G) (ch g 2 .dom7)) (twoFive g C 0)))
      (binary (.deg 0 C) (leaf V (ch g 1 .dom7)) (leaf (.deg 0 C) (ch g 0 .maj))))

/-- Rohrmeier (2020), Fig. 15, p. 39: in D minor, the middle section a half step up is the
dominant, tritone-substituted (rule 18), tonicised (rule 15) and turned minor (rule 16):
`Dm⁷ E♭m⁷ Dm⁷`. -/
def fig15 : PTree n :=
  let Dm := K g 2 true
  binary (.deg 0 Dm) (leaf (.deg 0 Dm) (ch g 2 .min7))
    (binary (.deg 0 Dm)
      (unary (.deg 4 Dm) (unary (.deg 4 (K g (-4) true)) (unary (.deg 0 (K g (-3) false))
        (leaf (.deg 0 (K g (-3) true)) (ch g (-3) .min7)))))
      (leaf (.deg 0 Dm) (ch g 2 .min7)))

/-- All the trees above are valid. -/
def allValid : Bool :=
  (fig4a g).valid g && (fig4b g).valid g && (fig6 g).valid g && (fig8 g).valid g &&
    (fig9 g).valid g && (fig15 g).valid g

end

/-- Rohrmeier's trees are derivations of the grammar on 12 notes (fifth of 7 half steps), and,
written on the chain of fifths, on the clocks of 19 and 31 notes too. -/
theorem allValid_twelve : allValid (7 : ZMod 12) = true := by decide +kernel
theorem allValid_nineteen : allValid (11 : ZMod 19) = true := by decide +kernel
theorem allValid_thirtyOne : allValid (18 : ZMod 31) = true := by decide +kernel

/-- The chords of Fig. 4 (right) form a piece in C of the grammar on 12 notes. -/
example : (fig4b (7 : ZMod 12)).yield ∈ (grammar (7 : ZMod 12) (K 7 0 false)).language :=
  mem_language _ _ _ rfl (by decide +kernel)

end Examples

end RohrmeierGrammar
