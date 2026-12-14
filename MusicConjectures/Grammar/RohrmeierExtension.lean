module

public import MusicConjectures.Grammar.RohrmeierParse

/-!
# An extension of Rohrmeier's 2020 grammar, measured against expert analyses

**These rules are ours, not Rohrmeier's**, except the first, which he states in prose. They answer
a measurement (`scripts/TreebankGaps.lean`, `notes/problems/harmony-syntax.md`): of the 150 expert
analyses of the Jazz Harmony Treebank (Harasim, Finkensiep, Ericson, O'Donnell and Rohrmeier,
ISMIR 2020), 44 have no tree of the 2020 grammar with the experts' brackets, and most of the steps
that fail are of a few kinds. Each kind is a switch of `Ext`, so that its effect can be measured
alone.

* `blues`: **the blues lexicon.** In a major key the tonic and the subdominant may be written as
  dominant seventh chords without being dominants. Rohrmeier says so of the blues form (M.
  Rohrmeier, "The syntax of jazz harmony: diatonic tonality, phrase structure, and form", *Music
  Theory and Analysis* 7(1), 2020, §5.5, p. 42) but gives no numbered rule for it; `RohrmeierGrammar.rhs`
  follows the numbered rules and so lacks it.
* `dimAfter`: **a diminished chord after its chord**, `X → X °`, the diminished chord a half step
  above `X` hanging on the chord before it. His rules (8), (10) and (11) put every diminished
  chord before the chord it prepares; the experts often bracket a passing diminished chord with
  the chord it leaves.
* `dimHead`: **a diminished chord prepared by its neighbour**, `° → Y °` for `Y` a half step above
  or below. In his rules a diminished chord has no dependents; the experts let the chord before a
  passing diminished chord depend on it.
* `dimCommon`: **a diminished chord prepared by a chord it shares its root's note with**,
  `° → Y °` for `Y` a minor third or a tritone away, as in `I ♭iii° ii` (on 12 notes the root of `Y`
  is then a note of the diminished seventh chord).

`rhsExt g e` is `rhs g` with the right sides of the switches that are on, so every tree of the
2020 grammar is a tree of the extension (`valid_rhsExt`).
-/

@[expose] public section

namespace RohrmeierExtension

open RohrmeierGrammar GrammarTree ProgressionClock Progression

variable {n : ℕ}

/-- Which added rules are on. -/
structure Ext where
  blues : Bool := false
  dimAfter : Bool := false
  dimHead : Bool := false
  dimCommon : Bool := false

/-- The three switches chosen first: blues lexicon and the two half-step diminished rules. -/
def Ext.three : Ext := { blues := true, dimAfter := true, dimHead := true }

/-- All four switches. -/
def Ext.four : Ext := { blues := true, dimAfter := true, dimHead := true, dimCommon := true }

variable (g : ZMod n)

/-- The degrees, in either mode, whose root is `r`: one key for each degree and mode. -/
def degsOn (r : ZMod n) : List (Sym n) :=
  (List.finRange 7).flatMap fun d =>
    [false, true].map fun m => Sym.deg d ⟨r - iv g (degChain m d), m⟩

/-- The right sides an extension adds to a symbol. -/
def extra (e : Ext) : Sym n → List (List (GSym n))
  | .deg d k =>
    let X : Sym n := .deg d k
    (if e.blues ∧ ¬ k.minor ∧ (d = 0 ∨ d = 3) then [[.terminal ⟨X.root g, .dom7⟩]] else []) ++
    (if e.dimAfter then [[.nonterminal X, .nonterminal (.chrom (X.root g + iv g (-5)) .dim)]]
      else [])
  | .chrom r .dim =>
    ((if e.dimHead then degsOn g (r + iv g (-5)) ++ degsOn g (r + iv g 5) else []) ++
      (if e.dimCommon then degsOn g (r + iv g 3) ++ degsOn g (r + iv g (-3)) ++ degsOn g (r + iv g 6)
        else [])).map fun Y => [.nonterminal Y, .nonterminal (.chrom r .dim)]
  | .chrom _ _ => []

/-- **The right sides of the extended grammar.** -/
def rhsExt (e : Ext) (X : Sym n) : List (List (GSym n)) := rhs g X ++ extra g e X

theorem mem_rhsExt_of_mem_rhs (e : Ext) {X : Sym n} {o : List (GSym n)} (h : o ∈ rhs g X) :
    o ∈ rhsExt g e X := List.mem_append_left _ h

mutual
/-- **Every tree of the 2020 grammar is a tree of the extension.** -/
theorem valid_rhsExt (e : Ext) :
    (t : PTree (Chord n) (Sym n)) → t.valid (rhs g) = true → t.valid (rhsExt g e) = true
  | .term _, _ => rfl
  | .node X ts, h => by
    simp only [PTree.valid, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨mem_rhsExt_of_mem_rhs g e h.1, validAll_rhsExt e ts h.2⟩
theorem validAll_rhsExt (e : Ext) :
    (ts : List (PTree (Chord n) (Sym n))) → PTree.validAll (rhs g) ts = true →
      PTree.validAll (rhsExt g e) ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [PTree.validAll, Bool.and_eq_true] at h ⊢
    exact ⟨valid_rhsExt e t h.1, validAll_rhsExt e ts h.2⟩
end

/-- The parser's tables for an extension. -/
def indexExt (e : Ext) : Index (Chord n) (Sym n) :=
  .build (rhsExt g e) (RohrmeierParse.syms2020 n) RohrmeierParse.code2020 (19 * n)

end RohrmeierExtension
