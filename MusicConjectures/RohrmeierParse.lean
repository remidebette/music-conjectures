import MusicConjectures.Rohrmeier2011
import MusicConjectures.GrammarParse

/-!
# Parsing chord sequences with Rohrmeier's grammars

The tables (`GrammarTree.Index`) for the parser of `GrammarParse.lean`, for the 2020 grammar
(`index2020`) and the 2011 grammar (`index2011`) on any finite note clock, and ways to print the
trees it finds: as nested brackets (`showTree`, `showTreeWith`) and as JSON for drawing
(`treeJsonWith`). The parser is sound for both (`GrammarTree.mem_language_of_mem_parse`): every tree
it returns is a derivation of the grammar.

`scripts/RohrmeierParseDemo.lean` runs it on the chords of Rohrmeier's figures. On 12 notes, the
smallest tree the parser finds for the chords of his 2020 Fig. 4 (right) and Fig. 9 (top) is the
tree he draws. For the 2011 grammar the smallest trees lean on the scale-degree level (`I → V I`
needs fewer steps than `TR → DR t`, `DR → d`, `d → V`), which shows how much the two levels of
that grammar overlap.
-/

namespace RohrmeierParse
open RohrmeierGrammar (Key Kind Sym rhs)
open ProgressionClock (Chord)

variable {n : ℕ}

/-- All the keys of a clock of `n` notes. -/
def allKeys (n : ℕ) : List (Key n) :=
  (List.range n).flatMap fun i => [⟨(i : ZMod n), false⟩, ⟨(i : ZMod n), true⟩]

def allKinds : List Kind := [.maj, .dom, .min, .hdim, .dim]

def kindIdx : Kind → ℕ | .maj => 0 | .dom => 1 | .min => 2 | .hdim => 3 | .dim => 4

/-- All the symbols of the 2020 grammar. -/
def syms2020 (n : ℕ) : List (Sym n) :=
  ((List.finRange 7).flatMap fun d => (allKeys n).map (Sym.deg d)) ++
  ((List.range n).flatMap fun i => allKinds.map (Sym.chrom (i : ZMod n)))

def keyCode (k : Key n) : ℕ := k.tonic.val * 2 + if k.minor then 1 else 0

/-- A number for each symbol of the 2020 grammar, below `19 n`. -/
def code2020 : Sym n → ℕ
  | .deg d k => d.val * (2 * n) + keyCode k
  | .chrom r κ => 14 * n + r.val * 5 + kindIdx κ

/-- The parser's tables for the 2020 grammar. -/
def index2020 (g : ZMod n) : GrammarTree.Index (Chord n) (Sym n) :=
  .build (rhs g) (syms2020 n) code2020 (19 * n)

/-! ## The 2011 grammar -/

section
open Rohrmeier2011 (Region Fn)

def allRegions : List Region := [.tr, .dr, .sr]
def allFns : List Fn := [.t, .s, .d, .tp, .tcp, .sp, .dp]
def regionIdx : Region → ℕ | .tr => 0 | .dr => 1 | .sr => 2
def fnIdx : Fn → ℕ | .t => 0 | .s => 1 | .d => 2 | .tp => 3 | .tcp => 4 | .sp => 5 | .dp => 6
def qualIdx : Progression.Quality → ℕ
  | .maj => 0 | .min => 1 | .dom7 => 2 | .min7 => 3 | .maj7 => 4 | .dim => 5 | .hdim => 6
  | .dim7 => 7 | .sus4 => 8 | .sus2 => 9 | .six => 10 | .add9 => 11 | .dom7sus4 => 12

/-- All the symbols of the 2011 grammar. -/
def syms2011 (n : ℕ) : List (Rohrmeier2011.Sym n) :=
  (allKeys n).map .piece ++ (allKeys n).map .phrase ++
  (allRegions.flatMap fun R => (allKeys n).map (.region R)) ++
  (allFns.flatMap fun f => (allKeys n).map (.fn f)) ++
  ((List.finRange 7).flatMap fun d => (allKeys n).map (.deg d)) ++
  ((List.range n).flatMap fun i => RohrmeierGrammar.allQualities.map fun q => .rep ⟨(i : ZMod n), q⟩)

/-- A number for each symbol of the 2011 grammar, below `51 n`. -/
def code2011 : Rohrmeier2011.Sym n → ℕ
  | .piece k => keyCode k
  | .phrase k => 2 * n + keyCode k
  | .region R k => 4 * n + regionIdx R * (2 * n) + keyCode k
  | .fn f k => 10 * n + fnIdx f * (2 * n) + keyCode k
  | .deg d k => 24 * n + d.val * (2 * n) + keyCode k
  | .rep c => 38 * n + c.root.val * 13 + qualIdx c.q

/-- The parser's tables for the 2011 grammar. -/
def index2011 (g : ZMod n) : GrammarTree.Index (Chord n) (Rohrmeier2011.Sym n) :=
  .build (Rohrmeier2011.rhs g) (syms2011 n) code2011 (51 * n)

end

/-! ## Printing trees (12 notes) -/

def noteName (r : ZMod n) : String :=
  if n = 12 then ["C", "D♭", "D", "E♭", "E", "F", "F♯", "G", "A♭", "A", "B♭", "B"].getD r.val "?"
  else toString r.val

def keyName (k : Key n) : String := noteName k.tonic ++ (if k.minor then "m" else "")

def roman (d : Fin 7) (κ : Kind) : String :=
  let u := ["I", "II", "III", "IV", "V", "VI", "VII"].getD d.val "?"
  match κ with
  | .maj | .dom => u
  | .min => u.toLower
  | .hdim => u.toLower ++ "ø"
  | .dim => u.toLower ++ "°"

def symName : Sym n → String
  | .deg d k => roman d (RohrmeierGrammar.degKind k.minor d) ++ "[" ++ keyName k ++ "]"
  | .chrom r κ => noteName r ++ (match κ with | .dim => "°" | .hdim => "ø" | _ => "")

def regionName : Rohrmeier2011.Region → String
  | .tr => "TR" | .dr => "DR" | .sr => "SR"

def fnName : Rohrmeier2011.Fn → String
  | .t => "t" | .s => "s" | .d => "d" | .tp => "tp" | .tcp => "tcp" | .sp => "sp" | .dp => "dp"

def sym2011Name : Rohrmeier2011.Sym n → String
  | .piece k => "piece[" ++ keyName k ++ "]"
  | .phrase k => "P[" ++ keyName k ++ "]"
  | .region R k => regionName R ++ "[" ++ keyName k ++ "]"
  | .fn f k => fnName f ++ "[" ++ keyName k ++ "]"
  | .deg d k => roman d (RohrmeierGrammar.degKind k.minor d) ++ "[" ++ keyName k ++ "]"
  | .rep _ => "rep"

def qualName : Progression.Quality → String
  | .maj => "" | .min => "m" | .dom7 => "7" | .min7 => "m7" | .maj7 => "Δ" | .dim => "°"
  | .hdim => "ø" | .dim7 => "°7" | .sus4 => "sus4" | .sus2 => "sus2" | .six => "6" | .add9 => "add9"
  | .dom7sus4 => "7sus4"

def chordName (c : Chord n) : String := noteName c.root ++ qualName c.q

/-- A tree as nested brackets: `(X children…)`, a leaf as `X:chord`. -/
def showTreeWith {S : Type} (name : S → String) : GrammarTree.PTree (Chord n) S → String
  | .leaf X c => name X ++ ":" ++ chordName c
  | .unary X t => "(" ++ name X ++ " " ++ showTreeWith name t ++ ")"
  | .binary X l r => "(" ++ name X ++ " " ++ showTreeWith name l ++ " " ++ showTreeWith name r ++ ")"
  | .ternary X a b c => "(" ++ name X ++ " " ++ showTreeWith name a ++ " " ++
      showTreeWith name b ++ " " ++ showTreeWith name c ++ ")"

def showTree : GrammarTree.PTree (Chord n) (Sym n) → String := showTreeWith symName

/-- A tree as JSON, for drawing: `{"sym": …, "chord": …}` for a leaf, `{"sym": …, "children": […]}`
otherwise. -/
def treeJsonWith {S : Type} (name : S → String) : GrammarTree.PTree (Chord n) S → String
  | .leaf X c => "{\"sym\":\"" ++ name X ++ "\",\"chord\":\"" ++ chordName c ++ "\"}"
  | .unary X t => "{\"sym\":\"" ++ name X ++ "\",\"children\":[" ++ treeJsonWith name t ++ "]}"
  | .binary X l r => "{\"sym\":\"" ++ name X ++ "\",\"children\":[" ++ treeJsonWith name l ++ "," ++
      treeJsonWith name r ++ "]}"
  | .ternary X a b c => "{\"sym\":\"" ++ name X ++ "\",\"children\":[" ++ treeJsonWith name a ++ "," ++
      treeJsonWith name b ++ "," ++ treeJsonWith name c ++ "]}"

end RohrmeierParse
