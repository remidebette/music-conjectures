import MusicConjectures.Grammar.RohrmeierWeight
import MusicConjectures.Grammar.RohrmeierExtension
/-!
# The rules of the extended 2020 grammar on 12 notes, as a table

One line per rule `X → o`: the number of `X` (`RohrmeierParse.code2020`), its class (a degree and
mode, or a kind of keyless chord), the number of the rule's schema (`RohrmeierWeight.allSchemas`),
the right side (`n` and a symbol's number, or `t`, a root and a chord form), and the symbol's name.
`scripts/jht_explore.py` reads it to compare cost models quickly; what it finds is then run again
in Lean (`scripts/TreebankContext.lean`).
-/

open RohrmeierExtension RohrmeierParse RohrmeierGrammar RohrmeierWeight GrammarTree Progression
def g : ZMod 12 := 7
def qnames : List String := ["maj","min","dom7","min7","maj7","dim","hdim","dim7","sus4","sus2","six","add9","dom7sus4"]
def qualityOf : String → Option Quality
  | "maj" => some .maj | "min" => some .min | "dom7" => some .dom7 | "min7" => some .min7
  | "maj7" => some .maj7 | "dim" => some .dim | "hdim" => some .hdim | "dim7" => some .dim7
  | "sus4" => some .sus4 | "sus2" => some .sus2 | "six" => some .six | "add9" => some .add9
  | "dom7sus4" => some .dom7sus4 | _ => none
def qn (q : Quality) : String := (qnames.find? fun s => qualityOf s = some q).getD "?"
def cls : Sym 12 → ℕ
  | .deg d k => d.val * 2 + (if k.minor then 1 else 0)
  | .chrom _ κ => 14 + kindIdx κ
def item : GSym 12 → String
  | .terminal c => s!"t{c.root.val}:{qn c.q}"
  | .nonterminal Y => s!"n{code2020 Y}"
def main : IO Unit := do
  for X in syms2020 12 do
    for o in rhsExt g Ext.four X do
      IO.println s!"{code2020 X}|{cls X}|{allSchemas.idxOf (schemaOf g X o)}|{" ".intercalate (o.map item)}|{symName X}"
