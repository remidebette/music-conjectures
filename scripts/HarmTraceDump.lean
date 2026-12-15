import MusicConjectures.Grammar.HarmTraceWeight

/-!
# The rules of HarmTrace's grammar, printed

On 12 notes, one rule a line, `symbol|specification|item item …`, for the test bench
`scripts/jht_harmtrace_fit.js`. A symbol is `c:category:tonic:mode`, `d:mode:root:class` or
`r:root:class`, a chord is `t:root:quality`; roots are in half steps.
-/

open HarmTrace HarmTraceWeight Progression

def g : ZMod 12 := 7

def qName : Quality → String
  | .maj => "maj" | .min => "min" | .dom7 => "dom7" | .min7 => "min7" | .maj7 => "maj7"
  | .dim => "dim" | .hdim => "hdim" | .dim7 => "dim7" | .sus4 => "sus4" | .sus2 => "sus2"
  | .six => "six" | .add9 => "add9" | .dom7sus4 => "dom7sus4"

def catName : Cat → String
  | .piece => "piece" | .func => "func" | .ton => "ton" | .dom => "dom" | .sub => "sub"

def clsName : Cls → String | .maj => "maj" | .min => "min" | .dom => "dom" | .dim => "dim"

def symName : Sym 12 → String
  | .cat X k m => s!"c:{catName X}:{k.val}:{m.toNat}"
  | .deg m r c => s!"d:{m.toNat}:{r.val}:{clsName c}"
  | .rep r c => s!"r:{r.val}:{clsName c}"

def itemName : GSym 12 → String
  | .terminal c => s!"t:{c.root.val}:{qName c.q}"
  | .nonterminal X => symName X

def specName (s : Spec) : String := ((reprStr s).splitOn ".").getLastD ""

def main : IO Unit := do
  for X in syms 12 do
    for o in rhs g X do
      IO.println s!"{symName X}|{specName (specOf g X o)}|{" ".intercalate (o.map itemName)}"
