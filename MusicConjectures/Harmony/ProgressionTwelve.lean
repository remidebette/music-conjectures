module

public import MusicConjectures.Grammar.SyntaxDCFL

/-!
# `Progression.lean` is the chain model on 12 notes

`Progression.depRel` is defined as `ProgressionClock.depRel` with the fifth of 7 half steps, so
the rules agree by definition (`depRel_twelve`); the tables of qualities and modes in half steps
are the chain read on 12 notes (`chain_twelve`, `mode_twelve`), and so are the piles
(`pileOf_twelve`).
-/

@[expose] public section

namespace ProgressionClock

open Progression (Quality Mode Rule Family)

/-! ## On 12 notes: the model of `Progression.lean` -/

theorem chain_twelve (q : Quality) : (Quality.chain q).map (iv (7 : ZMod 12)) = q.intervals := by
  cases q <;> decide

theorem mode_twelve (m : Mode) : (Mode.chain m).map (iv (7 : ZMod 12)) = m.steps := by
  cases m <;> decide

theorem inScale_twelve : inScale (7 : ZMod 12) = Progression.inScale := rfl

/-- **On 12 notes with the fifth of 7 steps, the rules are those of `Progression.lean`**: by
definition, since `Progression.depRel` is this rule set. -/
theorem depRel_twelve : depRel (7 : ZMod 12) = Progression.depRel := rfl

/-- A chord of `Progression.lean` as a chord on the clock of 12. -/
def ofTwelve (c : Progression.Chord) : Chord 12 := ⟨c.root, c.q⟩

/-- **On 12 notes the piles are those of `Progression.lean`.** -/
theorem pileOf_twelve (pop : Bool) (k : Progression.Key) (prog : List Progression.Chord) :
    pileOf (7 : ZMod 12) pop ⟨k.tonic, k.mode⟩ (prog.map ofTwelve) =
      (Progression.pileOf pop k prog).map ofTwelve := by
  rw [Progression.pileOf_eq]
  exact Pile.pileOf_map _ _ _ (fun y x => by
    simp [waits, dep, Progression.waits, Progression.dep, ofTwelve, depRel_twelve]) prog

end ProgressionClock
