module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Tactic.Ring.RingNF

/-!
# The graph of a set of moves between major and minor triads

On the note clock `ZMod n` (a note clock: the `n` notes of an equal division of the octave,
numbered round a circle), the major triad on `r` is `(r, false)` and the minor triad on `r` is
`(r, true)`. A move `x` joins the major triad on `r` to the minor triad on `r + x`; a set `S` of
moves gives a graph (`FairMoves.graph`: on 12 notes, P, L, R are the moves `{0, 4, 9}`).
`FairClock.lean` reads its three moves this way (`FairClock.triad_eq`), and
`FairDihedralMoves.lean` shows every such graph is fair (`FairMoves.fair_moves`).

Ours (no source).
-/

@[expose] public section

namespace FairMoves

section Graph

variable {n : ℕ} [NeZero n] (S : Finset (ZMod n))

/-- Major triad on `r` (`(r, false)`) to minor triad on `r + x` (`(r + x, true)`), `x ∈ S`. -/
def rel (u v : ZMod n × Bool) : Prop := u.2 = false ∧ v.2 = true ∧ v.1 - u.1 ∈ S

/-- The graph of the moves `S` on the major and minor triads of the note clock `ZMod n`. -/
def graph : SimpleGraph (ZMod n × Bool) := SimpleGraph.fromRel (rel S)

end Graph

end FairMoves
