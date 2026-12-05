import Mathlib.Data.ZMod.Basic
import MusicConjectures.FundamentalDomains
import MusicConjectures.NoteGrid
import MusicConjectures.DomainConverse
import MusicConjectures.FoldedGraph
import MusicConjectures.GridSwaps
import MusicConjectures.LeafExchange
import MusicConjectures.LevelCheck
import MusicConjectures.PadsAndTriads
import MusicConjectures.PeriodicGraphs
import MusicConjectures.Quiver.Swap
import MusicConjectures.Quiver.TreeOfReps
import MusicConjectures.SevenHex
import MusicConjectures.SevenNotes
import MusicConjectures.StepsOneTwo
import MusicConjectures.StepsOneTwoGrid
import MusicConjectures.TreeLike
import MusicConjectures.TreeLikeNecessity
import MusicConjectures.TwelveNotes
import MusicConjectures.WeightedCount
import MusicConjectures.Backbite
import MusicConjectures.BackbiteNotes
import MusicConjectures.BackbiteStuck
import MusicConjectures.BackbiteTriads
import MusicConjectures.FairTriads
import MusicConjectures.FairClock
import MusicConjectures.VoiceTours
import MusicConjectures.VoiceToursData
import MusicConjectures.VoiceToursTwelve
import MusicConjectures.VoiceTurns

/-!
# MusicConjectures

Open problems from Left to Solve that touch music theory, worked on with Mathlib.

The music objects are written with Mathlib's structures, under the names Hearsight's core-Lean
spec (`MusicSpec`) already follows: a clock of `n` notes is `ZMod n`, transposition and inversion
make `DihedralGroup n`. A definition taken from `MusicSpec` keeps its name, and its docstring says
which file it comes from, so the two can be compared by hand.

One module per problem or family of problems, imported here. One exception: the count of 3487
regions on hexagonal pads (`MusicConjectures.TwelveHex`) has its own target,
`lake build TwelveHex`: its kernel checks take about 20 minutes and up to 18 GB.
-/
