import Mathlib.Data.ZMod.Basic
import MusicConjectures.FundamentalDomains
import MusicConjectures.NoteGrid
import MusicConjectures.DomainConverse
import MusicConjectures.FoldedGraph
import MusicConjectures.FoldedMatrixTree
import MusicConjectures.FoldedSerre
import MusicConjectures.GridSwaps
import KnownResults.Combinatorics.Graph.LeafExchange.Ends
import MusicConjectures.LevelCheck
import MusicConjectures.MultigraphBridge
import MusicConjectures.PadsAndTriads
import MusicConjectures.PeriodicGraphs
import MusicConjectures.Quiver.Swap
import MusicConjectures.Sandpile
import KnownResults.Quiver.TreeOfReps
import MusicConjectures.SevenHex
import MusicConjectures.SevenNotes
import MusicConjectures.StepsOneTwo
import MusicConjectures.StepsOneTwoGrid
import MusicConjectures.StepsOneTwoTrib
import MusicConjectures.StepsOneTwoTransfer
import KnownResults.Combinatorics.Graph.LeafExchange.Ends.TreeLike
import KnownResults.Combinatorics.Graph.LeafExchange.Ends.TreeLikeNecessity
import MusicConjectures.TwelveNotes
import MusicConjectures.WeightedCount
import MusicConjectures.Backbite
import MusicConjectures.Cayley
import MusicConjectures.NoteGraphs
import MusicConjectures.BackbiteNotes
import MusicConjectures.BackbiteStuck
import MusicConjectures.BackbiteTriads
import MusicConjectures.BackbiteKeys
import MusicConjectures.HamCycles
import MusicConjectures.BackbiteCycles
import MusicConjectures.HexTours
import MusicConjectures.TriadCycles
import MusicConjectures.FairTriads
import MusicConjectures.FairClock
import MusicConjectures.FairMoves
import MusicConjectures.FairCayley
import MusicConjectures.FairCayleyPaths
import MusicConjectures.FairCayleyAverage
import MusicConjectures.GreedyBaseBridge
import MusicConjectures.FairDihedralPaths
import MusicConjectures.FairDihedralMix
import MusicConjectures.FairDihedral
import MusicConjectures.FairDihedralMoves
import MusicConjectures.VoiceTours
import MusicConjectures.VoiceToursData
import MusicConjectures.VoiceToursTwelve
import MusicConjectures.VoiceToursTwelveFive
import MusicConjectures.VoiceToursTokens
import MusicConjectures.VoiceTurns
import MusicConjectures.FlipDistance
import MusicConjectures.HarmonySyntax
import MusicConjectures.HarmonyBase
import MusicConjectures.Progression
import MusicConjectures.Modes
import MusicConjectures.Metre
import MusicConjectures.Bass
import MusicConjectures.Colour
import MusicConjectures.Modulation
import MusicConjectures.Form
import MusicConjectures.Loops
import MusicConjectures.Pivots
import MusicConjectures.OrbitCover
import MusicConjectures.ModeMorphism
import MusicConjectures.FunctionalExpansion
import MusicConjectures.ChordVocabulary
import MusicConjectures.OrbitCoverLibrary
import MusicConjectures.HalfTonnetz
import MusicConjectures.CadentialSets
import MusicConjectures.NeutralDeformation
import MusicConjectures.ChordTypeCount
import MusicConjectures.CoverCategory
import MusicConjectures.NerveBetti
import MusicConjectures.TriadEquallySpaced
import MusicConjectures.TriadHalf
import MusicConjectures.TriadOneThree
import MusicConjectures.TriadRigidity
import MusicConjectures.TriadTheorem
import MusicConjectures.TriadThird
import MusicConjectures.SyntaxDCFL
import MusicConjectures.Pile
import MusicConjectures.ProgressionClock
import MusicConjectures.ProgressionTwelve
import MusicConjectures.RohrmeierGrammar
import MusicConjectures.Rohrmeier2011
import MusicConjectures.GrammarTree
import MusicConjectures.GrammarParse
import MusicConjectures.RohrmeierParse
import MusicConjectures.GrammarCNF
import MusicConjectures.RohrmeierRecognise
import MusicConjectures.GrammarWeight
import MusicConjectures.RohrmeierWeight
import MusicConjectures.Rohrmeier2011Weight
import MusicConjectures.GrammarViterbi
import MusicConjectures.GrammarOptimal
import MusicConjectures.RohrmeierExtension
import MusicConjectures.GrammarContext
import MusicConjectures.RohrmeierContext
import MusicConjectures.Rohrmeier2011To2020
import MusicConjectures.Steedman1984
import MusicConjectures.HarmTrace
import MusicConjectures.HarmonyClock
import MusicConjectures.FormClock
import MusicConjectures.EndingsByOrder
import MusicConjectures.LerdahlClock
import MusicConjectures.GreedyParse
import MusicConjectures.LoopRotation
import MusicConjectures.ClockByOrder
import MusicConjectures.LerdahlMore
import MusicConjectures.Ambiguity
import MusicConjectures.JazzClock
import MusicConjectures.GollinClock
import MusicConjectures.JazzRules
import MusicConjectures.NeutralThird
import MusicConjectures.LerdahlRegions
import MusicConjectures.MetreByOrder
import MusicConjectures.MetreGrid
import MusicConjectures.FormByOrder

/-!
# MusicConjectures

Open problems from Left to Solve that touch music theory, worked on with Mathlib.

The music objects are written with Mathlib's structures, under the names Hearsight's core-Lean
spec (`MusicSpec`) already follows: a note clock of `n` notes is `ZMod n`, transposition and inversion
make `DihedralGroup n`. A definition taken from `MusicSpec` keeps its name, and its docstring says
which file it comes from, so the two can be compared by hand.

One module per problem or family of problems, imported here. Two exceptions have their own
targets: the count of 3487 regions on hexagonal pads (`MusicConjectures.TwelveHex`,
`lake build TwelveHex`: its kernel checks take about 20 minutes and up to 18 GB), and backbites
on the hexagonal pads (`MusicConjectures.BackbiteHex`, `lake build BackbiteHex`: about 4 minutes
and 21 GB with its three check modules side by side).
-/
