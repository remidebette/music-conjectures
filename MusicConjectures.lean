import Mathlib.Data.ZMod.Basic
import MusicConjectures.Regions.FundamentalDomains
import MusicConjectures.Regions.NoteGrid
import MusicConjectures.Regions.DomainConverse
import MusicConjectures.Regions.FoldedGraph
import MusicConjectures.Regions.FoldedMatrixTree
import MusicConjectures.Regions.FoldedSerre
import MusicConjectures.Regions.GridSwaps
import KnownResults.Combinatorics.Graph.LeafExchange.Ends
import MusicConjectures.Regions.LevelCheck
import MusicConjectures.Regions.MultigraphBridge
import MusicConjectures.Regions.PadsAndTriads
import MusicConjectures.Regions.PeriodicGraphs
import MusicConjectures.Regions.Swap
import MusicConjectures.Chords.Sandpile
import KnownResults.Quiver.TreeOfReps
import MusicConjectures.Regions.SevenHex
import MusicConjectures.Regions.SevenNotes
import MusicConjectures.Regions.StepsOneTwo
import MusicConjectures.Regions.StepsOneTwoGrid
import MusicConjectures.Regions.StepsOneTwoTrib
import MusicConjectures.Regions.StepsOneTwoTransfer
import KnownResults.Combinatorics.Graph.LeafExchange.Ends.TreeLike
import KnownResults.Combinatorics.Graph.LeafExchange.Ends.TreeLikeNecessity
import MusicConjectures.Regions.TwelveNotes
import MusicConjectures.Regions.WeightedCount
import MusicConjectures.Paths.Backbite
import MusicConjectures.Paths.Cayley
import MusicConjectures.Paths.NoteGraphs
import MusicConjectures.Paths.BackbiteNotes
import MusicConjectures.Paths.BackbiteStuck
import MusicConjectures.Paths.BackbiteTriads
import MusicConjectures.Paths.BackbiteKeys
import MusicConjectures.Paths.HamCycles
import MusicConjectures.Paths.BackbiteCycles
import MusicConjectures.Paths.HexTours
import MusicConjectures.Paths.TriadCycles
import MusicConjectures.Paths.FairTriads
import MusicConjectures.Paths.FairClock
import MusicConjectures.Paths.FairMoves
import MusicConjectures.Paths.FairCayley
import MusicConjectures.Paths.FairCayleyPaths
import MusicConjectures.Paths.FairCayleyAverage
import MusicConjectures.Paths.GreedyBaseBridge
import MusicConjectures.Paths.FairDihedralPaths
import MusicConjectures.Paths.FairDihedralMix
import MusicConjectures.Paths.FairDihedral
import MusicConjectures.Paths.FairDihedralMoves
import MusicConjectures.VoiceLeading.VoiceTours
import MusicConjectures.VoiceLeading.VoiceToursData
import MusicConjectures.VoiceLeading.VoiceToursTwelve
import MusicConjectures.VoiceLeading.VoiceToursTwelveFive
import MusicConjectures.VoiceLeading.VoiceToursTokens
import MusicConjectures.VoiceLeading.VoiceTurns
import MusicConjectures.Chords.FlipDistance
import MusicConjectures.Grammar.HarmonySyntax
import MusicConjectures.Harmony.HarmonyBase
import MusicConjectures.Harmony.Progression
import MusicConjectures.Harmony.Modes
import MusicConjectures.Metre.Metre
import MusicConjectures.Harmony.Bass
import MusicConjectures.Harmony.Colour
import MusicConjectures.Harmony.Modulation
import MusicConjectures.Metre.Form
import MusicConjectures.Harmony.Loops
import MusicConjectures.Harmony.Pivots
import MusicConjectures.Chords.OrbitCover
import MusicConjectures.Harmony.ModeMorphism
import MusicConjectures.Grammar.FunctionalExpansion
import MusicConjectures.Harmony.ChordVocabulary
import MusicConjectures.Chords.OrbitCoverLibrary
import MusicConjectures.Microtonal.HalfTonnetz
import MusicConjectures.Harmony.CadentialSets
import MusicConjectures.Microtonal.NeutralDeformation
import MusicConjectures.Chords.ChordTypeCount
import MusicConjectures.Chords.CoverCategory
import MusicConjectures.Chords.NerveBetti
import MusicConjectures.Chords.TriadEquallySpaced
import MusicConjectures.Chords.TriadHalf
import MusicConjectures.Chords.TriadOneThree
import MusicConjectures.Chords.TriadRigidity
import MusicConjectures.Chords.TriadTheorem
import MusicConjectures.Chords.TriadThird
import MusicConjectures.Grammar.SyntaxDCFL
import MusicConjectures.Harmony.Pile
import MusicConjectures.Harmony.ProgressionClock
import MusicConjectures.Harmony.ProgressionTwelve
import MusicConjectures.Grammar.RohrmeierGrammar
import MusicConjectures.Grammar.Rohrmeier2011
import MusicConjectures.Grammar.GrammarTree
import MusicConjectures.Grammar.GrammarParse
import MusicConjectures.Grammar.RohrmeierParse
import MusicConjectures.Grammar.GrammarCNF
import MusicConjectures.Grammar.RohrmeierRecognise
import MusicConjectures.Grammar.GrammarWeight
import MusicConjectures.Grammar.RohrmeierWeight
import MusicConjectures.Grammar.Rohrmeier2011Weight
import MusicConjectures.Grammar.GrammarViterbi
import MusicConjectures.Grammar.GrammarOptimal
import MusicConjectures.Grammar.RohrmeierExtension
import MusicConjectures.Grammar.GrammarContext
import MusicConjectures.Grammar.RohrmeierContext
import MusicConjectures.Grammar.Rohrmeier2011To2020
import MusicConjectures.Grammar.Steedman1984
import MusicConjectures.Grammar.HarmTrace
import MusicConjectures.Harmony.HarmonyClock
import MusicConjectures.Metre.FormClock
import MusicConjectures.Harmony.EndingsByOrder
import MusicConjectures.Harmony.LerdahlClock
import MusicConjectures.Grammar.GreedyParse
import MusicConjectures.Harmony.LoopRotation
import MusicConjectures.Harmony.ClockByOrder
import MusicConjectures.Harmony.LerdahlMore
import MusicConjectures.Grammar.Ambiguity
import MusicConjectures.Harmony.JazzClock
import MusicConjectures.Harmony.GollinClock
import MusicConjectures.Harmony.JazzRules
import MusicConjectures.Microtonal.NeutralThird
import MusicConjectures.Harmony.LerdahlRegions
import MusicConjectures.Metre.MetreByOrder
import MusicConjectures.Metre.MetreGrid
import MusicConjectures.Metre.FormByOrder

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
