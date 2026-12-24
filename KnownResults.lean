module

public import KnownResults.Combinatorics.Additive.DifferenceBasis
public import KnownResults.Combinatorics.Additive.BabaiSosSidon
public import KnownResults.Combinatorics.Additive.SidonGreedy
public import KnownResults.Combinatorics.Additive.SidonCubeRoot
public import KnownResults.Combinatorics.Additive.SidonNoteClock
public import KnownResults.Combinatorics.Additive.SidonLargeSubgroup
public import KnownResults.Combinatorics.Additive.SidonCubes
public import KnownResults.Combinatorics.Additive.SidonBox
public import KnownResults.Combinatorics.Additive.SidonWittTwo
public import KnownResults.Combinatorics.Additive.SidonClocksOfFour
public import KnownResults.Combinatorics.Graph.CirculantDistance
public import KnownResults.Combinatorics.Graph.CirculantCokernel
public import KnownResults.LinearAlgebra.Matrix.CompanionCokernel
public import KnownResults.Computability.OmegaAutomata.Defs
public import KnownResults.Computability.OmegaAutomata.ParityHierarchy
public import KnownResults.Computability.OmegaAutomata.UltimatelyPeriodic
public import KnownResults.Computability.OmegaAutomata.UniformPositional
public import KnownResults.Computability.OmegaAutomata.ParityCycles
public import KnownResults.Computability.OmegaAutomata.LatestAppearance
public import KnownResults.Computability.OmegaAutomata.MullerToParity
public import KnownResults.Combinatorics.Additive.SubsetSumEquidist
public import KnownResults.Analysis.Fourier.ZModHexachord
public import KnownResults.FieldTheory.Finite.FewSlopes
public import KnownResults.RingTheory.ZMod.DifferencesUpToMultipliers
public import KnownResults.RingTheory.Regular.LinkageTwo
public import KnownResults.Analysis.Fourier.ZModCirculant
public import KnownResults.Combinatorics.Enumerative.ChordNecklaces
public import KnownResults.Combinatorics.Graph.LeafExchange
public import KnownResults.Combinatorics.Graph.LeafExchange.Ends
public import KnownResults.Combinatorics.Graph.LeafExchange.Lovasz
public import KnownResults.Combinatorics.Graph.LeafExchange.TreeLike
public import KnownResults.Combinatorics.Graph.LeafExchange.BroersmaLi
public import KnownResults.Combinatorics.Graph.LeafExchange.Ends.TreeLike
public import KnownResults.Combinatorics.Graph.LeafExchange.Ends.TreeLikeNecessity
public import KnownResults.Combinatorics.Graph.Serre.TreeOfReps
public import KnownResults.Combinatorics.Graph.Serre.TreeOfReps.Lift
public import KnownResults.Quiver.TreeOfReps
public import KnownResults.Analysis.Fourier.ZModPeriodicSet
public import KnownResults.Combinatorics.MaximallyEven.Characterisation
public import KnownResults.Combinatorics.MaximallyEven.Fourier
public import KnownResults.Combinatorics.MaximallyEven.TwoGap
public import KnownResults.Combinatorics.MaximallyEven.Uniqueness
public import KnownResults.Combinatorics.MaximallyEven.Myhill
public import KnownResults.Combinatorics.MaximallyEven.Generated
public import KnownResults.GroupTheory.SpecificGroups.NeoRiemannian
public import KnownResults.GroupTheory.SpecificGroups.ChordDuality
public import KnownResults.GroupTheory.SpecificGroups.UniformTriadic
public import KnownResults.GroupTheory.SpecificGroups.CyclicMulAut
public import KnownResults.GroupTheory.GroupAction.LimitedTransposition
public import KnownResults.GroupTheory.FiniteAbelian.IndexPrimeOneBox
public import KnownResults.Combinatorics.MaximallyEven.IntervalContent
public import KnownResults.Combinatorics.MaximallyEven.Count
public import KnownResults.Combinatorics.MaximallyEven.CountSets
public import KnownResults.Combinatorics.MaximallyEven.Mechanical
public import KnownResults.Combinatorics.MaximallyEven.Preimage
public import KnownResults.Combinatorics.MaximallyEven.IndicatorWord
public import KnownResults.Combinatorics.MaximallyEven.Variety
public import KnownResults.Combinatorics.MaximallyEven.Complement
public import KnownResults.Combinatorics.MaximallyEven.Supersets
public import KnownResults.Combinatorics.Polymatroid.GreedyVertices
public import KnownResults.Combinatorics.VoiceLeading.SortedMatching
public import KnownResults.Combinatorics.VoiceLeading.Transposition
public import KnownResults.Combinatorics.VoiceLeading.Rotations
public import KnownResults.Combinatorics.VoiceLeading.EvenTransposition
public import KnownResults.Combinatorics.VoiceLeading.DominantResolution
public import KnownResults.Combinatorics.Graph.PLRHamiltonianCycles
public import KnownResults.Combinatorics.Graph.BrickHamiltonian
public import KnownResults.Combinatorics.Graph.HoneycombContacts
public import KnownResults.Combinatorics.Graph.ArcTransitiveHaar
public import KnownResults.Combinatorics.Graph.DihedralHamiltonian
public import KnownResults.Combinatorics.Graph.SpanningTreeDivisibility
public import KnownResults.Combinatorics.Enumerative.TransferMatrix
public import KnownResults.NumberTheory.OrbitSum
public import KnownResults.NumberTheory.ShortCyclotomicSum
public import KnownResults.GroupTheory.SpecificGroups.ZModCayleyPrime
public import KnownResults.Probability.HiddenMarkovModel.Backward
public import KnownResults.Probability.HiddenMarkovModel.Viterbi
public import KnownResults.Probability.HiddenMarkovModel.Posterior
public import KnownResults.Probability.HiddenMarkovModel.Symmetry
public import KnownResults.Probability.HiddenMarkovModel.BaumWelch
public import KnownResults.Probability.SignalDetection.LikelihoodRatio
public import KnownResults.Probability.SignalDetection.MatchedFilterTest
public import KnownResults.Probability.SignalDetection.MatchedFilterDeflection
public import KnownResults.Probability.SignalDetection.GaussianROC
public import KnownResults.Probability.SignalDetection.PhaseMaximum
public import KnownResults.Probability.SignalDetection.PhaseAverage

/-!
# KnownResults

Results that are already in the literature (a book, a paper) and were not found in Lean, written
so that each could be offered to a library later (Tau Ceti first; `notes/known/README.md` lists
them with their sources, their state and where each could go).

Kept apart from `MusicConjectures` (the open problems and what is ours) by three rules:

* a file here imports Mathlib and Tau Ceti only: never PaperLib (AI-written, and Tau Ceti cannot
  depend on it), never `KnownResultsPaperLib` (known results built on PaperLib, the third
  library), never `MusicConjectures`. Both of those may import `KnownResults`;
* one result (or one small family) per file, in the folder of its field as Mathlib names it
  (`Quiver/`, `Combinatorics/`, `GroupTheory/`), with Mathlib's names and shapes;
* the module docstring names the source with pages, and says what differs from the source's
  statement.
-/

@[expose] public section
