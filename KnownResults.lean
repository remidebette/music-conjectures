import KnownResults.Combinatorics.Additive.HexachordTheorem
import KnownResults.Combinatorics.Additive.IntervalVector
import KnownResults.Analysis.Fourier.ZModHexachord
import KnownResults.Combinatorics.Graph.LeafExchange
import KnownResults.Combinatorics.Graph.LeafExchange.Ends
import KnownResults.Combinatorics.Graph.LeafExchange.Lovasz
import KnownResults.Combinatorics.Graph.LeafExchange.TreeLike
import KnownResults.Combinatorics.Graph.LeafExchange.BroersmaLi
import KnownResults.Combinatorics.Graph.LeafExchange.Ends.TreeLike
import KnownResults.Combinatorics.Graph.LeafExchange.Ends.TreeLikeNecessity
import KnownResults.Combinatorics.Graph.Serre.TreeOfReps
import KnownResults.Combinatorics.Graph.Serre.TreeOfReps.Lift
import KnownResults.Quiver.TreeOfReps
import KnownResults.Analysis.Fourier.ZModPeriodicSet
import KnownResults.Combinatorics.Additive.VuzaCanonSeventyTwo
import KnownResults.Combinatorics.MaximallyEven.Characterisation
import KnownResults.Combinatorics.MaximallyEven.Uniqueness
import KnownResults.Combinatorics.MaximallyEven.Myhill
import KnownResults.Combinatorics.MaximallyEven.Generated
import KnownResults.GroupTheory.SpecificGroups.NeoRiemannian
import KnownResults.GroupTheory.SpecificGroups.ChordDuality
import KnownResults.GroupTheory.SpecificGroups.UniformTriadic
import KnownResults.Combinatorics.MaximallyEven.IntervalContent
import KnownResults.Combinatorics.MaximallyEven.Count
import KnownResults.Combinatorics.MaximallyEven.CountSets
import KnownResults.Combinatorics.Polymatroid.GreedyVertices
import KnownResults.Combinatorics.VoiceLeading.SortedMatching
import KnownResults.Combinatorics.VoiceLeading.Transposition
import KnownResults.Combinatorics.VoiceLeading.Rotations
import KnownResults.Combinatorics.VoiceLeading.EvenTransposition
import KnownResults.Combinatorics.VoiceLeading.DominantResolution
import KnownResults.Combinatorics.Graph.PLRHamiltonianCycles
import KnownResults.Combinatorics.Enumerative.TransferMatrix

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
