module

public import PaperLibDropped.Combinatorics.Additive.SpectralSet.Cyclic
public import PaperLibDropped.Combinatorics.Additive.SpectralSet.Defs
public import PaperLibDropped.Combinatorics.Additive.SpectralSet.Fourier
public import PaperLibDropped.Combinatorics.Additive.SpectralSet.PGroup
public import PaperLibDropped.Combinatorics.Additive.SpectralSet.Squarefree
public import PaperLibDropped.Combinatorics.Digraph.CayleyIsomorphism.CyclicCI
public import PaperLibDropped.Combinatorics.Digraph.CayleyIsomorphism.ExtendedDihedral
public import PaperLibDropped.Combinatorics.Digraph.CayleyIsomorphism.ExtendedDihedralBlocks
public import PaperLibDropped.Combinatorics.Digraph.CayleyIsomorphism.ExtendedDihedralPrime
public import PaperLibDropped.Combinatorics.Digraph.CayleyIsomorphism.ExtendedDihedralThree
public import PaperLibDropped.Combinatorics.Digraph.CayleyIsomorphism.Primary
public import PaperLibDropped.Combinatorics.Digraph.CayleyIsomorphism.SmallGroups
public import PaperLibDropped.Combinatorics.IntegerTiling.CofiberShift
public import PaperLibDropped.Combinatorics.IntegerTiling.FiberAssignment
public import PaperLibDropped.Combinatorics.IntegerTiling.JointTiling.AmenableSaturation
public import PaperLibDropped.Combinatorics.IntegerTiling.JointTiling.Defs
public import PaperLibDropped.Combinatorics.IntegerTiling.JointTiling.Dilation
public import PaperLibDropped.Combinatorics.IntegerTiling.JointTiling.FullPeriodicity
public import PaperLibDropped.Combinatorics.IntegerTiling.SaturatingSet
public import PaperLibDropped.Combinatorics.SimpleGraph.ForwardingIndex.Circulant
public import PaperLibDropped.Combinatorics.SimpleGraph.ForwardingIndex.PropertyStar
public import PaperLibDropped.Combinatorics.SimpleGraph.ForwardingIndex.Routing
public import PaperLibDropped.Combinatorics.SimpleGraph.HamiltonDecomposition.Subdivision
public import PaperLibDropped.Combinatorics.SimpleGraph.HamiltonDecomposition.ValencyRegular
public import PaperLibDropped.Combinatorics.SimpleGraph.HamiltonDecomposition.Walecki
public import PaperLibDropped.Combinatorics.Words.BalancedFrequency
public import PaperLibDropped.Combinatorics.Words.StandardSequence
public import PaperLibDropped.Combinatorics.Words.Trapezoidal

/-!
# Copies of code PaperLib dropped that nothing here uses yet

The copies of `PaperLibDropped/` (from PaperLib's `v4.36.0` tag, Apache-2.0; AI-written and
agent-reviewed) that no module of this repository imports: kept for later use (the table of
`PaperLibDropped/README.md` says what for), out of the default target so that CI neither builds
nor checks them. Build them with `lake build PaperLibDroppedUnused`. A module that starts using
one imports it directly; move it then to `PaperLibDropped.lean`.
-/
