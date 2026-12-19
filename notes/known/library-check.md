# Library check: PaperLib and Tau Ceti past our pins

Our pins are the v4.36.0 releases (PaperLib, and through it Mathlib, Tau Ceti and cslib). This
note lists what the main branches of PaperLib and Tau Ceti hold beyond those pins that touches
this repository: what a pin move would break, what we could use, and where our results fit.
Nothing here has been offered anywhere.

## Found at our pins (PaperLib v4.36.0), now used or cited

| PaperLib | Ours | What was done |
|---|---|---|
| `ZMod.isSpectral_of_satisfiesT1_satisfiesT2`, `ZMod.IsTiling.isSpectral_of_satisfiesT2` (`Analysis/Fourier/SpectralMeasure/TileSpectrum.lean`): Łaba 2002, Thm 1.5(i) | `LabaSpectral` (`KnownResultsPaperLib/Combinatorics/Additive/TilingCanons.lean`) | proved from it (`labaSpectral`, bridge `isSpectral_iff_zmod_isSpectral`) |
| `Finset.addDiffCount_compl_self_add_two_mul_card` (`Combinatorics/DifferenceSet/Supplementary.lean`), any finite additive group | `Finset.addConvolution_neg_compl_add` (`KnownResultsPaperLib/Combinatorics/Additive/HexachordTheorem.lean`) | used: ours is PaperLib's identity restated on Mathlib's `addConvolution`; the file moved to `KnownResultsPaperLib` |
| `PaperLib.GeneralizedPermutahedron.basePolyhedron_eq_convexHull_greedyVertex` (`Combinatorics/Polytope/GeneralizedPermutahedron/Vertices.lean`), supermodular, over `ℝ` | `BasePolytope.mem_convexHull_greedy` (`KnownResults/Combinatorics/Polymatroid/GreedyVertices.lean`), submodular, any linearly ordered field | cited there |
| `ZMod.dft_periodicAutocorr` (`Combinatorics/LegendrePair/Autocorrelation.lean`), Wiener–Khinchin on `ZMod ℓ` | `ZMod.dft_addConvolution_neg_self` (`KnownResults/Analysis/Fourier/ZModHexachord.lean`), the one-set Lewin lemma | cited there |

## PaperLib main (commit 5db6070): three of our imports are gone

A pin move to a release after that commit needs these swaps:

| Our import | Used in | Replacement on PaperLib main |
|---|---|---|
| `PaperLib.Combinatorics.MatrixTree.Multigraph` | `MusicConjectures/Regions/FoldedMatrixTree.lean` | `Graph.det_reducedLaplacian_one` in `ElectricalNetwork/SpanningTrees.lean` |
| `PaperLib.Combinatorics.SimpleGraph.HamiltonDecomposition.Basic` | `MusicConjectures/Paths/HexTours.lean` | `SimpleGraph/CycleDecomposition` (`HasHDecomposition`) |
| `PaperLib.Combinatorics.SimpleGraph.HypercubeGray` | `MusicConjectures/VoiceLeading/VoiceTours.lean` | none: copy the helper we use into our file |

## Tau Ceti main (not at our pin)

- The matrix-tree theorem: `SimpleGraph.det_submatrix_lapMatrix_eq_numSpanningTrees`.
- Centralizers: `TauCeti.MulAction.centralizer_range_toPermHom_eq_range_of_smulCommClass` and
  `Subgroup.eq_one_of_mem_centralizer_of_apply_eq`, close to the general lemmas of
  `KnownResults/GroupTheory/SpecificGroups/NeoRiemannian.lean` and `ChordDuality.lean`
  (`Equiv.Perm.eq_of_commute_of_apply_eq`, `Equiv.Perm.centralizer_range_eq_of_commute`).
- Cayley graphs: `connected_mulCayley_iff` and Sabidussi's theorem.

When the pins move, these are to be compared with ours before anything of ours is offered.

## Openings on the Tau Ceti roadmap

- `LaplacianSpectraAndSpanningTrees`, Layer 4.1: `nat_card_criticalGroup` (the order of the
  sandpile group is the number of spanning trees) is still `sorry`. PaperLib has it
  (`Connected.natCard_criticalGroup_eq_spanningTreeCount`, see the sandpile row of
  [README.md](README.md)); a Mathlib and Tau Ceti proof is what is missing.
- `MatroidOptimization`, 4.3 (base polytope): untouched. Our
  `KnownResults/Combinatorics/Polymatroid/GreedyVertices.lean` (Mathlib and Tau Ceti only) fits it.

Offering either is the maintainer's decision.

## General group lemmas found nowhere else

General lemmas on finite abelian groups proved in `MusicConjectures/` for the sandpile groups, found neither in Mathlib nor in Tau Ceti nor in PaperLib at our pins.

| Declaration | File | Statement |
|---|---|---|
| `AddCommGroup.card_torsionBy_prod` | `MusicConjectures/Chords/SandpileUlm.lean` | The number of elements of `A × B` killed by `n` is the product of those of `A` and `B`; it would sit next to Tau Ceti's `AddSubgroup.torsionByPiEquiv` |
| `AddCommGroup.card_ulmSubgroup_mul_card_torsionBy` | `MusicConjectures/Chords/SandpileUlm.lean` | For a finite abelian `G`, `#(p^k G ∩ G[p]) · #G[p^k] = #G[p^(k+1)]`: the Ulm counts in general form, for PaperLib's `PrimaryUlm` area |
| `AddCommGroup.ulmInvariant_eq_of_card_torsionBy_eq` | `MusicConjectures/Chords/SandpileUlm.lean` | Two finite abelian groups with as many elements killed by `p^j`, for every `j`, have the same Ulm–Kaplansky invariants at `p` (PaperLib's `PrimaryUlm` area) |

Offering any of them is the maintainer's decision.
