# PaperLibDropped: copies of code PaperLib dropped

At release v4.37.0, PaperLib (google-deepmind/formal-papers) kept only the modules its papers
import (commit `658b2fbcb5`, "Filter unused PaperLib modules"). Its maintainers reinstated, on main
(commit `c7d2ccac22`, which `lakefile.toml` pins until the next release tag), the modules this
repository imported, except `Computability/ContextFree/Weighted.lean`.

This library holds copies from the `v4.36.0` tag (Apache-2.0; AI-written and agent-reviewed), each
file naming its source in a comment after `module`. They are copied whole, except
`Weighted.lean`, trimmed to what we use; the only changes are imports and fixes for Lean 4.37
(renamed or deprecated Mathlib lemmas, a moved Tau Ceti module). A file here imports only
PaperLib, Tau Ceti, Mathlib and other files here (CI checks).

Only the copies our libraries use are in the default target, through `PaperLibDropped.lean`:
`Weighted`, `CayleyEdgeHamiltonian` and `SturmianRotation` (they import no other file here), and
`scripts/CheckAxioms.lean` checks them. The other 28, kept for later use, are in the on-demand
target `PaperLibDroppedUnused` (`PaperLibDroppedUnused.lean`): CI neither builds nor checks them
(they cost about 160 s of build on one core, plus 140 s for 63 PaperLib modules only they
import). Build them with `lake build PaperLibDroppedUnused`; a module that starts using one moves
it from `PaperLibDroppedUnused.lean` to `PaperLibDropped.lean`. **Delete a file as soon as PaperLib, Tau Ceti or Mathlib has its content**, and point
its users there.

Before a dropped module was copied, the current libraries were searched for a counterpart; these
were not copied because one exists: `IntegerTiling/NewmanTijdeman` (PaperLib
`IntegerTiling/Periodicity`, `Tijdeman`), `HiddenMarkovChain/Basic` (Tau Ceti
`Probability/HiddenMarkovModel`), `MatrixTree/EulerianTrails` (Tau Ceti
`Combinatorics/Network/Eulerian/BEST`), `Words/Balanced` (PaperLib `Words/AbelianBalance`,
`SturmianWords`), `Sandpile/Dynamics` (PaperLib `Sandpile/Abelian`).

| File (under `PaperLibDropped/`) | Lines | What it is for |
|---|---|---|
| `Computability/ContextFree/Weighted.lean` | 47 | weights of derivations of a context-free grammar; used by `MusicConjectures/Grammar/GrammarWeight.lean` |
| `Combinatorics/Additive/SpectralSet/{Defs, Fourier, Cyclic, Squarefree, PGroup}.lean` | 2,848 | Fuglede's conjecture on finite abelian groups: spectral sets of `ZMod N` and cyclotomic divisibility, Łaba's prime-order theorem, tiles are spectral when `N` is square-free, the p-group conjecture; for rhythmic canons. Unused: PaperLib's current release already has the stronger tile ⇒ spectral result (`ZMod.IsTiling.satisfiesT2_of_card_primeFactors_gcd_le_two` with `ZMod.IsTiling.isSpectral_of_satisfiesT2`, used by `SpectralCanons.lean`) |
| `Combinatorics/IntegerTiling/{SaturatingSet, CofiberShift, FiberAssignment}.lean` | 3,018 | saturating sets, cofibred structures and fibre assignments of tilings of `ZMod M` (Łaba–Londner); for canons whose period has three prime factors |
| `Combinatorics/IntegerTiling/JointTiling/{Defs, AmenableSaturation, Dilation, FullPeriodicity}.lean` | 3,744 | joint co-tilings of abelian groups and of `ℤ^d`, their dilation and periodicity; toward canons in which several rhythms tile together |
| `Combinatorics/Digraph/CayleyIsomorphism/{CyclicCI, Primary, SmallGroups, ExtendedDihedral, ExtendedDihedralBlocks, ExtendedDihedralThree, ExtendedDihedralPrime}.lean` | 6,803 | the CI property of `C_8`, `C_9`, `C_18`, of small and primary groups, and of extended dihedral groups; for chord classes on note clocks that are not of prime size (`PrimeChords`, the BCI files) |
| `Combinatorics/SimpleGraph/CayleyEdgeHamiltonian.lean` | 1,120 | every edge of a connected Cayley graph of a finite abelian group lies in a Hamiltonian cycle; grids and cylinders are Hamiltonian; used by `MusicConjectures/Paths/NoteGraphs.lean` (every step of a note graph lies in a tour) |
| `Combinatorics/SimpleGraph/HamiltonDecomposition/{Walecki, ValencyRegular, Subdivision}.lean` | 2,960 | Walecki's Hamilton decompositions of complete graphs, two-cycle decompositions of 4-regular graphs; for `HexTours` and the Alspach note |
| `Combinatorics/Words/{SturmianRotation, BalancedFrequency, StandardSequence, Trapezoidal}.lean` | 3,436 | Sturmian words as rotation codings, Hubert's frequency lemma, standard sequences and central words, trapezoidal words; `SturmianRotation` used by `KnownResultsPaperLib/Combinatorics/Words/RotationSturmian.lean`; for maximally even scales and Christoffel words (`ChristoffelScales`) |
| `Combinatorics/SimpleGraph/ForwardingIndex/{PropertyStar, Routing, Circulant}.lean` | 3,126 | circulant graphs as additive Cayley graphs, their distances and routings; for distances on note graphs |

27,102 lines in all. Used today, and in the default target: `Weighted.lean` (47 lines),
`CayleyEdgeHamiltonian.lean` and `SturmianRotation.lean`.
