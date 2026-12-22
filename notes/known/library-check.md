# Library check: PaperLib and Tau Ceti past our pins

This note was written against the v4.36.0 releases (PaperLib, and through it Mathlib, Tau Ceti
and cslib). Since the move to Lean 4.37 our pin is a commit of PaperLib's main branch until its
next release tag, with Mathlib and Tau Ceti at the versions it fixes; PaperLib no longer brings
cslib. The note lists what the main branches of PaperLib and Tau Ceti held beyond the v4.36.0 pins
that touches this repository: what a pin move would break, what we could use, and where our results fit.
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

A comparison of the general group-theory helpers under our Schur ring, circulant,
neo-Riemannian and `ZMod` files with Mathlib, PaperLib, Tau Ceti and AxiomMath/CFSG (by name and
statement search; CFSG was not downloaded) found the following with no counterpart. They are
small lemmas that could be offered upward on their own, separately from the results they serve.

| Declaration | File | Statement |
|---|---|---|
| `IsCyclic.exists_mulAut_apply_eq` | `KnownResults/GroupTheory/SpecificGroups/CyclicMulAut.lean` | in a finite cyclic group, two elements of the same order are exchanged by an automorphism |
| `IsCyclic.mem_zpowers_iff_orderOf_dvd` | same file | in a cyclic group, `y` is a power of `x` exactly when its order divides that of `x` |
| `IsCyclic.mulAut_mem_zpowers` | same file | an automorphism of a cyclic group sends `x` to a power of `x` |
| `IsCyclic.exists_injective_complex` | same file | a finite cyclic group has an injective character into `ℂ` |
| `IsCyclic.exists_mulAut_fix`, `IsCyclic.exists_mulAut_pow` (were `Algebra.SchurRing.exists_mulAut_fix`, `exists_mulAut_pow`) | same file | automorphisms of a cyclic group fixing a subgroup of coprime order, or acting on it as a given power |
| `IsCyclic.coprime_card_of_inf_eq_bot` (was `Algebra.SchurRing.coprime_card_of_inf_eq_bot`) | same file | in a finite cyclic group, two subgroups that meet in `1` have coprime orders (Mathlib has the converse in any group, `Subgroup.inf_eq_bot_of_coprime`) |
| `pow_zmod_val_mul`, `pow_zmod_val_one` (were `Algebra.SchurRing.pow_val_mul`, `pow_val_one`, on units only) | same file | in any monoid, `x ^ (a * b).val = (x ^ a.val) ^ b.val` and `x ^ (1 : ZMod (orderOf x)).val = x` for residues modulo the order of `x` |
| `centralizer_range_eq_of_commute` | `KnownResults/GroupTheory/SpecificGroups/ChordDuality.lean` | two commuting transitive actions are each other's centralizer, with no finiteness (PaperLib's `eq_centralizer_of_isPretransitive_of_le_centralizer` asks for a finite faithful action) |
| `one_add_pow_of_mul_self` | `KnownResults/RingTheory/ZMod/DifferencesUpToMultipliers.lean` | `(1 + z) ^ s = 1 + s * z` when `z * z = 0` |

The cyclic-group lemmas above were moved out of the PaperLib-dependent Schur ring files into
`KnownResults/GroupTheory/SpecificGroups/CyclicMulAut.lean` (Mathlib only), with the helpers they
need (`IsCyclic.mem_of_orderOf_dvd_card`, `Subgroup.eq_one_of_mem_zpowers_of_coprime`,
`Subgroup.eq_of_mul_eq_mul_of_coprime`), so they can be offered on their own. AxiomMath/CFSG holds
no file whose copy would remove more lines than it adds.

General lemmas on finite abelian groups proved in `MusicConjectures/` for the sandpile groups, found neither in Mathlib nor in Tau Ceti nor in PaperLib at our pins.

| Declaration | File | Statement |
|---|---|---|
| `AddCommGroup.card_torsionBy_prod` | `MusicConjectures/Chords/SandpileUlm.lean` | The number of elements of `A × B` killed by `n` is the product of those of `A` and `B`; it would sit next to Tau Ceti's `AddSubgroup.torsionByPiEquiv` |
| `AddCommGroup.card_ulmSubgroup_mul_card_torsionBy` | `MusicConjectures/Chords/SandpileUlm.lean` | For a finite abelian `G`, `#(p^k G ∩ G[p]) · #G[p^k] = #G[p^(k+1)]`: the Ulm counts in general form, for PaperLib's `PrimaryUlm` area |
| `AddCommGroup.ulmInvariant_eq_of_card_torsionBy_eq` | `MusicConjectures/Chords/SandpileUlm.lean` | Two finite abelian groups with as many elements killed by `p^j`, for every `j`, have the same Ulm–Kaplansky invariants at `p` (PaperLib's `PrimaryUlm` area) |

Offering any of them is the maintainer's decision.

## cslib-frontier's CYK recogniser against `GrammarCNF`

cslib-frontier (commit 96b06e67) has a proved CYK recogniser for any Mathlib
`ContextFreeGrammar`, `Cslib.Algorithms.Lean.CYK.cykRecognize` with `cykRecognize_eq_true_iff`
(only the standard axioms). A version of `MusicConjectures/Grammar/GrammarCNF.lean` that defined
`recognise` as `cykRecognize (grammarOf rhs s₀)` built (about 45 lines instead of about 700), but
it is far too slow under `#eval`, where the demo scripts use the recogniser:

| Run (`lean` on the file, this PC) | Our table (`GrammarCNF` on main) | `cykRecognize` |
|---|---|---|
| `scripts/SteedmanHarmTraceDemo.lean`, whole | 4.7 s, 773 MB | stopped after 95 min of CPU |
| Steedman core, example (1) alone, the conversion to normal form computed once | — | not done after 7 min |
| `scripts/RohrmeierParseDemo.lean`, recogniser part | 2045 s, 802 MB | not run |

The grammar of Steedman's core has 960 rules over 480 nonterminals; the conversion to a proper
grammar is quick (no nullable symbol), so the time goes into `cyk` itself: its table is a chain of
closures (`setCell`), each lookup walks it, and each cell scans every rule of the normal form.
`GrammarCNF.lean` stays as it is: its correctness proof is what makes the evaluated table
trustworthy. A faster recogniser in cslib-frontier (an array table) would let us replace it.

## What cslib-frontier could replace (commit 96b06e67)

Each topic of the known-result libraries and of `MusicConjectures/` that cslib-frontier (with
cslib) also covers, checked statement by statement:

| Topic | Ours | cslib-frontier | Outcome |
|---|---|---|---|
| Chomsky–Schützenberger representation | `KnownResultsPaperLib/Computability/ChomskySchutzenberger.lean` (464 lines, on PaperLib) | `Cslib.Language.isContextFree_iff_exists_dyckLanguage_inf_isRegular` | ours deleted (about 450 lines); `Language.isRegular_ne_nil` (13 lines) moved to `Shamir.lean` |
| Parity games, positional determinacy | finite arenas, through PaperLib (#168) | `Cslib.Automata.Omega.ParityGame.positional_determinacy_of_prio_le`, any arena | used: roadmap 1.2 and 2.2 on every arena (`KnownResultsCslib/`) |
| CYK recognition | `MusicConjectures/Grammar/GrammarCNF.lean` | `Cslib.Algorithms.Lean.CYK.cykRecognize` | kept: theirs is far too slow under `#eval` (section above) |
| Minimal DFA | `KnownResultsCslib/Computability/MinimalDFA.lean` (189 lines; 250 when it was in `KnownResults`) | `CslibFrontier/Foundations/Computability/MyhillNerodeMinimalDFAAndSyntacticMonoid.lean`, also on Mathlib's `DFA`: reachable reduced automata for one language are uniquely isomorphic (`existsUnique_iso_of_accepts_eq`, `existsUnique_iso_toDFA`), the state-count bound (`card_le_of_isReachable_isReduced`), `isReachable_toDFA`, `isReduced_toDFA` | same results (an earlier version of this note said another framework, wrongly); moved to `KnownResultsCslib` and built on them; ours keeps `IsMinimal`, its characterisation and the statements as a renaming of states |
| Pumping lemma, `aⁿbⁿcⁿ` | `KnownResultsPaperLib/Computability/ContextFreePumping.lean`, `NotContextFreeABC.lean` | `Cslib.ForMathlib.Language.IsContextFree.pumping_lemma` (constant at least 1, words of length at least `p`), `not_isContextFree_anbncn` (any three letters, `n ≥ 1`) in `Computability/Languages/ContextFreePumping.lean` | theirs more general, but `n ≥ 1` where ours takes `n ≥ 0`; kept on PaperLib: their `ContextFreePumping` imports `LanguageHom`, whose `Language.subst` and `Language.mem_subst` clash with our `ContextFreeSubstitution`, and `ContextFreeNotClosed` (on PaperLib) uses ours |
| Term rewriting, Viterbi | `KnownResults/` and `MusicConjectures/` | present, in another framework (other types, other statements) | kept: a bridge would save nothing |
| Circulant graphs as Cayley graphs | `MusicConjectures/Paths/NoteGraphs.lean` | not in cslib-frontier; Tau Ceti has `TauCeti.circulantGraph_eq_addCayley` (`Combinatorics/SimpleGraph/Cayley/Constructions.lean`) | used: ours deleted |
| Weighted grammars, Varshamov–Tenengolts codes, Sturmian words, necklaces, chip-firing, difference sets | `KnownResults*/`, `MusicConjectures/` | no counterpart | kept |

`PaperLibDropped/Computability/ContextFree/Weighted.lean` stays where it is: it is a credited copy of
PaperLib code, kept apart so it can be deleted when PaperLib, Tau Ceti or Mathlib has it again, and
folding it into `MusicConjectures/Grammar/GrammarWeight.lean` would lose that.

## Reuse audit of main (313ef0b)

Every declaration of `KnownResults/` (1,119), `KnownResultsPaperLib/` (638), `KnownResultsCslib/`
(22), `MusicConjectures/` (5,112, default build) and `PaperLibDropped/` (1,832) was matched by the
shape of its statement against all of Mathlib and the built modules of Tau Ceti, PaperLib, cslib
and cslib-frontier (each candidate applied, not only compared), then by shared rare constants
against the whole sources of Tau Ceti, PaperLib, cslib and cslib-frontier, the best candidates read
by hand. Thirteen small lemmas were replaced by the library's (about 124 lines, listed in the pull
request that did it). Found and kept:

| Ours | Theirs | Why kept |
|---|---|---|
| `SimpleGraph.isHamiltonian_of_cyclic_chain` (`MusicConjectures/VoiceLeading/VoiceTours.lean`) | PaperLib `isHamiltonian_of_cyclic_chain` (`Combinatorics/SimpleGraph/HypercubeGray.lean`), back at our pin | its module pulls in heavy PaperLib modules into a Mathlib-only file, for about 15 lines |
| `Language.IsDeterministicContextFree` (`MusicConjectures/Harmony/Pile.lean`) | PaperLib `Automata/Pushdown.lean`, cslib-frontier `Languages/DeterministicContextFree.lean` | each on its own automata; switching rewrites the automata of `SyntaxDCFL.lean` and `ProgressionClock.lean` |
| `LeafExchange.toGraph` (`MusicConjectures/Regions/MultigraphBridge.lean`) | cslib-frontier `Cslib.Multigraph.toGraph` | the same definition, about 10 lines |
| `SignalDetection.IsStatisticalTest` (`KnownResults/Probability/SignalDetection/Defs.lean`) | Tau Ceti `TauCeti.IsStatisticalTest`, word for word | the roadmap's statement file |
| `shortestDistance`, `infOften` (`KnownResults/`) | PaperLib `ZMod.cyclicDist`, cslib `infOcc` | `KnownResults` imports neither |
| `TilingCanons.primeFactors_twelve`, `sum_setWeight`, `SignalDetection.inner_eq_sum`; `liftDart` | the same, private in PaperLib; private in Tau Ceti | not reachable |
| `Prefunctor.map_cast_heq`, `Metre.castHom_eq_zero_iff`, `DFA.finite_range_leftQuotient` | Tau Ceti `Prefunctor.map_congr_heq`, `ZMod.castHom_eq_zero_iff_dvd_val`; Mathlib `Language.IsRegular.finite_range_leftQuotient` (asks `Fintype`) | ours are two- or three-line wrappers; the calls would be longer |

Not checked: the modules outside the default build (`TwelveNotes`, `BCIFifteen`, `CrossChecks`,
`TwelveHex`, `BackbiteHex`); inductive types and structures (by name only); the unbuilt modules
of Tau Ceti, PaperLib, cslib and cslib-frontier by statement (by source only).
