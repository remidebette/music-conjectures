# Plan

The mathematics behind Hearsight (README, "What is here"): known results to offer to Tau Ceti or
Mathlib, the theory Hearsight uses, and open problems and conjectures that may become statements
for formal-conjectures or Left to Solve. The work started from Left to Solve's problems that touch
music; the phases below record that start, and the table is its status.

## Status

| Phase | State |
|---|---|
| 0. Set up | **Built** (Windows PC): Lean project pinned to formal-conjectures `9097e2f` (Lean 4.33.1, Mathlib v4.33.1), `lake-manifest.json` committed, Mathlib cache fetched, `lake build` passes |<br>**Moved to Lean 4.36** (Windows PC): `lean-toolchain` v4.36.0, Mathlib, Tau Ceti, cslib and Google DeepMind's PaperLib at their v4.36.0 releases; formal-conjectures dropped (nothing imported it; Left to Solve's commit `9097e2f` is only recorded in `lakefile.toml`). Three fixes for Mathlib 4.36 (`Set` became a structure: `Set.notMem_of_mem_sdiff`, one `noncomputable`; `Walk.IsHamiltonian.map` takes the bijection first). `lake build` ~8 min first time, `lake build TwelveHex` 29.6 min, `CheckAxioms` 1,495 declarations, standard axioms only. Caches: Tau Ceti + PaperLib 128,739 artifacts, 13.7 GB in Lake's shared cache; worktree `.lake` 14.6 GB. PaperLib's `fetch_lake_cache.sh` needs fixes to run on Windows (python3, `preexec_fn`, backslash paths in curl's config), and 15 PaperLib module pairs differ only in case (none imported here)
| 1. Collect | **Done**: first full scan (all tiers), 947 problems, 451 exact matches (by kind: 195 open, 182 unformalized, 73 known, 1 warmup; 90 of them solved). Site serves formal-conjectures `9097e2f`, same as the pin. Broad terms cut at 50 hits each |
| 2. Sort | **First pass done**: 26 briefs read; `notes/candidates.md` has 2 A, 6 B, 8 C, and 11 found solved on the site (two seed rows among them). Finite cases checked so far: mo-182266 for v ≤ 18, in Python only |
| 3. Choose | mo-92966 first (connected one-octave regions of a note grid). arxiv-2610.05068 next (Hamiltonian paths linked by backbites, on the same folded graphs): `notes/problems/arxiv-2610.05068.md`, first counts by `scripts/backbite.py`. **Proved in Lean** (same axioms, `decide +kernel`, no `native_decide`): backbites link all Hamiltonian paths of the 24 triads under P, L, R (`BackbiteTriads.lean`, `backbiteLinked_plr`) and of the 12 notes by thirds (`BackbiteNotes.lean`, `backbiteLinked_thirds`), with the counts 5640 and 4128 and the paths with joined ends (1488, 1512); by a certificate checker (`BackbiteCheck.lean`, `scripts/backbite_cert.py`). Hexagonal pads tried and out of reach this way (40 GB after 38 min, stopped). Stated, not proved: our vertex-transitive conjecture and Kazazi's Conjecture 7.8 (`Backbite.lean`). **Our vertex-transitive conjecture is false**, proved (`BackbiteStuck.lean`, `not_vertexTransitiveConjecture`): a Hamiltonian path of a cubic Cayley graph on 120 vertices reaches only 676 others (`scripts/backbite_stuck.py`), not its translate by one layer; the note and triad graphs remain open. gillibert-fair-traversal next (Hamiltonian paths using every edge equally): every triad graph, on every note clock and shape, is fair (our snake construction, proof on paper in `notes/problems/gillibert-fair-traversal.md`, checked by `scripts/fair_traversal.py` to 150 notes); in Lean for three moves (`FairClock.lean`, `fair_triad`), for any set of major/minor moves (`FairMoves.lean`, `fair_moves`) and for every connected Cayley graph of a dihedral group, rotations allowed (`FairDihedral.lean`, `fair_dihedral`, on Mathlib's `DihedralGroup`; Edmonds' greedy vertices in `KnownResults/Combinatorics/Polymatroid/GreedyVertices.lean`); both results were known on paper (lnv-louis/math G5, G8). (Windows PC, same axioms, no `native_decide`): the backbite definitions bridged to PaperLib's `IsPathList` and `posaRotateList` (`Backbite.lean`); **backbites on the hexagonal pads proved** (`BackbiteHex.lean`, `backbiteLinked_hex`, own target `lake build BackbiteHex`: about 4 min, three modules of 7 GB side by side) by a keyed certificate checked in chunks (`BackbiteKeys.lean`, `scripts/backbite_keys.py`); the cycle counts 62 and 126 proved (`HamCycles.lean`, `BackbiteCycles.lean`); a Hamilton decomposition of the hexagonal pads into three rows (`HexTours.lean`; alspach-hamilton-decomposition-abelian-cayley, known by Dean 2006); triad graphs with two moves a unit apart are Hamiltonian (`TriadCycles.lean`; arxiv-2504.16205, `notes/problems/arxiv-2504.16205.md`, counts to 16 notes by `scripts/bicirculant_cycles.py`). **Library links** (before merging PR 5): the triad graphs and `G20` written as Mathlib's Cayley graphs (`TriadCycles.lean` `triadIso`, `BackbiteStuck.lean` `G20Iso`), their vertex-transitivity from PaperLib's translations (`Cayley.lean`); our cycle counts restated as counts of Mathlib's `Walk.IsHamiltonianCycle` (`HamCycles.lean` `hamCycles_eq`); note graphs with generating steps Hamiltonian by PaperLib's Marušič theorem (`NoteGraphs.lean`). Not done: the counts 24 and 171 888 of decompositions, the 30-note triad graph with no unit difference. the sandpile (critical) group of the Tonnetz (the cluster mo-484430, mo-355788, mo-178545): `notes/problems/sandpile-tonnetz.md`, `scripts/sandpile.py` (the groups of the note and triad graphs on 12 and 24 notes, and three patterns over the 1421 shapes of the note clocks up to 42 notes, none proved); the note graph is the triads' two-move graph, so the triads have exactly three times as many spanning trees (proof on paper, the block identity it rests on proved in Lean: `MusicConjectures/Chords/Sandpile.lean`, `lapTriad_mul`) |
| 4. Work | mo-92966: draft statement `notes/drafts/mo-92966.lean` (compiles, one `sorry`: `main`). **Proved** (axioms propext, Classical.choice, Quot.sound; no `native_decide`): general facts and `main` for n = 1 (`MusicConjectures/Regions/FundamentalDomains.lean`); an enumerator of note-grid regions proved correct for every note clock (`NoteGrid.lean`); `main` and the count of 44 on the 7-note clock, steps (2, 1) (`SevenNotes.lean`, kernel-checked). Computed only (`#eval`, `notes/drafts/mo-92966-evals.lean`, and Python): 96, 747, 3487, one swap group each. Library modules rebuild in about 1 min. Our generalisation (`notes/drafts/periodic-swaps.lean`, one `sorry`; `PeriodicGraphs.lean`, proved): the claim for any graph is false (a comb, `not_general`), swaps alone fail (`not_pureSwap_column`), the draft keeps it for Cayley graphs; the general claim on the square grid gives mo-92966's `main` (`mo92966_of_allLinked`) The triads of the Tonnetz: 1 402 584 regions of 24 triangles, all linked by steps (`scripts/region_count.cpp`, `scripts/region_walk.cpp`; computed, not proved). **Proof on paper** (`notes/problems/mo-92966.md`, "A proof by the folded graph and its trees"): the domains are the lifts of the spanning trees of the graph folded by the group, a leaf exchange is a swap, and leaf exchanges link all spanning trees when the folded graph has no cut vertex. The claim for every Cayley graph is false (free group, a subgroup that is not normal: `scripts/leaf_exchange.py --free`, 8 domains in 2 groups); `periodic-swaps.lean` now asks for no cut vertex in the folded graph. **Proved in Lean** (no `sorry`, axioms propext, Classical.choice, Quot.sound): the tree lemma (`LeafExchange.lean`, now `KnownResults/Combinatorics/Graph/LeafExchange/Ends.lean`, `leafEx_linked`), the lifting and the general claim (`FoldedGraph.lean`, `allLinked_of_noCutOrbit`, `periodic_main` = the draft's `main`), and **mo-92966's `main` for every n and every subgroup of finite index** (`GridSwaps.lean`, `mo92966_main`; `notes/drafts/mo-92966-check.lean` closes the draft's `main` verbatim). No flaw found in the paper proof. **Counting, proved in Lean** (`WeightedCount.lean`, same axioms): spanning trees of the folded multigraph (edges up to the group) ↔ pairs (connected domain containing a chosen vertex, spanning tree inside it) (`foldEquiv`, `card_foldedTrees_eq_sum`); on the square grid, folded trees = m · Σ over the regions up to translation of their trees (`card_foldedTrees_grid`); the cosine product is not proved. **Matrix-tree side, proved in Lean** (`FoldedMatrixTree.lean`, same axioms, through PaperLib's matrix-tree theorem for multigraphs): m · W is the determinant of the reduced Laplacian of the folded multigraph (`index_mul_sum_treeCount_eq_det`), and on twelve notes, square, steps (4, 3), W = 30625 (`sum_treeCount_twelve`, an 11 × 11 determinant 367500 checked by the kernel from a triangular certificate; hexagonal pads not covered). **Steps (1, 2) counted, proved in Lean** (`StepsOneTwo.lean`, `StepsOneTwoGrid.lean`, same axioms): the regions of the square grid with note a + 2b up to translation number I(m) + I(m − 2) + ..., I tribonacci (`card_gDomClass`, every m ≥ 1; the paper proof of `notes/problems/mo-92966.md` formalised, no flaw found). **Tree-like and the corollaries, proved in Lean** (same axioms): leaf exchanges link the spanning trees of a tree-like multigraph (Broersma and Li's condition, sufficiency; `TreeLike.lean`, `leafEx_linked_treeLike`; necessity too, so the condition is exact: `TreeLikeNecessity.lean`, `not_linked_of_not_treeLike`, `treeLike_iff_linked`; for domains the condition is sufficient but not necessary, proved by an example: `DomainConverse.lean`, `allLinked_not_treeLike`, the ladder on four rows, not tree-like yet all its domains linked; whether domains are linked depends on the offsets, not on the folded graph alone, `scripts/domain_converse.py`), so the general claim holds when the folded graph is tree-like (`FoldedGraph.lean`, `allLinked_of_treeLike`; new cases: subgroups that are not normal, e.g. a free group acting on three points, checked by `scripts/leaf_exchange.py --free`); the hexagonal pads and the triads of the Tonnetz for every subgroup of finite index (`PadsAndTriads.lean`, `allLinked_hex`, `allLinked_triads`, `allLinked_tonnetz_triads`, `card_orbits_tonnetz`). The plain count N, explored (enumeration and guessing): no formula in general; runs have short recurrences; a conjectured closed form for hexagonal pads with steps (1, 2), predicting 3 new terms (`scripts/region_count_n.c`, `scripts/guess_recurrence.py`). **The counts on twelve notes, proved in Lean** (same axioms, `decide +kernel`, no `native_decide`): 747 regions up to translation with square touching (`TwelveNotes.lean`, `count_twelve`) and 3487 with hexagonal pads (`TwelveHex.lean`, `count_twelve_hex`), and, the same way, 96 on seven notes with hexagonal pads (`SevenHex.lean`, `count_seven_hex`), by checking each level of the enumerator instead of running it (`LevelCheck.lean`: bit keys in search trees, data printed by `scripts/gen_level_trees.py`; the enumerator is proved correct for any translation-invariant touching in `NoteGrid.lean`). Measured on the Windows PC: everything together built in 23 min 24 s wall time, of which the hexagonal checks take about 20 min (four chained modules of 4 to 7 min each, up to 18 GB each); so `TwelveHex` is its own target (`lake build TwelveHex`) and the default `lake build` stops at the square count (`TwelveNotes`, about 5 min). Next (the maintainer's decision): offer the statement, then the proof, to Left to Solve (a self-contained proof file is not written) |

## Phases

### 0. Set up

- `lake exe cache get`, then `lake build`. the project is on Lean 4.36 with
  PaperLib; a proof meant for Left to Solve is checked separately against the formal-conjectures
  commit the site serves (Lean 4.33.1) before anything is sent.
- Proofs Left to Solve accepts may use only the axioms `propext`, `Classical.choice` and
  `Quot.sound`; its checker allows 30 minutes and about 7 GB per proof. Keep `decide` on large
  finite cases in mind against that budget.

### 1. Collect

`uv run scripts/lts_scan.py` (three tiers of terms, the script's docstring). Every kind is read:
open with a Lean statement, open without one, known results. The site's search is loose, so only
exact matches are read first.

### 2. Sort

Tag each kept problem A, B or C (`notes/candidates.md`), read the briefs of the A and B ones, note
for each: Lean statement or not, difficulty, finite cases that `decide` could settle, the
`MusicSpec` files it touches.

### 3. Choose (the maintainer's decision)

Criteria: a finite case on a small note clock or pulse cycle that can be proved; a link to composing (a tiling canon
is a way to write rhythms); a figure it can become on the Tonnetz or the Exquis. Suggested so far:
Fuglede on ℤₙ for chosen n; a Lean statement for mo-92966; one Golomb or Sidon problem.

### 4. Work

- Define the objects here with Mathlib's structures (`ZMod n`, `DihedralGroup n`, `Finset`),
  under `MusicSpec`'s names where it has them.
- Small cases first. What Hearsight can use goes back by hand: a core-Lean version of a small case
  in `MusicSpec`, and a figure in its theory guide.
- Known results met on the way (a lemma of a paper, a theorem of music theory) that are not in
  Lean go in the second library, `KnownResults/`, on Mathlib and Tau Ceti only, so each can be
  offered to a library later; those whose proofs use PaperLib go in the third library,
  `KnownResultsPaperLib/`, until the PaperLib lemmas they use are upstream. The index, with
  sources, states and the library of each, is `notes/known/README.md`
  (started with Serre's trees of representatives, for quivers and, the same day, for
  Tau Ceti's `SerreGraph`, `Serre/TreeOfReps/Lift.lean`; Lovász's leaf-exchange theorem for
  Mathlib's `Graph` proved there, `LeafExchange/Lovasz.lean`, and Broersma and Li's tree-like
  condition, `LeafExchange/BroersmaLi.lean`, the ends versions moved to `LeafExchange/Ends/`; the tree lemma moved to
  `KnownResults/Combinatorics/Graph/LeafExchange/Ends.lean`; planned: the hexachord theorem,
  maximally even sets and well-formed scales, Euclidean rhythms, the two groups on the triads,
  Vuza's canons).
- Left to Solve: a statement (`statements/<id>.lean`) counts as a contribution, as well as a proof
  (`proofs/<id>.lean`). Taking a problem (`/api/desk/next`) and opening a pull request to
  `lefttosolve2/open-math-agents` act under the maintainer's GitHub handle: only on the maintainer's go-ahead.

## Planned, not started

- **Alspach's Hamilton decomposition problem** (B. Alspach, Research problem 59, *Discrete Math.*
  50 (1984) p. 115, [doi:10.1016/0012-365X(84)90041-4](https://doi.org/10.1016/0012-365X(84)90041-4)):
  does every connected Cayley graph of a finite abelian group split into Hamiltonian cycles
  (d/2 of them for an even number d of neighbours; (d − 1)/2 and a perfect matching for odd d)?
  Open in general; settled up to 5 neighbours and in many cases of 6, and false without
  commutativity (D. Bryant, M. Dean, *J. Combin. Theory Ser. B* 114 (2015),
  [arXiv:1408.5211](https://arxiv.org/abs/1408.5211)). Not in formal-conjectures (its
  `AlspachConjecture.lean` is a different problem). Possible work: a formal statement with its
  solved cases, 4 neighbours (J.-C. Bermond, O. Favaron, M. Maheo, *J. Combin. Theory Ser. B* 46
  (1989), [doi:10.1016/0095-8956(89)90040-3](https://doi.org/10.1016/0095-8956(89)90040-3)) and
  cases of 6 (M. Dean 2006; E. Westlund 2014); the note graph of 12 notes by steps 3, 4, 5 as a
  worked case (the hexagonal pads, already split in `MusicConjectures/Paths/HexTours.lean`). Notes so far:
  `notes/problems/alspach-hamilton-decomposition-abelian-cayley.md`.

## Open questions

- Statements from the site's own repository (`lefttosolve2/open-math-agents`, module
  `OMAStatements`: mo-182266, oeis-a401165 and others) are not in formal-conjectures: building
  them here needs that repository as a second dependency (ask first).
- A second scan with narrower terms for the cut-off ones ("difference set", "Sidon", "tiling").
