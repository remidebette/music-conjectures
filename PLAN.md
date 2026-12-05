# Plan

Find the open problems on Left to Solve (https://lefttosolve.com) that touch music theory, choose
a few, and work on them in Lean with Mathlib; bring back to Hearsight what helps it teach.

## Status (2026-12-03)

| Phase | State |
|---|---|
| 0. Set up | **Built 2026-12-02** (Windows PC): Lean project pinned to formal-conjectures `9097e2f` (Lean 4.33.1, Mathlib v4.33.1), `lake-manifest.json` committed, Mathlib cache fetched, `lake build` passes |
| 1. Collect | **Done 2026-12-02**: first full scan (all tiers), 947 problems, 451 exact matches (by kind: 195 open, 182 unformalized, 73 known, 1 warmup; 90 of them solved). Site serves formal-conjectures `9097e2f`, same as the pin. Broad terms cut at 50 hits each |
| 2. Sort | **First pass done 2026-12-02**: 26 briefs read; `notes/candidates.md` has 2 A, 6 B, 8 C, and 11 found solved on the site (two seed rows among them). Finite cases checked so far: mo-182266 for v ≤ 18, in Python only |
| 3. Choose | **2026-12-02**: mo-92966 first (connected one-octave regions of a note grid). **2026-12-03**: arxiv-2610.05068 next (Hamiltonian paths linked by backbites, on the same folded graphs): `notes/problems/arxiv-2610.05068.md`, first counts by `scripts/backbite.py`. **Proved in Lean 2026-12-04** (same axioms, `decide +kernel`, no `native_decide`): backbites link all Hamiltonian paths of the 24 triads under P, L, R (`BackbiteTriads.lean`, `backbiteLinked_plr`) and of the 12 notes by thirds (`BackbiteNotes.lean`, `backbiteLinked_thirds`), with the counts 5640 and 4128 and the paths with joined ends (1488, 1512); by a certificate checker (`BackbiteCheck.lean`, `scripts/backbite_cert.py`). Hexagonal pads tried and out of reach this way (40 GB after 38 min, stopped). Stated, not proved: our vertex-transitive conjecture and Kazazi's Conjecture 7.8 (`Backbite.lean`). **Our vertex-transitive conjecture is false**, proved in Lean 2026-12-04 (`BackbiteStuck.lean`, `not_vertexTransitiveConjecture`): a Hamiltonian path of a cubic Cayley graph on 120 vertices reaches only 676 others (`scripts/backbite_stuck.py`), not its translate by one layer; the note and triad graphs remain open. **2026-12-04**: gillibert-fair-traversal next (Hamiltonian paths using every edge equally): every triad graph, on every clock and shape, is fair (our snake construction, proof on paper in `notes/problems/gillibert-fair-traversal.md`, checked by `scripts/fair_traversal.py` to 150 notes); Lean not started |
| 4. Work | mo-92966: draft statement `notes/drafts/mo-92966.lean` (compiles, one `sorry`: `main`). **Proved 2026-12-02** (axioms propext, Classical.choice, Quot.sound; no `native_decide`): general facts and `main` for n = 1 (`MusicConjectures/FundamentalDomains.lean`); an enumerator of note-grid regions proved correct for every clock (`NoteGrid.lean`); `main` and the count of 44 on the 7-note clock, steps (2, 1) (`SevenNotes.lean`, kernel-checked). Computed only (`#eval`, `notes/drafts/mo-92966-evals.lean`, and Python): 96, 747, 3487, one swap group each. Library modules rebuild in about 1 min. Our generalisation (`notes/drafts/periodic-swaps.lean`, one `sorry`; `PeriodicGraphs.lean`, proved): the claim for any graph is false (a comb, `not_general`), swaps alone fail (`not_pureSwap_column`), the draft keeps it for Cayley graphs; the general claim on the square grid gives mo-92966's `main` (`mo92966_of_allLinked`) The triads of the Tonnetz: 1 402 584 regions of 24 triangles, all linked by steps (`scripts/region_count.cpp`, `scripts/region_walk.cpp`; computed, not proved). **Proof on paper 2026-12-03** (`notes/problems/mo-92966.md`, "A proof by the folded graph and its trees"): the domains are the lifts of the spanning trees of the graph folded by the group, a leaf exchange is a swap, and leaf exchanges link all spanning trees when the folded graph has no cut vertex. The claim for every Cayley graph is false (free group, a subgroup that is not normal: `scripts/leaf_exchange.py --free`, 8 domains in 2 groups); `periodic-swaps.lean` now asks for no cut vertex in the folded graph. **Proved in Lean 2026-12-03** (no `sorry`, axioms propext, Classical.choice, Quot.sound): the tree lemma (`LeafExchange.lean`, `leafEx_linked`), the lifting and the general claim (`FoldedGraph.lean`, `allLinked_of_noCutOrbit`, `periodic_main` = the draft's `main`), and **mo-92966's `main` for every n and every subgroup of finite index** (`GridSwaps.lean`, `mo92966_main`; `notes/drafts/mo-92966-check.lean` closes the draft's `main` verbatim). No flaw found in the paper proof. **Counting, proved in Lean 2026-12-03** (`WeightedCount.lean`, same axioms): spanning trees of the folded multigraph (edges up to the group) ↔ pairs (connected domain containing a chosen vertex, spanning tree inside it) (`foldEquiv`, `card_foldedTrees_eq_sum`); on the square grid, folded trees = m · Σ over the regions up to translation of their trees (`card_foldedTrees_grid`); the cosine product is not proved. **Steps (1, 2) counted, proved in Lean 2026-12-03** (`StepsOneTwo.lean`, `StepsOneTwoGrid.lean`, same axioms): the regions of the square grid with note a + 2b up to translation number I(m) + I(m − 2) + ..., I tribonacci (`card_gDomClass`, every m ≥ 1; the paper proof of `notes/problems/mo-92966.md` formalised, no flaw found). **Tree-like and the corollaries, proved in Lean 2026-12-03** (same axioms): leaf exchanges link the spanning trees of a tree-like multigraph (Broersma and Li's condition, sufficiency; `TreeLike.lean`, `leafEx_linked_treeLike`; necessity too, so the condition is exact: `TreeLikeNecessity.lean`, `not_linked_of_not_treeLike`, `treeLike_iff_linked`; for domains the condition is sufficient but not necessary, proved 2026-12-04 by an example: `DomainConverse.lean`, `allLinked_not_treeLike`, the ladder on four rows, not tree-like yet all its domains linked; whether domains are linked depends on the offsets, not on the folded graph alone, `scripts/domain_converse.py`), so the general claim holds when the folded graph is tree-like (`FoldedGraph.lean`, `allLinked_of_treeLike`; new cases: subgroups that are not normal, e.g. a free group acting on three points, checked by `scripts/leaf_exchange.py --free`); the hexagonal pads and the triads of the Tonnetz for every subgroup of finite index (`PadsAndTriads.lean`, `allLinked_hex`, `allLinked_triads`, `allLinked_tonnetz_triads`, `card_orbits_tonnetz`). The plain count N, explored 2026-12-03 (enumeration and guessing): no formula in general; runs have short recurrences; a conjectured closed form for hexagonal pads with steps (1, 2), predicting 3 new terms (`scripts/region_count_n.c`, `scripts/guess_recurrence.py`). **The counts on twelve notes, proved in Lean 2026-12-04** (same axioms, `decide +kernel`, no `native_decide`): 747 regions up to translation with square touching (`TwelveNotes.lean`, `count_twelve`) and 3487 with hexagonal pads (`TwelveHex.lean`, `count_twelve_hex`), and, the same way, 96 on seven notes with hexagonal pads (`SevenHex.lean`, `count_seven_hex`), by checking each level of the enumerator instead of running it (`LevelCheck.lean`: bit keys in search trees, data printed by `scripts/gen_level_trees.py`; the enumerator is proved correct for any translation-invariant touching in `NoteGrid.lean`). Measured on the Windows PC: everything together built in 23 min 24 s wall time, of which the hexagonal checks take about 20 min (four chained modules of 4 to 7 min each, up to 18 GB each); so `TwelveHex` is its own target (`lake build TwelveHex`) and the default `lake build` stops at the square count (`TwelveNotes`, about 5 min). Next (the maintainer's decision): offer the statement, then the proof, to Left to Solve (a self-contained proof file is not written) |

## Phases

### 0. Set up

- `lake exe cache get`, then `lake build`: the empty library must build against the pinned
  formal-conjectures, which proves a statement copied from there will build here.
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

Criteria: a finite case on a small clock that can be proved; a link to composing (a tiling canon
is a way to write rhythms); a figure it can become on the Tonnetz or the Exquis. Suggested so far:
Fuglede on ℤₙ for chosen n; a Lean statement for mo-92966; one Golomb or Sidon problem.

### 4. Work

- Define the objects here with Mathlib's structures (`ZMod n`, `DihedralGroup n`, `Finset`),
  under `MusicSpec`'s names where it has them.
- Small cases first. What Hearsight can use goes back by hand: a core-Lean version of a small case
  in `MusicSpec`, and a figure in its theory guide.
- Left to Solve: a statement (`statements/<id>.lean`) counts as a contribution, as well as a proof
  (`proofs/<id>.lean`). Taking a problem (`/api/desk/next`) and opening a pull request to
  `lefttosolve2/open-math-agents` act under the maintainer's GitHub handle: only on the maintainer's go-ahead.

## Open questions

- Statements from the site's own repository (`lefttosolve2/open-math-agents`, module
  `OMAStatements`: mo-182266, oeis-a401165 and others) are not in formal-conjectures: building
  them here needs that repository as a second dependency (ask first).
- A second scan with narrower terms for the cut-off ones ("difference set", "Sidon", "tiling").
