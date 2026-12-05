# music-conjectures

Open problems in mathematics that touch music theory, found on
[Left to Solve](https://lefttosolve.com) and worked on in Lean 4 with Mathlib.

A companion to Hearsight (tools to learn composition, with its own music theory stated and proved
in core Lean, `MusicSpec`). The two are kept apart on purpose:

- **Different Lean.** Left to Solve's statements come from
  [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) at a pinned commit,
  which needs Lean 4.33.1 and Mathlib; `MusicSpec` is core Lean 4.36 with no dependencies.
- **Different weight.** Mathlib is several GB and long builds; Hearsight's checks stay fast.
- **Different aim.** Hearsight serves learning to compose; these are open problems in general
  mathematics. What helps Hearsight goes back by hand (a small case, a figure).

## Layout

| Path | What |
|---|---|
| `MusicConjectures.lean`, `MusicConjectures/` | the Lean library: one module per problem or family |
| `scripts/lts_scan.py` | search Left to Solve for problems that touch music; writes `out/lts/` |
| `scripts/tonnetz_regions.py` | count the connected one-octave regions of a note grid (small case of mo-92966) |
| `scripts/domain_swaps.py` | test on small subgroups that one-cell swaps link all connected fundamental domains (mo-92966) |
| `MusicConjectures/PeriodicGraphs.lean` | our generalisation of mo-92966 to other repeating patterns: definitions, the bridge back to mo-92966, two proved counterexamples |
| `MusicConjectures/LeafExchange.lean` | spanning trees of a multigraph with no cut vertex are linked by leaf exchanges never moving one chosen vertex (`leafEx_linked_rooted`: Lovász 1977, Theorem 2, his proof, for multigraphs), and so linked by leaf exchanges (`leafEx_linked`) |
| `MusicConjectures/TreeLike.lean` | the same for a tree-like multigraph (every block other than a bridge holds at most one cut vertex; Broersma and Li's condition, sufficiency): `leafEx_linked_treeLike`; no cut vertex from symmetry (`twoConn_of_transitive`) |
| `MusicConjectures/TreeLikeNecessity.lean` | the necessity: in a connected multigraph that is not tree-like two spanning trees are not linked by leaf exchanges (`not_linked_of_not_treeLike`), so the condition is exact (`treeLike_iff_linked`) |
| `MusicConjectures/FoldedGraph.lean` | connected domains are lifted spanning trees of the folded graph; the general claim when the folded graph has no cut vertex (`allLinked_of_noCutOrbit`, `periodic_main`), is tree-like (`allLinked_of_treeLike`) or is moved onto itself by symmetries (`allLinked_of_orbTransitive`) |
| `MusicConjectures/WeightedCount.lean` | spanning trees of the folded graph = domains with a spanning tree inside (`foldEquiv`); on the square grid, m times the weighted count of the regions up to translation (`card_foldedTrees_grid`) |
| `MusicConjectures/StepsOneTwo.lean` | connected row lists (a run's rows) are counted by tribonacci numbers (`card_rowLists`), through a three-state automaton |
| `MusicConjectures/StepsOneTwoGrid.lean` | the regions of the square grid with steps 1 and 2 up to translation number I(m) + I(m − 2) + ... (`card_gDomClass`) |
| `MusicConjectures/GridSwaps.lean` | the folded grid of `ℤⁿ` has no cut vertex: mo-92966 proved for every `n` and every subgroup of finite index (`mo92966_main`) |
| `MusicConjectures/PadsAndTriads.lean` | hexagonal pads (`allLinked_hex`) and the triangles of the Tonnetz (`allLinked_triads`), every subgroup of finite index; twelve notes with steps 4 and 3 (`allLinked_tonnetz_hex`, `allLinked_tonnetz_triads`, `card_orbits_tonnetz`: 24 triads) |
| `MusicConjectures/DomainConverse.lean` | the converse of `allLinked_of_treeLike` is false: a ladder over ℤ whose folded graph is not tree-like, yet all its connected domains are linked by steps (`allLinked_not_treeLike`) |
| `MusicConjectures/NoteGrid.lean`, `MusicConjectures/LevelCheck.lean` | the region enumerator, proved correct for any translation-invariant touching, square grid and hexagonal pads (`isDomain_iff_level_of`, `adjDirs_square`, `adjDirs_hex`); checking its levels in the kernel (regions as bit keys in search trees, `level_step`, `count_of_checks`) |
| `MusicConjectures/SevenNotes.lean` | mo-92966 on seven notes with steps 2 and 1 (`main_seven`) and the count of 44 regions up to translation (`count_seven`), by the level checks (data `SevenNotesData`) |
| `MusicConjectures/SevenHex.lean` | the count on seven notes with steps 2 and 1, hexagonal pads: 96 regions up to translation (`count_seven_hex`), by the same level checks (data `SevenHexData`, about 30 s) |
| `MusicConjectures/TwelveNotes.lean`, `MusicConjectures/TwelveHex.lean` | the counts on twelve notes with steps 4 and 3, up to translation: 747 regions with square touching (`count_twelve`), 3487 with hexagonal pads (`count_twelve_hex`); the levels are generated data (`TwelveNotesData`, `TwelveHexData`) checked by the kernel (`TwelveHexChecks*`, one module per step, each level in parts). Slow: `TwelveNotes` about 5 min, in the default build; `TwelveHex` about 20 min and up to 18 GB of memory per check module, so it has its own target (`lake build TwelveHex`) |
| `scripts/domain_converse.py` | domains of a graph unfolded from a multigraph with offsets in ℤ, joined by swaps: is the tree-like condition needed for domains? (no: `--example path-equal`) |
| `scripts/gen_level_trees.py` | prints the levels of the enumerator as Lean search trees with witnesses (the `*Data.lean` files); the kernel checks them, nothing in it is trusted |
| `scripts/periodic_swaps.py` | test the general swap claim on square, hexagonal, king and triangle patterns of small note grids |
| `scripts/leaf_exchange.py` | checks for the proof by the folded graph: leaf exchanges on random multigraphs, the free group example that refutes the claim for every Cayley graph, a tree-like example with a cut vertex, and the block-free form of the tree-like condition against the block form |
| `scripts/weighted_count.py` | the weighted count of the regions (each counted by its spanning trees) against the closed form for the folded graph, and how the trees are spread |
| `scripts/translation_tilers.py` | the regions of all subgroups of index n against OEIS A075198 (polyominoes that tile the plane by translation), and with `--hex` A075207 (polyhexes) |
| `scripts/steps12_regions.py` | checks for the proof that the regions of the grid with steps 1 and 2 are counted by tribonacci numbers (now proved in Lean, `StepsOneTwoGrid.lean`) |
| `scripts/region_count.cpp`, `scripts/region_walk.cpp` | the same count and walk in C++ for the large cases (the 24 triads of the Tonnetz); build lines in their headers |
| `scripts/region_count_n.c`, `scripts/guess_recurrence.py` | the plain count N itself (one translate per region, about m times faster), with counts by missing values and by loops; an exact recurrence guesser that says how many terms a guess predicted (enumeration and guessing, not proof) |
| `MusicConjectures/Backbite.lean`, `MusicConjectures/BackbiteCheck.lean` | Hamiltonian paths and Kazazi's backbite (arxiv-2610.05068): `BackbiteLinked`, the bridge to Mathlib's walks, the statements `VertexTransitiveConjecture` (ours; refuted in `BackbiteStuck.lean`) and `KazaziConjecture` (not proved); a kernel checker of certificates (`linked_of_cert`) and counts by symmetry (`card_hamPaths`) |
| `MusicConjectures/BackbiteTriads.lean`, `MusicConjectures/BackbiteNotes.lean` | backbites link all Hamiltonian paths of the 24 triads under P, L, R (`backbiteLinked_plr`) and of the 12 notes by thirds (`backbiteLinked_thirds`), with the counts 5640 and 4128 (`card_hamPaths_*`, `card_endsJoined_*`); certificates in `BackbiteTriadsData`, `BackbiteNotesData`; about 1½ and 1 min |
| `MusicConjectures/BackbiteStuck.lean` | our vertex-transitive conjecture is false (`not_vertexTransitiveConjecture`): on the cubic Cayley graph `G20` of S₃ × ℤ/20 (Wu and Peng's G_20), a Hamiltonian path and its translate by one layer are not linked by backbites (`not_linked_stuck`), by an invariant made of 26 × 26 halves (`BackbiteStuckData`, printed by `scripts/backbite_stuck.py --lean`); about 40 s |
| `scripts/backbite_cert.py` | prints those certificates (paths ending at one vertex, symmetries, a tree of backbites); nothing in it is trusted |
| `scripts/backbite.py` | Hamiltonian paths of the note and triad graphs and the groups backbite moves make of them (arxiv-2610.05068; enumeration, not proof) |
| `scripts/backbite_count.cpp` | the same count in C++ for the larger graphs (the triads of a 24-note clock); build line in its header |
| `notes/drafts/` | Lean statements outside the library (`mo-92966.lean`; `periodic-swaps.lean`, the general claim), each with one `sorry`, both now proved in the library; `mo-92966-check.lean` closes the first one's `main` verbatim |
| `notes/candidates.md` | the problems kept, tagged and summarised in our own words |
| `notes/problems/` | one note per candidate (open and solved): the question on a small clock, the music, the use for Hearsight; index and ideas in its README |
| `PLAN.md` | phases, status, open questions |

## Setup

Lean (via [elan](https://github.com/leanprover/elan)) and [uv](https://docs.astral.sh/uv/).

```
lake exe cache get    # Mathlib's compiled files, several GB: once
lake build            # the library, without the 3487 count: about 7 min after the cache
lake build TwelveHex  # the 3487 count: about 20 min more, up to 18 GB of memory
uv run scripts/lts_scan.py
```

`lean-toolchain` and the formal-conjectures pin in `lakefile.toml` follow Left to Solve's: the scan
warns when the site serves another commit.

## Licence

Apache License 2.0 (`LICENSE`), like formal-conjectures and Mathlib. Statements taken from
formal-conjectures keep their own header.

## Continuous integration

`.github/workflows/lean.yml` runs when Lean files or the pins change: it fetches Mathlib's cache,
builds the default target (Lake rebuilds only what a change touches, the build being cached),
compiles the drafts, and checks with `scripts/CheckAxioms.lean` that the library uses only
`propext`, `Classical.choice` and `Quot.sound`. `TwelveHex` (about 18 GB of memory) is built by
hand. `.github/workflows/scripts.yml` checks that the scripts compile when they change.
