# music-conjectures

The mathematics behind Hearsight, written in Lean 4 with Mathlib, Tau Ceti and Google DeepMind's
[PaperLib](https://github.com/google-deepmind/formal-papers).

Hearsight is a set of tools to learn music composition: the Tonnetz and neo-Riemannian moves on
an isomorphic hexagonal keyboard, harmony and its grammar, metre and form, always checked against
music people actually made. Its own music theory is stated and proved in core Lean (`MusicSpec`,
no dependencies, fast to check). This repository is where that theory meets the mathematical
literature, with the heavy libraries Hearsight does not carry.

## What is here

Three Lean libraries, by where a result can go next:

| Library | What | Builds on | Where it can go |
|---|---|---|---|
| `KnownResults/` | results already in the literature and not found in Lean (the hexachord theorem, Lovász's leaf exchanges, Serre's trees of representatives, ...) | Mathlib and Tau Ceti only | offered to [Tau Ceti](https://github.com/TauCetiProject) or Mathlib, result by result; index in `notes/known/README.md` |
| `KnownResultsPaperLib/` | the same, when the proof uses PaperLib (maximally even scales, rhythmic tiling canons) | Mathlib, Tau Ceti, PaperLib, `KnownResults` | moves to `KnownResults/` once the PaperLib lemmas it uses are upstream |
| `MusicConjectures/` | the theory Hearsight uses (harmony, grammars of chord progressions, metre and form, voice leading, the Tonnetz), open problems and our own conjectures | anything | what Hearsight can use goes back by hand into `MusicSpec` and its guides; a conjecture or a solved open problem can become a statement for [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) or [Left to Solve](https://lefttosolve.com) |

Also: `notes/` (one note per problem, the music anchors, the known results, what we sent to other
libraries), `scripts/` (searches and enumerations in Python and C++, the generators of the data
the kernel checks), `notes/drafts/` (Lean statements outside the library).

## Why apart from Hearsight

- **Different libraries.** This repository builds on Lean 4.36 with Mathlib and PaperLib;
  `MusicSpec` is core Lean 4.36 with no dependencies. Nothing here imports it.
- **Different weight.** Mathlib and PaperLib are several GB and long builds; Hearsight's checks
  stay fast.
- **Different readers.** A result here is written for a mathematician or a Lean library first;
  Hearsight takes the small case, the figure or the definition it needs, under its own rules.

## Glossary

Music first, then the mathematics; the words are used in this sense throughout.

- **Note clock**: the n notes of an octave in equal steps, read round a circle, hence the name
  (12 in the usual tuning, 24 with quarter tones); in mathematics ℤ/n. Never a bare "clock" here.
- **Pulse cycle**: the n pulses of a rhythmic loop that comes round again every bar; also ℤ/n.
  A statement that holds for both says "cycle ℤ/n".
- **Metrical level, strength**: the beats of a metre form levels, each a subset of the level
  below and equally spaced (every beat, every half bar, every bar, every second bar, ...); in
  ℤ/n they are nested subgroups. A beat's strength is the number of levels above the smallest it
  belongs to (Lerdahl and Jackendoff's column of dots, less one).
- **Arrival**: the tonic chord of a key starting right after V, IV, iv or ♭VII, on a beat of at
  least a given level.
- **Triad**: a chord of three notes; here mostly the major (root, major third, fifth) and the
  minor (root, minor third, fifth) ones, 24 on 12 notes.
- **P, L, R**: the three moves of neo-Riemannian theory, each keeping two notes of a triad and
  moving the third by a step or two to the triad of the other kind: P (parallel) C major ↔
  C minor, L (leading-tone exchange) C major ↔ E minor, R (relative) C major ↔ A minor.
- **T_n, I_n**: transposition (every note up n steps, x ↦ x + n) and inversion (the chord
  mirrored, x ↦ n − x); together the 2n symmetries of the note clock, the dihedral group.
- **Tonnetz**: the grid of notes where neighbours are a fifth, a major third or a minor third
  apart; its triangles are the triads, and P, L, R flip a triangle over one of its sides. Folded
  by the octave it becomes a torus.
- **Mode**: a scale played from another of its own notes (the major scale from its second note
  is the Dorian mode). Messiaen's *modes of limited transposition* are the scales that a
  transposition short of the octave brings back onto themselves.
- **Maximally even**: d notes spread round a note clock of c notes as evenly as whole steps allow
  (the major scale is 7 of 12, the pentatonic 5 of 12); on a pulse cycle the same sets are the
  Euclidean rhythms.
- **Rhythmic canon** (tiling canon): one rhythm played by several voices, each entering later,
  so that every pulse of the cycle is struck exactly once; in mathematics A ⊕ B = ℤ/n, the
  rhythm A and the entries B.
- **Vuza canon**: a rhythmic canon in which neither the rhythm nor the entries repeat at a
  shorter period. The smallest pulse cycle with one has 72 pulses; a cycle length with none is
  *good* (Lean: `IsGoodClock`).
- **Interval content, interval vector**: how many times each interval occurs between the notes
  of a chord (on 12 notes, the counts of the intervals 1 to 6, measured the shorter way round).
  Six notes and the six left out have the same (the hexachord theorem).
- **Sandpile (critical) group**: for a graph of notes or chords, play the chip-firing game (a
  vertex holding as many chips as it has neighbours gives one to each): the stable positions it
  keeps coming back to form a finite abelian group, as large as the number of spanning trees. Here the graphs are the
  Tonnetz's note and triad graphs.
- **Voice leading**: a way to go from one chord to another of the same size, each note of the
  first moving to one note of the second (one voice each). Its size in **L1** is the number of
  steps all the voices move, added up, each the shorter way round the note clock. It is
  **crossing free** when no voice that starts below another ends above it; between chords listed
  upward these are the rotations (note i to note i + r).

## Contents by file

The files of each library, with what they prove. (To be grouped by topic folder.)

| Path | What |
|---|---|
| `MusicConjectures.lean`, `MusicConjectures/` | the Lean library: one module per problem or family |
| `KnownResults.lean`, `KnownResults/` | a second Lean library: results already in the literature and not found in Lean, written on Mathlib and Tau Ceti only so each can be offered to a library later; index and rules in `notes/known/README.md` |
| `KnownResultsPaperLib.lean`, `KnownResultsPaperLib/` | a third Lean library: known results whose proofs use PaperLib (it may import Mathlib, Tau Ceti, PaperLib and `KnownResults`, never `MusicConjectures`); a file moves to `KnownResults/` once the PaperLib lemmas it uses are in Tau Ceti or Mathlib |
| `KnownResultsPaperLib/Combinatorics/MaximallyEven/ChristoffelScales.lean` | the steps of a maximally even scale form a lower Christoffel word, every mode a rotation of it (the church modes on twelve notes and seven), modes pairwise different on coprime sizes, the least one read from note `0` (Amiot 2007; PaperLib's Christoffel and Lyndon words) |
| `KnownResultsPaperLib/Combinatorics/Additive/TilingCanons.lean`, `GoodClocks.lean`, `VuzaConstruction.lean` | rhythmic tiling canons: Vuza canons on 72, 108 and 120 pulses, Coven and Meyerowitz in cyclic form (PaperLib's), pulse cycles of `p^k` and `p^k q` pulses are good (no Vuza canon), Jedrzejewski's construction stated with its 72-pulse instance (namespace `MusicConjectures.TilingCanons` kept) |
| `KnownResults/Quiver/TreeOfReps.lean` | Serre's tree of representatives for coverings of quivers: a tree lifts uniquely from a chosen vertex (`Prefunctor.existsUnique_lift`), the translates of the lift partition the vertices, a Schreier transversal with its tree |
| `KnownResults/Combinatorics/Graph/Serre/TreeOfReps.lean`, `Serre/TreeOfReps/Lift.lean` | the same in Tau Ceti's `SerreGraph` language: a spanning tree of the quotient by an action without inversions lifts to a tree of representatives (`TauCeti.SerreGraph.TreeOfRepresentatives`, proved as `treeOfRepresentatives`) |
| `scripts/lts_scan.py` | search Left to Solve for problems that touch music; writes `out/lts/` |
| `scripts/tonnetz_regions.py` | count the connected one-octave regions of a note grid (small case of mo-92966) |
| `scripts/domain_swaps.py` | test on small subgroups that one-cell swaps link all connected fundamental domains (mo-92966) |
| `MusicConjectures/PeriodicGraphs.lean` | our generalisation of mo-92966 to other repeating patterns: definitions, the bridge back to mo-92966, two proved counterexamples |
| `KnownResults/Combinatorics/Graph/LeafExchange/Ends.lean` | spanning trees of a multigraph with no cut vertex are linked by leaf exchanges never moving one chosen vertex (`leafEx_linked_rooted`: Lovász 1977, Theorem 2, his proof, for multigraphs), and so linked by leaf exchanges (`leafEx_linked`); moved from `MusicConjectures/`, namespace kept |
| `KnownResults/Combinatorics/Graph/LeafExchange.lean`, `LeafExchange/Lovasz.lean` | the same theorem for Mathlib's `Graph`, stated (`Graph.LovaszLeafExchange`) and proved (`Graph.lovaszLeafExchange`) from the one above |
| `KnownResults/Combinatorics/Graph/LeafExchange/TreeLike.lean`, `LeafExchange/BroersmaLi.lean` | Broersma and Li's theorem for Mathlib's `Graph`: all spanning trees are linked by leaf exchanges exactly when the multigraph is tree-like (`Graph.IsTreeLike`, `Graph.broersmaLiTreeLike`), from the ends version below |
| `MusicConjectures/MultigraphBridge.lean` | our multigraphs as Mathlib's `Graph` (`toGraph`): spanning sets, spanning trees, `SepFree` and `TwoConn` are Tau Ceti's connectivity, PaperLib's trees and "no cut vertex"; the edge count of a connected part, the existence of a spanning tree and "a leaf exchange keeps a spanning tree" are taken from PaperLib |
| `KnownResults/Combinatorics/Graph/LeafExchange/Ends/TreeLike.lean` | the same for a tree-like multigraph (every block other than a bridge holds at most one cut vertex; Broersma and Li's condition, sufficiency): `leafEx_linked_treeLike`; no cut vertex from symmetry (`twoConn_of_transitive`) |
| `KnownResults/Combinatorics/Graph/LeafExchange/Ends/TreeLikeNecessity.lean` | the necessity: in a connected multigraph that is not tree-like two spanning trees are not linked by leaf exchanges (`not_linked_of_not_treeLike`), so the condition is exact (`treeLike_iff_linked`) |
| `KnownResults/Combinatorics/Graph/PLRHamiltonianCycles.lean` | the 24 triads joined by P, L and R have 62 Hamiltonian cycles, up to start and direction (`NeoRiemannian.card_isHamiltonianCycle_plrGraph`; Albini and Antonini, MCM 2009): a search the kernel runs (`SimpleGraph.listPathsTo`), proved complete, on Mathlib's `IsHamiltonianCycle`; about a minute |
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
| `MusicConjectures/BackbiteStuck.lean` | our vertex-transitive conjecture is false (`not_vertexTransitiveConjecture`): on the cubic Cayley graph `G20` of S₃ × ℤ/20 (Wu and Peng's G_20; Mathlib's `mulCayley` by `G20Iso`, vertex-transitive by PaperLib's translations), a Hamiltonian path and its translate by one layer are not linked by backbites (`not_linked_stuck`), by an invariant made of 26 × 26 halves (`BackbiteStuckData`, printed by `scripts/backbite_stuck.py --lean`); about 40 s |
| `MusicConjectures/BackbiteKeys.lean`, `MusicConjectures/BackbiteHex.lean` | backbites link all Hamiltonian paths of the 12 notes on hexagonal pads (`backbiteLinked_hex`), by a lighter certificate (`linked_of_keys`): the kernel enumerates the paths itself from 30 seeds, one check per seed, and finds each path's witness in a search tree keyed by the path; data `BackbiteHexData` (printed by `scripts/backbite_keys.py`), checks `BackbiteHexChecks0` to `2`. Slow: three modules of about 3.5 min and 7 GB each, side by side (21 GB), so it has its own target (`lake build BackbiteHex`) |
| `MusicConjectures/HamCycles.lean`, `MusicConjectures/BackbiteCycles.lean` | Hamiltonian cycles as edge sets (`hamCycles`) counted from the closed paths of a certificate (`card_hamCycles`): 62 for the 24 triads (`card_hamCycles_plr`), 126 for the 12 notes by thirds (`card_hamCycles_thirds`); these are Mathlib's Hamiltonian cycles up to start and direction (`hamCycles_eq`, `card_isHamiltonianCycle_plr`, `card_isHamiltonianCycle_thirds`); about 30 s. The 62 is known (Albini and Antonini): `KnownResults/Combinatorics/Graph/PLRHamiltonianCycles.lean` proves it on Mathlib only |
| `MusicConjectures/HexTours.lean` | three twelve-tone rows share out the 36 neighbour pairs of the hexagonal pads: a Hamilton decomposition in PaperLib's sense (`isHamiltonDecomposition_hexNotes`; alspach-hamilton-decomposition-abelian-cayley) |
| `MusicConjectures/TriadCycles.lean` | a triad graph on any note clock is Hamiltonian when two of its moves differ by a unit (`triad_isHamiltonian`); the 24 triads under P, L, R (`plr_isHamiltonian`; arxiv-2504.16205); every triad graph is Mathlib's Cayley graph of `DihedralGroup n` by three reflections (`triadIso`, `plrIso`), so vertex-transitive and connected exactly when the reflections generate (`vertexTransitive_triad`, `connected_triad_iff`, `closure_plr`) |
| `MusicConjectures/Cayley.lean`, `MusicConjectures/NoteGraphs.lean` | graphs isomorphic to Cayley graphs get PaperLib's translations and connectedness criterion (`vertexTransitive_of_iso`, `connected_iff_of_iso`); a note graph (Mathlib's `circulantGraph` on `ZMod n`) is a Cayley graph (`circulantGraph_eq_addCayley`) and is Hamiltonian when its steps generate the note clock (`circulantGraph_isHamiltonian`, Marušič's theorem from PaperLib's `CayleyHamiltonian.lean`): the 12 notes by thirds and on hexagonal pads (`thirds_isHamiltonian`, `hexNotes_isHamiltonian`) |
| `scripts/backbite_keys.py` | prints the keyed certificate and its check modules for the hexagonal pads; nothing in it is trusted |
| `scripts/bicirculant_cycles.py` | Hamiltonian cycles of the triad graphs (cyclic Haar graphs) of the note clocks of 3 to 16 notes, one per class of offsets, and the first note clock where no two offsets differ by a unit (enumeration, not proof) |
| `scripts/backbite_cert.py` | prints those certificates (paths ending at one vertex, symmetries, a tree of backbites); nothing in it is trusted |
| `scripts/backbite.py` | Hamiltonian paths of the note and triad graphs and the groups backbite moves make of them (arxiv-2610.05068; enumeration, not proof) |
| `scripts/backbite_count.cpp` | the same count in C++ for the larger graphs (the triads of a 24-note clock); build line in its header |
| `notes/drafts/` | Lean statements outside the library (`mo-92966.lean`; `periodic-swaps.lean`, the general claim), each with one `sorry`, both now proved in the library; `mo-92966-check.lean` closes the first one's `main` verbatim |
| `notes/candidates.md` | the problems kept, tagged and summarised in our own words |
| `notes/problems/` | one note per candidate (open and solved): the question on a small note clock or pulse cycle, the music, the use for Hearsight; index and ideas in its README |
| `PLAN.md` | phases, status, open questions |

## Setup

Lean (via [elan](https://github.com/leanprover/elan)) and [uv](https://docs.astral.sh/uv/).

```
lake exe cache get    # compiled Mathlib, PaperLib and their dependencies, several GB: once
lake build            # the library, without the 3487 count: about 7 min after the cache
lake build TwelveHex  # the 3487 count: about 20 min more, up to 18 GB of memory
lake build BackbiteHex  # backbites on hexagonal pads: about 4 min, up to 21 GB of memory
uv run scripts/lts_scan.py
```

`lean-toolchain` and the PaperLib release in `lakefile.toml` (Lean 4.36) move together. Left to
Solve still checks proofs against formal-conjectures at Lean 4.33.1: `lakefile.toml` records the
commit it serves, the scan warns when that changes, and a proof meant for the site is checked
against its pin before it is sent.

## Licence

Apache License 2.0 (`LICENSE`), like formal-conjectures, PaperLib and Mathlib. Statements taken from
formal-conjectures keep their own header.

## Continuous integration

`.github/workflows/lean.yml` runs when Lean files or the pins change: it fetches the caches of Mathlib and PaperLib,
builds the default target (Lake rebuilds only what a change touches, the build being cached),
compiles the drafts, and checks with `scripts/CheckAxioms.lean` that the library uses only
`propext`, `Classical.choice` and `Quot.sound`. `TwelveHex` (about 18 GB of memory) and
`BackbiteHex` (about 21 GB) are built by hand. `.github/workflows/scripts.yml` checks that the scripts compile when they change.
