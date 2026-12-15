# Plan

The mathematics behind Hearsight (README, "What is here"): known results to offer to Tau Ceti or
Mathlib, the theory Hearsight uses, and open problems and conjectures that may become statements
for formal-conjectures or Left to Solve. The work started from Left to Solve's problems that touch
music; the phases below record that start, and the table is its status.

## Status

The details of each line are in its problem's note and in `git log`.

| Area | Where it stands |
|---|---|
| Set up | Lean 4.36 with Mathlib, Tau Ceti, cslib and PaperLib at their v4.36.0 releases. Left to Solve's formal-conjectures commit (`9097e2f`, Lean 4.33.1) is only recorded in `lakefile.toml`. Build and CI: README, "Setup" and "CI" |
| Collect and sort | 947 Left to Solve problems scanned, 451 exact matches; those kept are in `notes/candidates.md` (2 A, 6 B, 8 C, 11 found solved on the site) |
| mo-92966, one-octave regions | **Proved in Lean**: `main` for every n and every subgroup of finite index (`Regions/GridSwaps.lean`, `mo92966_main`), through the folded graph and its spanning trees; the general claim holds when the folded graph is tree-like (Broersma and Li's condition). The counts 44, 96, 747 and 3487 kernel-checked (`SevenNotes`, `SevenHex`, `TwelveNotes`, `TwelveHex`), the weighted count by the matrix-tree theorem, steps (1, 2) by tribonacci numbers. Not sent to Left to Solve (the maintainer's decision). `notes/problems/mo-92966.md` |
| arxiv-2610.05068, backbites | **Proved**: backbites link all Hamiltonian paths of the 24 triads, of the 12 notes by thirds and of the hexagonal pads (`Paths/Backbite*`), and the cycle counts 62 and 126. Our vertex-transitive conjecture is **false** (`Paths/BackbiteStuck.lean`). Kazazi's Conjecture 7.8 is stated, open. `notes/problems/arxiv-2610.05068.md` |
| gillibert-fair-traversal | **Proved** for three moves, for any set of major/minor moves and for every connected Cayley graph of a dihedral group (`Paths/Fair*`); known on paper before. `notes/problems/gillibert-fair-traversal.md` |
| Sandpile group of the Tonnetz | Computed (`scripts/sandpile.py`); the block identity behind "the triads have three times as many spanning trees" proved (`Chords/Sandpile.lean`); the patterns found are not proved. `notes/problems/sandpile-tonnetz.md` |
| Harmony, grammar, metre | The theory Hearsight uses: README, "Layout" and "Used by Hearsight" |
| Known results | `notes/known/README.md` |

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

- **Harmony grammars: leads** (state and figures in `notes/problems/harmony-syntax.md`). In the
  order intended:
  1. *Steedman's context-free version.* The language is context-free because it is finite
     (`Grammar/Steedman1984Finite.lean`); his 1999 draft says equivalent context-free rules exist
     and does not write them. Left: a context-free grammar of reasonable size for the same
     sequences, tested against `Grammar/Steedman1984.lean`, and whether it can keep his trees.
  2. *HarmTrace's preferences as costs* (its Specs. 4–11 before 16–17), so that the cheapest tree
     of `Grammar/HarmTrace.lean` is the papers' tree.
  3. *2020 into 2011.* Does every piece of the 2020 grammar have a 2011 tree? A separating
     sequence, if any, needs a proof like `last_chord` for the 2011 grammar.
  4. *Ranking past 57%.* Deeper context gains about a point (two rules above). Leads not tried:
     the form of the tune (repeated sections, which no rule cost sees); a choice of context made
     on analyses other than the 150 it is scored on; the contexts for the 2011 grammar.
  5. *The three analyses outside the extended grammar*, and whether the added diminished rules
     hold on analyses not used to choose them.
  6. *Smaller ones.* The Figure 9 steps of Rohrmeier 2020 in the 2011 module; Steedman 1984 with
     timed chords and the rest of his corpus; Granroth-Wilding and Steedman's categorial grammar
     in the same frame; how the pile's single reading sits among the grammar's trees.
  7. *For Hearsight.* A tree display over a chord sequence, now that the parser picks a tree
     that agrees with experts on 57% of the brackets.

## Open questions

- Statements from the site's own repository (`lefttosolve2/open-math-agents`, module
  `OMAStatements`: mo-182266, oeis-a401165 and others) are not in formal-conjectures: building
  them here needs that repository as a second dependency (ask first).
- A second scan with narrower terms for the cut-off ones ("difference set", "Sidon", "tiling").
