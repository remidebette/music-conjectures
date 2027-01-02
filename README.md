# music-conjectures

The mathematics behind Hearsight, written in Lean 4 with Mathlib, Tau Ceti and Google DeepMind's
[PaperLib](https://github.com/google-deepmind/formal-papers).

[Hearsight](https://hearsight.app) ([source](https://github.com/remidebette/hearsight)) is a set of
tools to learn music composition: the Tonnetz and neo-Riemannian moves on
an isomorphic hexagonal keyboard, harmony and its grammar, metre and form, always checked against
music people actually made. Its own music theory is stated and proved in core Lean
([`MusicSpec`](https://github.com/remidebette/hearsight/tree/main/spec/lean), no dependencies,
fast to check). This repository is where that theory meets the mathematical
literature, with the heavy libraries Hearsight does not carry.

## What is here

Four Lean libraries, by where a result can go next:

| Library | What | Builds on | Where it can go |
|---|---|---|---|
| `KnownResults/` | results already in the literature and not found in Lean (the hexachord theorem, Lovász's leaf exchanges, Serre's trees of representatives, ...) | Mathlib and Tau Ceti only | offered to [Tau Ceti](https://github.com/TauCetiProject) or Mathlib, result by result; index in `notes/known/README.md` |
| `KnownResultsPaperLib/` | the same, when the proof uses PaperLib (maximally even scales, rhythmic tiling canons) | Mathlib, Tau Ceti, PaperLib, `KnownResults` | moves to `KnownResults/` once the PaperLib lemmas it uses are upstream |
| `KnownResultsCslib/` | the same, when the proof uses [cslib](https://github.com/leanprover/cslib) or [cslib-frontier](https://github.com/cslib-community/cslib-frontier) (determinacy of parity, memory and Muller games) | Mathlib, Tau Ceti, cslib, cslib-frontier, `KnownResults` | moves to `KnownResults/` once what it uses is upstream, or offered to cslib |
| `MusicConjectures/` | the theory Hearsight uses (harmony, grammars of chord progressions, metre and form, voice leading, the Tonnetz), open problems and our own conjectures | anything | what Hearsight can use goes back by hand into `MusicSpec` and its guides; a conjecture or a solved open problem can become a statement for [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) or [Left to Solve](https://lefttosolve.com) |

Also: `CFSG/`, a slice of Axiom Math's CFSG formalisation copied unchanged (the Burnside–Schur
theorem and the automorphisms of the alternating groups, the second from Qiuzhen-CFSG by Tianjiao Nie and contributors, Apache-2.0; `CFSG/README.md`), `Maroti/`, one file from Mahdi JafariRaviz's formalisation of the
orders of primitive groups, ported to our Lean version (Bochert's theorem, Apache-2.0; `Maroti/README.md`), `Cui/`, Fangge Cui's proofs on spectral sets of size `p^a q^b` and `p q r`, ported to our Lean version (MIT; `Cui/README.md`), `PaperLibDropped/`, credited copies of modules PaperLib dropped at release
v4.37.0 and did not reinstate, which we use or which may serve us (those not used yet are out of the
default target, in `PaperLibDroppedUnused`), to delete once upstream has them
(`PaperLibDropped/README.md`), and `notes/` (one note per problem, the music anchors, the known results, what we sent to other
libraries), `scripts/` (searches and enumerations in Python and C++, the generators of the data
the kernel checks), `notes/drafts/` (Lean statements outside the library).

## Why apart from Hearsight

- **Different libraries.** This repository builds on Lean 4.37 with Mathlib and PaperLib;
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
- **Shared-note web** (cyclic Haar graph, bi-Cayley graph): the n transpositions of a chord on
  one side, the n notes on the other, each transposition joined to the notes it holds. A note
  clock is **BCI** when two chords with the same web are always affine images of each other
  (x ↦ u x + t, u coprime to n): transposition, inversion and, on 12 notes, the circle of fifths
  (Lean: `IsBCI`).
- **Sandpile (critical) group**: for a graph of notes or chords, play the chip-firing game (a
  vertex holding as many chips as it has neighbours gives one to each): the stable positions it
  keeps coming back to form a finite abelian group, as large as the number of spanning trees. Here the graphs are the
  Tonnetz's note and triad graphs.
- **Voice leading**: a way to go from one chord to another of the same size, each note of the
  first moving to one note of the second (one voice each). Its size in **L1** is the number of
  steps all the voices move, added up, each the shorter way round the note clock. It is
  **crossing free** when no voice that starts below another ends above it; between chords listed
  upward these are the rotations (note i to note i + r).

## Layout

`MusicConjectures/`, by topic. Each file opens with a docstring saying what it proves and the
work it builds on; the module names are `MusicConjectures.<Folder>.<File>` (with generated
data tables and split check shards tucked into `Data/` or `<Topic>/` subfolders).

| Folder | What |
|---|---|
| `Harmony/` | chords, keys and progressions on any note clock: the tension rules and the pile of waiting chords (`Progression`, `ProgressionClock`, `Pile`), what a relation of waiting needs for the results about it, stated once for every relation that has it (`WaitingRules`), Hearsight's own rules on every note clock as a second instance, and their endings (`WaitingClock`, `WaitingClockEndings`), what a key hears written once for every note clock and taken at the fifth of 7 on 12 notes (`ClockReading`), loops and where home is (`Loops`, `LoopRotation`, `HarmonyClock`), cadential sets, the bass, colour chords, modes, modulation and pivot chords, jazz (`JazzClock`, `JazzRules`), Lerdahl's chord and regional distances, Gollin's sevenths, seventh chords joined by half steps with their drills and freedom (`SeventhChords`), key finding with a hidden Markov model commuting with transposition (`KeyFindingTransposition`), the same results by the order of the generator (`ClockByOrder`, `ClockByOrder/*`, `EndingsByOrder`) |
| `Grammar/` | grammars of chord progressions: trees, a chart parser, Chomsky normal form and CYK, weighted trees and the cheapest one (`Grammar*`), the greedy pile as a parser (`GreedyParse`, `Ambiguity`), when a progression has only one reading and why a repeated phrase is read the same way (`OneReading`), why harmony is more than finite-state (`HarmonySyntax`, `SyntaxDCFL`), Rohrmeier's 2011 and 2020 grammars, HarmTrace, Steedman's blues |
| `Metre/` | metre and form: harmonic rhythm (`Metre`), spectral rhythms and a prime that occurs once in the length, a reduction with its open pieces as hypotheses (`SpectralSinglePrime`) and the sizes of the classes, which leave one statement open (`SpectralSinglePrimeBlocks`, from `BlockProjections` on matrices), with the cases where it is proved (`SpectralRepeating`, `SpectralDropPrime`), a rule on the sizes of the classes modulo a power of a prime (`SpectralClassLevels`) and, on `p^a q^b` pulses, a prime that does not divide the size dropped, 2 included (`SpectralDropTwoPrimes`), the levels of a spectrum as those of the rhythm read backwards (`SpectralMirror`), Fuglede's conjecture on 720 pulses with its case trees (`SevenTwenty/`), on 1200 and 1350 (`SpectralMoreLengths`), and on 1008, 1080 and 1260 (`SpectralOneSizeLeft`) by contradictions between the distances that occur, each used many times (`SpectralPairSteps`, `PairSteps/`), the metrical grid as nested cyclic groups and where the home chord arrives (`MetreGrid`), song form and phrase endings (`Form`, `FormClock`, written once in `FormReading`), and both on every note clock (`MetreByOrder`, `FormByOrder`, `FormByOrder/*`) |
| `Chords/` | sets of notes and their symmetries: the notes every encoding of a chord sounds, and the proof that the encodings agree (`ChordNotes`), the triad theorem and its cases (`Triad*`), counting chord types, orbit covers and their nerves, which note clocks let the shared-note web fix every chord (`BCI*`: the question in `BCINoteClocks`, the "only if" half of the conjecture in `BCISlides`, the main theorem, from a step on permutation groups, in `BCIOfCyclicStep`, the numbers proved in `BCINumbers`; the proof is told in `notes/problems/bci-cyclic-step.md`), flip distance on the folded Tonnetz, the tightest families of triads on the unrolled Tonnetz (`TriadClusters`), the sandpile group of the triads and the notes |
| `Microtonal/` | 24 notes: the half Tonnetz, the neutral third, from major to minor through the neutral scale |
| `VoiceLeading/` | voice-leading tours: every chord once, one voice a half step at a time (`VoiceTours*`, `Data/VoiceToursData`, `Data/VoiceToursSmallData`; Enns's theorems in full: `VoiceToursEnns`, `VoiceToursSmall`, the step from `n − 2` notes to `n`: `VoiceToursLift`, `VoiceToursWindow`, `VoiceToursSquare`, `VoiceToursInduction`, and the four-note chords on odd note clocks: `VoiceToursFour`), voices in turn (`VoiceTurns`) |
| `Regions/` | one-octave regions of a note grid (MathOverflow 92966 and our generalisation): fundamental domains, the folded graph and its spanning trees, swaps link all regions (`GridSwaps`, `PadsAndTriads`, and in the language of quivers `Swap`), which patches are one octave and how they grow on any graph (`OneOctave`), the region enumerator proved correct and the kernel-checked counts (`NoteGrid`, `LevelCheck`, `SevenNotes`, `SevenHex`, `TwelveNotes`, `TwelveHex`, `Data/*`, `TwelveHex/*`), steps 1 and 2 and tribonacci numbers, and on hexagonal pads a machine, a count along closed paths in place of the Jordan curve theorem and the count of regions (`HexOneTwo*`, `HexWinding`), the Tonnetz's steps 4 and 3 read along the values by a window machine, with the 747 regions of square pads again (`Sweep*`) |
| `PureTuning/` | which chord loops drift out of tune in pure tuning, by syntonic commas and dieses (`CommaDrift`); stands apart: Hearsight does not use it |
| `Paths/` | Hamiltonian paths through notes and chords: backbites (Kazazi; `Backbite*`, `Data/*`, `BackbiteHex/*`, any two steps on at most 33 notes in `BackbiteAnySteps`, two steps that add up to half the octave in `BackbitePairs`, a third of the octave with any other step in `BackbiteThirdOfOctave`, two odd steps on any even number of notes in `BackbiteTwoOdd`, and in `BackbiteOddSteps` two steps that both change a colour, on any finite commutative group, so also grids closed up both ways with even sides, by a walk along tiles of four notes (`BackbiteTile*`; `BackbiteTilePair` and `BackbiteTilePairRows` turn two tiles together; `BackbiteBoards`: the theorem for any graph made of such tiles that no two notes cut, and the cuboctahedron), by lists of cases on notes in layers (`BackbiteLayers*`) and by folding forced stretches of a path (`BackbiteFold`), for any two steps the rows that use one of them the fewest times (`BackbiteNest`, `BackbiteFewestRungs`), bounded-level closed-row reduction lemmas as steps toward linking all rows — not yet linking them (`BackbiteTight`, `BackbiteLowWinding`), a refuted conjecture in `BackbiteStuck`), Hamiltonian cycles and decompositions, tours of the web of a chord (`ChordWebTours`), triad and note graphs as Cayley graphs, fair traversals (`Fair*`, on the graph of a set of moves of `MoveGraph`; for the groups of order pq, `TurningOrder*` and the tables of `Data/TurningOrderData`; `OrderingAverage`: averages over all Hamiltonian paths of a complete graph; `LinePasses`: equal use of the classes of a line; `FairWeb`: fair traversals from webs of ℤ/p; `FairPolygons`: webs made of polygons, and the order 3005; `FairPolygonsExistence`: such webs for every large p, by Minkowski's theorem; `FairLineMix`: the mixture of paths when one line is outside the normal subgroup; `FairOrderPQConj`: every order pq when a step of the normal subgroup comes with its conjugate; `FairOrderPQArc`: the same with any other conjugate, when the line holds one class; `FairOrderPQLine`: the same with any other steps in the line, also for two steps in the ratio 2, 3, 5 or 7, and every generating set when 2, 3, 5 or 7 is a power of the multiplier up to sign (`IntervalDetours`: the paths through the levels; `RatioOrder`: the orders of ℤ/p for 5 and 7; `RatioBricks`: the order for every odd κ when p = 2κm ± 1, and with it every generating set when such a κ is a power of the multiplier up to sign); `BoardSwitching`, `LoopSwitch`, `BoardLoop`: a loop through a 4 × 5 board can always be switched into one with more steps outside the normal subgroup; `FairSquares`, `FairFewSteps`: trees of squares as Hamiltonian cycles, and the fair traversals they give; `FairSquaresCheck`, `FairSquaresStart`, `FairSquaresTables`: such trees, and squares put on a loop that is not a tree, tested by the kernel; `FairSquaresFive`, `FairSquaresSeven`, `FairSquaresEleven`, `FairSquaresThirteen`, `Data/SquareLoop*`: every order 5p with 5 < p < 5000, 7p with 7 < p < 3000, 11p and 13p with p < 2000), practice drills that play every chord change once (`ChangeDrills`: Euler and BEST counts, drills that never step straight back), closed lines of notes that spell every chord of a family once (`ChordLoops`: notes that come back moved by one step, and the chords of the major scale; `TriadLoops`: a triad and its mirror, when such a line exists) |

The known results are indexed, with their sources, in `notes/known/README.md`. Also:
`notes/problems/` (one note per problem, open or solved, with its music and its use for
Hearsight), `notes/music-anchors/` (what each problem says in music), `notes/learning/` (start here to learn: ordered paths through the ideas of Flieder's two papers, `flieder.md`, through voice-leading tours, `voice-tours.md`, through canons that fill the pulse cycle, `tiling-canons.md`, through tours that share out a keyboard, `alspach.md`, through chords with no interval twice, `sidon.md`, `bci-note-clocks.md`, the tightest families of triads, `tight-triads.md`, trees of triads with the sandpile group, `spanning-trees.md`, the closed tours of a chord's web, `chord-web-tours.md`, lists of tours that use every move equally, `fair-tours.md`, and the backbite and the crossing, `backbite-rows.md`), `notes/candidates.md` (the Left to Solve problems kept), `notes/not-pursued.md` (results left open here that Hearsight does not need now, and what would change that), `notes/drafts/` (Lean
statements outside the library), `PLAN.md` (phases and status).

## Used by Hearsight

Hearsight's [`spec/bridge`](https://github.com/remidebette/hearsight/tree/main/spec/bridge) imports these modules and relies on these declarations. A change that
renames or hides one of them says so in its pull request.

| Module | Declarations |
|---|---|
| `MusicConjectures.Harmony.HarmonyBase` | `Progression.Rule` |
| `MusicConjectures.Harmony.ProgressionClock` | `ProgressionClock.Chord`, `ProgressionClock.Key`, `ProgressionClock.dep` |
| `MusicConjectures.Metre.FormReading` | `ProgressionClock.strong`, `ProgressionClock.strong_comm`, `ProgressionClock.settles_strong`, `ProgressionClock.restsOn` (must unfold) |
| `MusicConjectures.Harmony.Loops` | `Progression.strong`, `ProgressionClock.strong_twelve` |
| `MusicConjectures.Harmony.Pile` | `Pile.step`, `Pile.settle` (both must unfold), `Pile.pileOf` |
| `MusicConjectures.Grammar.GreedyParse` | `Pile.Derives`, `Pile.greedy_sound`, `Pile.greedy_complete` |
| `MusicConjectures.Harmony.Pivots` | `Pivots.placements`, `Pivots.card_shared`, `Pivots.shared`, `Pivots.triads` |
| `MusicConjectures.Harmony.LerdahlRegions` | `ProgressionClock.regionTable` (computed by the kernel) |
| `MusicConjectures.Chords.FlipDistance` | `FlipDistance.flipGraph`, `FlipDistance.noteGraph`, `FlipDistance.plr`, `FlipDistance.flipGraph_dist_false_false`, `FlipDistance.flipGraph_dist_true_true`, `FlipDistance.exists_flipGraph_dist_false_true`, `FlipDistance.major_flipDist_le_four`, `FlipDistance.flipDist_le_five` |
| `KnownResults.Combinatorics.MaximallyEven.Characterisation` | `jFun`, `IsMaximallyEven`, `isMaximallyEven_jFun`, `isCyclic_jFun` |
| `KnownResults.Combinatorics.MaximallyEven.Myhill` | `HasMyhillProperty`, `IsMaximallyEven.hasMyhillProperty_iff` |
| `KnownResults.Combinatorics.MaximallyEven.Generated` | `IsGeneratedBy`, `isGeneratedBy_jFun` |
| `KnownResults.Combinatorics.VoiceLeading.Transposition` | `VoiceLeading.shortestDistance` |
| `KnownResults.Combinatorics.VoiceLeading.Rotations` | `VoiceLeading.size3`, `VoiceLeading.bestRotation`, `VoiceLeading.crossedOrders`, `VoiceLeading.triads`, `VoiceLeading.rotationsSufficeFrom`, `VoiceLeading.rotationsSufficeTriads`, `VoiceLeading.rotationsSufficeTriads_eq_true` |
| `KnownResults.GroupTheory.SpecificGroups.ChordDuality` | `ChordDuality.Chord`, `ChordDuality.wechsel`, `ChordDuality.transpose_apply` |
| `KnownResults.GroupTheory.SpecificGroups.UniformTriadic` | `UniformTriadic.Triad`, `UniformTriadic.transpose`, `UniformTriadic.UTT` (its fields), `UniformTriadic.UTT.toPerm`, `UniformTriadic.exists_toPerm_eq_of_commute` |
| `KnownResults.GroupTheory.SpecificGroups.NeoRiemannian` | `NeoRiemannian.Triad`, `NeoRiemannian.transpose`, `NeoRiemannian.invert`, `NeoRiemannian.P`, `NeoRiemannian.L`, `NeoRiemannian.R`, `NeoRiemannian.plrGroup`, `NeoRiemannian.tiHom_r`, `NeoRiemannian.tiHom_sr`, `NeoRiemannian.mem_tiGroup`, `NeoRiemannian.centralizer_plrGroup` |
| `KnownResults.Combinatorics.Graph.PLRHamiltonianCycles` | `NeoRiemannian.plrGraph`, `NeoRiemannian.plrGraph_adj_iff`, `NeoRiemannian.card_isHamiltonianCycle_plrGraph` |
| `MusicConjectures.Harmony.WaitingRules`, `MusicConjectures.Harmony.WaitingClock`, `MusicConjectures.Harmony.WaitingClockEndings` | `Pile.OnIntervals`, `Pile.pileOf_vadd`, `Pile.closes_vadd`, `Pile.resolutions`, `Pile.resolutions_rotate`, `Pile.resolutions_vadd`; `WaitingClock.Family`, `Seventh`, `Mode`, `Rule`, `Chord`, `Key`, `dep`, `popSteps`, `isAt`, `inMode`, `waits`, `pileOf`, `Closes`, `onIntervals`, `ruleMove`, `stepsBy`, `settles_strong`, `iv_natCast_eq_iff`, `endingsHold`, `leftOpen`, `endingsByOrder`, `endings_clocks` (all in the namespace `WaitingClock`) |
| `KnownResults.GroupTheory.GroupAction.LimitedTransposition` | `AddAction.stabilizer_le_stabilizer_add`, `ZMod.vadd_finset_eq_self_iff_minimalPeriod_dvd`, `ZMod.minimalPeriod_vadd_finset_eq`, `ZMod.limitedTransposition_twelve`, `ZMod.vadd_finset_eq_self_iff_eq_zero_of_coprime`, `ZMod.add_mul_mem_of_mem`, `ZMod.forall_add_mul_mem_iff`, `ZMod.mem_stabilizer_toFinset_iff` |
| `MusicConjectures.Regions.PadsAndTriads`, `MusicConjectures.Regions.SweepSquare` (and what they import) | `FundamentalDomains.IsConnectedDomain`, `FundamentalDomains.IsFundamentalDomain`, `FundamentalDomains.grid`, `NoteGrid.IsDomainOf`, `NoteGrid.toSet`, `NoteGrid.squareDirs`, `NoteGrid.hexDirs`, `NoteGrid.noteZ`, `NoteGrid.noteHom_toV_eq_iff`, `NoteGrid.isFundamentalDomain_ker_iff`, `Regions.Periodic.Step`, `Regions.Periodic.AllLinked`, `Regions.Periodic.hexGrid`, `Regions.Periodic.isFundamentalDomain_iff`, `Regions.Periodic.allLinked_grid`, `Regions.Periodic.allLinked_tonnetz_hex`, `Regions.Sweep.Square.count_twelve` |

The definitions Hearsight compares with its own by the kernel (`decide`) must stay computable: the strong moves, the
Wechsels and P, L, R, `Pivots.shared`, `regionTable`, `VoiceLeading.shortestDistance` and the list model of
`Rotations.lean`.

Planned: `Harmony.LerdahlClock`, `Harmony.LerdahlMore`, `Harmony.HarmonyClock`, `Metre.FormClock`,
`Harmony.JazzClock`.

## Scripts

Searches, enumerations and generators; none is trusted by a proof (the kernel checks what the
generators print).

| Path | What |
|---|---|
| `scripts/lts_scan.py` | search Left to Solve for problems that touch music; writes `out/lts/` |
| `scripts/tight_triads.py` | the most P, L, R links among N of the 24 triads on 12 notes, by going through every family |
| `scripts/tonnetz_regions.py` | count the connected one-octave regions of a note grid (small case of mo-92966) |
| `scripts/domain_swaps.py` | test on small subgroups that one-cell swaps link all connected fundamental domains (mo-92966) |
| `scripts/sidon_search.c` | largest Sidon sets in the sense of Babai and Sós in `(ℤ/q)^k`: local search, and exact search for small groups (Green 31) |
| `scripts/sidon_teichmuller25.py` | the Teichmüller set of `GR(25, m)`: shared sums, Sidon subsets, the half set (Green 31) |
| `scripts/sidon_witt_sections.py` | the section `(x, y³, y, y⁵ + x²y²)` of `W₂(F_q) × F_q²`, checked directly in the group: a Sidon set of `√n` elements for `q = 8` (Green 31) |
| `scripts/sidon_sections_kernel.cpp` | quadratic sections of `W₂(F_q) × F_q²` with a symmetry, searched for Sidon sets of `√n` elements: found for `q = 4, 8`, none for `q = 16, 32, 64` (Green 31) |
| `scripts/sidon_sections_check.py` | two checks of that search with separate code: `q = 16` with a symmetry of order 5, `q = 32, 64` with the full symmetry (Green 31) |
| `scripts/sidon_sections_fixed_g.cpp` | the same sections for one fixed `g`, every quadratic `h`, no symmetry: none for `q = 16`, `g = y³` (Green 31) |
| `scripts/sidon_mixed_groups.cpp` | Sidon sets in `(ℤ/2)^a × (ℤ/3)^b`: exhaustive, by annealing, and with a symmetry (Green 31) |
| `scripts/sidon_bad_pairs.cpp` | quadratic sections of `W₂(F_q) × F_q²` with few bad pairs, that is few collisions (Green 31) |
| `scripts/sidon_section_deletion.cpp` | the largest Sidon subset of such a section, checked in the group: 144 of 256 points for `q = 16` (Green 31) |
| `scripts/sidon_norm_sections.py` | for `q = r²`, the sections `g = xy`, `h = y^(r+1) + c x y^r` whose bad pairs all have `x = 0` (Green 31) |
| `scripts/freiman_embedding.py` | the largest part of `ℤ/6 × ℤ/6` that embeds in a cyclic group, or in `ℤ/N × (ℤ/2)²`, with sums respected: 18 and 24 of 36 (Green 31) |
| `scripts/domain_converse.py` | domains of a graph unfolded from a multigraph with offsets in ℤ, joined by swaps: is the tree-like condition needed for domains? (no: `--example path-equal`) |
| `scripts/gen_level_trees.py` | prints the levels of the enumerator as Lean search trees with witnesses (the `*Data.lean` files); the kernel checks them, nothing in it is trusted |
| `scripts/periodic_swaps.py` | test the general swap claim on square, hexagonal, king and triangle patterns of small note grids |
| `scripts/leaf_exchange.py` | checks for the proof by the folded graph: leaf exchanges on random multigraphs, the free group example that refutes the claim for every Cayley graph, a tree-like example with a cut vertex, and the block-free form of the tree-like condition against the block form |
| `scripts/weighted_count.py` | the weighted count of the regions (each counted by its spanning trees) against the closed form for the folded graph, and how the trees are spread |
| `scripts/translation_tilers.py` | the regions of all subgroups of index n against OEIS A075198 (polyominoes that tile the plane by translation), and with `--hex` A075207 (polyhexes) |
| `scripts/steps12_regions.py` | checks for the proof that the regions of the grid with steps 1 and 2 are counted by tribonacci numbers (now proved in Lean, `StepsOneTwoGrid.lean`) |
| `scripts/hex12_automaton.py` | the regions of the hexagonal pads with steps 1 and 2 read by a machine of 29 states, their count as walks in a graph of 27 states, and the check of the formula of order 13 on the 40 terms the proof needs (`notes/problems/mo-92966.md`; a computation; the proof is in Lean, `HexOneTwo.lean` to `HexOneTwoRegions.lean`) |
| `scripts/hex12_certificate.py` | the same machine reading the three stretches side by side with the maps of the second and third in its state (no guess), its 142 states and the counts the kernel checks: prints `MusicConjectures/Regions/Data/HexOneTwoData.lean` and the tables of `HexOneTwo.lean`, and checks the recurrence of order 12 |
| `scripts/sweep_steps_4_3.py` | the Tonnetz's regions (steps 4 and 3, 12 notes) read along the values with a window of exact turns: the turns allowed for each gap from paths of 11 steps, the window states and the counts 747 and 3487 (`notes/problems/mo-92966.md`, "Steps 4 and 3 by a sweep") |
| `scripts/gen_sweep_tables.py` | the numbered window machine of that sweep as a Lean table: `sq` prints `MusicConjectures/Regions/Data/SweepSquareData.lean` (222 states, checked in `SweepSquare.lean`); `hex` prints the 11,474 states of hexagonal pads, not in the library |
| `scripts/region_count.cpp`, `scripts/region_walk.cpp` | the same count and walk in C++ for the large cases (the 24 triads of the Tonnetz); build lines in their headers |
| `scripts/region_count_n.c`, `scripts/guess_recurrence.py` | the plain count N itself (one translate per region, about m times faster), with counts by missing values and by loops; an exact recurrence guesser that says how many terms a guess predicted (enumeration and guessing, not proof) |
| `scripts/backbite_keys.py` | prints the keyed certificate and its check modules for the hexagonal pads; nothing in it is trusted |
| `scripts/alspach_tours.py` | the tours of the Lean construction for four and six neighbours, note by note (`notes/learning/alspach-tours.json`) |
| `scripts/alspach_window.py` | one finite pattern of colour exchanges that gives three tours on a whole family of note clocks, such as steps 2, 3, 6 on `6m` notes; `--lean` prints it for `Paths/WindowTours.lean`, which proves that it repeats |
| `scripts/alspach_layouts.py` | writes `Paths/Layouts*.lean`: three tours for each choice of steps on up to 36 notes that has no step going all round, up to multiplication by a unit; `--ninety` writes `Paths/NinetyLayouts.lean` |
| `scripts/alspach_layers.py` | how far joining layers settles three steps when two of them stay in a part of the notes (computation, not proof); `--count` counts the choices that the theorems on layers in `Paths/` settle, `--rule` lists the shapes they do not |
| `scripts/alspach_westlund.py` | the two cases that `Paths/NoteClockSix.lean` leaves out, compared with the printed hypotheses of Westlund's theorems on every note clock up to a given size (`Paths/IndexTwoNoteClock.lean` proves the first, `Paths/OddNoteClock.lean` and `Paths/EvenNoteClock.lean` the second) |
| `scripts/alspach_index_two.py` | a step of index two in a product of two note clocks: counts the choices of steps in the case of `Paths/IndexTwoEven.lean`, builds its switches and checks the tours (computation, not proof) |
| `scripts/alspach_even_order.py` | a step of even order and even index beside a step of odd index, in a product of two note clocks: counts the choices in the case of `Paths/LiftedOddStep.lean` and checks the parity it proves on random switches; counts those of `Paths/LiftedStraight.lean`, with no step of odd index, and walks its two tours; counts those of `Paths/LiftedOddRing.lean` and draws its exchanges on small grids; counts those of `Paths/LiftedSwitchGroup.lean`, `Paths/LiftedOddLines.lean` and `Paths/LiftedOneSide.lean`, and what is left (computation, not proof) |
| `scripts/alspach_groups.py` | three steps with six neighbours in a product of two or three note clocks: tries the hypotheses of every theorem of `Paths/` on every choice, and counts and sorts what they leave together (computation, not proof) |
| `scripts/alspach_lattices.py` | the same choices in every finite commutative group, counted up to symmetry by the lattice of their relations; lists what the theorems leave (computation, not proof). `--search` looks for three tours on a finite quotient, kept in `scripts/alspach_quotient_patterns.json`; `--lean` writes those of `Paths/QuotientSheets1.lean` and `3` |
| `scripts/alspach_blocks.py` | a start of a few layers and a block of layers that can be inserted any number of times, found by a search and kept in `scripts/alspach_blocks.json`; `--lean` writes the first 18 to `Paths/StepBlockStocks1.lean` |
| `scripts/alspach_grid.py` | four pieces that grow in two directions, found by a search and kept in `scripts/alspach_grid.json`; `--lean` writes them to `Paths/GridQuads.lean` |
| `scripts/alspach_involutions.py` | six neighbours, two of them their own opposites: counts the choices up to symmetry, and those whose graph is that of three ordinary steps (computation, not proof); kept as a record, `Paths/SquareBundleAll.lean` now settles every size |
| `scripts/alspach_turns.py` | starts and blocks for two steps equal to their own opposite and two that differ by them; writes `Paths/TurnStocks.lean` |
| `scripts/alspach_small_turns.py` | the same when `r`, `a` and `b` reach a layer of 8, 12 or 16 places; the search (`alspach_exchange.c`) is kept in `scripts/alspach_small_turns.json`; `--lean` writes `Paths/SmallTurnStocks1.lean` to `10` |
| `scripts/alspach_walk_patterns.py` | patterns on a finite quotient whose three walks close at different heights, for three ordinary steps, kept in `scripts/alspach_walk_patterns.json`; `--lean` wrote `Paths/WalkSheets1.lean` and `2`, no longer in the repository since the theorem for six neighbours in every group covers them (git history) |
| `scripts/alspach_two_layers.py` | three tours of `ZMod 2 × ZMod (2 r)`, `r` from 3 to 9, for a step of index 2 with another among its multiples; writes `Paths/TwoLayerSheets.lean`, which Lean checks |
| `scripts/alspach_fibre_squares.py` | two steps equal to their own opposite in groups of `4 n` elements, `n` even: random samples of the exchanges that give three closed walks (computation, not proof); kept as a record, `Paths/SquareBundleAll.lean` now settles every size |
| `scripts/alspach_fibre_left.py` | the same groups: three closed walks found for each choice that no theorem here settles, from 104 to 120 elements (computation, not proof); kept as a record, `Paths/SquareBundleAll.lean` now settles every size |
| `scripts/alspach_square_bundle.py` | the same groups, all sizes: the starts and the routes of `Paths/SquareBundle.lean`; `--small`: the groups of 8 and 16 elements of `Paths/SquareBundleAll.lean` |
| `scripts/alspach_corner_walks.py` | the same groups: the two colours exchanged along one closed walk, as in a removed Lean file; checks its count of tours and lists the walks that serve the choices left (computation, not proof); `--patterns` adds what it finds to `scripts/alspach_own_patterns.json`; kept as a record, `Paths/SquareBundleAll.lean` now settles every size |
| `scripts/alspach_corner_squares.py` | the quotients that a removed Lean file does not settle: a straight walk (`--straight 120`), or squares exchanged beside the corner walk (`--squares 120`), and the cases they leave (computation, not proof); kept as a record, `Paths/SquareBundleAll.lean` now settles every size |
| `scripts/alspach_own_patterns.py` | three closed walks on a finite quotient for two steps equal to their own opposite, found by a search and kept in `scripts/alspach_own_patterns.json`; its Lean files are removed; kept as a record, `Paths/SquareBundleAll.lean` now settles every size |
| `scripts/alspach_four_turns.py` | starts and blocks for four steps equal to their own opposite, kept in `scripts/alspach_four_turns.json`; `--lean` writes `Paths/FourOwnStocks1.lean` to `5` |
| `scripts/alspach_six_own.py` | three tours for every choice of six steps equal to their own opposite; writes `Paths/SixOwnStocks.lean` |
| `scripts/alspach_exchanges.py` | the choices where a step makes four tours or more and which theorem settles each (`--left`), and how often exchanges alone join them (computation, not proof) |
| `scripts/alspach_audit.py` | an independent check of the theorem on six neighbours (`Paths/EvenNoteClock.lean`): each choice of steps falls in a case of the proof, and three tours are built and checked for examples of each case |
| `scripts/alspach_products.py` | on products of two note clocks, which choices of three steps the theorems for finite commutative groups in `Paths/` settle, and the shapes left (computation, not proof) |
| `scripts/alspach_small_layers.py` | writes `Paths/SmallLayers1.lean` to `4` and `Paths/SmallLayersEven.lean`: for layers of 5 to 16 notes, exchanges that repeat every second gap (`Paths/LayerBases.lean` says what the kernel checks) |
| `scripts/alspach_pair_layers.py` | writes `Paths/SmallLayersPair.lean`: the same for layers of 8, 12, 16 and 20 places that are not cyclic (`Paths/LayerTablePair.lean`) |
| `scripts/alspach_three_layers.py` | writes `Paths/ThreeLayers1.lean` to `4`: for layers of 7 to 18 notes with six neighbours, exchanges that repeat every second gap (`Paths/LayerBasesMany.lean` says what the kernel checks) |
| `scripts/alspach_three_layers_group.py` | writes `Paths/ThreeLayersPair.lean`: the same for the layers of 9 to 18 places that are not cyclic (`Paths/ThreeLayersGroup.lean`); with `--more`, `Paths/ThreeLayersPair2x10.lean` and six other files, for the seven groups of 20 to 28 places that are not cyclic; with `--odd`, `Paths/OddLayersPair2x6.lean` and eight other files, for the case that parity left out (`Paths/OddLayersGroup.lean`) |
| `scripts/alspach_wrap.py` | the choices of three steps where joining layers is stopped by parity: one exchange more, across the last gap, gives three tours (computation, not proof) |
| `scripts/alspach_families.py` | checks that the 54 window patterns of `scripts/alspach_patterns.json` contain every choice up to 60 notes that the refereed theorems compared leave, and counts what stays uncovered (`--count`); the Lean proof of all of them is `Paths/EvenNoteClock.lean` |
| `scripts/alspach_small_lifts.py` | writes the lists `Paths/OrderFourSheets.lean`, `OrderFiveSheets.lean`, `OrderSixSheets.lean` and `OrderSixSheetsTwelve.lean`: the groups with a step of order 4, 5 or 6 and few classes modulo it, each with four closed walks that share out the edges for eight neighbours (`Paths/SmallLifts.lean` says what the kernel checks) |
| `scripts/alspach_note_clocks.py` | writes `Paths/ClockLists/`: for eight neighbours on note clocks of 9 to 100 notes, the exchanges that give four tours, found by the search `alspach_note_clocks.c` (`Paths/ClockSquares.lean` says what the kernel checks) |
| `scripts/alspach_small_groups.js` | writes `Paths/GroupLists/`: for eight neighbours in the commutative groups of at most 64 elements that are not cyclic, the exchanges that give four tours, found by a random search and checked again in the script; one file or several for each group, and `Cases.lean`, which goes through the products of note clocks (`Paths/GroupSquares.lean` says what the kernel checks). Run with `node scripts/alspach_small_groups.js 4 64`; a new file is then added to `MusicConjectures.lean` |
| `scripts/alspach_clock_patterns.js` | writes `Paths/ClockPatterns/`: for eight neighbours on note clocks of 101 to 1 440 notes, the choices of steps that no theorem settles, and patterns on fewer notes that give four tours (`Paths/ClockPatterns.lean` says what the kernel checks); `check` tests them with separate code |
| `scripts/alspach_six.py` | three closed tours that share out the edges of a note graph with six neighbours, for every choice of steps on note clocks and products of two, and which published theorem covers each (Alspach's conjecture; computation, not proof) |
| `scripts/fuglede_small.js` | Fuglede's question on small pulse cycles in exact integers: every subset of `ℤ/n` (`--brute`), the zero sets a spectral set that does not tile would need (`--classes`), the orders outside the claimed families (`--orders`); enumeration, not proof |
| `scripts/fuglede_three_primes.py` | for pulse cycles with three primes, which sizes of a spectral rhythm the general steps settle (removing an odd prime, the count of a spectrum modulo the cofactor, a size divisible by the cofactor); a plan check, not a proof |
| `scripts/fuglede_next_lengths.py` | the same with every general step and any number of primes, and the number of patterns of class sizes that the method for 720 pulses would leave; a plan check, not a proof |
| `scripts/fuglede_36q_delsarte.py` | spectral rhythms of 3q onsets on 36q pulses (15 on 180, 21 on 252): the non-tiling zero sets with no 3q-clique by the Delsarte bound (exact dual certificates, `glpsol` as oracle); exploration, not proof |
| `scripts/fuglede_36q_cliques.cpp` | the same rhythms: the zero sets left that fail the tiling test and still carry a 3q-clique (a spectrum); exploration, not proof |
| `scripts/fuglede_36q_realise.py` | the same rhythms: no rhythm has one of those zero sets and fails the tiling test (exact Farkas certificates, `glpsol` as oracle); exploration, not proof |
| `scripts/fuglede_270_delsarte.py` | spectral rhythms of 15 or 45 onsets on 270 pulses: the non-tiling zero sets left by the Delsarte bound (exact dual certificates); exploration, not proof |
| `scripts/fuglede_cyclic_cliques.cpp` | for any N up to 320: which zero sets carry a K-clique (a spectrum) in the Cayley graph of their orders; exploration, not proof |
| `scripts/fuglede_270_realise.py` | the rhythms of 270 pulses: no rhythm has one of those zero sets and fails the tiling test (exact Farkas certificates, `glpsol` as oracle); exploration, not proof |
| `scripts/fuglede_pair_counts.py` | whether the numbers of pairs by order, of a rhythm of K onsets on N pulses and of its spectrum, leave room for a spectral rhythm with no standard complement (30 on 360, 15 on 270: none); an integer program solver's answer, without certificate, not proof |
| `scripts/fuglede_case_tree.py` | the same question as a finite case tree on the orders that occur, each case closed by a contradiction checked in exact fractions (21,355 cases for 30 on 360, 155 for 15 on 270); exploration, not proof |
| `scripts/fuglede_720_classes.py` | 60 onsets on 720 pulses: the sizes of the classes modulo 3 and 9 left when both places in base 3 are linked (38 patterns modulo 3); a plan check, not a proof |
| `scripts/fuglede_720_counts.py` | the same rhythms: pair counts and class sizes together (none left); an integer program solver's answer, not a proof |
| `scripts/fuglede_720_tree.py` | the same question as a case tree for each choice of class sizes, each case closed by a contradiction checked in exact fractions; exploration, not proof |
| `scripts/fuglede_720_export.py` | the case trees of 60 onsets on 720 pulses with integer certificates, one for each of the 38 patterns, as JSON; nothing in it is trusted |
| `scripts/fuglede_720_split.py` | the same for the three large patterns (33, 35, 37), cut by the classes modulo 9 of one side; too large to finish |
| `scripts/fuglede_720_lean.py` | writes `MusicConjectures/Metre/SevenTwenty/SpectralSevenTwentyTrees/` from that JSON; the kernel checks the trees |
| `scripts/fuglede_equal_thirds_search.py` | the three patterns left (33, 35, 37), on the numbers of pairs by order and by class modulo 9: the sets of orders that exclude each other, until no choice of orders is left; floating point, nothing in it is trusted |
| `scripts/fuglede_equal_thirds.py` | writes `MusicConjectures/Metre/SevenTwenty/SpectralEqualThirds/` (`Sides.lean`, `Pat33.lean`, `Pat35.lean`, `Pat37.lean`) from these sets, with certificates in natural numbers; the kernel checks them |
| `scripts/fuglede_pair_clauses.py` | K onsets on N pulses by the numbers of pairs of each order (84 on 1008, 90 on 1080, 105 on 1260): the sets of orders that exclude each other, until no choice of orders is left; floating point, nothing in it is trusted |
| `scripts/fuglede_pair_proof.js` | from such sets to a short proof that no choice is left, each step a chain of earlier ones (conflict-driven clause learning, as in a SAT solver); called by the next script |
| `scripts/fuglede_pair_steps.py` | writes `MusicConjectures/Metre/PairSteps/` from these sets, with certificates in natural numbers; the kernel checks them with `SpectralPairSteps.lean` |
| `scripts/fuglede_1440_sizes_60.py`, `scripts/fuglede_1440_sizes_120.py` | 60 and 120 onsets on 1440 pulses: the pair counts with the sizes of the classes modulo 5 given; used by the next scripts |
| `scripts/fuglede_1440_unequal_60.py`, `scripts/fuglede_1440_all_120.py` | the same for many patterns of sizes, sharing the contradictions found between patterns; they closed the patterns with an unequal side in floating point, nothing in it is trusted |
| `scripts/fuglede_1440_equal_60.py`, `scripts/fuglede_1440_equal_120.py`, `scripts/fuglede_1440_finer.py` | the patterns with equal classes, still open: the same search with a test on finer classes; floating point, nothing in it is trusted |
| `scripts/fuglede_weak_complement.py` | 60 onsets on 1800 pulses that have a positive-definite weak complement but neither tile nor are spectral, after Fan and Kiss: exact check |
| `scripts/fuglede_tree_export.py` | the case tree for K onsets on N pulses (30 on 360, 15 on 270, 21 on 378) with exact integer certificates, as JSON; nothing in it is trusted |
| `scripts/fuglede_tree_lean.py` | writes such a tree as a Lean module, which the kernel checks with `SpectralPairTree.lean` and `PackedFarkas.lean`; these were removed when a proof without cases replaced the tree for 360, and are in commit 3e5fe160 |
| `scripts/symmetric_chords.js`, `scripts/symmetric_chords.py` | test of our conjecture on the chords whose notes are all interchangeable (`Paths/SymmetricChords`): candidates, then which are symmetric (enumeration, not proof) |
| `scripts/bicirculant_cycles.py` | Hamiltonian cycles of the triad graphs (cyclic Haar graphs) of the note clocks of 3 to 16 notes, one per class of offsets, and the first note clock where no two offsets differ by a unit (enumeration, not proof) |
| `scripts/web_tours.py` | tours of the web of a chord that repeat a short pattern and use every interval of the chord (prints the two of `ChordWebTours.lean`), and the three-note step of the proof on small note clocks (enumeration, not proof) |
| `scripts/cut_blocks.py` | writes the two tables of `KnownResults/Combinatorics/Graph/` that the proof for every connected chord web checks (`CutBlocksData.lean`, `CutRangeData.lean`); nothing in it is trusted |
| `scripts/backbite_cert.py` | prints those certificates (paths ending at one vertex, symmetries, a tree of backbites); nothing in it is trusted |
| `scripts/backbite.py` | Hamiltonian paths of the note and triad graphs and the groups backbite moves make of them (arxiv-2610.05068; enumeration, not proof) |
| `scripts/backbite_count.cpp` | the same count in C++ for the larger graphs (the triads of a 24-note clock); build line in its header |
| `scripts/backbite_steps.cpp` | the groups of rows under backbites, up to symmetry, for two steps on up to 33 notes and for the triads of up to 31; build line in its header (enumeration, not proof) |
| `scripts/backbite_rungs.cpp` | notes in layers: for every row, how many extra rungs backbites need on the way to a row with fewer rungs; build line in its header (enumeration, not proof) |
| `scripts/backbite_induction.cpp`, `scripts/backbite_tree_cert.py` | finds trees of cases with induction for two steps on any number of notes; prints those of steps 1 and 3, 1 and 4, 2 and 3 as `Paths/BackbiteOneThreeData.lean`, `Paths/BackbiteOneFourData.lean` and `Paths/BackbiteTwoThreeData.lean`, and those of a few pairs on 12 to 18 notes as `Paths/BackbiteFewData.lean`, which the kernel checks; build line in the header |
| `scripts/backbite_thirds.cpp`, `scripts/backbite_thirds_cert.py` | finds the trees of cases for the steps 3 and 4 (a block of notes that grows round the ring; up to 24 notes, one tree for each number; for 25 to 43, the cases that go round the ring, again), and prints the certificates of `Paths/BackbiteThirds*.lean`, which the kernel checks; build line in the header |
| `scripts/backbite_ring_cert.py` | prints the books of cases of any two steps on a given number of notes (`Paths/BackbiteRings/`), from the trees that `scripts/backbite_thirds.cpp` finds; nothing in it is trusted |
| `scripts/backbite_induction.py` | a separate check of the trees (computation, not a Lean proof) |
| `scripts/backbite_one_end.cpp` | two steps on n notes, or on a strip of notes: rows with one end fixed, where only the other end makes backbites; how many groups, and which notes the end can reach (computation) |
| `scripts/backbite_regular.cpp`, `scripts/backbite_two_doors.py` | every small graph with four neighbours at each vertex, from nauty's `geng`: whether backbites link its rows, by connectivity, and a search for traps; and the graph on 22 vertices with no cut vertex whose rows are two groups (enumeration, with a three-line proof for that graph) |
| `scripts/backbite_pair_turn.py` | grids closed up in both directions with an even number of columns and of lines: every settled closed row follows one-way streets, no tile can be turned alone, and two tiles that share a note are turned together by three backbites, which joins all settled closed rows (enumeration; the theorem is in `Paths/BackbiteOddSteps.lean`) |
| `scripts/backbite_boards.py` | boards of tiles that are not note graphs: all the rows of the cuboctahedron and of two boards that two notes cut, and the groups backbites make of them (enumeration; the theorem is in `Paths/BackbiteBoards.lean`) |
| `scripts/backbite_cover.py` | for which pairs of steps, on 5 to 33 notes, it is proved that backbites link all rows (a count) |
| `scripts/backbite_resist.cpp`, `scripts/backbite_cuts.cpp` | two steps: how many backbites take a jump away from each row, and which closed rows resist wherever they are cut; build lines in the headers (enumeration, not proof) |
| `scripts/backbite_few_jumps.cpp`, `scripts/backbite_far_ends.cpp` | the same on 30 to 60 notes for rows with few jumps, and rows that lose one only by moves of both ends; build lines in the headers (a sample, not proof) |
| `scripts/backbite_band.cpp` | looks for a stuck half row on a band of notes or triads (search, not proof) |
| `scripts/backbite_ladders.py` | which triad graphs under three moves are closed ladders (`Paths/BackbiteLadderTriads.lean`), 3 to 40 notes (enumeration, not proof) |
| `scripts/backbite_strong.cpp` | two statements stronger than Kazazi's conjecture (complete closure; a crossing on every path) on every small graph from nauty's `geng`; build line in its header |
| `scripts/backbite_chords.cpp`, `scripts/backbite_gaps.cpp` | the crossing statement on a cycle with a few chords, to 16 vertices, and with gaps chosen from a list, to 25 (enumeration, not proof) |
| `scripts/backbite_blocks.cpp` | writes the certificates of `Paths/BackbiteJointsThree.lean`, `BackbiteJointsFour.lean`, `BackbiteJointsFive.lean` and `BackbiteJointsSix.lean`, which the kernel checks; build line in its header |
| `scripts/backbite_turn.cpp` | which orders of the blocks need a crossing for that step, and one rule that settles them from 5 to 8 joints: the crossing of the path, then of the path with its end rings turned (a computation, not a Lean proof) |
| `scripts/backbite_hub.cpp` | which small graphs, and whether the hexagonal pads, satisfy the hypothesis of `Paths/BackbiteSpread.lean` (one Hamiltonian cycle as a hub); build line in its header (enumeration, not proof) |
| `scripts/backbite_chain.cpp` | which small graphs with a crossing on every path can take edges, one at a time and keeping the crossings, up to Ore's condition, and which can take none (`Paths/BackbiteOre.lean`); build line in its header (enumeration, not proof) |
| `scripts/backbite_patterns.py` | writes the patterns of `Paths/BackbiteFamilies.lean` from the full graphs of `backbite_chain.cpp`: small graphs whose chosen vertices can be replaced by any number of twins; the kernel checks them |
| `scripts/backbite_closure_step.cpp` | whether backbites linking the paths of a graph with one closure edge added link those of the graph itself; build line in its header |
| `scripts/backbite_crossing.py` | which of the note and triad graphs have a crossing on every Hamiltonian path |
| `scripts/backbite_strong_samples.py`, `scripts/backbite_crossing_minimal.cpp` | test graphs past 10 vertices for `backbite_strong.cpp`: symmetric graphs, and random graphs with as few edges as a complete closure or the crossing property allows |
| `scripts/chord_counts.py` | counts of tonic, subdominant and dominant in the phrases of the region level of Rohrmeier's 2011 grammar, listed up to 9 functions (checks `FunctionCounts.lean`); exploration of the counts of degrees under the diatonic-fifth rule |
| `scripts/comma_drift.py` | chord loops on the unrolled Tonnetz: how many loops of P, L, R moves, or of moves keeping a note, drift and by how much (checks `CommaDrift.lean`) |
| `scripts/loop_counts.py` | loops of chord-change rules counted by matrix powers, also up to their starting chord (Burnside, and by listing them), and the eigenvalues, for P, L, R and the strong root moves (checks `LoopCounts.lean`, `LoopNecklaces.lean`) |
| `scripts/no_step_back.py` | closed walks of P, L, R that never step straight back, by powers of the Hashimoto matrix, against all closed walks; the growth over two steps (checks `NoStepBack.lean`) |
| `scripts/fair_pq_turning.py` | turning orders of ℤ/p for the groups of order p q, q ≥ 5, found by search; with `--lean` prints `MusicConjectures/Paths/Data/TurningOrderData.lean`, tested by the kernel in `FairOrderPQSmall.lean` |
| `scripts/fair_pq_three_steps.py` | turning orders with three step sizes only (±1, ±t, ±t²), and the same as domino tilings of the grid of ℤ/p: two searches, each result tested from the definition |
| `scripts/fair_pq_linked.py` | the same orders from linked pieces: a cut of the ring into dominoes and squares that are only connected through the dominoes of the steps ±1 is completed to an order by the joining rule for pairings; a search for such a cut, every t and every prime up to 449; the two brick families, written by a formula; the growth of a linked cut by a block inserted at a seam; which short lines have a cut with such a block (`reach`); the Hamiltonian path of {n, c} with p − 1 steps n checked on all pq vertices |
| `scripts/alternating_paths.cpp` | orders of ℤ/n with steps alternately ±1 and one of ±a, ±b, for any odd n and any two jumps: exact search for existence, for the possible ends, and for orders that shrink to a smaller cycle when a block of residues is taken out |
| `scripts/alternating_growth.py` | the same orders grown by two rows at a time from a walk with a clean cut for each jump (a step of induction), each grown order tested from the definition |
| `scripts/fair_pq_runs.cpp` | Hamiltonian paths of the Cayley graphs of the groups of order p q, q ≥ 5, with few enough edges of n for the fairness proof: the cycle of one level cut into runs, joined by taking edges out one at a time or by squares; a search by trial, each path tested from the definition |
| `scripts/fair_pq_rotations.cpp` | the same paths grown coset by coset with Pósa's rotations when stuck: how few edges of n are enough (within a quarter of the least number, far inside the bound), each path tested from the definition |
| `scripts/fair_pq_directed.cpp` | the same graphs with every step forwards: a set of straight sites and turn sites in ℤ/p (Rankin's rule), the least number of loops over every set, a search for one loop within the two allowances, and the first run of sites along a progression that gives one loop |
| `scripts/fair_pq_orbits.cpp` | tours that c carries to themselves, as tours of ℤ/p through the orbits of multiplication by r: for the whole line (each orbit in one visit, p − 1 + q edges of n; found for every prime p < 20000, q = 5 to 23) and for one class on the line (at most half the edges n; found for p < 5000), each lifted and checked element by element; nothing proved |
| `scripts/fair_pq_full_line.py` | the two ends of the one-line case: the average over the Hamiltonian paths of K_q, orders of ℤ/p whose consecutive steps lie on different axes (found by slides and flips for p < 2000), and designs with two cuts for one class on the line |
| `scripts/fair_pq_polygons.cpp` | the whole line: a web made of the closed walks of q steps that use each axis once, set along an arithmetic progression; the conditions on the progression that make it a web inside the bound (proved in the note, which also proves that they can be met for every large p); found for every prime p with 1931 < p < 6 · 10⁸ when q = 5, which with the proof covers every p, and for 84407 < p < 10⁷ when q = 7; below 100000 each web built, checked and its cycle followed |
| `scripts/fair_pq_staircase.cpp` | the whole line: how often one staircase cycle on three other axes ties the pieces of two half axes into a web inside the bound, over every choice of axes and signs, for the primes p < 20000; none for 109 of the 563 primes with q = 5 (first p = 1601) and for two primes with q = 7, one for every prime with q = 11 and 13 |
| `scripts/fair_pq_tree.cpp` | the whole line, a web connected from the start: every second edge of one axis and a spanning tree on the other axes in which 0 has two edges and every other residue one or three, on different axes (3(p − 1)/2 edges of n); grown leaf by leaf, a branch cut off and grown again when the growth stops; a tree for every prime p < 5000 (q = 7 to 23) and p < 3500 (q = 5), each checked and its cycle followed element by element; nothing proved |
| `scripts/fair_pq_web.py` | the whole line again: a connected set of edges of n with even degrees and no two edges of one axis at a residue gives a Hamiltonian cycle (the cosets are complete, so one cycle is not needed); built from two half axes and squares, lifted and checked for every prime p < 20000 (q = 5) and p < 5000 (q = 7 to 23); the same from half an axis and a tree on the other axes (every prime p < 5000 for q = 7 to 23, 89 of 103 primes p < 3000 for q = 5; `scripts/fair_pq_tree.cpp` has the search that ends in all of them); the count of orbit tours with every step +1; the use of the classes of the line in a coset passed several times, and the paths that make it equal; the pieces of the two half axes counted, and one staircase cycle that ties them (p < 1000) |
| `scripts/fair_pq_descent.py` | the same directed cycles by descent: from one turn site, one straight site at a time is made a turn site while the walk stays one loop; where the descents stop, and a count of descent steps checked at every state |
| `scripts/fair_pq_placements.cpp` | one run of straight sites as a map of ℤ/p (every gap of the q points turned inside itself, then the circle turned), checked against the walk; placements of the q points drawn at random: none gives one loop for every nearby case |
| `scripts/fair_pq_crystal.py` | the same Cayley graphs as one crystal (the Cayley graph of ℤ^(q−1) ⋊ ℤ/q) folded by a lattice of index p: its shortest vectors, and a tree of squares grown outwards from one coset, with what the plain rule leaves out |
| `scripts/fair_pq_surface.py` | the loops of a set of squares as the boundary of a surface: the rule that tells when a square closing a band gives one loop, the twisted ring, pieces joined like a tree, a search that repairs the cases the plain rule leaves with several loops, and a walk that moves the cosets left out until they can be taken in two by two |
| `scripts/fair_pq_absorb.py` | absorbers in the crystal: pairs of pieces of squares with one loop each, on a set of cosets and on that set with one more coset (for q = 5 the least have 4 squares), and how often a tree drawn at random can take in a coset next to it |
| `scripts/fair_pq_join.py` | loops joined by squares whose effect is read off their four cosets, with no count of the loops, and the rule that always joins the smallest piece first: a Hamiltonian cycle that is a tree of squares over all the cosets, or two trees and one square more, in the cases tried; with `cell`, the same rule with the squares inside one cell of the lattice only; with `symmetric`, the trees that the map (a, k) ↦ (ra, k + 1) leaves unchanged; with `start`, the same rule from a fixed loop on 14 cosets when p ≡ 2 mod 3; with `lean`, prints `MusicConjectures/Paths/Data/SquareLoop*.lean`, tested by the kernel in `FairSquaresFive.lean` and its neighbours |
| `scripts/fair_pq_tiles.py` | a search in the crystal (q = 5) for one tree of squares that repeats under a lattice and has connector squares to its copies: none with two or three squares, rows of any length with four, nothing that spreads in every direction |
| `scripts/fair_pq_bulk.py` | one tile of four squares (q = 5), the same for every p, laid where it fits in a cell of the lattice, and the rest joined by search: how much is left at the fold, and whether one loop is reached; it is harder with the tile laid than with nothing laid for p up to 5000 |
| `scripts/fair_pq_site_trees.cpp` | an exact search for a spanning tree of sites and cosets (every step forwards, the least number of edges of n), for any modulus: none for q = 5 and p = 41, 61, 101; 7 and 91 trees for q = 3 and p = 7, 13 |
| `scripts/fair_pq_symmetric.py` | trees of squares that multiplication by r carries to themselves: a set of (p − 1)/(3q) squares of level 0 and their q images; found by the rule that joins the smallest piece first in 303 of 304 cases for q = 5 and p < 10000, and in all but a few small cases for q = 7, 11, 13 and p < 5000, each tested on the graph; in the cases left a complete search finds none |
| `scripts/fair_pq_random.cpp` | squares drawn at random for the set {n, c}, with no rule: first those that join four loops, then any that fits and lowers the number of loops, the loops kept exactly; one loop inside the bound in every run for q = 7 to 47 (p up to 10000), not always for q = 5; how many squares can take in a coset left alone (about 2q), and how the least of these counts falls as p grows |
| `scripts/fair_pq_order.py` | the set {n, c}: what one square does to a coset left alone after the first phase of `fair_pq_random.cpp` (one loop or three when the directions go in turn, one or two otherwise, and how far apart its three other cosets are in the tree), and a parent rule by an order (the parent of a square is its smallest coset; one pass leaves 6% to 12% of the cosets without a square) |
| `scripts/fair_pq_maps.py` | the set {n, c}: loops built with the two joins that keep the colours of the cosets (four pieces, or two pieces with equal colours on both sides), the pieces kept as a forest with one bit each and no loop followed (they stop at 3 to 22 loops), with pieces of 16 cosets laid on purpose; and a test of the exchange rule of delta-matroids for sets of squares with one loop (it fails) |
| `scripts/fair_pq_bricks.py`, `scripts/fair_pq_bricks_table.txt` | whole Hamiltonian cycles of {n, c} with at most 4p/3 steps n for primes p of some millions, joined from bricks along a tree and followed on the group, and the table of the 1084 bricks and two columns (`notes/problems/gillibert-large-p.md`) |
| `scripts/fair_pq_boards.cpp` | the 4 × 5 board: for each of the 10,321,920 ways of joining the ends of its rows and columns outside, a change of some of its edges that leaves one loop |
| `scripts/fair_pq_towers_scan.cpp` | every cut of ℤ/p into towers for the step sizes 1/r, 1, r, in the three directions: the longest that the shortest side of a box can be (1 for r = 22, p = 245411) |
| `scripts/fair_pq_short_relations.cpp` | for q = 5, the pairs (p, r) with a relation i/r + j + k r = 0 modulo p of size below D: their number, the largest p and the sum of the p |
| `scripts/fair_pq_two_levels.py` | orders of ℤ/p with steps ±1 and ±k in turn, for k = 1, 2, 3, 5, 7 and every p, and the paths they give between two levels, tested on the graph with the count of each class |
| `scripts/fair_pq_snake.py` | a set with a step of the normal subgroup and its conjugate: the snake through the cosets, the mixture with the paths level by level, and the count of the use of every edge; needs no search |
| `scripts/fair_pq.h`, `scripts/fair_pq_arith.py` | arithmetic shared by the `fair_pq_*` programs (C++ and Python): powers modulo p, primes p ≡ 1 modulo q, the residues of order q, the pieces of a graph |
| `scripts/seventh_drills.py` | the 51 seventh chords (and the 39 without major sevenths) joined by half steps: neighbours by kind, closed walks, spanning trees, the Perron eigenvalue, and a drill that plays every change once in one direction (checks `SeventhChords.lean`) |
| `scripts/progression_distance.py` | edit distance and cyclic edit distance between chord progressions, by brute force: one-sided rotation and the triangle inequality on short words, examples on the P, L, R graph (checks `ProgressionDistance.lean`, `CyclicEditDistance.lean`) |
| `scripts/change_drills.py` | practice drills: drills through every change between 3 and 4 chords counted by search against the formula, the spanning trees of P, L, R and of the strong root moves, and drills that never step straight back for 3 to 6 chords with their tables (checks `ChangeDrills.lean`) |
| `scripts/return_times.py` | mean return times of random chord progressions in exact fractions, by the first-step equations, and a rule pulling towards home (checks `ReturnTimes.lean`) |

## Setup

Lean (via [elan](https://github.com/leanprover/elan)) and [uv](https://docs.astral.sh/uv/).
Run `lake` from the root of the repository: `lean-toolchain` there tells elan which Lean to use, and
no default toolchain is needed (`CLAUDE.md`, "Running Lean here", has the method for worktrees).

```
lake exe cache get    # compiled Mathlib, PaperLib and their dependencies, several GB: once
lake build            # the library, without the 3487 count: about 7 min after the cache
lake build TwelveNotes  # the 747 count by levels, a cross-check of the sweep: about 5 min
lake build TwelveHex  # the 3487 count: about 20 min more, up to 18 GB of memory
lake build BackbiteHex  # backbites on hexagonal pads: about 4 min, up to 21 GB of memory
lake build CrossChecks  # cross-checks of general results (SevenHex, OrbitCoverSeven, ...)
lake build PaperLibDroppedUnused  # the copies of dropped PaperLib code nothing uses yet: about 5 min on one core
uv run scripts/lts_scan.py
```

`lean-toolchain` and the PaperLib release in `lakefile.toml` (Lean 4.37; for now a commit of
PaperLib's main branch, until its next release tag) move together. Left to
Solve still checks proofs against formal-conjectures at Lean 4.33.1: `lakefile.toml` records the
commit it serves, the scan warns when that changes, and a proof meant for the site is checked
against its pin before it is sent.

## Licence

Apache License 2.0 (`LICENSE`), like formal-conjectures, PaperLib and Mathlib. Statements taken from
formal-conjectures keep their own header. The files under `CFSG/` are Axiom Math's, with their
`LICENSE`, but for `CFSG/ThirdParty/QiuzhenCFSG/`, by Tianjiao Nie and contributors, with its own; those under `Maroti/` and `join/Maroti/` are Mahdi JafariRaviz's, each with its `LICENSE` and the changes made listed in its
`README.md`. The files under `Cui/` are Fangge Cui's, under the MIT License (`Cui/LICENSE`, changes in `Cui/README.md`).

## Continuous integration

`.github/workflows/lean.yml` runs when Lean files or the pins change: it fetches the caches of Mathlib and PaperLib,
builds the default target (Lake rebuilds only what a change touches, the build being cached),
compiles the drafts, and checks with `scripts/CheckAxioms.lean` that the library uses only
`propext`, `Classical.choice` and `Quot.sound`. `TwelveHex` (about 18 GB of memory),
`BackbiteHex` (about 21 GB) and `TwelveNotes` (the 747 count by levels, about 5 min; the default
target proves it by the sweep, `SweepSquare`) are built by hand, and so are the cross-checks
(`CrossChecks`: `SevenHex`, `OrbitCoverSeven`, `ChordVocabularyTies`, `LerdahlMoreFig10`), and so are
the copies of `PaperLibDropped/` that nothing uses yet (`PaperLibDroppedUnused`). `.github/workflows/scripts.yml` checks that the scripts compile when they change.
