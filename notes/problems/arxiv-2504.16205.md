# arxiv-2504.16205: the triad graphs are bicirculants; do they all close into a tour?

| | |
|---|---|
| Id on Left to Solve | `arxiv-2504.16205` (nothing taken, nothing sent) |
| Source | S. Bonvicini, T. Pisanski and A. Žitnik, arXiv:2504.16205, Conjecture 1 p. 2 |
| Tag | B: the graphs of the 24 triads under P, L, R and of every note clock's triads (`MusicConjectures/FairClock.lean`, `triad`) |
| State here | proved in Lean for every triad graph with two moves differing by a unit of the note clock (`triad_isHamiltonian`); counts to 16 notes computed, not proved |

## The question (our words)

A **bicirculant** is a graph with a rotation that has exactly two orbits of the same size. The
conjecture, as reported: every connected bicirculant is Hamiltonian, except the single edge and
the generalized Petersen graphs GP(m, 2) with m ≡ 5 (mod 6), which are known not to be.

## In music (our reading)

On a note clock of n notes, take the n major triads and the n minor triads, and three moves joining
the major triad on r to the minor triads on r + c₀, r + c₁, r + c₂. On 12 notes with offsets 0, 4,
9 the moves are P, L and R. Transposing by one step is a rotation with two orbits (majors and
minors), and no edge stays inside an orbit: the graph is a bicirculant, a **cyclic Haar graph**.
It is bipartite, so never one of the exceptions GP(m, 2) with m odd. A Hamiltonian cycle is a
progression through every major and minor triad once that comes back to its first chord.

## What is known

- Cyclic Haar graphs with three offsets are cubic Cayley graphs of dihedral groups (the reflections
  r ↦ c − r generate them), and B. Alspach and C.-Q. Zhang (Ars Combin. 28 (1989), Theorem 3.1
  p. 105) proved every cubic Cayley graph of
  a dihedral group Hamiltonian. So every connected triad graph is Hamiltonian; the conjecture is
  about bicirculants in general, which these do not exhaust.
- PaperLib (v4.36.0): `GeneralizedPetersen/Basic.lean` defines the generalized
  Petersen graphs, with nothing on Hamiltonian cycles (not used); `CayleyHamiltonian.lean` covers
  Cayley graphs of **abelian** groups (Marušič), not dihedral ones, so it does not give the triad
  graphs a cycle; its translations and connectedness criterion are used for them (below).

## Proved here (Lean, `MusicConjectures/TriadCycles.lean`)

- **`triad_isHamiltonian`**: on any note clock of at least 2 notes, if two of the three moves differ
  by a unit of the note clock, the triad graph is Hamiltonian (Mathlib's `SimpleGraph.IsHamiltonian`).
  The two moves alternated go once round all 2n triads: it is the snake of
  `MusicConjectures/FairClock.lean` when it is a single ring, closed by the move it started with.
- **`plr_isHamiltonian`**: the 24 triads under P, L, R (L and R differ by 5, a unit mod 12): the
  alternation L, R, L, R, ... is the cycle of fifths read on the triads.
- The number of Hamiltonian cycles there, **62**, is proved too
  (`MusicConjectures/BackbiteCycles.lean`, `card_hamCycles_plr`, cycles as edge sets).
- **Cayley graphs**: every triad graph is Mathlib's `mulCayley` of `DihedralGroup n`
  by the three reflections `sr (c i)` (`triadIso`), so vertex-transitive
  (`vertexTransitive_triad`, PaperLib's translations) and connected exactly when the reflections
  generate (`connected_triad_iff`); for P, L, R, `closure_plr`: `sr 0`, `sr 4`, `sr 9` generate
  the dihedral group of order 24.
- Axioms: `propext`, `Classical.choice`, `Quot.sound`. Ours: the statement and proof (no source).

## Computed here (`scripts/bicirculant_cycles.py`, enumeration, not proved)

Offsets up to the maps x ↦ u x + v of the note clock (u a unit), which give isomorphic graphs; only
connected simple graphs. Cycles counted once, whatever their start and direction.

| Notes | Offsets: Hamiltonian cycles |
|---|---|
| 3 | 0 1 2: 6 |
| 4 | 0 1 2: 6 |
| 5 | 0 1 2: 8 |
| 6 | 0 1 2: 8; 0 1 3: 12 |
| 7 | 0 1 2: 10; 0 1 3: 24 |
| 8 | 0 1 2: 10; 0 1 3: 6; 0 1 4: 24 |
| 9 | 0 1 2: 12; 0 1 3: 32 |
| 10 | 0 1 2: 12; 0 1 3: 44; 0 1 5: 48 |
| 11 | 0 1 2: 14; 0 1 3: 36 |
| 12 | 0 1 2: 14; 0 1 3: 50; **0 1 4: 62** (P, L, R); 0 1 5: 52; 0 1 6: 96 |
| 13 | 0 1 2: 16; 0 1 3: 120; 0 1 4: 120 |
| 14 | 0 1 2: 16; 0 1 3: 88; 0 1 4: 88; 0 1 7: 192 |
| 15 | 0 1 2: 18; 0 1 3: 140; 0 1 4: 128; 0 1 5: 172; 0 1 6: 162 |
| 16 | 0 1 2: 18; 0 1 3: 262; 0 1 4: 160; 0 1 7: 138; 0 1 8: 384 |

- Every row up to 16 notes has two offsets differing by a unit (each class contains 0 and 1), so
  `triad_isHamiltonian` covers all of them.
- The first note clock with a connected triad graph where **no** two offsets differ by a unit:
  **30 notes, offsets 0, 2, 5** (differences 2, 3, 5, each sharing a factor with 30). The script
  finds a Hamiltonian cycle there (as Alspach–Zhang says it must); our proof does not reach it.

## What could be done here

- The 30-note case in Lean by one checked cycle (a `decide` on 60 vertices, cheap), then the
  general case without a unit difference, which is Alspach–Zhang's argument (long).
- The counts as a sequence (2 n triads, n notes): whether they are in the literature or the OEIS.

## Not verified

The conjecture, its exceptions and Alspach–Zhang's theorem; the site's page and
Lean statement; the counts (one program, checked only at 12 notes, offsets 0 1 4, by the Lean
count of 62).
