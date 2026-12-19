# arxiv-2504.16205: the triad graphs are bicirculants; do they all close into a tour?

| | |
|---|---|
| Id on Left to Solve | `arxiv-2504.16205` (nothing taken, nothing sent) |
| Source | S. Bonvicini, T. Pisanski and A. Žitnik, "All generalized rose window graphs are hamiltonian", arXiv:2504.16205 (v3), Conjecture 1 p. 2 |
| Tag | B: the graphs of the 24 triads under P, L, R and of every note clock's triads (`MusicConjectures/Paths/FairClock.lean`, `triad`) |
| State here | proved in Lean for every connected triad graph (`triad_isHamiltonian`, from Alspach–Zhang); counts to 16 notes computed, not proved |

## The question (our words)

A **bicirculant** is a regular graph with a rotation that has exactly two orbits of the same
size. The conjecture: every connected bicirculant is Hamiltonian, except the single edge and the
generalized Petersen graphs GP(m, 2) with m ≡ 5 (mod 6), which are known not to be (B. Alspach,
1983, as the paper recalls, p. 2). The paper proves it for the quartic bicirculants with two
edges from each vertex to the other orbit, the generalized rose window graphs (Thm 1.1, p. 2).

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
  about bicirculants in general, which these do not exhaust. The paper itself says so (p. 2):
  cubic bicirculants with all three edges between the orbits are the cyclic Haar graphs, a class
  of Cayley graphs of dihedral groups, done by Alspach and Zhang, so that all connected cubic
  bicirculants are covered; it also recalls that whether every Cayley graph of a dihedral group
  is Hamiltonian is not known.
- Stronger, for even note clocks: a connected Cayley graph of valency at least 3 on a
  generalized dihedral group whose order is divisible by 4 is Hamilton-laceable when bipartite
  (B. Alspach, C. C. Chen and M. Dean, "Hamilton paths in Cayley graphs on generalized dihedral
  groups", Ars Math. Contemp. 3 (2010) 29–47, Thm 1.8, p. 31). The triad graphs are bipartite
  (majors, minors), so for n even every major triad is joined to every minor triad by a
  Hamiltonian path. For n odd that theorem does not apply; whether every honeycomb toroidal
  graph is Hamilton-laceable is B. Alspach's Research Problem 1 ("Honeycomb toroidal graphs",
  Bull. ICA 91 (2021), p. 8 of arXiv:2007.05133).
- PaperLib (v4.36.0): `GeneralizedPetersen/Basic.lean` defines the generalized
  Petersen graphs, with nothing on Hamiltonian cycles (not used); `CayleyHamiltonian.lean` covers
  Cayley graphs of **abelian** groups (a classical result, shown independently by several
  authors: D. Witte and J. A. Gallian, Discrete Math. 51 (1984), p. 295; PaperLib names it after
  Marušič), not dihedral ones, so it does not give the triad
  graphs a cycle; its translations and connectedness criterion are used for them (below).

## Proved here (Lean, `MusicConjectures/Paths/TriadCycles.lean`)

- **`triad_isHamiltonian`**: on any note clock of at least 2 notes, if the differences of the
  offsets generate the note clock (`a (c 1 − c 0) + b (c 2 − c 0) = 1`, the connected case), the
  triad graph is Hamiltonian (Mathlib's `SimpleGraph.IsHamiltonian`): the three reflections then
  generate the dihedral group (`closure_triadGens`) and Alspach–Zhang (below) applies. It was
  first proved only for two moves differing by a unit, by alternating them once round all 2n
  triads (a snake of `FairClock`); that proof was removed as a special case.
- **`plr_isHamiltonian`**: the 24 triads under P, L, R (`9 − 4 − 4 = 1`); one such cycle is the
  alternation L, R, L, R, ..., the cycle of fifths read on the triads.
- The number of Hamiltonian cycles there, **62** (the number G. Albini and S. Antonini found by
  computer, MCM 2009, CCIS 38, §3 p. 5), is proved too
  (`KnownResults/Combinatorics/Graph/PLRHamiltonianCycles.lean`,
  `NeoRiemannian.card_isHamiltonianCycle_plrGraph`).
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

- Every row up to 16 notes has two offsets differing by a unit (each class contains 0 and 1).
- The first note clock with a connected triad graph where **no** two offsets differ by a unit:
  **30 notes, offsets 0, 2, 5** (differences 2, 3, 5, each sharing a factor with 30).
- `KnownResults/Combinatorics/Graph/DihedralHamiltonian.lean` (via `BrickHamiltonian.lean`) now
  formalizes Alspach and Zhang (1989), Theorem 3.1 (`DihedralGroup.isHamiltonian_mulCayley_of_card_three`
  and `DihedralGroup.isHamiltonian_mulCayley_three_reflections`), and
  `MusicConjectures/Paths/TriadCycles.lean` bridges it to every connected triad graph (`2 ≤ n`,
  `triad_isHamiltonian_of_connected` / `triad_isHamiltonian_of_closure` / `triad_isHamiltonian`),
  the 30-note non-unit case included (`5 − 2 − 2 = 1`).

## What could be done here

- The counts as a sequence (2 n triads, n notes): whether they are in the literature or the OEIS
  (the 62 at 12 notes is, above).

## Not verified

The site's page and
Lean statement; the counts (one program, checked only at 12 notes, offsets 0 1 4, by the Lean
count of 62, which is also Albini and Antonini's).
