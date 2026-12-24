# arxiv-2504.16205: the triad graphs are bicirculants; do they all close into a tour?

| | |
|---|---|
| Id on Left to Solve | `arxiv-2504.16205` (nothing taken, nothing sent) |
| Source | S. Bonvicini, T. Pisanski and A. Žitnik, "All generalized rose window graphs are hamiltonian", arXiv:2504.16205 (v3), Conjecture 1 p. 2 |
| Tag | B: the graphs of the 24 triads under P, L, R and of every note clock's triads (`MusicConjectures/Paths/FairClock.lean`, `triad`) |
| State here | **the conjecture is proved in Lean** (`SimpleGraph.exists_isHamiltonianCycle_of_rotation`), stated as on the site. In parts: for the cyclic Haar graphs (webs of chords) of any valence, on every note clock (`web_isHamiltonian_of_connected`, after Chen et al.; the source's Proposition 5.1, for at most three distinct prime factors, is `web_isHamiltonian`), so for every connected triad graph too (`triad_isHamiltonian`, from Alspach–Zhang); for every connected bicirculant with two or more edges from each vertex to the other orbit (`isHamiltonian_bicirculant_of_nontrivial`); counts to 16 notes computed, not proved |

Learning path: [`../learning/chord-web-tours.md`](../learning/chord-web-tours.md), with a page to play the tours, [`../learning/chord-web-tour.html`](../learning/chord-web-tour.html).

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

More generally a chord S of any size gives its **web**: each of its n transpositions joined to the
notes it holds (`FairMoves.graph S`), the cyclic Haar graph H(n; S). A Hamiltonian cycle is a tour
through every transposition and every note once, each chord reached by a note it shares with the one
before.

## What is known

- **At most three prime factors.** A connected cyclic Haar graph H(m; S) with |S| ≥ 4 is Hamiltonian
  when m is a product of at most three prime powers: the source, Proposition 5.1, p. 17, repeated
  as Lemma 5.1, p. 16 of S. Bonvicini, T. Pisanski and A. Žitnik, "On the hamiltonian bicirculants",
  arXiv:2510.23420 (v1). Three offsets are found whose differences generate, and Alspach–Zhang (below)
  applies. This is what is proved here in Lean.
- **Everything reduces to cyclic Haar graphs.** S. Bonvicini, T. Pisanski and A. Žitnik, "On the
  hamiltonicity problem of bicirculants: a reduction to cyclic Haar graphs", arXiv:2604.21607: a
  connected bicirculant with at most three edges from each vertex to the other orbit is Hamiltonian
  but for the known exceptions (Theorem 1.1, p. 3), and if every connected cyclic Haar graph of
  valence at least 4 is Hamiltonian, so is every connected bicirculant with at least four such edges
  (Theorem 1.3, p. 3). Their Theorem 1.5, p. 3 settles, for at least four such edges, every even
  m < 9240 and, when those edges form a connected graph, every odd m < 3465. Among the first cases left
  open (p. 24): m = 3465 with offsets {0, 35, 77, 275}.
- **A preprint claims the rest.** J. Chen, J. Ou, Y.-L. Qin, B. Xia and K. Yuan, "Hamilton cycles in
  generalized dihedral Cayley graphs and digraphs", arXiv:1810.13311 (v3), Theorem 1.3, p. 2, claims
  a directed Hamilton cycle in every connected Cayley digraph on a generalized dihedral group of
  order at least 4. With its Lemma 2.2(a), p. 3 (a Haar graph of an abelian group is such a Cayley
  graph), that would cover every connected cyclic Haar graph. It is a claim of a preprint, not
  checked here.
- Cyclic Haar graphs with three offsets are cubic Cayley graphs of dihedral groups (the reflections
  r ↦ c − r generate them), and B. Alspach and C.-Q. Zhang (Ars Combin. 28 (1989), Theorem 3.1
  p. 105) proved every cubic Cayley graph of
  a dihedral group Hamiltonian. So every connected triad graph is Hamiltonian; the conjecture is
  about bicirculants in general, which these do not exhaust. The paper itself says so (p. 2):
  cubic bicirculants with all three edges between the orbits are the cyclic Haar graphs, a class
  of Cayley graphs of dihedral groups, done by Alspach and Zhang, so that all connected cubic
  bicirculants are covered; it also recalls that whether every Cayley graph of a dihedral group
  is Hamiltonian is not known.
- Stronger, for even note clocks and a chord of any size: a connected Cayley graph of valency at least 3 on a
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

## Proved here (Lean): the web of a chord of any size

- **`SimpleGraph.isHamiltonian_cyclicHaar`**
  (`KnownResults/Combinatorics/Graph/CyclicHaarHamiltonian.lean`): for n ≥ 2 with at most three
  distinct prime factors, every connected cyclic Haar graph modulo n is Hamiltonian, whatever the
  number of offsets. It is the source's Proposition 5.1, p. 17, with its proof;
  `isHamiltonian_cyclicHaar_of_lt` is the case n < 210.
- **`web_isHamiltonian`**, `web_isHamiltonian_of_lt`, `web_isHamiltonian_twelve`,
  `web_isHamiltonian_twentyFour` (`MusicConjectures/Paths/ChordWebTours.lean`): the same read on
  chords.
- **Two tours written out** and checked by the kernel, each a pattern of four chords repeated that uses
  every interval of the chord (`scripts/web_tours.py`): `isTour_seventh`, the dominant seventh chord
  {0, 4, 7, 10} on 12 notes, through the roots 0 5 11 2 4 9 3 6 8 1 7 10; `isTour_neutralSeventh`, the
  chord {0, 7, 14, 20} on 24 notes.
- **`SimpleGraph.isHamiltonian_cyclicHaar_of_connected`** (`CyclicHaarAll.lean`), on chords
  **`web_isHamiltonian_of_connected`**: every connected web, on any number of notes. It follows Chen et al.
  (above) with changes that also cover even n: a count of cyclic permutations (`CyclicCut.hasManyCuts`) gives
  the paths that are joined. The kernel checks the count up to 1440000, by a table below 2000 and by an
  estimate checked on ranges above; from there on the estimate is proved. For
  their count, for odd modulus (Proposition 3.2, p. 5), we could not verify display (18), p. 9, and so
  Lemma 3.5 and display (19), pp. 8–10, because summation by parts gives us Φ(n) = φ(1) + … + φ(n) where
  the display has φ(n). Our proof uses Φ(n) there, with a sharper bound for the remainder; and numbers of
  cosets that are coprime in pairs take the place of odd order.
- **Two or more edges to the other orbit**: `SimpleGraph.isHamiltonian_bicirculant_of_nontrivial`
  (`BicirculantTwoSpokes.lean`): every connected bicirculant with at least two *spokes* (edges to the other orbit)
  at each vertex, and as many steps in both orbits, is Hamiltonian. The reduction to cyclic Haar graphs is that of
  S. Bonvicini, T. Pisanski and A. Žitnik, preprints arXiv:2510.23420 (v1) and arXiv:2604.21607 (v1), with two
  changes. A cycle grows over the components of the spokes by L. Pósa's rotation ("Hamiltonian circuits in random
  graphs", Discrete Math. 14 (1976), 359–364), in place of the theorem on rose window graphs and an induction on the
  spokes. And in arXiv:2510.23420, Theorem 1.3, Case 1, p. 17, we could not verify the Hamilton path between two
  given vertices of a component, because in a bipartite component there is one only between opposite colours, which
  the text does not discuss; our proof takes the step of half the circle off and closes two halves instead
  (`BicirculantHalfStep.lean`).
- **One spoke at each vertex**: `SimpleGraph.iGraphTheorem` (`IGraphHamiltonian.lean`): every connected I-graph is
  Hamiltonian, except G(n, 2) with n ≡ 5 (mod 6). This is known: B. Alspach, J. Combin. Theory Ser. B 34 (1983), 293–312,
  Theorem 3, p. 294, for the generalized Petersen graphs, and S. Bonvicini and T. Pisanski, Ars Math. Contemp. 12 (2017), 1–24, for the
  others. Alspach's second exception, GP(n, n/2) with n divisible by 4 and at least 8, does not arise in the conjecture:
  its outer vertices have three neighbours and its inner ones two, so it is not regular. The proof here is ours and relies on none of their
  results; one part takes up an idea of the second paper (Theorem 2.2 and Section 6, pp. 15–20). A cycle is drawn on a small window of notes by the edges it leaves
  out, the kernel checks the drawing, and the drawing grows by four rows or four columns at a time. More steps are then
  added as in arXiv:2510.23420, Proposition 4.1, pp. 13–15 (`BicirculantOneSpoke.lean`).
- **The conjecture**: `SimpleGraph.exists_isHamiltonianCycle_of_rotation` (`BicirculantConjecture.lean`): a regular
  connected graph of degree 2 or more on `ZMod m × Fin 2`, kept by the rotation, has a Hamilton cycle unless it is
  isomorphic to a G(m', 2) with m' ≡ 5 (mod 6).
- Where three offsets do not suffice: on 210 notes no three notes of {0, 6, 20, 195} generate, though its
  web is connected. For even n Alspach, Chen and Dean's theorem (above) gives the tour on paper; the first
  odd number with four prime factors is 1155.
- Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## Against the site's version of Lean

The proof here is for this repository's Lean and Mathlib; the site is served by formal-conjectures on Lean and Mathlib
4.33.1. The names the proof uses were compared with Mathlib at that tag; it was **not compiled** there. The proof of the
conjecture is 55 files, about 17,400 lines. To port:

- **Renamed since**: `ite_eq_left`, `ite_eq_right` (there `if_pos`, `if_neg`), in 10 files.
- **Newer than 4.33.1 in Mathlib**, to replace or copy: `Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support`,
  `Walk.isHamiltonianCycle_iff_isHamiltonian_tail_and_le_card`, `Walk.IsHamiltonian.isHamiltonian_of_adj`,
  `Equiv.Perm.supportFinset`, `Nat.totient_mul_of_dvd`, in 7 files.
- **Tau Ceti**, which formal-conjectures does not import: arc-transitive graphs (`ArcTransitiveHaar.lean`) and one bound on
  sums of numbers of divisors (`TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds`); both would be copied with
  their proofs.
- Every Mathlib module imported here exists at that tag. What a tactic finds by itself (`simp`, `omega`) can only be checked
  by compiling.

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

The counts (one program, checked only at 12 notes, offsets 0 1 4, by the Lean
count of 62, which is also Albini and Antonini's).
