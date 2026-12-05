import Mathlib

/-!
# Swaps between connected fundamental domains of a periodic graph (our own generalisation)

**Draft, built 2026-12-03** against the pinned formal-conjectures (Lean 4.33.1, its Mathlib):
`lake env lean notes/drafts/periodic-swaps.lean` reports one `sorry` (the body of `main`) and
nothing else. The definitions are repeated, with no `sorry`, in
`MusicConjectures/PeriodicGraphs.lean`, with what is proved about them.

This is not a problem of Left to Solve. It widens the statement kept for MathOverflow 92966
(`notes/drafts/mo-92966.lean`: the grid of ℤⁿ and a subgroup of finite index) to other
repeating patterns of cells: the hexagonal pads (ℤ² with six neighbours), and the triangles of
the Tonnetz joined by a side, where the 24 orbits are the 24 triads.

Definitions, for a graph `G` on `V` and a group `Γ` acting on `V`: a connected fundamental
domain is a set of vertices with exactly one vertex in each orbit, connected as a vertex-induced
subgraph. One step is either a swap (one vertex replaced by another) or moving the whole domain
by an element of `Γ`.

The steps by `Γ` are needed: with swaps alone the claim is false. On the grid of ℤ² with the
subgroup of the points whose second coordinate is even, a domain is two cells one above the
other, a swap keeps them in their column, and the domain one column further is not reached
(proved: `MusicConjectures.Periodic.not_pureSwap_column`).

**Proved 2026-12-03** in the library (not in this file, which keeps its `sorry`):
`MusicConjectures.Periodic.periodic_main` (`MusicConjectures/FoldedGraph.lean`) has exactly the
statement of `main` below; the tree lemma is `MusicConjectures.LeafExchange.leafEx_linked`.
Axioms propext, Classical.choice, Quot.sound.

**The hypothesis.** `Γ` acts by automorphisms, freely, with finitely many orbits, and the
*folded graph* has no cut vertex. The folded graph has the orbits as vertices, one edge for each
orbit of edges of `G` between two different orbits; it is not built here: "no cut vertex" is
stated in `G` itself (hypothesis `noCut` of `main`): for any orbit `Γ • x` and any two vertices
`y`, `z` outside it, a walk of `G` goes from `y` to some vertex of the orbit of `z` without
meeting `Γ • x`. The argument on paper is in `notes/problems/mo-92966.md`, section "A proof by
the folded graph and its trees": a connected domain is a lifted spanning tree of the folded
graph, a swap is a lifted leaf exchange, and in a graph with no cut vertex any two spanning
trees are linked by leaf exchanges.

**Weaker hypotheses fail.**

- *Any graph* (automorphisms, free, finitely many orbits, `G` connected): false. A comb (an
  infinite path with one tooth on each vertex, `ℤ` moving it two vertices along; four orbits)
  refutes it: a connected domain is two neighbouring vertices of the path with their teeth, no
  swap changes it, and moving by `ℤ` keeps the parity of its first vertex (proved:
  `MusicConjectures.Periodic.not_general`). Its folded graph has cut vertices.
- *Any Cayley graph with any subgroup* (a first correction, 2026-12-02): false too. The free
  group on x, y acting on four points a, u, v, b by x = (a u)(v b), y = (u v), and `Γ` the
  stabiliser of a (index 4, not normal): the Cayley graph is a tree, its folded graph is the
  path a, u, v, b with every edge doubled, and the 8 domains up to `Γ` fall in 2 groups of 4
  (`scripts/leaf_exchange.py --free`; the note above).
- *Cayley graphs with a normal subgroup* are a special case of `main`: the folded graph is then
  a Cayley graph of the finite quotient group, all its vertices are alike, and a connected
  finite graph always has a vertex that is not a cut vertex. This covers the square and
  hexagonal pads (`ℤ²`, commutative) and the triangles of the Tonnetz.

Evidence for `main` (enumeration, not a proof): `scripts/periodic_swaps.py`, one group up to `Γ`
for every note grid on a clock of at most 6 notes with four, six and eight neighbours and with
triangles, and for the 12-note grid with steps 4 and 3 with four and six neighbours. The triads
of the Tonnetz (12 notes, steps 4 and 3, triangles: 24 orbits): 1402584 domains up to `Γ`, all
reached from one by steps (`scripts/region_count.cpp`, `scripts/region_walk.cpp`). Random
graphs with no cut vertex, the tree lemma itself: `scripts/leaf_exchange.py --random 3000`
(1387 graphs with no cut vertex, one group in each).
-/

namespace MusicConjectures.Periodic

variable {V : Type*}

/-- A fundamental domain for the action of `Γ`: exactly one vertex in each orbit. -/
def IsFundamentalDomain (Γ : Type*) [Group Γ] [MulAction Γ V] (D : Set V) : Prop :=
  ∀ x : V, ∃! d : V, d ∈ D ∧ ∃ γ : Γ, γ • d = x

/-- A fundamental domain that is connected as a vertex-induced subgraph of `G`. -/
def IsConnectedDomain (G : SimpleGraph V) (Γ : Type*) [Group Γ] [MulAction Γ V] (D : Set V) :
    Prop :=
  IsFundamentalDomain Γ D ∧ (G.induce D).Connected

/-- One step: the domain moved by an element of `Γ`, or one vertex replaced by another. -/
def Step (Γ : Type*) [Group Γ] [MulAction Γ V] (D E : Set V) : Prop :=
  (∃ γ : Γ, E = (γ • ·) '' D) ∨ ∃ x ∈ D, ∃ y : V, E = insert y (D \ {x})

/-- Any connected fundamental domain is reached from any other by steps, through connected
fundamental domains, when `Γ` acts on `G` by automorphisms, freely, with finitely many orbits,
and the folded graph has no cut vertex (`noCut`: outside any orbit, a vertex reaches the orbit
of any other by a walk that avoids it). -/
theorem main : ∀ (V Γ : Type) [Group Γ] [MulAction Γ V] (G : SimpleGraph V),
    (∀ (γ : Γ) (x y : V), G.Adj x y → G.Adj (γ • x) (γ • y)) →
    (∀ (γ : Γ) (v : V), γ • v = v → γ = 1) →
    Finite (MulAction.orbitRel.Quotient Γ V) →
    (∀ x y z : V, y ∉ MulAction.orbit Γ x → z ∉ MulAction.orbit Γ x →
      ∃ γ : Γ, ∃ p : G.Walk y (γ • z), ∀ v ∈ p.support, v ∉ MulAction.orbit Γ x) →
    ∀ D E : {D : Set V // IsConnectedDomain G Γ D},
      Relation.ReflTransGen (fun A B : {D : Set V // IsConnectedDomain G Γ D} =>
        Step Γ A.1 B.1) D E := by
  sorry

end MusicConjectures.Periodic
