module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
public import KnownResults.GroupTheory.SpecificGroups.NeoRiemannian

/-!
# The 62 Hamiltonian cycles of the 24 triads joined by P, L and R

In music: a Hamiltonian cycle of the triads under P, L and R is a progression that plays each of
the 24 major and minor triads once, each step a P, L or R move (two notes kept, the third moved
by a semitone or a tone), and comes back to its first triad by one more such move. Read up to
where it starts and which way it goes, there are exactly 62 of them.

## Statement here

* `NeoRiemannian.plrGraph`: the graph on the 24 triads (`NeoRiemannian.Triad`) joining `x` to
  `P x`, `L x` and `R x` (`NeoRiemannian.P`, `L`, `R`); each triad has three neighbours
  (`NeoRiemannian.plrGraph_adj_iff`).
* `NeoRiemannian.card_isHamiltonianCycle_plrGraph`: the edge sets of the closed walks `p` with
  `p.IsHamiltonianCycle` (Mathlib's `SimpleGraph.Walk.IsHamiltonianCycle`) are 62. Counting edge
  sets counts each cycle once, whatever its start and its direction, as the source does.

## Proof

A search the kernel runs (`decide +kernel`), proved complete. `SimpleGraph.listPathsTo` lists, as
plain lists of vertices, the supports of the paths of a given length ending at a fixed vertex,
built backwards one neighbour at a time (`SimpleGraph.mem_listPathsTo`: exactly the supports of
the paths of that length). Closing those of `n` edges, on `n + 1` vertices, whose first vertex is
joined to the fixed vertex gives every Hamiltonian cycle through it, and only those
(`SimpleGraph.listHamiltonianCycleEdges`, as edge sets). Every Hamiltonian cycle passes through
the fixed vertex and rotating it there keeps its edges (Mathlib's
`SimpleGraph.Walk.rotate_edges`), so the count is the number of distinct edge sets in that list
(`SimpleGraph.natCard_edgeSets_isHamiltonianCycle`). For the triads the neighbours are read in a
table of literals (`NeoRiemannian.plrNeighbors`, checked against P, L, R), the search visits
64 154 paths and closes 124 of them, each cycle once in each direction; the kernel check takes
about a minute.

## Source

* G. Albini, S. Antonini, "Hamiltonian cycles in the topological dual of the Tonnetz", in
  *Mathematics and Computation in Music* (MCM 2009), Communications in Computer and Information
  Science 38, Springer (2009) 1–10: §3 p. 5, the 62 Hamiltonian cycles, found by computer;
  pp. 6–7, their eight classes under the 24 symmetries of the graph (not stated here).
* The graph itself is the "chicken-wire torus" of J. Douthett, P. Steinbach, "Parsimonious
  graphs: a study in parsimony, contextual transformations, and modes of limited
  transposition", *J. Music Theory* 42 (1998), pp. 246–249.

Ours: the Lean statements and the proof (the search and its completeness).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- One step of the search: the lists `w :: l` for the candidates `w ∈ nbrs v` of the first
vertex `v` of `l` that are not already on `l`. -/
def extendPath (nbrs : V → List V) : List V → List (List V)
  | [] => []
  | v :: t => ((nbrs v).filter (· ∉ v :: t)).map (· :: v :: t)

/-- The supports of the paths of length `k` ending at `v₀`, found by a search from `v₀`. -/
def listPathsTo (nbrs : V → List V) (v₀ : V) : ℕ → List (List V)
  | 0 => [[v₀]]
  | k + 1 => (listPathsTo nbrs v₀ k).flatMap (extendPath nbrs)

/-- The edges along a list of vertices: each vertex with the next. -/
def edgesOfSupport (l : List V) : List (Sym2 V) :=
  (l.zip l.tail).map fun x => s(x.1, x.2)

/-- The edge sets of the Hamiltonian cycles through `v₀` of a graph on `n + 1` vertices: the
paths of `n` edges ending at `v₀` whose first vertex is joined to `v₀`, closed by that edge. -/
def listHamiltonianCycleEdges (nbrs : V → List V) (v₀ : V) (n : ℕ) : List (Finset (Sym2 V)) :=
  (listPathsTo nbrs v₀ n).filterMap fun
    | u :: t => if u ∈ nbrs v₀ then some (edgesOfSupport (v₀ :: u :: t)).toFinset else none
    | [] => none

variable {G : SimpleGraph V} {nbrs : V → List V} (hn : ∀ x y, G.Adj x y ↔ y ∈ nbrs x)
  {v₀ : V}
include hn

omit [DecidableEq V] hn in
/-- The edges of a walk are the edges along its support. -/
theorem Walk.edges_eq_edgesOfSupport {u v : V} (p : G.Walk u v) :
    p.edges = edgesOfSupport p.support := by
  induction p with
  | nil => simp [edgesOfSupport]
  | cons h q ih =>
    cases q with
    | nil => simp [edgesOfSupport]
    | cons h' q' => simp_all [edgesOfSupport]

omit hn in
theorem isHamiltonian_tail_cons {u : V} (h : G.Adj v₀ u) (q : G.Walk u v₀) :
    (Walk.cons h q).tail.IsHamiltonian ↔ q.IsHamiltonian := by
  rw [Walk.tail_cons]
  exact Walk.isHamiltonian_copy

/-- **The search is complete**: it lists exactly the supports of the paths of length `k` ending
at `v₀`. -/
theorem mem_listPathsTo (k : ℕ) (l : List V) :
    l ∈ listPathsTo nbrs v₀ k ↔
      ∃ (v : V) (q : G.Walk v v₀), q.IsPath ∧ q.length = k ∧ q.support = l := by
  induction k generalizing l with
  | zero =>
    simp only [listPathsTo, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨v₀, .nil, .nil, rfl, rfl⟩
    · rintro ⟨v, q, -, hq, rfl⟩
      cases q with
      | nil => rfl
      | cons => simp at hq
  | succ k ih =>
    simp only [listPathsTo, List.mem_flatMap]
    constructor
    · rintro ⟨l', hl', hl⟩
      obtain ⟨v, q, hq, rfl, rfl⟩ := (ih l').mp hl'
      obtain ⟨t, ht⟩ : ∃ t, q.support = v :: t := ⟨_, q.cons_tail_support.symm⟩
      rw [ht, extendPath] at hl
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hl
      obtain ⟨w, ⟨hw, hwq⟩, rfl⟩ := hl
      rw [← ht] at hwq
      exact ⟨w, .cons ((hn _ _).mpr hw).symm q, (Walk.cons_isPath_iff _ _).mpr ⟨hq, hwq⟩,
        rfl, by simp [ht]⟩
    · rintro ⟨v, q, hq, hl, rfl⟩
      cases q with
      | nil => simp at hl
      | @cons _ u _ h q =>
        obtain ⟨hq, hv⟩ := (Walk.cons_isPath_iff _ _).mp hq
        refine ⟨q.support, (ih _).mpr ⟨u, q, hq, by simpa using hl, rfl⟩, ?_⟩
        obtain ⟨t, ht⟩ : ∃ t, q.support = u :: t := ⟨_, q.cons_tail_support.symm⟩
        rw [ht] at hv ⊢
        simp only [List.mem_cons, not_or] at hv
        simp only [extendPath, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨v, ⟨(hn _ _).mp h.symm, by simpa using hv⟩, by simp [ht]⟩

/-- **The number of Hamiltonian cycles**, each counted once as its edge set (so whatever its start
and its direction): the number of distinct edge sets of the cycles found through `v₀`. -/
theorem natCard_edgeSets_isHamiltonianCycle [Fintype V] {n : ℕ} (hcard : Fintype.card V = n + 1)
    (h3 : 3 ≤ Fintype.card V) :
    Nat.card {s : Finset (Sym2 V) //
      ∃ (u : V) (p : G.Walk u u), p.IsHamiltonianCycle ∧ p.edges.toFinset = s} =
      (listHamiltonianCycleEdges nbrs v₀ n).toFinset.card := by
  -- A closed walk `cons h q` at `v₀` is a Hamiltonian cycle when `q` is a path of `n` edges.
  have hc : ∀ {u : V} (h : G.Adj v₀ u) (q : G.Walk u v₀),
      (Walk.cons h q).IsHamiltonianCycle ↔ q.IsPath ∧ q.length = n := by
    intro u h q
    rw [Walk.isHamiltonianCycle_iff_isHamiltonian_tail_and_le_card, Nat.card_eq_fintype_card,
      and_iff_left h3]
    refine (isHamiltonian_tail_cons h q).trans ?_
    rw [Walk.isHamiltonian_iff_isPath_and_length_eq, hcard, Nat.add_sub_cancel]
  have key : ∀ s : Finset (Sym2 V),
      (∃ (u : V) (p : G.Walk u u), p.IsHamiltonianCycle ∧ p.edges.toFinset = s) ↔
        s ∈ (listHamiltonianCycleEdges nbrs v₀ n).toFinset := by
    intro s
    simp only [List.mem_toFinset, listHamiltonianCycleEdges, List.mem_filterMap]
    constructor
    · rintro ⟨u, p, hp, rfl⟩
      have hv := hp.mem_support v₀
      rw [← List.toFinset_eq_of_perm _ _ (p.rotate_edges v₀ hv).perm]
      have hp' := hp.rotate hv
      generalize p.rotate v₀ hv = p' at hp'
      cases p' with
      | nil => exact (Walk.not_isCycle_nil hp'.isCycle).elim
      | @cons _ w _ h q =>
        obtain ⟨t, ht⟩ : ∃ t, q.support = w :: t := ⟨_, q.cons_tail_support.symm⟩
        obtain ⟨hq, hlen⟩ := (hc h q).mp hp'
        refine ⟨q.support, (mem_listPathsTo hn n _).mpr ⟨w, q, hq, hlen, rfl⟩, ?_⟩
        rw [ht]
        simp only [(hn _ _).mp h, ↓reduceIte, Option.some.injEq]
        rw [Walk.edges_eq_edgesOfSupport, Walk.support_cons, ht]
    · rintro ⟨l, hl, he⟩
      obtain ⟨w, q, hq, hlen, rfl⟩ := (mem_listPathsTo hn n l).mp hl
      obtain ⟨t, ht⟩ : ∃ t, q.support = w :: t := ⟨_, q.cons_tail_support.symm⟩
      rw [ht] at he
      dsimp only at he
      split_ifs at he with hw
      cases he
      refine ⟨v₀, .cons ((hn _ _).mpr hw) q, (hc _ q).mpr ⟨hq, hlen⟩, ?_⟩
      rw [Walk.edges_eq_edgesOfSupport, Walk.support_cons, ht]
  rw [Nat.card_congr (Equiv.subtypeEquivRight key), Nat.card_eq_fintype_card, Fintype.card_coe]

end SimpleGraph

namespace NeoRiemannian

/-- **The triads joined by P, L and R**: `x` and `y` are joined when `y` is `P x`, `L x` or
`R x` (or the other way round, which is the same: the three are involutions). -/
def plrGraph : SimpleGraph Triad :=
  SimpleGraph.fromRel fun x y => y = P x ∨ y = L x ∨ y = R x

instance : DecidableRel plrGraph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The triad with root `r % 12`, major for `false`, minor for `true`, as a literal. -/
def tr (r : ℕ) (b : Bool) : Triad := (⟨r % 12, Nat.mod_lt _ (by decide)⟩, b)

/-- The images of `x` by P, L and R (`plrNeighbors_eq`), read in a table of literals so that the
kernel's search compares small terms: the major triads on `0, …, 11`, then the minor ones. -/
def plrNeighbors (x : Triad) : List Triad :=
  [[tr 0 true, tr 4 true, tr 9 true], [tr 1 true, tr 5 true, tr 10 true],
    [tr 2 true, tr 6 true, tr 11 true], [tr 3 true, tr 7 true, tr 0 true],
    [tr 4 true, tr 8 true, tr 1 true], [tr 5 true, tr 9 true, tr 2 true],
    [tr 6 true, tr 10 true, tr 3 true], [tr 7 true, tr 11 true, tr 4 true],
    [tr 8 true, tr 0 true, tr 5 true], [tr 9 true, tr 1 true, tr 6 true],
    [tr 10 true, tr 2 true, tr 7 true], [tr 11 true, tr 3 true, tr 8 true],
    [tr 0 false, tr 8 false, tr 3 false], [tr 1 false, tr 9 false, tr 4 false],
    [tr 2 false, tr 10 false, tr 5 false], [tr 3 false, tr 11 false, tr 6 false],
    [tr 4 false, tr 0 false, tr 7 false], [tr 5 false, tr 1 false, tr 8 false],
    [tr 6 false, tr 2 false, tr 9 false], [tr 7 false, tr 3 false, tr 10 false],
    [tr 8 false, tr 4 false, tr 11 false], [tr 9 false, tr 5 false, tr 0 false],
    [tr 10 false, tr 6 false, tr 1 false], [tr 11 false, tr 7 false, tr 2 false]].getD
    (x.1.val + if x.2 then 12 else 0) []

theorem plrNeighbors_eq (x : Triad) : plrNeighbors x = [P x, L x, R x] := by
  revert x
  decide +kernel

/-- Each triad is joined to its images by P, L and R and to nothing else. -/
theorem plrGraph_adj_iff (x y : Triad) : plrGraph.Adj x y ↔ y ∈ [P x, L x, R x] := by
  revert x y
  decide +kernel

set_option maxHeartbeats 0 in
/-- **The 24 triads joined by P, L and R have 62 Hamiltonian cycles** (Albini, Antonini, §3
p. 5), each counted once whatever its start and its direction: 62 edge sets of closed walks `p`
with `p.IsHamiltonianCycle`. -/
theorem card_isHamiltonianCycle_plrGraph :
    Nat.card {s : Finset (Sym2 Triad) //
      ∃ (u : Triad) (p : plrGraph.Walk u u), p.IsHamiltonianCycle ∧ p.edges.toFinset = s} =
      62 := by
  rw [SimpleGraph.natCard_edgeSets_isHamiltonianCycle (nbrs := plrNeighbors)
    (fun x y => by rw [plrNeighbors_eq]; exact plrGraph_adj_iff x y) (v₀ := cMajor) (n := 23) rfl
    (by decide)]
  decide +kernel

end NeoRiemannian
