module

public import MusicConjectures.Regions.FundamentalDomains
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.Tauto

/-!
# Connected one-octave regions of a note grid: an enumerator proved correct

Source: MathOverflow question 92966 (D. Feldman, 2012) and its one answer (R. Bacher, 2012);
summary in our own words in `notes/problems/mo-92966.md`. Python versions of the enumerator:
`scripts/tonnetz_regions.py`, `scripts/domain_swaps.py`.

The cell `(a, b)` of `ℤ²` carries the note `sa * a + sb * b` on an `m`-note clock
(`noteHom`); the cells carrying the note of `(0, 0)` form the subgroup `noteLattice m sa sb`.
When every note is reached (`Function.Surjective (noteHom m sa sb)`), a connected fundamental
domain of that subgroup is a connected set of `m` cells with `m` different notes: a one-octave
region of the note grid.

`level m sa sb dirs k` grows connected sets of `k + 1` cells one cell at a time, keeping notes
pairwise different and storing each set moved to the corner (`canon`), as the Python scripts do.
For any touching `G` of the cells that is invariant under translation (`TransInv`), given the
steps `dirs` to a neighbour (`AdjDirs G dirs`), it is proved to list, up to translation, exactly
the sets of `k + 1` cells connected in `G` with different notes (`level_sound_of`,
`level_complete_of`), so for `k = m - 1` exactly the fundamental domains connected in `G`
(`isDomain_iff_level_of`), for every `m`, `sa`, `sb` with every note reached. Two touchings are
used: the square grid (`squareDirs`; `isConnectedDomain_iff_level`) and the hexagonal pads
(`Regions.Periodic.hexGrid`, the square steps and `±(1, 1)`; `hexDirs`, `adjDirs_hex`). The completeness proof removes a cell whose removal keeps the set
connected: Mathlib's `SimpleGraph.Connected.exists_connected_induce_compl_singleton_of_finite_nontrivial`
(a leaf of a spanning tree).

Cells are pairs `ℤ × ℤ` in the computation and points `Fin 2 → ℤ` in the statements; `toV` and
`toSet` translate.
-/

@[expose] public section

namespace NoteGrid

open FundamentalDomains Pointwise

/-! ### The computation -/

/-- A cell of the note grid. -/
abbrev Cell := ℤ × ℤ

/-- The four neighbours of a cell on the square grid (the question's grid). -/
def squareDirs : List Cell := [(1, 0), (-1, 0), (0, 1), (0, -1)]

/-- The six neighbours of a hexagonal pad: the square ones and the diagonal `(1, 1)` both ways.
Used only by the evaluations in `notes/drafts/mo-92966-evals.lean`. -/
def hexDirs : List Cell := squareDirs ++ [(1, 1), (-1, -1)]

/-- The note of a cell, as an integer in `[0, m)`. -/
def noteZ (m : ℕ) (sa sb : ℤ) (c : Cell) : ℤ := (sa * c.1 + sb * c.2) % (m : ℤ)

/-- The least first and least second coordinate of a list of cells. -/
def mins : List Cell → Cell
  | [] => (0, 0)
  | c :: t => t.foldr (fun d acc => (min d.1 acc.1, min d.2 acc.2)) c

/-- Lexicographic order on cells, to sort a region into one list. -/
def cellLe (x y : Cell) : Prop := x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2)

instance : DecidableRel cellLe := fun _ _ => by unfold cellLe; infer_instance

/-- A region moved to the corner (least coordinates `0`), its cells sorted. -/
def canon (l : List Cell) : List Cell :=
  (l.map (· - mins l)).insertionSort cellLe

/-- The regions with one more cell: a neighbour (along `dirs`) of a cell of `l` whose note is not
yet in `l`, added and moved to the corner. -/
def extend (m : ℕ) (sa sb : ℤ) (dirs : List Cell) (l : List Cell) : List (List Cell) :=
  l.flatMap fun c => dirs.filterMap fun v =>
    if noteZ m sa sb (c + v) ∈ l.map (noteZ m sa sb) then none else some (canon ((c + v) :: l))

/-- Adds to `acc` the lists of `xs` not already there. -/
def addNew (acc xs : List (List Cell)) : List (List Cell) :=
  xs.foldl (fun acc x => if x ∈ acc then acc else x :: acc) acc

/-- The connected sets of `k + 1` cells with pairwise different notes, grown one cell at a time
and moved to the corner. -/
def level (m : ℕ) (sa sb : ℤ) (dirs : List Cell) : ℕ → List (List Cell)
  | 0 => [[(0, 0)]]
  | k + 1 => addNew [] ((level m sa sb dirs k).flatMap (extend m sa sb dirs))

theorem level_succ (m : ℕ) (sa sb : ℤ) (dirs : List Cell) (k : ℕ) :
    level m sa sb dirs (k + 1) = addNew [] ((level m sa sb dirs k).flatMap (extend m sa sb dirs)) :=
  rfl

/-! ### From cells to points -/

/-- A cell as a point of `ℤ²`. -/
def toV (c : Cell) : Fin 2 → ℤ := ![c.1, c.2]

/-- A list of cells as a finite set of points. -/
def toSet (l : List Cell) : Finset (Fin 2 → ℤ) := (l.map toV).toFinset

@[simp] theorem toV_apply_zero (c : Cell) : toV c 0 = c.1 := rfl
@[simp] theorem toV_apply_one (c : Cell) : toV c 1 = c.2 := rfl

theorem toV_add (c d : Cell) : toV (c + d) = toV c + toV d := by
  funext i; fin_cases i <;> rfl

theorem toV_neg (c : Cell) : toV (-c) = -toV c := by
  funext i; fin_cases i <;> rfl

theorem toV_injective : Function.Injective toV := fun _ _ h =>
  Prod.ext (congrFun h 0) (congrFun h 1)

theorem toV_surjective (x : Fin 2 → ℤ) : toV (x 0, x 1) = x := by
  funext i; fin_cases i <;> rfl

theorem mem_toSet {l : List Cell} {x : Fin 2 → ℤ} : x ∈ toSet l ↔ ∃ c ∈ l, toV c = x := by
  simp [toSet]

theorem toV_mem_toSet {l : List Cell} {c : Cell} : toV c ∈ toSet l ↔ c ∈ l := by
  rw [mem_toSet]
  exact ⟨fun ⟨d, hd, h⟩ => toV_injective h ▸ hd, fun h => ⟨c, h, rfl⟩⟩

theorem toSet_cons (c : Cell) (l : List Cell) : toSet (c :: l) = insert (toV c) (toSet l) := by
  simp [toSet]

theorem toSet_mono {l l' : List Cell} (h : l ⊆ l') : toSet l ⊆ toSet l' := by
  intro x hx
  obtain ⟨c, hc, rfl⟩ := mem_toSet.mp hx
  exact toV_mem_toSet.mpr (h hc)

/-- A region moved to the corner is a translate of the region. -/
theorem toSet_map_add (s : List Cell) (v : Cell) : toSet (s.map (· + v)) = toV v +ᵥ toSet s := by
  ext x
  simp only [mem_toSet, List.mem_map, Finset.mem_vadd_finset, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨toV c, ⟨c, hc, rfl⟩, by rw [toV_add, add_comm]⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨c + v, ⟨c, hc, rfl⟩, by rw [toV_add, add_comm]⟩

theorem exists_toSet_canon (l : List Cell) :
    ∃ w : Fin 2 → ℤ, toSet (canon l) = w +ᵥ toSet l := by
  refine ⟨toV (-mins l), ?_⟩
  rw [← toSet_map_add]
  ext x
  simp only [toSet, canon, List.mem_toFinset, sub_eq_add_neg]
  exact ((List.perm_insertionSort cellLe _).map toV).mem_iff

/-! ### Square neighbours are grid edges -/

theorem single_zero_eq : (Pi.single 0 1 : Fin 2 → ℤ) = toV (1, 0) := by
  funext i; fin_cases i <;> rfl

theorem single_one_eq : (Pi.single 1 1 : Fin 2 → ℤ) = toV (0, 1) := by
  funext i; fin_cases i <;> rfl

/-- The grid neighbours of a cell are the cell moved along one of the four square directions. -/
theorem grid_adj_toV_iff (c : Cell) (x : Fin 2 → ℤ) :
    (grid 2).Adj (toV c) x ↔ ∃ v ∈ squareDirs, x = toV (c + v) := by
  simp only [grid, SimpleGraph.fromRel_adj, ne_eq]
  constructor
  · rintro ⟨-, ⟨i, rfl⟩ | ⟨i, hi⟩⟩
    · fin_cases i
      · exact ⟨(1, 0), by simp [squareDirs], by simp [single_zero_eq, toV_add]⟩
      · exact ⟨(0, 1), by simp [squareDirs], by simp [single_one_eq, toV_add]⟩
    · have hx : x = toV c - Pi.single i 1 := by rw [hi]; abel
      subst hx
      fin_cases i
      · exact ⟨(-1, 0), by simp [squareDirs], by funext j; fin_cases j <;> simp [toV, sub_eq_add_neg]⟩
      · exact ⟨(0, -1), by simp [squareDirs], by funext j; fin_cases j <;> simp [toV, sub_eq_add_neg]⟩
  · rintro ⟨v, hv, rfl⟩
    simp only [squareDirs, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · refine ⟨fun h => ?_, Or.inl ⟨0, by rw [single_zero_eq, toV_add]⟩⟩
      have := congrFun h 0; simp [toV] at this
    · refine ⟨fun h => ?_, Or.inr ⟨0, by
        rw [single_zero_eq, ← toV_add]; congr 1; ext <;> simp⟩⟩
      have := congrFun h 0; simp [toV] at this
    · refine ⟨fun h => ?_, Or.inl ⟨1, by rw [single_one_eq, toV_add]⟩⟩
      have := congrFun h 1; simp [toV] at this
    · refine ⟨fun h => ?_, Or.inr ⟨1, by
        rw [single_one_eq, ← toV_add]; congr 1; ext <;> simp⟩⟩
      have := congrFun h 1; simp [toV] at this

/-! ### Notes -/

/-- The note of a point: `sa * a + sb * b` on an `m`-note clock. -/
def noteHom (m : ℕ) (sa sb : ℤ) : (Fin 2 → ℤ) →+ ZMod m where
  toFun v := ((sa * v 0 + sb * v 1 : ℤ) : ZMod m)
  map_zero' := by simp
  map_add' x y := by push_cast [Pi.add_apply]; ring

/-- The cells carrying the note of the origin: a subgroup of `ℤ²` of index `m` when every note
is reached. -/
def noteLattice (m : ℕ) (sa sb : ℤ) : AddSubgroup (Fin 2 → ℤ) := (noteHom m sa sb).ker

/-- The lattice of a note clock has finite index: the kernel of a map onto `ZMod m`. -/
instance finiteIndex_noteLattice (m : ℕ) [NeZero m] (sa sb : ℤ) :
    (noteLattice m sa sb).FiniteIndex :=
  inferInstanceAs (noteHom m sa sb).ker.FiniteIndex

theorem noteHom_toV_eq_iff (m : ℕ) (sa sb : ℤ) (c d : Cell) :
    noteHom m sa sb (toV c) = noteHom m sa sb (toV d) ↔ noteZ m sa sb c = noteZ m sa sb d := by
  simp only [noteHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toV_apply_zero, toV_apply_one, noteZ]
  exact ZMod.intCast_eq_intCast_iff' _ _ _

/-- Every note is reached when some combination of the two steps is one. -/
theorem noteHom_surjective_of {m : ℕ} {sa sb p q : ℤ} (h : sa * p + sb * q = 1) :
    Function.Surjective (noteHom m sa sb) := by
  intro z
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
  refine ⟨toV (p * n, q * n), ?_⟩
  simp only [noteHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toV_apply_zero, toV_apply_one]
  congr 1
  linear_combination n * h

/-- With `sb = 1` every note is reached. -/
theorem noteHom_surjective (m : ℕ) [NeZero m] (sa : ℤ) :
    Function.Surjective (noteHom m sa 1) :=
  noteHom_surjective_of (p := 0) (q := 1) (by ring)

/-- The neighbours in `G` of a cell are the cell moved along one of `dirs`. -/
def AdjDirs (G : SimpleGraph (Fin 2 → ℤ)) (dirs : List Cell) : Prop :=
  ∀ (c : Cell) (x : Fin 2 → ℤ), G.Adj (toV c) x ↔ ∃ v ∈ dirs, x = toV (c + v)

/-- `G` is invariant under translation. -/
def TransInv (G : SimpleGraph (Fin 2 → ℤ)) : Prop :=
  ∀ (a x y : Fin 2 → ℤ), G.Adj x y → G.Adj (x + a) (y + a)

/-- A translation restricts to an isomorphism of induced subgraphs. -/
def vaddIsoOf {G : SimpleGraph (Fin 2 → ℤ)} (hG : TransInv G) (a : Fin 2 → ℤ)
    (D : Set (Fin 2 → ℤ)) :
    G.induce D ≃g G.induce (a +ᵥ D) where
  toFun x := ⟨a + x.1, Set.vadd_mem_vadd_set x.2⟩
  invFun y := ⟨-a + y.1, Set.mem_vadd_set_iff_neg_vadd_mem.mp y.2⟩
  left_inv x := Subtype.ext (neg_add_cancel_left a x.1)
  right_inv y := Subtype.ext (add_neg_cancel_left a y.1)
  map_rel_iff' {x y} := by
    show G.Adj (a + x.1) (a + y.1) ↔ G.Adj x.1 y.1
    rw [add_comm a, add_comm a]
    exact ⟨fun h => by simpa using hG (-a) _ _ h, fun h => hG a _ _ h⟩

/-- A region for `G`: connected in `G`, with pairwise different notes. -/
def GoodOf (G : SimpleGraph (Fin 2 → ℤ)) (m : ℕ) (sa sb : ℤ) (D : Finset (Fin 2 → ℤ)) : Prop :=
  (G.induce (D : Set (Fin 2 → ℤ))).Connected ∧ Set.InjOn (noteHom m sa sb) D

theorem GoodOf.vadd {G : SimpleGraph (Fin 2 → ℤ)} (hG : TransInv G) {m : ℕ} {sa sb : ℤ}
    {D : Finset (Fin 2 → ℤ)} (h : GoodOf G m sa sb D) (a : Fin 2 → ℤ) :
    GoodOf G m sa sb (a +ᵥ D) := by
  rw [GoodOf, Finset.coe_vadd_finset]
  refine ⟨(vaddIsoOf hG a _).connected_iff.mp h.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  simp only [vadd_eq_add, map_add, add_right_inj] at hxy
  rw [h.2 hx hy hxy]

/-- A region of the square grid. -/
abbrev Good (m : ℕ) (sa sb : ℤ) (D : Finset (Fin 2 → ℤ)) : Prop := GoodOf (grid 2) m sa sb D

theorem adjDirs_square : AdjDirs (grid 2) squareDirs := grid_adj_toV_iff

theorem transInv_grid : TransInv (grid 2) := fun a _ _ h => grid_adj_add h a

/-- Adding to a connected set a neighbour of one of its points keeps it connected. -/
theorem connected_insert_of {G : SimpleGraph (Fin 2 → ℤ)} {S : Finset (Fin 2 → ℤ)}
    (hS : (G.induce (S : Set (Fin 2 → ℤ))).Connected) {p q : Fin 2 → ℤ} (hq : q ∈ S)
    (hpq : G.Adj q p) :
    (G.induce ((insert p S : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ))).Connected := by
  have hp : (G.induce ({p} : Set (Fin 2 → ℤ))).Preconnected := by
    intro u v
    rw [Subsingleton.elim u v]
  have := SimpleGraph.connected_induce_union hS.preconnected hp (Finset.mem_coe.mpr hq) rfl hpq
  rwa [Set.union_singleton, ← Finset.coe_insert] at this

/-! ### The enumerator lists regions (soundness) -/

theorem mem_addNew {acc xs : List (List Cell)} {x : List Cell} :
    x ∈ addNew acc xs ↔ x ∈ acc ∨ x ∈ xs := by
  induction xs generalizing acc with
  | nil => simp [addNew]
  | cons y ys ih =>
    simp only [addNew, List.foldl_cons] at ih ⊢
    rw [ih]
    split_ifs with h
    · simp only [List.mem_cons]
      constructor
      · rintro (h' | h')
        · exact Or.inl h'
        · exact Or.inr (Or.inr h')
      · rintro (h' | rfl | h')
        · exact Or.inl h'
        · exact Or.inl h
        · exact Or.inr h'
    · simp only [List.mem_cons]
      tauto

theorem mem_extend {m : ℕ} {sa sb : ℤ} {dirs : List Cell} {l l' : List Cell} :
    l' ∈ extend m sa sb dirs l ↔ ∃ c ∈ l, ∃ v ∈ dirs,
      noteZ m sa sb (c + v) ∉ l.map (noteZ m sa sb) ∧ l' = canon ((c + v) :: l) := by
  simp only [extend, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨c, hc, v, hv, h⟩
    split_ifs at h with hn
    exact ⟨c, hc, v, hv, hn, (Option.some.inj h).symm⟩
  · rintro ⟨c, hc, v, hv, hn, rfl⟩
    exact ⟨c, hc, v, hv, by simp [hn]⟩

theorem mem_level_succ {m : ℕ} {sa sb : ℤ} {dirs : List Cell} {k : ℕ} {l' : List Cell} :
    l' ∈ level m sa sb dirs (k + 1) ↔ ∃ l ∈ level m sa sb dirs k, l' ∈ extend m sa sb dirs l := by
  rw [level_succ, mem_addNew]
  simp

/-- Every list of `level k` is a region of `k + 1` cells. -/
theorem level_sound_of {G : SimpleGraph (Fin 2 → ℤ)} {dirs : List Cell} (hadj : AdjDirs G dirs)
    (hG : TransInv G) (m : ℕ) (sa sb : ℤ) :
    ∀ k, ∀ l ∈ level m sa sb dirs k, (toSet l).card = k + 1 ∧ GoodOf G m sa sb (toSet l) := by
  intro k
  induction k with
  | zero =>
    intro l hl
    simp only [level, List.mem_singleton] at hl
    subst hl
    refine ⟨by simp [toSet], ?_, by simp [toSet]⟩
    have h0 : toSet [(0, 0)] = {toV (0, 0)} := by simp [toSet]
    rw [h0, Finset.coe_singleton]
    have : Nonempty ({toV (0, 0)} : Set (Fin 2 → ℤ)) := ⟨⟨_, rfl⟩⟩
    exact ⟨fun u v => by rw [Subsingleton.elim u v]⟩
  | succ k ih =>
    intro l' hl'
    obtain ⟨l, hl, hl'⟩ := mem_level_succ.mp hl'
    obtain ⟨c, hc, v, hv, hn, rfl⟩ := mem_extend.mp hl'
    obtain ⟨hcard, hconn, hinj⟩ := ih l hl
    have hnot : toV (c + v) ∉ toSet l := by
      intro h
      exact hn (List.mem_map.mpr ⟨c + v, toV_mem_toSet.mp h, rfl⟩)
    have hgood : GoodOf G m sa sb (toSet ((c + v) :: l)) := by
      rw [toSet_cons]
      refine ⟨connected_insert_of hconn (toV_mem_toSet.mpr hc)
        ((hadj c _).mpr ⟨v, hv, rfl⟩), ?_⟩
      rw [Finset.coe_insert, Set.injOn_insert (by simpa using hnot)]
      refine ⟨hinj, ?_⟩
      rintro ⟨y, hy, hxy⟩
      obtain ⟨d, hd, rfl⟩ := mem_toSet.mp hy
      exact hn (List.mem_map.mpr ⟨d, hd, (noteHom_toV_eq_iff m sa sb _ _).mp hxy⟩)
    obtain ⟨w, hw⟩ := exists_toSet_canon ((c + v) :: l)
    rw [hw]
    refine ⟨?_, hgood.vadd hG w⟩
    rw [Finset.card_vadd_finset, toSet_cons, Finset.card_insert_of_notMem hnot, hcard]

/-! ### The enumerator misses no region (completeness) -/

/-- Every region of `k + 1` cells is a translate of a list of `level k`. -/
theorem level_complete_of {G : SimpleGraph (Fin 2 → ℤ)} {dirs : List Cell}
    (hadj : AdjDirs G dirs) (hG : TransInv G) (m : ℕ) (sa sb : ℤ) :
    ∀ k (D : Finset (Fin 2 → ℤ)), D.card = k + 1 → GoodOf G m sa sb D →
      ∃ l ∈ level m sa sb dirs k, ∃ a : Fin 2 → ℤ, D = a +ᵥ toSet l := by
  intro k
  induction k with
  | zero =>
    intro D hD _
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hD
    refine ⟨[(0, 0)], by simp [level], x, ?_⟩
    have : toV (0, 0) = 0 := by funext i; fin_cases i <;> rfl
    simp [toSet, this]
  | succ k ih =>
    intro D hD ⟨hconn, hinj⟩
    have hnt : Nontrivial (D : Set (Fin 2 → ℤ)) := by
      have : 1 < D.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp this
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab (congrArg Subtype.val h)⟩
    have : Finite (D : Set (Fin 2 → ℤ)) := Finset.finite_toSet D
    obtain ⟨v, hv⟩ := hconn.exists_connected_induce_compl_singleton_of_finite_nontrivial
    have hconn' : (G.induce ((D.erase v.1 : Finset (Fin 2 → ℤ)) :
        Set (Fin 2 → ℤ))).Connected := by
      let f : (G.induce (D : Set (Fin 2 → ℤ))).induce ({v}ᶜ : Set _) →g
          G.induce ((D.erase v.1 : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) :=
        { toFun := fun x => ⟨x.1.1, by
            have h1 : x.1 ≠ v := x.2
            simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
            exact ⟨x.1.2, fun h => h1 (Subtype.ext h)⟩⟩
          map_rel' := fun {x y} hxy => by simpa using hxy }
      refine hv.map f ?_
      rintro ⟨y, hy⟩
      simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hy
      exact ⟨⟨⟨y, hy.1⟩, fun h => hy.2 (congrArg Subtype.val h)⟩, rfl⟩
    have hcard : (D.erase v.1).card = k + 1 := by
      rw [Finset.card_erase_of_mem v.2]; omega
    obtain ⟨l, hl, a, ha⟩ := ih (D.erase v.1) hcard
      ⟨hconn', hinj.mono (by simp)⟩
    obtain ⟨u, hu⟩ := hconn.preconnected.exists_adj_of_nontrivial v
    have huv : u.1 ≠ v.1 := fun h => hu.ne (Subtype.ext h).symm
    have hu' : u.1 ∈ D.erase v.1 := Finset.mem_erase.mpr ⟨huv, u.2⟩
    rw [ha, ← Finset.neg_vadd_mem_iff] at hu'
    obtain ⟨cs, hcs, hcsu⟩ := mem_toSet.mp hu'
    have hadj' : G.Adj (toV cs) (v.1 + -a) := by
      rw [hcsu, vadd_eq_add, add_comm]
      exact (hG (-a) _ _ (by simpa using hu)).symm
    obtain ⟨dir, hdir, hvd⟩ := (hadj cs _).mp hadj'
    have hn : noteZ m sa sb (cs + dir) ∉ l.map (noteZ m sa sb) := by
      intro h
      obtain ⟨y, hy, hyn⟩ := List.mem_map.mp h
      have hyD : toV y + a ∈ D.erase v.1 := by
        rw [ha, add_comm]; exact Finset.vadd_mem_vadd_finset (toV_mem_toSet.mpr hy)
      have hnote : noteHom m sa sb (toV y + a) = noteHom m sa sb v.1 := by
        have := (noteHom_toV_eq_iff m sa sb y (cs + dir)).mpr hyn
        rw [← hvd] at this
        simp only [map_add, map_neg] at this ⊢
        rw [this]; abel
      have := hinj (Finset.mem_of_mem_erase hyD) v.2 hnote
      exact (Finset.mem_erase.mp hyD).1 this
    have hmem : canon ((cs + dir) :: l) ∈ level m sa sb dirs (k + 1) :=
      mem_level_succ.mpr ⟨l, hl, mem_extend.mpr ⟨cs, hcs, dir, hdir, hn, rfl⟩⟩
    have hDT : D = a +ᵥ toSet ((cs + dir) :: l) := by
      rw [toSet_cons, Finset.vadd_finset_insert, ← ha, ← hvd, vadd_eq_add, add_comm v.1,
        add_neg_cancel_left, Finset.insert_erase v.2]
    obtain ⟨w, hw⟩ := exists_toSet_canon ((cs + dir) :: l)
    refine ⟨_, hmem, a - w, ?_⟩
    rw [hDT, hw, vadd_vadd, sub_add_cancel]

/-! ### Connected fundamental domains of a note grid -/

/-- For a subgroup that is the kernel of a map onto a finite group, a fundamental domain is a set
on which the map is one to one, of the size of the group: the quotient by the kernel is the
group (`QuotientAddGroup.quotientKerEquivOfSurjective`). -/
theorem isFundamentalDomain_ker_iff {n : ℕ} {H : Type*} [AddCommGroup H] [Fintype H]
    [DecidableEq H] (f : (Fin n → ℤ) →+ H) (hf : Function.Surjective f)
    (D : Finset (Fin n → ℤ)) :
    IsFundamentalDomain f.ker D ↔ Set.InjOn f D ∧ D.card = Fintype.card H := by
  rw [isFundamentalDomain_iff_isComplement,
    AddSubgroup.isComplement_addSubgroup_right_iff_bijective,
    ← (QuotientAddGroup.quotientKerEquivOfSurjective f hf).comp_bijective,
    Set.injOn_iff_injective, ← Fintype.card_coe, Fintype.bijective_iff_injective_and_card]
  rfl

/-- A connected fundamental domain of the note grid is a region of `m` cells. -/
theorem isConnectedDomain_iff_good {m : ℕ} [NeZero m] {sa sb : ℤ}
    (hsurj : Function.Surjective (noteHom m sa sb)) (D : Finset (Fin 2 → ℤ)) :
    IsConnectedDomain (noteLattice m sa sb) D ↔ D.card = m ∧ Good m sa sb D := by
  rw [IsConnectedDomain, noteLattice, isFundamentalDomain_ker_iff _ hsurj, ZMod.card, Good, GoodOf]
  tauto

/-- A fundamental domain of the note lattice, connected in `G`. -/
def IsDomainOf (G : SimpleGraph (Fin 2 → ℤ)) (m : ℕ) (sa sb : ℤ) (D : Finset (Fin 2 → ℤ)) :
    Prop :=
  FundamentalDomains.IsFundamentalDomain (noteLattice m sa sb) D ∧
    (G.induce (D : Set (Fin 2 → ℤ))).Connected

/-- **The enumerator is correct for `G`.** -/
theorem isDomain_iff_level_of {G : SimpleGraph (Fin 2 → ℤ)} {dirs : List Cell}
    (hadj : AdjDirs G dirs) (hG : TransInv G) {m : ℕ} [NeZero m]
    {sa sb : ℤ} (hsurj : Function.Surjective (noteHom m sa sb)) (D : Finset (Fin 2 → ℤ)) :
    IsDomainOf G m sa sb D ↔
      ∃ l ∈ level m sa sb dirs (m - 1), ∃ a : Fin 2 → ℤ, D = a +ᵥ toSet l := by
  have hm : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))
  have key : IsDomainOf G m sa sb D ↔ D.card = m ∧ GoodOf G m sa sb D := by
    rw [IsDomainOf, noteLattice, isFundamentalDomain_ker_iff _ hsurj, ZMod.card, GoodOf]
    tauto
  rw [key]
  constructor
  · rintro ⟨hcard, hgood⟩
    exact level_complete_of hadj hG m sa sb (m - 1) D (by omega) hgood
  · rintro ⟨l, hl, a, rfl⟩
    obtain ⟨hcard, hgood⟩ := level_sound_of hadj hG m sa sb (m - 1) l hl
    exact ⟨by rw [Finset.card_vadd_finset, hcard, hm], hgood.vadd hG a⟩

/-- **The enumerator is correct** for the square grid. For every `m`-note clock and steps
`sa`, `sb` reaching every note, the connected fundamental domains of the note grid are exactly the
translates of the lists of `level m sa sb squareDirs (m - 1)`. -/
theorem isConnectedDomain_iff_level {m : ℕ} [NeZero m] {sa sb : ℤ}
    (hsurj : Function.Surjective (noteHom m sa sb)) (D : Finset (Fin 2 → ℤ)) :
    IsConnectedDomain (noteLattice m sa sb) D ↔
      ∃ l ∈ level m sa sb squareDirs (m - 1), ∃ a : Fin 2 → ℤ, D = a +ᵥ toSet l :=
  isDomain_iff_level_of adjDirs_square transInv_grid hsurj D

end NoteGrid

namespace Regions.Periodic

open FundamentalDomains (grid grid_adj_add)

/-- The hexagonal pads: the square grid of `ℤ²` and the diagonal steps `±(1, 1)`. -/
def hexGrid : SimpleGraph (Fin 2 → ℤ) :=
  grid 2 ⊔ SimpleGraph.fromRel fun x y => y = x + ![1, 1]

theorem hexGrid_adj_add {x y : Fin 2 → ℤ} (h : hexGrid.Adj x y) (a : Fin 2 → ℤ) :
    hexGrid.Adj (x + a) (y + a) := by
  rw [hexGrid, SimpleGraph.sup_adj] at h ⊢
  rcases h with h | h
  · exact Or.inl (grid_adj_add h a)
  · right
    rw [SimpleGraph.fromRel_adj] at h ⊢
    refine ⟨fun e => h.1 (add_right_cancel e), ?_⟩
    rcases h.2 with h' | h'
    · exact Or.inl (by rw [h']; abel)
    · exact Or.inr (by rw [h']; abel)

end Regions.Periodic

namespace NoteGrid

open Regions.Periodic

/-! ### The hexagonal pads -/

theorem transInv_hex : TransInv hexGrid := fun a _ _ h => hexGrid_adj_add h a

theorem one_one_eq : (![1, 1] : Fin 2 → ℤ) = toV (1, 1) := by
  funext i; fin_cases i <;> rfl

/-- The neighbours of a hexagonal pad: the four square steps and `±(1, 1)`. -/
theorem adjDirs_hex : AdjDirs hexGrid hexDirs := by
  intro c x
  rw [hexGrid, SimpleGraph.sup_adj, grid_adj_toV_iff, SimpleGraph.fromRel_adj, one_one_eq]
  simp only [hexDirs, List.mem_append]
  constructor
  · rintro (⟨v, hv, rfl⟩ | ⟨-, h | h⟩)
    · exact ⟨v, Or.inl hv, rfl⟩
    · exact ⟨(1, 1), Or.inr (by simp), by rw [h, toV_add]⟩
    · refine ⟨(-1, -1), Or.inr (by simp), ?_⟩
      have : x = toV c - toV (1, 1) := by rw [h]; abel
      rw [this, sub_eq_add_neg, ← toV_neg, ← toV_add]; rfl
  · rintro ⟨v, hv | hv, rfl⟩
    · exact Or.inl ⟨v, hv, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      right
      rcases hv with rfl | rfl
      · refine ⟨fun h => ?_, Or.inl (by rw [toV_add])⟩
        have := congrFun h 0; simp [toV] at this
      · refine ⟨fun h => ?_, Or.inr ?_⟩
        · have := congrFun h 0; simp [toV] at this
        · rw [← toV_add, add_assoc]
          exact congrArg _ (by ext <;> simp)

end NoteGrid
