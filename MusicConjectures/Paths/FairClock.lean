module

public import MusicConjectures.Paths.MoveGraph
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.LinearCombination.Lemmas
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.Zify

/-!
# The triad graphs

On the note clock `ZMod n`, a move `i` joins the major triad on `r` (`(r, false)`) to the minor
triad on `r + c i` (`(r + c i, true)`): the triad graph of three offsets `c` (`triad`). On 12 notes
with offsets 0, 4, 9 this is the graph of P, L, R (`BackbiteTriads.plr`,
`TriadCycles.plr_eq_triad`). It is the graph of moves of `MoveGraph` for the set of the offsets
(`triad_eq`), so Gillibert's fair traversal question (Left to Solve `gillibert-fair-traversal`;
see `notes/problems/gillibert-fair-traversal.md`) is answered for it by `FairClock.fair_triad`,
derived in `FairDihedralMoves.lean` from the dihedral result `fair_dihedral`.

It also keeps:

* `fin_of_family`: a finite family of walks, reindexed by `Fin r` (used by `FairCayleyAverage`).
* `triadEquiv`: the triads as the dihedral group (`TriadCycles` reads the triad graphs as
  Cayley graphs of dihedral groups through it, and gets their Hamiltonian cycles from B. Alspach
  and C.-Q. Zhang, Ars Combin. 28 (1989), Thm 3.1, p. 105).

Ours (no source): the statements in Lean and the proofs.
-/

@[expose] public section

namespace FairClock

variable {n : ℕ} [NeZero n] (c : Fin 3 → ZMod n)

/-- Major triad on `r` (`(r, false)`) to minor triad on `r + c i` (`(r + c i, true)`). -/
def rel (x y : ZMod n × Bool) : Prop := x.2 = false ∧ y.2 = true ∧ ∃ i, y.1 = x.1 + c i

/-- The triad graph of the note clock `ZMod n` with move offsets `c`. -/
def triad : SimpleGraph (ZMod n × Bool) := SimpleGraph.fromRel (rel c)

omit [NeZero n] in
instance : DecidableRel (triad c).Adj := by
  unfold triad rel
  infer_instance

/-- The edge of move `i` at the major triad on `r`. -/
def edge (i : Fin 3) (r : ZMod n) : Sym2 (ZMod n × Bool) := s((r, false), (r + c i, true))

omit [NeZero n] in
/-- The graph of three moves is the graph of the set of moves `{c 0, c 1, c 2}` (`MoveGraph`). -/
theorem triad_eq [DecidableEq (ZMod n)] : triad c = FairMoves.graph (Finset.univ.image c) := by
  have : rel c = FairMoves.rel (Finset.univ.image c) := by
    ext x y
    simp only [rel, FairMoves.rel, Finset.mem_image, Finset.mem_univ, true_and]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      exists_congr fun i => ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
  rw [triad, FairMoves.graph, this]

/-! ### Families of walks -/

/-- From any finite family to one indexed by `Fin r`. -/
theorem fin_of_family {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {G : SimpleGraph V}
    (a b : ι → V) (P : ∀ i, G.Walk (a i) (b i)) (k : ℕ) (hH : ∀ i, (P i).IsHamiltonian)
    (hk : ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k) :
    ∃ (a' b' : Fin (Fintype.card ι) → V) (P' : ∀ i, G.Walk (a' i) (b' i)),
      (∀ i, (P' i).IsHamiltonian) ∧
        ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ (P' i).edges).card = k := by
  let eq := (Fintype.equivFin ι).symm
  refine ⟨a ∘ eq, b ∘ eq, fun i => P (eq i), fun i => hH _, fun e he => ?_⟩
  rw [← hk e he]
  apply Finset.card_bij (fun i _ => eq i)
  · intro i hi; simpa using hi
  · intro i _ j _ h; exact eq.injective h
  · intro j hj
    have key : ∀ i, eq i = j → (e ∈ (P (eq i)).edges ↔ e ∈ (P j).edges) := by
      rintro i rfl; rfl
    refine ⟨eq.symm j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact (key _ (by simp)).2 hj

/-! ### The triads as the dihedral group -/

section Dihedral

open DihedralGroup

omit [NeZero n] in
/-- The triads as the dihedral group: the major triad on `a` is the rotation `r (-a)`, the minor
triad on `a` the reflection `sr a`. `TriadCycles` reads the triad graphs as Cayley graphs through
it; `FairDihedral.triadEquiv` is it after negating the root. -/
def triadEquiv : ZMod n × Bool ≃ DihedralGroup n where
  toFun x := match x with
    | (a, false) => r (-a)
    | (a, true) => sr a
  invFun g := match g with
    | r i => (-i, false)
    | sr i => (i, true)
  left_inv := by rintro ⟨a, _ | _⟩ <;> simp
  right_inv := by rintro (i | i) <;> simp

omit [NeZero n] in
@[simp] theorem triadEquiv_major (a : ZMod n) : triadEquiv (a, false) = r (-a) := rfl

omit [NeZero n] in
@[simp] theorem triadEquiv_minor (a : ZMod n) : triadEquiv (a, true) = sr a := rfl

end Dihedral

end FairClock
