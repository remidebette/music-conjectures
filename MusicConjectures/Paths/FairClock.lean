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
# The triad graphs and their snakes through rings

On the note clock `ZMod n`, a move `i` joins the major triad on `r` (`(r, false)`) to the minor
triad on `r + c i` (`(r + c i, true)`): the triad graph of three offsets `c` (`triad`). On 12 notes
with offsets 0, 4, 9 this is the graph of P, L, R (`BackbiteTriads.plr`, checked by certificate
in `FairTriads`). It is the graph of moves of `MoveGraph` for the set of the offsets
(`triad_eq`), so Gillibert's fair traversal question (Left to Solve `gillibert-fair-traversal`;
see `notes/problems/gillibert-fair-traversal.md`) is answered for it by `FairClock.fair_triad`,
derived in `FairDihedralMoves.lean` from the dihedral result `fair_dihedral`.

This file keeps the snake, which `TriadCycles` uses for Hamiltonian cycles:

* *Rings and the snake* (`snake`, `snakeWalk`). Fix an ordered choice of moves `y, z, w`. From a
  minor triad, `y` then `z` moves by `s = c y − c z`; the `y`/`z` rings have `2m` triads,
  `m` the order of `s`, and there are `d = n / m` of them. The snake walks ring `k` from the
  minor triad on `k t` (`t = c w − c z`), all of it but its last step, then takes a `w` step to
  the next ring. It is a Hamiltonian path (`snake_isHamiltonian`: distinct rings are distinct
  cosets because `s` and `t` generate the note clock, `ring_inj`). The rings joined by `w` are the
  brick product of B. Alspach and C.-Q. Zhang, "Hamilton cycles in cubic Cayley graphs on dihedral
  groups", Ars Combin. 28 (1989) 101–108 (Def. 2.1 p. 102, used in the proof of Thm 3.1,
  pp. 106–107).
* `fin_of_family`: a finite family of walks, reindexed by `Fin r` (used by `FairCayleyAverage`).
* `triadEquiv`: the triads as the dihedral group.

Ours (no source): the statements in Lean and the proofs.
-/

@[expose] public section

namespace FairClock

variable {n : ℕ} [NeZero n] (c : Fin 3 → ZMod n)

/-- Major triad on `r` (`(r, false)`) to minor triad on `r + c i` (`(r + c i, true)`). -/
def rel (x y : ZMod n × Bool) : Prop := x.2 = false ∧ y.2 = true ∧ ∃ i, y.1 = x.1 + c i

/-- The triad graph of the note clock `ZMod n` with move offsets `c`. -/
def triad : SimpleGraph (ZMod n × Bool) := SimpleGraph.fromRel (rel c)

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

variable {c}

/-! ### The snake -/

section Snake

noncomputable section

variable (c) (y z w : Fin 3)

/-- The step between two triads of a ring. -/
abbrev sOf : ZMod n := c y - c z
/-- The step between the first triads of two rings. -/
abbrev tOf : ZMod n := c w - c z
/-- Half the length of a ring. -/
abbrev mOf : ℕ := addOrderOf (sOf c y z)
/-- The number of rings. -/
abbrev dOf : ℕ := n / mOf c y z

/-- The `p`-th triad of the snake: in ring `k = p / 2m`, at place `j = (p % 2m) / 2`, the
minor triad on `k t - j s` or the major triad on `k t - j s - c y`. -/
def snake (p : ℕ) : ZMod n × Bool :=
  let k := p / (2 * mOf c y z)
  let j := p % (2 * mOf c y z) / 2
  if p % 2 = 0 then ((k : ZMod n) * tOf c z w - (j : ZMod n) * sOf c y z, true)
  else ((k : ZMod n) * tOf c z w - (j : ZMod n) * sOf c y z - c y, false)

/-- The move of the `p`-th step of the snake. -/
def mv (p : ℕ) : Fin 3 :=
  if p % 2 = 0 then y else if (p + 1) % (2 * mOf c y z) = 0 then w else z

/-- The major triad of the `p`-th step. -/
def root (p : ℕ) : ZMod n :=
  (p / (2 * mOf c y z) : ℕ) * tOf c z w - ((p % (2 * mOf c y z) / 2 : ℕ) : ZMod n) * sOf c y z
    - c y

theorem mOf_pos : 0 < mOf c y z := addOrderOf_pos _

omit [NeZero n] in
theorem m_nsmul : (mOf c y z : ZMod n) * sOf c y z = 0 := by
  rw [← nsmul_eq_mul]; exact addOrderOf_nsmul_eq_zero _

/-- Every step of the snake is an edge of move `mv p`. -/
theorem step_eq (p : ℕ) :
    s(snake c y z w p, snake c y z w (p + 1)) = edge c (mv c y z w p) (root c y z w p) := by
  have hm := mOf_pos c y z
  simp only [snake, mv, root, edge]
  set m := mOf c y z with hmdef
  have hq := Nat.mod_lt p (show 0 < 2 * m by omega)
  have hdm := Nat.div_add_mod p (2 * m)
  set k := p / (2 * m)
  set q := p % (2 * m)
  have hp2 : p % 2 = q % 2 := by
    have : p = q + 2 * (m * k) := by rw [← hdm]; ring
    rw [this, Nat.add_mul_mod_self_left]
  by_cases he : p % 2 = 0
  · have h1 : (p + 1) / (2 * m) = k ∧ (p + 1) % (2 * m) = q + 1 := by
      rw [Nat.div_mod_unique (by omega)]; constructor <;> omega
    have hj : (q + 1) / 2 = q / 2 := by omega
    rw [ite_eq_left he, ite_eq_right (by omega), ite_eq_left he, h1.1, h1.2, hj, Sym2.eq_swap]
    simp only [sub_add_cancel]
  · have hqo : q % 2 = 1 := by omega
    have hp1 : (p + 1) % 2 = 0 := by omega
    simp only [he, hp1, ite_true, ite_false]
    by_cases hlt : q + 1 < 2 * m
    · have h1 : (p + 1) / (2 * m) = k ∧ (p + 1) % (2 * m) = q + 1 := by
        rw [Nat.div_mod_unique (by omega)]; constructor <;> omega
      have hj : (q + 1) / 2 = q / 2 + 1 := by omega
      have hne : q + 1 ≠ 0 := by omega
      simp only [h1.1, h1.2, hj, hne, ite_false]
      congr 2
      simp only [sOf]; push_cast; ring
    · have h1 : (p + 1) / (2 * m) = k + 1 ∧ (p + 1) % (2 * m) = 0 := by
        have : 2 * m * (k + 1) = 2 * m * k + 2 * m := by ring
        rw [Nat.div_mod_unique (by omega)]; constructor <;> omega
      have hj : q / 2 = m - 1 := by omega
      simp only [h1.1, h1.2, hj, ite_true]
      have hms := m_nsmul c y z
      rw [← hmdef] at hms
      congr 2
      simp only [sOf, tOf] at hms ⊢
      rw [Nat.cast_sub hm]
      push_cast
      linear_combination hms

/-- The rings fill the note clock: `m d = n`. -/
theorem m_mul_d : mOf c y z * dOf c y z = n := by
  have : mOf c y z ∣ n := by
    simpa [ZMod.card] using addOrderOf_dvd_card (x := sOf c y z)
  exact Nat.mul_div_cancel' this

/-- Distinct places in distinct rings are distinct triads: `k t − j s` determines `k < d`
and `j < m`, since `s` and `t` generate the note clock. -/
theorem ring_inj (hst : ∃ a b : ZMod n, a * sOf c y z + b * tOf c z w = 1) {k k' j j' : ℕ}
    (hk : k < dOf c y z) (hk' : k' < dOf c y z) (hj : j < mOf c y z) (hj' : j' < mOf c y z)
    (h : (k : ZMod n) * tOf c z w - (j : ZMod n) * sOf c y z =
      (k' : ZMod n) * tOf c z w - (j' : ZMod n) * sOf c y z) : k = k' ∧ j = j' := by
  obtain ⟨a, b, hab⟩ := hst
  have hm := mOf_pos c y z
  have hmd := m_mul_d c y z
  set m := mOf c y z
  set d := dOf c y z
  set s := sOf c y z
  set t := tOf c z w
  have hms : (m : ZMod n) * s = 0 := m_nsmul c y z
  set K : ℤ := (k : ℤ) - k'
  set J : ℤ := (j : ℤ) - j'
  have hKJ : (K : ZMod n) * t = (J : ZMod n) * s := by
    simp only [K, J]; push_cast; linear_combination h
  have hK : (K : ZMod n) = ((K : ZMod n) * a + b * J) * s := by
    linear_combination (-(K : ZMod n)) * hab + b * hKJ
  have hmK : ((m * K : ℤ) : ZMod n) = 0 := by
    push_cast; rw [hK]; linear_combination ((K : ZMod n) * a + b * J) * hms
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← hmd] at hmK
  push_cast at hmK
  have hdK : (d : ℤ) ∣ K := (Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hm.ne') hmK)
  have hK0 : K = 0 := Int.eq_zero_of_abs_lt_dvd hdK (by rw [abs_lt]; constructor <;> omega)
  have hk_eq : k = k' := by simp only [K] at hK0; omega
  refine ⟨hk_eq, ?_⟩
  have hJs : J • s = 0 := by
    rw [zsmul_eq_mul, ← hKJ, hK0]; simp
  have hmJ : (m : ℤ) ∣ J := addOrderOf_dvd_iff_zsmul_eq_zero.2 hJs
  have hJ0 : J = 0 := Int.eq_zero_of_abs_lt_dvd hmJ (by rw [abs_lt]; constructor <;> omega)
  simp only [J] at hJ0; omega

theorem snake_inj (hst : ∃ a b : ZMod n, a * sOf c y z + b * tOf c z w = 1) {p p' : ℕ}
    (hp : p < 2 * n) (hp' : p' < 2 * n) (h : snake c y z w p = snake c y z w p') : p = p' := by
  have hm := mOf_pos c y z
  have hmd := m_mul_d c y z
  have hk : ∀ p, p < 2 * n → p / (2 * mOf c y z) < dOf c y z := by
    intro p hp
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    rw [← hmd] at hp; linarith
  have hj : ∀ p, p % (2 * mOf c y z) / 2 < mOf c y z := by
    intro p
    have := Nat.mod_lt p (show 0 < 2 * mOf c y z by omega)
    omega
  have hdm := Nat.div_add_mod p (2 * mOf c y z)
  have hdm' := Nat.div_add_mod p' (2 * mOf c y z)
  have hq : p % (2 * mOf c y z) % 2 = p % 2 := Nat.mod_mod_of_dvd _ (dvd_mul_right 2 _)
  have hq' : p' % (2 * mOf c y z) % 2 = p' % 2 := Nat.mod_mod_of_dvd _ (dvd_mul_right 2 _)
  have key : p % 2 = p' % 2 ∧ ((p / (2 * mOf c y z) : ℕ) : ZMod n) * tOf c z w -
      ((p % (2 * mOf c y z) / 2 : ℕ) : ZMod n) * sOf c y z =
      ((p' / (2 * mOf c y z) : ℕ) : ZMod n) * tOf c z w -
      ((p' % (2 * mOf c y z) / 2 : ℕ) : ZMod n) * sOf c y z := by
    unfold snake at h
    by_cases he : p % 2 = 0 <;> by_cases he' : p' % 2 = 0 <;>
      simp only [he, he', ite_true, ite_false, Prod.mk.injEq, Bool.true_eq_false,
        Bool.false_eq_true, and_true, and_false, sub_left_inj] at h
    · exact ⟨by omega, h⟩
    · exact ⟨by omega, h⟩
  obtain ⟨h1, h2⟩ := ring_inj c y z w hst (hk p hp) (hk p' hp') (hj p) (hj p') key.2
  have hpar := key.1
  rw [← hdm, ← hdm', h1]
  omega

theorem snake_adj (p : ℕ) : (triad c).Adj (snake c y z w p) (snake c y z w (p + 1)) := by
  rw [← SimpleGraph.mem_edgeSet, step_eq, edge, SimpleGraph.mem_edgeSet, triad,
    SimpleGraph.fromRel_adj]
  exact ⟨by simp, Or.inl ⟨rfl, rfl, _, rfl⟩⟩

/-- The snake's first `N` steps as a walk. -/
def snakeWalk : (N : ℕ) → (triad c).Walk (snake c y z w 0) (snake c y z w N)
  | 0 => .nil
  | N + 1 => (snakeWalk N).concat (snake_adj c y z w N)

theorem support_snakeWalk (N : ℕ) :
    (snakeWalk c y z w N).support = (List.range (N + 1)).map (snake c y z w) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [snakeWalk, SimpleGraph.Walk.support_concat, ih]
    simp [List.range_succ]

/-- **The snake goes through every triad once.** -/
theorem snake_isHamiltonian (hst : ∃ a b : ZMod n, a * sOf c y z + b * tOf c z w = 1) :
    (snakeWalk c y z w (2 * n - 1)).IsHamiltonian := by
  have hn := NeZero.pos n
  have hnd : ((List.range (2 * n)).map (snake c y z w)).Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro p hp p' hp' h
    exact snake_inj c y z w hst (List.mem_range.1 hp) (List.mem_range.1 hp') h
  have hall : ∀ v, v ∈ (List.range (2 * n)).map (snake c y z w) := by
    have hcard : ((List.range (2 * n)).map (snake c y z w)).toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_range,
        Fintype.card_prod, ZMod.card, Fintype.card_bool, mul_comm]
    intro v
    rw [← List.mem_toFinset, hcard]; exact Finset.mem_univ v
  have hs : (snakeWalk c y z w (2 * n - 1)).support = (List.range (2 * n)).map (snake c y z w) := by
    rw [support_snakeWalk, show 2 * n - 1 + 1 = 2 * n by omega]
  refine SimpleGraph.Walk.IsPath.isHamiltonian_of_mem (SimpleGraph.Walk.IsPath.mk' ?_) ?_
  · rw [hs]; exact hnd
  · intro v; rw [hs]; exact hall v

end

end Snake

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
