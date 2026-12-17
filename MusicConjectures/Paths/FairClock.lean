module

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
# Every triad graph is fair: snakes through rings

Gillibert's fair traversal question (Left to Solve `gillibert-fair-traversal`; L. Gillibert,
"The Fair Traversal Conjecture", note of 17 November 2026, 2 pages): does every connected
vertex-transitive graph have a nonempty list of Hamiltonian paths, repetitions allowed, using
every edge equally often? See `notes/problems/gillibert-fair-traversal.md`, where the proof below
is written on paper.

**Theorem** (`fair_triad`): yes for every triad graph. On the note clock `ZMod n`, a move `i` joins
the major triad on `r` (`(r, false)`) to the minor triad on `r + c i` (`(r + c i, true)`); the
three offsets `c` are distinct and generate the note clock (the graph is connected). On 12 notes with
offsets 0, 4, 9 this is the graph of P, L, R (`BackbiteTriads.plr`, checked by
certificate in `FairTriads`); every connected cubic Cayley graph of a dihedral
group by three reflections is of this form (the note).

The proof, all in this file:

* *Rings and the snake* (`snake`, `snakeWalk`). Fix an ordered choice of moves `y, z, w`. From a
  minor triad, `y` then `z` moves by `s = c y − c z`; the `y`/`z` rings have `2m` triads,
  `m` the order of `s`, and there are `d = n / m` of them. The snake walks ring `k` from the
  minor triad on `k t` (`t = c w − c z`), all of it but its last step, then takes a `w` step to
  the next ring. It is a Hamiltonian path (`snake_isHamiltonian`: distinct rings are distinct
  cosets because `s` and `t` generate the note clock, `ring_inj`) using `y` `n` times, `z` `n − d`
  times and `w` `d − 1` times (`snake_counts`). The rings joined by `w` are the brick product of
  B. Alspach and C.-Q. Zhang, "Hamilton cycles in cubic Cayley graphs on dihedral groups",
  Ars Combin. 28 (1989) 101–108 (Def. 2.1 p. 102, used in the proof of Thm 3.1, pp. 106–107); the
  counts and their use are ours.
* *Averaging* (`card_mem_map`). The 12 transpositions and 12 inversions of the note clock (`act`,
  `2n` in all) keep every move; exactly two of them take a given edge to another edge of the same
  move (`card_act_edge`). So over all symmetries, a Hamiltonian path meets each edge of move `x`
  twice as often as it uses `x`.
* *The balance* (`total_eq`). The six snakes, the one leaving out move `v` taken `λ_v` times with
  `λ_v` the product of the other two numbers `2n + 2 − 3 d` (`lam`), use the three moves equally
  in total: this is the weighting `1 / (n + 1 − 3d/2)` of the note, denominators cleared. The
  family (`fam`) is these snakes under all symmetries.

Ours (no source): the statement in Lean and the proof (the construction is the note's).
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

/-- The transpositions `(a, false)` and inversions `(a, true)`. -/
def act (g : ZMod n × Bool) (x : ZMod n × Bool) : ZMod n × Bool :=
  if g.2 then (g.1 - x.1, !x.2) else (x.1 + g.1, x.2)

omit [NeZero n] in
theorem act_injective (g : ZMod n × Bool) : Function.Injective (act g) := by
  intro x y h
  rcases g with ⟨a, _ | _⟩ <;> simp only [act, Bool.false_eq_true, ite_false, ite_true,
    Prod.mk.injEq] at h
  · exact Prod.ext (by simpa using h.1) h.2
  · exact Prod.ext (by simpa using h.1) (by simpa using h.2)

omit [NeZero n] in
theorem act_adj (g : ZMod n × Bool) {x y : ZMod n × Bool} (h : (triad c).Adj x y) :
    (triad c).Adj (act g x) (act g y) := by
  have key : ∀ x y, rel c x y → rel c (act g x) (act g y) ∨ rel c (act g y) (act g x) := by
    rintro ⟨r, b⟩ ⟨r', b'⟩ ⟨hb, hb', i, hi⟩
    simp only at hb hb' hi; subst hb hb' hi
    rcases g with ⟨a, _ | _⟩
    · left; refine ⟨rfl, rfl, i, ?_⟩; simp [act]; ring
    · right; refine ⟨rfl, rfl, i, ?_⟩; simp [act]; ring
  rw [triad, SimpleGraph.fromRel_adj] at h ⊢
  refine ⟨(act_injective g).ne h.1, ?_⟩
  rcases h.2 with h | h
  · exact key _ _ h
  · exact (key _ _ h).symm

/-- A symmetry as a graph map. -/
def actHom (g : ZMod n × Bool) : triad c →g triad c where
  toFun := act g
  map_rel' h := act_adj c g h

omit [NeZero n] in
theorem act_edge (g : ZMod n × Bool) (i : Fin 3) (r : ZMod n) :
    Sym2.map (act g) (edge c i r) = edge c i (if g.2 then g.1 - r - c i else r + g.1) := by
  rcases g with ⟨a, _ | _⟩
  · simp [edge, act]; ring
  · simp [edge, act, Sym2.eq_swap]; ring

variable {c}

omit [NeZero n] in
theorem edge_inj (hc : Function.Injective c) {i j : Fin 3} {r r' : ZMod n}
    (h : edge c i r = edge c j r') : i = j ∧ r = r' := by
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [Prod.mk.injEq, and_true] at h1 h2
    subst h1
    exact ⟨hc (add_left_cancel h2), rfl⟩
  · simp at h1

/-- Exactly two symmetries take an edge to another edge of the same move: one transposition,
one inversion. -/
theorem card_act_edge (hc : Function.Injective c) (i j : Fin 3) (r r' : ZMod n) :
    (Finset.univ.filter fun g => Sym2.map (act g) (edge c j r') = edge c i r).card =
      if j = i then 2 else 0 := by
  simp only [act_edge]
  split_ifs with hij
  · subst hij
    have : (Finset.univ.filter fun g : ZMod n × Bool =>
        edge c j (if g.2 then g.1 - r' - c j else r' + g.1) = edge c j r) =
        {(r - r', false), (r + r' + c j, true)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro h
        have := (edge_inj hc h).2
        cases b
        · left; simp at this; exact ⟨by rw [← this]; ring, rfl⟩
        · right; simp at this; exact ⟨by rw [← this]; ring, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · simp
        · simp; ring_nf
    rw [this, Finset.card_pair]
    simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro g _ h
    exact hij (edge_inj hc h).1

/-- The number of edges of move `i` in a list of edges. -/
def countMove (c : Fin 3 → ZMod n) (i : Fin 3) (l : List (Sym2 (ZMod n × Bool))) : ℕ :=
  l.countP fun e => ∃ r, e = edge c i r


omit [NeZero n] in
theorem sym2_map_act_injective (g : ZMod n × Bool) : Function.Injective (Sym2.map (act g)) :=
  Sym2.map.injective (act_injective g)

/-- **Averaging**: over the `2n` symmetries, an edge of move `i` is met twice as often as the
list has edges of move `i`. -/
theorem card_mem_map (hc : Function.Injective c) (i : Fin 3) (r : ZMod n) :
    ∀ L : List (Sym2 (ZMod n × Bool)), L.Nodup → (∀ e ∈ L, ∃ j r', e = edge c j r') →
      (Finset.univ.filter fun g => edge c i r ∈ L.map (Sym2.map (act g))).card =
        2 * countMove c i L
  | [], _, _ => by simp [countMove]
  | e' :: L, hnd, hL => by
    obtain ⟨j, r', rfl⟩ := hL _ List.mem_cons_self
    have ih := card_mem_map hc i r L (List.nodup_cons.1 hnd).2
      (fun e he => hL e (List.mem_cons_of_mem _ he))
    have hsplit : (Finset.univ.filter fun g =>
        edge c i r ∈ (edge c j r' :: L).map (Sym2.map (act g))) =
        (Finset.univ.filter fun g => Sym2.map (act g) (edge c j r') = edge c i r) ∪
        (Finset.univ.filter fun g => edge c i r ∈ L.map (Sym2.map (act g))) := by
      ext g; simp only [List.map_cons, List.mem_cons, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_union, eq_comm]
    have hdisj : Disjoint
        (Finset.univ.filter fun g => Sym2.map (act g) (edge c j r') = edge c i r)
        (Finset.univ.filter fun g => edge c i r ∈ L.map (Sym2.map (act g))) := by
      rw [Finset.disjoint_filter]
      intro g _ h1 h2
      obtain ⟨e'', he'', h3⟩ := List.mem_map.1 h2
      have := sym2_map_act_injective g (h3.trans h1.symm)
      subst this
      exact (List.nodup_cons.1 hnd).1 he''
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, card_act_edge hc]
    have hcl : (∃ r'', edge c j r' = edge c i r'') ↔ j = i :=
      ⟨fun ⟨_, h⟩ => (edge_inj hc h).1, fun h => ⟨r', h ▸ rfl⟩⟩
    have hcm : countMove c i (edge c j r' :: L) = countMove c i L + if j = i then 1 else 0 := by
      simp only [countMove, List.countP_cons, hcl, decide_eq_true_eq]
    rw [hcm]
    split_ifs <;> omega


/-! ### Counting along `List.range` -/

theorem countP_even (N : ℕ) : (List.range (2 * N)).countP (fun p => p % 2 = 0) = N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, List.range_succ, List.range_succ,
      List.countP_append, List.countP_append, ih]
    simp only [List.countP_singleton, decide_eq_true_eq]
    split_ifs <;> omega

theorem countP_block (m : ℕ) (hm : 0 < m) :
    (List.range m).countP (fun q => (q + 1) % m = 0) = 1 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [List.range_succ, List.countP_append, List.countP_eq_zero.2]
  · simp
  · intro q hq
    have := List.mem_range.1 hq
    simp only [decide_eq_true_eq]
    rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem countP_ends (m D : ℕ) (hm : 0 < m) :
    (List.range (m * D)).countP (fun p => (p + 1) % m = 0) = D := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Nat.mul_succ, List.range_add, List.countP_append, ih, List.countP_map]
    congr 1
    refine (List.countP_congr ?_).trans (countP_block m hm)
    intro q _
    simp only [Function.comp, decide_eq_true_eq]
    rw [show m * D + q + 1 = q + 1 + m * D by ring, Nat.add_mul_mod_self_left]

theorem countP_split {α : Type*} (l : List α) (P Q : α → Prop) [DecidablePred P]
    [DecidablePred Q] :
    l.countP (fun a => P a) = l.countP (fun a => P a ∧ Q a) + l.countP (fun a => P a ∧ ¬Q a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.countP_cons, ih, decide_eq_true_eq]
    by_cases hP : P a <;> by_cases hQ : Q a <;> simp [hP, hQ] <;> omega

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

theorem edges_snakeWalk (N : ℕ) :
    (snakeWalk c y z w N).edges =
      (List.range N).map fun p => s(snake c y z w p, snake c y z w (p + 1)) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [snakeWalk, SimpleGraph.Walk.edges_concat, ih]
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

variable {c y z w}

theorem countMove_snake (hc : Function.Injective c) (N : ℕ) (i : Fin 3) :
    countMove c i (snakeWalk c y z w N).edges = (List.range N).countP (fun p => mv c y z w p = i) := by
  rw [edges_snakeWalk, countMove, List.countP_map]
  apply List.countP_congr
  intro p _
  simp only [Function.comp, decide_eq_true_eq, step_eq]
  exact ⟨fun ⟨_, h⟩ => (edge_inj hc h).1, fun h => ⟨root c y z w p, h ▸ rfl⟩⟩

theorem two_n_eq : 2 * mOf c y z * dOf c y z = 2 * n := by
  rw [mul_assoc, m_mul_d]

/-- **The moves of the snake**: `y` `n` times, `w` `d − 1` times, `z` `n − d` times. -/
theorem snake_counts (hc : Function.Injective c) (hyz : y ≠ z) (hzw : z ≠ w) (hwy : w ≠ y) :
    countMove c y (snakeWalk c y z w (2 * n - 1)).edges = n ∧
    countMove c w (snakeWalk c y z w (2 * n - 1)).edges = dOf c y z - 1 ∧
    countMove c z (snakeWalk c y z w (2 * n - 1)).edges = n - dOf c y z := by
  have hn := NeZero.pos n
  have hm := mOf_pos c y z
  have hmd := m_mul_d c y z
  have hd : 0 < dOf c y z := by
    rcases Nat.eq_zero_or_pos (dOf c y z) with h | h
    · rw [h] at hmd; omega
    · exact h
  have hev : ∀ p, (p + 1) % (2 * mOf c y z) = 0 → p % 2 = 1 := by
    intro p h
    have := Nat.dvd_trans (dvd_mul_right 2 (mOf c y z)) (Nat.dvd_of_mod_eq_zero h)
    omega
  have hy : ∀ p, mv c y z w p = y ↔ p % 2 = 0 := by
    intro p; unfold mv; split_ifs with h1 h2 <;> simp_all [Ne.symm hyz]
  have hw : ∀ p, mv c y z w p = w ↔ (p + 1) % (2 * mOf c y z) = 0 := by
    intro p; unfold mv; split_ifs with h1 h2
    · simp only [hwy.symm, false_iff]; intro h; have := hev p h; omega
    · simp [h2]
    · simp [h2, hzw]
  have hz : ∀ p, mv c y z w p = z ↔ ¬ p % 2 = 0 ∧ ¬ (p + 1) % (2 * mOf c y z) = 0 := by
    intro p; unfold mv; split_ifs with h1 h2 <;> simp_all [Ne.symm hzw]
  have hsplit : List.range (2 * n) = List.range (2 * n - 1) ++ [2 * n - 1] := by
    rw [← List.range_succ]; congr 1; omega
  have hcy : (List.range (2 * n - 1)).countP (fun p => p % 2 = 0) = n := by
    have := countP_even n
    rw [hsplit, List.countP_append] at this
    simp only [List.countP_singleton, decide_eq_true_eq] at this
    rw [ite_eq_right (by omega)] at this; omega
  have hcw : (List.range (2 * n - 1)).countP (fun p => (p + 1) % (2 * mOf c y z) = 0) =
      dOf c y z - 1 := by
    have := countP_ends (2 * mOf c y z) (dOf c y z) (by omega)
    rw [two_n_eq, hsplit, List.countP_append] at this
    simp only [List.countP_singleton, decide_eq_true_eq] at this
    rw [ite_eq_left (by rw [show 2 * n - 1 + 1 = 2 * mOf c y z * dOf c y z by
      rw [two_n_eq]; omega]; exact Nat.mul_mod_right _ _)] at this
    omega
  have hlen := countP_split (List.range (2 * n - 1)) (fun _ => True) (fun p => p % 2 = 0)
  have hlen2 := countP_split (List.range (2 * n - 1)) (fun p => ¬ p % 2 = 0)
    (fun p => (p + 1) % (2 * mOf c y z) = 0)
  simp only [true_and, decide_true, List.countP_true, List.length_range] at hlen
  refine ⟨?_, ?_, ?_⟩
  · rw [countMove_snake hc]; simp only [hy]; exact hcy
  · rw [countMove_snake hc]; simp only [hw]; exact hcw
  · rw [countMove_snake hc]; simp only [hz]
    have h3 : (List.range (2 * n - 1)).countP (fun p => ¬ p % 2 = 0 ∧
        (p + 1) % (2 * mOf c y z) = 0) = dOf c y z - 1 := by
      rw [← hcw]; apply List.countP_congr; intro p _
      simp only [decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨by have := hev p h; omega, h⟩⟩
    have hd2 : dOf c y z ≤ n :=
      calc dOf c y z ≤ mOf c y z * dOf c y z := Nat.le_mul_of_pos_left _ hm
        _ = n := hmd
    omega

omit [NeZero n] in
theorem dOf_swap : dOf c z y = dOf c y z := by
  simp only [dOf, mOf, sOf]
  rw [← neg_sub, addOrderOf_neg]

theorem two_d_le (hc : Function.Injective c) (hyz : y ≠ z) : 2 * dOf c y z ≤ n := by
  have hmd := m_mul_d c y z
  have hm2 : 2 ≤ mOf c y z := by
    have hm := mOf_pos c y z
    by_contra h
    have h1 : mOf c y z = 1 := by omega
    rw [mOf, AddMonoid.addOrderOf_eq_one_iff, sOf, sub_eq_zero] at h1
    exact hyz (hc h1)
  calc 2 * dOf c y z ≤ mOf c y z * dOf c y z := Nat.mul_le_mul_right _ hm2
    _ = n := hmd

theorem one_le_d : 1 ≤ dOf c y z := by
  have hmd := m_mul_d c y z
  have hn := NeZero.pos n
  rcases Nat.eq_zero_or_pos (dOf c y z) with h | h
  · rw [h] at hmd; omega
  · exact h

end

end Snake

/-! ### Assembly -/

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

omit [NeZero n] in
theorem edge_of_adj {x y : ZMod n × Bool} (h : (triad c).Adj x y) :
    ∃ i r, s(x, y) = edge c i r := by
  rw [triad, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨hx, hy, i, hi⟩ | ⟨hx, hy, i, hi⟩
  · refine ⟨i, x.1, ?_⟩
    rw [edge, ← hx, ← hi, ← hy]
  · refine ⟨i, y.1, ?_⟩
    rw [edge, Sym2.eq_swap, ← hx, ← hi, ← hy]

omit [NeZero n] in
theorem walk_edges_form {u v : ZMod n × Bool} (p : (triad c).Walk u v) :
    ∀ e ∈ p.edges, ∃ j r', e = edge c j r' := by
  intro e he
  have := p.edges_subset_edgeSet he
  induction e using Sym2.ind with
  | _ x y => exact edge_of_adj ((SimpleGraph.mem_edgeSet _).1 this)

/-- The ordered moves `(y, z, w)` of the six snakes. -/
def tri : Fin 6 → Fin 3 × Fin 3 × Fin 3 :=
  ![(0, 1, 2), (1, 0, 2), (0, 2, 1), (2, 0, 1), (1, 2, 0), (2, 1, 0)]

variable (c)

/-- The number of rings of the snakes that leave out move `v`. -/
noncomputable def D (v : Fin 3) : ℕ := ![dOf c 1 2, dOf c 0 2, dOf c 0 1] v

/-- The weight factor of move `v`: twice `n + 1 − 3d/2`. -/
noncomputable def W (v : Fin 3) : ℕ := 2 * n + 2 - 3 * D c v

/-- The number of copies of each snake that leaves out move `v`. -/
noncomputable def lam (v : Fin 3) : ℕ := ![W c 1 * W c 2, W c 0 * W c 2, W c 0 * W c 1] v

/-- The family: a snake `j`, a copy, a symmetry. -/
abbrev Idx := Σ j : Fin 6, Fin (lam c (tri j).2.2) × (ZMod n × Bool)

noncomputable def fam (i : Idx c) :
    (triad c).Walk (act i.2.2 (snake c (tri i.1).1 (tri i.1).2.1 (tri i.1).2.2 0))
      (act i.2.2 (snake c (tri i.1).1 (tri i.1).2.1 (tri i.1).2.2 (2 * n - 1))) :=
  (snakeWalk c (tri i.1).1 (tri i.1).2.1 (tri i.1).2.2 (2 * n - 1)).map (actHom c i.2.2)

/-- Uses of move `x` by snake `j`. -/
noncomputable def cnt (j : Fin 6) (x : Fin 3) : ℕ :=
  countMove c x (snakeWalk c (tri j).1 (tri j).2.1 (tri j).2.2 (2 * n - 1)).edges

variable {c}

omit [NeZero n] in
theorem hst_tri (hconn : ∃ a b : ZMod n, a * (c 1 - c 0) + b * (c 2 - c 0) = 1) (j : Fin 6) :
    ∃ a b : ZMod n, a * sOf c (tri j).1 (tri j).2.1 + b * tOf c (tri j).2.1 (tri j).2.2 = 1 := by
  obtain ⟨a, b, hab⟩ := hconn
  fin_cases j <;> simp only [tri, sOf, tOf] <;> simp
  · exact ⟨-a - b, b, by linear_combination hab⟩
  · exact ⟨a, b, by linear_combination hab⟩
  · exact ⟨-a - b, a, by linear_combination hab⟩
  · exact ⟨b, a, by linear_combination hab⟩
  · exact ⟨a, -a - b, by linear_combination hab⟩
  · exact ⟨b, -a - b, by linear_combination hab⟩

theorem fam_isHamiltonian (hconn : ∃ a b : ZMod n, a * (c 1 - c 0) + b * (c 2 - c 0) = 1)
    (i : Idx c) : (fam c i).IsHamiltonian :=
  SimpleGraph.Walk.IsHamiltonian.map (Finite.injective_iff_bijective.1 (act_injective i.2.2))
    (snake_isHamiltonian c _ _ _ (hst_tri hconn i.1))

theorem card_fam (hc : Function.Injective c)
    (hconn : ∃ a b : ZMod n, a * (c 1 - c 0) + b * (c 2 - c 0) = 1) (x : Fin 3) (r : ZMod n) :
    (Finset.univ.filter fun i : Idx c => edge c x r ∈ (fam c i).edges).card =
      ∑ j : Fin 6, lam c (tri j).2.2 * (2 * cnt c j x) := by
  rw [Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  have he : ∀ q g, (fam c ⟨j, (q, g)⟩).edges =
      (snakeWalk c (tri j).1 (tri j).2.1 (tri j).2.2 (2 * n - 1)).edges.map (Sym2.map (act g)) :=
    fun q g => SimpleGraph.Walk.edges_map _ _
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  congr 1
  rw [← Finset.card_filter]
  exact card_mem_map hc x r _
    (snake_isHamiltonian c _ _ _ (hst_tri hconn j)).isPath.edges_nodup (walk_edges_form _)

theorem tri_ne : ∀ j : Fin 6, (tri j).1 ≠ (tri j).2.1 ∧ (tri j).2.1 ≠ (tri j).2.2 ∧
    (tri j).2.2 ≠ (tri j).1 := by decide

theorem tri_cover : ∀ (j : Fin 6) (x : Fin 3), x = (tri j).1 ∨ x = (tri j).2.1 ∨ x = (tri j).2.2 := by
  decide

omit [NeZero n] in
theorem dOf_tri (j : Fin 6) : dOf c (tri j).1 (tri j).2.1 = D c (tri j).2.2 := by
  fin_cases j <;> simp only [tri, D] <;> simp
  · exact dOf_swap
  · exact dOf_swap
  · exact dOf_swap

theorem cnt_eq (hc : Function.Injective c) (j : Fin 6) (x : Fin 3) :
    cnt c j x = if x = (tri j).1 then n else if x = (tri j).2.2 then D c (tri j).2.2 - 1
      else n - D c (tri j).2.2 := by
  obtain ⟨h1, h2, h3⟩ := snake_counts hc (tri_ne j).1 (tri_ne j).2.1 (tri_ne j).2.2
  rcases tri_cover j x with rfl | rfl | rfl
  · rw [ite_eq_left rfl, cnt, h1]
  · rw [ite_eq_right (tri_ne j).1.symm, ite_eq_right (tri_ne j).2.1, cnt, h3, dOf_tri]
  · rw [ite_eq_right (tri_ne j).2.2, ite_eq_left rfl, cnt, h2, dOf_tri]

theorem D_bounds (hc : Function.Injective c) (v : Fin 3) : 1 ≤ D c v ∧ 2 * D c v ≤ n := by
  fin_cases v <;> simp only [D] <;> simp
  · exact ⟨one_le_d, two_d_le hc (by decide)⟩
  · exact ⟨one_le_d, two_d_le hc (by decide)⟩
  · exact ⟨one_le_d, two_d_le hc (by decide)⟩

/-- **The balance**: every move is used equally by the weighted family. -/
theorem total_eq (hc : Function.Injective c) (x : Fin 3) :
    ∑ j : Fin 6, lam c (tri j).2.2 * (2 * cnt c j x) =
      ∑ j : Fin 6, lam c (tri j).2.2 * (2 * cnt c j 0) := by
  simp only [cnt_eq hc, Fin.sum_univ_six]
  obtain ⟨a0, b0⟩ := D_bounds hc 0
  obtain ⟨a1, b1⟩ := D_bounds hc 1
  obtain ⟨a2, b2⟩ := D_bounds hc 2
  fin_cases x <;> simp [tri, lam, W] <;> zify [a0, a1, a2, b0, b1, b2,
    show 3 * D c 0 ≤ 2 * n + 2 by omega, show 3 * D c 1 ≤ 2 * n + 2 by omega,
    show 3 * D c 2 ≤ 2 * n + 2 by omega, show D c 0 ≤ n by omega, show D c 1 ≤ n by omega,
    show D c 2 ≤ n by omega] <;> ring

theorem W_pos (hc : Function.Injective c) (v : Fin 3) : 0 < W c v := by
  have := D_bounds hc v
  simp only [W]; omega

theorem lam_pos (hc : Function.Injective c) (v : Fin 3) : 0 < lam c v := by
  have := W_pos hc 0; have := W_pos hc 1; have := W_pos hc 2
  fin_cases v <;> simp only [lam] <;> simp [*]

/-- **Every triad graph is fair.** On the note clock `ZMod n`, with three distinct move offsets `c`
(major triad on `r` joined to the minor triads on `r + c i`) and the graph connected
(`hconn`: the differences of the offsets generate `ZMod n`, i.e. `gcd(n, c 1 − c 0, c 2 − c 0)
= 1`), there is a nonempty list of Hamiltonian paths using every edge equally often, in the
shape of the site's target for `gillibert-fair-traversal`. -/
theorem fair_triad (hc : Function.Injective c)
    (hconn : ∃ a b : ZMod n, a * (c 1 - c 0) + b * (c 2 - c 0) = 1) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → ZMod n × Bool)
      (P : ∀ i, (triad c).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (triad c).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k := by
  obtain ⟨a', b', P', hH, hk⟩ := fin_of_family (G := triad c) _ _ (fam c)
    (∑ j : Fin 6, lam c (tri j).2.2 * (2 * cnt c j 0)) (fam_isHamiltonian hconn) (by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
      obtain ⟨i, r, hxr⟩ := edge_of_adj ((SimpleGraph.mem_edgeSet _).1 he)
      rw [hxr, card_fam hc hconn, total_eq hc])
  refine ⟨_, _, ?_, ?_, a', b', P', hH, hk⟩
  · exact Fintype.card_pos_iff.2 ⟨⟨0, ⟨0, lam_pos hc _⟩, (0, false)⟩⟩
  · rw [Fin.sum_univ_succ]
    have : 0 < lam c (tri 0).2.2 * (2 * cnt c 0 0) := by
      rw [cnt_eq hc]
      simp only [tri]
      have := lam_pos hc 2
      have := NeZero.pos n
      simp [*]
    omega

/-- The hypotheses hold for the 24 triads of the 12-note clock under P, L, R. -/
example : ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → ZMod 12 × Bool)
      (P : ∀ i, (triad ![0, 4, 9]).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (triad ![0, 4, 9]).edgeSet,
          (Finset.univ.filter fun i => e ∈ (P i).edges).card = k :=
  fair_triad (by decide) ⟨1, 1, by decide⟩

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
