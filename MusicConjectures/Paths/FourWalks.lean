module

public import MusicConjectures.Paths.LiftedWhole

/-!
# Four walks that the kernel checks

A finite commutative group and four steps `u 0` to `u 3`. The elements are named by numbers below
`N` (`Chart`), and `nx d v` is the number met from `v` by the move `d`: the step `u d` for `d < 4`,
the opposite of `u (d - 4)` for `d` from 4 to 7. A walk of `N` moves is one number, whose digits in
base 8 are the moves.

* `run`: follows a walk, and keeps in two numbers, as binary digits, the elements met and the edges
  used.
* `Good N nx W`: the four walks `W` meet all elements and come back, and use all edges.
* `Walks`: four walks in the group that each meet all elements, and that share out all edges.
* **`Chart.isHamiltonDecomposableInto`**: then the graph splits into four Hamilton cycles.

The method is our own.
-/

@[expose] public section

namespace FourWalks

open SimpleGraph LiftedTours

universe v

/-- The number of the edge of the move `d` from `v` to `w`: four edges begin at each element. -/
def edge (d v w : ℕ) : ℕ :=
  Nat.add (Nat.mul 4 (bif Nat.blt d 4 then v else w)) (Nat.mod d 4)

theorem edge_eq (d v w : ℕ) : edge d v w = 4 * (if d < 4 then v else w) + d % 4 := by
  change 4 * (bif Nat.blt d 4 then v else w) + d % 4 = _
  by_cases h : d < 4
  · rw [Nat.blt_eq.mpr h, ite_eq_left h]; rfl
  · rw [Bool.eq_false_iff.2 fun h' => h (Nat.blt_eq.mp h'), ite_eq_right h]; rfl

/-- `n` moves of the walk `W` from `v`. `V` holds the elements met before, `M` the edges used. The
kernel is faster with `Nat.div` than with `/`, and so on. -/
def run (nx : ℕ → ℕ → ℕ) (full n : ℕ) : ℕ → ℕ → ℕ → ℕ → (ℕ → Bool) → Bool :=
  Nat.rec (fun _ v V M k => Nat.beq v 0 && (Nat.beq V full && k M))
    (fun _ next W v V M k => next (Nat.div W 8) (nx (Nat.mod W 8) v)
      (Nat.lor V (Nat.shiftLeft 1 v))
      (Nat.lor M (Nat.shiftLeft 1 (edge (Nat.mod W 8) v (nx (Nat.mod W 8) v)))) k) n

/-- What the kernel checks. -/
def Good (N : ℕ) (nx : ℕ → ℕ → ℕ) (W : Fin 4 → ℕ) : Bool :=
  let r := run nx (2 ^ N - 1) N
  r (W 0) 0 0 0 fun M => r (W 1) 0 0 M fun M => r (W 2) 0 0 M fun M => r (W 3) 0 0 M fun M =>
    Nat.beq M (2 ^ (4 * N) - 1)

/-- The move number `i` of a walk. -/
def digit (W i : ℕ) : ℕ := W / 8 ^ i % 8

/-- The element met after `i` moves from `v`. -/
def spot (nx : ℕ → ℕ → ℕ) (W v : ℕ) : ℕ → ℕ
  | 0 => v
  | i + 1 => nx (digit W i) (spot nx W v i)

/-- The edge number `i` of a walk. -/
def used (nx : ℕ → ℕ → ℕ) (W v i : ℕ) : ℕ :=
  edge (digit W i) (spot nx W v i) (spot nx W v (i + 1))

variable {nx : ℕ → ℕ → ℕ}

theorem digit_succ (W i : ℕ) : digit (W / 8) i = digit W (i + 1) := by
  rw [digit, digit, Nat.div_div_eq_div_mul, pow_succ']

theorem spot_succ (W v i : ℕ) : spot nx (W / 8) (nx (W % 8) v) i = spot nx W v (i + 1) := by
  induction i with
  | zero => simp [spot, digit]
  | succ i ih => rw [spot, ih, digit_succ]; rfl

theorem used_succ (W v i : ℕ) : used nx (W / 8) (nx (W % 8) v) i = used nx W v (i + 1) := by
  rw [used, used, digit_succ, spot_succ, spot_succ]

theorem used_zero (W v : ℕ) : used nx W v 0 = edge (W % 8) v (nx (W % 8) v) := by
  simp [used, spot, digit]

theorem testBit_or_shift (V v j : ℕ) :
    (V ||| 1 <<< v).testBit j = true ↔ V.testBit j = true ∨ v = j := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  simp

theorem exists_lt_succ {p : ℕ → Prop} {n : ℕ} :
    (∃ i < n + 1, p i) ↔ p 0 ∨ ∃ i < n, p (i + 1) := by
  constructor
  · rintro ⟨_ | i, h, hp⟩
    exacts [Or.inl hp, Or.inr ⟨i, by omega, hp⟩]
  · rintro (h | ⟨i, h, hp⟩)
    exacts [⟨0, by omega, h⟩, ⟨i + 1, by omega, hp⟩]

theorem run_spec {full : ℕ} {k : ℕ → Bool} : ∀ {n W v V M : ℕ}, run nx full n W v V M k = true →
    spot nx W v n = 0 ∧
      (∀ j, full.testBit j = true → V.testBit j = true ∨ ∃ i < n, spot nx W v i = j) ∧
      ∃ M', k M' = true ∧ ∀ j, M'.testBit j = true → M.testBit j = true ∨
        ∃ i < n, used nx W v i = j := by
  intro n
  induction n with
  | zero =>
    intro W v V M h
    replace h : (Nat.beq v 0 && (Nat.beq V full && k M)) = true := h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    have h2 := Nat.eq_of_beq_eq_true h2
    exact ⟨Nat.eq_of_beq_eq_true h1, fun j hj => Or.inl (h2 ▸ hj), M, h3, fun j hj => Or.inl hj⟩
  | succ n ih =>
    intro W v V M h
    obtain ⟨h1, h2, M', h3, h4⟩ := ih (W := W / 8) (v := nx (W % 8) v) (V := V ||| 1 <<< v)
      (M := M ||| 1 <<< edge (W % 8) v (nx (W % 8) v)) h
    refine ⟨by rw [← spot_succ]; exact h1, fun j hj => ?_, M', h3, fun j hj => ?_⟩
    · have := h2 j hj
      simp only [spot_succ, testBit_or_shift] at this
      rw [exists_lt_succ, ← or_assoc]
      exact this
    · have := h4 j hj
      simp only [used_succ, testBit_or_shift] at this
      rw [exists_lt_succ, ← or_assoc, used_zero]
      exact this

/-- What a good list of walks says. -/
theorem Good.spec {N : ℕ} {W : Fin 4 → ℕ} (h : Good N nx W = true) :
    (∀ c, spot nx (W c) 0 N = 0) ∧ (∀ c, ∀ j < N, ∃ i < N, spot nx (W c) 0 i = j) ∧
      ∀ j < 4 * N, ∃ c, ∃ i < N, used nx (W c) 0 i = j := by
  have full : ∀ {n j : ℕ}, j < n → (2 ^ n - 1).testBit j = true := fun {n j} hj => by
    rw [Nat.testBit_two_pow_sub_one]; simpa using hj
  obtain ⟨a0, b0, M0, h, e0⟩ := run_spec h
  obtain ⟨a1, b1, M1, h, e1⟩ := run_spec h
  obtain ⟨a2, b2, M2, h, e2⟩ := run_spec h
  obtain ⟨a3, b3, M3, h, e3⟩ := run_spec h
  replace h := Nat.eq_of_beq_eq_true h
  have all : ∀ {P : Fin 4 → Prop}, P 0 → P 1 → P 2 → P 3 → ∀ c, P c := by
    intro P p0 p1 p2 p3 c
    fin_cases c <;> assumption
  have go : ∀ {c : Fin 4}, (∀ j, (2 ^ N - 1).testBit j = true → (0 : ℕ).testBit j = true ∨
      ∃ i < N, spot nx (W c) 0 i = j) → ∀ j < N, ∃ i < N, spot nx (W c) 0 i = j :=
    fun h j hj => (h j (full hj)).resolve_left (by simp)
  refine ⟨all a0 a1 a2 a3, all (go b0) (go b1) (go b2) (go b3), fun j hj => ?_⟩
  rcases e3 j (h ▸ full hj) with h | h
  · rcases e2 j h with h | h
    · rcases e1 j h with h | h
      · rcases e0 j h with h | h
        · simp at h
        · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  · exact ⟨3, h⟩

variable {A : Type v} [AddCommGroup A] {u : Fin 4 → A} {N : ℕ} {f : ℕ → A}

/-- The move `d`. -/
def move (u : Fin 4 → A) (d : ℕ) : A :=
  if d < 4 then u (Fin.ofNat 4 d) else -u (Fin.ofNat 4 d)

/-- The walks `P 0` to `P 3` in the group itself: the move number `i` of the walk `c` is `μ c i`.
Each walk comes back and meets all elements, and each edge, from `x` by the step `u r`, is used. -/
structure Walks (u : Fin 4 → A) (N : ℕ) (μ : Fin 4 → ℕ → ℕ) (P : Fin 4 → ℕ → A) : Prop where
  lt : ∀ c i, μ c i < 8
  zero : ∀ c, P c 0 = 0
  next : ∀ c i, P c (i + 1) = P c i + move u (μ c i)
  back : ∀ c, P c N = 0
  meet : ∀ c x, ∃ i < N, P c i = x
  cover : ∀ (r : Fin 4) (x : A), ∃ c, ∃ i < N, μ c i = r ∧ P c i = x ∨
    μ c i = r + 4 ∧ P c (i + 1) = x

/-- **Four such walks are four Hamilton cycles.** -/
theorem Walks.isHamiltonDecomposableInto [Finite A] {μ : Fin 4 → ℕ → ℕ} {P : Fin 4 → ℕ → A}
    (w : Walks u N μ P) (card : Nat.card A = N) (hN : 3 ≤ N) (inj : Function.Injective u)
    (opp : ∀ i j, u i + u j ≠ 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (Set.range u)) 4 := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  have card : Fintype.card A = N := by rw [← Nat.card_eq_fintype_card, card]
  have hP : ∀ c, Function.Bijective fun i : Fin N => P c i := fun c => by
    refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun x => ?_, by simp [card]⟩
    obtain ⟨i, hi, h⟩ := w.meet c x
    exact ⟨⟨i, hi⟩, h⟩
  choose I hI hIx using w.meet
  have hi : ∀ c, ∀ i < N, I c (P c i) = i := fun c i h =>
    congrArg Fin.val (@(hP c).1 ⟨_, hI c (P c i)⟩ ⟨i, h⟩ (hIx c _))
  -- the tours, as tours modulo 0
  have cl : ∀ x y : A, cls (0 : A) x = cls 0 y ↔ x = y := fun x y => by
    rw [cls, cls, QuotientAddGroup.eq, AddSubgroup.zmultiples_zero_eq_bot, AddSubgroup.mem_bot,
      neg_add_eq_zero]
  let σ : Fin 4 → A ⧸ AddSubgroup.zmultiples (0 : A) → A := fun c X => move u (μ c (I c X.out))
  have hσ : ∀ c x, σ c (cls 0 x) = move u (μ c (I c x)) := fun c x => by
    simp only [σ]
    rw [(cl _ _).1 (QuotientAddGroup.out_eq' (cls (0 : A) x))]
  have tour : ∀ c, ∃ p, Tour (0 : A) (addOrderOf (0 : A)) N p 0 ∧
      ∀ x y, (graph 0 p).Adj x y ↔ y = x + σ c (cls 0 x) ∨ x = y + σ c (cls 0 y) := fun c =>
    exists_tour_of_steps (P := P c) hN (w.zero c)
      (fun i h => by rw [hσ, hi c i h, w.next])
      (by rw [w.back, smul_zero])
      (fun x => ⟨I c x, hI c x, by rw [hIx]⟩)
      fun i h j h' e => by
        rw [← hi c i h, ← hi c j h', (cl _ _).1 e]
  choose p T G using tour
  have adj : ∀ c x y, (graph 0 (p c)).Adj x y ↔
      ∃ i < N, x = P c i ∧ y = P c (i + 1) ∨ y = P c i ∧ x = P c (i + 1) := by
    intro c x y
    rw [G, hσ, hσ]
    constructor
    · rintro (h | h)
      · exact ⟨I c x, hI c x, Or.inl ⟨(hIx c x).symm, by rw [w.next, hIx]; exact h⟩⟩
      · exact ⟨I c y, hI c y, Or.inr ⟨(hIx c y).symm, by rw [w.next, hIx]; exact h⟩⟩
    · rintro ⟨i, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · left; rw [hi c i h, w.next]
      · right; rw [hi c i h, w.next]
  -- the edge of a move: a step and the element it leaves
  let E : Fin 4 → ℕ → Fin 4 × A := fun c i =>
    (Fin.ofNat 4 (μ c i), if μ c i < 4 then P c i else P c (i + 1))
  have ends : ∀ c i, P c i = (E c i).2 ∧ P c (i + 1) = (E c i).2 + u (E c i).1 ∨
      P c (i + 1) = (E c i).2 ∧ P c i = (E c i).2 + u (E c i).1 := by
    intro c i
    have h := w.next c i
    by_cases h4 : μ c i < 4
    · left
      simp only [E, ite_eq_left h4, true_and]
      rwa [move, ite_eq_left h4] at h
    · right
      simp only [E, ite_eq_right h4, true_and]
      rw [h, move, ite_eq_right h4, neg_add_cancel_right]
  have Einj : Function.Injective fun q : Fin 4 × Fin N => E q.1 q.2 := by
    refine ((Fintype.bijective_iff_surjective_and_card _).2 ⟨fun ⟨r, x⟩ => ?_, by simp [card]⟩).1
    have hr := r.2
    obtain ⟨c, i, h, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := w.cover r x
    · exact ⟨(c, ⟨i, h⟩), Prod.ext (Fin.ext (by simp only [E, h1, Fin.ofNat]; omega))
        (by simp only [E, h1, ite_eq_left hr, h2])⟩
    · exact ⟨(c, ⟨i, h⟩), Prod.ext (Fin.ext (by simp only [E, h1, Fin.ofNat]; omega))
        (by simp only [E, h1, ite_eq_right (show ¬ (r : ℕ) + 4 < 4 by omega), h2])⟩
  have : Nonempty A := ⟨0⟩
  have o1 : addOrderOf (0 : A) = 1 := addOrderOf_zero
  have GA : ∀ {x y}, (circulantGraph (Set.range u)).Adj x y ↔
      (∃ r, y = x + u r) ∨ ∃ r, x = y + u r := by
    intro x y
    simp only [circulantGraph, fromRel_adj, Set.mem_range]
    constructor
    · rintro ⟨-, ⟨r, h⟩ | ⟨r, h⟩⟩
      · exact Or.inr ⟨r, by rw [h]; abel⟩
      · exact Or.inl ⟨r, by rw [h]; abel⟩
    · have nz : ∀ r, u r ≠ 0 := fun r h => opp r r (by rw [h, add_zero])
      rintro (⟨r, rfl⟩ | ⟨r, rfl⟩)
      · exact ⟨fun h => nz r (left_eq_add.1 h), Or.inr ⟨r, by abel⟩⟩
      · exact ⟨fun h => nz r (add_eq_left.1 h), Or.inl ⟨r, by abel⟩⟩
  -- the two ends give the edge back
  have same : ∀ {e e' : A} {r r' : Fin 4}, (e = e' ∧ e + u r = e' + u r' ∨
      e = e' + u r' ∧ e + u r = e') → (r, e) = (r', e') := by
    rintro e e' r r' (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · rw [inj (add_left_cancel h)]
    · rw [add_assoc, add_eq_left] at h
      exact absurd h (opp r' r)
  refine PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.2 ⟨fun c => graph 0 (p c),
    PaperLib.SimpleGraph.isHamiltonDecomposition_iff.2 ⟨fun c =>
      PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
        ⟨inferInstance, inferInstance, ⟨fun x y h => ?_, fun x => encard_graph (T c) hN x⟩,
          connected_graph (T c) hN (by rw [o1]; simp)⟩, fun c c' hc => ?_, ?_⟩⟩
  · obtain ⟨i, -, h⟩ := (adj c x y).1 h
    rw [GA]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ends c i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h1, h2]
    exacts [Or.inl ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, Or.inl ⟨_, rfl⟩]
  · change Disjoint (graph 0 (p c)) (graph 0 (p c'))
    rw [disjoint_left]
    intro x y h h'
    obtain ⟨i, h1, h⟩ := (adj c x y).1 h
    obtain ⟨j, h2, h'⟩ := (adj c' x y).1 h'
    refine hc (congrArg Prod.fst (@Einj (c, ⟨i, h1⟩) (c', ⟨j, h2⟩) (same ?_)))
    change (E c i).2 = (E c' j).2 ∧ (E c i).2 + u (E c i).1 = (E c' j).2 + u (E c' j).1 ∨
      (E c i).2 = (E c' j).2 + u (E c' j).1 ∧ (E c i).2 + u (E c i).1 = (E c' j).2
    rcases ends c i with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases ends c' j with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      rw [← a2, ← a1, ← b2, ← b1] <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  · ext x y
    simp only [iSup_adj, adj]
    rw [GA]
    have use : ∀ r x, ∃ c, ∃ i < N, x = P c i ∧ x + u r = P c (i + 1) ∨
        x + u r = P c i ∧ x = P c (i + 1) := fun r x => by
      have hr := r.2
      obtain ⟨c, i, h, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := w.cover r x
      · refine ⟨c, i, h, Or.inl ⟨h2.symm, ?_⟩⟩
        rw [w.next, h1, h2, move, ite_eq_left hr, Fin.ofNat_val_eq_self]
      · refine ⟨c, i, h, Or.inr ⟨?_, h2.symm⟩⟩
        rw [← h2, w.next, h1, move, ite_eq_right (by omega),
          show Fin.ofNat 4 ((r : ℕ) + 4) = r from Fin.ext (by simp only [Fin.ofNat]; omega),
          neg_add_cancel_right]
    constructor
    · rintro ⟨c, i, -, h⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ends c i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rw [h1, h2]
      exacts [Or.inl ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, Or.inl ⟨_, rfl⟩]
    · rintro (⟨r, rfl⟩ | ⟨r, rfl⟩)
      · exact use r x
      · obtain ⟨c, i, h, h'⟩ := use r y
        exact ⟨c, i, h, h'.symm⟩

/-- The numbers below `N` name the elements, and `nx` follows the moves. -/
structure Chart (u : Fin 4 → A) (N : ℕ) (f : ℕ → A) (nx : ℕ → ℕ → ℕ) : Prop where
  card : Nat.card A = N
  zero : f 0 = 0
  surj : ∀ x, ∃ v < N, f v = x
  lt : ∀ d v, nx d v < N
  next : ∀ d < 8, ∀ v, f (nx d v) = f v + move u d

/-- Four walks that the kernel has checked, in the group itself. -/
theorem Chart.walks (C : Chart u N f nx) {W : Fin 4 → ℕ} (good : Good N nx W = true) :
    Walks u N (fun c => digit (W c)) fun c i => f (spot nx (W c) 0 i) := by
  obtain ⟨back, meet, cover⟩ := Good.spec good
  have dig : ∀ c i, digit (W c) i < 8 := fun c i => Nat.mod_lt _ (by omega)
  refine ⟨dig, fun _ => C.zero, fun c i => C.next _ (dig c i) _, fun c => ?_, fun c x => ?_,
    fun r x => ?_⟩
  · simp only [back c, C.zero]
  · obtain ⟨v, hv, rfl⟩ := C.surj x
    obtain ⟨i, hi, h⟩ := meet c v hv
    exact ⟨i, hi, congrArg f h⟩
  · obtain ⟨v, hv, rfl⟩ := C.surj x
    have hr := r.2
    obtain ⟨c, i, hi, h⟩ := cover (4 * v + r) (by omega)
    have hd := dig c i
    rw [used, edge_eq] at h
    refine ⟨c, i, hi, ?_⟩
    by_cases h4 : digit (W c) i < 4
    · rw [ite_eq_left h4] at h
      exact Or.inl ⟨by omega, congrArg f (by omega)⟩
    · rw [ite_eq_right h4] at h
      exact Or.inr ⟨by omega, congrArg f (by omega)⟩

/-- **Four walks that the kernel has checked** are four Hamilton cycles. -/
theorem Chart.isHamiltonDecomposableInto [Finite A] (C : Chart u N f nx) (hN : 3 ≤ N)
    (inj : Function.Injective u) (opp : ∀ i j, u i + u j ≠ 0) {W : Fin 4 → ℕ}
    (good : Good N nx W = true) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (Set.range u)) 4 :=
  (C.walks good).isHamiltonDecomposableInto C.card hN inj opp

end FourWalks
