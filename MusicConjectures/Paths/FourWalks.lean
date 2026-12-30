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

/-- The numbers below `N` name the elements, and `nx` follows the moves. -/
structure Chart (u : Fin 4 → A) (N : ℕ) (f : ℕ → A) (nx : ℕ → ℕ → ℕ) : Prop where
  card : Nat.card A = N
  zero : f 0 = 0
  surj : ∀ x, ∃ v < N, f v = x
  lt : ∀ d v, nx d v < N
  next : ∀ d < 8, ∀ v, f (nx d v) = f v + move u d

/-- **Four walks that the kernel has checked** are four Hamilton cycles. -/
theorem Chart.isHamiltonDecomposableInto [Finite A] (C : Chart u N f nx) (hN : 3 ≤ N)
    (inj : Function.Injective u) (opp : ∀ i j, u i + u j ≠ 0) {W : Fin 4 → ℕ}
    (good : Good N nx W = true) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (Set.range u)) 4 := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  have card : Fintype.card A = N := by rw [← Nat.card_eq_fintype_card, C.card]
  obtain ⟨back, meet, cover⟩ := Good.spec good
  have lt : ∀ c i, spot nx (W c) 0 i < N := fun c i => by
    cases i with
    | zero => exact (by omega : 0 < N)
    | succ i => exact C.lt _ _
  -- different numbers name different elements
  have finj : ∀ v < N, ∀ w < N, f v = f w → v = w := by
    have : Function.Bijective fun v : Fin N => f v := by
      refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun x => ?_, by simp [card]⟩
      obtain ⟨v, hv, h⟩ := C.surj x
      exact ⟨⟨v, hv⟩, h⟩
    exact fun v hv w hw h => congrArg Fin.val (@this.1 ⟨v, hv⟩ ⟨w, hw⟩ h)
  let P : Fin 4 → ℕ → A := fun c i => f (spot nx (W c) 0 i)
  have hP : ∀ c, Function.Bijective fun i : Fin N => P c i := fun c => by
    refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun x => ?_, by simp [card]⟩
    obtain ⟨v, hv, h⟩ := C.surj x
    obtain ⟨i, hi, h'⟩ := meet c v hv
    exact ⟨⟨i, hi⟩, by simp only [P]; rw [h', h]⟩
  have ex : ∀ c x, ∃ i < N, P c i = x := fun c x => by
    obtain ⟨i, h⟩ := (hP c).2 x; exact ⟨i, i.2, h⟩
  choose I hI hIx using ex
  have hi : ∀ c, ∀ i < N, I c (P c i) = i := fun c i h =>
    congrArg Fin.val (@(hP c).1 ⟨_, hI c (P c i)⟩ ⟨i, h⟩ (hIx c _))
  have dig : ∀ c i, digit (W c) i < 8 := fun c i => Nat.mod_lt _ (by omega)
  -- the tours, as tours modulo 0
  have cl : ∀ x y : A, cls (0 : A) x = cls 0 y ↔ x = y := fun x y => by
    rw [cls, cls, QuotientAddGroup.eq, AddSubgroup.zmultiples_zero_eq_bot, AddSubgroup.mem_bot,
      neg_add_eq_zero]
  let σ : Fin 4 → A ⧸ AddSubgroup.zmultiples (0 : A) → A := fun c X =>
    move u (digit (W c) (I c X.out))
  have hσ : ∀ c x, σ c (cls 0 x) = move u (digit (W c) (I c x)) := fun c x => by
    simp only [σ]
    rw [(cl _ _).1 (QuotientAddGroup.out_eq' (cls (0 : A) x))]
  have tour : ∀ c, ∃ p, Tour (0 : A) (addOrderOf (0 : A)) N p 0 ∧
      ∀ x w, (graph 0 p).Adj x w ↔ w = x + σ c (cls 0 x) ∨ x = w + σ c (cls 0 w) := fun c =>
    exists_tour_of_steps (P := P c) hN C.zero
      (fun i h => by rw [hσ, hi c i h]; exact C.next _ (dig c i) _)
      (by simp only [P, back c, C.zero, smul_zero])
      (fun x => by
        obtain ⟨i, h1, h2⟩ : ∃ i < N, P c i = x := ⟨_, hI c x, hIx c x⟩
        exact ⟨i, h1, by rw [h2]⟩)
      fun i h j h' e => by
        have := (cl _ _).1 e
        rw [← hi c i h, ← hi c j h', this]
  choose p T G using tour
  simp only [hσ] at G
  -- each edge of a tour has its number
  have num : ∀ d v w, d < 8 → v < N → w < N → f w = f v + move u d → ∃ (r : Fin 4) (e : ℕ),
      e < N ∧ edge d v w = 4 * e + r ∧
        (f v = f e ∧ f w = f e + u r ∨ f w = f e ∧ f v = f e + u r) := by
    intro d v w hd hv hw h
    have hr : (Fin.ofNat 4 d).1 = d % 4 := rfl
    by_cases h4 : d < 4
    · refine ⟨Fin.ofNat 4 d, v, hv, by rw [edge_eq, ite_eq_left h4, hr], Or.inl ⟨rfl, ?_⟩⟩
      rw [h, move, ite_eq_left h4]
    · refine ⟨Fin.ofNat 4 d, w, hw, by rw [edge_eq, ite_eq_right h4, hr], Or.inr ⟨rfl, ?_⟩⟩
      rw [h, move, ite_eq_right h4, neg_add_cancel_right]
  have adj : ∀ c x w, (graph 0 (p c)).Adj x w ↔ ∃ i < N, ∃ (r : Fin 4) (e : ℕ), e < N ∧
      used nx (W c) 0 i = 4 * e + r ∧ (x = f e ∧ w = f e + u r ∨ w = f e ∧ x = f e + u r) := by
    intro c x w
    have key : ∀ i, ∃ (r : Fin 4) (e : ℕ), e < N ∧ used nx (W c) 0 i = 4 * e + r ∧
        (P c i = f e ∧ P c (i + 1) = f e + u r ∨ P c (i + 1) = f e ∧ P c i = f e + u r) :=
      fun i => num _ _ _ (dig c i) (lt c i) (lt c (i + 1)) (C.next _ (dig c i) _)
    have st : ∀ x, ∃ i < N, P c i = x ∧ P c (i + 1) = x + move u (digit (W c) (I c x)) :=
      fun x => ⟨_, hI c x, hIx c x, by
        have := C.next (digit (W c) (I c x)) (dig _ _) (spot nx (W c) 0 (I c x))
        rw [show f (spot nx (W c) 0 (I c x)) = x from hIx c x] at this
        exact this⟩
    rw [G]
    constructor
    · rintro (h | h)
      · obtain ⟨i, h1, h2, h3⟩ := st x
        obtain ⟨r, e, e1, e2, e3⟩ := key i
        rw [h2, h3, ← h] at e3
        exact ⟨i, h1, r, e, e1, e2, e3⟩
      · obtain ⟨i, h1, h2, h3⟩ := st w
        obtain ⟨r, e, e1, e2, e3⟩ := key i
        rw [h2, h3, ← h] at e3
        exact ⟨i, h1, r, e, e1, e2, e3.symm⟩
    · rintro ⟨i, h1, r, e, e1, e2, e3⟩
      obtain ⟨r', e', e1', e2', e3'⟩ := key i
      have hr := r.2
      have hr' := r'.2
      obtain rfl : e = e' := by omega
      obtain rfl : r = r' := Fin.ext (by omega)
      have h3 : P c (i + 1) = P c i + move u (digit (W c) (I c (P c i))) := by
        rw [hi c i h1]; exact C.next _ (dig c i) _
      rcases e3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases e3' with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
        rw [← a2, ← a1]
      exacts [Or.inl h3, Or.inr h3, Or.inr h3, Or.inl h3]
  -- no edge is used twice
  have once : ∀ c c' : Fin 4, ∀ i < N, ∀ j < N, used nx (W c) 0 i = used nx (W c') 0 j →
      c = c' := by
    have ub : ∀ c i, used nx (W c) 0 i < 4 * N := fun c i => by
      have h1 := lt c i
      have h2 := lt c (i + 1)
      rw [used, edge_eq]; split_ifs <;> omega
    have : Function.Bijective fun q : Fin 4 × Fin N =>
        (⟨used nx (W q.1) 0 q.2, ub _ _⟩ : Fin (4 * N)) := by
      refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun j => ?_, by simp⟩
      obtain ⟨c, i, h1, h2⟩ := cover j j.2
      exact ⟨(c, ⟨i, h1⟩), Fin.ext h2⟩
    exact fun c c' i h j h' e => congrArg Prod.fst (@this.1 (c, ⟨i, h⟩) (c', ⟨j, h'⟩) (Fin.ext e))
  have o1 : addOrderOf (0 : A) = 1 := addOrderOf_zero
  have : Nonempty A := ⟨0⟩
  have GA : ∀ {x w}, (circulantGraph (Set.range u)).Adj x w ↔
      (∃ r, w = x + u r) ∨ ∃ r, x = w + u r := by
    intro x w
    simp only [circulantGraph, fromRel_adj, Set.mem_range]
    constructor
    · rintro ⟨-, ⟨r, h⟩ | ⟨r, h⟩⟩
      · exact Or.inr ⟨r, by rw [h]; abel⟩
      · exact Or.inl ⟨r, by rw [h]; abel⟩
    · have nz : ∀ r, u r ≠ 0 := fun r h => opp r r (by rw [h, add_zero])
      rintro (⟨r, rfl⟩ | ⟨r, rfl⟩)
      · exact ⟨fun h => nz r (left_eq_add.1 h), Or.inr ⟨r, by abel⟩⟩
      · exact ⟨fun h => nz r (add_eq_left.1 h), Or.inl ⟨r, by abel⟩⟩
  refine PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.2 ⟨fun c => graph 0 (p c),
    PaperLib.SimpleGraph.isHamiltonDecomposition_iff.2 ⟨fun c =>
      PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
        ⟨inferInstance, inferInstance, ⟨fun x w h => ?_, fun x => encard_graph (T c) hN x⟩,
          connected_graph (T c) hN (by rw [o1]; simp)⟩, fun c c' hc => ?_, ?_⟩⟩
  · obtain ⟨i, -, r, e, -, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (adj c x w).1 h
    exacts [GA.2 (Or.inl ⟨r, rfl⟩), GA.2 (Or.inr ⟨r, rfl⟩)]
  · change Disjoint (graph 0 (p c)) (graph 0 (p c'))
    rw [disjoint_left]
    intro x w h h'
    obtain ⟨i, h1, r, e, h2, h3, h4⟩ := (adj c x w).1 h
    obtain ⟨j, h1', r', e', h2', h3', h4'⟩ := (adj c' x w).1 h'
    have same : f e = f e' → f e + u r = f e' + u r' → False := fun a b => by
      have a' := finj _ h2 _ h2' a
      rw [a, add_right_inj] at b
      obtain rfl := inj b
      exact hc (once c c' i h1 j h1' (by rw [h3, h3', a']))
    have cross : f e = f e' + u r' → f e + u r = f e' → False := fun a b => by
      refine opp r' r ?_
      rwa [a, add_assoc, add_eq_left] at b
    rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h4' with ⟨a, b⟩ | ⟨a, b⟩
    exacts [same a b, cross b a, cross b a, same a b]
  · ext x w
    simp only [iSup_adj, adj]
    rw [GA]
    constructor
    · rintro ⟨c, i, -, r, e, -, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      exacts [Or.inl ⟨r, rfl⟩, Or.inr ⟨r, rfl⟩]
    · have go : ∀ x r, ∃ c, ∃ i < N, ∃ e < N, used nx (W c) 0 i = 4 * e + (r : Fin 4) ∧
          x = f e := fun x r => by
        obtain ⟨e, h1, rfl⟩ := C.surj x
        have := r.2
        obtain ⟨c, i, h2, h3⟩ := cover (4 * e + r) (by omega)
        exact ⟨c, i, h2, e, h1, h3, rfl⟩
      rintro (⟨r, rfl⟩ | ⟨r, rfl⟩)
      · obtain ⟨c, i, h1, e, h2, h3, rfl⟩ := go x r
        exact ⟨c, i, h1, r, e, h2, h3, Or.inl ⟨rfl, rfl⟩⟩
      · obtain ⟨c, i, h1, e, h2, h3, rfl⟩ := go w r
        exact ⟨c, i, h1, r, e, h2, h3, Or.inr ⟨rfl, rfl⟩⟩

end FourWalks
