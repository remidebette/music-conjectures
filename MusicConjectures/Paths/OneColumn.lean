module

public import MusicConjectures.Paths.DoubledColumns
public import MusicConjectures.Paths.JoinedSquares

/-!
# Two steps in one class modulo a third, and a fourth that reaches every class

Four steps `s`, `a`, `b` and `c`. Two elements are in one *class* if they differ by a multiple of
`s`. Here `b - c` is a multiple of `s`, and `a` reaches every class on its own. If there are `g q`
classes, they form one spiral: `q` columns of `g` classes, where `a` goes up a column and from the
top of one column to the bottom of the next. The steps `b` and `c` keep the row and go `T` columns
on. So the classes are `q` columns wide, but there is only one circle along `a`, while
`DoubledColumns.lean` needs three or more.

**`LiftedTours.isHamiltonDecomposableInto_of_one_column`**: if `s` has order 3 or more and enough
classes, `T` is prime to `q`, `g` is at least 2, `q` at least 8, `2 T` at most `q - 2`, and
`T` is at least 2, or 1 with `g` even, then the graph of the four steps splits into four Hamilton
cycles. Example: the steps 91, 122, 105 and 287 on 364 notes, with 91 as `s`: 13 columns of 7
classes, and `T = 3`.

The proof colours the edges along `a`, `b` and `c` with three colours, so that each class has two
edges of each colour, and each colour joins all classes. Take first the `g` circles of `b`, the `g`
circles of `c` and the long circle of `a`. A square with two edges along `b` and two along `a`,
between two rows, exchanges its edges between two colours. A stack of `g - 1` such squares, one
between each row and the next (`OneColumn.Sq`), joins the circles of `b` into one. A second stack,
`W` columns further, does the same for `c`. The long circle of `a` loses `2 (g - 1)` edges for each
stack and stays in one piece (`OneColumn.long_joined`). Then each colour lifts to a tour of the
group (`TwoNeighbours.lean`), and `s` gives the fourth one, as in `DoubledRows.lean`.

The two stacks were found by a computer search over small `g` and `q`. The exchange of edges
between two colours along a square is a standard way to join cycles; see J.-C. Bermond,
O. Favaron and M. Maheo, *Hamiltonian decomposition of Cayley graphs of degree 4*, J. Combin. Theory
Ser. B 46 (1989) 142–153.
-/

@[expose] public section

namespace OneColumn

/-! ### Places -/

variable {g q : ℕ} {T U W : ℤ}

/-- The square of the row `j` in the stack at `U`. -/
def Sq (g : ℕ) (T U : ℤ) (j : ℕ) (K : ZMod q) : Prop :=
  j + 1 < g ∧ K = U + (T : ZMod q) * ((j % 2 : ℕ) : ZMod q)

theorem Sq.eq_even {j : ℕ} {K : ZMod q} (h : Sq g T U j K) (e : j % 2 = 0) : K = U := by
  rw [h.2, e]; simp

theorem Sq.eq_odd {j : ℕ} {K : ZMod q} (h : Sq g T U j K) (e : j % 2 = 1) : K = U + T := by
  rw [h.2, e]; simp

theorem sq_even {j : ℕ} (h : j + 1 < g) (e : j % 2 = 0) : Sq g T U j (U : ZMod q) :=
  ⟨h, by rw [e]; simp⟩

theorem sq_odd {j : ℕ} (h : j + 1 < g) (e : j % 2 = 1) : Sq g T U j (U + T : ZMod q) :=
  ⟨h, by rw [e]; simp⟩

theorem ne_of_lt {x y : ℤ} (h : x ≠ y) (h1 : x - y < q) (h2 : y - x < q) :
    (x : ZMod q) ≠ (y : ZMod q) := fun e => by
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have := Int.eq_zero_of_abs_lt_dvd this (by rw [abs_lt]; omega)
  omega

/-! ### The circles of the rows, joined -/

/-- A row without one of its steps is still in one piece. -/
theorem row_joined [NeZero q] (cop : ∀ n : ℤ, (q : ℤ) ∣ n * T → (q : ℤ) ∣ n)
    {R : ZMod q → ZMod q → Prop} (eq : Equivalence R) (C : ZMod q)
    (on : ∀ K, K ≠ C → R K (K + T)) (K K' : ZMod q) : R K K' := by
  have go : ∀ n : ℕ, n < q → R (C + T) (C + T + n * (T : ZMod q)) := by
    intro n
    induction n with
    | zero => intro _; simpa using eq.refl _
    | succ n ih =>
      intro hn
      refine eq.trans (ih (by omega)) ?_
      have := on (C + T + n * T) fun h => by
        have h : (((n + 1 : ℤ) * T : ℤ) : ZMod q) = 0 := by push_cast; linear_combination h
        have := cop _ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
        have := Int.le_of_dvd (by omega) this
        omega
      convert this using 1; push_cast; ring
  have all : ∀ K, R (C + T) K := by
    -- the places met are all different, so all are met
    have inj : Function.Injective fun n : Fin q => C + T + ((n : ℕ) : ZMod q) * T := by
      intro n n' h
      have h : ((((n : ℕ) : ℤ) * T : ℤ) : ZMod q) = ((((n' : ℕ) : ℤ) * T : ℤ) : ZMod q) := by
        push_cast; exact add_left_cancel h
      have h := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h
      rw [← sub_mul] at h
      have := Int.eq_zero_of_abs_lt_dvd (cop _ h) (by rw [abs_lt]; omega)
      exact Fin.ext (by omega)
    have sur := (Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by simp [ZMod.card]⟩
    intro K
    obtain ⟨n, rfl⟩ := sur.2 K
    exact go n n.2
  exact eq.trans (eq.symm (all K)) (all K')

/-- **The rows are joined** by one square between each row and the next. -/
theorem rows_joined [NeZero q] (cop : ∀ n : ℤ, (q : ℤ) ∣ n * T → (q : ℤ) ∣ n)
    {R : ℕ × ZMod q → ℕ × ZMod q → Prop} (eq : Equivalence R)
    (along : ∀ j K, j < g → ¬ Sq g T U j K → (∀ i, j = i + 1 → ¬ Sq g T U i K) →
      R (j, K) (j, K + T))
    (link : ∀ j K, Sq g T U j K → R (j, K) (j + 1, K) ∧ R (j, K + T) (j + 1, K + T)) :
    ∀ j < g, ∀ K, R (0, 0) (j, K) := by
  have row : ∀ j, Equivalence fun K K' => R (j, K) (j, K') := fun j =>
    ⟨fun _ => eq.refl _, eq.symm, eq.trans⟩
  intro j
  induction j with
  | zero =>
    intro h K
    refine row_joined cop (row 0) ((U : ZMod q) + (T : ZMod q) * ((0 % 2 : ℕ) : ZMod q))
      (fun K hK => ?_) 0 K
    exact along 0 K h (fun h => hK h.2) (fun i hi => by omega)
  | succ j ih =>
    intro h K
    have ih := ih (by omega)
    have sq : Sq g T U j ((U : ZMod q) + (T : ZMod q) * ((j % 2 : ℕ) : ZMod q)) := ⟨h, rfl⟩
    refine eq.trans (eq.trans (ih _) (link _ _ sq).1) ?_
    refine row_joined cop (row (j + 1)) ((U : ZMod q) + (T : ZMod q) * (((j + 1) % 2 : ℕ) : ZMod q))
      (fun K hK => ?_) _ K
    by_cases k : Sq g T U j K
    · obtain ⟨l1, l2⟩ := link _ _ k
      exact eq.trans (eq.symm l1) (eq.trans (eq.trans (eq.symm (ih _)) (ih _)) l2)
    · exact along _ K h (fun h => hK h.2) fun i hi => by
        rw [Nat.succ_injective hi] at k; exact k

/-! ### The long circle, cut and joined -/

section long

variable {R : ℕ × ZMod q → ℕ × ZMod q → Prop} (eq : Equivalence R)
include eq

/-- What the squares of one stack at `U` join. The three columns of the stack are `U`, `U + T` and
`U + 2 T`. -/
theorem stack_joined (two : 2 ≤ g)
    (link : ∀ j K, Sq g T U j K → R (j, K) (j, K + T) ∧ R (j + 1, K) (j + 1, K + T))
    (up0 : ∀ j, j + 1 < g → j % 2 = 1 → R (j, (U : ZMod q)) (j + 1, (U : ZMod q)))
    (up2 : ∀ j, j + 1 < g → j % 2 = 0 →
      R (j, (U + T + T : ZMod q)) (j + 1, (U + T + T : ZMod q))) :
    R (0, (U : ZMod q)) (0, (U + T : ZMod q)) ∧
    (g % 2 = 0 → R (g - 1, (U : ZMod q)) (g - 1, (U + T : ZMod q)) ∧
      R (0, (U + T + T : ZMod q)) (g - 1, (U + T + T : ZMod q))) ∧
    (g % 2 = 1 → R (g - 1, (U : ZMod q)) (0, (U + T + T : ZMod q)) ∧
      R (g - 1, (U + T : ZMod q)) (g - 1, (U + T + T : ZMod q))) ∧
    ∀ j, 0 < j → j + 1 < g → R (0, (U + T + T : ZMod q)) (j, (U : ZMod q)) ∧
      R (0, (U + T + T : ZMod q)) (j, (U + T : ZMod q)) ∧
      R (0, (U + T + T : ZMod q)) (j, (U + T + T : ZMod q)) := by
  have l0 : ∀ j, j + 1 < g → j % 2 = 0 → R (j, (U : ZMod q)) (j, (U + T : ZMod q)) ∧
      R (j + 1, (U : ZMod q)) (j + 1, (U + T : ZMod q)) := fun j h e => link _ _ (sq_even h e)
  have l1 : ∀ j, j + 1 < g → j % 2 = 1 →
      R (j, (U + T : ZMod q)) (j, (U + T + T : ZMod q)) ∧
      R (j + 1, (U + T : ZMod q)) (j + 1, (U + T + T : ZMod q)) := fun j h e =>
    link _ _ (sq_odd h e)
  -- the third column, below the last row
  have mid : ∀ j, j + 1 < g → R (0, (U + T + T : ZMod q)) (j, (U + T + T : ZMod q)) := by
    intro j
    induction j with
    | zero => exact fun _ => eq.refl _
    | succ j ih =>
      intro h
      refine eq.trans (ih (by omega)) ?_
      rcases Nat.mod_two_eq_zero_or_one j with e | e
      · exact up2 j (by omega) e
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        refine eq.trans (eq.symm (l1 _ (by omega) e).1) ?_
        refine eq.trans (eq.symm (l0 i (by omega) (by omega)).2) ?_
        refine eq.trans (up0 _ (by omega) e) ?_
        exact eq.trans (l0 _ h (by omega)).1 (l1 _ (by omega) e).2
  refine ⟨(l0 0 (by omega) rfl).1, fun e => ?_, fun e => ?_, fun j h0 h => ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ i, g = i + 2 := ⟨g - 2, by omega⟩
    exact ⟨(l0 i (by omega) (by omega)).2,
      eq.trans (mid i (by omega)) (up2 i (by omega) (by omega))⟩
  · obtain ⟨i, rfl⟩ : ∃ i, g = i + 3 := ⟨g - 3, by omega⟩
    refine ⟨eq.symm (eq.trans (mid (i + 1) (by omega)) ?_), (l1 (i + 1) (by omega) (by omega)).2⟩
    refine eq.trans (eq.symm (l1 _ (by omega) (by omega)).1) ?_
    exact eq.trans (eq.symm (l0 i (by omega) (by omega)).2) (up0 _ (by omega) (by omega))
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have m := mid _ h
    rcases Nat.mod_two_eq_zero_or_one i with e | e
    · have m1 := eq.trans m (eq.symm (l1 _ h (by omega)).1)
      exact ⟨eq.trans m1 (eq.symm (l0 i (by omega) e).2), m1, m⟩
    · have m1 := eq.trans m (eq.symm (l1 i (by omega) e).2)
      exact ⟨eq.trans m1 (eq.symm (l0 _ h (by omega)).1), m1, m⟩

/-- The step `a` in the row `j` and the column `K` is not on a square of the stack at `U`. -/
def Off (g : ℕ) (T U : ℤ) (j : ℕ) (K : ZMod q) : Prop :=
  ¬ Sq g T U j K ∧ ¬ Sq g T U j (K - (T : ZMod q))

omit eq in
theorem off_of_ne {j : ℕ} {K : ZMod q} (h0 : K ≠ U) (h1 : K ≠ U + T) (h2 : K ≠ U + T + T) :
    Off g T U j K := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> rcases Nat.mod_two_eq_zero_or_one j with e | e
  · exact h0 (h.eq_even e)
  · exact h1 (h.eq_odd e)
  · exact h1 (sub_eq_iff_eq_add.1 (h.eq_even e))
  · exact h2 (sub_eq_iff_eq_add.1 (h.eq_odd e))

omit eq in
theorem off_first {j : ℕ} (e : j % 2 = 1) (t1 : (T : ZMod q) ≠ 0) (t2 : (T + T : ZMod q) ≠ 0) :
    Off g T U j (U : ZMod q) :=
  ⟨fun h => t1 (by linear_combination -(h.eq_odd e)),
    fun h => t2 (by linear_combination -(h.eq_odd e))⟩

omit eq in
theorem off_third {j : ℕ} (e : j % 2 = 0) (t1 : (T : ZMod q) ≠ 0) (t2 : (T + T : ZMod q) ≠ 0) :
    Off g T U j (U + T + T : ZMod q) :=
  ⟨fun h => t2 (by linear_combination h.eq_even e), fun h => t1 (by linear_combination h.eq_even e)⟩

/-- **The long circle stays in one piece.** It goes along each column and on to the next one. The
squares of two stacks, at 0 and at `W`, cut it and join it again. -/
theorem long_joined [NeZero q] (two : 2 ≤ g) (T0 : 0 < T) (T2 : 2 * T < q)
    (W0 : (W : ZMod q) ≠ 0) (W1 : (W : ZMod q) ≠ T) (W2 : (W + T : ZMod q) ≠ 0)
    (W3 : (W : ZMod q) ≠ T + T) (W4 : (W + T + T : ZMod q) ≠ 0)
    (place : g % 2 = 0 ∧ T < W ∧ W + T < q ∨ g % 2 = 1 ∧ W = 1 ∧ 2 ≤ T ∧ 2 * T + 2 ≤ q)
    (up : ∀ j K, j + 1 < g → Off g T 0 j K → Off g T W j K → R (j, K) (j + 1, K))
    (wrap : ∀ K, R (g - 1, K) (0, K + 1))
    (link : ∀ U, U = 0 ∨ U = W → ∀ j K, Sq g T U j K →
      R (j, K) (j, K + T) ∧ R (j + 1, K) (j + 1, K + T)) :
    ∀ j < g, ∀ K, R (0, 0) (j, K) := by
  have t1 : (T : ZMod q) ≠ 0 := by simpa using ne_of_lt (q := q) T0.ne' (by omega) (by omega)
  have t2 : (T + T : ZMod q) ≠ 0 := by
    simpa using ne_of_lt (q := q) (x := T + T) (y := 0) (by omega) (by omega) (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := stack_joined eq (U := 0) two (link 0 (Or.inl rfl))
    (fun j h e => up j _ h (off_first e t1 t2) (off_of_ne
      (fun h => W0 (by linear_combination (exp := 1) -h + Int.cast_zero (R := ZMod q)))
      (fun h => W2 (by linear_combination (exp := 1) -h + Int.cast_zero (R := ZMod q)))
      (fun h => W4 (by linear_combination (exp := 1) -h + Int.cast_zero (R := ZMod q)))))
    (fun j h e => up j _ h (off_third e t1 t2) (off_of_ne
      (fun h => W3 (by linear_combination (exp := 1) -h + Int.cast_zero (R := ZMod q)))
      (fun h => W1 (by linear_combination (exp := 1) -h + Int.cast_zero (R := ZMod q)))
      (fun h => W0 (by linear_combination (exp := 1) -h + Int.cast_zero (R := ZMod q)))))
  obtain ⟨b1, b2, b3, b4⟩ := stack_joined eq (U := W) two (link W (Or.inr rfl))
    (fun j h e => up j _ h (off_of_ne (by simpa using W0)
      (fun h => W1 (by rw [h]; simp)) (fun h => W3 (by rw [h]; simp))) (off_first e t1 t2))
    (fun j h e => up j _ h (off_of_ne (by simpa using W4)
      (fun h => W2 (by simpa using h)) (fun h => W0 (by simpa using h))) (off_third e t1 t2))
  simp only [Int.cast_zero, zero_add] at a1 a2 a3 a4
  -- the way from the end of a column to that of the next one
  let N : ℤ → ℕ × ZMod q := fun k => (g - 1, (k : ZMod q))
  have down : ∀ k : ℤ, R (N (k - 1)) (0, (k : ZMod q)) := fun k => by
    have := wrap ((k - 1 : ℤ) : ZMod q)
    push_cast at this
    rw [sub_add_cancel] at this
    simpa [N] using this
  have clear : ∀ K : ZMod q, K ≠ 0 → K ≠ T → K ≠ T + T → K ≠ W → K ≠ W + T → K ≠ W + T + T →
      ∀ j < g, R (0, K) (j, K) := by
    intro K h0 h1 h2 h3 h4 h5 j
    induction j with
    | zero => exact fun _ => eq.refl _
    | succ j ih =>
      intro h
      exact eq.trans (ih (by omega)) (up j K h (off_of_ne (by simpa) (by simpa) (by simpa))
        (off_of_ne h3 h4 h5))
  have run : ∀ m n : ℤ, m ≤ n → (∀ k, m < k → k ≤ n → R (N (k - 1)) (N k)) → R (N m) (N n) := by
    intro m n h
    induction n, h using Int.leInduction with
    | base => exact fun _ => eq.refl _
    | succ n hn ih =>
      intro hk
      have := hk (n + 1) (by omega) le_rfl
      rw [add_sub_cancel_right] at this
      exact eq.trans (ih fun k h1 h2 => hk k h1 (by omega)) this
  have far : ∀ x y : ℤ, x ≠ y → x - y < q → y - x < q → (x : ZMod q) ≠ y := fun x y h h1 h2 =>
    ne_of_lt h h1 h2
  have all : ∀ k : ℤ, 0 ≤ k → k < q → R (N 0) (N k) := by
    rcases place with ⟨e, p1, p2⟩ | ⟨e, rfl, p1, p2⟩
    · have pass : ∀ k : ℤ, 0 < k → k < q → k ≠ T → k ≠ W → k ≠ W + T → R (N (k - 1)) (N k) := by
        intro k k0 kq kT kW kW'
        refine eq.trans (down k) ?_
        by_cases h1 : (k : ZMod q) = T + T
        · rw [h1]; simp only [N]; rw [h1]; exact (a2 e).2
        by_cases h2 : (k : ZMod q) = W + T + T
        · rw [h2]; simp only [N]; rw [h2]; exact (b2 e).2
        refine clear _ ?_ (far _ _ kT (by omega) (by omega)) h1 (far _ _ kW (by omega) (by omega))
          ?_ h2 _ (by omega)
        · simpa using far k 0 (by omega) (by omega) (by omega)
        · simpa using far k (W + T) kW' (by omega) (by omega)
      have ps : ∀ m n : ℤ, m ≤ n → 0 ≤ m → n < q →
          (∀ k, m < k → k ≤ n → k ≠ T ∧ k ≠ W ∧ k ≠ W + T) → R (N m) (N n) :=
        fun m n h h0 h1 h2 => run m n h fun k k1 k2 =>
        pass k (by omega) (by omega) (h2 k k1 k2).1 (h2 k k1 k2).2.1 (h2 k k1 k2).2.2
      have c1 : R (N 0) (N T) := by simpa [N] using (a2 e).1
      have c2 : R (N (W - 1)) (N (W + T - 1)) := by
        refine eq.trans (down W) (eq.trans b1 (eq.symm ?_))
        simpa using down (W + T)
      have c3 : R (N W) (N (W + T)) := by simpa [N] using (b2 e).1
      have c4 := eq.trans c1 (eq.trans (ps T (W - 1) (by omega) (by omega) (by omega)
        fun k _ _ => by omega) c2)
      have c5 := eq.trans c4 (eq.symm (ps W (W + T - 1) (by omega) (by omega) (by omega)
        fun k _ _ => by omega))
      intro k h0 h
      by_cases k1 : k < T
      · exact ps 0 k h0 le_rfl h fun k _ _ => by omega
      by_cases k2 : k < W
      · exact eq.trans c1 (ps T k (by omega) (by omega) h fun k _ _ => by omega)
      by_cases k3 : k < W + T
      · exact eq.trans c5 (ps W k (by omega) (by omega) h fun k _ _ => by omega)
      · exact eq.trans (eq.trans c5 c3) (ps (W + T) k (by omega) (by omega) h
          fun k _ _ => by omega)
    · have pass : ∀ k : ℤ, 0 < k → k < q → k ≠ 1 → k ≠ T → k ≠ T + 1 → k ≠ 2 * T → k ≠ 2 * T + 1 →
          R (N (k - 1)) (N k) := by
        intro k k0 kq h1 h2 h3 h4 h5
        refine eq.trans (down k) (clear _ ?_ (far _ _ h2 (by omega) (by omega)) ?_
          (far _ _ h1 (by omega) (by omega)) ?_ ?_ _ (by omega))
        · simpa using far k 0 (by omega) (by omega) (by omega)
        · simpa [two_mul] using far k (2 * T) h4 (by omega) (by omega)
        · simpa [add_comm] using far k (T + 1) h3 (by omega) (by omega)
        · have := far k (2 * T + 1) h5 (by omega) (by omega)
          intro h; apply this; rw [h]; push_cast; ring
      have ps : ∀ m n : ℤ, m ≤ n → 1 ≤ m → n < q →
          (∀ k, m < k → k ≤ n → k ≠ T ∧ k ≠ T + 1 ∧ k ≠ 2 * T ∧ k ≠ 2 * T + 1) →
          R (N m) (N n) := fun m n h h0 h1 h2 => run m n h fun k k1 k2 => by
        obtain ⟨h3, h4, h5, h6⟩ := h2 k k1 k2
        exact pass k (by omega) (by omega) (by omega) h3 h4 h5 h6
      have d2 := down (2 * T)
      -- the squares at 0
      have c2 : R (N 0) (N (2 * T - 1)) := by
        refine eq.trans (by simpa [N] using (a3 e).1) (eq.symm (by simpa [two_mul] using d2))
      have c3 : R (N T) (N (2 * T)) := by simpa [N, two_mul] using (a3 e).2
      -- the squares at 1
      have c4 : R (N 0) (N T) := by
        refine eq.trans (by simpa using down 1) (eq.trans (by simpa using b1) (eq.symm ?_))
        simpa [add_comm] using down (T + 1)
      have c5 : R (N 1) (N (2 * T)) := by
        refine eq.trans (by simpa [N] using (b3 e).1) (eq.symm ?_)
        have := down (2 * T + 1)
        rw [add_sub_cancel_right] at this
        convert this using 3; push_cast; ring
      have c6 : R (N (T + 1)) (N (2 * T + 1)) := by
        have := (b3 e).2
        simp only [N]
        convert this using 3 <;> push_cast <;> ring
      have e1 : R (N 0) (N 1) := eq.trans (eq.trans c4 c3) (eq.symm c5)
      have e2 : R (N 0) (N (T + 1)) := eq.trans c2 (eq.symm (ps (T + 1) (2 * T - 1) (by omega)
        (by omega) (by omega) fun k _ _ => by omega))
      intro k h0 h
      by_cases k0 : k = 0
      · rw [k0]; exact eq.refl _
      by_cases k1 : k < T
      · exact eq.trans e1 (ps 1 k (by omega) le_rfl h fun k _ _ => by omega)
      by_cases k2 : k = T
      · rw [k2]; exact c4
      by_cases k3 : k < 2 * T
      · exact eq.trans e2 (ps (T + 1) k (by omega) (by omega) h fun k _ _ => by omega)
      by_cases k4 : k = 2 * T
      · rw [k4]; exact eq.trans c4 c3
      · exact eq.trans (eq.trans e2 c6) (ps (2 * T + 1) k (by omega) (by omega) h
          fun k _ _ => by omega)
  -- all places
  have all : ∀ K, R (N 0) (g - 1, K) := fun K => by
    have := all (K.val : ℤ) (by omega) (by exact_mod_cast ZMod.val_lt K)
    simpa [N] using this
  have base : ∀ K, R (N 0) (0, K) := fun K => by
    have := wrap (K - 1)
    rw [sub_add_cancel] at this
    exact eq.trans (all _) this
  have every : ∀ j < g, ∀ K, R (N 0) (j, K) := by
    intro j h K
    by_cases j0 : j = 0
    · rw [j0]; exact base K
    by_cases j1 : j + 1 = g
    · rw [show j = g - 1 by omega]; exact all K
    obtain ⟨m1, m2, m3⟩ := a4 j (by omega) (by omega)
    obtain ⟨n1, n2, n3⟩ := b4 j (by omega) (by omega)
    by_cases h0 : K = 0
    · rw [h0]; exact eq.trans (base _) m1
    by_cases h1 : K = T
    · rw [h1]; exact eq.trans (base _) m2
    by_cases h2 : K = T + T
    · rw [h2]; exact eq.trans (base _) m3
    by_cases h3 : K = W
    · rw [h3]; exact eq.trans (base _) n1
    by_cases h4 : K = W + T
    · rw [h4]; exact eq.trans (base _) n2
    by_cases h5 : K = W + T + T
    · rw [h5]; exact eq.trans (base _) n3
    exact eq.trans (base _) (clear K h0 h1 h2 h3 h4 h5 j h)
  exact fun j h K => eq.trans (eq.symm (base 0)) (every j h K)

end long

end OneColumn

namespace OneColumn
open LiftedTours

variable {A : Type*} [AddCommGroup A] {s a b c : A} {g q : ℕ} {T U W : ℤ}

/-- **The group as columns on one circle**: `a` goes up a column of `g` places, then to the next of
the `q` columns; `b` and `c` go `T` columns on, in the same row. -/
structure Spiral (s a b c : A) (g q : ℕ) (T : ℤ) (row : A → ℕ) (col : A → ZMod q) : Prop where
  row_lt : ∀ x, row x < g
  row_s : ∀ x, row (x + s) = row x
  col_s : ∀ x, col (x + s) = col x
  up : ∀ x, row x + 1 < g → row (x + a) = row x + 1 ∧ col (x + a) = col x
  wrap : ∀ x, row x + 1 = g → row (x + a) = 0 ∧ col (x + a) = col x + 1
  row_b : ∀ x, row (x + b) = row x
  col_b : ∀ x, col (x + b) = col x + T
  row_c : ∀ x, row (x + c) = row x
  col_c : ∀ x, col (x + c) = col x + T
  sep : ∀ x y, row x = row y → col x = col y → cls s x = cls s y
  place : ∀ j < g, ∀ K, ∃ x, row x = j ∧ col x = K

/-- The columns from the steps: `a` alone generates the quotient by `s`, with `g q` classes, and `b`
and `c` are `g T` times `a` up to multiples of `s`. -/
theorem exists_spiral [Finite A] (g0 : 0 < g) [NeZero q] (gen : AddSubgroup.closure {s, a} = ⊤)
    (index : (AddSubgroup.zmultiples s).index = g * q)
    (hb : b - (g * T) • a ∈ AddSubgroup.zmultiples s)
    (hc : c - (g * T) • a ∈ AddSubgroup.zmultiples s) :
    ∃ (row : A → ℕ) (col : A → ZMod q), Spiral s a b c g q T row col := by
  have ord : ∀ n : ℤ, n • a ∈ AddSubgroup.zmultiples s ↔ ((g * q : ℕ) : ℤ) ∣ n := fun n => by
    rw [EightSteps.zsmul_mem_zmultiples_iff, addOrderOf_cls (zmultiples_cls_eq_top gen), index]
  have ex : ∀ x, ∃ n : ℤ, x - n • a ∈ AddSubgroup.zmultiples s := fun x => by
    obtain ⟨l, n, h⟩ := AddSubgroup.mem_closure_pair.1 (gen ▸ AddSubgroup.mem_top x :
      x ∈ AddSubgroup.closure {s, a})
    exact ⟨n, l, by simp only; rw [← h]; abel⟩
  choose n hn using ex
  have g0' : (0 : ℤ) < g := by exact_mod_cast g0
  have rd : ∀ {x} (k : ℤ), x - k • a ∈ AddSubgroup.zmultiples s →
      ((n x) % g).toNat = (k % g).toNat ∧ ((n x / g : ℤ) : ZMod q) = ((k / g : ℤ) : ZMod q) := by
    intro x k hk
    have h : (k - n x) • a ∈ AddSubgroup.zmultiples s := by
      convert sub_mem (hn x) hk using 1; rw [sub_smul]; abel
    obtain ⟨m, hm⟩ := (ord _).1 h
    have e : k = n x + g * (q * m) := by push_cast at hm; linear_combination hm
    rw [e, Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ g0'.ne']
    exact ⟨rfl, by push_cast; simp⟩
  have shift : ∀ {t : A} {k : ℤ}, t - k • a ∈ AddSubgroup.zmultiples s → ∀ x,
      x + t - (n x + k) • a ∈ AddSubgroup.zmultiples s := fun {t k} h x => by
    convert add_mem (hn x) h using 1; rw [add_smul]; abel
  have one : a - (1 : ℤ) • a ∈ AddSubgroup.zmultiples s := by simp
  have step : ∀ {t : A}, t - (g * T) • a ∈ AddSubgroup.zmultiples s → ∀ x,
      ((n (x + t)) % g).toNat = ((n x) % g).toNat ∧
        ((n (x + t) / g : ℤ) : ZMod q) = ((n x / g : ℤ) : ZMod q) + T := fun {t} ht x => by
    obtain ⟨h1, h2⟩ := rd _ (shift ht x)
    rw [h1, h2, Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ g0'.ne']
    exact ⟨rfl, by push_cast; rfl⟩
  have hs : ∀ x, x + s - (n x) • a ∈ AddSubgroup.zmultiples s := fun x => by
    convert add_mem (hn x) (AddSubgroup.mem_zmultiples s) using 1; abel
  refine ⟨fun x => ((n x) % g).toNat, fun x => ((n x / g : ℤ) : ZMod q), fun x => ?_,
    fun x => (rd _ (hs x)).1, fun x => (rd _ (hs x)).2, fun x h => ?_, fun x h => ?_,
    fun x => (step hb x).1, fun x => (step hb x).2, fun x => (step hc x).1, fun x => (step hc x).2,
    fun x y h1 h2 => ?_, fun j hj K => ?_⟩
  · have := Int.emod_nonneg (n x) g0'.ne'
    have := Int.emod_lt_of_pos (n x) g0'
    omega
  · obtain ⟨h1, h2⟩ := rd _ (shift one x)
    have := Int.emod_nonneg (n x) g0'.ne'
    have e := Int.emod_add_mul_ediv (n x) g
    have e1 : n x + 1 = (n x % g + 1) + g * (n x / g) := by omega
    rw [h1, h2, e1, Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ g0'.ne',
      Int.emod_eq_of_lt (by omega) (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    exact ⟨by omega, by simp⟩
  · obtain ⟨h1, h2⟩ := rd _ (shift one x)
    have := Int.emod_nonneg (n x) g0'.ne'
    have e := Int.emod_add_mul_ediv (n x) g
    have e1 : n x + 1 = g * (n x / g + 1) := by rw [mul_add]; omega
    rw [h1, h2, e1, Int.mul_emod_right, Int.mul_ediv_cancel_left _ g0'.ne']
    exact ⟨rfl, by push_cast; rfl⟩
  · have := Int.emod_nonneg (n x) g0'.ne'
    have := Int.emod_nonneg (n y) g0'.ne'
    have h1 : n x % g = n y % g := by omega
    obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h2
    have e1 := Int.emod_add_mul_ediv (n x) g
    have e2 := Int.emod_add_mul_ediv (n y) g
    have h3 : (n y - n x) • a ∈ AddSubgroup.zmultiples s := (ord _).2 ⟨m, by
      push_cast; linear_combination -e2 + e1 + g * hm - h1⟩
    have h4 := sub_mem (sub_mem (hn y) (hn x)) (neg_mem h3)
    have h5 : y - x ∈ AddSubgroup.zmultiples s := by
      convert h4 using 1; rw [sub_smul]; abel
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 h5
    exact cls_eq.2 ⟨z, by rw [hz]; abel⟩
  · obtain ⟨h1, h2⟩ := rd (x := ((j : ℤ) + g * K.val) • a) _ (by rw [sub_self]; exact zero_mem _)
    refine ⟨((j : ℤ) + g * K.val) • a, ?_, ?_⟩
    · rw [h1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; simp
    · rw [h2, Int.add_mul_ediv_left _ _ g0'.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega)]
      simp

namespace Spiral

variable {row : A → ℕ} {col : A → ZMod q} (S : Spiral s a b c g q T row col)

/-- `x` is the first corner of a square of the stack at `U`. -/
def _root_.OneColumn.Corner (g : ℕ) (T : ℤ) (row : A → ℕ) (col : A → ZMod q) (U : ℤ) (x : A) :
    Prop := Sq g T U (row x) (col x)

include S

theorem sub_b (x : A) : row (x - b) = row x ∧ col (x - b) = col x - T := by
  have h1 := S.row_b (x - b)
  have h2 := S.col_b (x - b)
  rw [sub_add_cancel] at h1 h2
  exact ⟨h1.symm, by rw [h2]; ring⟩

theorem sub_c (x : A) : row (x - c) = row x ∧ col (x - c) = col x - T := by
  have h1 := S.row_c (x - c)
  have h2 := S.col_c (x - c)
  rw [sub_add_cancel] at h1 h2
  exact ⟨h1.symm, by rw [h2]; ring⟩

theorem sub_a (x : A) : row (x - a) + 1 < g ∧ row x = row (x - a) + 1 ∧ col (x - a) = col x ∨
    row (x - a) + 1 = g ∧ row x = 0 := by
  have h := S.row_lt (x - a)
  rcases Nat.lt_or_ge (row (x - a) + 1) g with h1 | h1
  · have := S.up _ h1
    rw [sub_add_cancel] at this
    exact Or.inl ⟨h1, this.1, this.2.symm⟩
  · have h1 : row (x - a) + 1 = g := by omega
    have := S.wrap _ h1
    rw [sub_add_cancel] at this
    exact Or.inr ⟨h1, this.1⟩

theorem corner_sub_c (x : A) :
    Corner g T row col U (x - c) ↔ Corner g T row col U (x - b) := by
  simp only [Corner, S.sub_b, S.sub_c]

theorem corner_sub_c_a (x : A) :
    Corner g T row col U (x - c - a) ↔ Corner g T row col U (x - b - a) := by
  have h : ∀ x, x - a - c = x - c - a := fun x => by abel
  have h' : ∀ x, x - a - b = x - b - a := fun x => by abel
  rw [← h, ← h', S.corner_sub_c]

/-- No square of the stack at `U'` is one step `a` before one of the stack at `U`. -/
theorem corner_a {U' : ℤ} (h1 : (U : ZMod q) ≠ U' + T) (h2 : (U + T : ZMod q) ≠ U') {x : A}
    (h : Corner g T row col U x) : ¬ Corner g T row col U' (x - a) := fun h' => by
  rcases S.sub_a x with ⟨-, e, k⟩ | ⟨e, -⟩
  · unfold Corner at h h'
    rw [k] at h'
    rcases Nat.mod_two_eq_zero_or_one (row x) with m | m
    · exact h1 (by rw [← h.eq_even m, ← h'.eq_odd (by omega)])
    · exact h2 (by rw [← h.eq_odd m, ← h'.eq_even (by omega)])
  · have := h'.1; omega

theorem corner_b {U' : ℤ} (h1 : (U : ZMod q) ≠ U' + T) {x : A}
    (h : Corner g T row col U x) : ¬ Corner g T row col U' (x - b) := fun h' => by
  unfold Corner at h h'
  rw [(S.sub_b x).1, (S.sub_b x).2] at h'
  exact h1 (by linear_combination h'.2 - h.2)

omit [AddCommGroup A] S in
theorem corner_ne {U' : ℤ} (h1 : (U : ZMod q) ≠ U') {x : A}
    (h : Corner g T row col U x) : ¬ Corner g T row col U' x := fun h' =>
  h1 (by linear_combination h'.2 - h.2)

/-- **The first way, and the second.** The circles of the step `t`, which is `b` or `c`, joined by
the squares of the stack at `U`. -/
theorem circles_one [NeZero q] (cop : ∀ n : ℤ, (q : ℤ) ∣ n * T → (q : ℤ) ∣ n) {t : A}
    (ht : ∀ x, row (x + t) = row x ∧ col (x + t) = col x + T) {E : A → A → Prop}
    (eq : Equivalence E) (hE : ∀ x y, cls s x = cls s y → E x y)
    (on : ∀ x, ¬ Corner g T row col U x → ¬ Corner g T row col U (x - a) → E x (x + t))
    (link : ∀ x, Corner g T row col U x ∨ Corner g T row col U (x - b) → E x (x + a)) :
    ∀ x y, E x y := by
  obtain ⟨R, eqR, place, hR⟩ := exists_points S.row_lt S.sep S.place eq hE
  have all := rows_joined (g := g) (U := U) cop eqR (fun j K hj h1 h2 => ?_) fun j K h => ?_
  · intro x y
    rw [hR]
    exact eqR.trans (eqR.symm (all _ (S.row_lt x) _)) (all _ (S.row_lt y) _)
  · obtain ⟨x, rfl, rfl⟩ := place j hj K
    have := (hR _ _).1 (on x h1 fun h' => by
      rcases S.sub_a x with ⟨-, e, k⟩ | ⟨e, -⟩
      · unfold Corner at h'
        rw [k] at h'
        exact h2 _ e h'
      · have := h'.1; omega)
    rwa [(ht x).1, (ht x).2] at this
  · obtain ⟨x, rfl, rfl⟩ := place j (by have := h.1; omega) K
    have h1 := (hR _ _).1 (link x (Or.inl h))
    have h2 := (hR _ _).1 (link (x + b) (Or.inr (by rwa [add_sub_cancel_right])))
    have r := S.row_b x
    rw [(S.up x h.1).1, (S.up x h.1).2] at h1
    rw [(S.up _ (by rw [r]; exact h.1)).1, (S.up _ (by rw [r]; exact h.1)).2, r, S.col_b] at h2
    exact ⟨h1, h2⟩

/-- **The third way**: the long circle of the step `a`, cut and joined again by the squares of the
stacks at 0 and at `W`. -/
theorem long_one [NeZero q] (two : 2 ≤ g) (T0 : 0 < T) (T2 : 2 * T < q)
    (W0 : (W : ZMod q) ≠ 0) (W1 : (W : ZMod q) ≠ T) (W2 : (W + T : ZMod q) ≠ 0)
    (W3 : (W : ZMod q) ≠ T + T) (W4 : (W + T + T : ZMod q) ≠ 0)
    (place : g % 2 = 0 ∧ T < W ∧ W + T < q ∨ g % 2 = 1 ∧ W = 1 ∧ 2 ≤ T ∧ 2 * T + 2 ≤ q)
    {E : A → A → Prop} (eq : Equivalence E) (hE : ∀ x y, cls s x = cls s y → E x y)
    (up : ∀ x, ¬ Corner g T row col 0 x → ¬ Corner g T row col 0 (x - b) →
      ¬ Corner g T row col W x → ¬ Corner g T row col W (x - b) → E x (x + a))
    (link0 : ∀ x, Corner g T row col 0 x ∨ Corner g T row col 0 (x - a) → E x (x + b))
    (linkW : ∀ x, Corner g T row col W x ∨ Corner g T row col W (x - a) → E x (x + c)) :
    ∀ x y, E x y := by
  obtain ⟨R, eqR, pl, hR⟩ := exists_points S.row_lt S.sep S.place eq hE
  have cb : ∀ {U : ℤ} x, Corner g T row col U (x - b) ↔
      Sq g T U (row x) (col x - (T : ZMod q)) := fun x => by
    rw [Corner, (S.sub_b x).1, (S.sub_b x).2]
  have link : ∀ {U : ℤ} {t : A}, (∀ x, row (x + t) = row x ∧ col (x + t) = col x + T) →
      (∀ x, Corner g T row col U x ∨ Corner g T row col U (x - a) → E x (x + t)) →
      ∀ j K, Sq g T U j K → R (j, K) (j, K + T) ∧ R (j + 1, K) (j + 1, K + T) := by
    intro U t ht h j K hj
    obtain ⟨x, rfl, rfl⟩ := pl j (by have := hj.1; omega) K
    have h1 := (hR _ _).1 (h x (Or.inl hj))
    have h2 := (hR _ _).1 (h (x + a) (Or.inr (by rwa [add_sub_cancel_right])))
    rw [(ht _).1, (ht _).2] at h1 h2
    rw [(S.up x hj.1).1, (S.up x hj.1).2] at h2
    exact ⟨h1, h2⟩
  have all := long_joined eqR (g := g) (W := W) two T0 T2 W0 W1 W2 W3 W4 place
    (fun j K hj h1 h2 => ?_) (fun K => ?_) fun U hU => ?_
  · intro x y
    rw [hR]
    exact eqR.trans (eqR.symm (all _ (S.row_lt x) _)) (all _ (S.row_lt y) _)
  · obtain ⟨x, rfl, rfl⟩ := pl j (by omega) K
    have := (hR _ _).1 (up x h1.1 (by rw [cb]; exact h1.2) h2.1 (by rw [cb]; exact h2.2))
    rwa [(S.up x hj).1, (S.up x hj).2] at this
  · obtain ⟨x, hx, rfl⟩ := pl (g - 1) (by omega) K
    have no : ∀ {U : ℤ} {K : ZMod q}, ¬ Sq g T U (row x) K := fun h => by have := h.1; omega
    have := (hR _ _).1 (up x no (by rw [cb]; exact no) no (by rw [cb]; exact no))
    rwa [(S.wrap x (by omega)).1, (S.wrap x (by omega)).2, hx] at this
  · rcases hU with rfl | rfl
    · exact link (fun x => ⟨S.row_b x, S.col_b x⟩) link0
    · exact link (fun x => ⟨S.row_c x, S.col_c x⟩) linkW

end Spiral

namespace Spiral

variable {row : A → ℕ} {col : A → ZMod q} (S : Spiral s a b c g q T row col)
include S

open Classical in
/-- **Four cycles from a spiral**, with two stacks of squares, at 0 and at `W`. -/
theorem isHamiltonDecomposableInto [Finite A] [NeZero q] (three : 3 ≤ addOrderOf s)
    (index : LiftedTours.EnoughClasses (addOrderOf s) (AddSubgroup.zmultiples s).index)
    (a2 : a + a ∉ AddSubgroup.zmultiples s)
    (b2 : b + b ∉ AddSubgroup.zmultiples s) (ab : a - b ∉ AddSubgroup.zmultiples s)
    (ab' : a + b ∉ AddSubgroup.zmultiples s) (bc : b - c ∈ AddSubgroup.zmultiples s) (ne : b ≠ c)
    (cop : ∀ n : ℤ, (q : ℤ) ∣ n * T → (q : ℤ) ∣ n) (two : 2 ≤ g) (T0 : 0 < T) (T2 : 2 * T < q)
    (W0 : (W : ZMod q) ≠ 0) (W1 : (W : ZMod q) ≠ T) (W2 : (W + T : ZMod q) ≠ 0)
    (W3 : (W : ZMod q) ≠ T + T) (W4 : (W + T + T : ZMod q) ≠ 0)
    (place : g % 2 = 0 ∧ T < W ∧ W + T < q ∨ g % 2 = 1 ∧ W = 1 ∧ 2 ≤ T ∧ 2 * T + 2 ≤ q) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (SimpleGraph.circulantGraph {s, a, b, c}) 4 := by
  have t1 : (T : ZMod q) ≠ 0 := by simpa using ne_of_lt (q := q) T0.ne' (by omega) (by omega)
  have Pcls : ∀ U x y, cls s x = cls s y → (Corner g T row col U x ↔ Corner g T row col U y) :=
    fun U x y h => by rw [Corner, Corner, eq_of_cls_eq S.row_s h, eq_of_cls_eq S.col_s h]
  have pb : ∀ U x, Corner g T row col U x → ¬ Corner g T row col U (x - b) := fun U x =>
    S.corner_b (by simpa using t1)
  have pa : ∀ U x, Corner g T row col U x → ¬ Corner g T row col U (x - a) := fun U x =>
    S.corner_a (by simpa using t1) (by simpa using t1)
  exact isHamiltonDecomposableInto_of_joined_squares three index a2 b2 ab ab' bc ne (Pcls 0)
    (Pcls W) (pb 0) (pa 0) (pb W) (pa W) (fun _ => corner_ne (by simpa using W0.symm))
    (fun _ => S.corner_b (by simpa using W2.symm))
    (fun _ => S.corner_b (by simpa using W1))
    (fun _ => S.corner_a (by simpa using W2.symm) (by simpa using W1.symm))
    (fun _ => S.corner_a (by simpa using W1) (by simpa using W2))
    (fun _ eq hE => S.circles_one (U := 0) cop (fun x => ⟨S.row_b x, S.col_b x⟩) eq hE)
    (fun _ eq hE => S.circles_one (U := W) cop (fun x => ⟨S.row_c x, S.col_c x⟩) eq hE)
    fun _ eq hE => S.long_one two T0 T2 W0 W1 W2 W3 W4 place eq hE

end Spiral

end OneColumn

namespace LiftedTours

/-- With one column, `2 a`, `2 b`, `a - b` and `a + b` are no multiples of `s`. -/
theorem one_column_steps {A : Type*} [AddCommGroup A] [Finite A] {s a b : A} {g q T : ℕ}
    (gen : AddSubgroup.closure {s, a} = ⊤) (classes : (AddSubgroup.zmultiples s).index = g * q)
    (hb : b - (g * T) • a ∈ AddSubgroup.zmultiples s) (two : 2 ≤ g) (T0 : 1 ≤ T)
    (T2 : 2 * T + 2 ≤ q) : a + a ∉ AddSubgroup.zmultiples s ∧ b + b ∉ AddSubgroup.zmultiples s ∧
      a - b ∉ AddSubgroup.zmultiples s ∧ a + b ∉ AddSubgroup.zmultiples s := by
  have hb' : b - ((g : ℤ) * (T : ℤ)) • a ∈ AddSubgroup.zmultiples s := by exact_mod_cast hb
  have ord : ∀ n : ℤ, n • a ∈ AddSubgroup.zmultiples s → (g * q : ℤ) ∣ n := fun n h => by
    rw [EightSteps.zsmul_mem_zmultiples_iff, addOrderOf_cls (zmultiples_cls_eq_top gen),
      classes] at h
    exact_mod_cast h
  have small : ∀ {n : ℤ}, n • a ∈ AddSubgroup.zmultiples s → 0 < n → (g * q : ℤ) ≤ n :=
    fun h h0 => Int.le_of_dvd h0 (ord _ h)
  have g2 : (2 : ℤ) ≤ g := by exact_mod_cast two
  have Tp : (1 : ℤ) ≤ T := by omega
  have q2 : 2 * (T : ℤ) + 2 ≤ q := by exact_mod_cast T2
  have a2 : a + a ∉ AddSubgroup.zmultiples s := fun h => by
    have := small (n := 2) (by rwa [two_zsmul]) two_pos
    nlinarith
  have b2 : b + b ∉ AddSubgroup.zmultiples s := fun h => by
    have := small (n := 2 * (g * T)) (by
      convert sub_mem h (add_mem hb' hb') using 1; rw [mul_smul, two_zsmul]; abel) (by positivity)
    nlinarith
  have ab : a - b ∉ AddSubgroup.zmultiples s := fun h => by
    have := small (n := g * T - 1) (by
      convert neg_mem (add_mem h hb') using 1; rw [sub_smul, one_smul]; abel) (by nlinarith)
    nlinarith
  refine ⟨a2, b2, ab, fun h => ?_⟩
  have := small (n := g * T + 1) (by
    convert sub_mem h hb' using 1; rw [add_smul, one_smul]; abel) (by positivity)
  nlinarith

open OneColumn in
/-- **Two steps in one class, and a third that reaches every class.** `s` has order 3 or more and
`g q` classes, enough for its order, and with `a` it generates the group. `b` and `c` are
different, both `g T` times `a` up to a multiple of `s`, where `T` is prime to `q`. Here
`g` is at least 2, `q` at least 8, `2 T` at most `q - 2`, and `T` is at least 2, or 1 if
`g` is even. -/
theorem isHamiltonDecomposableInto_of_one_column {A : Type*} [AddCommGroup A] [Finite A]
    {s a b c : A} {g q T : ℕ} (three : 3 ≤ addOrderOf s)
    (index : EnoughClasses (addOrderOf s) (AddSubgroup.zmultiples s).index)
    (gen : AddSubgroup.closure {s, a} = ⊤)
    (classes : (AddSubgroup.zmultiples s).index = g * q) (bc : b - c ∈ AddSubgroup.zmultiples s)
    (ne : b ≠ c) (hb : b - (g * T) • a ∈ AddSubgroup.zmultiples s) (co : T.Coprime q)
    (two : 2 ≤ g) (q8 : 8 ≤ q) (T0 : 2 ≤ T ∨ T = 1 ∧ Even g) (T2 : 2 * T + 2 ≤ q) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (SimpleGraph.circulantGraph {s, a, b, c}) 4 := by
  have : NeZero q := ⟨by omega⟩
  have hb' : b - ((g : ℤ) * (T : ℤ)) • a ∈ AddSubgroup.zmultiples s := by exact_mod_cast hb
  have hc' : c - ((g : ℤ) * (T : ℤ)) • a ∈ AddSubgroup.zmultiples s := by
    convert sub_mem hb' bc using 1; abel
  obtain ⟨row, col, S⟩ := exists_spiral (by omega) gen classes hb' hc'
  obtain ⟨a2, b2, ab, ab'⟩ := one_column_steps gen classes hb two (by omega) T2
  have cop : ∀ n : ℤ, (q : ℤ) ∣ n * T → (q : ℤ) ∣ n := fun n h =>
    (Nat.isCoprime_iff_coprime.2 co).symm.dvd_of_dvd_mul_right h
  -- the place of the second stack
  have nz : ∀ {k : ℤ}, 0 < k → k < 2 * q → k ≠ q → ((k : ℤ) : ZMod q) ≠ 0 := fun h0 h1 h2 h => by
    obtain ⟨m, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h
    have q0 : (0 : ℤ) < q := by omega
    have m0 : 0 < m := pos_of_mul_pos_right h0 q0.le
    have m1 : m < 2 := by nlinarith
    exact h2 (by rw [show m = 1 by omega, mul_one])
  have nz' : ∀ {k : ℤ}, k < 0 → -q < k → ((k : ℤ) : ZMod q) ≠ 0 := fun h0 h1 h =>
    nz (k := -_) (Int.neg_pos.2 h0) (by omega) (by omega) (by rw [Int.cast_neg, h, neg_zero])
  have go : ∀ W : ℤ, 0 < W → W < q → W ≠ T → W + T < q → W ≠ 2 * T → W + 2 * T ≠ q →
      (g % 2 = 0 ∧ (T : ℤ) < W ∧ W + T < q ∨ g % 2 = 1 ∧ W = 1 ∧ (2 : ℤ) ≤ T ∧
        2 * (T : ℤ) + 2 ≤ q) →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto
        (SimpleGraph.circulantGraph {s, a, b, c}) 4 := fun W h0 h1 h2 h3 h4 h5 place => by
    have nn : ∀ {k : ℤ}, k ≠ 0 → -q < k → k < 2 * q → k ≠ q → ((k : ℤ) : ZMod q) ≠ 0 :=
      fun h h' h'' h3 => (lt_or_gt_of_ne h).elim (fun l => nz' l h') fun l => nz l h'' h3
    refine S.isHamiltonDecomposableInto (W := W) three index a2 b2 ab ab' bc ne cop two (by omega)
      (by omega) (nz h0 (by omega) (by omega)) ?_ ?_ ?_ ?_ place
    · have h := nn (k := W - T) (by omega) (by omega) (by omega) (by omega)
      rw [Int.cast_sub] at h
      exact sub_ne_zero.1 h
    · have h := nn (k := W + T) (by omega) (by omega) (by omega) (by omega)
      rwa [Int.cast_add] at h
    · have h := nn (k := W - (T + T)) (by omega) (by omega) (by omega) (by omega)
      rw [Int.cast_sub, Int.cast_add] at h
      exact sub_ne_zero.1 h
    · have h := nn (k := W + T + T) (by omega) (by omega) (by omega) (by omega)
      rwa [Int.cast_add, Int.cast_add] at h
  rcases Nat.even_or_odd g with even | odd
  · have e := Nat.even_iff.1 even
    by_cases h : T = 1 ∨ 3 * T + 1 = q
    · exact go (T + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (.inl ⟨e, by omega, by omega⟩)
    · exact go (T + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (.inl ⟨e, by omega, by omega⟩)
  · have e := Nat.odd_iff.1 odd
    have : 2 ≤ T := T0.resolve_right fun h => by have := Nat.even_iff.1 h.2; omega
    exact go 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (.inr ⟨e, rfl, by omega, by omega⟩)

end LiftedTours

namespace EightSteps

open LiftedTours SimpleGraph

variable {A : Type*} [AddCommGroup A] {s a b c : A}

/-- **Eight neighbours, two steps in one class modulo a third, and a fourth that reaches every
class.** The conditions are those of `LiftedTours.isHamiltonDecomposableInto_of_one_column`. -/
theorem isHamiltonDecomposableInto_of_one_column [Finite A] [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) (hs : s ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) {g q T : ℕ} (three : 3 ≤ addOrderOf s)
    (index : EnoughClasses (addOrderOf s) (AddSubgroup.zmultiples s).index)
    (gen : AddSubgroup.closure {s, a} = ⊤)
    (classes : (AddSubgroup.zmultiples s).index = g * q) (bc : b - c ∈ AddSubgroup.zmultiples s)
    (ne : b ≠ c) (hbT : b - (g * T) • a ∈ AddSubgroup.zmultiples s) (co : T.Coprime q)
    (two : 2 ≤ g) (q8 : 8 ≤ q) (T0 : 2 ≤ T ∨ T = 1 ∧ Even g) (T2 : 2 * T + 2 ≤ q) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  obtain ⟨a2, b2, ab, ab'⟩ := one_column_steps gen classes hbT two (by omega) T2
  rw [circulantGraph_eq_of_doubled_class eight neg hs ha hb hc (fun h => ?_) a2 b2 ab ab' bc ne]
  · exact LiftedTours.isHamiltonDecomposableInto_of_one_column three index gen classes bc ne hbT co
      two q8 T0 T2
  · have := addOrderOf_le_of_nsmul_eq_zero two_pos (by rwa [two_nsmul] : 2 • s = 0)
    omega

end EightSteps
