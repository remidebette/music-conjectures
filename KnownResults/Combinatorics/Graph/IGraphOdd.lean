module

public import KnownResults.Combinatorics.Graph.IGraphFrame
public import KnownResults.Combinatorics.Graph.IGraphInsert
public import KnownResults.Combinatorics.Graph.IGraphUnits

/-!
# I-graphs with an odd number of outer cycles

Every I-graph on `n` notes whose steps `a`, `b` generate, and whose number of outer cycles is odd and at least 3, has a
Hamilton cycle. The cycle comes from a pattern on a window of `t` rows, one for each outer cycle; the patterns are 19
small ones, checked by the kernel, and what they give by inserting four rows, four columns, or two rows on three
columns. In the pictures below a row is a list of digits, one for each column: 1 when the outer edge to the next column
is left out, 2 when the inner edge to the next row is, 3 when both are.

With `t` outer cycles, `t'` inner ones and `n = t * t' * N`:

* both at least 4: a window of `t'` columns;
* `t' = 2` or `t' = 1`, and `t ≥ 5`: four columns;
* `t = 3`: a few columns more than `t'`; or three columns when `N = 1`, after exchanging the two copies.

**Main result.** `SimpleGraph.isHamiltonian_of_odd_index`.

**Source.** The proof and the patterns are ours; the statement is part of the theorem that connected I-graphs, apart
from the generalized Petersen graphs `G(n, 2)` with `n` congruent to 5 modulo 6, are Hamiltonian.
-/

@[expose] public section

namespace SimpleGraph

namespace GridPattern

/-! ### Patterns of a given size -/

/-- A good pattern with `W` columns and `T` rows, whose rows close up. -/
structure Shape (P : GridPattern) (W T : ℕ) (ρ ρ' : ℕ → ℕ) : Prop where
  good : P.Good
  W_eq : P.W = W
  T_eq : P.T = T
  τ : ∀ l < T, P.τ l = l ∧ P.τ' l = l
  ρ : ∀ c < W, P.ρ c = ρ c ∧ P.ρ' c = ρ' c

/-- No outer edge that leaves the window is left out. -/
def Right (P : GridPattern) : Prop := ∀ l < P.T, P.O (P.W - 1) l = false

/-- No inner edge that leaves the window is left out. -/
def Top (P : GridPattern) : Prop := ∀ c < P.W, P.I c (P.T - 1) = false

/-- Above row `q`, the inner edges left out are those of columns `x` and `x + 1`. -/
def RowPair (P : GridPattern) (x q : ℕ) : Prop :=
  1 ≤ x ∧ x + 1 < P.W ∧ q + 1 < P.T ∧ ∀ c < P.W, P.I c q = decide (c = x ∨ c = x + 1)

/-- After column `p`, the outer edges left out are those of rows `y` and `y + 1`. -/
def ColPair (P : GridPattern) (p y : ℕ) : Prop :=
  1 ≤ y ∧ y + 1 < P.T ∧ p + 1 < P.W ∧ ∀ l < P.T, P.O p l = decide (l = y ∨ l = y + 1)

instance (P : GridPattern) : Decidable P.Right := by unfold Right; infer_instance
instance (P : GridPattern) : Decidable P.Top := by unfold Top; infer_instance
instance (P : GridPattern) (x q : ℕ) : Decidable (P.RowPair x q) := by unfold RowPair; infer_instance
instance (P : GridPattern) (p y : ℕ) : Decidable (P.ColPair p y) := by unfold ColPair; infer_instance

variable {P : GridPattern} {W T : ℕ} {ρ ρ' : ℕ → ℕ}

theorem Shape.congr {σ σ' : ℕ → ℕ} (h : Shape P W T ρ ρ') (h' : ∀ c < W, ρ c = σ c ∧ ρ' c = σ' c) : Shape P W T σ σ' :=
  ⟨h.good, h.W_eq, h.T_eq, h.τ, fun c hc => ⟨(h.ρ c hc).1.trans (h' c hc).1, (h.ρ c hc).2.trans (h' c hc).2⟩⟩

private theorem shape_insert {q m : ℕ} {O I : ℕ → ℕ → Bool} (h : Shape P W T ρ ρ') (hq : q < P.T)
    (hg : (P.insert q m O I).Good) : Shape (P.insert q m O I) W (T + m) ρ ρ' := by
  refine ⟨hg, h.W_eq, congrArg (· + m) h.T_eq, fun l hl => ?_, h.ρ⟩
  rcases row_cases (P := P) (by rw [h.T_eq]; exact hl) hq with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
  · rw [insert_τ_lift, insert_τ'_lift, (h.τ j (h.T_eq ▸ hj)).1, (h.τ j (h.T_eq ▸ hj)).2]; exact ⟨rfl, rfl⟩
  · exact ⟨insert_τ_new hi, insert_τ'_new hi⟩

/-- Four more rows, and what stays. -/
theorem Shape.row_step (h : Shape P W T ρ ρ') {x q : ℕ} (hr : RowPair P x q) :
    ∃ Q, Shape Q W (T + 4) ρ ρ' ∧ RowPair Q x q ∧ (Right P → Right Q) ∧ (Top P → Top Q) ∧
      ∀ p y, ColPair P p y → p ≠ x → p + 1 ≠ x → q ≠ y → ∃ y', q ≠ y' ∧ ColPair Q p y' := by
  obtain ⟨hx, hxW, hq, hI⟩ := hr
  refine ⟨P.insert q 4 (fourO x) (fourI x), shape_insert h (by omega) (h.good.four hx hxW hq hI),
    ⟨hx, hxW, by change q + 1 < P.T + 4; omega, fun c hc => ?_⟩, fun hR l hl => ?_, fun hT c hc => ?_,
        fun p y hp h1 h2 h3 => ?_⟩
  · have := insert_I_lift (P := P) (q := q) (m := 4) (O := fourO x) (I := fourI x) c q
    rw [lift_of_le le_rfl] at this
    rw [this]; exact hI c hc
  · change (P.insert q 4 (fourO x) (fourI x)).O (P.W - 1) l = false
    rcases row_cases (P := P) hl (by omega : q < P.T) with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
    · rw [insert_O_lift]; exact hR j hj
    · rw [insert_O_new _ hi]; unfold fourO; split_ifs <;> simp <;> omega
  · have : (P.insert q 4 (fourO x) (fourI x)).T - 1 = lift q 4 (P.T - 1) := by
      rw [lift_of_lt (by omega)]; change P.T + 4 - 1 = _; omega
    rw [this, insert_I_lift]; exact hT c hc
  · obtain ⟨hy, hy', hpW, hO⟩ := hp
    refine ⟨lift q 4 y, by unfold lift; split_ifs <;> omega, by unfold lift; split_ifs <;> omega, ?_, hpW,
        fun l hl => ?_⟩
    · change _ < P.T + 4; unfold lift; split_ifs <;> omega
    rcases row_cases (P := P) hl (by omega : q < P.T) with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
    · rw [insert_O_lift, hO j hj, decide_eq_decide]; unfold lift; split_ifs <;> omega
    · rw [insert_O_new _ hi, Bool.eq_iff_iff]; unfold fourO lift; split_ifs <;> simp <;> omega

/-- The returns of the columns once four columns are inserted after column `p`. -/
def conj (p : ℕ) (ρ : ℕ → ℕ) (c : ℕ) : ℕ
    := if c ≤ p then lift p 4 (ρ c) else if c ≤ p + 4 then c else lift p 4 (ρ (c - 4))

/-- Four more columns, and what stays. -/
theorem Shape.col_step (h : Shape P W T ρ ρ') {p y : ℕ} (hc : ColPair P p y) :
    ∃ Q, Shape Q (W + 4) T (conj p ρ) (conj p ρ') ∧ ColPair Q p y ∧ (Right P → Right Q) ∧ (Top P → Top Q) := by
  obtain ⟨hy, hyT, hp, hO⟩ := hc
  have hp' : p < P.transpose.T := by change p < P.W; omega
  have hW := h.W_eq
  refine ⟨(P.transpose.insert p 4 (fourO y) (fourI y)).transpose,
    ⟨(h.good.transpose.four hy hyT hp hO).transpose, congrArg (· + 4) h.W_eq, h.T_eq, h.τ, fun c hc => ?_⟩,
    ⟨hy, hyT, by change p + 1 < P.W + 4; omega, fun l hl => ?_⟩, fun hR l hl => ?_, fun hT c hc => ?_⟩
  · change (if c ≤ p then lift p 4 (P.ρ c) else if c ≤ p + 4 then c else lift p 4 (P.ρ (c - 4))) = _ ∧
      (if c ≤ p then lift p 4 (P.ρ' c) else if c ≤ p + 4 then c else lift p 4 (P.ρ' (c - 4))) = _
    unfold conj
    split_ifs with h1 h2
    · rw [(h.ρ c (by omega)).1, (h.ρ c (by omega)).2]; exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · rw [(h.ρ (c - 4) (by omega)).1, (h.ρ (c - 4) (by omega)).2]; exact ⟨rfl, rfl⟩
  · have := insert_I_lift (P := P.transpose) (q := p) (m := 4) (O := fourO y) (I := fourI y) l p
    rw [lift_of_le le_rfl] at this
    exact this.trans (hO l hl)
  · change (P.transpose.insert p 4 (fourO y) (fourI y)).I l (P.W + 4 - 1) = false
    rw [show P.W + 4 - 1 = lift p 4 (P.W - 1) by rw [lift_of_lt (by omega)]; omega, insert_I_lift]
    exact hR l hl
  · change (P.transpose.insert p 4 (fourO y) (fourI y)).O (P.T - 1) c = false
    rcases row_cases (P := P.transpose) hc hp' with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
    · rw [insert_O_lift]; exact hT j hj
    · rw [insert_O_new _ hi]; unfold fourO; split_ifs <;> simp <;> omega

/-- As many times four rows as we like. -/
theorem Shape.tall (h : Shape P W T ρ ρ') {x q : ℕ} (hr : RowPair P x q) (m : ℕ) :
    ∃ Q, Shape Q W (T + 4 * m) ρ ρ' ∧ RowPair Q x q ∧ (Right P → Right Q) ∧ (Top P → Top Q) ∧
      ∀ p y, ColPair P p y → p ≠ x → p + 1 ≠ x → q ≠ y → ∃ y', q ≠ y' ∧ ColPair Q p y' := by
  induction m with
  | zero => exact ⟨P, h, hr, id, id, fun p y hp _ _ h3 => ⟨y, h3, hp⟩⟩
  | succ m ih =>
    obtain ⟨Q, h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨Q', h1', h2', h3', h4', h5'⟩ := h1.row_step h2
    refine ⟨Q', h1', h2', h3' ∘ h3, h4' ∘ h4, fun p y hp e1 e2 e3 => ?_⟩
    obtain ⟨y', e4, hp'⟩ := h5 p y hp e1 e2 e3
    exact h5' p y' hp' e1 e2 e4

/-- As many times four columns as we like. -/
theorem Shape.wide {R : ℕ → ℕ → ℕ} (h : Shape P W T (R 0) (R 0)) {p y : ℕ} (hc : ColPair P p y)
    (hR : ∀ k, ∀ c < W + 4 * k + 4, conj p (R k) c = R (k + 1) c) (k : ℕ) :
    ∃ Q, Shape Q (W + 4 * k) T (R k) (R k) ∧ ColPair Q p y ∧ (Right P → Right Q) ∧ (Top P → Top Q) := by
  induction k with
  | zero => exact ⟨P, h, hc, id, id⟩
  | succ k ih =>
    obtain ⟨Q, h1, h2, h3, h4⟩ := ih
    obtain ⟨Q', h1', h2', h3', h4'⟩ := h1.col_step h2
    exact ⟨Q', h1'.congr fun c hc => ⟨hR k c hc, hR k c hc⟩, h2', h3' ∘ h3, h4' ∘ h4⟩

theorem conj_id (p c : ℕ) : conj p id c = c := by unfold conj lift; simp only [id]; split_ifs <;> omega

/-! ### Pictures -/

/-- The pattern drawn by rows of digits. -/
def drawn (rows : List (List ℕ)) (W : ℕ) (ρ ρ' : ℕ → ℕ) : GridPattern where
  W := W
  T := rows.length
  ρ := ρ
  ρ' := ρ'
  τ l := l
  τ' l := l
  O c l := decide ((rows.getD l []).getD c 0 % 2 = 1)
  I c l := decide ((rows.getD l []).getD c 0 / 2 = 1)

theorem shape_drawn {rows : List (List ℕ)} (h : (drawn rows W ρ ρ').Check) (hT : rows.length = T) :
    Shape (drawn rows W ρ ρ') W T ρ ρ' :=
  ⟨good_of_check h, rfl, hT, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

private theorem grow (rows : List (List ℕ)) {W T x q p y : ℕ}
    (h : (drawn rows W id id).Check ∧ rows.length = T ∧ Right (drawn rows W id id) ∧ Top (drawn rows W id id) ∧
      RowPair (drawn rows W id id) x q ∧ ColPair (drawn rows W id id) p y ∧ p ≠ x ∧ p + 1 ≠ x ∧ q ≠ y) (m k : ℕ) :
    ∃ P, Shape P (W + 4 * k) (T + 4 * m) id id ∧ Right P ∧ Top P := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨Q, s, -, r, t, c⟩ := (shape_drawn h1 h2).tall h5 m
  obtain ⟨y', -, c'⟩ := c p y h6 h7 h8 h9
  obtain ⟨Q', s', -, r', t'⟩ := s.wide (R := fun _ => id) c' (fun _ c _ => conj_id p c) k
  exact ⟨Q', s', r' (r h3), t' (t h4)⟩

private theorem big4x5 (m k : ℕ) : ∃ P, Shape P (4 + 4 * k) (5 + 4 * m) id id ∧ Right P ∧ Top P :=
  grow [[0, 0, 3, 2], [3, 2, 1, 0], [1, 0, 0, 0], [0, 3, 2, 0], [0, 1, 0,
      0]] (W := 4) (T := 5) (x := 2) (q := 0) (p := 0) (y := 1) (by decide +kernel) m k

private theorem big4x7 (m k : ℕ) : ∃ P, Shape P (4 + 4 * k) (7 + 4 * m) id id ∧ Right P ∧ Top P :=
  grow [[0, 0, 3, 2], [0, 0, 1, 0], [0, 3, 2, 0], [0, 1, 0, 0], [0, 0, 3, 2], [3, 2, 1, 0], [1, 0, 0,
      0]] (W := 4) (T := 7) (x := 2) (q := 0) (p := 0) (y := 5) (by decide +kernel) m k

private theorem big6x5 (m k : ℕ) : ∃ P, Shape P (6 + 4 * k) (5 + 4 * m) id id ∧ Right P ∧ Top P :=
  grow [[0, 0, 0, 0, 3, 2], [0, 0, 0, 0, 1, 0], [0, 0, 3, 2, 0, 0], [3, 2, 1, 0, 3, 2], [1, 0, 0, 0, 1,
      0]] (W := 6) (T := 5) (x := 4) (q := 0) (p := 0) (y := 3) (by decide +kernel) m k

private theorem big6x7 (m k : ℕ) : ∃ P, Shape P (6 + 4 * k) (7 + 4 * m) id id ∧ Right P ∧ Top P :=
  grow [[0, 0, 0, 0, 3, 2], [0, 0, 0, 0, 1, 0], [0, 0, 0, 3, 2, 0], [0, 0, 0, 1, 0, 0], [0, 0, 3, 2, 0, 0], [3, 2, 1, 0,
      0, 0], [1, 0, 0, 0, 0, 0]] (W := 6) (T := 7) (x := 4) (q := 0) (p := 0) (y := 5) (by decide +kernel) m k

private theorem big5x5 (m k : ℕ) : ∃ P, Shape P (5 + 4 * k) (5 + 4 * m) id id ∧ Right P ∧ Top P :=
  grow [[0, 0, 0, 3, 2], [0, 0, 0, 1, 0], [0, 0, 3, 2, 0], [3, 2, 1, 0, 0], [1, 0, 0, 0,
      0]] (W := 5) (T := 5) (x := 3) (q := 0) (p := 0) (y := 3) (by decide +kernel) m k

private theorem big5x7 (m k : ℕ) : ∃ P, Shape P (5 + 4 * k) (7 + 4 * m) id id ∧ Right P ∧ Top P :=
  grow [[0, 0, 0, 3, 2], [0, 0, 0, 1, 0], [0, 0, 3, 2, 0], [3, 2, 1, 0, 0], [1, 0, 0, 0, 0], [0, 3, 2, 0, 0], [0, 1, 0,
      0, 0]] (W := 5) (T := 7) (x := 3) (q := 0) (p := 0) (y := 3) (by decide +kernel) m k

private theorem big7x7 (m k : ℕ) : ∃ P, Shape P (7 + 4 * k) (7 + 4 * m) id id ∧ Right P ∧ Top P :=
  grow [[0, 0, 0, 0, 0, 3, 2], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 3, 2, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 3, 2, 0, 0,
      0], [3, 2, 1, 0, 0, 3, 2], [1, 0, 0, 0, 0, 1, 0]] (W := 7) (T := 7) (x := 5) (q := 0) (p := 0) (y := 5) (by
          decide +kernel) m k

/-- The next column of the same class modulo `t`, on a window of at most `2 * t` columns. -/
def win (W t c : ℕ) : ℕ := if c + t < W then c + t else if c < t then c else c - t

theorem conj_win {p W t c : ℕ} (h1 : W ≤ p + 1 + t) (h2 : p + 1 ≤ t) (h3 : c < W + 4) :
    conj p (win W t) c = win (W + 4) (t + 4) c := by
  unfold conj win lift; split_ifs <;> omega

private theorem broad (rows : List (List ℕ)) {W t p y : ℕ}
    (h : (drawn rows W (win W t) (win W t)).Check ∧ rows.length = 3 ∧ Right (drawn rows W (win W t) (win W t)) ∧
      Top (drawn rows W (win W t) (win W t)) ∧ ColPair (drawn rows W (win W t)
          (win W t)) p y ∧ W ≤ p + 1 + t ∧ p + 1 ≤ t)
    (k : ℕ) : ∃ P, Shape P (W + 4 * k) 3 (win (W + 4 * k) (t + 4 * k)) (win (W + 4 * k)
        (t + 4 * k)) ∧ Right P ∧ Top P := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨Q, s, -, r, t⟩ := (shape_drawn h1 h2).wide (R := fun k => win (W + 4 * k) (t + 4 * k)) h5
    (fun k c hc => conj_win (by omega) (by omega) hc) k
  exact ⟨Q, s, r h3, t h4⟩

private theorem broad8x5 (k : ℕ) : ∃ P, Shape P (8 + 4 * k) 3 (win (8 + 4 * k) (5 + 4 * k))
    (win (8 + 4 * k) (5 + 4 * k)) ∧ Right P ∧ Top P :=
  broad [[0, 0, 0, 0, 0, 0, 3, 2], [3, 2, 0, 3, 2, 0, 1, 0], [1, 0, 0, 1, 0, 0, 0,
      0]] (W := 8) (t := 5) (p := 3) (y := 1) (by decide +kernel) k

private theorem broad8x6 (k : ℕ) : ∃ P, Shape P (8 + 4 * k) 3 (win (8 + 4 * k) (6 + 4 * k))
    (win (8 + 4 * k) (6 + 4 * k)) ∧ Right P ∧ Top P :=
  broad [[0, 0, 0, 0, 3, 2, 0, 0], [3, 2, 3, 2, 1, 0, 3, 2], [1, 0, 1, 0, 0, 0, 1,
      0]] (W := 8) (t := 6) (p := 2) (y := 1) (by decide +kernel) k

private theorem broad11x7 (k : ℕ) : ∃ P, Shape P (11 + 4 * k) 3 (win (11 + 4 * k) (7 + 4 * k))
    (win (11 + 4 * k) (7 + 4 * k)) ∧ Right P ∧ Top P :=
  broad [[0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 0], [3, 2, 3, 2, 3, 2, 1, 0, 0, 3, 2], [1, 0, 1, 0, 1, 0, 0, 0, 0, 1,
      0]] (W := 11) (t := 7) (p := 4) (y := 1)
  (by decide +kernel) k

private theorem high (rows : List (List ℕ)) {T : ℕ} (ρ ρ' : ℕ → ℕ)
    (h : (drawn rows 4 ρ ρ').Check ∧ rows.length = T ∧ Right (drawn rows 4 ρ ρ') ∧ Top (drawn rows 4 ρ ρ') ∧
      RowPair (drawn rows 4 ρ ρ') 2 0) (m : ℕ) : ∃ P, Shape P 4 (T + 4 * m) ρ ρ' ∧ Right P ∧ Top P := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨Q, s, -, r, t, -⟩ := (shape_drawn h1 h2).tall h5 m
  exact ⟨Q, s, r h3, t h4⟩

/-- A list as a function. -/
def ofL (L : List ℕ) (c : ℕ) : ℕ := L.getD c 0

/-- Two more rows on three columns, as many times as we like. -/
private theorem Shape.pairs (h : Shape P 3 T ρ ρ') {q : ℕ} (hq : q + 1 < T) (hr : ∀ c < 3,
    P.I c q = decide (c = 1)) (m : ℕ) :
    ∃ Q, Shape Q 3 (T + 2 * m) ρ ρ' := by
  suffices H : ∃ Q, Shape Q 3 (T + 2 * m) ρ ρ' ∧ ∀ c < 3, Q.I c q = decide (c = 1) from H.imp fun _ h => h.1
  induction m with
  | zero => exact ⟨P, h, hr⟩
  | succ m ih =>
    obtain ⟨Q, h1, h2⟩ := ih
    have h3 : q + 1 < Q.T := by rw [h1.T_eq]; omega
    have h4 := shape_insert h1 (by omega) (h1.good.two_rows h1.W_eq h3 h2)
    refine ⟨_, h4, fun c hc => ?_⟩
    have := insert_I_lift (P := Q) (q := q) (m := 2) (O := fun c _ => decide (c = 1))
      (I := fun c i => if i = 0 then decide (c = 2) else decide (c = 1)) c q
    rw [lift_of_le le_rfl] at this
    refine Eq.trans ?_ (this.trans (h2 c hc))
    congr 1

private theorem three_even (m : ℕ) : ∃ P, Shape P 3 (6 + 4 * m) id id := by
  have h : (drawn [[0, 3, 2], [0, 1, 0], [3, 2, 0], [1, 0, 0], [2, 0, 3], [0, 0,
      1]] 3 id id).Check ∧ RowPair (drawn [[0, 3, 2], [0, 1, 0], [3, 2, 0], [1, 0, 0], [2, 0, 3], [0, 0,
          1]] 3 id id) 1 0 := by
    decide +kernel
  obtain ⟨Q, s, -⟩ := (shape_drawn (T := 6) h.1 rfl).tall h.2 m
  exact ⟨Q, s⟩

private theorem three_odd (m : ℕ) : ∃ P, Shape P 3 (5 + 2 * m) id id := by
  have h : (drawn [[1, 2, 0], [0, 1, 2], [0, 3, 0], [0, 1, 2], [2, 0, 1]] 3 id id).Check ∧
      ∀ c < 3, (drawn [[1, 2, 0], [0, 1, 2], [0, 3, 0], [0, 1, 2], [2, 0, 1]] 3 id id).I c 2 = decide (c = 1) := by
          decide +kernel
  exact (shape_drawn (T := 5) h.1 rfl).pairs (q := 2) (by omega) h.2 m

private theorem three_turn (m : ℕ) : ∃ P, Shape P 3 (5 + 2 * m) (ofL [1, 2, 0]) (ofL [2, 0, 1]) := by
  have h : (drawn [[1, 2, 0], [0, 1, 2], [0, 3, 0], [3, 0, 0], [0, 0, 3]] 3 (ofL [1, 2, 0]) (ofL [2, 0, 1])).Check ∧
      ∀ c < 3, (drawn [[1, 2, 0], [0, 1, 2], [0, 3, 0], [3, 0, 0], [0, 0, 3]] 3 (ofL [1, 2, 0]) (ofL [2, 0,
          1])).I c 2 = decide (c = 1) := by decide +kernel
  exact (shape_drawn (T := 5) h.1 rfl).pairs (q := 2) (by omega) h.2 m

end GridPattern

open GridPattern

variable {n : ℕ} {a b : ZMod n} {t t' N V : ℕ}

namespace Frame

/-! ### From a shape to a Hamilton cycle -/

/-- A window of `t'` columns. -/
theorem ham_eq [NeZero n] (F : Frame a b t t' N V) (ha : a ≠ -a) (hb : b ≠ -b) {P : GridPattern}
    (h : Shape P t' t id id)
    (hP : (Right P ∧ Top P) ∨ N = 1) : (bicirculant {a} {0} {b}).IsHamiltonian := by
  have hN := F.posN
  have hW := h.W_eq
  have hT := h.T_eq
  have hρ : ∀ c < P.W, P.ρ c = c ∧ P.ρ' c = c := fun c hc => h.ρ c (hW ▸ hc)
  refine h.good.isHamiltonian ha hb (F.fits (fun _ => 0) hT (by rw [hW]; exact Nat.le_mul_of_pos_right _ hN) hW.ge
    (fun l hl => h.τ l (hT ▸ hl)) (fun c hc => ⟨hN, ?_⟩) (fun c hc => ⟨N, hN, ?_, ?_, .inr rfl,
        fun c' _ _ => ?_⟩) ?_ ?_)
  · rw [Nat.div_eq_of_lt (hW ▸ hc), zero_mul]
  · rw [(hρ c hc).1]; exact hc
  · rw [(hρ c hc).1]
  · simp
  · exact hP.imp (fun h => h.1) fun h => by rw [hW, h, mul_one]
  · refine hP.imp (fun h c hc => ⟨h.2 c hc, by rw [(hρ c hc).2]; exact h.2 c hc⟩) fun h c hc => ?_
    rw [(hρ c hc).2]
    refine ⟨hc, ?_⟩
    have : t • b = 0 := by rw [← mul_one t, ← h, ← F.ordB]; exact addOrderOf_nsmul_eq_zero b
    rw [this, add_zero]

/-- A window of at most `2 * t'` columns. -/
theorem ham_win [NeZero n] (F : Frame a b t t' N V) (ha : a ≠ -a) (hb : b ≠ -b) {P : GridPattern} {W : ℕ} (h1 : t' ≤ W)
    (h2 : W ≤ 2 * t') (hN : 2 ≤ N) (h : Shape P W t (win W t') (win W t')) (hR : Right P) (hU : Top P) :
    (bicirculant {a} {0} {b}).IsHamiltonian := by
  have hW := h.W_eq
  have hT := h.T_eq
  have ht' := F.posT'
  have hV : 0 < V := by
    rcases Nat.eq_zero_or_pos V with rfl | h
    · have := F.coprime; rw [Nat.coprime_zero_left] at this; omega
    · exact h
  have hVN := F.lt
  have low : ∀ c < t', c / t' = 0 ∧ c % t' = c := fun c hc => ⟨Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc⟩
  have hi : ∀ c, t' ≤ c → c < W → c / t' = 1 ∧ c % t' = c - t' := fun c h3 h4 => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h3
    rw [Nat.add_div_left _ ht', Nat.add_mod_left]
    have := low d (by omega)
    rw [this.1, this.2]; omega
  have hρ : ∀ c < P.W, P.ρ c = win W t' c ∧ P.ρ' c = win W t' c := fun c hc => h.ρ c (hW ▸ hc)
  have hlt : ∀ c < W, win W t' c < W := fun c hc => by unfold win; split_ifs <;> omega
  refine h.good.isHamiltonian ha hb (F.fits (fun c => if c < t' then 0 else V) hT
    (by rw [hW]; nlinarith) (by omega) (fun l hl => h.τ l (hT ▸ hl)) (fun c hc => ?_) (fun c hc => ?_) (.inl hR)
    (.inl fun c hc => ⟨hU c hc, hU _ (by rw [(hρ c hc).2, hW]; exact hlt c (hW ▸ hc))⟩))
  · split_ifs with h3
    · rw [(low c h3).1, zero_mul]; exact ⟨by omega, rfl⟩
    · rw [(hi c (by omega) (by omega)).1, one_mul]; exact ⟨hVN, rfl⟩
  · rw [(hρ c hc).1, hW]
    rw [hW] at hc
    have cls : ∀ c' < W, c' % t' = c % t' → c' = c ∨ c' = c + t' ∨ c' + t' = c := fun c' h3 h4 => by
      rcases lt_or_ge c t' with h5 | h5 <;> rcases lt_or_ge c' t' with h6 | h6
      · rw [(low _ h5).2, (low _ h6).2] at h4; omega
      · rw [(low _ h5).2, (hi _ h6 h3).2] at h4; omega
      · rw [(hi _ h5 hc).2, (low _ h6).2] at h4; omega
      · rw [(hi _ h5 hc).2, (hi _ h6 h3).2] at h4; omega
    unfold win
    by_cases h3 : c + t' < W
    · refine ⟨V, hV, ?_, ?_, ?_, fun c' h4 h5 => ?_⟩
      · rw [ite_eq_left h3]; exact h3
      · rw [ite_eq_left h3, Nat.add_mod_right]
      · rw [ite_eq_left h3, ite_eq_left (by omega), ite_eq_right (by omega)]; omega
      · split_ifs <;> omega
    · by_cases h4 : c < t'
      · refine ⟨N, by omega, ?_, ?_, ?_, fun c' h5 h6 => ?_⟩
        · rw [ite_eq_right h3, ite_eq_left h4]; exact hc
        · rw [ite_eq_right h3, ite_eq_left h4]
        · rw [ite_eq_right h3, ite_eq_left h4]; exact .inr (by rw [ite_eq_left h4, ite_eq_left h4])
        · have := cls c' h5 h6
          split_ifs <;> omega
      · refine ⟨N - V, by omega, ?_, ?_, ?_, fun c' h5 h6 => ?_⟩
        · rw [ite_eq_right h3, ite_eq_right h4]; omega
        · rw [ite_eq_right h3, ite_eq_right h4, (hi c (by omega) hc).2, (low _ (by omega)).2]
        · rw [ite_eq_right h3, ite_eq_right h4, ite_eq_right h4, ite_eq_left (by omega)]; omega
        · split_ifs <;> omega

/-- A window whose columns have given positions. -/
theorem ham_pos [NeZero n] (F : Frame a b t t' N V) (ha : a ≠ -a) (hb : b ≠ -b) {P : GridPattern} {W : ℕ} {ρ ρ' : ℕ → ℕ}
    (h : Shape P W t ρ ρ') (pos : ℕ → ℕ) (h1 : t' ≤ W) (h2 : W ≤ t' * N)
    (hpos : ∀ c < W, pos c < N ∧ (pos c = c / t' * V ∨ pos c + N = c / t' * V ∨ pos c + 2 * N = c / t' * V))
    (hρ : ∀ c < W, ρ c < W ∧ ρ' c < W ∧ ρ c % t' = c % t' ∧ ∀ c' < W, c' % t' = c % t' →
      (pos c < pos (ρ c) → ¬ (pos c < pos c' ∧ pos c' < pos (ρ c))) ∧
      (pos (ρ c) ≤ pos c → ¬ pos c < pos c' ∧ ¬ pos c' < pos (ρ c)))
    (hP : (Right P ∧ Top P) ∨ (W = t' * N ∧ ∀ c < W, ρ' c • a + t • b = c • a)) :
    (bicirculant {a} {0} {b}).IsHamiltonian := by
  have hW := h.W_eq
  have hT := h.T_eq
  subst hW
  refine h.good.isHamiltonian ha hb (F.fits pos hT h2 h1 (fun l hl => h.τ l (hT ▸ hl)) (fun c hc => ?_)
      (fun c hc => ?_) ?_ ?_)
  · obtain ⟨h3, h4 | h4 | h4⟩ := hpos c hc
    · exact ⟨h3, by rw [h4]⟩
    · exact ⟨h3, by rw [← h4]; exact (Nat.add_mod_right _ _).symm⟩
    · exact ⟨h3, by rw [← h4]; exact (Nat.add_mul_mod_self_right _ _ _).symm⟩
  · obtain ⟨h3, -, h4, h5⟩ := hρ c hc
    rw [(h.ρ c hc).1]
    have h6 := (hpos c hc).1
    rcases lt_or_ge (pos c) (pos (ρ c)) with h7 | h7
    · refine ⟨pos (ρ c) - pos c, by omega, h3, h4, .inl (by omega), fun c' hc' hcc => ?_⟩
      have := (h5 c' hc' hcc).1 h7
      have := (hpos _ h3).1
      omega
    · refine ⟨pos (ρ c) + N - pos c, by omega, h3, h4, .inr (by omega), fun c' hc' hcc => ?_⟩
      have := (h5 c' hc' hcc).2 h7
      omega
  · exact hP.imp (fun h => h.1) fun h => h.1
  · refine hP.imp (fun h' c hc => ⟨h'.2 c hc, h'.2 _ ?_⟩) fun h' c hc => ?_
    · rw [(h.ρ c hc).2]; exact ⟨(hρ c hc).2.1, h'.2 c hc⟩
    · rw [(h.ρ c hc).2]; exact (hρ c hc).2.1

theorem two_le [NeZero n] (F : Frame a b t t' N V) (ha : a ≠ -a) : 3 ≤ t' * N := by
  by_contra h
  have h1 := Nat.mul_pos F.posT' F.posN
  have h2 : (t' * N) • a = 0 := by rw [← F.ordA]; exact addOrderOf_nsmul_eq_zero a
  refine ha ?_
  rcases (by omega : t' * N = 1 ∨ t' * N = 2) with h3 | h3 <;> rw [h3] at h2
  · rw [one_smul] at h2; rw [h2, neg_zero]
  · rw [two_smul] at h2; exact eq_neg_of_add_eq_zero_left h2

/-! ### At least four cycles of each kind -/

private theorem ham_big_aux [NeZero n] (F : Frame a b t t' N V) (ha : a ≠ -a) (hb : b ≠ -b) (ho : t % 2 = 1)
    (h5 : 5 ≤ t)
    (h4 : 4 ≤ t') (hne : ¬ (t % 4 = 1 ∧ t' % 4 = 3)) : (bicirculant {a} {0} {b}).IsHamiltonian := by
  have fin : ∀ {W T : ℕ}, W ≤ t' → T ≤ t → t' % 4 = W % 4 → t % 4 = T % 4 →
      (∀ m k, ∃ P, Shape P (W + 4 * k) (T + 4 * m) id id ∧ Right P ∧ Top P) → (bicirculant {a} {0} {b}).IsHamiltonian :=
    fun {W T} e1 e2 e3 e4 h => by
      obtain ⟨P, hP, hR, hU⟩ := h ((t - T) / 4) ((t' - W) / 4)
      rw [show W + 4 * ((t' - W) / 4) = t' by omega, show T + 4 * ((t - T) / 4) = t by omega] at hP
      exact F.ham_eq ha hb hP (.inl ⟨hR, hU⟩)
  rcases (by omega : t % 4 = 1 ∨ t % 4 = 3) with h1 | h1 <;>
    rcases (by omega : t' % 4 = 0 ∨ t' % 4 = 1 ∨ t' % 4 = 2 ∨ t' % 4 = 3) with h2 | h2 | h2 | h2
  · exact fin (by omega) (by omega) (by omega) (by omega) big4x5
  · exact fin (by omega) (by omega) (by omega) (by omega) big5x5
  · exact fin (by omega) (by omega) (by omega) (by omega) big6x5
  · exact absurd ⟨h1, h2⟩ hne
  · exact fin (by omega) (by omega) (by omega) (by omega) big4x7
  · exact fin (by omega) (by omega) (by omega) (by omega) big5x7
  · exact fin (by omega) (by omega) (by omega) (by omega) big6x7
  · exact fin (by omega) (by omega) (by omega) (by omega) big7x7

theorem size [NeZero n] (F : Frame a b t t' N V) (ha : a ≠ -a) : 2 ≤ n := by
  have := F.two_le ha
  have h1 := F.posT
  rw [F.card, mul_assoc]
  exact (by omega : 2 ≤ t' * N).trans (Nat.le_mul_of_pos_left _ h1)

/-- The frame with the two copies exchanged. -/
theorem swap [NeZero n] (F : Frame a b t t' N V) : ∃ V', Frame b a t' t N V' := by
  obtain ⟨N', V', F'⟩ := exists_frame (a := b) (b := a) (by rw [Set.pair_comm]; exact F.span)
  rw [F.idxA, F.idxB] at F'
  have h := F.card.symm.trans F'.card
  rw [mul_comm t'] at h
  obtain rfl := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos F.posT F.posT') h
  exact ⟨V', F'⟩

private theorem ham_big [NeZero n] (F : Frame a b t t' N V) (ha : a ≠ -a) (hb : b ≠ -b) (ho : t % 2 = 1) (h5 : 5 ≤ t)
    (h4 : 4 ≤ t') : (bicirculant {a} {0} {b}).IsHamiltonian := by
  by_cases h : t % 4 = 1 ∧ t' % 4 = 3
  · obtain ⟨V', F'⟩ := F.swap
    exact isHamiltonian_igraph_swap (F.size ha) (F'.ham_big_aux hb ha (by omega) (by omega) (by omega) (by omega))
  · exact F.ham_big_aux ha hb ho h5 h4 h

/-! ### Two inner cycles -/

private theorem ham_two [NeZero n] (F : Frame a b t 2 N V) (ha : a ≠ -a) (hb : b ≠ -b) (ho : t % 2 = 1) (h3 : 3 ≤ t) :
    (bicirculant {a} {0} {b}).IsHamiltonian := by
  have hN := F.two_le ha
  have hV := F.lt
  have hc := F.coprime
  rcases (by omega : t = 3 ∨ (5 ≤ t ∧ t % 4 = 1) ∨ (7 ≤ t ∧ t % 4 = 3)) with rfl | ⟨h, h'⟩ | ⟨h, h'⟩
  · rcases (by omega : N = 2 ∨ 3 ≤ N) with rfl | hN'
    · -- twelve notes: the window is the whole graph
      obtain rfl : V = 1 := by
        rcases (by omega : V = 0 ∨ V = 1) with rfl | rfl
        · exact absurd hc (by decide)
        · rfl
      have h1 : (drawn [[1, 0, 3, 2], [3, 2, 1, 0], [1, 0, 3, 2]] 4 (ofL [2, 3, 0, 1]) (ofL [2, 3, 0, 1])).Check := by
          decide +kernel
      have h2 : 3 • b = 2 • a := F.rel.symm
      have h4 : 4 • a = 0 := by rw [show 4 = 2 * 2 from rfl, ← F.ordA]; exact addOrderOf_nsmul_eq_zero a
      refine F.ham_pos ha hb (shape_drawn (T := 3) h1 rfl) (fun c => c / 2) (by omega) (by
          omega) (fun c hc => ⟨by omega, by omega⟩)
        (fun c hc => by
          interval_cases c <;> refine ⟨by decide, by decide, by decide, fun c' hc' h => ?_⟩ <;> interval_cases c' <;>
            revert h <;> decide) (.inr ⟨rfl, fun c hc => ?_⟩)
      rw [h2, ← add_smul]
      interval_cases c
      · exact h4.trans (zero_smul _ _).symm
      · change (3 + 2) • a = 1 • a
        rw [show 3 + 2 = 4 + 1 from rfl, add_smul, h4, zero_add]
      · rfl
      · rfl
    · have hV2 : 2 * V ≠ N := fun h => by
        have : V ∣ 1 := by rw [← hc]; exact Nat.dvd_gcd dvd_rfl ⟨2, by omega⟩
        have := Nat.le_of_dvd one_pos this
        omega
      have hV0 : 0 < V := by
        rcases Nat.eq_zero_or_pos V with rfl | h
        · rw [Nat.coprime_zero_left] at hc; omega
        · exact h
      rcases lt_or_gt_of_ne hV2 with h | h
      · have h1 : (drawn [[0, 0, 0, 0, 3, 2], [3, 2, 3, 2, 1, 0], [1, 0, 1, 0, 0, 0]] 6 (ofL [2, 3, 4, 5, 0,
          1]) (ofL [4, 5, 0, 1, 2, 3])).Check ∧
          Right (drawn [[0, 0, 0, 0, 3, 2], [3, 2, 3, 2, 1, 0], [1, 0, 1, 0, 0, 0]] 6 (ofL [2, 3, 4, 5, 0, 1]) (ofL [4,
              5, 0, 1, 2, 3])) ∧
          Top (drawn [[0, 0, 0, 0, 3, 2], [3, 2, 3, 2, 1, 0], [1, 0, 1, 0, 0, 0]] 6 (ofL [2, 3, 4, 5, 0, 1]) (ofL [4, 5,
              0, 1, 2, 3])) := by decide +kernel
        refine F.ham_pos ha hb (shape_drawn (T := 3) h1.1 rfl) (ofL [0, 0, V, V, 2 * V, 2 * V]) (by omega) (by omega)
          (fun c hc => ?_) (fun c hc => ?_) (.inl h1.2)
        · interval_cases c <;> simp [ofL] <;> omega
        · refine ⟨?_, ?_, ?_, fun c' hc' h2 => ?_⟩
          · interval_cases c <;> simp [ofL]
          · interval_cases c <;> simp [ofL]
          · interval_cases c <;> simp [ofL]
          · interval_cases c <;> interval_cases c' <;> simp [ofL] at h2 ⊢ <;> omega
      · have h1 : (drawn [[0, 0, 0, 0, 3, 2], [3, 2, 3, 2, 1, 0], [1, 0, 1, 0, 0, 0]] 6 (ofL [4, 5, 0, 1, 2,
          3]) (ofL [2, 3, 4, 5, 0, 1])).Check ∧
          Right (drawn [[0, 0, 0, 0, 3, 2], [3, 2, 3, 2, 1, 0], [1, 0, 1, 0, 0, 0]] 6 (ofL [4, 5, 0, 1, 2, 3]) (ofL [2,
              3, 4, 5, 0, 1])) ∧
          Top (drawn [[0, 0, 0, 0, 3, 2], [3, 2, 3, 2, 1, 0], [1, 0, 1, 0, 0, 0]] 6 (ofL [4, 5, 0, 1, 2, 3]) (ofL [2, 3,
              4, 5, 0, 1])) := by decide +kernel
        refine F.ham_pos ha hb (shape_drawn (T := 3) h1.1 rfl) (ofL [0, 0, V, V, 2 * V - N, 2 * V - N]) (by omega) (by
            omega)
          (fun c hc => ?_) (fun c hc => ?_) (.inl h1.2)
        · interval_cases c <;> simp [ofL] <;> omega
        · refine ⟨?_, ?_, ?_, fun c' hc' h2 => ?_⟩
          · interval_cases c <;> simp [ofL]
          · interval_cases c <;> simp [ofL]
          · interval_cases c <;> simp [ofL]
          · interval_cases c <;> interval_cases c' <;> simp [ofL] at h2 ⊢ <;> omega
  · obtain ⟨P, hP, hR, hU⟩ := high [[0, 0, 3, 2], [3, 2, 1, 0], [1, 0, 0, 0], [0, 3, 2, 0], [0, 1, 0,
      0]] (T := 5) (win 4 2) (win 4 2) (by decide +kernel) ((t - 5) / 4)
    rw [show 5 + 4 * ((t - 5) / 4) = t by omega] at hP
    exact F.ham_win ha hb (by omega) (by omega) (by omega) hP hR hU
  · obtain ⟨P, hP, hR, hU⟩ := high [[0, 0, 3, 2], [0, 0, 1, 0], [0, 3, 2, 0], [0, 1, 0, 0], [3, 2, 0, 0], [1, 0, 3, 2],
      [0, 0, 1, 0]] (T := 7) (win 4 2) (win 4 2) (by decide +kernel)
      ((t - 7) / 4)
    rw [show 7 + 4 * ((t - 7) / 4) = t by omega] at hP
    exact F.ham_win ha hb (by omega) (by omega) (by omega) hP hR hU

/-! ### One inner cycle -/

/-- With one inner cycle and three outer ones, when the outer step is a small part of the inner cycle: a window of four
rows, of which the first and the last are on the same outer cycle. -/
private theorem ham_one_three_small [NeZero n] (F : Frame a b 3 1 N V) (ha : a ≠ -a) (hb : b ≠ -b) (h2 : 2 ≤ V)
    (hN : 3 * V + 2 ≤ N) : (bicirculant {a} {0} {b}).IsHamiltonian := by
  let P : GridPattern := { drawn [[0, 0, 3, 2], [0, 0, 1, 0], [3, 2, 3, 2], [1, 0, 1, 0]] 4 (ofL [1, 2, 3, 0]) (ofL [3,
      0, 1, 2]) with
    τ := ofL [3, 1, 2, 0], τ' := ofL [3, 1, 2, 0] }
  have hP : P.Check ∧ Right P ∧ Top P := by decide +kernel
  have hab : a = (3 * V) • b := by rw [← F.rel, one_smul]
  have oA : addOrderOf a = N := by rw [F.ordA, one_mul]
  have nA : N • a = 0 := by rw [← oA]; exact addOrderOf_nsmul_eq_zero a
  have nB : (3 * N) • b = 0 := by rw [← F.ordB]; exact addOrderOf_nsmul_eq_zero b
  -- three steps of `b` are `u` steps of `a`
  obtain ⟨u, hu, hub⟩ : ∃ u < N, u • a = 3 • b := by
    have h3 : 3 • b ∈ AddSubgroup.zmultiples a := by rw [← F.idxA]; exact AddSubgroup.nsmul_index_mem _ b
    classical
    rw [mem_zmultiples_iff_mem_range_addOrderOf, Finset.mem_image] at h3
    obtain ⟨u, h4, h5⟩ := h3
    exact ⟨u, by rwa [Finset.mem_range, oA] at h4, h5⟩
  have note : ∀ c l, gridNote a b c l = (3 * V * c + l) • b := fun c l => by
    unfold gridNote; rw [hab, ← mul_smul, ← add_smul, mul_comm c]
  have eqb : ∀ {x y : ℕ}, x • b = y • b → x < 3 * N → y < 3 * N → x = y := fun h hx hy => by
    rw [nsmul_eq_nsmul_iff_modEq, F.ordB] at h; exact h.eq_of_lt_of_lt hx hy
  have eqa : ∀ {x y : ℕ}, x • a = y • a → x < N → y < N → x = y := fun h hx hy => by
    rw [nsmul_eq_nsmul_iff_modEq, oA] at h; exact h.eq_of_lt_of_lt hx hy
  have inj : ∀ c < 4, ∀ l < 4, ∀ c' < 4, ∀ l' < 4, gridNote a b c l = gridNote a b c' l' → c = c' ∧ l = l' :=
    fun c hc l hl c' hc' l' hl' h => by
      rw [note, note] at h
      interval_cases c <;> interval_cases c' <;> have := eqb h (by omega) (by omega) <;> omega
  have three : ∀ c, gridNote a b c 3 = (c + u) • a := fun c => by unfold gridNote; rw [← hub, ← add_smul]
  have zero : ∀ c, gridNote a b c 0 = c • a := fun c => by unfold gridNote; rw [zero_smul, add_zero]
  have u4 : 4 ≤ u := by
    by_contra h
    have := inj u (by omega) 0 (by omega) 0 (by omega) 3 (by omega) (by rw [zero, three, zero_add])
    omega
  have uN : u + 4 ≤ N := by
    by_contra h
    have := inj 0 (by omega) 0 (by omega) (N - u) (by omega) 3 (by omega)
      (by rw [zero, three, show N - u + u = N by omega, nA, zero_smul])
    omega
  have fA : ∀ {l l' : ℕ} {x y : ℕ}, x • a + l • b = y • a + l' • b → l % 3 = l' % 3 := fun h => F.row _ _ _ _ h
  refine (good_of_check hP.1).isHamiltonian ha hb ⟨inj, fun l hl => ?_, fun c hc => ?_, fun x => ?_, fun x => ?_,
    .inl fun l hl => ⟨hP.2.1 l hl, ?_⟩, .inl fun c hc => ⟨hP.2.2 c hc, ?_⟩⟩
  · change l < 4 at hl
    change ∃ j : ℕ, gridNote a b 3 l + (j + 1) • a = gridNote a b 0 (ofL [3, 1, 2, 0] l) ∧
      ∀ i < j, ∀ c < 4, ∀ l' < 4, gridNote a b 3 l + (i + 1) • a ≠ gridNote a b c l'
    have mid : ∀ l, 1 ≤ l → l ≤ 2 → ∃ j : ℕ, gridNote a b 3 l + (j + 1) • a = gridNote a b 0 l ∧
        ∀ i < j, ∀ c < 4, ∀ l' < 4, gridNote a b 3 l + (i + 1) • a ≠ gridNote a b c l' := fun l h3 h4 => by
      refine ⟨N - 4, ?_, fun i hi c hc l' hl' h => ?_⟩
      · unfold gridNote
        rw [add_right_comm, ← add_smul, show 3 + (N - 4 + 1) = N by omega, nA, zero_smul]
      · unfold gridNote at h
        rw [add_right_comm, ← add_smul] at h
        obtain rfl : l' = l := by have := fA h; omega
        have := eqa (add_right_cancel h) (by omega) (by omega)
        omega
    interval_cases l
    · refine ⟨u - 4, ?_, fun i hi c hc l' hl' h => ?_⟩
      · change _ = gridNote a b 0 3
        rw [zero, three, ← add_smul, show 3 + (u - 4 + 1) = 0 + u by omega]
      · rw [zero, ← add_smul] at h
        have h5 : l' = 0 ∨ l' = 3 := by
          have : 0 % 3 = l' % 3 := F.row (3 + (i + 1)) 0 c l' (by rw [zero_smul, add_zero]; exact h)
          omega
        rcases h5 with rfl | rfl
        · rw [zero] at h; have := eqa h (by omega) (by omega); omega
        · rw [three] at h; have := eqa h (by omega) (by omega); omega
    · exact mid 1 (by omega) (by omega)
    · exact mid 2 (by omega) (by omega)
    · refine ⟨N - u - 4, ?_, fun i hi c hc l' hl' h => ?_⟩
      · change _ = gridNote a b 0 0
        rw [zero, three, ← add_smul, show 3 + u + (N - u - 4 + 1) = N by omega, nA, zero_smul]
      · rw [three, ← add_smul] at h
        have h5 : l' = 0 ∨ l' = 3 := by
          have : 0 % 3 = l' % 3 := F.row (3 + u + (i + 1)) 0 c l' (by rw [zero_smul, add_zero]; exact h)
          omega
        rcases h5 with rfl | rfl
        · rw [zero] at h; have := eqa h (by omega) (by omega); omega
        · rw [three] at h; have := eqa h (by omega) (by omega); omega
  · change c < 4 at hc
    change ∃ j : ℕ, gridNote a b c 3 + (j + 1) • b = gridNote a b (ofL [1, 2, 3, 0] c) 0 ∧
      ∀ i < j, ∀ c' < 4, ∀ l < 4, gridNote a b c 3 + (i + 1) • b ≠ gridNote a b c' l
    rcases (by omega : c < 3 ∨ c = 3) with h3 | rfl
    · refine ⟨3 * V - 4, ?_, fun i hi c' hc' l hl h => ?_⟩
      · have : ofL [1, 2, 3, 0] c = c + 1 := by interval_cases c <;> rfl
        rw [this, note, note, ← add_smul]; congr 1; rw [mul_add]; omega
      · rw [note, note, ← add_smul] at h
        interval_cases c <;> interval_cases c' <;> have := eqb h (by omega) (by omega) <;> omega
    · refine ⟨3 * N - 9 * V - 4, ?_, fun i hi c' hc' l hl h => ?_⟩
      · change _ = gridNote a b 0 0
        rw [zero, note, ← add_smul, show 3 * V * 3 + 3 + (3 * N - 9 * V - 4 + 1) = 3 * N by omega, nB, zero_smul]
      · rw [note, note, ← add_smul] at h
        interval_cases c' <;> have := eqb h (by omega) (by omega) <;> omega
  · obtain ⟨i, j, hj, h⟩ := exists_grid F.span x
    obtain ⟨i', h'⟩ := back a x (j • b) i h
    rw [F.idxA] at hj
    exact ⟨i', 0, by change 0 < 4; omega, j, by change j < 4; omega, by rw [h']; unfold gridNote; rw [zero_smul,
        zero_add]⟩
  · obtain ⟨i, j, hj, h⟩ := exists_grid (a := b) (b := a) (by rw [Set.pair_comm]; exact F.span) x
    obtain ⟨i', h'⟩ := back b x (j • a) i h
    rw [F.idxB] at hj
    exact ⟨i', j, by change j < 4; omega, 0, by change 0 < 4; omega, by rw [h', zero]⟩
  · change l < 4 at hl; interval_cases l <;> decide
  · change c < 4 at hc; interval_cases c <;> decide

theorem isUnit_right [NeZero n] (F : Frame a b t 1 N V) : IsUnit b := by
  have h1 : AddSubgroup.zmultiples b = ⊤ := AddSubgroup.index_eq_one.1 F.idxB
  obtain ⟨i, hi⟩ := AddSubgroup.mem_zmultiples_iff.1 (h1 ▸ AddSubgroup.mem_top (1 : ZMod n))
  rw [zsmul_eq_mul, mul_comm] at hi
  exact IsUnit.of_mul_eq_one _ hi

/-- One inner cycle, up to the sign of the outer step. -/
private theorem ham_one_half [NeZero n] (F : Frame a b t 1 N V) (ha : a ≠ -a) (hb : b ≠ -b) (ho : t % 2 = 1)
    (h3 : 3 ≤ t)
    (hV : 2 * V < N) : (bicirculant {a} {0} {b}).IsHamiltonian := by
  have hN := F.two_le ha
  have hc := F.coprime
  have hV0 : 0 < V := by
    rcases Nat.eq_zero_or_pos V with rfl | h
    · rw [Nat.coprime_zero_left] at hc; omega
    · exact h
  have hV3 : 3 * V = N → V = 1 := fun h => by
    have : V ∣ 1 := by rw [← hc]; exact Nat.dvd_gcd dvd_rfl ⟨3, by omega⟩
    exact Nat.dvd_one.1 this
  have hab : a = (t * V) • b := by rw [← F.rel, one_smul]
  rcases (by omega : t = 3 ∨ 5 ≤ t) with rfl | h5
  · -- three outer cycles
    have hn : n = 3 * N := by rw [F.card, mul_one]
    have hu := F.isUnit_right
    refine if h24 : n < 24 then isHamiltonian_igraph_swap (F.size ha)
        (isHamiltonian_of_lt h24 hu ha fun h => ?_) else ?_
    · have := h.1; omega
    rcases (by omega : V = 1 ∨ (2 ≤ V ∧ 4 * V ≤ N) ∨ (2 ≤ V ∧ N < 4 * V)) with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine isHamiltonian_igraph_swap (F.size ha) (isHamiltonian_of_step_le_four (by omega) hu (k := 3) ?_ (by
        omega) (by omega)
        (by omega))
      rw [hab, nsmul_eq_mul]; push_cast; ring
    · exact F.ham_one_three_small ha hb h1 (by omega)
    · have fin : ∀ (ρ ρ' pos : List ℕ), ((drawn [[0, 0, 3, 2, 0, 0], [3, 2, 1, 0, 3, 2], [1, 0, 0, 0, 1,
        0]] 6 (ofL ρ) (ofL ρ')).Check ∧
          Right (drawn [[0, 0, 3, 2, 0, 0], [3, 2, 1, 0, 3, 2], [1, 0, 0, 0, 1,
              0]] 6 (ofL ρ) (ofL ρ')) ∧ Top (drawn [[0, 0, 3, 2, 0, 0], [3, 2, 1, 0, 3, 2], [1, 0, 0, 0, 1,
                  0]] 6 (ofL ρ) (ofL ρ'))) →
          (∀ c < 6, ofL ρ c < 6 ∧ ofL ρ' c < 6) →
          (∀ c < 6, ofL pos c < N ∧ (ofL pos c = c * V ∨ ofL pos c + N = c * V ∨ ofL pos c + 2 * N = c * V)) →
          (∀ c < 6, ∀ c' < 6, (ofL pos c < ofL pos (ofL ρ c) → ¬ (ofL pos c < ofL pos c' ∧ ofL pos c' < ofL pos
              (ofL ρ c))) ∧
            (ofL pos (ofL ρ c) ≤ ofL pos c → ¬ ofL pos c < ofL pos c' ∧ ¬ ofL pos c' < ofL pos (ofL ρ c))) →
          (bicirculant {a} {0} {b}).IsHamiltonian := fun ρ ρ' pos h1 h2 h3 h4 => by
        refine F.ham_pos ha hb (shape_drawn (T := 3) h1.1 rfl) (ofL pos) (by omega) (by omega) (fun c hc => ?_)
          (fun c hc => ⟨(h2 c hc).1, (h2 c hc).2, by omega, fun c' hc' _ => h4 c hc c' hc'⟩) (.inl h1.2)
        rw [Nat.div_one]; exact h3 c hc
      rcases (by omega : 3 * V < N ∨ (N < 3 * V ∧ 5 * V < 2 * N) ∨ 2 * N < 5 * V ∨ 5 * V = 2 * N) with h | ⟨h,
          h'⟩ | h | h
      · refine fin [4, 5, 3, 0, 1, 2] [3, 4, 5, 2, 0, 1] [0, V, 2 * V, 3 * V, 4 * V - N, 5 * V - N] (by
          decide +kernel) (by decide)
          (fun c hc => ?_) fun c hc c' hc' => ?_
        · interval_cases c <;> simp [ofL] <;> omega
        · interval_cases c <;> interval_cases c' <;> simp [ofL] <;> omega
      · refine fin [3, 4, 5, 1, 2, 0] [5, 3, 4, 0, 1, 2] [0, V, 2 * V, 3 * V - N, 4 * V - N, 5 * V - N] (by
          decide +kernel)
          (by decide) (fun c hc => ?_) fun c hc c' hc' => ?_
        · interval_cases c <;> simp [ofL] <;> omega
        · interval_cases c <;> interval_cases c' <;> simp [ofL] <;> omega
      · refine fin [5, 4, 0, 1, 2, 3] [2, 3, 4, 5, 1, 0] [0, V, 2 * V, 3 * V - N, 4 * V - N, 5 * V - 2 * N] (by
          decide +kernel)
          (by decide) (fun c hc => ?_) fun c hc c' hc' => ?_
        · interval_cases c <;> simp [ofL] <;> omega
        · interval_cases c <;> interval_cases c' <;> simp [ofL] <;> omega
      · -- `N = 5`: too few notes
        exfalso
        obtain ⟨w, rfl⟩ : 2 ∣ V := by omega
        obtain rfl : N = 5 * w := by omega
        have : w ∣ 1 := by rw [← hc]; exact Nat.dvd_gcd ⟨2, by ring⟩ ⟨5, by ring⟩
        have := Nat.dvd_one.1 this
        omega
  · rcases (by omega : N = 3 ∨ 4 ≤ N) with rfl | hN4
    · obtain rfl : V = 1 := by omega
      obtain ⟨P, hP⟩ := three_turn ((t - 5) / 2)
      rw [show 5 + 2 * ((t - 5) / 2) = t by omega] at hP
      have h3 : 3 • a = 0 := by rw [show 3 = 1 * 3 from rfl, ← F.ordA]; exact addOrderOf_nsmul_eq_zero a
      refine F.ham_pos ha hb hP (fun c => c) (by omega) (by omega) (fun c hc => ⟨by omega, by omega⟩)
        (fun c hc => by
          interval_cases c <;> refine ⟨by decide, by decide, by decide, fun c' hc' h => ?_⟩ <;> interval_cases c' <;>
            revert h <;> decide)
        (.inr ⟨rfl, fun c hc => ?_⟩)
      have h4 : t • b = 1 • a := by rw [F.rel, mul_one]
      rw [h4, ← add_smul]
      interval_cases c
      · exact h3.trans (zero_smul _ _).symm
      · rfl
      · rfl
    · have fin : ∀ (ρ ρ' pos : List ℕ), (∃ P, Shape P 4 t (ofL ρ) (ofL ρ') ∧ Right P ∧ Top P) →
          (∀ c < 4, ofL ρ c < 4 ∧ ofL ρ' c < 4) →
          (∀ c < 4, ofL pos c < N ∧ (ofL pos c = c * V ∨ ofL pos c + N = c * V)) →
          (∀ c < 4, ∀ c' < 4, (ofL pos c < ofL pos (ofL ρ c) → ¬ (ofL pos c < ofL pos c' ∧ ofL pos c' < ofL pos
              (ofL ρ c))) ∧
            (ofL pos (ofL ρ c) ≤ ofL pos c → ¬ ofL pos c < ofL pos c' ∧ ¬ ofL pos c' < ofL pos (ofL ρ c))) →
          (bicirculant {a} {0} {b}).IsHamiltonian := fun ρ ρ' pos ⟨P, h1, h1'⟩ h2 h3 h4 => by
        refine F.ham_pos ha hb h1 (ofL pos) (by omega) (by omega) (fun c hc => ?_)
          (fun c hc => ⟨(h2 c hc).1, (h2 c hc).2, by omega, fun c' hc' _ => h4 c hc c' hc'⟩) (.inl h1')
        rw [Nat.div_one]
        obtain ⟨h5, h6 | h6⟩ := h3 c hc
        · exact ⟨h5, .inl h6⟩
        · exact ⟨h5, .inr (.inl h6)⟩
      rcases lt_trichotomy (3 * V) N with h | h | h
      · refine fin [1, 2, 3, 0] [3, 0, 1, 2] [0, V, 2 * V, 3 * V] ?_ (by decide) (fun c hc => ?_) fun c hc c' hc' => ?_
        · rcases (by omega : t % 4 = 1 ∨ (7 ≤ t ∧ t % 4 = 3)) with h' | ⟨h', h''⟩
          · have := high [[0, 0, 3, 2], [0, 0, 1, 0], [3, 2, 0, 0], [1, 0, 3, 2], [0, 0, 1, 0]] (T := 5) (ofL [1, 2, 3,
              0]) (ofL [3, 0, 1, 2]) (by decide +kernel) ((t - 5) / 4)
            rwa [show 5 + 4 * ((t - 5) / 4) = t by omega] at this
          · have := high [[0, 0, 3, 2], [0, 0, 1, 0], [3, 2, 0, 0], [1, 0, 3, 2], [3, 2, 1, 0], [1, 0, 3, 2], [0, 0, 1,
              0]] (T := 7) (ofL [1, 2, 3, 0]) (ofL [3, 0, 1, 2]) (by decide +kernel)
              ((t - 7) / 4)
            rwa [show 7 + 4 * ((t - 7) / 4) = t by omega] at this
        · interval_cases c <;> simp [ofL] <;> omega
        · interval_cases c <;> interval_cases c' <;> simp [ofL] <;> omega
      · have := hV3 h; omega
      · refine fin [3, 2, 0, 1] [2, 3, 1, 0] [0, V, 2 * V, 3 * V - N] ?_ (by
          decide) (fun c hc => ?_) fun c hc c' hc' => ?_
        · rcases (by omega : t % 4 = 1 ∨ (7 ≤ t ∧ t % 4 = 3)) with h' | ⟨h', h''⟩
          · have := high [[0, 0, 3, 2], [3, 2, 1, 0], [1, 0, 0, 0], [0, 3, 2, 0], [0, 1, 0, 0]] (T := 5) (ofL [3, 2, 0,
              1]) (ofL [2, 3, 1, 0]) (by decide +kernel) ((t - 5) / 4)
            rwa [show 5 + 4 * ((t - 5) / 4) = t by omega] at this
          · have := high [[0, 0, 3, 2], [0, 0, 1, 0], [0, 3, 2, 0], [0, 1, 0, 0], [3, 2, 0, 0], [1, 0, 3, 2], [0, 0, 1,
              0]] (T := 7) (ofL [3, 2, 0, 1]) (ofL [2, 3, 1, 0]) (by decide +kernel)
              ((t - 7) / 4)
            rwa [show 7 + 4 * ((t - 7) / 4) = t by omega] at this
        · interval_cases c <;> simp [ofL] <;> omega
        · interval_cases c <;> interval_cases c' <;> simp [ofL] <;> omega

private theorem ham_one [NeZero n] (F : Frame a b t 1 N V) (ha : a ≠ -a) (hb : b ≠ -b) (ho : t % 2 = 1) (h3 : 3 ≤ t) :
    (bicirculant {a} {0} {b}).IsHamiltonian := by
  have hN := F.two_le ha
  have hc := F.coprime
  rcases lt_trichotomy (2 * V) N with h | h | h
  · exact F.ham_one_half ha hb ho h3 h
  · have : V ∣ 1 := by rw [← hc]; exact Nat.dvd_gcd dvd_rfl ⟨2, by omega⟩
    have := Nat.dvd_one.1 this
    omega
  · -- the other sign
    have hs : AddSubgroup.closure {-a, b} = ⊤ := by
      rw [eq_top_iff, ← F.span, AddSubgroup.closure_le]
      rintro x (rfl | rfl)
      · rw [← neg_neg x]
        exact neg_mem (AddSubgroup.subset_closure (by simp))
      · exact AddSubgroup.subset_closure (by simp)
    obtain ⟨N', V', F'⟩ := exists_frame hs
    rw [AddSubgroup.zmultiples_neg, F.idxA, F.idxB] at F'
    obtain rfl := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos F.posT F.posT') (F.card.symm.trans F'.card)
    have h1 : (t * (V + V')) • b = 0 := by
      rw [mul_add, add_smul, ← F.rel, ← F'.rel, one_smul, one_smul, add_neg_cancel]
    have h2 := addOrderOf_dvd_of_nsmul_eq_zero h1
    rw [F.ordB] at h2
    obtain ⟨k, hk⟩ := Nat.dvd_of_mul_dvd_mul_left F.posT h2
    have h4 := F.lt
    have h5 := F'.lt
    have h6 : k = 1 := by
      have h7 : k < 2 := by by_contra h'; have := Nat.mul_le_mul_left N (by omega : 2 ≤ k); omega
      have h8 : k ≠ 0 := by rintro rfl; omega
      omega
    subst h6
    have := F'.ham_one_half (fun h => ha (by rw [neg_neg] at h; exact h.symm)) hb ho h3 (by omega)
    rwa [bicirculant_neg_left] at this

/-! ### Three outer cycles -/

private theorem ham_three [NeZero n] (F : Frame a b 3 t' N V) (ha : a ≠ -a) (hb : b ≠ -b) (h4 : 4 ≤ t') :
    (bicirculant {a} {0} {b}).IsHamiltonian := by
  have hN := F.posN
  by_cases h0 : t' % 4 = 0
  · have h : (drawn [[0, 0, 3, 2], [3, 2, 1, 0], [1, 0, 0, 0]] 4 id id).Check ∧ Right (drawn [[0, 0, 3, 2], [3, 2, 1,
      0], [1, 0, 0, 0]] 4 id id) ∧
        Top (drawn [[0, 0, 3, 2], [3, 2, 1, 0], [1, 0, 0, 0]] 4 id id) ∧ ColPair (drawn [[0, 0, 3, 2], [3, 2, 1, 0], [1,
            0, 0, 0]] 4 id id) 0 1 := by decide +kernel
    obtain ⟨P, hP, -, hR, hU⟩ := (shape_drawn (T := 3) h.1 rfl).wide (R
        := fun _ => id) h.2.2.2 (fun _ c _ => conj_id 0 c)
      ((t' - 4) / 4)
    rw [show 4 + 4 * ((t' - 4) / 4) = t' by omega] at hP
    exact F.ham_eq ha hb hP (.inl ⟨hR h.2.1, hU h.2.2.1⟩)
  rcases (by omega : N = 1 ∨ 2 ≤ N) with rfl | hN2
  · -- the inner cycles are triangles: exchange the two copies
    obtain ⟨V', F'⟩ := F.swap
    refine isHamiltonian_igraph_swap (F.size ha) ?_
    rcases (by omega : t' % 4 = 2 ∨ t' % 2 = 1) with h | h
    · obtain ⟨P, hP⟩ := three_even ((t' - 6) / 4)
      rw [show 6 + 4 * ((t' - 6) / 4) = t' by omega] at hP
      exact F'.ham_eq hb ha hP (.inr rfl)
    · obtain ⟨P, hP⟩ := three_odd ((t' - 5) / 2)
      rw [show 5 + 2 * ((t' - 5) / 2) = t' by omega] at hP
      exact F'.ham_eq hb ha hP (.inr rfl)
  rcases (by omega : t' % 4 = 1 ∨ t' % 4 = 2 ∨ t' % 4 = 3) with h | h | h
  · obtain ⟨P, hP, hR, hU⟩ := broad8x5 ((t' - 5) / 4)
    rw [show 5 + 4 * ((t' - 5) / 4) = t' by omega] at hP
    exact F.ham_win ha hb (by omega) (by omega) hN2 hP hR hU
  · obtain ⟨P, hP, hR, hU⟩ := broad8x6 ((t' - 6) / 4)
    rw [show 6 + 4 * ((t' - 6) / 4) = t' by omega] at hP
    exact F.ham_win ha hb (by omega) (by omega) hN2 hP hR hU
  · rcases (by omega : t' = 3 ∨ 7 ≤ t') with h' | h'
    · omega
    obtain ⟨P, hP, hR, hU⟩ := broad11x7 ((t' - 7) / 4)
    rw [show 7 + 4 * ((t' - 7) / 4) = t' by omega] at hP
    exact F.ham_win ha hb (by omega) (by omega) hN2 hP hR hU

end Frame

/-- **An odd number of outer cycles, at least three.** -/
theorem isHamiltonian_of_odd_index [NeZero n] (hab : AddSubgroup.closure {a, b} = ⊤) (ha : a ≠ -a) (hb : b ≠ -b)
    (ho : Odd (AddSubgroup.zmultiples a).index) (h1 : (AddSubgroup.zmultiples a).index ≠ 1) :
    (bicirculant {a} {0} {b}).IsHamiltonian := by
  obtain ⟨N, V, F⟩ := exists_frame hab
  generalize (AddSubgroup.zmultiples a).index = t at *
  generalize (AddSubgroup.zmultiples b).index = t' at *
  have ho' := Nat.odd_iff.1 ho
  have ht' := F.posT'
  rcases (by omega : t' = 1 ∨ t' = 2 ∨ t' = 3 ∨ 4 ≤ t') with rfl | rfl | rfl | h4
  · exact F.ham_one ha hb ho' (by omega)
  · exact F.ham_two ha hb ho' (by omega)
  · have h3 : t ≠ 3 := by rintro rfl; exact absurd F.cop (by decide)
    obtain ⟨V', F'⟩ := F.swap
    exact isHamiltonian_igraph_swap (F.size ha) (F'.ham_three hb ha (by omega))
  · rcases (by omega : t = 3 ∨ 5 ≤ t) with rfl | h5
    · exact F.ham_three ha hb h4
    · exact F.ham_big ha hb ho' h5 h4

end SimpleGraph
