module

public import MusicConjectures.Paths.FibreSwitches

/-!
# The three tours of a lifted decomposition

The places of a tour of `n` fibres are `f i k`, the place `k` (one of `0`, `a`, `b`, `a + b`) of
the fibre `i`, and `f (i + n) k` is `f i k` moved by `h`. A switch in the gap `i`, between the
fibres `i` and `i + 1`, is along `a` (`false`) or along `b` (`true`) and takes the two places
with one label.

* `Wheel.one_long`: switches in the first `m` gaps, along `a` and `b` in turn, `m` odd, leave
  the tour in one piece when the last label fits the first one.
* `Wheel.one_switch`: when `h` is not 0, one switch along another direction joins the two lifts.
* `Wheel.three_switches`: when `h` is 0, three switches join the four lifts.
-/

@[expose] public section

namespace FibreSwitches

open TurnBlocks

universe v

/-- The label of a place that a switch along `t` keeps. -/
def label (t : Bool) (k : Fin 4) : Bool :=
  bif t then decide (k = 1 ∨ k = 3) else decide (k = 2 ∨ k = 3)

/-- The number of `a` or `b`. -/
def turnBy (t : Bool) : Fin 4 := bif t then 2 else 1

/-- The place with the label `y` along `a` and the label `x` along `b`. -/
def cell (x y : Bool) : Fin 4 := bif x then (bif y then 3 else 1) else (bif y then 2 else 0)

theorem label_cell (x y : Bool) : label true (cell x y) = x ∧ label false (cell x y) = y := by
  decide +revert

theorem cell_label (k : Fin 4) : cell (label true k) (label false k) = k := by decide +revert

theorem label_plus (t : Bool) (h k : Fin 4) : label t (plus h k) = (label t h ^^ label t k) := by
  decide +revert

theorem plus_zero : ∀ k, plus 0 k = k := by decide

theorem plus_diff : ∀ k l, plus (plus k l) k = l := by decide

theorem plus_twice : ∀ h k, plus h (plus h k) = k := by decide

theorem plus_right_zero : ∀ k, plus k 0 = k := by decide

theorem label_turnBy (t : Bool) : label t (turnBy t) = false := by decide +revert

/-- The place with the label `l` along `t` and the label `z` along the other direction. -/
def spin (t z l : Bool) : Fin 4 := bif t then cell l z else cell z l

theorem label_spin (t z l : Bool) : label t (spin t z l) = l := by decide +revert

theorem spin_label (t : Bool) (k : Fin 4) : spin t (label (!t) k) (label t k) = k := by
  decide +revert

theorem spin_not (t z l : Bool) : spin (!t) z l = spin t l z := by decide +revert

theorem spin_turn (t z l : Bool) : plus (turnBy t) (spin t z l) = spin t (!z) l := by
  decide +revert

theorem parity_succ (i : ℕ) : decide ((i + 1) % 2 = 1) = !decide (i % 2 = 1) := by
  by_cases h : i % 2 = 1
  · have : ¬ (i + 1) % 2 = 1 := by omega
    simp [h, this]
  · have : (i + 1) % 2 = 1 := by omega
    simp [h, this]

/-- The switches of a run: along `a` and `b` in turn, with the labels `τ`. -/
def run (m : ℕ) (τ : ℕ → Bool) (i : ℕ) (t l : Bool) : Bool :=
  decide (i < m ∧ t = decide (i % 2 = 1) ∧ l = τ i)

theorem same_or_not (x y : Bool) : x = y ∨ x = !y := by decide +revert

variable {A : Type v} [AddCommGroup A] {a b : A}

theorem spot_turnBy (t : Bool) : spot a b (turnBy t) = along a b t := by cases t <;> rfl

/-- A tour of `n` fibres, lifted. -/
structure Wheel (a b : A) (n : ℕ) (P : Equiv.Perm A) (f : ℕ → Fin 4 → A) (h : Fin 4) : Prop where
  pos : 0 < n
  bij : Function.Bijective fun z : Fin n × Fin 4 => f z.1 z.2
  turn : ∀ i k, f (i + n) k = f i (plus h k)
  step : ∀ i k, P (f i k) = f (i + 1) k
  add : ∀ i k v, f i (plus v k) = f i k + spot a b v

namespace Wheel

variable {n : ℕ} {P : Equiv.Perm A} {f : ℕ → Fin 4 → A} {h : Fin 4}

/-- The table of the switches: `D i t l` for the gap `i`, the direction `t` and the label `l`. -/
noncomputable def mark (W : Wheel a b n P f h) (D : ℕ → Bool → Bool → Bool) (t : Bool) (z : A) :
    Bool :=
  let q := (Equiv.ofBijective _ W.bij).symm z
  D q.1 t (label t q.2)

variable (W : Wheel a b n P f h) (D : ℕ → Bool → Bool → Bool)

include W

theorem mark_at {i : ℕ} (hi : i < n) (t : Bool) (k : Fin 4) :
    W.mark D t (f i k) = D i t (label t k) := by
  have : (Equiv.ofBijective _ W.bij).symm (f i k) = (⟨i, hi⟩, k) :=
    (Equiv.ofBijective _ W.bij).symm_apply_eq.2 rfl
  simp [mark, this]

theorem exists_at (z : A) : ∃ i < n, ∃ k, z = f i k := by
  obtain ⟨⟨i, k⟩, rfl⟩ := W.bij.2 z
  exact ⟨i, i.2, k, rfl⟩

theorem comm (z : A) (v : Fin 4) :
    P (z + spot a b v) = P z + spot a b v := by
  obtain ⟨i, -, k, rfl⟩ := W.exists_at z
  rw [← W.add, W.step, W.step, W.add]

theorem back (i : ℕ) (k : Fin 4) : P.symm (f (i + 1) k) = f i k := by
  rw [Equiv.symm_apply_eq, W.step]

theorem along_eq (i : ℕ) (k : Fin 4) (t : Bool) :
    f i k + along a b t = f i (plus (turnBy t) k) := by rw [W.add, spot_turnBy]

theorem mark_symm (t : Bool) (z : A) : W.mark D t (z + along a b t) = W.mark D t z := by
  obtain ⟨i, hi, k, rfl⟩ := W.exists_at z
  rw [W.along_eq, W.mark_at D hi, W.mark_at D hi, label_plus, label_turnBy, Bool.false_xor]

/-- What a property keeps along the edges of the colour of the tour. -/
structure Keeps (F : A → Bool) : Prop where
  go : ∀ z, W.mark D false z = false → W.mark D true z = false → F (P z) = F z
  low : ∀ t z, W.mark D t z = true → F (z + along a b t) = F z
  high : ∀ t z, W.mark D t z = true → F (P (z + along a b t)) = F (P z)

variable {W D} {F : A → Bool}

theorem Keeps.go_at (K : W.Keeps D F) {i : ℕ} (hi : i < n) {k : Fin 4}
    (h1 : ∀ t, D i t (label t k) = false) : F (f (i + 1) k) = F (f i k) := by
  rw [← W.step]
  exact K.go _ (by rw [W.mark_at D hi, h1]) (by rw [W.mark_at D hi, h1])

theorem Keeps.low_at (K : W.Keeps D F) {i : ℕ} (hi : i < n) {t : Bool} {k : Fin 4}
    (h1 : D i t (label t k) = true) : F (f i (plus (turnBy t) k)) = F (f i k) := by
  rw [← W.along_eq]
  exact K.low t _ (by rw [W.mark_at D hi, h1])

theorem Keeps.high_at (K : W.Keeps D F) {i : ℕ} (hi : i < n) {t : Bool} {k : Fin 4}
    (h1 : D i t (label t k) = true) :
    F (f (i + 1) (plus (turnBy t) k)) = F (f (i + 1) k) := by
  rw [← W.step, ← W.along_eq, ← W.step]
  exact K.high t _ (by rw [W.mark_at D hi, h1])

/-- The places of one strand from one gap to a later one. -/
theorem Keeps.walk (K : W.Keeps D F) {k : Fin 4} {i : ℕ} : ∀ {j : ℕ}, i ≤ j → j ≤ n →
    (∀ l, i ≤ l → l < j → ∀ t, D l t (label t k) = false) → F (f j k) = F (f i k) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ j hj ih =>
    intro h1 h2
    rw [K.go_at (by omega) (h2 j hj (by omega)), ih (by omega) fun l h3 h4 => h2 l h3 (by omega)]

/-! ### One long run of switches -/

/-- After each switch: two places in one piece, and the two others lead back to the first fibre. -/
theorem Keeps.run_state {m : ℕ} {τ : ℕ → Bool} (K : W.Keeps (run m τ) F) (hm : m ≤ n) (i : ℕ)
    (hi : i < m) :
    (∀ z, F (f (i + 1) (spin (decide (i % 2 = 1)) z (!τ i))) =
      F (f 0 (cell (z ^^ τ 0 ^^ τ i) (!τ 0)))) ∧
    (∀ z z', F (f (i + 1) (spin (decide (i % 2 = 1)) z (τ i))) =
      F (f (i + 1) (spin (decide (i % 2 = 1)) z' (τ i)))) ∧
    ∀ i' ≤ i, ∀ k, (∃ x, F (f i' k) = F (f 0 (cell x (!τ 0)))) ∨
      F (f i' k) = F (f 0 (cell false (τ 0))) := by
  have cup : ∀ i < m, ∀ z z', F (f (i + 1) (spin (decide (i % 2 = 1)) z (τ i))) =
      F (f (i + 1) (spin (decide (i % 2 = 1)) z' (τ i))) := by
    intro i hi z z'
    have h1 := K.high_at (i := i) (by omega) (t := decide (i % 2 = 1))
      (k := spin (decide (i % 2 = 1)) z (τ i)) (by simp [run, hi, label_spin])
    rw [spin_turn] at h1
    rcases same_or_not z' z with rfl | rfl
    exacts [rfl, h1.symm]
  have low : ∀ i < m, ∀ z z', F (f i (spin (decide (i % 2 = 1)) z (τ i))) =
      F (f i (spin (decide (i % 2 = 1)) z' (τ i))) := by
    intro i hi z z'
    have h1 := K.low_at (i := i) (by omega) (t := decide (i % 2 = 1))
      (k := spin (decide (i % 2 = 1)) z (τ i)) (by simp [run, hi, label_spin])
    rw [spin_turn] at h1
    rcases same_or_not z' z with rfl | rfl
    exacts [rfl, h1.symm]
  have go : ∀ i < m, ∀ z, F (f (i + 1) (spin (decide (i % 2 = 1)) z (!τ i))) =
      F (f i (spin (decide (i % 2 = 1)) z (!τ i))) := by
    intro i hi z
    refine K.go_at (by omega) fun t => ?_
    simp only [run, decide_eq_false_iff_not, not_and]
    rintro - rfl
    rw [label_spin]
    simp
  induction i with
  | zero =>
    refine ⟨fun z => ?_, cup 0 hi, fun i' h0 k => ?_⟩
    · rw [go 0 hi, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      rfl
    · obtain rfl : i' = 0 := by omega
      by_cases e : label false k = τ 0
      · right
        have := low 0 hi (label true k) false
        rw [← e] at this ⊢
        exact (congrArg (fun k => F (f 0 k)) (cell_label k)).symm.trans this
      · left
        refine ⟨label true k, ?_⟩
        rw [← Bool.eq_not.2 e, cell_label]
  | succ i ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have g1 := go (i + 1) hi
    have g2 := low (i + 1) hi
    have g3 := cup (i + 1) hi
    rw [parity_succ] at g1 g2 g3 ⊢
    simp only [spin_not] at g1 g2 g3 ⊢
    set t := decide (i % 2 = 1)
    -- the two places in one piece lead back too
    have key : ∀ z, F (f (i + 1) (spin t z (τ i))) =
        F (f 0 (cell (τ (i + 1) ^^ τ 0 ^^ τ i) (!τ 0))) := by
      intro z
      rw [h2 z (τ (i + 1)), ← h1]
      exact g2 _ _
    refine ⟨fun z => ?_, g3, fun i' h0 k => ?_⟩
    · rw [g1]
      rcases same_or_not z (τ i) with rfl | rfl
      · rw [key]
        congr 3
        cases τ i <;> cases τ (i + 1) <;> cases τ 0 <;> rfl
      · rw [h1]
        congr 3
        cases τ i <;> cases τ (i + 1) <;> cases τ 0 <;> rfl
    · rcases h0.lt_or_eq with h0 | rfl
      · exact h3 i' (by omega) k
      · left
        rw [← spin_label t k]
        rcases same_or_not (label t k) (τ i) with e | e
        · rw [e, key]
          exact ⟨_, rfl⟩
        · rw [e, h1]
          exact ⟨_, rfl⟩

/-- **A run of switches leaves the tour in one piece.** -/
theorem Keeps.one_long {m : ℕ} {τ : ℕ → Bool} (K : W.Keeps (run m τ) F) (hm : m ≤ n)
    (odd : m % 2 = 1) (last : (!τ (m - 1)) = (label false h ^^ τ 0)) (z z' : A) : F z = F z' := by
  obtain ⟨h1, h2, h3⟩ := K.run_state hm (m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega, show decide ((m - 1) % 2 = 1) = false by simp; omega] at h1 h2
  have far : ∀ i, m ≤ i → i ≤ n → ∀ k, F (f i k) = F (f m k) := fun i h4 h5 k =>
    K.walk h4 h5 fun l h6 _ t => by
      simp only [run, decide_eq_false_iff_not, not_and]
      omega
  have close : ∀ k, F (f m k) = F (f 0 (plus h k)) := fun k => by
    rw [← far n hm le_rfl, ← W.turn, Nat.zero_add]
  have cupAt : ∀ x, F (f 0 (cell x (τ 0))) = F (f 0 (cell false (τ 0))) := fun x => by
    rcases h3 0 (by omega) (cell x (τ 0)) with ⟨y, e⟩ | e
    · have := K.low_at (i := 0) W.pos (t := false) (k := cell x (τ 0))
        (by simp [run, label_cell]; omega)
      cases x
      · rfl
      · rw [← this]
        congr 2
        cases τ 0 <;> decide
    · exact e
  -- every place that leads back is in the piece of the first switch
  have all : ∀ x, F (f 0 (cell x (!τ 0))) = F (f 0 (cell false (τ 0))) := fun x => by
    have h4 := h1 (x ^^ τ 0 ^^ τ (m - 1))
    rw [close] at h4
    have e1 : (x ^^ τ 0 ^^ τ (m - 1) ^^ τ 0 ^^ τ (m - 1)) = x := by
      cases x <;> cases τ 0 <;> cases τ (m - 1) <;> rfl
    rw [e1] at h4
    rw [← h4, ← cell_label (plus h _), label_plus false, last]
    change F (f 0 (cell _ (label false h ^^ label false (cell _ _)))) = _
    rw [(label_cell _ _).2, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    exact cupAt _
  have base : ∀ i ≤ n, ∀ k, F (f i k) = F (f 0 (cell false (τ 0))) := by
    intro i hi k
    have zero : ∀ k, F (f 0 k) = F (f 0 (cell false (τ 0))) := fun k => by
      rcases h3 0 (by omega) k with ⟨x, e⟩ | e
      exacts [e.trans (all x), e]
    rcases Nat.lt_or_ge (m - 1) i with h4 | h4
    · rw [far i (by omega) hi, close, zero]
    · rcases h3 i h4 k with ⟨x, e⟩ | e
      exacts [e.trans (all x), e]
  obtain ⟨i, hi, k, rfl⟩ := W.exists_at z
  obtain ⟨j, hj, l, rfl⟩ := W.exists_at z'
  rw [base i hi.le, base j hj.le]

/-! ### One switch, or three -/

/-- One switch, in the gap `j`. -/
def one (j : ℕ) (T x : Bool) (i : ℕ) (t l : Bool) : Bool := decide (i = j ∧ t = T ∧ l = x)

omit W in
theorem one_table : ∀ (u : Fin 4 → Bool) (h : Fin 4) (T x : Bool), h ≠ 0 → h ≠ turnBy T →
    (∀ k, label T k = x → u (plus (turnBy T) k) = u k) →
    (∀ k, label T k = !x → u (plus h k) = u k) → ∀ k, u k = u 0 := by
  decide +kernel

/-- **One switch joins the two lifts** of a tour that closes at `h`, when `h` is neither 0 nor the
direction of the switch. -/
theorem Keeps.one_switch {j : ℕ} {T x : Bool} (K : W.Keeps (one j T x) F) (hj : j < n)
    (h0 : h ≠ 0) (hT : h ≠ turnBy T) (z z' : A) : F z = F z' := by
  have off : ∀ l, l ≠ j → ∀ k t, one j T x l t (label t k) = false := fun l hl k t => by
    simp [one, hl]
  have low : ∀ i ≤ j, ∀ k, F (f j k) = F (f i k) := fun i hi k =>
    K.walk hi hj.le fun l _ h2 => off l (by omega) k
  have high : ∀ i, j + 1 ≤ i → i ≤ n → ∀ k, F (f i k) = F (f (j + 1) k) := fun i hi h2 k =>
    K.walk hi h2 fun l h3 _ => off l (by omega) k
  have close : ∀ k, F (f (j + 1) k) = F (f j (plus h k)) := fun k => by
    rw [← high n (by omega) le_rfl, low 0 (by omega), ← W.turn, Nat.zero_add]
  have all := one_table (fun k => F (f j k)) h T x h0 hT
    (fun k hk => K.low_at hj (by simp [one, hk]))
    (fun k hk => by
      rw [← close]
      refine K.go_at hj fun t => ?_
      simp only [one, decide_eq_false_iff_not, not_and]
      rintro - rfl
      rw [hk]
      simp)
  have base : ∀ i < n, ∀ k, F (f i k) = F (f j 0) := by
    intro i hi k
    rcases Nat.lt_or_ge j i with h1 | h1
    · rw [high i h1 hi.le, close]
      exact all _
    · rw [← low i h1]
      exact all _
  obtain ⟨i, hi, k, rfl⟩ := W.exists_at z
  obtain ⟨i', hi', k', rfl⟩ := W.exists_at z'
  rw [base i hi, base i' hi']

/-- Three switches: two along `b` with different labels, and one along `a`. -/
def three (j₁ j₂ j₃ : ℕ) (x y : Bool) (i : ℕ) (t l : Bool) : Bool :=
  decide ((i = j₁ ∧ t = true ∧ l = x) ∨ (i = j₂ ∧ t = true ∧ l = !x) ∨ (i = j₃ ∧ t = false ∧ l = y))

/-- Once round, from after the gap `i` to before the gap `j`, on a strand that no other switch
takes. -/
theorem Keeps.round_ (K : W.Keeps D F) (h0 : h = 0) {i j : ℕ} (hi : i < n) (hj : j < n) {k : Fin 4}
    (off : ∀ l, l ≠ i → l ≠ j → ∀ t, D l t (label t k) = false) :
    F (f (i + 1) k) = F (f j k) := by
  have turn : f n k = f 0 k := by
    have := W.turn 0 k
    rw [Nat.zero_add, h0] at this
    rwa [plus_zero] at this
  rcases Nat.lt_or_ge i j with h1 | h1
  · exact (K.walk h1 hj.le fun l _ _ => off l (by omega) (by omega)).symm
  · rw [← K.walk (show i + 1 ≤ n from hi) le_rfl fun l _ _ => off l (by omega) (by omega), turn,
      K.walk (Nat.zero_le j) hj.le fun l _ _ => off l (by omega) (by omega)]

/-- **Three switches join the four lifts** of a tour that closes at 0. -/
theorem Keeps.three_switches {j₁ j₂ j₃ : ℕ} {x y : Bool} (K : W.Keeps (three j₁ j₂ j₃ x y) F)
    (h0 : h = 0) (h1 : j₁ < n) (h2 : j₂ < n) (h3 : j₃ < n) (z z' : A) : F z = F z' := by
  have eb : ∀ x y, plus (turnBy true) (cell x y) = cell x (!y) := by decide
  have ea : ∀ x y, plus (turnBy false) (cell x y) = cell (!x) y := by decide
  have flip : ∀ {u : Bool → Bool}, u (!y) = u y → ∀ v, u v = u y := fun {u} e v => by
    rcases same_or_not v y with rfl | rfl
    exacts [rfl, e]
  have flip' : ∀ {u : Bool → Bool}, u (!x) = u x → ∀ v, u v = u x := fun {u} e v => by
    rcases same_or_not v x with rfl | rfl
    exacts [rfl, e]
  -- the two places of each switch, before and after
  have a1 := flip (u := fun v => F (f j₁ (cell x v))) (by
    rw [← eb]; exact K.low_at h1 (by simp [three, label_cell]))
  have b1 := flip (u := fun v => F (f (j₁ + 1) (cell x v))) (by
    rw [← eb]; exact K.high_at h1 (by simp [three, label_cell]))
  have a2 := flip (u := fun v => F (f j₂ (cell (!x) v))) (by
    rw [← eb]; exact K.low_at h2 (by simp [three, label_cell]))
  have b2 := flip (u := fun v => F (f (j₂ + 1) (cell (!x) v))) (by
    rw [← eb]; exact K.high_at h2 (by simp [three, label_cell]))
  have a3 := flip' (u := fun v => F (f j₃ (cell v y))) (by
    rw [← ea]; exact K.low_at h3 (by simp [three, label_cell]))
  have b3 := flip' (u := fun v => F (f (j₃ + 1) (cell v y))) (by
    rw [← ea]; exact K.high_at h3 (by simp [three, label_cell]))
  -- the strands from one switch to the next
  have s1 : F (f (j₁ + 1) (cell x (!y))) = F (f j₁ (cell x (!y))) :=
    K.round_ h0 h1 h1 fun l h4 _ t => by cases t <;> simp [three, label_cell, h4]
  have s2 : F (f (j₂ + 1) (cell (!x) (!y))) = F (f j₂ (cell (!x) (!y))) :=
    K.round_ h0 h2 h2 fun l h4 _ t => by cases t <;> simp [three, label_cell, h4]
  have s3 : F (f (j₁ + 1) (cell x y)) = F (f j₃ (cell x y)) :=
    K.round_ h0 h1 h3 fun l h4 h5 t => by cases t <;> simp [three, label_cell, h4, h5]
  have s4 : F (f (j₂ + 1) (cell (!x) y)) = F (f j₃ (cell (!x) y)) :=
    K.round_ h0 h2 h3 fun l h4 h5 t => by cases t <;> simp [three, label_cell, h4, h5]
  have s5 : F (f (j₃ + 1) (cell x y)) = F (f j₁ (cell x y)) :=
    K.round_ h0 h3 h1 fun l h4 h5 t => by cases t <;> simp [three, label_cell, h4, h5]
  set c := F (f j₁ (cell x y))
  have e1 : F (f (j₁ + 1) (cell x y)) = c := by rw [← b1 (!y), s1, a1]
  have e3 : F (f j₃ (cell x y)) = c := s3.symm.trans e1
  have e2' : F (f (j₂ + 1) (cell (!x) y)) = c := by rw [s4, a3, e3]
  have e2 : F (f j₂ (cell (!x) y)) = c := by rw [← a2 (!y), ← s2, b2, e2']
  -- a gap changes nothing, or has this value on both sides
  have gap : ∀ i < n, ∀ k, F (f (i + 1) k) = F (f i k) ∨
      (F (f (i + 1) k) = c ∧ F (f i k) = c) := by
    intro i hi k
    by_cases h4 : ∀ t, three j₁ j₂ j₃ x y i t (label t k) = false
    · exact Or.inl (K.go_at hi h4)
    · right
      obtain ⟨t, h4⟩ := not_forall.1 h4
      rw [Bool.not_eq_false] at h4
      simp only [three, decide_eq_true_eq] at h4
      rw [← cell_label k]
      rcases h4 with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;> rw [e]
      · exact ⟨(b1 _).trans e1, a1 _⟩
      · exact ⟨(b2 _).trans e2', (a2 _).trans e2⟩
      · exact ⟨(b3 _).trans s5, (a3 _).trans e3⟩
  have up : ∀ i ≤ n, ∀ k, F (f i k) = c → ∀ j, i ≤ j → j ≤ n → F (f j k) = c := by
    intro i _ k h4 j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => h4
    | succ j hj ih =>
      intro h5
      rcases gap j (by omega) k with e | e
      exacts [e.trans (ih (by omega)), e.1]
  have zero : ∀ k, F (f 0 k) = c := by
    intro k
    have : F (f n k) = c := by
      rw [← cell_label k]
      rcases same_or_not (label true k) x with e | e <;> rw [e]
      · exact up j₁ h1.le _ (a1 _) n h1.le le_rfl
      · exact up j₂ h2.le _ ((a2 _).trans e2) n h2.le le_rfl
    have turn := W.turn 0 k
    rw [Nat.zero_add, h0, plus_zero] at turn
    rw [← this, turn]
  obtain ⟨i, hi, k, rfl⟩ := W.exists_at z
  obtain ⟨i', hi', k', rfl⟩ := W.exists_at z'
  rw [up 0 (by omega) k (zero k) i (by omega) hi.le,
    up 0 (by omega) k' (zero k') i' (by omega) hi'.le]

end Wheel

end FibreSwitches
