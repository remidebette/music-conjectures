module

public import Mathlib.Data.List.Range
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Balanced Hamiltonian paths in `Cay(ℤ/p; ±1, ±k)` for every odd `p ≥ 5` and every `k`

Unlike strict alternation (`RatioOrder.lean`, which holds for `κ = 1, 2, 3, 5, 7` and fails
already at `(p, k) = (17, 4)`, `(23, 4)`, `(23, 6)`), dropping strict step-by-step alternation
yields a completely elementary pure-`ℤ` (no wrap-around) balanced Hamiltonian path on
`{0, 1, …, p - 1}` for **every** odd `p ≥ 5` and **every** `2 ≤ k ≤ (p + 1) / 2`:

* exact length `p`, duplicate-free, visiting every `x < p`,
* every consecutive step is `±1` or `±k` (as natural numbers),
* exactly `(p - 1) / 2` steps of `±1` and `(p - 1) / 2` steps of `±k`,
* at most `2k + 1` switches between the two step types.

Construction (`a = (p - 1) / 2 - (k - 1)`, `M = p - a = q_h k + r_h`, `0 ≤ r_h < k`):
* **Case 1 (`r_h` even):** run `0, …, a - 1`, then sweep columns `0, …, k - 1` of `{a, …, p - 1}`
  mod `k` alternating up/down with `+1` transitions.
* **Case 2 (`r_h` odd, `k` even or `r_h = 1`):** run `0, …, a - 1`, go up column `0` to
  `a + q_h k`, step `-1` to the top of column `k - 1`, then sweep columns `k - 1, …, 1`
  alternating down/up with `-1` transitions.
* **Case 3 (`k` odd, `r_h` odd, `r_h ≥ 3`):** shorten the run to `a₁ = a - 1` (so
  `r₁ = r_h + 1` is even and `q₁ ≥ 2`), and insert one 2-column zip (either on `(k - 2, k - 1)`
  with `r₁ = k - 1` or on the last two short columns when `k - r₁ ≥ 3`).

Ours (no source): the construction and proofs.
-/

@[expose] public section

namespace BalancedRatioOrder

open List

/-- Consecutive elements differ by `±1` (in `ℕ`). -/
def isUnitStep (x y : ℕ) : Bool :=
  y == x + 1 || x == y + 1

/-- Consecutive elements differ by `±k` (in `ℕ`). -/
def isKStep (k x y : ℕ) : Bool :=
  y == x + k || x == y + k

/-- Every consecutive pair in `l` is a `±1` step or a `±k` step. -/
def GoodSteps (k : ℕ) : List ℕ → Prop
  | [] => True
  | [_] => True
  | x :: y :: t => (isUnitStep x y = true ∨ isKStep k x y = true) ∧ GoodSteps k (y :: t)

/-- Number of consecutive `±1` steps in `l`. -/
def unitCount : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: t => (if isUnitStep x y then 1 else 0) + unitCount (y :: t)

/-- Number of consecutive `±k` steps in `l`. -/
def kCount (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: t => (if isKStep k x y then 1 else 0) + kCount k (y :: t)

/-- `isUnitStep` and `isKStep k` are mutually exclusive when `2 ≤ k`. -/
lemma not_both_steps {k x y : ℕ} (hk : 2 ≤ k) (h1 : isUnitStep x y = true) :
    isKStep k x y = false := by
  simp only [isUnitStep, Bool.or_eq_true, beq_iff_eq] at h1
  simp only [isKStep, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  omega

/-- For `2 ≤ k` and `GoodSteps k l`, the two step counts sum to `l.length - 1`. -/
lemma unitCount_add_kCount {k : ℕ} (hk : 2 ≤ k) :
    ∀ {l : List ℕ}, GoodSteps k l → unitCount l + kCount k l = l.length - 1
  | [], _ => by simp [unitCount, kCount]
  | [_], _ => by simp [unitCount, kCount]
  | x :: y :: t, ⟨hxy, ht⟩ => by
    have ih := unitCount_add_kCount hk ht
    have hlen : (y :: t).length ≥ 1 := by simp
    simp only [unitCount, kCount, length_cons] at ih ⊢
    rcases hxy with h1 | h2
    · have hk0 := not_both_steps hk h1
      simp only [h1, ↓reduceIte, hk0, Bool.false_eq_true]; omega
    · have hu0 : isUnitStep x y = false := by
        cases h : isUnitStep x y
        · rfl
        · exact absurd h2 (by rw [not_both_steps hk h]; decide)
      simp only [h2, ↓reduceIte, hu0, Bool.false_eq_true]; omega

/-- `GoodSteps` across an append `l₁ ++ l₂` where both are nonempty. -/
lemma goodSteps_append {k : ℕ} :
    ∀ {l₁ l₂ : List ℕ} (h1 : l₁ ≠ []) (h2 : l₂ ≠ []),
      GoodSteps k l₁ → GoodSteps k l₂ →
      (isUnitStep (l₁.getLast h1) (l₂.head h2) = true ∨
        isKStep k (l₁.getLast h1) (l₂.head h2) = true) →
      GoodSteps k (l₁ ++ l₂)
  | [], _, h1, _, _, _, _ => (h1 rfl).elim
  | [x], l₂, _, h2, _, hg2, hj => by
    cases l₂ with
    | nil => exact (h2 rfl).elim
    | cons y t => exact ⟨by simpa using hj, hg2⟩
  | x :: y :: t, l₂, _, h2, ⟨hxy, hyt⟩, hg2, hj => by
    refine ⟨hxy, ?_⟩
    exact goodSteps_append (by simp) h2 hyt hg2 (by simpa using hj)

/-- `unitCount` across an append `l₁ ++ l₂` where both are nonempty. -/
lemma unitCount_append :
    ∀ {l₁ l₂ : List ℕ} (h1 : l₁ ≠ []) (h2 : l₂ ≠ []),
      unitCount (l₁ ++ l₂) =
        unitCount l₁ + (if isUnitStep (l₁.getLast h1) (l₂.head h2) then 1 else 0) + unitCount l₂
  | [], _, h1, _ => (h1 rfl).elim
  | [x], l₂, _, h2 => by
    cases l₂ with
    | nil => exact (h2 rfl).elim
    | cons y t =>
      simp only [unitCount, singleton_append, head_cons, getLast_singleton]
      by_cases h : isUnitStep x y <;> simp [h]
  | x :: y :: t, l₂, _, h2 => by
    have ih := unitCount_append (l₁ := y :: t) (l₂ := l₂) (by simp) h2
    have hlast : (x :: y :: t).getLast (by simp) = (y :: t).getLast (by simp) :=
      List.getLast_cons_cons
    change (if isUnitStep x y then 1 else 0) + unitCount ((y :: t) ++ l₂) = _
    rw [ih, hlast]
    simp only [unitCount]
    omega

/-- `Nodup` across an append with disjointness. -/
lemma nodup_append_of_disjoint {l₁ l₂ : List ℕ}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hd : ∀ x, x ∈ l₁ → x ∉ l₂) :
    (l₁ ++ l₂).Nodup :=
  List.nodup_append.2 ⟨h1, h2, fun x hx _ hy hxy => hd x hx (hxy ▸ hy)⟩

/-- Helper: `isUnitStep x (x + 1)` and `isUnitStep (x + 1) x`. -/
lemma isUnitStep_succ_right (x : ℕ) : isUnitStep x (x + 1) = true := by
  simp [isUnitStep]

lemma isUnitStep_succ_left (x : ℕ) : isUnitStep (x + 1) x = true := by
  simp [isUnitStep]

lemma isKStep_add_right (k x : ℕ) : isKStep k x (x + k) = true := by
  simp [isKStep]

lemma isKStep_add_left (k x : ℕ) : isKStep k (x + k) x = true := by
  simp [isKStep]

/-! ### Arithmetic progressions (runs and columns) -/

/-- The arithmetic progression `b, b + d, …, b + (h - 1) * d`. -/
def arithUp (b d h : ℕ) : List ℕ :=
  (List.range h).map fun r => b + r * d

/-- The reversed arithmetic progression `b + (h - 1) * d, …, b + d, b`. -/
def arithDown (b d h : ℕ) : List ℕ :=
  (arithUp b d h).reverse

@[simp] lemma length_arithUp (b d h : ℕ) : (arithUp b d h).length = h := by
  simp [arithUp]

@[simp] lemma length_arithDown (b d h : ℕ) : (arithDown b d h).length = h := by
  simp [arithDown]

lemma arithUp_ne_nil {b d h : ℕ} (hh : 0 < h) : arithUp b d h ≠ [] := by
  intro he; have := congrArg length he; simp at this; omega

lemma arithDown_ne_nil {b d h : ℕ} (hh : 0 < h) : arithDown b d h ≠ [] := by
  intro he; have := congrArg length he; simp at this; omega

lemma mem_arithUp {b d h x : ℕ} :
    x ∈ arithUp b d h ↔ ∃ r < h, x = b + r * d := by
  simp only [arithUp, mem_map, mem_range]
  constructor
  · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩

lemma mem_arithDown {b d h x : ℕ} :
    x ∈ arithDown b d h ↔ ∃ r < h, x = b + r * d := by
  simp [arithDown, mem_arithUp]

lemma nodup_arithUp (b : ℕ) {d : ℕ} (hd : 0 < d) (h : ℕ) :
    (arithUp b d h).Nodup := by
  refine List.nodup_range.map ?_
  intro r₁ r₂ heq
  dsimp only at heq
  have : r₁ * d = r₂ * d := by omega
  exact Nat.eq_of_mul_eq_mul_right hd this

lemma nodup_arithDown (b : ℕ) {d : ℕ} (hd : 0 < d) (h : ℕ) :
    (arithDown b d h).Nodup :=
  List.nodup_reverse.2 (nodup_arithUp b hd h)

lemma head_arithUp {b d h : ℕ} (hh : 0 < h) :
    (arithUp b d h).head (arithUp_ne_nil hh) = b := by
  cases h with
  | zero => omega
  | succ h => simp [arithUp, List.range_succ_eq_map]

lemma getLast_arithUp {b d h : ℕ} (hh : 0 < h) :
    (arithUp b d h).getLast (arithUp_ne_nil hh) = b + (h - 1) * d := by
  cases h with
  | zero => omega
  | succ h => simp [arithUp, List.range_succ]

lemma head_arithDown {b d h : ℕ} (hh : 0 < h) :
    (arithDown b d h).head (arithDown_ne_nil hh) = b + (h - 1) * d := by
  simp only [arithDown, List.head_reverse]
  exact getLast_arithUp hh

lemma getLast_arithDown {b d h : ℕ} (hh : 0 < h) :
    (arithDown b d h).getLast (arithDown_ne_nil hh) = b := by
  simp only [arithDown, List.getLast_reverse]
  exact head_arithUp hh

lemma arithUp_succ (b d h : ℕ) : arithUp b d (h + 1) = b :: arithUp (b + d) d h := by
  simp only [arithUp, List.range_succ_eq_map, map_cons, map_map, zero_mul, add_zero]
  congr 1; apply List.map_congr_left; intro r _; dsimp; ring

lemma goodSteps_arithUp_one (b h : ℕ) {k : ℕ} : GoodSteps k (arithUp b 1 h) := by
  induction h generalizing b with
  | zero => simp [arithUp, GoodSteps]
  | succ h ih =>
    cases h with
    | zero => simp [arithUp, GoodSteps]
    | succ h =>
      rw [arithUp_succ b 1 (h + 1), arithUp_succ (b + 1) 1 h]
      refine ⟨Or.inl (isUnitStep_succ_right b), ?_⟩
      rw [← arithUp_succ (b + 1) 1 h]; exact ih (b + 1)

lemma unitCount_arithUp_one (b h : ℕ) : unitCount (arithUp b 1 h) = h - 1 := by
  induction h generalizing b with
  | zero => simp [arithUp, unitCount]
  | succ h ih =>
    cases h with
    | zero => simp [arithUp, unitCount]
    | succ h =>
      rw [arithUp_succ b 1 (h + 1), arithUp_succ (b + 1) 1 h, unitCount,
          ← arithUp_succ (b + 1) 1 h, ih (b + 1), isUnitStep_succ_right]
      simp; omega

lemma goodSteps_arithUp_k (b k h : ℕ) : GoodSteps k (arithUp b k h) := by
  induction h generalizing b with
  | zero => simp [arithUp, GoodSteps]
  | succ h ih =>
    cases h with
    | zero => simp [arithUp, GoodSteps]
    | succ h =>
      rw [arithUp_succ b k (h + 1), arithUp_succ (b + k) k h]
      refine ⟨Or.inr (isKStep_add_right k b), ?_⟩
      rw [← arithUp_succ (b + k) k h]; exact ih (b + k)

lemma goodSteps_reverse {k : ℕ} : ∀ {l : List ℕ}, GoodSteps k l → GoodSteps k l.reverse
  | [], _ => by simp [GoodSteps]
  | [_], _ => by simp [GoodSteps]
  | x :: y :: t, ⟨hxy, hyt⟩ => by
    rw [List.reverse_cons]
    have ih := goodSteps_reverse hyt
    refine goodSteps_append (by simp) (by simp) ih (by simp [GoodSteps]) ?_
    simp only [List.getLast_reverse, List.head_cons]
    rcases hxy with h1 | h2
    · left; simp only [isUnitStep, Bool.or_eq_true, beq_iff_eq] at h1 ⊢; omega
    · right; simp only [isKStep, Bool.or_eq_true, beq_iff_eq] at h2 ⊢; omega

lemma unitCount_arithUp_k (b : ℕ) {k : ℕ} (hk : 2 ≤ k) (h : ℕ) :
    unitCount (arithUp b k h) = 0 := by
  induction h generalizing b with
  | zero => simp [arithUp, unitCount]
  | succ h ih =>
    cases h with
    | zero => simp [arithUp, unitCount]
    | succ h =>
      rw [arithUp_succ b k (h + 1), arithUp_succ (b + k) k h, unitCount,
          ← arithUp_succ (b + k) k h, ih (b + k)]
      have hf : isUnitStep b (b + k) = false := by
        simp only [isUnitStep, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
      simp [hf]

lemma unitCount_reverse : ∀ {l : List ℕ}, unitCount l.reverse = unitCount l
  | [] => by simp [unitCount]
  | [_] => by simp [unitCount]
  | x :: y :: t => by
    rw [List.reverse_cons]
    have h := unitCount_append (l₁ := (y :: t).reverse) (l₂ := [x]) (by simp) (by simp)
    rw [h, unitCount_reverse, show unitCount [x] = 0 from rfl]
    simp only [List.getLast_reverse, List.head_cons, unitCount]
    have hsym : isUnitStep y x = isUnitStep x y := by
      simp [isUnitStep, Bool.or_comm]
    rw [hsym]; omega

lemma goodSteps_arithDown_k (b k h : ℕ) : GoodSteps k (arithDown b k h) :=
  goodSteps_reverse (goodSteps_arithUp_k b k h)

lemma unitCount_arithDown_k (b : ℕ) {k : ℕ} (hk : 2 ≤ k) (h : ℕ) :
    unitCount (arithDown b k h) = 0 := by
  rw [arithDown, unitCount_reverse, unitCount_arithUp_k b hk h]

/-! ### Alternating column sweeps -/

/-- A single column of height `h`, traversed up (`up = true`) or down (`up = false`). -/
def col (a k j h : ℕ) (up : Bool) : List ℕ :=
  if up then arithUp (a + j) k h else arithDown (a + j) k h

@[simp] lemma length_col (a k j h : ℕ) (up : Bool) : (col a k j h up).length = h := by
  cases up <;> simp [col]

lemma col_ne_nil {a k j h : ℕ} (up : Bool) (hh : 0 < h) : col a k j h up ≠ [] := by
  cases up <;> simp [col, arithUp_ne_nil hh, arithDown_ne_nil hh]

lemma mem_col {a k j h : ℕ} (up : Bool) {x : ℕ} :
    x ∈ col a k j h up ↔ ∃ r < h, x = a + j + r * k := by
  cases up <;> simp [col, mem_arithUp, mem_arithDown]

lemma nodup_col (a : ℕ) {k : ℕ} (hk : 0 < k) (j h : ℕ) (up : Bool) :
    (col a k j h up).Nodup := by
  cases up <;> simp [col, nodup_arithUp _ hk, nodup_arithDown _ hk]

lemma goodSteps_col (a k j h : ℕ) (up : Bool) : GoodSteps k (col a k j h up) := by
  cases up <;> simp [col, goodSteps_arithUp_k, goodSteps_arithDown_k]

lemma unitCount_col (a : ℕ) {k : ℕ} (hk : 2 ≤ k) (j h : ℕ) (up : Bool) :
    unitCount (col a k j h up) = 0 := by
  cases up <;> simp [col, unitCount_arithUp_k _ hk, unitCount_arithDown_k _ hk]

lemma head_col_true {a k j h : ℕ} (hh : 0 < h) :
    (col a k j h true).head (col_ne_nil true hh) = a + j := head_arithUp hh

lemma getLast_col_true {a k j h : ℕ} (hh : 0 < h) :
    (col a k j h true).getLast (col_ne_nil true hh) = a + j + (h - 1) * k := getLast_arithUp hh

lemma head_col_false {a k j h : ℕ} (hh : 0 < h) :
    (col a k j h false).head (col_ne_nil false hh) = a + j + (h - 1) * k := head_arithDown hh

lemma getLast_col_false {a k j h : ℕ} (hh : 0 < h) :
    (col a k j h false).getLast (col_ne_nil false hh) = a + j := getLast_arithDown hh

/-- Sweep `n` columns of equal height `h`, starting at column `j`, moving `+1` per column. -/
def sweepEqFwd (a k h : ℕ) : ℕ → Bool → ℕ → List ℕ
  | 0, _, _ => []
  | n + 1, up, j => col a k j h up ++ sweepEqFwd a k h n (!up) (j + 1)

/-- Sweep `n` columns of equal height `h`, starting at column `j`, moving `-1` per column. -/
def sweepEqBwd (a k h : ℕ) : ℕ → Bool → ℕ → List ℕ
  | 0, _, _ => []
  | n + 1, up, j => col a k j h up ++ sweepEqBwd a k h n (!up) (j - 1)

@[simp] lemma length_sweepEqFwd (a k h n : ℕ) (up : Bool) (j : ℕ) :
    (sweepEqFwd a k h n up j).length = n * h := by
  induction n generalizing up j with
  | zero => simp [sweepEqFwd]
  | succ n ih => simp [sweepEqFwd, ih]; ring

@[simp] lemma length_sweepEqBwd (a k h n : ℕ) (up : Bool) (j : ℕ) :
    (sweepEqBwd a k h n up j).length = n * h := by
  induction n generalizing up j with
  | zero => simp [sweepEqBwd]
  | succ n ih => simp [sweepEqBwd, ih]; ring

lemma sweepEqFwd_ne_nil {a k h n : ℕ} (hh : 0 < h) (hn : 0 < n) (up : Bool) (j : ℕ) :
    sweepEqFwd a k h n up j ≠ [] := by
  intro he; have := congrArg length he; simp at this; rcases this with rfl | rfl <;> omega

lemma sweepEqBwd_ne_nil {a k h n : ℕ} (hh : 0 < h) (hn : 0 < n) (up : Bool) (j : ℕ) :
    sweepEqBwd a k h n up j ≠ [] := by
  intro he; have := congrArg length he; simp at this; rcases this with rfl | rfl <;> omega

lemma mem_sweepEqFwd {a k h n : ℕ} (up : Bool) (j x : ℕ) :
    x ∈ sweepEqFwd a k h n up j ↔
      ∃ i < n, ∃ r < h, x = a + (j + i) + r * k := by
  induction n generalizing up j with
  | zero => simp [sweepEqFwd]
  | succ n ih =>
    simp only [sweepEqFwd, mem_append, mem_col, ih]
    constructor
    · rintro (⟨r, hr, rfl⟩ | ⟨i, hi, r, hr, rfl⟩)
      · exact ⟨0, by omega, r, hr, by ring⟩
      · exact ⟨i + 1, by omega, r, hr, by ring⟩
    · rintro ⟨i, hi, r, hr, rfl⟩
      cases i with
      | zero => left; exact ⟨r, hr, by ring⟩
      | succ i => right; exact ⟨i, by omega, r, hr, by ring⟩

lemma mem_sweepEqBwd {a k h n : ℕ} (up : Bool) (j x : ℕ) (hjn : n ≤ j + 1) :
    x ∈ sweepEqBwd a k h n up j ↔
      ∃ i < n, ∃ r < h, x = a + (j - i) + r * k := by
  induction n generalizing up j with
  | zero => simp [sweepEqBwd]
  | succ n ih =>
    simp only [sweepEqBwd, mem_append, mem_col, ih (!up) (j - 1) (by omega)]
    constructor
    · rintro (⟨r, hr, rfl⟩ | ⟨i, hi, r, hr, rfl⟩)
      · exact ⟨0, by omega, r, hr, by simp⟩
      · exact ⟨i + 1, by omega, r, hr, by congr 2; omega⟩
    · rintro ⟨i, hi, r, hr, rfl⟩
      cases i with
      | zero => left; exact ⟨r, hr, by simp⟩
      | succ i => right; exact ⟨i, by omega, r, hr, by congr 2; omega⟩

lemma nodup_sweepEqFwd (a : ℕ) {k : ℕ} (hk : 0 < k) (h n : ℕ) (up : Bool) (j : ℕ)
    (hjk : j + n ≤ k) : (sweepEqFwd a k h n up j).Nodup := by
  induction n generalizing up j with
  | zero => simp [sweepEqFwd]
  | succ n ih =>
    refine nodup_append_of_disjoint (nodup_col a hk j h up) (ih (!up) (j + 1) (by omega)) ?_
    intro x hx hy
    rw [mem_col] at hx
    rw [mem_sweepEqFwd] at hy
    obtain ⟨r₁, _, rfl⟩ := hx
    obtain ⟨i, hi, r₂, _, heq⟩ := hy
    have hmod : (j : ℕ) % k = (j + 1 + i) % k := by
      have h1 : (j + r₁ * k) % k = (j + 1 + i + r₂ * k) % k := by
        have : j + r₁ * k = j + 1 + i + r₂ * k := by omega
        rw [this]
      simpa [Nat.add_mul_mod_self_right] using h1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    omega

lemma nodup_sweepEqBwd (a : ℕ) {k : ℕ} (hk : 0 < k) (h n : ℕ) (up : Bool) (j : ℕ)
    (hjk : j < k) (hjn : n ≤ j + 1) : (sweepEqBwd a k h n up j).Nodup := by
  induction n generalizing up j with
  | zero => simp [sweepEqBwd]
  | succ n ih =>
    refine nodup_append_of_disjoint (nodup_col a hk j h up)
      (ih (!up) (j - 1) (by omega) (by omega)) ?_
    intro x hx hy
    rw [mem_col] at hx
    rw [mem_sweepEqBwd _ _ _ (by omega)] at hy
    obtain ⟨r₁, _, rfl⟩ := hx
    obtain ⟨i, hi, r₂, _, heq⟩ := hy
    have hmod : (j : ℕ) % k = (j - 1 - i) % k := by
      have h1 : (j + r₁ * k) % k = (j - 1 - i + r₂ * k) % k := by
        have : j + r₁ * k = j - 1 - i + r₂ * k := by omega
        rw [this]
      simpa [Nat.add_mul_mod_self_right] using h1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    omega

lemma head_sweepEqFwd {a k h n : ℕ} (hh : 0 < h) (hn : 0 < n) (up : Bool) (j : ℕ) :
    (sweepEqFwd a k h n up j).head (sweepEqFwd_ne_nil hh hn up j) =
      if up then a + j else a + j + (h - 1) * k := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [sweepEqFwd, List.head_append_of_ne_nil (col_ne_nil up hh)]
    cases up
    · exact head_col_false hh
    · exact head_col_true hh

lemma getLast_sweepEqFwd {a k h n : ℕ} (hh : 0 < h) (hn : 0 < n) (up : Bool) (j : ℕ) :
    (sweepEqFwd a k h n up j).getLast (sweepEqFwd_ne_nil hh hn up j) =
      let endUp := if n % 2 = 1 then up else !up
      if endUp then a + (j + n - 1) + (h - 1) * k else a + (j + n - 1) := by
  induction n generalizing up j with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp only [sweepEqFwd, append_nil]
      cases up
      · simpa using getLast_col_false (a := a) (k := k) (j := j) hh
      · simpa using getLast_col_true (a := a) (k := k) (j := j) hh
    | succ n =>
      have hne := sweepEqFwd_ne_nil (a := a) (k := k) hh (by omega : 0 < n + 1) (!up) (j + 1)
      have hgl : (sweepEqFwd a k h (n + 2) up j).getLast (sweepEqFwd_ne_nil hh hn up j) =
          (sweepEqFwd a k h (n + 1) (!up) (j + 1)).getLast hne :=
        List.getLast_append_of_ne_nil _ hne
      rw [hgl, ih (by omega) (!up) (j + 1)]
      have hpar : (if (n + 1) % 2 = 1 then !up else !!up) =
          (if (n + 2) % 2 = 1 then up else !up) := by
        cases up
        · by_cases h1 : (n + 1) % 2 = 1
          · simp [h1, show n % 2 = 0 by omega]
          · simp [h1, show n % 2 = 1 by omega]
        · by_cases h1 : (n + 1) % 2 = 1
          · simp [h1, show n % 2 = 0 by omega]
          · simp [h1, show n % 2 = 1 by omega]
      have hidx : j + 1 + (n + 1) - 1 = j + (n + 2) - 1 := by omega
      simp only [hpar, hidx]

lemma head_sweepEqBwd {a k h n : ℕ} (hh : 0 < h) (hn : 0 < n) (up : Bool) (j : ℕ) :
    (sweepEqBwd a k h n up j).head (sweepEqBwd_ne_nil hh hn up j) =
      if up then a + j else a + j + (h - 1) * k := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [sweepEqBwd, List.head_append_of_ne_nil (col_ne_nil up hh)]
    cases up
    · exact head_col_false hh
    · exact head_col_true hh

lemma getLast_sweepEqBwd {a k h n : ℕ} (hh : 0 < h) (hn : 0 < n) (up : Bool) (j : ℕ)
    (hjn : n ≤ j + 1) :
    (sweepEqBwd a k h n up j).getLast (sweepEqBwd_ne_nil hh hn up j) =
      let endUp := if n % 2 = 1 then up else !up
      if endUp then a + (j + 1 - n) + (h - 1) * k else a + (j + 1 - n) := by
  induction n generalizing up j with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp only [sweepEqBwd, append_nil]
      cases up
      · simpa using getLast_col_false (a := a) (k := k) (j := j) hh
      · simpa using getLast_col_true (a := a) (k := k) (j := j) hh
    | succ n =>
      have hne := sweepEqBwd_ne_nil (a := a) (k := k) hh (by omega : 0 < n + 1) (!up) (j - 1)
      have hgl : (sweepEqBwd a k h (n + 2) up j).getLast (sweepEqBwd_ne_nil hh hn up j) =
          (sweepEqBwd a k h (n + 1) (!up) (j - 1)).getLast hne :=
        List.getLast_append_of_ne_nil _ hne
      rw [hgl, ih (by omega) (!up) (j - 1) (by omega)]
      have hpar : (if (n + 1) % 2 = 1 then !up else !!up) =
          (if (n + 2) % 2 = 1 then up else !up) := by
        cases up
        · by_cases h1 : (n + 1) % 2 = 1
          · simp [h1, show n % 2 = 0 by omega]
          · simp [h1, show n % 2 = 1 by omega]
        · by_cases h1 : (n + 1) % 2 = 1
          · simp [h1, show n % 2 = 0 by omega]
          · simp [h1, show n % 2 = 1 by omega]
      have hidx : j - 1 + 1 - (n + 1) = j + 1 - (n + 2) := by omega
      simp only [hpar, hidx]

lemma goodSteps_sweepEqFwd {a k h n : ℕ} (hh : 0 < h) (up : Bool) (j : ℕ) :
    GoodSteps k (sweepEqFwd a k h n up j) := by
  induction n generalizing up j with
  | zero => simp [sweepEqFwd, GoodSteps]
  | succ n ih =>
    cases n with
    | zero => simpa [sweepEqFwd] using goodSteps_col a k j h up
    | succ n =>
      refine goodSteps_append (col_ne_nil up hh) (sweepEqFwd_ne_nil hh (by omega) (!up) (j + 1))
        (goodSteps_col a k j h up) (ih (!up) (j + 1)) ?_
      left
      rw [head_sweepEqFwd hh (by omega)]
      cases up
      · rw [getLast_col_false hh]; simp only [Bool.not_false, ↓reduceIte]
        simpa [add_assoc] using isUnitStep_succ_right (a + j)
      · rw [getLast_col_true hh]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have : a + (j + 1) + (h - 1) * k = (a + j + (h - 1) * k) + 1 := by omega
        rw [this]; exact isUnitStep_succ_right _

lemma unitCount_sweepEqFwd {a k h n : ℕ} (hk : 2 ≤ k) (hh : 0 < h) (up : Bool) (j : ℕ) :
    unitCount (sweepEqFwd a k h n up j) = n - 1 := by
  induction n generalizing up j with
  | zero => simp [sweepEqFwd, unitCount]
  | succ n ih =>
    cases n with
    | zero => simp [sweepEqFwd, unitCount_col a hk j h up]
    | succ n =>
      rw [sweepEqFwd, unitCount_append (col_ne_nil up hh)
        (sweepEqFwd_ne_nil hh (by omega) (!up) (j + 1))]
      rw [unitCount_col a hk j h up, ih (!up) (j + 1), head_sweepEqFwd hh (by omega)]
      have hunit : isUnitStep ((col a k j h up).getLast (col_ne_nil up hh))
          (if !up then a + (j + 1) else a + (j + 1) + (h - 1) * k) = true := by
        cases up
        · rw [getLast_col_false hh]; simp only [Bool.not_false, ↓reduceIte]
          simpa [add_assoc] using isUnitStep_succ_right (a + j)
        · rw [getLast_col_true hh]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have : a + (j + 1) + (h - 1) * k = (a + j + (h - 1) * k) + 1 := by omega
          rw [this]; exact isUnitStep_succ_right _
      rw [hunit]; simp; omega

lemma goodSteps_sweepEqBwd {a k h n : ℕ} (hh : 0 < h) (up : Bool) (j : ℕ) (hjn : n ≤ j + 1) :
    GoodSteps k (sweepEqBwd a k h n up j) := by
  induction n generalizing up j with
  | zero => simp [sweepEqBwd, GoodSteps]
  | succ n ih =>
    cases n with
    | zero => simpa [sweepEqBwd] using goodSteps_col a k j h up
    | succ n =>
      refine goodSteps_append (col_ne_nil up hh) (sweepEqBwd_ne_nil hh (by omega) (!up) (j - 1))
        (goodSteps_col a k j h up) (ih (!up) (j - 1) (by omega)) ?_
      left
      rw [head_sweepEqBwd hh (by omega)]
      cases up
      · rw [getLast_col_false hh]; simp only [Bool.not_false, ↓reduceIte]
        have : a + j = a + (j - 1) + 1 := by omega
        rw [this]; exact isUnitStep_succ_left _
      · rw [getLast_col_true hh]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have : a + j + (h - 1) * k = (a + (j - 1) + (h - 1) * k) + 1 := by omega
        rw [this]; exact isUnitStep_succ_left _

lemma unitCount_sweepEqBwd {a k h n : ℕ} (hk : 2 ≤ k) (hh : 0 < h) (up : Bool) (j : ℕ)
    (hjn : n ≤ j + 1) : unitCount (sweepEqBwd a k h n up j) = n - 1 := by
  induction n generalizing up j with
  | zero => simp [sweepEqBwd, unitCount]
  | succ n ih =>
    cases n with
    | zero => simp [sweepEqBwd, unitCount_col a hk j h up]
    | succ n =>
      rw [sweepEqBwd, unitCount_append (col_ne_nil up hh)
        (sweepEqBwd_ne_nil hh (by omega) (!up) (j - 1))]
      rw [unitCount_col a hk j h up, ih (!up) (j - 1) (by omega), head_sweepEqBwd hh (by omega)]
      have hunit : isUnitStep ((col a k j h up).getLast (col_ne_nil up hh))
          (if !up then a + (j - 1) else a + (j - 1) + (h - 1) * k) = true := by
        cases up
        · rw [getLast_col_false hh]; simp only [Bool.not_false, ↓reduceIte]
          have : a + j = a + (j - 1) + 1 := by omega
          rw [this]; exact isUnitStep_succ_left _
        · rw [getLast_col_true hh]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have : a + j + (h - 1) * k = (a + (j - 1) + (h - 1) * k) + 1 := by omega
          rw [this]; exact isUnitStep_succ_left _
      rw [hunit]; simp; omega

/-! ### The complete membership lemma for `{a, …, p - 1}` -/

lemma mem_grid_iff {a k p x qh rh : ℕ} (hdiv : p - a = qh * k + rh) (hrk : rh < k) (hap : a ≤ p) :
    (∃ j < k, ∃ r < (if j < rh then qh + 1 else qh), x = a + j + r * k) ↔ (a ≤ x ∧ x < p) := by
  constructor
  · rintro ⟨j, hj, r, hr, rfl⟩
    refine ⟨by omega, ?_⟩
    by_cases hlt : j < rh
    · simp only [ite_eq_left hlt] at hr
      have : r * k ≤ qh * k := Nat.mul_le_mul_right k (by omega)
      omega
    · simp only [ite_eq_right hlt] at hr
      have : (r + 1) * k ≤ qh * k := Nat.mul_le_mul_right k (by omega)
      have : r * k + j < qh * k := by
        calc r * k + j < r * k + k := by omega
          _ = (r + 1) * k := by ring
          _ ≤ qh * k := this
      omega
  · rintro ⟨hax, hxp⟩
    have hk : 0 < k := by omega
    refine ⟨(x - a) % k, Nat.mod_lt _ hk, (x - a) / k, ?_, ?_⟩
    · have hdm : (x - a) = (x - a) / k * k + (x - a) % k := by
        have := Nat.div_add_mod (x - a) k; ring_nf at this ⊢; omega
      have hlt : (x - a) < qh * k + rh := by omega
      by_cases hj : (x - a) % k < rh
      · simp only [ite_eq_left hj]
        by_contra hge
        have : (qh + 1) * k ≤ (x - a) / k * k := Nat.mul_le_mul_right k (by omega)
        have hmul : (qh + 1) * k = qh * k + k := by ring
        omega
      · simp only [ite_eq_right hj]
        by_contra hge
        have : qh * k ≤ (x - a) / k * k := Nat.mul_le_mul_right k (by omega)
        omega
    · have := Nat.div_add_mod (x - a) k
      have hmul : k * ((x - a) / k) = (x - a) / k * k := mul_comm _ _
      omega

/-- Two elements in the same residue class mod `k` with representatives `< k` share column. -/
lemma col_eq {a k j₁ j₂ r₁ r₂ : ℕ} (h1 : j₁ < k) (h2 : j₂ < k)
    (heq : a + j₁ + r₁ * k = a + j₂ + r₂ * k) : j₁ = j₂ := by
  have hmod : (j₁ + r₁ * k) % k = (j₂ + r₂ * k) % k := by
    have : j₁ + r₁ * k = j₂ + r₂ * k := by omega
    rw [this]
  simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using hmod

/-- Prepending the initial run `0, …, a - 1` onto a sweep starting at `a`. -/
lemma prepend_run {a k p : ℕ} (hk : 2 ≤ k) (hodd : p % 2 = 1) {tail : List ℕ}
    (htne : tail ≠ []) (hthead : tail.head htne = a)
    (htlen : tail.length = p - a) (htnd : tail.Nodup)
    (htmem : ∀ x, x ∈ tail ↔ a ≤ x ∧ x < p)
    (htgood : GoodSteps k tail) (htunit : unitCount tail = (p - 1) / 2 - a)
    (ha_le : a ≤ (p - 1) / 2) (hap : a ≤ p) :
    let l := arithUp 0 1 a ++ tail
    l.length = p ∧ l.Nodup ∧ (∀ x, x ∈ l ↔ x < p) ∧
      GoodSteps k l ∧ unitCount l = (p - 1) / 2 ∧ kCount k l = (p - 1) / 2 := by
  intro l
  have hlen : l.length = p := by simp [l, htlen]; omega
  have hnd : l.Nodup :=
    nodup_append_of_disjoint (nodup_arithUp 0 (by omega) a) htnd fun x hx hy => by
      rw [mem_arithUp] at hx; rw [htmem] at hy
      obtain ⟨r, hr, rfl⟩ := hx; omega
  have hmem : ∀ x, x ∈ l ↔ x < p := fun x => by
    simp only [l, mem_append, mem_arithUp, htmem]
    constructor
    · rintro (⟨r, hr, rfl⟩ | ⟨_, hxp⟩) <;> omega
    · intro hxp
      by_cases hxa : x < a
      · left; exact ⟨x, hxa, by omega⟩
      · right; exact ⟨by omega, hxp⟩
  have hgood : GoodSteps k l := by
    by_cases ha0 : a = 0
    · simpa [l, arithUp, ha0] using htgood
    · refine goodSteps_append (arithUp_ne_nil (by omega)) htne
        (goodSteps_arithUp_one 0 a) htgood ?_
      left; rw [getLast_arithUp (by omega), hthead]
      simp only [isUnitStep, Bool.or_eq_true, beq_iff_eq]; left; omega
  have hunit : unitCount l = (p - 1) / 2 := by
    by_cases ha0 : a = 0
    · simpa [l, arithUp, ha0] using htunit
    · rw [show l = arithUp 0 1 a ++ tail from rfl,
          unitCount_append (arithUp_ne_nil (by omega)) htne,
          unitCount_arithUp_one, htunit, getLast_arithUp (by omega), hthead]
      have hst : isUnitStep (0 + (a - 1) * 1) a = true := by
        simp only [isUnitStep, Bool.or_eq_true, beq_iff_eq]; left; omega
      simp only [hst, ↓reduceIte]; omega
  have hkcnt : kCount k l = (p - 1) / 2 := by
    have hsum := unitCount_add_kCount hk hgood
    rw [hlen, hunit] at hsum; omega
  exact ⟨hlen, hnd, hmem, hgood, hunit, hkcnt⟩

/-! ### The main theorem (pure `ℕ` / `ℤ`) -/

/-- **Balanced Hamiltonian paths on `{0, …, p - 1}` for every odd `p ≥ 5` and `2 ≤ k ≤ (p+1)/2`.** -/
theorem exists_balanced_order_nat {p k : ℕ} (hp : 5 ≤ p) (hodd : p % 2 = 1)
    (hk2 : 2 ≤ k) (hkhi : k ≤ (p + 1) / 2) :
    ∃ l : List ℕ, l.length = p ∧ l.Nodup ∧ (∀ x, x ∈ l ↔ x < p) ∧
      GoodSteps k l ∧ unitCount l = (p - 1) / 2 ∧ kCount k l = (p - 1) / 2 := by
  have hkpos : 0 < k := by omega
  let a := (p - 1) / 2 - (k - 1)
  have ha_def : a + (k - 1) = (p - 1) / 2 := by omega
  have hap : a < p := by omega
  let qh := (p - a) / k
  let rh := (p - a) % k
  have hdiv : p - a = qh * k + rh := by
    simp only [qh, rh]; rw [mul_comm, Nat.div_add_mod]
  have hrk : rh < k := Nat.mod_lt _ hkpos
  have hqh_pos : 0 < qh := by
    have hge : k ≤ p - a := by omega
    exact Nat.div_pos hge hkpos
  -- Case 1: rh is even
  by_cases hre : rh % 2 = 0
  · let t1 := sweepEqFwd a k (qh + 1) rh true 0
    let t2 := sweepEqFwd a k qh (k - rh) true rh
    let tail := t1 ++ t2
    refine ⟨arithUp 0 1 a ++ tail, prepend_run hk2 hodd ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega) (by omega)⟩
    · intro he; have := congrArg length he
      simp [tail, t1, t2] at this
      have : rh * (qh + 1) + (k - rh) * qh = qh * k + rh := by
        have : (k - rh) * qh = k * qh - rh * qh := Nat.sub_mul k rh qh
        zify [hrk.le] at *; ring
      omega
    · by_cases hr0 : rh = 0
      · simp only [tail, t1, t2, hr0, sweepEqFwd, nil_append]
        simpa using head_sweepEqFwd (a := a) (k := k) hqh_pos (by omega) true 0
      · have ht1ne : t1 ≠ [] := sweepEqFwd_ne_nil (by omega) (by omega) true 0
        simp only [tail, List.head_append_of_ne_nil ht1ne]
        simpa using head_sweepEqFwd (a := a) (k := k) (by omega : 0 < qh + 1) (by omega) true 0
    · simp only [tail, t1, t2, length_append, length_sweepEqFwd, hdiv]
      zify [hrk.le]; ring
    · refine nodup_append_of_disjoint
        (nodup_sweepEqFwd a hkpos (qh + 1) rh true 0 (by omega))
        (nodup_sweepEqFwd a hkpos qh (k - rh) true rh (by omega)) ?_
      intro x hx1 hx2
      rw [mem_sweepEqFwd] at hx1 hx2
      obtain ⟨i1, hi1, r1, _, rfl⟩ := hx1
      obtain ⟨i2, hi2, r2, _, heq⟩ := hx2
      have := col_eq (a := a) (k := k) (j₁ := 0 + i1) (j₂ := rh + i2) (by omega) (by omega) heq
      omega
    · intro x
      rw [← mem_grid_iff hdiv hrk hap.le]
      simp only [tail, t1, t2, mem_append, mem_sweepEqFwd]
      constructor
      · rintro (⟨i, hi, r, hr, rfl⟩ | ⟨i, hi, r, hr, rfl⟩)
        · exact ⟨i, by omega, r, by simp [hi, hr], by ring⟩
        · exact ⟨rh + i, by omega, r, by
            have : ¬(rh + i < rh) := by omega
            simp [this, hr], by ring⟩
      · rintro ⟨j, hj, r, hr, rfl⟩
        by_cases hjr : j < rh
        · left; simp only [ite_eq_left hjr] at hr; exact ⟨j, hjr, r, hr, by ring⟩
        · right; simp only [ite_eq_right hjr] at hr
          exact ⟨j - rh, by omega, r, hr, by congr 2; omega⟩
    · by_cases hr0 : rh = 0
      · simp only [tail, t1, t2, hr0, sweepEqFwd, nil_append]
        exact goodSteps_sweepEqFwd hqh_pos true 0
      · have ht1ne : t1 ≠ [] := sweepEqFwd_ne_nil (by omega) (by omega) true 0
        have ht2ne : t2 ≠ [] := sweepEqFwd_ne_nil hqh_pos (by omega) true rh
        refine goodSteps_append ht1ne ht2ne
          (goodSteps_sweepEqFwd (by omega) true 0)
          (goodSteps_sweepEqFwd hqh_pos true rh) ?_
        left
        rw [getLast_sweepEqFwd (by omega) (by omega), head_sweepEqFwd hqh_pos (by omega)]
        have hpar : ¬(rh % 2 = 1) := by omega
        simp only [hpar, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
        have : a + (0 + rh - 1) + 1 = a + rh := by omega
        rw [← this]; exact isUnitStep_succ_right _
    · by_cases hr0 : rh = 0
      · simp only [tail, t1, t2, hr0, sweepEqFwd, nil_append, Nat.sub_zero]
        rw [unitCount_sweepEqFwd hk2 hqh_pos true 0]; omega
      · have ht1ne : t1 ≠ [] := sweepEqFwd_ne_nil (by omega) (by omega) true 0
        have ht2ne : t2 ≠ [] := sweepEqFwd_ne_nil hqh_pos (by omega) true rh
        rw [show tail = t1 ++ t2 from rfl, unitCount_append ht1ne ht2ne,
            unitCount_sweepEqFwd hk2 (by omega) true 0,
            unitCount_sweepEqFwd hk2 hqh_pos true rh,
            getLast_sweepEqFwd (by omega) (by omega),
            head_sweepEqFwd hqh_pos (by omega)]
        have hpar : ¬(rh % 2 = 1) := by omega
        simp only [hpar, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
        have hj : isUnitStep (a + (0 + rh - 1)) (a + rh) = true := by
          have : a + (0 + rh - 1) + 1 = a + rh := by omega
          rw [← this]; exact isUnitStep_succ_right _
        simp only [hj, ↓reduceIte]; omega
  -- Case 2: rh is odd, and (k even or rh = 1)
  · have hro : rh % 2 = 1 := by omega
    by_cases hcase2 : k % 2 = 0 ∨ rh = 1
    · let c0 := col a k 0 (qh + 1) true
      let s1 := sweepEqBwd a k qh (k - rh) false (k - 1)
      let s2 := sweepEqBwd a k (qh + 1) (rh - 1) true (rh - 1)
      let tail := c0 ++ (s1 ++ s2)
      have hc0ne : c0 ≠ [] := col_ne_nil true (by omega)
      have hs1ne : s1 ≠ [] := sweepEqBwd_ne_nil hqh_pos (by omega) false (k - 1)
      have hrest_ne : s1 ++ s2 ≠ [] := List.append_ne_nil_of_left_ne_nil hs1ne s2
      have hrest_head : (s1 ++ s2).head hrest_ne = a + (k - 1) + (qh - 1) * k := by
        rw [List.head_append_of_ne_nil hs1ne]
        simpa using head_sweepEqBwd (a := a) (k := k) hqh_pos (by omega) false (k - 1)
      have hc0_join : isUnitStep (c0.getLast hc0ne) ((s1 ++ s2).head hrest_ne) = true := by
        rw [getLast_col_true (by omega), hrest_head]
        have heq : a + 0 + (qh + 1 - 1) * k = (a + (k - 1) + (qh - 1) * k) + 1 := by
          have h1 : qh * k = (qh - 1) * k + k := by
            have : qh = (qh - 1) + 1 := by omega
            conv_lhs => rw [this]
            ring
          simp only [Nat.add_sub_cancel, add_zero, h1]; omega
        rw [heq]; exact isUnitStep_succ_left _
      have hs_good : GoodSteps k (s1 ++ s2) := by
        by_cases hr1 : rh = 1
        · simpa [s2, hr1, sweepEqBwd] using goodSteps_sweepEqBwd hqh_pos false (k - 1) (by omega)
        · have hs2ne : s2 ≠ [] := sweepEqBwd_ne_nil (by omega) (by omega) true (rh - 1)
          refine goodSteps_append hs1ne hs2ne
            (goodSteps_sweepEqBwd hqh_pos false (k - 1) (by omega))
            (goodSteps_sweepEqBwd (by omega) true (rh - 1) (by omega)) ?_
          left
          rw [getLast_sweepEqBwd hqh_pos (by omega) false (k - 1) (by omega),
              head_sweepEqBwd (by omega) (by omega)]
          have hkeven : k % 2 = 0 := hcase2.resolve_right hr1
          have hpar : (k - rh) % 2 = 1 := by omega
          simp only [hpar, ↓reduceIte, Bool.false_eq_true]
          have : a + (k - 1 + 1 - (k - rh)) = a + (rh - 1) + 1 := by omega
          rw [this]; exact isUnitStep_succ_left _
      have hs_unit : unitCount (s1 ++ s2) = k - 2 := by
        by_cases hr1 : rh = 1
        · simp only [s2, hr1, Nat.sub_self, sweepEqBwd, append_nil]
          rw [unitCount_sweepEqBwd hk2 hqh_pos false (k - 1) (by omega)]; omega
        · have hs2ne : s2 ≠ [] := sweepEqBwd_ne_nil (by omega) (by omega) true (rh - 1)
          rw [unitCount_append hs1ne hs2ne,
              unitCount_sweepEqBwd hk2 hqh_pos false (k - 1) (by omega),
              unitCount_sweepEqBwd hk2 (by omega) true (rh - 1) (by omega),
              getLast_sweepEqBwd hqh_pos (by omega) false (k - 1) (by omega),
              head_sweepEqBwd (by omega) (by omega)]
          have hkeven : k % 2 = 0 := hcase2.resolve_right hr1
          have hpar : (k - rh) % 2 = 1 := by omega
          simp only [hpar, ↓reduceIte, Bool.false_eq_true]
          have hj : isUnitStep (a + (k - 1 + 1 - (k - rh))) (a + (rh - 1)) = true := by
            have : a + (k - 1 + 1 - (k - rh)) = a + (rh - 1) + 1 := by omega
            rw [this]; exact isUnitStep_succ_left _
          simp only [hj, ↓reduceIte]; omega
      have hmem_rest : ∀ x, x ∈ s1 ++ s2 ↔
          ∃ j, 1 ≤ j ∧ j < k ∧ ∃ r < (if j < rh then qh + 1 else qh), x = a + j + r * k := by
        intro x
        simp only [s1, s2, mem_append, mem_sweepEqBwd _ _ _ (by omega : k - rh ≤ (k - 1) + 1),
          mem_sweepEqBwd _ _ _ (by omega : rh - 1 ≤ (rh - 1) + 1)]
        constructor
        · rintro (⟨i, hi, r, hr, rfl⟩ | ⟨i, hi, r, hr, rfl⟩)
          · exact ⟨k - 1 - i, by omega, by omega, r, by
              have : ¬(k - 1 - i < rh) := by omega
              simp [this, hr], rfl⟩
          · exact ⟨rh - 1 - i, by omega, by omega, r, by
              have : rh - 1 - i < rh := by omega
              simp [this, hr], rfl⟩
        · rintro ⟨j, hj1, hjk, r, hr, rfl⟩
          by_cases hjr : j < rh
          · right; simp only [ite_eq_left hjr] at hr
            exact ⟨rh - 1 - j, by omega, r, hr, by congr 2; omega⟩
          · left; simp only [ite_eq_right hjr] at hr
            exact ⟨k - 1 - j, by omega, r, hr, by congr 2; omega⟩
      refine ⟨arithUp 0 1 a ++ tail, prepend_run hk2 hodd ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega) (by omega)⟩
      · exact List.append_ne_nil_of_left_ne_nil hc0ne _
      · rw [List.head_append_of_ne_nil hc0ne]; simpa using head_col_true (a := a) (k := k) (j := 0) (by omega)
      · simp only [tail, c0, s1, s2, length_append, length_col, length_sweepEqBwd, hdiv]
        zify [hrk.le, show 1 ≤ rh by omega]; ring
      · refine nodup_append_of_disjoint (nodup_col a hkpos 0 (qh + 1) true)
          (nodup_append_of_disjoint
            (nodup_sweepEqBwd a hkpos qh (k - rh) false (k - 1) (by omega) (by omega))
            (nodup_sweepEqBwd a hkpos (qh + 1) (rh - 1) true (rh - 1) (by omega) (by omega))
            fun x hx1 hx2 => by
              rw [mem_sweepEqBwd _ _ _ (by omega)] at hx1 hx2
              obtain ⟨i1, hi1, r1, _, rfl⟩ := hx1
              obtain ⟨i2, hi2, r2, _, heq⟩ := hx2
              have := col_eq (a := a) (k := k) (j₁ := k - 1 - i1) (j₂ := rh - 1 - i2)
                (by omega) (by omega) heq
              omega) ?_
        intro x hx1 hx2
        rw [mem_col] at hx1; rw [hmem_rest] at hx2
        obtain ⟨r1, _, rfl⟩ := hx1
        obtain ⟨j, hj1, hjk, r2, _, heq⟩ := hx2
        have := col_eq (a := a) (k := k) (j₁ := 0) (j₂ := j) (by omega) (by omega) heq
        omega
      · intro x
        rw [← mem_grid_iff hdiv hrk hap.le]
        simp only [tail, mem_append, hmem_rest]
        constructor
        · rintro (hc | ⟨j, hj1, hjk, r, hr, rfl⟩)
          · rw [mem_col] at hc; obtain ⟨r, hr, rfl⟩ := hc
            exact ⟨0, hkpos, r, by simp [show 0 < rh by omega, hr], rfl⟩
          · exact ⟨j, hjk, r, hr, rfl⟩
        · rintro ⟨j, hj, r, hr, rfl⟩
          by_cases hj0 : j = 0
          · left; subst hj0; rw [mem_col]
            simp only [ite_eq_left (by omega : 0 < rh)] at hr; exact ⟨r, hr, rfl⟩
          · right; exact ⟨j, by omega, hj, r, hr, rfl⟩
      · exact goodSteps_append hc0ne hrest_ne (goodSteps_col a k 0 (qh + 1) true) hs_good (Or.inl hc0_join)
      · rw [show tail = c0 ++ (s1 ++ s2) from rfl, unitCount_append hc0ne hrest_ne,
            unitCount_col a hk2 0 (qh + 1) true, hs_unit, hc0_join]
        simp only [↓reduceIte]; omega
    -- Case 3: k odd, rh odd, rh ≥ 3. Shorten run to a₁ = a - 1!
    have hk_odd : k % 2 = 1 := by omega
    have hrh3 : 3 ≤ rh := by omega
    have hk5 : 5 ≤ k := by omega
    have ha1_pos : 0 < a := by
      by_contra h
      have ha0 : a = 0 := by omega
      have hMp : p = 2 * k - 1 := by omega
      have : p - a = 1 * k + (k - 1) := by omega
      have h1 : (p - a) % k = k - 1 := by
        rw [this, show 1 * k + (k - 1) = (k - 1) + k * 1 by ring, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (by omega)]
      omega
    let a1 := a - 1
    have ha1_def : a1 + k = (p - 1) / 2 := by omega
    let q1 := (p - a1) / k
    let r1 := (p - a1) % k
    have hdiv1 : p - a1 = q1 * k + r1 := by
      simp only [q1, r1]; rw [mul_comm, Nat.div_add_mod]
    have hr1_eq : r1 = rh + 1 := by
      have : p - a1 = qh * k + (rh + 1) := by omega
      have hlt : rh + 1 < k := by omega
      have h := congrArg (· % k) this
      rw [show qh * k + (rh + 1) = (rh + 1) + k * qh by ring, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hlt] at h
      exact h
    have hq1_eq : q1 = qh := by
      have hmul : q1 * k = qh * k := by omega
      exact Nat.eq_of_mul_eq_mul_right hkpos hmul
    have hq1_ge2 : 2 ≤ q1 := by
      have hM1 : 2 * k ≤ p - a1 := by omega
      exact (Nat.le_div_iff_mul_le hkpos).2 hM1
    have hr1_lt : r1 < k := by omega
    have hr1_even : r1 % 2 = 0 := by omega
    have hs_odd : (k - r1) % 2 = 1 := by omega
    -- Zip helper for two adjacent columns (j1, j2 = j1 + 1) of heights (h1, h2) entered at top row (h1 - 1)
    -- Subcase 3a: k - r1 = 1 (i.e. r1 = k - 1), zip last tall (k-2) and last short (k-1).
    -- Subcase 3b: k - r1 ≥ 3, sweep r1 tall cols, then k - r1 - 2 short cols, then zip last two short cols (k-2, k-1).
    by_cases hs1 : k - r1 = 1
    · let t := sweepEqFwd a1 k (q1 + 1) (k - 2) true 0
      let z := (a1 + (k - 2) + q1 * k) :: (a1 + (k - 2) + (q1 - 1) * k) ::
        (col a1 k (k - 1) q1 false ++ arithUp (a1 + (k - 2)) k (q1 - 1))
      let tail := t ++ z
      have htne : t ≠ [] := sweepEqFwd_ne_nil (by omega) (by omega) true 0
      have hzne : z ≠ [] := by simp [z]
      have hcol_ne : col a1 k (k - 1) q1 false ≠ [] := col_ne_nil false (by omega)
      have hup_ne : arithUp (a1 + (k - 2)) k (q1 - 1) ≠ [] := arithUp_ne_nil (by omega)
      have hz_good : GoodSteps k z := by
        have hmid : GoodSteps k (col a1 k (k - 1) q1 false ++ arithUp (a1 + (k - 2)) k (q1 - 1)) := by
          refine goodSteps_append hcol_ne hup_ne (goodSteps_col a1 k (k - 1) q1 false)
            (goodSteps_arithUp_k _ k _) (Or.inl ?_)
          rw [getLast_col_false (by omega), head_arithUp (by omega)]
          have : a1 + (k - 1) = a1 + (k - 2) + 1 := by omega
          rw [this]; exact isUnitStep_succ_left _
        refine ⟨Or.inr ?_, ?_⟩
        · have : a1 + (k - 2) + q1 * k = (a1 + (k - 2) + (q1 - 1) * k) + k := by
            have hq : q1 * k = (q1 - 1) * k + k := by
              zify [show 1 ≤ q1 by omega]; ring
            omega
          rw [this]; exact isKStep_add_left k _
        · have hhead : (col a1 k (k - 1) q1 false ++ arithUp (a1 + (k - 2)) k (q1 - 1)).head
              (List.append_ne_nil_of_left_ne_nil hcol_ne _) = a1 + (k - 1) + (q1 - 1) * k := by
            rw [List.head_append_of_ne_nil hcol_ne]; exact head_col_false (by omega)
          cases hlst : col a1 k (k - 1) q1 false ++ arithUp (a1 + (k - 2)) k (q1 - 1) with
          | nil => exact absurd hlst (List.append_ne_nil_of_left_ne_nil hcol_ne _)
          | cons y ys =>
            have hy : y = a1 + (k - 1) + (q1 - 1) * k := by
              have := hhead; simp [hlst] at this; exact this
            refine ⟨Or.inl ?_, by rwa [← hlst]⟩
            rw [hy]
            have : a1 + (k - 1) + (q1 - 1) * k = (a1 + (k - 2) + (q1 - 1) * k) + 1 := by omega
            rw [this]; exact isUnitStep_succ_right _
      have hz_unit : unitCount z = 2 := by
        have hmid_u : unitCount (col a1 k (k - 1) q1 false ++ arithUp (a1 + (k - 2)) k (q1 - 1)) = 1 := by
          rw [unitCount_append hcol_ne hup_ne, unitCount_col a1 hk2 (k - 1) q1 false,
              unitCount_arithUp_k _ hk2 _, getLast_col_false (by omega), head_arithUp (by omega)]
          have : a1 + (k - 1) = a1 + (k - 2) + 1 := by omega
          rw [this, isUnitStep_succ_left]; simp
        have hhead : (col a1 k (k - 1) q1 false ++ arithUp (a1 + (k - 2)) k (q1 - 1)).head
            (List.append_ne_nil_of_left_ne_nil hcol_ne _) = a1 + (k - 1) + (q1 - 1) * k := by
          rw [List.head_append_of_ne_nil hcol_ne]; exact head_col_false (by omega)
        cases hlst : col a1 k (k - 1) q1 false ++ arithUp (a1 + (k - 2)) k (q1 - 1) with
        | nil => exact absurd hlst (List.append_ne_nil_of_left_ne_nil hcol_ne _)
        | cons y ys =>
          have hy : y = a1 + (k - 1) + (q1 - 1) * k := by
            have := hhead; simp [hlst] at this; exact this
          have hku : isUnitStep (a1 + (k - 2) + q1 * k) (a1 + (k - 2) + (q1 - 1) * k) = false := by
            have : a1 + (k - 2) + q1 * k = (a1 + (k - 2) + (q1 - 1) * k) + k := by
              have hq : q1 * k = (q1 - 1) * k + k := by
                zify [show 1 ≤ q1 by omega]; ring
              omega
            simp only [this, isUnitStep, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
          have hu1 : isUnitStep (a1 + (k - 2) + (q1 - 1) * k) y = true := by
            rw [hy]
            have : a1 + (k - 1) + (q1 - 1) * k = (a1 + (k - 2) + (q1 - 1) * k) + 1 := by omega
            rw [this]; exact isUnitStep_succ_right _
          rw [show z = (a1 + (k - 2) + q1 * k) :: (a1 + (k - 2) + (q1 - 1) * k) :: (y :: ys) from
            by simp [z, hlst]]
          simp only [unitCount, hku, hu1, Bool.false_eq_true, ↓reduceIte]
          rw [← hlst, hmid_u]
      have hmem_z : ∀ x, x ∈ z ↔
          (∃ r < q1 + 1, x = a1 + (k - 2) + r * k) ∨ (∃ r < q1, x = a1 + (k - 1) + r * k) := by
        intro x
        simp only [z, mem_cons, mem_append, mem_col, mem_arithUp]
        constructor
        · rintro (rfl | rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
          · left; exact ⟨q1, by omega, rfl⟩
          · left; exact ⟨q1 - 1, by omega, rfl⟩
          · right; exact ⟨r, hr, rfl⟩
          · left; exact ⟨r, by omega, rfl⟩
        · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
          · by_cases h1 : r = q1
            · left; subst h1; rfl
            · by_cases h2 : r = q1 - 1
              · right; left; subst h2; rfl
              · right; right; right; exact ⟨r, by omega, rfl⟩
          · right; right; left; exact ⟨r, hr, rfl⟩
      refine ⟨arithUp 0 1 a1 ++ tail, prepend_run hk2 hodd ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega) (by omega)⟩
      · exact List.append_ne_nil_of_left_ne_nil htne z
      · rw [List.head_append_of_ne_nil htne]
        simpa using head_sweepEqFwd (a := a1) (k := k) (by omega : 0 < q1 + 1) (by omega) true 0
      · simp only [tail, t, z, length_append, length_sweepEqFwd, length_cons, length_col, length_arithUp, hdiv1]
        have : r1 = k - 1 := by omega
        rw [this]; zify [show 1 ≤ q1 by omega, show 2 ≤ k by omega, show 1 ≤ k by omega]; ring
      · have hz_nd : z.Nodup := by
          have hmid_nd : (col a1 k (k - 1) q1 false ++ arithUp (a1 + (k - 2)) k (q1 - 1)).Nodup :=
            nodup_append_of_disjoint (nodup_col a1 hkpos (k - 1) q1 false) (nodup_arithUp _ hkpos _)
              fun x hx1 hx2 => by
                rw [mem_col] at hx1; rw [mem_arithUp] at hx2
                obtain ⟨r1', _, rfl⟩ := hx1; obtain ⟨r2', _, heq⟩ := hx2
                have := col_eq (a := a1) (k := k) (j₁ := k - 1) (j₂ := k - 2) (by omega) (by omega) heq
                omega
          refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, hmid_nd⟩⟩
          · simp only [mem_cons, mem_append, mem_col, mem_arithUp, not_or]
            refine ⟨by
              have : (q1 - 1) * k < q1 * k := Nat.mul_lt_mul_of_pos_right (by omega) hkpos
              omega, ?_, ?_⟩
            · rintro ⟨r, hr, heq⟩
              have := col_eq (a := a1) (k := k) (j₁ := k - 2) (j₂ := k - 1) (by omega) (by omega) heq
              omega
            · rintro ⟨r, hr, heq⟩
              have : r * k = q1 * k := by omega
              have := Nat.eq_of_mul_eq_mul_right hkpos this; omega
          · simp only [mem_append, mem_col, mem_arithUp, not_or]
            refine ⟨?_, ?_⟩
            · rintro ⟨r, hr, heq⟩
              have := col_eq (a := a1) (k := k) (j₁ := k - 2) (j₂ := k - 1) (by omega) (by omega) heq
              omega
            · rintro ⟨r, hr, heq⟩
              have : r * k = (q1 - 1) * k := by omega
              have := Nat.eq_of_mul_eq_mul_right hkpos this; omega
        refine nodup_append_of_disjoint (nodup_sweepEqFwd a1 hkpos (q1 + 1) (k - 2) true 0 (by omega))
          hz_nd fun x hx1 hx2 => by
            rw [mem_sweepEqFwd] at hx1; rw [hmem_z] at hx2
            obtain ⟨i, hi, r1', _, rfl⟩ := hx1
            rcases hx2 with ⟨r2', _, heq⟩ | ⟨r2', _, heq⟩
            · have := col_eq (a := a1) (k := k) (j₁ := 0 + i) (j₂ := k - 2) (by omega) (by omega) heq
              omega
            · have := col_eq (a := a1) (k := k) (j₁ := 0 + i) (j₂ := k - 1) (by omega) (by omega) heq
              omega
      · intro x
        rw [← mem_grid_iff hdiv1 hr1_lt (by omega : a1 ≤ p)]
        simp only [tail, t, mem_append, mem_sweepEqFwd, hmem_z]
        constructor
        · rintro (⟨i, hi, r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
          · exact ⟨i, by omega, r, by simp [show i < r1 by omega, hr], by ring⟩
          · exact ⟨k - 2, by omega, r, by simp [show k - 2 < r1 by omega, hr], rfl⟩
          · exact ⟨k - 1, by omega, r, by simp [show ¬(k - 1 < r1) by omega, hr], rfl⟩
        · rintro ⟨j, hj, r, hr, rfl⟩
          by_cases h1 : j < k - 2
          · left; simp only [ite_eq_left (by omega : j < r1)] at hr; exact ⟨j, h1, r, hr, by ring⟩
          · by_cases h2 : j = k - 2
            · right; left; subst h2; simp only [ite_eq_left (by omega : k - 2 < r1)] at hr; exact ⟨r, hr, rfl⟩
            · right; right; have hj_eq : j = k - 1 := by omega
              subst hj_eq; simp only [ite_eq_right (by omega : ¬(k - 1 < r1))] at hr; exact ⟨r, hr, rfl⟩
      · refine goodSteps_append htne hzne (goodSteps_sweepEqFwd (by omega) true 0) hz_good (Or.inl ?_)
        rw [getLast_sweepEqFwd (by omega) (by omega)]
        have hpar : (k - 2) % 2 = 1 := by omega
        simp only [hpar, ↓reduceIte, z, List.head_cons, Nat.add_sub_cancel]
        have heq : a1 + (k - 2) + q1 * k = (a1 + (0 + (k - 2) - 1) + q1 * k) + 1 := by omega
        rw [heq]; exact isUnitStep_succ_right _
      · rw [show tail = t ++ z from rfl, unitCount_append htne hzne,
            unitCount_sweepEqFwd hk2 (by omega) true 0, hz_unit,
            getLast_sweepEqFwd (by omega) (by omega)]
        have hpar : (k - 2) % 2 = 1 := by omega
        simp only [hpar, ↓reduceIte, z, List.head_cons, Nat.add_sub_cancel]
        have hj : isUnitStep (a1 + (0 + (k - 2) - 1) + q1 * k)
            (a1 + (k - 2) + q1 * k) = true := by
          have heq : a1 + (k - 2) + q1 * k = (a1 + (0 + (k - 2) - 1) + q1 * k) + 1 := by omega
          rw [heq]; exact isUnitStep_succ_right _
        simp only [hj, ↓reduceIte]; omega
    -- Subcase 3b: k - r1 ≥ 3 (odd). Sweep r1 tall cols, k - r1 - 2 short cols, zip (k-2, k-1).
    · have hs_ge3 : 3 ≤ k - r1 := by omega
      let t1 := sweepEqFwd a1 k (q1 + 1) r1 true 0
      let t2 := sweepEqFwd a1 k q1 (k - r1 - 2) true r1
      let z := (a1 + (k - 2) + (q1 - 1) * k) ::
        (col a1 k (k - 1) q1 false ++ arithUp (a1 + (k - 2)) k (q1 - 1))
      let tail := t1 ++ (t2 ++ z)
      have ht1ne : t1 ≠ [] := sweepEqFwd_ne_nil (by omega) (by omega) true 0
      have ht2ne : t2 ≠ [] := sweepEqFwd_ne_nil (by omega) (by omega) true r1
      have hzne : z ≠ [] := by simp [z]
      have hcol_ne : col a1 k (k - 1) q1 false ≠ [] := col_ne_nil false (by omega)
      have hup_ne : arithUp (a1 + (k - 2)) k (q1 - 1) ≠ [] := arithUp_ne_nil (by omega)
      have hz_good : GoodSteps k z := by
        have hmid : GoodSteps k (col a1 k (k - 1) q1 false ++ arithUp (a1 + (k - 2)) k (q1 - 1)) := by
          refine goodSteps_append hcol_ne hup_ne (goodSteps_col a1 k (k - 1) q1 false)
            (goodSteps_arithUp_k _ k _) (Or.inl ?_)
          rw [getLast_col_false (by omega), head_arithUp (by omega)]
          have : a1 + (k - 1) = a1 + (k - 2) + 1 := by omega
          rw [this]; exact isUnitStep_succ_left _
        have hhead : (col a1 k (k - 1) q1 false ++ arithUp (a1 + (k - 2)) k (q1 - 1)).head
            (List.append_ne_nil_of_left_ne_nil hcol_ne _) = a1 + (k - 1) + (q1 - 1) * k := by
          rw [List.head_append_of_ne_nil hcol_ne]; exact head_col_false (by omega)
        cases hlst : col a1 k (k - 1) q1 false ++ arithUp (a1 + (k - 2)) k (q1 - 1) with
        | nil => exact absurd hlst (List.append_ne_nil_of_left_ne_nil hcol_ne _)
        | cons y ys =>
          have hy : y = a1 + (k - 1) + (q1 - 1) * k := by
            have := hhead; simp [hlst] at this; exact this
          rw [show z = (a1 + (k - 2) + (q1 - 1) * k) :: (y :: ys) from by simp [z, hlst]]
          refine ⟨Or.inl ?_, by rwa [← hlst]⟩
          rw [hy]
          have : a1 + (k - 1) + (q1 - 1) * k = (a1 + (k - 2) + (q1 - 1) * k) + 1 := by omega
          rw [this]; exact isUnitStep_succ_right _
      have hz_unit : unitCount z = 2 := by
        have hmid_u : unitCount (col a1 k (k - 1) q1 false ++ arithUp (a1 + (k - 2)) k (q1 - 1)) = 1 := by
          rw [unitCount_append hcol_ne hup_ne, unitCount_col a1 hk2 (k - 1) q1 false,
              unitCount_arithUp_k _ hk2 _, getLast_col_false (by omega), head_arithUp (by omega)]
          have : a1 + (k - 1) = a1 + (k - 2) + 1 := by omega
          rw [this, isUnitStep_succ_left]; simp
        have hhead : (col a1 k (k - 1) q1 false ++ arithUp (a1 + (k - 2)) k (q1 - 1)).head
            (List.append_ne_nil_of_left_ne_nil hcol_ne _) = a1 + (k - 1) + (q1 - 1) * k := by
          rw [List.head_append_of_ne_nil hcol_ne]; exact head_col_false (by omega)
        cases hlst : col a1 k (k - 1) q1 false ++ arithUp (a1 + (k - 2)) k (q1 - 1) with
        | nil => exact absurd hlst (List.append_ne_nil_of_left_ne_nil hcol_ne _)
        | cons y ys =>
          have hy : y = a1 + (k - 1) + (q1 - 1) * k := by
            have := hhead; simp [hlst] at this; exact this
          have hu1 : isUnitStep (a1 + (k - 2) + (q1 - 1) * k) y = true := by
            rw [hy]
            have : a1 + (k - 1) + (q1 - 1) * k = (a1 + (k - 2) + (q1 - 1) * k) + 1 := by omega
            rw [this]; exact isUnitStep_succ_right _
          rw [show z = (a1 + (k - 2) + (q1 - 1) * k) :: (y :: ys) from by simp [z, hlst]]
          simp only [unitCount, hu1, ↓reduceIte]
          rw [← hlst, hmid_u]
      have hmem_z : ∀ x, x ∈ z ↔
          (∃ r < q1, x = a1 + (k - 2) + r * k) ∨ (∃ r < q1, x = a1 + (k - 1) + r * k) := by
        intro x
        simp only [z, mem_cons, mem_append, mem_col, mem_arithUp]
        constructor
        · rintro (rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
          · left; exact ⟨q1 - 1, by omega, rfl⟩
          · right; exact ⟨r, hr, rfl⟩
          · left; exact ⟨r, by omega, rfl⟩
        · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
          · by_cases h1 : r = q1 - 1
            · left; subst h1; rfl
            · right; right; exact ⟨r, by omega, rfl⟩
          · right; left; exact ⟨r, hr, rfl⟩
      have h2z_good : GoodSteps k (t2 ++ z) := by
        refine goodSteps_append ht2ne hzne (goodSteps_sweepEqFwd (by omega) true r1) hz_good (Or.inl ?_)
        rw [getLast_sweepEqFwd (by omega) (by omega)]
        have hpar : (k - r1 - 2) % 2 = 1 := by omega
        simp only [hpar, ↓reduceIte, z, List.head_cons]
        have : a1 + (k - 2) + (q1 - 1) * k = (a1 + (r1 + (k - r1 - 2) - 1) + (q1 - 1) * k) + 1 := by omega
        rw [this]; exact isUnitStep_succ_right _
      have h2z_unit : unitCount (t2 ++ z) = (k - r1 - 1) + 1 := by
        rw [unitCount_append ht2ne hzne, unitCount_sweepEqFwd hk2 (by omega) true r1, hz_unit,
            getLast_sweepEqFwd (by omega) (by omega)]
        have hpar : (k - r1 - 2) % 2 = 1 := by omega
        simp only [hpar, ↓reduceIte, z, List.head_cons]
        have hj : isUnitStep (a1 + (r1 + (k - r1 - 2) - 1) + (q1 - 1) * k)
            (a1 + (k - 2) + (q1 - 1) * k) = true := by
          have : a1 + (k - 2) + (q1 - 1) * k = (a1 + (r1 + (k - r1 - 2) - 1) + (q1 - 1) * k) + 1 := by omega
          rw [this]; exact isUnitStep_succ_right _
        simp only [hj, ↓reduceIte]; omega
      refine ⟨arithUp 0 1 a1 ++ tail, prepend_run hk2 hodd ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega) (by omega)⟩
      · exact List.append_ne_nil_of_left_ne_nil ht1ne _
      · rw [List.head_append_of_ne_nil ht1ne]
        simpa using head_sweepEqFwd (a := a1) (k := k) (by omega : 0 < q1 + 1) (by omega) true 0
      · simp only [tail, t1, t2, z, length_append, length_sweepEqFwd, length_cons, length_col, length_arithUp, hdiv1]
        zify [show 1 ≤ q1 by omega, show 2 ≤ k - r1 by omega, show r1 ≤ k by omega]; ring
      · have hz_nd : z.Nodup := by
          have hmid_nd : (col a1 k (k - 1) q1 false ++ arithUp (a1 + (k - 2)) k (q1 - 1)).Nodup :=
            nodup_append_of_disjoint (nodup_col a1 hkpos (k - 1) q1 false) (nodup_arithUp _ hkpos _)
              fun x hx1 hx2 => by
                rw [mem_col] at hx1; rw [mem_arithUp] at hx2
                obtain ⟨r1', _, rfl⟩ := hx1; obtain ⟨r2', _, heq⟩ := hx2
                have := col_eq (a := a1) (k := k) (j₁ := k - 1) (j₂ := k - 2) (by omega) (by omega) heq
                omega
          refine List.nodup_cons.2 ⟨?_, hmid_nd⟩
          simp only [mem_append, mem_col, mem_arithUp, not_or]
          refine ⟨?_, ?_⟩
          · rintro ⟨r, hr, heq⟩
            have := col_eq (a := a1) (k := k) (j₁ := k - 2) (j₂ := k - 1) (by omega) (by omega) heq
            omega
          · rintro ⟨r, hr, heq⟩
            have : r * k = (q1 - 1) * k := by omega
            have := Nat.eq_of_mul_eq_mul_right hkpos this; omega
        have h2z_nd : (t2 ++ z).Nodup :=
          nodup_append_of_disjoint (nodup_sweepEqFwd a1 hkpos q1 (k - r1 - 2) true r1 (by omega))
            hz_nd fun x hx1 hx2 => by
              rw [mem_sweepEqFwd] at hx1; rw [hmem_z] at hx2
              obtain ⟨i, hi, r1', _, rfl⟩ := hx1
              rcases hx2 with ⟨r2', _, heq⟩ | ⟨r2', _, heq⟩
              · have := col_eq (a := a1) (k := k) (j₁ := r1 + i) (j₂ := k - 2) (by omega) (by omega) heq
                omega
              · have := col_eq (a := a1) (k := k) (j₁ := r1 + i) (j₂ := k - 1) (by omega) (by omega) heq
                omega
        refine nodup_append_of_disjoint (nodup_sweepEqFwd a1 hkpos (q1 + 1) r1 true 0 (by omega))
          h2z_nd fun x hx1 hx2 => by
            rw [mem_sweepEqFwd] at hx1
            rw [mem_append] at hx2
            obtain ⟨i, hi, r1', _, rfl⟩ := hx1
            rcases hx2 with h2 | hz2
            · rw [mem_sweepEqFwd] at h2
              obtain ⟨i2, hi2, r2', _, heq⟩ := h2
              have := col_eq (a := a1) (k := k) (j₁ := 0 + i) (j₂ := r1 + i2) (by omega) (by omega) heq
              omega
            · rw [hmem_z] at hz2
              rcases hz2 with ⟨r2', _, heq⟩ | ⟨r2', _, heq⟩
              · have := col_eq (a := a1) (k := k) (j₁ := 0 + i) (j₂ := k - 2) (by omega) (by omega) heq
                omega
              · have := col_eq (a := a1) (k := k) (j₁ := 0 + i) (j₂ := k - 1) (by omega) (by omega) heq
                omega
      · intro x
        rw [← mem_grid_iff hdiv1 hr1_lt (by omega : a1 ≤ p)]
        simp only [tail, t1, t2, mem_append, mem_sweepEqFwd, hmem_z]
        constructor
        · rintro (⟨i, hi, r, hr, rfl⟩ | ⟨i, hi, r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
          · exact ⟨i, by omega, r, by simp [hi, hr], by ring⟩
          · exact ⟨r1 + i, by omega, r, by simp [show ¬(r1 + i < r1) by omega, hr], by ring⟩
          · exact ⟨k - 2, by omega, r, by simp [show ¬(k - 2 < r1) by omega, hr], rfl⟩
          · exact ⟨k - 1, by omega, r, by simp [show ¬(k - 1 < r1) by omega, hr], rfl⟩
        · rintro ⟨j, hj, r, hr, rfl⟩
          by_cases h1 : j < r1
          · left; simp only [ite_eq_left h1] at hr; exact ⟨j, h1, r, hr, by ring⟩
          · by_cases h2 : j < k - 2
            · right; left; simp only [ite_eq_right h1] at hr
              exact ⟨j - r1, by omega, r, hr, by congr 2; omega⟩
            · by_cases h3 : j = k - 2
              · right; right; left; subst h3; simp only [ite_eq_right h1] at hr; exact ⟨r, hr, rfl⟩
              · right; right; right; have hj_eq : j = k - 1 := by omega
                rw [hj_eq] at hr ⊢
                simp only [ite_eq_right (by omega : ¬(k - 1 < r1))] at hr; exact ⟨r, hr, rfl⟩
      · refine goodSteps_append ht1ne (List.append_ne_nil_of_left_ne_nil ht2ne z)
          (goodSteps_sweepEqFwd (by omega) true 0) h2z_good (Or.inl ?_)
        rw [getLast_sweepEqFwd (by omega) (by omega), List.head_append_of_ne_nil ht2ne,
            head_sweepEqFwd (by omega) (by omega)]
        have hpar : ¬(r1 % 2 = 1) := by omega
        simp only [hpar, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
        have : a1 + (0 + r1 - 1) + 1 = a1 + r1 := by omega
        rw [← this]; exact isUnitStep_succ_right _
      · rw [show tail = t1 ++ (t2 ++ z) from rfl,
            unitCount_append ht1ne (List.append_ne_nil_of_left_ne_nil ht2ne z),
            unitCount_sweepEqFwd hk2 (by omega) true 0, h2z_unit,
            getLast_sweepEqFwd (by omega) (by omega), List.head_append_of_ne_nil ht2ne,
            head_sweepEqFwd (by omega) (by omega)]
        have hpar : ¬(r1 % 2 = 1) := by omega
        simp only [hpar, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
        have hj : isUnitStep (a1 + (0 + r1 - 1)) (a1 + r1) = true := by
          have : a1 + (0 + r1 - 1) + 1 = a1 + r1 := by omega
          rw [← this]; exact isUnitStep_succ_right _
        simp only [hj, ↓reduceIte]; omega

/-- **Corollary in `ZMod p`.** For every odd `p ≥ 5` and every `κ : ZMod p` with `κ ∉ {0, 1, -1}`,
there is a duplicate-free ordering of all `p` elements of `ZMod p` whose consecutive steps are
`±1` or `±κ`, with exactly `(p - 1) / 2` steps of each. -/
theorem exists_balanced_order_zmod {p : ℕ} (hp : 5 ≤ p) (hodd : p % 2 = 1)
    (κ : ZMod p) (hκ0 : κ ≠ 0) (hκ1 : κ ≠ 1) (hκm1 : κ ≠ -1) :
    ∃ l : List ℕ, l.length = p ∧ l.Nodup ∧ (∀ x, x ∈ l ↔ x < p) ∧
      ∃ k : ℕ, 2 ≤ k ∧ k ≤ (p + 1) / 2 ∧ ((k : ZMod p) = κ ∨ (k : ZMod p) = -κ) ∧
        GoodSteps k l ∧ unitCount l = (p - 1) / 2 ∧ kCount k l = (p - 1) / 2 := by
  have : NeZero p := ⟨by omega⟩
  have hlt : κ.val < p := ZMod.val_lt κ
  have hne0 : κ.val ≠ 0 := fun h => hκ0 ((ZMod.val_eq_zero κ).1 h)
  have hne1 : κ.val ≠ 1 := fun h => hκ1 (by
    rw [← ZMod.natCast_zmod_val κ, h]; simp)
  have hne_pm1 : κ.val ≠ p - 1 := fun h => hκm1 (by
    rw [← ZMod.natCast_zmod_val κ, h, Nat.cast_sub (by omega)]; simp)
  by_cases hle : κ.val ≤ (p + 1) / 2
  · obtain ⟨l, hlen, hnd, hmem, hgood, hu, hk⟩ :=
      exists_balanced_order_nat hp hodd (by omega : 2 ≤ κ.val) hle
    exact ⟨l, hlen, hnd, hmem, κ.val, by omega, hle, Or.inl (ZMod.natCast_zmod_val κ), hgood, hu, hk⟩
  · let k := p - κ.val
    have hk2 : 2 ≤ k := by omega
    have hkhi : k ≤ (p + 1) / 2 := by omega
    have hcast : (k : ZMod p) = -κ := by
      simp only [k, Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
    obtain ⟨l, hlen, hnd, hmem, hgood, hu, hk⟩ := exists_balanced_order_nat hp hodd hk2 hkhi
    exact ⟨l, hlen, hnd, hmem, k, hk2, hkhi, Or.inr hcast, hgood, hu, hk⟩

end BalancedRatioOrder
