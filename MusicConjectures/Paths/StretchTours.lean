module

public import MusicConjectures.Paths.WindowTours

/-!
# Stretching the largest step: families with two parameters

A pattern of `WindowTours.lean` settles note clocks of `n + j L` notes for fixed steps. Here the
largest step `c` grows as well. Cut the `n` places at `g`, `g + c`, …, `g + (m - 1) c` and insert
`M` places at each cut, coloured by their step: the edges of step `c` become edges of step `c + M`,
a smaller step runs through an inserted block and comes out at its old place when it divides `M`,
and step `c` runs through the blocks and moves by `n - m c` places each time round, so `n - m c`
must divide `M` too.

* `Cuts`: where one may cut (no smaller step with a changed colour crosses a cut).
* **`Share.stretch`**: the stretched colouring still gives one closed tour of each colour.
* **`Pattern.stretch`**, `Pattern.stretch_three`: from one certificate, two parameters: the largest
  step `c + q M`, and `n + q m M + j` notes with every step dividing `j`.
* **`isHamiltonDecomposableInto_stretch`**: steps 2, 3, `6 q + 24` on `12 q + 54 + j (6 q + 24)`
  notes, for all `q` and `j`.

These are cases of Alspach's conjecture (B. Alspach, Research problem 59, Discrete Math. 50 (1984),
p. 115), not covered by the refereed theorems compared in
`notes/problems/alspach-hamilton-decomposition-abelian-cayley.md`. The preprint of Q. Peng and P.
Wu, *Hamilton decompositions of six-regular abelian Cayley graphs* (December 2026), Theorem 1,
claims every case with six neighbours. It is not refereed and we know of no confirmation. Nothing
here uses it.
-/

@[expose] public section

namespace WindowTours

variable {k : ℕ} {s : Fin k → ℕ} {n : ℕ} {col : Fin k → ℕ → Fin k} {e : Fin k} {g m M : ℕ}

/-- **Where to cut**: at `g`, `g + c`, …, `m` times, with `c = s e` the largest step. -/
structure Cuts (s : Fin k → ℕ) (n : ℕ) (col : Fin k → ℕ → Fin k) (e : Fin k) (g m : ℕ) : Prop where
  two_le : 2 ≤ m
  lt : g < s e
  small : ∀ i, i ≠ e → s i ≤ g
  last : g + (m - 1) * s e ≤ n
  room : ∀ i, i ≠ e → g + (m - 1) * s e + s i ≤ n
  /-- An edge of another step that crosses a cut keeps the colour of its step. -/
  uncut : ∀ i, i ≠ e → ∀ j < m, ∀ x < g + j * s e, g + j * s e ≤ x + s i → col i x = i
  low : n ≤ m * s e + g
  high : m * s e ≤ n + s e
  ne : n ≠ m * s e

/-- How many cuts lie at or before `x`. -/
def index (c g m x : ℕ) : ℕ := min m ((x + c - g) / c)

/-- Where the place `x` goes when `M` places are inserted at each cut. -/
def shift (c g m M x : ℕ) : ℕ := x + index c g m x * M

/-- `x` lies between the cuts number `j` and `j + 1`. -/
def At (c g m j x : ℕ) : Prop :=
  j ≤ m ∧ g + j * c ≤ x + c ∧ (j = m ∨ x < g + j * c)

theorem At.shift {c j x : ℕ} (hg : g < c) (h : At c g m j x) : shift c g m M x = x + j * M := by
  obtain ⟨h1, h2, h3⟩ := h
  have : index c g m x = j := by
    unfold index
    have h2' : j * c ≤ x + c - g := by omega
    have a := (Nat.le_div_iff_mul_le (by omega : 0 < c)).2 h2'
    rcases h3 with rfl | h3
    · omega
    · have : (x + c - g) / c < j + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by omega), add_mul]; omega
      omega
  rw [WindowTours.shift, this]

theorem exists_at {c : ℕ} (hg : g < c) (x : ℕ) : ∃ j, At c g m j x := by
  refine ⟨index c g m x, min_le_left _ _, ?_, ?_⟩
  · have : index c g m x * c ≤ x + c - g :=
      (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
    omega
  · unfold index
    rcases le_total m ((x + c - g) / c) with h | h
    · exact .inl (min_eq_left h)
    · right
      rw [min_eq_right h]
      have := Nat.lt_div_mul_add (a := x + c - g) (b := c) (by omega)
      omega

theorem shift_strictMono (c g m M : ℕ) : StrictMono (shift c g m M) := by
  intro x y h
  have : index c g m x ≤ index c g m y := min_le_min_left _ (Nat.div_le_div_right (by omega))
  have := Nat.mul_le_mul_right M this
  unfold shift; omega

open Classical in
/-- The stretched colouring: an old edge keeps its colour, an edge that starts at an inserted place
has the colour of its step. -/
noncomputable def stretched (col : Fin k → ℕ → Fin k) (c g m M : ℕ) (i : Fin k) (z : ℕ) : Fin k :=
  if h : ∃ x, shift c g m M x = z then col i h.choose else i

theorem stretched_shift (c : ℕ) (i : Fin k) (x : ℕ) :
    stretched col c g m M i (shift c g m M x) = col i x := by
  have h : ∃ y, shift c g m M y = shift c g m M x := ⟨x, rfl⟩
  rw [stretched, dite_eq_left h, (shift_strictMono c g m M).injective h.choose_spec]

theorem stretched_at {c j x : ℕ} (hg : g < c) (h : At c g m j x) (i : Fin k) :
    stretched col c g m M i (x + j * M) = col i x := by
  rw [← h.shift hg, stretched_shift]

/-- An inserted place: place `t` of the block at cut `j`. -/
def Block (c g m M j t z : ℕ) : Prop := j < m ∧ t < M ∧ z = g + j * c + j * M + t

theorem stretched_block {c j t z : ℕ} (hg : g < c) (h : Block c g m M j t z) (i : Fin k) :
    stretched col c g m M i z = i := by
  rw [stretched, dite_eq_right]
  rintro ⟨x, hx⟩
  obtain ⟨h1, h2, rfl⟩ := h
  obtain ⟨l, hl⟩ := exists_at (m := m) hg x
  rw [hl.shift hg] at hx
  obtain ⟨l1, l2, l3⟩ := hl
  rcases Nat.lt_or_ge j l with h | h
  · obtain ⟨r, rfl⟩ : ∃ r, l = j + 1 + r := ⟨l - (j + 1), by omega⟩
    have : (j + 1 + r) * c = j * c + c + r * c := by ring
    have : (j + 1 + r) * M = j * M + M + r * M := by ring
    omega
  · have := Nat.mul_le_mul_right c h
    have := Nat.mul_le_mul_right M h
    omega

/-- Every place is old or inserted. -/
theorem old_or_block {c : ℕ} (hg : g < c) (z : ℕ) :
    (∃ j x, At c g m j x ∧ z = x + j * M) ∨ ∃ j t, Block c g m M j t z := by
  by_cases h : z < g
  · exact .inl ⟨0, z, ⟨by omega, by omega, .inr (by omega)⟩, by omega⟩
  have e1 := Nat.div_add_mod (z - g) (c + M)
  have e2 := Nat.mod_lt (z - g) (by omega : 0 < c + M)
  set q := (z - g) / (c + M)
  set r := (z - g) % (c + M)
  have e3 : (c + M) * q = q * c + q * M := by ring
  have e4 : (q + 1) * c = q * c + c := by ring
  have e5 : (q + 1) * M = q * M + M := by ring
  by_cases hq : q < m
  · by_cases hr : r < M
    · exact .inr ⟨q, r, hq, hr, by omega⟩
    · exact .inl ⟨q + 1, z - (q + 1) * M, ⟨by omega, by omega, .inr (by omega)⟩, by omega⟩
  · have h1 := Nat.mul_le_mul_right c (not_lt.1 hq)
    have h2 := Nat.mul_le_mul_right M (not_lt.1 hq)
    exact .inl ⟨m, z - m * M, ⟨le_rfl, by omega, .inl rfl⟩, by omega⟩

section stretch

variable (P : Share s n col) (st : Stays s n col) (C : Cuts s n col e g m)
include P st C

/-- The steps after stretching. -/
local notation "s'" => Function.update s e (s e + M)
local notation "col'" => stretched col (s e) g m M

omit P in
theorem stays_stretched : Stays s' (n + m * M) col' := by
  intro i z hz
  rcases old_or_block (m := m) (M := M) C.lt z with ⟨j, x, hx, rfl⟩ | ⟨j, t, h⟩
  · rw [stretched_at C.lt hx]
    have hj := Nat.mul_le_mul_right M hx.1
    by_cases hi : i = e
    · subst hi
      rw [Function.update_self] at hz
      refine st i x ?_
      obtain ⟨h1, h2, h3⟩ := hx
      rcases Nat.lt_or_ge j m with h | h
      · have : (j + 1) * M ≤ m * M := Nat.mul_le_mul_right M h
        rw [add_mul] at this
        omega
      · obtain rfl : j = m := by omega
        have := C.two_le
        have := C.low
        omega
    · rw [Function.update_of_ne hi] at hz
      exact st i x (by omega)
  · exact stretched_block C.lt h i

omit P st in
/-- Crossing a cut by a small step. -/
theorem crossing {i : Fin k} (hi : i ≠ e) {j x : ℕ} (hx : At (s e) g m j x) :
    At (s e) g m j (x + s i) ∨
      (j < m ∧ x < g + j * s e ∧ g + j * s e ≤ x + s i ∧ At (s e) g m (j + 1) (x + s i)) := by
  have h0 := C.small i hi
  have h1 := C.lt
  obtain ⟨a, b, c⟩ := hx
  have e4 : (j + 1) * s e = j * s e + s e := by ring
  by_cases h : j = m ∨ x + s i < g + j * s e
  · exact .inl ⟨a, by omega, h⟩
  · right
    refine ⟨by omega, by omega, by omega, by omega, by omega, .inr (by omega)⟩

theorem before_stretched (hM : 0 < M) (hd : ∀ i, i ≠ e → s i ∣ M) (i : Fin k) {j x : ℕ}
    (hx : At (s e) g m j x) (hn : x < n) :
    col' i (before s' (n + m * M) i (x + j * M)) = col i (before s n i x) := by
  have S := stays_stretched (M := M) st C
  have h1 := C.lt
  by_cases hi : i = e
  · subst hi
    have L := P.short i i
    unfold before
    rw [Function.update_self]
    by_cases h : s i ≤ x
    · obtain ⟨l, hl⟩ := exists_at (m := m) h1 (x - s i)
      have hl' : l < m := by
        by_contra h'
        obtain ⟨a, b, -⟩ := hl
        obtain rfl : l = m := by omega
        have := C.two_le
        have := C.low
        omega
      have e4 : (l + 1) * s i = l * s i + s i := by ring
      have e5 : (l + 1) * M = l * M + M := by ring
      have hl2 : At (s i) g m (l + 1) x := by
        obtain ⟨a, b, c⟩ := hl
        exact ⟨hl', by omega, .inr (by omega)⟩
      have := (hx.shift (M := M) h1).symm.trans (hl2.shift h1)
      rw [ite_eq_left (by omega), ite_eq_left h,
        show x + j * M - (s i + M) = x - s i + l * M by omega,
        stretched_at h1 hl]
    · have hj : j ≤ 1 := by
        by_contra h'
        obtain ⟨a, b, -⟩ := hx
        have := Nat.mul_le_mul_right (s i) (show 2 ≤ j by omega)
        omega
      have hj' := Nat.mul_le_mul_right M hj
      have := Nat.mul_le_mul_right M C.two_le
      rw [ite_eq_right (by omega), ite_eq_right h, st i _ (by omega)]
      exact S i _ (by rw [Function.update_self]; omega)
  · have h2 := C.small i hi
    have p := P.pos i
    have dv := Nat.le_of_dvd hM (hd i hi)
    unfold before
    rw [Function.update_of_ne hi]
    by_cases h : s i ≤ x
    · obtain ⟨l, hl⟩ := exists_at (m := m) h1 (x - s i)
      rw [ite_eq_left (by omega), ite_eq_left h]
      rcases crossing C hi hl with h' | ⟨a, b, c, h'⟩
      · rw [Nat.sub_add_cancel h] at h'
        have := (hx.shift (M := M) h1).symm.trans (h'.shift h1)
        rw [show x + j * M - s i = x - s i + l * M by omega, stretched_at h1 hl]
      · rw [Nat.sub_add_cancel h] at h' c
        have := (hx.shift (M := M) h1).symm.trans (h'.shift h1)
        have e5 : (l + 1) * M = l * M + M := by ring
        rw [C.uncut i hi l a _ b (by omega)]
        exact stretched_block h1 (j := l) (t := x - s i + M - (g + l * s e))
          ⟨a, by omega, by omega⟩ i
    · have h0 : At (s e) g m 0 x := ⟨by omega, by omega, .inr (by omega)⟩
      have := (hx.shift (M := M) h1).symm.trans (h0.shift h1)
      rw [zero_mul, add_zero] at this
      rw [this, ite_eq_right h, ite_eq_right h, st i _ (by omega)]
      exact S i _ (by rw [Function.update_of_ne hi]; omega)

theorem before_block (i : Fin k) {j t z : ℕ} (h : Block (s e) g m M j t z) :
    col' i (before s' (n + m * M) i z) = i := by
  have S := stays_stretched (M := M) st C
  have h1 := C.lt
  obtain ⟨a, b, rfl⟩ := h
  by_cases hi : i = e
  · subst hi
    unfold before
    rw [Function.update_self]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have := P.short i i
      have := Nat.mul_le_mul_right M C.two_le
      rw [ite_eq_right (by omega)]
      exact S i _ (by rw [Function.update_self]; omega)
    · obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
      have e4 : (l + 1) * s i = l * s i + s i := by ring
      have e5 : (l + 1) * M = l * M + M := by ring
      rw [ite_eq_left (by omega)]
      exact stretched_block h1 (j := l) (t := t) ⟨by omega, b, by omega⟩ i
  · have h2 := C.small i hi
    unfold before
    rw [Function.update_of_ne hi, ite_eq_left (by omega)]
    by_cases ht : s i ≤ t
    · exact stretched_block h1 (j := j) (t := t - s i) ⟨a, by omega, by omega⟩ i
    · have hw : At (s e) g m j (g + j * s e + t - s i) :=
        ⟨by omega, by omega, .inr (by omega)⟩
      rw [show g + j * s e + j * M + t - s i = g + j * s e + t - s i + j * M by omega,
        stretched_at h1 hw]
      exact C.uncut i hi j a _ (by omega) (by omega)

omit P st C in
/-- An edge after stretching. -/
theorem hop {c i : Fin k} {z w : ℕ} (hz : z < n + m * M) (hw : w < n + m * M) (h : col' i z = c)
    (h' : w = z + s' i ∨ w + (n + m * M) = z + s' i) : Path s' (n + m * M) col' c z w :=
  .single ⟨hz, hw, i, .inl ⟨h, h'⟩⟩

omit st in
/-- Down the blocks and round: the largest step brings place `t` of the first block to `w`. -/
theorem flow {t w : ℕ} (ht : t < M) (hw : w + n = g + t + m * s e) :
    Path s' (n + m * M) col' e (g + t) w ∧
      ∀ j < m, Path s' (n + m * M) col' e (g + t) (g + j * s e + j * M + t) := by
  have h1 := C.lt
  have L := P.short e e
  have H := C.high
  have hla := C.last
  have B : ∀ j < m, col' e (g + t + j * s' e) = e := fun j hj => by
    rw [Function.update_self]
    exact stretched_block h1 (j := j) (t := t) ⟨hj, ht, by ring⟩ e
  have down : ∀ j < m, Path s' (n + m * M) col' e (g + t) (g + j * s e + j * M + t) := by
    intro j hj
    have hj1 := Nat.mul_le_mul_right (s e) (show j ≤ m - 1 by omega)
    have hj2 : (j + 1) * M ≤ m * M := Nat.mul_le_mul_right M hj
    rw [add_mul] at hj2
    have e6 : j * s' e = j * s e + j * M := by rw [Function.update_self]; ring
    have := slide (s := s') (n := n + m * M) (col := col') (c := e) (z := g + t) j
      (fun i hi => B i (by omega)) (by omega)
    rwa [e6, show g + t + (j * s e + j * M) = g + j * s e + j * M + t by omega] at this
  refine ⟨?_, down⟩
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by have := C.two_le; omega⟩
  have e4 : (r + 1) * s e = r * s e + s e := by ring
  have e5 : (r + 1) * M = r * M + M := by ring
  rw [Nat.add_sub_cancel] at hla
  refine (down r (by omega)).trans (hop (by omega) (by omega)
    (stretched_block h1 (j := r) (t := t) ⟨by omega, ht, rfl⟩ e) (.inr ?_))
  rw [Function.update_self]; omega

omit st in
theorem flow_down {d : ℕ} (hd : n = m * s e + d) (q : ℕ) {y : ℕ} (hy : g ≤ y + d)
    (h : y + q * d < g + M) : Path s' (n + m * M) col' e (y + q * d) y := by
  induction q with
  | zero => simpa using Relation.ReflTransGen.refl
  | succ q ih =>
    have e4 : (q + 1) * d = q * d + d := by ring
    have := (flow (M := M) P C (t := y + (q + 1) * d - g) (w := y + q * d) (by omega) (by omega)).1
    rw [show g + (y + (q + 1) * d - g) = y + (q + 1) * d by omega] at this
    exact this.trans (ih (by omega))

omit st in
theorem flow_up {d : ℕ} (hd : n + d = m * s e) (q : ℕ) {y : ℕ} (hy : g ≤ y)
    (h : y + q * d < g + M + d) : Path s' (n + m * M) col' e y (y + q * d) := by
  induction q with
  | zero => simpa using Relation.ReflTransGen.refl
  | succ q ih =>
    have e4 : (q + 1) * d = q * d + d := by ring
    have := (flow (M := M) P C (t := y + q * d - g) (w := y + (q + 1) * d) (by omega) (by omega)).1
    rw [show g + (y + q * d - g) = y + q * d by omega] at this
    exact (ih (by omega)).trans this

/-- An old edge becomes a path. -/
theorem old_edge (hM : 0 < M) (hd : ∀ i, i ≠ e → s i ∣ M) (hD : ((n : ℤ) - m * s e) ∣ M)
    {c i : Fin k} {x y : ℕ} (hx : x < n) (hy : y < n) (h : col i x = c)
    (h' : y = x + s i ∨ y + n = x + s i) :
    Path s' (n + m * M) col' c (shift (s e) g m M x) (shift (s e) g m M y) := by
  have h1 := C.lt
  have T := C.two_le
  obtain ⟨j, hj⟩ := exists_at (m := m) h1 x
  have hjm := Nat.mul_le_mul_right M hj.1
  rw [hj.shift h1]
  have hc : col' i (x + j * M) = c := by rw [stretched_at h1 hj, h]
  by_cases hi : i = e
  · subst hi
    have hj1 : j < m → At (s i) g m (j + 1) (x + s i) := fun hjm => by
      obtain ⟨a, b, c⟩ := hj
      have e4 : (j + 1) * s i = j * s i + s i := by ring
      exact ⟨hjm, by omega, .inr (by omega)⟩
    have e5 : (j + 1) * M = j * M + M := by ring
    have hlow := C.low
    rcases h' with rfl | h'
    · have hjlt : j < m := by
        by_contra h'
        obtain ⟨a, b, -⟩ := hj
        obtain rfl : j = m := by omega
        omega
      have := Nat.mul_le_mul_right M (show j + 1 ≤ m from hjlt)
      rw [(hj1 hjlt).shift h1]
      exact hop (by omega) (by omega) hc
        (.inl (by rw [Function.update_self]; omega))
    · obtain rfl : i = c := by rw [← h, st i x (by omega)]
      have hla := C.last
      have hhi := C.high
      have hlt : y < s i := by omega
      obtain ⟨r, hr⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      have e6 : m * s i = r * s i + s i := by rw [hr]; ring
      have e7 : m * M = r * M + M := by rw [hr]; ring
      rw [hr, Nat.add_sub_cancel] at hla
      have at0 : y < g → At (s i) g m 0 y := fun h => ⟨by omega, by omega, .inr (by omega)⟩
      have at1 : g ≤ y → At (s i) g m 1 y := fun h => ⟨by omega, by omega, .inr (by omega)⟩
      rcases Nat.lt_or_ge j m with hjm | hjm
      · have hjr : j = r := by
          obtain ⟨a, b, c⟩ := hj
          by_contra hne
          have := Nat.mul_le_mul_right (s i) (show j + 1 ≤ r by omega)
          rw [add_mul] at this
          omega
        subst hjr
        have first : Path (Function.update s i (s i + M)) (n + m * M)
            (stretched col (s i) g m M) i (x + j * M) y := hop (by omega) (by omega) hc
          (.inr (by rw [Function.update_self]; omega))
        by_cases hyg : y < g
        · rwa [(at0 hyg).shift h1, zero_mul, add_zero]
        · obtain ⟨a, b, c⟩ := hj
          obtain ⟨d, hd'⟩ : ∃ d, n + d = m * s i := ⟨m * s i - n, by omega⟩
          have : ((d : ℕ) : ℤ) ∣ M := by
            have : (n : ℤ) - m * s i = -(d : ℤ) := by
              have := congrArg (Nat.cast : ℕ → ℤ) hd'; push_cast at this; linarith
            rwa [this, neg_dvd] at hD
          obtain ⟨q, hq⟩ := Int.natCast_dvd_natCast.1 this
          rw [(at1 (by omega)).shift h1, one_mul, hq, mul_comm d q]
          rw [hq, mul_comm d q] at first
          have := flow_up (M := q * d) P C hd' q (y := y) (by omega) (by omega)
          exact first.trans this
      · obtain rfl : j = m := by have := hj.1; omega
        obtain ⟨a, b, -⟩ := hj
        have first : Path (Function.update s i (s i + M)) (n + j * M)
            (stretched col (s i) g j M) i (x + j * M) (y + M) := hop (by omega) (by omega) hc
          (.inr (by rw [Function.update_self]; omega))
        by_cases hyg : y < g
        · obtain ⟨d, hd'⟩ : ∃ d, n = j * s i + d := ⟨n - j * s i, by omega⟩
          have : ((d : ℕ) : ℤ) ∣ M := by
            have : (n : ℤ) - j * s i = (d : ℤ) := by
              have := congrArg (Nat.cast : ℕ → ℤ) hd'; push_cast at this; linarith
            rwa [this] at hD
          obtain ⟨q, hq⟩ := Int.natCast_dvd_natCast.1 this
          rw [(at0 hyg).shift h1, zero_mul, add_zero]
          rw [hq, mul_comm d q] at first ⊢
          exact first.trans (flow_down (M := q * d) P C hd' q (y := y) (by omega) (by omega))
        · rwa [(at1 (by omega)).shift h1, one_mul]
  · have h2 := C.small i hi
    have hro := C.room i hi
    rcases h' with rfl | h'
    · rcases crossing C hi hj with h' | ⟨a, b, c', h'⟩
      · rw [h'.shift h1]
        exact hop (by omega) (by omega) hc
          (.inl (by rw [Function.update_of_ne hi]; omega))
      · obtain rfl : i = c := by rw [← h, C.uncut i hi j a x b c']
        obtain ⟨q, hq⟩ := hd i hi
        have e5 : (j + 1) * M = j * M + M := by ring
        have e6 : (q + 1) * s i = M + s i := by rw [hq]; ring
        have := Nat.mul_le_mul_right M (show j + 1 ≤ m from a)
        rw [h'.shift h1, show x + s i + (j + 1) * M = x + j * M + (q + 1) * s i by omega]
        have sl := slide (s := s') (n := n + m * M) (col := col') (c := i) (z := x + j * M)
          (q + 1) ?_ ?_
        · rwa [Function.update_of_ne hi] at sl
        · intro r hr
          rw [Function.update_of_ne hi]
          rcases Nat.eq_zero_or_pos r with rfl | hr0
          · simpa using hc
          · have l1 := Nat.mul_le_mul_right (s i) (show 1 ≤ r from hr0)
            have l2 := Nat.mul_le_mul_right (s i) (show r ≤ q by omega)
            have : q * s i = M := by rw [hq]; ring
            exact stretched_block h1 (j := j) (t := x + r * s i - (g + j * s e))
              ⟨a, by omega, by omega⟩ i
        · rw [Function.update_of_ne hi]; omega
    · have h0 : At (s e) g m 0 y := ⟨by omega, by omega, .inr (by omega)⟩
      have hm : At (s e) g m m x := by
        obtain ⟨r, hr⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
        have e6 : m * s e = r * s e + s e := by rw [hr]; ring
        rw [hr, Nat.add_sub_cancel] at hro
        exact ⟨le_rfl, by omega, .inl rfl⟩
      have := (hj.shift (M := M) h1).symm.trans (hm.shift h1)
      rw [h0.shift h1, zero_mul, add_zero]
      exact hop (by omega) (by omega) hc
        (.inr (by rw [Function.update_of_ne hi]; omega))

omit st in
/-- Every inserted place is joined to an old one, in every colour. -/
theorem block_old (c : Fin k) {j t z : ℕ} (h : Block (s e) g m M j t z) :
    ∃ x < n, Path s' (n + m * M) col' c z (shift (s e) g m M x) := by
  have h1 := C.lt
  have T := C.two_le
  have L := P.short e e
  by_cases hc : c = e
  · subst hc
    obtain ⟨a, b, rfl⟩ := h
    have hlow := C.low
    have hhi := C.high
    -- back to the first block
    suffices H : ∀ t < M, ∃ x < n,
        Path (Function.update s c (s c + M)) (n + m * M) (stretched col (s c) g m M) c (g + t)
          (shift (s c) g m M x) by
      obtain ⟨x, hx, h⟩ := H t b
      exact ⟨x, hx, ((flow P C b (w := g + t + m * s c - n) (by omega)).2 j a).symm.trans h⟩
    rcases Nat.lt_or_gt_of_ne C.ne with hlt | hgt
    · -- the places go up
      obtain ⟨d, hd⟩ : ∃ d, n + d = m * s c := ⟨m * s c - n, by omega⟩
      intro t ht
      induction hr : M - t using Nat.strong_induction_on generalizing t with
      | _ r ih =>
        have f := (flow P C ht (w := g + t + d) (by omega)).1
        by_cases h : t + d < M
        · obtain ⟨x, hx, h⟩ := ih (M - (t + d)) (by omega) (t + d) h rfl
          exact ⟨x, hx, f.trans (by rw [← add_assoc] at h; exact h)⟩
        · refine ⟨g + t + d - M, by omega, ?_⟩
          have : At (s c) g m 1 (g + t + d - M) := ⟨by omega, by omega, .inr (by omega)⟩
          rwa [this.shift h1, show g + t + d - M + 1 * M = g + t + d by omega]
    · obtain ⟨d, hd⟩ : ∃ d, n = m * s c + d := ⟨n - m * s c, by omega⟩
      intro t ht
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        have f := (flow P C ht (w := g + t - d) (by omega)).1
        by_cases h : d ≤ t
        · obtain ⟨x, hx, h'⟩ := ih (t - d) (by omega) (by omega)
          exact ⟨x, hx, f.trans (by rw [← Nat.add_sub_assoc h] at h'; exact h')⟩
        · refine ⟨g + t - d, by omega, ?_⟩
          have : At (s c) g m 0 (g + t - d) := ⟨by omega, by omega, .inr (by omega)⟩
          rwa [this.shift h1, zero_mul, add_zero]
  · have h2 := C.small c hc
    have p := P.pos c
    have hro := C.room c hc
    obtain ⟨a, b, hz⟩ := h
    have hj1 := Nat.mul_le_mul_right (s e) (show j ≤ m - 1 by omega)
    have hj2 : (j + 1) * M ≤ m * M := Nat.mul_le_mul_right M a
    have e5 : (j + 1) * M = j * M + M := by ring
    have e4 : (j + 1) * s e = j * s e + s e := by ring
    induction hr : M - t using Nat.strong_induction_on generalizing t z with
    | _ r ih =>
      have f : Path s' (n + m * M) col' c z (z + s c) := hop (by omega) (by omega)
        (stretched_block h1 ⟨a, b, hz⟩ c) (.inl (by rw [Function.update_of_ne hc]))
      by_cases h : t + s c < M
      · obtain ⟨x, hx, h'⟩ := ih (M - (t + s c)) (by omega) h (z := z + s c) (by omega) rfl
        exact ⟨x, hx, f.trans h'⟩
      · refine ⟨g + j * s e + t + s c - M, by omega, ?_⟩
        have : At (s e) g m (j + 1) (g + j * s e + t + s c - M) :=
          ⟨by omega, by omega, .inr (by omega)⟩
        rwa [this.shift h1, show g + j * s e + t + s c - M + (j + 1) * M = z + s c by omega]

/-- **Stretching a step.** Insert `M` places at each of the `m` cuts: the largest step grows by `M`
and the note clock by `m M`. The colouring still gives closed tours when `M` is a multiple of the
other steps and of `n - m c`. -/
theorem Share.stretch (hM : 0 < M) (hd : ∀ i, i ≠ e → s i ∣ M) (hD : ((n : ℤ) - m * s e) ∣ M) :
    Share s' (n + m * M) col' ∧ Stays s' (n + m * M) col' := by
  have h1 := C.lt
  have T := Nat.mul_le_mul_right M C.two_le
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, stays_stretched st C⟩
  · intro i
    have := P.pos i
    by_cases hi : i = e
    · subst hi; rw [Function.update_self]; omega
    · rwa [Function.update_of_ne hi]
  · intro i j h
    by_cases hi : i = e <;> by_cases hj : j = e
    · rw [hi, hj]
    · subst hi
      rw [Function.update_self, Function.update_of_ne hj] at h
      have := C.small j hj
      omega
    · subst hj
      rw [Function.update_self, Function.update_of_ne hi] at h
      have := C.small i hi
      omega
    · rw [Function.update_of_ne hi, Function.update_of_ne hj] at h
      exact P.inj i j h
  · intro i j
    have h2 := P.short e e
    have key : ∀ i, s' i ≤ s e + M := fun i => by
      by_cases hi : i = e
      · subst hi; rw [Function.update_self]
      · rw [Function.update_of_ne hi]; have := C.small i hi; omega
    have := key i
    have := key j
    omega
  · intro c z hz
    rcases old_or_block (m := m) (M := M) h1 z with ⟨j, x, hx, rfl⟩ | ⟨j, t, h⟩
    · have hn : x < n := by
        by_contra h
        obtain ⟨a, b, c⟩ := hx
        rcases c with rfl | c
        · omega
        · have hla := C.last
          have := Nat.mul_le_mul_right (s e) (show j ≤ m by omega)
          rcases Nat.lt_or_ge j m with h' | h'
          · have := Nat.mul_le_mul_right (s e) (show j ≤ m - 1 by omega)
            omega
          · obtain rfl : j = m := by omega
            omega
      simp only [stretched_at h1 hx, before_stretched P st C hM hd _ hx hn]
      exact P.two c x hn
    · simp only [stretched_block h1 h, before_block P st C _ h]
      simp [Finset.filter_eq']
  · intro c
    have old : ∀ u < n, ∀ v < n,
        Path s' (n + m * M) col' c (shift (s e) g m M u) (shift (s e) g m M v) := by
      intro u hu v hv
      have := P.conn c u hu v hv
      induction this with
      | refl => exact .refl
      | tail _ h ih =>
        obtain ⟨a, b, i, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := h
        · exact (ih a).trans (old_edge P st C hM hd hD a b h3 h4)
        · exact (ih a).trans (old_edge P st C hM hd hD b a h3 h4).symm
    have key : ∀ z < n + m * M, ∃ x < n, Path s' (n + m * M) col' c z (shift (s e) g m M x) := by
      intro z hz
      rcases old_or_block (m := m) (M := M) h1 z with ⟨j, x, hx, rfl⟩ | ⟨j, t, h⟩
      · refine ⟨x, ?_, by rw [hx.shift h1]⟩
        by_contra h
        obtain ⟨a, b, c⟩ := hx
        have hla := C.last
        rcases Nat.lt_or_ge j m with h' | h'
        · have := Nat.mul_le_mul_right (s e) (show j ≤ m - 1 by omega)
          omega
        · obtain rfl : j = m := by omega
          omega
      · exact block_old P C c h
    intro u hu v hv
    obtain ⟨x, hx, h3⟩ := key u hu
    obtain ⟨y, hy, h4⟩ := key v hv
    exact h3.trans ((old x hx y hy).trans h4.symm)

end stretch

/-- **Two parameters.** From one certificate, a pattern with its cuts: every note clock of
`n + q m M + j` notes for the steps with the largest one `q M` longer, when all these steps
divide `j`. -/
theorem Pattern.stretch {W : ℕ} {ch : List (Fin k × ℕ × Fin k)} {t : Fin k → List ℕ}
    (P : Pattern s n W ch t) (C : Cuts s n (recolour ch) e g m) (hd : ∀ i, i ≠ e → s i ∣ M)
    (hD : ((n : ℤ) - m * s e) ∣ M) (hM : 0 < M) (q : ℕ) {N : ℕ} (hN : n + m * (q * M) ≤ N)
    (hj : ∀ i, Function.update s e (s e + q * M) i ∣ N - (n + m * (q * M))) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (SimpleGraph.circulantGraph
      (Set.range fun i => (Function.update s e (s e + q * M) i : ZMod N))) k := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [zero_mul, mul_zero, add_zero, Function.update_eq_self] at hN hj ⊢
    exact P.isHamiltonDecomposableInto hN hj
  · have := P.share.1.stretch P.share.2 C (M := q * M) (Nat.mul_pos hq hM)
      (fun i hi => (hd i hi).mul_left q) (by push_cast; exact hD.mul_left _)
    exact (this.1.add this.2 hN hj).1.isHamiltonDecomposableInto

/-- Two parameters, for three steps `a`, `b` and `c + q M`. -/
theorem Pattern.stretch_three {a b c W L : ℕ} {ch : List (Fin 3 × ℕ × Fin 3)} {t : Fin 3 → List ℕ}
    (P : Pattern ![a, b, c] n W ch t) (C : Cuts ![a, b, c] n (recolour ch) 2 g m)
    (hd : 0 < M ∧ a ∣ M ∧ b ∣ M ∧ ((n : ℤ) - m * c) ∣ M) (q : ℕ) {N : ℕ}
    (hL : a ∣ L ∧ b ∣ L ∧ (c + q * M) ∣ L) (hN : n + m * (q * M) ≤ N)
    (hj : L ∣ N - (n + m * (q * M))) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (SimpleGraph.circulantGraph
      {(a : ZMod N), (b : ZMod N), ((c + q * M : ℕ) : ZMod N)}) 3 := by
  have e : Function.update ![a, b, c] 2 (![a, b, c] 2 + q * M) = ![a, b, c + q * M] := by
    ext i; fin_cases i <;> simp [Function.update]
  have := P.stretch C (M := M) (fun i hi => by
      fin_cases i
      · exact hd.2.1
      · exact hd.2.2.1
      · exact absurd rfl hi) hd.2.2.2 hd.1 q hN (by
    rw [e]
    simp only [Fin.forall_fin_succ]
    simpa using ⟨hL.1.trans hj, hL.2.1.trans hj, hL.2.2.trans hj⟩)
  rw [e] at this
  convert this using 2
  ext x; simp [Fin.exists_fin_succ, eq_comm]

private theorem pattern_stretch : Pattern ![2, 3, 24] 54 30 [
    (0, 2, 2), (0, 3, 1), (0, 4, 1), (0, 5, 2), (0, 6, 1), (0, 7, 1), (0, 12, 1), (0, 13, 1),
    (0, 15, 1), (0, 16, 1), (0, 24, 2), (0, 26, 1), (0, 27, 2), (0, 29, 1), (1, 0, 2),
    (1, 3, 0), (1, 4, 0), (1, 5, 0), (1, 6, 0), (1, 12, 0), (1, 13, 0), (1, 14, 0),
    (1, 15, 0), (1, 24, 0), (1, 26, 0), (1, 28, 2), (2, 0, 1), (2, 2, 0), (2, 3, 1),
    (2, 4, 0), (2, 5, 0), (2, 7, 0)] ![
    [
      0, 2, 26, 29, 5, 8, 10, 12, 15, 18, 20, 22, 24, 27, 25, 23, 21, 19, 17, 14, 16, 13, 11,
      9, 6, 3, 1, 53, 51, 49, 47, 45, 43, 41, 39, 37, 35, 33, 31, 7, 4, 28, 30, 32, 34, 36,
      38, 40, 42, 44, 46, 48, 50, 52],
    [
      0, 51, 48, 45, 42, 39, 36, 33, 30, 27, 3, 5, 2, 53, 50, 47, 44, 41, 38, 35, 32, 29, 31,
      34, 37, 40, 43, 46, 49, 52, 1, 4, 6, 8, 11, 14, 12, 9, 7, 10, 13, 15, 17, 20, 23, 26,
      28, 25, 22, 19, 16, 18, 21, 24],
    [
      0, 3, 33, 9, 39, 15, 45, 21, 51, 27, 29, 53, 23, 47, 17, 41, 11, 35, 5, 7, 37, 13, 43,
      19, 49, 25, 1, 31, 28, 52, 22, 46, 16, 40, 10, 34, 4, 2, 32, 8, 38, 14, 44, 20, 50, 26,
      24, 48, 18, 42, 12, 36, 6, 30]] := by
  constructor <;> decide +kernel

private theorem cuts_stretch : Cuts ![2, 3, 24] 54 (recolour [
    (0, 2, 2), (0, 3, 1), (0, 4, 1), (0, 5, 2), (0, 6, 1), (0, 7, 1), (0, 12, 1), (0, 13, 1),
    (0, 15, 1), (0, 16, 1), (0, 24, 2), (0, 26, 1), (0, 27, 2), (0, 29, 1), (1, 0, 2),
    (1, 3, 0), (1, 4, 0), (1, 5, 0), (1, 6, 0), (1, 12, 0), (1, 13, 0), (1, 14, 0),
    (1, 15, 0), (1, 24, 0), (1, 26, 0), (1, 28, 2), (2, 0, 1), (2, 2, 0), (2, 3, 1),
    (2, 4, 0), (2, 5, 0), (2, 7, 0)]) 2 10 2 := by
  constructor <;> decide +kernel

/-- **Steps 2, 3 and `6 q + 24`** on `12 q + 54 + j (6 q + 24)` notes, for all `q` and `j`. -/
theorem isHamiltonDecomposableInto_stretch (q j : ℕ) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (SimpleGraph.circulantGraph
      {(2 : ZMod (12 * q + 54 + j * (6 * q + 24))), 3,
        ((6 * q + 24 : ℕ) : ZMod (12 * q + 54 + j * (6 * q + 24)))}) 3 := by
  have := pattern_stretch.stretch_three (M := 6) (L := 6 * q + 24) cuts_stretch
    ⟨by omega, by omega, by omega, by norm_num⟩ q (N := 12 * q + 54 + j * (6 * q + 24))
    ⟨by omega, by omega, by rw [add_comm, mul_comm]⟩ (by nlinarith [Nat.zero_le (j * (6 * q + 24))])
    ⟨j, by rw [mul_comm (6 * q + 24) j]; omega⟩
  rw [show 24 + q * 6 = 6 * q + 24 by ring] at this
  exact_mod_cast this

end WindowTours
