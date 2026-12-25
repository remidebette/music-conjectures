module

public import MusicConjectures.Paths.FibreSquare

/-!
# Two steps equal to their own opposite: a step of even index

The six neighbours are `±s`, `±r`, `a` and `b`, with `2 a = 0` and `2 b = 0`, in a finite
commutative group `A` of `4 n` elements, and `K` is `0`, `a`, `b`, `a + b`.

**`isHamiltonDecomposableInto_of_index_even`**: when `s` generates `A` modulo `K`, `r` generates a
subgroup of even index `C` modulo `K`, one of `a`, `b` is a sum of steps `±s`, `±r`, and `n ≥ 8`,
the edges split into three Hamilton cycles.

The quotient by `K` is laid out in `C` columns, the cosets of the multiples of `r`. One square is
switched between any two neighbour columns, at the heights `0, 1, 0, …, 1, 0`. The two Hamilton
cycles can then be followed (`first_walk`, `cross_walk`). An alternating square that serves in
`FibreSquare.lean` is found between the last column and the first one (`exists_turn`). The method is
our own.
-/

@[expose] public section

namespace FibreSwitches

open SimpleGraph TurnBlocks TourDirection Wheel ColourSwitch

universe v

variable {A : Type v} [AddCommGroup A] {a b : A} {n : ℕ} {P P' : Equiv.Perm A}
  {f g : ℕ → Fin 4 → A} {h h' : Fin 4} {x y x' y' z r s : A} {e e₁ : Bool}

/-! ### Directions -/

/-- `x` and `y` are next to each other on the tour `P`. -/
def Link (P : Equiv.Perm A) (x y : A) : Prop := y = P x ∨ y = P.symm x

omit [AddCommGroup A] in
theorem Link.symm (l : Link P x y) : Link P y x := by
  rcases l with rfl | rfl
  exacts [Or.inr (P.symm_apply_apply x).symm, Or.inl (P.apply_symm_apply x).symm]

/-- The tour goes from `x` to `y` (`e` true) or from `y` to `x`. -/
def Dir (P : Equiv.Perm A) (e : Bool) (x y : A) : Prop := bif e then P x = y else P y = x

omit [AddCommGroup A] in
theorem Dir.flip (d : Dir P e x y) : Dir P (!e) y x := by cases e <;> exact d

omit [AddCommGroup A] in
theorem Link.exists_dir (l : Link P x y) : ∃ e, Dir P e x y := by
  rcases l with rfl | rfl
  exacts [⟨true, rfl⟩, ⟨false, P.apply_symm_apply x⟩]

omit [AddCommGroup A] in
/-- The tour keeps its direction from one edge to the next. -/
theorem Dir.next (d : Dir P e x y) (l : Link P y z) (ne : z ≠ x) : Dir P e y z := by
  cases e
  · change P y = x at d
    rcases l with rfl | rfl
    exacts [absurd d ne, P.apply_symm_apply y]
  · change P x = y at d
    rcases l with rfl | rfl
    exacts [rfl, absurd (by rw [← d, P.symm_apply_apply]) ne]

theorem Dir.side {u : A → Bool} (d : Dir P e x y) (s : Side a b P u) : u y = u x := by
  cases e
  exacts [(s.go y).symm.trans (congrArg u d), (congrArg u d).symm.trans (s.go x)]

theorem Dir.add (d : Dir P e x y) (W : Wheel a b n P f h) (v : Fin 4) :
    Dir P e (x + spot a b v) (y + spot a b v) := by
  cases e
  exacts [(W.comm y v).trans (congrArg (· + spot a b v) d),
    (W.comm x v).trans (congrArg (· + spot a b v) d)]

omit [AddCommGroup A] in
/-- The moves with the first two tours exchanged. -/
theorem exists_swap {Q : Equiv.Perm A} (x y : A) : (∃ m, y = move ![P, P', Q] x m) ↔
    ∃ m, y = move ![P', P, Q] x m := by
  constructor <;> rintro ⟨⟨i, d⟩, rfl⟩ <;> fin_cases i
  exacts [⟨(1, d), by cases d <;> rfl⟩, ⟨(0, d), by cases d <;> rfl⟩, ⟨(2, d), by cases d <;> rfl⟩,
    ⟨(1, d), by cases d <;> rfl⟩, ⟨(0, d), by cases d <;> rfl⟩, ⟨(2, d), by cases d <;> rfl⟩]

omit [AddCommGroup A] in
theorem injective_swap {Q : Equiv.Perm A} (inj : ∀ x, Function.Injective (move ![P, P', Q] x)) (x :
    A) :
    Function.Injective (move ![P', P, Q] x) := by
  let σ : Fin 3 × Bool → Fin 3 × Bool := fun m => (Equiv.swap 0 1 m.1, m.2)
  have h1 : move ![P', P, Q] x = move ![P, P', Q] x ∘ σ := by
    funext ⟨i, d⟩
    fin_cases i <;> cases d <;> rfl
  rw [h1]
  exact (inj x).comp fun m m' e => Prod.ext ((Equiv.swap 0 1).injective (Prod.ext_iff.1 e).1)
    (Prod.ext_iff.1 e).2

/-- **A tour that closes at `a` or `b`**: three tours, with the switches of `FibreEven.lean`. -/
theorem isHamiltonDecomposableInto_of_odd_shift [Finite A] {G : SimpleGraph A} {Q : Equiv.Perm A}
    (W : Wheel a b n P f h) (W' : Wheel a b n P' g h') (even : n % 2 = 0) (large : 6 ≤ n)
    (hh : (label true h ^^ label false h) = true) (ha : a + a = 0) (hb : b + b = 0) (ab : a ≠ b)
    (turn : ∀ y, (Q y = y + a ∧ Q.symm y = y + b) ∨ (Q y = y + b ∧ Q.symm y = y + a))
    (hG : ∀ x y, G.Adj x y ↔ ∃ m, y = move ![P, P', Q] x m)
    (inj : ∀ x, Function.Injective (move ![P, P', Q] x)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  by_cases c0 : h' = 0
  · obtain ⟨τ, D, B, -, second⟩ := exists_three W W' large c0
    exact B.isHamiltonDecomposableInto W W' (by omega) (by omega) ha hb ab W.comm W'.comm turn hG
        inj
      (fun F K => K.one_long_even (by omega) (by omega) (by omega) hh) second
  · obtain ⟨τ, D, B, -, second⟩ := exists_one W W' (by omega) c0
    exact B.isHamiltonDecomposableInto W W' (by omega) (by omega) ha hb ab W.comm W'.comm turn hG
        inj
      (fun F K => K.one_long_even (by omega) (by omega) (by omega) hh) second

/-- `isHamiltonDecomposableInto_of_square` with the directions as hypotheses: the edges `x — y` and
`x' — y'` of the first tour have the same direction exactly when their lifts are on the same side.
-/
theorem isHamiltonDecomposableInto_of_dir [Finite A] {G : SimpleGraph A} {Q : Equiv.Perm A}
    (W : Wheel a b n P f h) (W' : Wheel a b n P' g h') (even : n % 2 = 0) (large : 8 ≤ n)
    (hh' : h' = 0 ∨ h' = 3) (ha : a + a = 0) (hb : b + b = 0) (ab : a ≠ b)
    (turn : ∀ y, (Q y = y + a ∧ Q.symm y = y + b) ∨ (Q y = y + b ∧ Q.symm y = y + a))
    (hG : ∀ x y, G.Adj x y ↔ ∃ m, y = move ![P, P', Q] x m)
    (inj : ∀ x, Function.Injective (move ![P, P', Q] x)) {u u' : A → Bool} (s : Side a b P u)
    (s' : Side a b P' u') (d : Dir P e x y) (d' : Dir P e₁ x' y') (hx' : P' x' = x) (hy' : P' y' =
        y)
    (hw : e₁ = e ↔ u x' = u x) (ne : u' x ≠ u' y)
    (c1 : ∀ v, y' ≠ x + spot a b v) (c2 : ∀ v, x' ≠ y + spot a b v)
    (c3 : ∀ v, P' x ≠ y + spot a b v) (c4 : ∀ v, P' y ≠ x + spot a b v) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  have k1 := d.side s
  have k2 := d'.side s
  cases e <;> cases e₁
  · exact isHamiltonDecomposableInto_of_square W W' even large hh' ha hb ab turn hG inj s s' d hy'
        hx'
      (Or.inl ⟨d', by rw [k1, k2]; exact hw.1 rfl⟩) ne.symm c2 c1 c4 c3
  · exact isHamiltonDecomposableInto_of_square W W' even large hh' ha hb ab turn hG inj s s' d hy'
        hx'
      (Or.inr ⟨d', by rw [k1]; exact fun h => absurd (hw.2 h) (by decide)⟩) ne.symm c2 c1 c4 c3
  · exact isHamiltonDecomposableInto_of_square W W' even large hh' ha hb ab turn hG inj s s' d hx'
        hy'
      (Or.inr ⟨d', by rw [k2]; exact fun h => absurd (hw.2 h) (by decide)⟩) ne c1 c2 c3 c4
  · exact isHamiltonDecomposableInto_of_square W W' even large hh' ha hb ab turn hG inj s s' d hx'
        hy'
      (Or.inl ⟨d', hw.1 rfl⟩) ne c1 c2 c3 c4

/-! ### Which square -/

/-- Multiples of `R` modulo `L`. If none of `R, 2 R, …, m R` lies between `R` and `L - R`, they are
low and high in turn. -/
theorem low_high {L R : ℤ} (hR : 1 ≤ R) (hL : 2 * R < L) (m : ℕ)
    (no : ∀ l : ℕ, 1 ≤ l → l ≤ m + 1 → ¬ (R + 1 ≤ (l * R) % L ∧ (l * R) % L ≤ L - R)) :
    (m % 2 = 0 → 1 ≤ ((m + 1 : ℕ) * R) % L ∧ ((m + 1 : ℕ) * R) % L ≤ R) ∧
      (m % 2 = 1 → L - R < ((m + 1 : ℕ) * R) % L) := by
  induction m with
  | zero =>
    refine ⟨fun _ => ?_, fun h => by omega⟩
    rw [Nat.zero_add, Nat.cast_one, one_mul, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  | succ m ih =>
    have ih := ih fun l h1 h2 => no l h1 (by omega)
    have no := no (m + 1 + 1) (by omega) le_rfl
    have e : ((m + 1 + 1 : ℕ) * R) % L = (((m + 1 : ℕ) * R) % L + R) % L := by
      rw [Int.emod_add_emod]
      congr 1
      push_cast
      ring
    rw [e] at no ⊢
    have h1 := Int.emod_lt_of_pos ((m + 1 : ℕ) * R) (show 0 < L by omega)
    generalize ((m + 1 : ℕ) * R) % L = t at *
    rcases Nat.mod_two_eq_zero_or_one m with h2 | h2
    · have := ih.1 h2
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at no ⊢
      omega
    · have := ih.2 h2
      rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)] at no ⊢
      omega

/-- The place `i` of the square: `k R` and `k' R` lead to `i` and `i + 1` modulo `L`, and `k`, `k'`
have
different parities. -/
theorem exists_turn {L R q : ℤ} (hR : 1 ≤ R) (hL : 2 * R < L) (q1 : 1 ≤ q) (qL : q < L)
    (hq : L ∣ q * R - 1) : ∃ i k k' : ℤ, R ≤ i ∧ i ≤ L - 1 - R ∧ (1 ≤ k ∧ k ≤ L - 1) ∧
      (1 ≤ k' ∧ k' ≤ L - 1) ∧ L ∣ k * R - i ∧ L ∣ k' * R - (i + 1) ∧ (k' - k) % 2 = 1 := by
  rcases Int.emod_two_eq_zero_or_one q with q2 | q2
  · -- `L` is odd
    have L2 : L % 2 = 1 := by
      by_contra h1
      have h2 : (2 : ℤ) ∣ q * R - 1 := (show (2 : ℤ) ∣ L by omega).trans hq
      have h3 : (2 : ℤ) ∣ q * R := (show (2 : ℤ) ∣ q by omega).mul_right R
      omega
    obtain ⟨m, m1, m2, m3⟩ : ∃ m : ℕ, 1 ≤ m ∧ (m : ℤ) ≤ q ∧
        (R + 1 ≤ (m * R) % L ∧ (m * R) % L ≤ L - R) := by
      by_contra no
      push Not at no
      have h1 := (low_high hR hL (q - 1).toNat fun l h2 h3 h4 => by
        have := no l h2 (by omega) h4.1
        omega).2 (by omega)
      rw [show (((q - 1).toNat + 1 : ℕ) : ℤ) = q by omega] at h1
      have h2 : q * R % L = 1 % L := Eq.symm (Int.modEq_iff_dvd.2 hq)
      rw [Int.emod_eq_of_lt (a := 1) (by omega) (by omega)] at h2
      omega
    have h1 : L ∣ m * R - (m * R) % L := Int.dvd_self_sub_emod
    have mq : (m : ℤ) ≠ q := by
      intro h2
      rw [h2] at h1 m3
      have h3 := Int.dvd_sub hq h1
      have h4 := Int.le_of_dvd (by omega) (show L ∣ q * R % L - 1 by convert h3 using 1; ring)
      omega
    refine ⟨L - (m * R) % L, L - m, q - m, by omega, by omega, by omega, by omega, ?_, ?_, by omega⟩
    · have := Int.dvd_sub (dvd_mul_left L (R - 1)) h1
      convert this using 1
      ring
    · have := Int.dvd_sub (Int.dvd_sub hq h1) (dvd_refl L)
      convert this using 1
      ring
  · have : q ≠ L - 1 := by
      rintro rfl
      have h1 := Int.dvd_sub (dvd_mul_right L R) hq
      have := Int.le_of_dvd (by omega) (show L ∣ R + 1 by convert h1 using 1; ring)
      omega
    refine ⟨R, 1, q + 1, le_rfl, by omega, by omega, by omega, by simp, ?_, by omega⟩
    convert hq using 1
    ring

/-! ### The two Hamilton cycles -/

/-- `0` and `a + b`, among the four places of a fibre. -/
theorem even_mem {K : AddSubgroup A} (hK : Fibre K a b) (v : Fin 4) :
    spot a b v ∈ AddSubgroup.zmultiples (a + b) ↔ (label true v ^^ label false v) = false := by
  have two : (a + b) + (a + b) = 0 := by rw [add_add_add_comm, hK.ha, hK.hb, add_zero]
  have key : ∀ v, spot a b v ∈ AddSubgroup.zmultiples (a + b) → v = 0 ∨ v = 3 := by
    rintro v ⟨q, hq⟩
    change q • (a + b) = _ at hq
    rcases Int.even_or_odd' q with ⟨p, rfl | rfl⟩
    · refine Or.inl (hK.inj (hq.symm.trans ?_))
      rw [mul_comm, mul_smul, two_smul, two, smul_zero]
      rfl
    · refine Or.inr (hK.inj (hq.symm.trans ?_))
      rw [add_smul, mul_comm, mul_smul, two_smul, two, smul_zero, zero_add, one_smul]
      rfl
  constructor
  · intro h1
    rcases key v h1 with rfl | rfl <;> decide
  · intro h1
    have h2 : v = 0 ∨ v = 3 := by revert h1; revert v; decide
    rcases h2 with rfl | rfl
    exacts [zero_mem _, AddSubgroup.mem_zmultiples _]

/-! ### The two walks -/

section walks

variable {L : ℤ} {H : ℕ} {u : A → Bool}

theorem not_dvd_between {z : ℤ} (h1 : 1 ≤ z) (h2 : z < L) : ¬ L ∣ z := fun h3 => by
  have := Int.le_of_dvd (by omega) h3
  omega

/-- **The first tour**, with one switched square between any two neighbour columns, at the heights
`0, 1, 0, 1, …, 0`: up the first column, down the second one, and so on. The first column and the
last one are passed whole, the opposite way round. -/
theorem first_walk {M : ℕ} (hM : 3 ≤ M) (hH : H % 2 = 1) (W : Side a b P u)
    (rr : r + r ≠ 0) (rs : r ≠ s) (rs' : r + s ≠ 0)
    (eR : ∀ i ≤ H, ∀ x : ℕ, (i < H → ¬ (M : ℤ) ∣ x - (i % 2 : ℕ)) →
      (0 < i → ¬ (M : ℤ) ∣ x - ((i - 1) % 2 : ℕ)) → Link P (x • r + i • s) (x • r + i • s + r))
    (eS : ∀ i < H, ∀ x : ℕ, ((M : ℤ) ∣ x - (i % 2 : ℕ) ∨ (M : ℤ) ∣ x - 1 - (i % 2 : ℕ)) →
      Link P (x • r + i • s) (x • r + i • s + s)) :
    ∃ e c, (∀ x : ℕ, 1 ≤ x → x < M → Dir P e (x • r) (x • r + r)) ∧
      (∀ x : ℕ, 1 ≤ x → x < M → Dir P (!e) (x • r + H • s) (x • r + H • s + r)) ∧
      ∀ x : ℕ, 1 ≤ x → x ≤ M → u (x • r) = c ∧ u (x • r + H • s) = c := by
  have nd : ∀ z : ℤ, 1 ≤ z → z < M → ¬ (M : ℤ) ∣ z := fun z => not_dvd_between
  have mid : ∀ i ≤ H, ∀ x : ℕ, 2 ≤ x → x < M → Link P (x • r + i • s) (x • r + i • s + r) :=
    fun i hi x h1 h2 => eR i hi x (fun _ => nd _ (by omega) (by omega))
      fun _ => nd _ (by omega) (by omega)
  have up_ : ∀ (x i : ℕ), (x + 1) • r + i • s = x • r + i • s + r := fun x i => by
    rw [succ_nsmul]; abel
  have right_ : ∀ (x i : ℕ), x • r + (i + 1) • s = x • r + i • s + s := fun x i => by
    rw [succ_nsmul]; abel
  have ne1 : ∀ z : A, z + r + r ≠ z := fun z h => rr (by rw [add_assoc] at h; simpa using h)
  have ne2 : ∀ z : A, z + r + s ≠ z := fun z h => rs' (by rw [add_assoc] at h; simpa using h)
  have ne3 : ∀ z : A, z + s ≠ z + r := fun z h => rs (add_left_cancel h).symm
  -- up a column
  have climb : ∀ {e : Bool} {i x₀ : ℕ}, (∀ x : ℕ, x₀ ≤ x → x < M →
      Link P (x • r + i • s) (x • r + i • s + r)) →
      Dir P e (x₀ • r + i • s) (x₀ • r + i • s + r) → ∀ x : ℕ, x₀ ≤ x → x < M →
        Dir P e (x • r + i • s) (x • r + i • s + r) := by
    intro e i x₀ link d x h1
    induction x, h1 using Nat.le_induction with
    | base => exact fun _ => d
    | succ x h1 ih =>
      intro h2
      have l := link (x + 1) (by omega) h2
      rw [up_] at l ⊢
      exact (ih (by omega)).next l (ne1 _)
  -- down a column
  have fall : ∀ {e : Bool} {i x₀ : ℕ}, (∀ x : ℕ, x₀ ≤ x → x < M →
      Link P (x • r + i • s) (x • r + i • s + r)) →
      Dir P e ((M - 1) • r + i • s + r) ((M - 1) • r + i • s) → ∀ t x : ℕ, x + t = M - 1 → x₀ ≤ x →
        Dir P e (x • r + i • s + r) (x • r + i • s) := by
    intro e i x₀ link d t
    induction t with
    | zero =>
      rintro x h1 -
      obtain rfl : x = M - 1 := by omega
      exact d
    | succ t ih =>
      intro x h1 h2
      have d1 := ih (x + 1) (by omega) (by omega)
      rw [up_] at d1
      exact d1.next (link x h2 (by omega)).symm (ne1 _).symm
  have top : ∀ i : ℕ, M • r + i • s = (M - 1) • r + i • s + r := fun i => by
    rw [← up_]; congr 2; omega
  -- the state at the even and at the odd columns
  obtain ⟨e, d0⟩ : ∃ e, Dir P e (1 • r + 0 • s) (1 • r + 0 • s + r) :=
    (eR 0 (by omega) 1 (fun _ => nd _ (by omega) (by omega)) fun h => absurd h (lt_irrefl
        _)).exists_dir
  have first := climb (x₀ := 1) (fun x h1 h2 => eR 0 (by omega) x
    (fun _ => nd _ (by omega) (by omega)) fun h => absurd h (lt_irrefl _)) d0
  have over : ∀ i < H, i % 2 = 0 → Dir P e ((M - 1) • r + i • s) ((M - 1) • r + i • s + r) →
      Dir P e (M • r + i • s) (M • r + (i + 1) • s) ∧
        Dir P e ((M - 1) • r + (i + 1) • s + r) ((M - 1) • r + (i + 1) • s) := by
    intro i hi h1 d
    have l1 := eS i hi M (Or.inl (by rw [h1]; simp))
    rw [← right_] at l1
    rw [← top] at d ⊢
    have d1 := d.next l1 (by rw [right_, top]; exact ne2 _)
    refine ⟨d1, d1.next ?_ ?_⟩
    · rw [top]
      exact (mid (i + 1) hi (M - 1) (by omega) (by omega)).symm
    · rw [right_, top i]
      exact ne3 _
  have back_ : ∀ i < H, i % 2 = 1 → Dir P e (2 • r + i • s + r) (2 • r + i • s) →
      Dir P e (2 • r + i • s) (2 • r + (i + 1) • s) ∧
        Dir P e (2 • r + (i + 1) • s) (2 • r + (i + 1) • s + r) := by
    intro i hi h1 d
    have l1 := eS i hi 2 (Or.inr (by rw [h1]; simp))
    rw [← right_] at l1
    have d1 := d.next l1 (by rw [right_]; exact ne3 _)
    refine ⟨d1, d1.next (mid (i + 1) hi 2 le_rfl (by omega)) ?_⟩
    rw [right_, add_right_comm]
    exact ne2 _
  have all : ∀ i, 2 * i < H →
      (Dir P e (2 • r + (2 * i) • s) (2 • r + (2 * i) • s + r) ∧
        u (2 • r + (2 * i) • s) = u (1 • r + 0 • s)) ∧
      Dir P e ((M - 1) • r + (2 * i + 1) • s + r) ((M - 1) • r + (2 * i + 1) • s) ∧
        u (M • r + (2 * i + 1) • s) = u (1 • r + 0 • s) := by
    intro i
    have half : ∀ i, 2 * i < H → (Dir P e (2 • r + (2 * i) • s) (2 • r + (2 * i) • s + r) ∧
        u (2 • r + (2 * i) • s) = u (1 • r + 0 • s)) →
        Dir P e ((M - 1) • r + (2 * i + 1) • s + r) ((M - 1) • r + (2 * i + 1) • s) ∧
          u (M • r + (2 * i + 1) • s) = u (1 • r + 0 • s) := by
      rintro i hi ⟨d, hu⟩
      have cl := climb (mid (2 * i) hi.le) d
      obtain ⟨d1, d2⟩ := over (2 * i) hi (by omega) (cl (M - 1) (by omega) (by omega))
      refine ⟨d2, ?_⟩
      rw [d1.side W, top, (cl (M - 1) (by omega) (by omega)).side W, ← hu]
      have : ∀ x : ℕ, 2 ≤ x → x < M → u (x • r + (2 * i) • s) = u (2 • r + (2 * i) • s) := by
        intro x h1
        induction x, h1 using Nat.le_induction with
        | base => exact fun _ => rfl
        | succ x h1 ih => exact fun h2 => by rw [up_, (cl x h1 (by omega)).side W, ih (by omega)]
      exact this _ (by omega) (by omega)
    induction i with
    | zero =>
      intro h1
      have d := first 2 (by omega) (by omega)
      have hu : u (2 • r + (2 * 0) • s) = u (1 • r + 0 • s) := by
        rw [show 2 * 0 = 0 from rfl, show (2 : ℕ) = 1 + 1 from rfl, up_, d0.side W]
      exact ⟨⟨d, hu⟩, half 0 h1 ⟨d, hu⟩⟩
    | succ i ih =>
      intro h1
      obtain ⟨-, d, hu⟩ := ih (by omega)
      have fl := fall (mid (2 * i + 1) (by omega)) d
      obtain ⟨d1, d2⟩ := back_ (2 * i + 1) (by omega) (by omega) (fl (M - 3) 2 (by omega) le_rfl)
      have h2 : Dir P e (2 • r + (2 * (i + 1)) • s) (2 • r + (2 * (i + 1)) • s + r) ∧
          u (2 • r + (2 * (i + 1)) • s) = u (1 • r + 0 • s) := by
        refine ⟨d2, ?_⟩
        rw [← hu, show 2 * (i + 1) = 2 * i + 1 + 1 by omega, d1.side W, top]
        have : ∀ t x : ℕ, x + t = M - 1 → 2 ≤ x → u (x • r + (2 * i + 1) • s) =
            u ((M - 1) • r + (2 * i + 1) • s + r) := by
          intro t
          induction t with
          | zero =>
            rintro x h3 -
            obtain rfl : x = M - 1 := by omega
            exact d.side W
          | succ t ih =>
            intro x h3 h4
            rw [(fl (t + 1) x h3 h4).side W, ← up_, ih (x + 1) (by omega) (by omega)]
        exact this (M - 3) 2 (by omega) le_rfl
      exact ⟨h2, half (i + 1) h1 h2⟩
  obtain ⟨m, rfl⟩ : ∃ m, H = 2 * m + 1 := ⟨H / 2, by omega⟩
  obtain ⟨-, d, hu⟩ := all m (by omega)
  have fl := fall (x₀ := 1) (fun x h1 h2 => eR (2 * m + 1) le_rfl x (fun h => absurd h (lt_irrefl
      _))
    fun _ => nd _ (by omega) (by omega)) d
  refine ⟨e, u (1 • r + 0 • s), fun x h1 h2 => ?_, fun x h1 h2 =>
    (fl (M - 1 - x) x (by omega) h1).flip, fun x h1 h2 => ⟨?_, ?_⟩⟩
  · simpa using first x h1 h2
  · have : ∀ x : ℕ, 1 ≤ x → x ≤ M → u (x • r + 0 • s) = u (1 • r + 0 • s) := by
      intro x h1
      induction x, h1 using Nat.le_induction with
      | base => exact fun _ => rfl
      | succ x h1 ih => exact fun h2 => by rw [up_, (first x h1 h2).side W, ih (by omega)]
    simpa using this x h1 h2
  · have : ∀ t x : ℕ, x + t = M → 1 ≤ x → u (x • r + (2 * m + 1) • s) = u (1 • r + 0 • s) := by
      intro t
      induction t with
      | zero =>
        rintro x h3 -
        obtain rfl : x = M := by omega
        exact hu
      | succ t ih =>
        intro x h3 h4
        rw [(fl t x (by omega) h4).side W, ← up_, ih (x + 1) (by omega) (by omega)]
    exact this (M - x) x (by omega) h1

/-- **The second tour across the columns**, from the first one at the height `x` to the last one. It
goes straight along `s`, or at the height 2 back and forth, and comes to the same places. -/
theorem cross_walk (hL : 3 ≤ L) (hH : H % 2 = 1) (W : Side a b P u) (rr : r + r ≠ 0) (ss : s + s ≠
    0)
    (rs : r ≠ s) (rs' : r + s ≠ 0) {y : A} {x : ℤ} (x0 : ¬ L ∣ x) (x1 : ¬ L ∣ x - 1)
    (oS : ∀ i ≤ H, ∀ t : ℕ, (i < H → ¬ L ∣ x - t - (i % 2 : ℕ) ∧ ¬ L ∣ x - t - 1 - (i % 2 : ℕ)) →
      Link P (y + i • s - t • r) (y + i • s - t • r + s))
    (oR : ∀ i ≤ H, ∀ t : ℕ, ((i < H ∧ L ∣ x - t - (i % 2 : ℕ)) ∨
      (0 < i ∧ L ∣ x - t - ((i - 1) % 2 : ℕ))) →
      Link P (y + i • s - t • r) (y + i • s - t • r + r))
    (d : Dir P e (y - s) y) :
    Dir P e (y + H • s) (y + (H + 1) • s) ∧ u (y + H • s) = u y := by
  have ne1 : ∀ z : A, z + r + r ≠ z := fun z h => rr (by rw [add_assoc] at h; simpa using h)
  have ne2 : ∀ z : A, z + r + s ≠ z := fun z h => rs' (by rw [add_assoc] at h; simpa using h)
  have ne3 : ∀ z : A, z + s ≠ z + r := fun z h => rs (add_left_cancel h).symm
  have ne4 : ∀ z : A, z + s + s ≠ z := fun z h => ss (by rw [add_assoc] at h; simpa using h)
  have right_ : ∀ i : ℕ, y + (i + 1) • s = y + i • s + s := fun i => by rw [succ_nsmul]; abel
  have small : ∀ z : ℤ, 1 ≤ z → z < L → ¬ L ∣ z := fun z => not_dvd_between
  have straight : ∀ i ≤ H, (i < H → ¬ L ∣ x - (i % 2 : ℕ) ∧ ¬ L ∣ x - 1 - (i % 2 : ℕ)) →
      Link P (y + i • s) (y + i • s + s) := fun i hi h1 => by
    simpa using oS i hi 0 (by simpa using h1)
  have even_ : ∀ i ≤ H, i % 2 = 0 → Link P (y + i • s) (y + i • s + s) := fun i hi h1 =>
    straight i hi fun _ => by rw [h1]; simpa using ⟨x0, x1⟩
  have main : ∀ i, 2 * i < H → Dir P e (y + (2 * i) • s) (y + (2 * i) • s + s) ∧
      u (y + (2 * i) • s) = u y := by
    intro i
    induction i with
    | zero =>
      intro h1
      have l := even_ 0 (by omega) rfl
      rw [show 2 * 0 = 0 from rfl]
      simp only [zero_smul, add_zero] at l ⊢
      refine ⟨d.next l fun h => ne4 (y - s) ?_, trivial⟩
      rw [sub_add_cancel, h]
    | succ i ih =>
      intro h1
      obtain ⟨d1, hu⟩ := ih (by omega)
      have l3 := even_ (2 * i + 1 + 1) (by omega) (by omega)
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
      set z := y + (2 * i) • s with hz
      have e1 : y + (2 * i + 1) • s = z + s := right_ _
      have e2 : y + (2 * i + 1 + 1) • s = z + s + s := by rw [right_, e1]
      rw [e2] at l3 ⊢
      by_cases x2 : L ∣ x - 2
      · -- back and forth
        obtain ⟨t, ht⟩ : ∃ t, z + s = t + r + r := ⟨z + s - r - r, by abel⟩
        have q1 : (2 * i + 1) % 2 = 1 := by omega
        have q2 : (2 * i + 1 + 1) % 2 = 0 := by omega
        have r1 : Link P (t + r) (t + r + r) := by
          have := oR (2 * i + 1) (by omega) 1 (Or.inl ⟨by omega, by
            rw [q1]; convert x2 using 1; push_cast; ring⟩)
          rwa [e1, ht, one_smul, add_sub_cancel_right] at this
        have r2 : Link P t (t + r) := by
          have := oR (2 * i + 1) (by omega) 2 (Or.inr ⟨by omega, by
            rw [show (2 * i + 1 - 1) % 2 = 0 by omega]; simpa using x2⟩)
          rwa [e1, ht, two_smul, add_assoc t r r, add_sub_cancel_right] at this
        have r3 : Link P t (t + s) := by
          have := oS (2 * i + 1) (by omega) 2 fun _ => by
            rw [q1]
            constructor
            · intro h2
              exact small 1 le_rfl (by omega) (by
                have := Int.dvd_sub x2 h2; convert this using 1; push_cast; ring)
            · intro h2
              exact small 2 (by omega) (by omega) (by
                have := Int.dvd_sub x2 h2; convert this using 1; push_cast; ring)
          rwa [e1, ht, two_smul, add_assoc t r r, add_sub_cancel_right] at this
        have e3 : t + r + r + s = t + s + r + r := by abel
        have r4 : Link P (t + s) (t + s + r) := by
          have := oR (2 * i + 1 + 1) (by omega) 2 (Or.inl ⟨by omega, by rw [q2]; simpa using x2⟩)
          rwa [e2, ht, e3, two_smul, add_assoc (t + s) r r, add_sub_cancel_right] at this
        have r5 : Link P (t + s + r) (t + s + r + r) := by
          have := oR (2 * i + 1 + 1) (by omega) 1 (Or.inr ⟨by omega, by
            rw [show (2 * i + 1 + 1 - 1) % 2 = 1 by omega]
            convert x2 using 1; push_cast; ring⟩)
          rwa [e2, ht, e3, one_smul, add_sub_cancel_right] at this
        rw [ht] at d1 l3 ⊢
        rw [e3] at l3 ⊢
        have d2 := d1.next r1.symm fun h => ne3 (t + r) (by rw [← ht, h])
        have d3 := d2.next r2.symm (ne1 _).symm
        have d4 := d3.next r3 (ne3 _)
        have d5 := d4.next r4 (by rw [add_right_comm]; exact ne2 _)
        have d6 := d5.next r5 (ne1 _)
        refine ⟨d6.next l3 (ne2 _), ?_⟩
        rw [d6.side W, d5.side W, d4.side W, d3.side W, d2.side W, d1.side W, hu]
      · have l2 := straight (2 * i + 1) (by omega) fun _ => by
          rw [show (2 * i + 1) % 2 = 1 by omega]
          exact ⟨by simpa using x1, by convert x2 using 2; push_cast; ring⟩
        rw [e1] at l2
        have d2 := d1.next l2 (ne4 _)
        exact ⟨d2.next l3 (ne4 _), by rw [d2.side W, d1.side W, hu]⟩
  obtain ⟨m, rfl⟩ : ∃ m, H = 2 * m + 1 := ⟨H / 2, by omega⟩
  obtain ⟨d1, hu⟩ := main m (by omega)
  have l := straight (2 * m + 1) le_rfl fun h => absurd h (lt_irrefl _)
  rw [right_ (2 * m + 1), right_ (2 * m)] at *
  exact ⟨d1.next l (ne4 _), by rw [d1.side W, hu]⟩

end walks

/-! ### The theorem -/

/-- The theorem, with `r = C R s + κ`, `n = C L` and `C = H + 1` even, for `2 R < L`. -/
theorem of_multiple [Finite A] {K : AddSubgroup A} (hK : Fibre K a b) (six : Apart ![r, s] a b)
    (card : Nat.card A = 4 * n) {H L R q : ℕ} (hn : n = (H + 1) * L) (hH : H % 2 = 1)
    (large : 8 ≤ n) (st : Steps (r : A ⧸ K) (s : A ⧸ K)) {w : ℕ → ℤ} {c' : ℤ}
    (G : Grid (r : A ⧸ K) (s : A ⧸ K) L H c') (hw : ∀ i < H, w i = (i % 2 : ℕ))
    (V : Valid (r : A ⧸ K) (s : A ⧸ K) (Grid.corners (r : A ⧸ K) (s : A ⧸ K) H w))
    (C₁ : (switched (r : A ⧸ K) (s : A ⧸ K) (Grid.corners (r : A ⧸ K) (s : A ⧸ K) H w)).Connected)
    (C₂ : (switched (s : A ⧸ K) (r : A ⧸ K) (Grid.corners (r : A ⧸ K) (s : A ⧸ K) H w)).Connected)
    (order : addOrderOf (s : A ⧸ K) = n) (hR : 1 ≤ R) (hL : 2 * R < L)
    (hq : (L : ℤ) ∣ q * R - 1) (q1 : 1 ≤ q) (qL : q < L) {κ : Fin 4}
    (hr : r = ((H + 1) * R) • s + spot a b κ) (oκ : (label true κ ^^ label false κ) = true)
    (ns : n • s ∈ AddSubgroup.zmultiples (a + b)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {r, s, a, b}) 3 := by
  have ha := hK.ha
  have hb := hK.hb
  have nE : n % 2 = 0 := by
    rw [hn, Nat.mul_mod, show (H + 1) % 2 = 0 by omega, Nat.zero_mul, Nat.zero_mod]
  have mk0 : ∀ v, ((spot a b v : A) : A ⧸ K) = 0 := fun v =>
    (QuotientAddGroup.eq_zero_iff _).2 ((hK.mem _).2 ⟨v, rfl⟩)
  obtain ⟨P, P', Q, f, g, h, h', W, W', turn, hG, inj, out', all, all'⟩ :=
    exists_wheels_of hK six st card (by omega) V C₁ C₂
  by_cases hh : (label true h ^^ label false h) = true
  · exact isHamiltonDecomposableInto_of_odd_shift W W' nE (by omega) hh ha hb six.ne turn hG inj
  by_cases hh' : (label true h' ^^ label false h') = true
  · exact isHamiltonDecomposableInto_of_odd_shift W' W nE (by omega) hh' ha hb six.ne turn
      (fun x y => (hG x y).trans (exists_swap x y)) (injective_swap inj)
  rw [Bool.not_eq_true] at hh hh'
  obtain ⟨u, su⟩ := W.exists_side hh
  obtain ⟨u', su'⟩ := W'.exists_side hh'
  -- multiples of `s` modulo `K`
  have zero : ∀ i : ℤ, i • (s : A ⧸ K) = 0 ↔ (n : ℤ) ∣ i := fun i => by
    rw [← order, addOrderOf_dvd_iff_zsmul_eq_zero]
  have eq_ : ∀ i j : ℤ, i • (s : A ⧸ K) = j • (s : A ⧸ K) ↔ (n : ℤ) ∣ i - j := fun i j => by
    rw [← zero, sub_smul, sub_eq_zero]
  have rc : (r : A ⧸ K) = ((H + 1) * R : ℤ) • (s : A ⧸ K) := by
    rw [hr, QuotientAddGroup.mk_add, mk0, add_zero, QuotientAddGroup.mk_nsmul, ← natCast_zsmul]
    push_cast
    rfl
  have nz : (n : ℤ) = (H + 1) * L := by exact_mod_cast hn
  have dn : ∀ w : ℤ, (L : ℤ) ∣ w → (n : ℤ) ∣ (H + 1) * w := fun w h1 => by
    rw [nz]
    exact mul_dvd_mul_left _ h1
  have rr : r + r ≠ 0 := fun e => st.left (by rw [← QuotientAddGroup.mk_add, e]; rfl)
  have ss : s + s ≠ 0 := fun e => st.right (by rw [← QuotientAddGroup.mk_add, e]; rfl)
  have rs : r ≠ s := fun e => st.ne (by rw [e])
  have rs' : r + s ≠ 0 := fun e => st.ne_neg (by rw [← QuotientAddGroup.mk_add, e]; rfl)
  -- the switched squares, by column and height
  have mem : ∀ i ≤ H, ∀ j : ℤ, place (r : A ⧸ K) (s : A ⧸ K) i j ∈
      Grid.corners (r : A ⧸ K) (s : A ⧸ K) H w ↔ i < H ∧ (L : ℤ) ∣ j - (i % 2 : ℕ) := by
    intro i hi j
    rw [G.mem_corners (by omega) hi]
    exact and_congr_right fun h1 => by rw [hw i h1]
  have memr : ∀ i ≤ H, ∀ j : ℤ, place (r : A ⧸ K) (s : A ⧸ K) i j - (r : A ⧸ K) ∈
      Grid.corners (r : A ⧸ K) (s : A ⧸ K) H w ↔ i < H ∧ (L : ℤ) ∣ j - 1 - (i % 2 : ℕ) := by
    intro i hi j
    rw [Grid.place_sub_left, mem i hi]
  have mems : ∀ i ≤ H, ∀ j : ℤ, place (r : A ⧸ K) (s : A ⧸ K) i j - (s : A ⧸ K) ∈
      Grid.corners (r : A ⧸ K) (s : A ⧸ K) H w ↔ 0 < i ∧ (L : ℤ) ∣ j - ((i - 1) % 2 : ℕ) := by
    intro i hi j
    rcases Nat.eq_zero_or_pos i with rfl | h1
    · rw [G.place_zero_sub, mem H le_rfl]
      exact ⟨fun h => absurd h.1 (lt_irrefl _), fun h => absurd h.1 (lt_irrefl _)⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
      rw [Grid.place_sub_right, mem i (by omega)]
      exact ⟨fun h => ⟨h1, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
  have cls : ∀ i x : ℕ, ((x • r + i • s : A) : A ⧸ K) = place (r : A ⧸ K) (s : A ⧸ K) i x :=
    fun i x => by
      rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_nsmul, place,
        natCast_zsmul, add_comm]
  -- the first tour
  obtain ⟨e, c, Dfirst, Dlast, uc⟩ := first_walk (M := L) (by have := G.three_le; omega) hH su rr
      rs rs'
    (fun i hi x h1 h2 => all _ r (by simp) (adj_left st
      (by rw [cls, mem i hi]; exact fun h => h1 h.1 h.2)
      (by rw [cls, mems i hi]; exact fun h => h2 h.1 h.2)))
    fun i hi x h1 => all _ s (by simp) (adj_right st (by
      rw [cls, mem i hi.le, memr i hi.le]
      exact h1.imp (fun h => ⟨hi, h⟩) fun h => ⟨hi, h⟩))
  -- the second tour
  have oS : ∀ i ≤ H, ∀ (j : ℤ) (z : A), (z : A ⧸ K) = place (r : A ⧸ K) (s : A ⧸ K) i j →
      (i < H → ¬ (L : ℤ) ∣ j - (i % 2 : ℕ) ∧ ¬ (L : ℤ) ∣ j - 1 - (i % 2 : ℕ)) →
        Link P' z (z + s) := fun i hi j z hz h1 =>
    all' z s (by simp) (adj_left st.symm
      (by rw [hz, mem i hi]; exact fun h => (h1 h.1).1 h.2)
      (by rw [hz, memr i hi]; exact fun h => (h1 h.1).2 h.2))
  have oR : ∀ i ≤ H, ∀ (j : ℤ) (z : A), (z : A ⧸ K) = place (r : A ⧸ K) (s : A ⧸ K) i j →
      ((i < H ∧ (L : ℤ) ∣ j - (i % 2 : ℕ)) ∨ (0 < i ∧ (L : ℤ) ∣ j - ((i - 1) % 2 : ℕ))) →
        Link P' z (z + r) := fun i hi j z hz h1 =>
    all' z r (by simp) (adj_right st.symm (by rw [hz, mem i hi, mems i hi]; exact h1))
  have height : ∀ i : ℕ, ((((H + 1) * i) • s : A) : A ⧸ K) =
      place (r : A ⧸ K) (s : A ⧸ K) 0 (i * q : ℕ) := fun i => by
    rw [place, zero_smul, zero_add, rc, smul_smul, QuotientAddGroup.mk_nsmul, ← natCast_zsmul, eq_]
    have := dn _ (hq.mul_left (-i : ℤ))
    convert this using 1
    push_cast
    ring
  have clsub : ∀ (y : A) (x : ℤ), (y : A ⧸ K) = place (r : A ⧸ K) (s : A ⧸ K) 0 x → ∀ i t : ℕ,
      ((y + i • s - t • r : A) : A ⧸ K) = place (r : A ⧸ K) (s : A ⧸ K) i (x - t) :=
    fun y x hy i t => by
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, hy, QuotientAddGroup.mk_nsmul,
        QuotientAddGroup.mk_nsmul, place, place, sub_smul, natCast_zsmul, zero_smul, zero_add]
      abel
  obtain ⟨e', d0⟩ : ∃ e', Dir P' e' (((H + 1) * R + H) • s) (((H + 1) * R + H) • s + s) := by
    refine (oS H le_rfl (R * q : ℕ) _ ?_ fun h => absurd h (lt_irrefl _)).exists_dir
    rw [add_smul]
    simpa using clsub _ _ (height R) H 0
  have along_ : ∀ i : ℕ, R ≤ i → i < L → Dir P' e' (((H + 1) * i + H) • s)
      (((H + 1) * i + H) • s + s) ∧ u' (((H + 1) * i + H) • s) = u' (((H + 1) * R + H) • s) := by
    intro i h1
    induction i, h1 using Nat.le_induction with
    | base => exact fun _ => ⟨d0, rfl⟩
    | succ i h1 ih =>
      intro h2
      obtain ⟨d1, hu⟩ := ih (by omega)
      have hy := height (i + 1)
      set y := ((H + 1) * (i + 1)) • s with hy'
      have e1 : ((H + 1) * i + H) • s + s = y := by
        rw [← succ_nsmul, hy']; congr 1
      rw [e1] at d1
      have e2 : ((H + 1) * i + H) • s = y - s := by rw [← e1, add_sub_cancel_right]
      have x0 : ¬ (L : ℤ) ∣ ((i + 1) * q : ℕ) := fun h3 => by
        have h4 := Int.dvd_sub (h3.mul_left (R : ℤ)) (hq.mul_left ((i : ℤ) + 1))
        refine not_dvd_between (by omega) (by omega) (show (L : ℤ) ∣ (i : ℤ) + 1 by
          convert h4 using 1; push_cast; ring)
      have x1 : ¬ (L : ℤ) ∣ ((i + 1) * q : ℕ) - 1 := fun h3 => by
        have h4 := Int.dvd_sub (h3.mul_left (R : ℤ)) (hq.mul_left ((i : ℤ) + 1))
        refine not_dvd_between (by omega) (by omega) (show (L : ℤ) ∣ (i : ℤ) + 1 - R by
          convert h4 using 1; push_cast; ring)
      obtain ⟨d2, hu2⟩ := cross_walk G.three_le hH su' rr ss rs rs' x0 x1
        (fun j hj t h3 => oS j hj _ _ (clsub y _ hy j t) h3)
        (fun j hj t h3 => oR j hj _ _ (clsub y _ hy j t) h3) (e2 ▸ d1)
      have e3 : ((H + 1) * (i + 1) + H) • s = y + H • s := by rw [add_smul]
      rw [e3]
      refine ⟨?_, ?_⟩
      · rwa [succ_nsmul, ← add_assoc] at d2
      · rw [hu2, d1.side su', hu]
  -- the square
  obtain ⟨i, k, k', i1, i2, ⟨k1, k2⟩, ⟨k1', k2'⟩, hk, hk', odd⟩ :=
    exists_turn (L := L) (R := R) (q := q) (by omega) (by omega) (by omega) (by omega) hq
  lift i to ℕ using by omega
  lift k to ℕ using by omega
  lift k' to ℕ using by omega
  set z := ((H + 1) * i + H) • s with hz
  have in_ : ∀ {x y : A}, (x : A ⧸ K) = y → ∃ v, y = x + spot a b v := fun {x y} h => by
    obtain ⟨v, hv⟩ := (hK.mem _).1 (QuotientAddGroup.eq.1 h)
    exact ⟨v, by rw [← hv, add_neg_cancel_left]⟩
  have kr : ∀ k : ℕ, ((k • r : A) : A ⧸ K) = ((H + 1) * R * k : ℤ) • (s : A ⧸ K) := fun k => by
    rw [QuotientAddGroup.mk_nsmul, rc, ← natCast_zsmul, smul_smul]
    congr 1
    ring
  have js : ∀ j : ℕ, ((j • s : A) : A ⧸ K) = (j : ℤ) • (s : A ⧸ K) := fun j => by
    rw [QuotientAddGroup.mk_nsmul, natCast_zsmul]
  obtain ⟨v, hv⟩ : ∃ v, z = k • r + H • s + spot a b v := in_ (by
    rw [QuotientAddGroup.mk_add, kr, js, js, ← add_smul, eq_]
    convert dn _ hk using 1
    push_cast
    ring)
  obtain ⟨w', hw'⟩ : ∃ w', z + s = k' • r + spot a b w' := in_ (by
    rw [kr, hz, ← succ_nsmul, js, eq_]
    convert dn _ hk' using 1
    push_cast
    ring)
  have Dz : Dir P (!e) z (z + r) := by
    have := (Dlast k (by omega) (by omega)).add W v
    rwa [add_right_comm _ r, ← hv] at this
  have Dw : Dir P e (z + s) (z + s + r) := by
    have := (Dfirst k' (by omega) (by omega)).add W w'
    rwa [add_right_comm _ r, ← hw'] at this
  have uz : u z = (c ^^ (label true v ^^ label false v)) := by
    rw [hv, su.spot, (uc k (by omega) (by omega)).2]
  have uw : u (z + s) = (c ^^ (label true w' ^^ label false w')) := by
    rw [hw', su.spot, (uc k' (by omega) (by omega)).1]
  -- `v` and `w'` have different parities
  let Z := AddSubgroup.zmultiples (a + b)
  have vw : (label true v ^^ label false v) ≠ (label true w' ^^ label false w') := by
    intro h1
    have h2 : spot a b (plus v w') ∈ Z := by
      rw [even_mem hK, label_plus, label_plus]
      revert h1
      generalize label true v = x₁
      generalize label false v = x₂
      generalize label true w' = x₃
      generalize label false w' = x₄
      revert x₁ x₂ x₃ x₄
      decide
    have h3 : spot a b κ ∉ Z := fun h3 => by
      rw [even_mem hK, oκ] at h3
      exact absurd h3 (by decide)
    have two : ∀ v, spot a b v + spot a b v = 0 := fun v => by
      rw [← spot_plus ha hb, plus_self]; rfl
    obtain ⟨p, hp⟩ : ∃ p : ℤ, (k' : ℤ) - k = 2 * p + 1 := ⟨((k' : ℤ) - k) / 2, by omega⟩
    -- `C s` counted in two ways
    have h4 : (H + 1) • s = ((k' : ℤ) - k) • r + spot a b (plus v w') := by
      have h5 : k • r + H • s + spot a b v + s = k' • r + spot a b w' := by rw [← hv, hw']
      have h7 : (H + 1) • s = k' • r + spot a b w' - k • r - spot a b v := by
        rw [← h5, succ_nsmul]; abel
      have h8 : -spot a b v = spot a b v := neg_eq_of_add_eq_zero_left (two v)
      rw [h7, spot_plus ha hb, sub_smul, natCast_zsmul, natCast_zsmul,
        sub_eq_add_neg _ (spot a b v), h8]
      abel
    have h5 : (((H + 1 : ℕ) : ℤ) - ((k' : ℤ) - k) * ((H + 1) * R : ℕ)) • s =
        spot a b κ + spot a b (plus v w') := by
      have h6 : ((k' : ℤ) - k) • spot a b κ = spot a b κ := by
        rw [hp, add_smul, one_smul, mul_comm, mul_smul, two_smul, two, smul_zero, zero_add]
      have h7 : ((k' : ℤ) - k) • r = (((k' : ℤ) - k) * ((H + 1) * R : ℕ)) • s + spot a b κ := by
        conv_lhs => rw [hr, smul_add, h6, ← natCast_zsmul, smul_smul]
      rw [sub_smul, natCast_zsmul, h4, h7]
      abel
    have h6 : (n : ℤ) ∣ ((H + 1 : ℕ) : ℤ) - ((k' : ℤ) - k) * ((H + 1) * R : ℕ) := by
      rw [← zero, ← QuotientAddGroup.mk_zsmul, h5, QuotientAddGroup.mk_add, mk0, mk0, add_zero]
    obtain ⟨c, hc⟩ := h6
    rw [hc, mul_comm, mul_smul, natCast_zsmul] at h5
    have h7 : spot a b κ + spot a b (plus v w') ∈ Z := h5 ▸ zsmul_mem ns c
    exact h3 ((add_mem_cancel_right h2).1 h7)
  -- the two edges of the second tour
  obtain ⟨O2, u2⟩ := along_ i (by omega) (by omega)
  have zr : z + r = ((H + 1) * (i + R) + H) • s + spot a b κ := by
    rw [hz, hr, ← add_assoc, ← add_smul]
    congr 2
    ring
  obtain ⟨O4, u4⟩ := along_ (i + R) (by omega) (by omega)
  have O3 : Dir P' e' (z + r) (z + r + s) := by
    have := O4.add W' κ
    rwa [add_right_comm _ s, ← zr] at this
  have uo : u' (z + r) ≠ u' z := by
    rw [zr, su'.spot, u4, oκ, u2]
    cases u' (((H + 1) * R + H) • s) <;> decide
  -- places of different classes
  have apart : ∀ {x y d : A}, y = x + d → (d : A ⧸ K) ≠ 0 → ∀ v, y ≠ x + spot a b v := by
    rintro x y d rfl h1 v h2
    exact h1 (by rw [add_left_cancel h2, mk0])
  have apart' : ∀ {x y d : A}, x = y + d → (d : A ⧸ K) ≠ 0 → ∀ v, y ≠ x + spot a b v := by
    rintro x y d rfl h1 v h2
    refine h1 ?_
    have h3 : d = -spot a b v := by
      rw [eq_neg_iff_add_eq_zero]
      have : y + (d + spot a b v) = y + 0 := by rw [← add_assoc, ← h2, add_zero]
      exact add_left_cancel this
    rw [h3, QuotientAddGroup.mk_neg, mk0, neg_zero]
  have n1 : ((r - s : A) : A ⧸ K) ≠ 0 := fun h1 => st.ne (sub_eq_zero.1 h1)
  have n2 : ((r + s : A) : A ⧸ K) ≠ 0 := fun h1 => st.ne_neg h1
  -- an edge of the first tour is not one of the second
  have cross : ∀ {x y : A}, Link P x y → (∃ t ∈ ({r, -r, s, -s} : Set A), y = x + t) →
      ∀ v, P' x ≠ y + spot a b v := by
    rintro x y l ⟨t, ht, rfl⟩ v h1
    obtain ⟨t', ht', h2⟩ := out' x
    have h3 : t' = t := class_inj st t' ht' t ht (by
      rw [h2, add_assoc] at h1
      rw [add_left_cancel h1, QuotientAddGroup.mk_add, mk0, add_zero])
    rw [h3] at h2
    rcases l with h4 | h4
    · exact absurd (inj x (a₁ := (0, true)) (a₂ := (1, true)) (h4.symm.trans h2.symm)) (by decide)
    · exact absurd (inj x (a₁ := (0, false)) (a₂ := (1, true)) (h4.symm.trans h2.symm)) (by decide)
  have linkD : ∀ {e : Bool} {x y : A}, Dir P e x y → Link P x y := fun {e x y} d => by
    cases e
    exacts [Or.inr ((Equiv.eq_symm_apply P).2 d), Or.inl (Eq.symm d)]
  have fwd : ∀ x : A, ∃ t ∈ ({r, -r, s, -s} : Set A), x + r = x + t := fun x => ⟨r, by simp, rfl⟩
  have bwd : ∀ x : A, ∃ t ∈ ({r, -r, s, -s} : Set A), x = x + r + t := fun x => ⟨-r, by simp, by
      abel⟩
  have hs' : h' = 0 ∨ h' = 3 := by revert hh'; generalize h' = l; revert l; decide
  have flag : ((!e) = e ↔ u z = u (z + s)) := by
    refine ⟨fun h1 => absurd h1 (by cases e <;> decide), fun h1 => absurd ?_ vw⟩
    rw [uz, uw] at h1
    exact (Bool.xor_right_inj).1 h1
  have n3 : u' (z + s) ≠ u' (z + s + r) := by
    rw [O2.side su', add_right_comm, O3.side su']
    exact uo.symm
  cases e'
  · refine isHamiltonDecomposableInto_of_dir W W' nE large hs' ha hb six.ne turn hG inj su
        su'
      Dz Dw O2 (add_right_comm z s r ▸ O3) ?_ uo.symm (apart (d := r + s) (by abel) n2)
      (apart' (d := r - s) (by abel) n1) (cross (linkD Dz) (fwd z))
      (cross (linkD Dz).symm (bwd z))
    rw [eq_comm, flag, eq_comm]
  · exact isHamiltonDecomposableInto_of_dir W W' nE large hs' ha hb six.ne turn hG inj su
        su'
      Dw Dz O2 (add_right_comm z s r ▸ O3) flag n3 (apart' (d := s - r) (by abel) (fun h1 => n1 (by
        rw [← neg_sub, QuotientAddGroup.mk_neg, h1, neg_zero])))
      (apart' (d := r + s) (by abel) n2) (cross (linkD Dw) (fwd _)) (cross (linkD Dw).symm (bwd _))

/-- The two steps exchanged. -/
theorem _root_.TurnBlocks.Apart.symm (six : Apart ![r, s] a b) : Apart ![s, r] a b := by
  refine ⟨fun m m' h => ?_, fun i => ?_, fun i => ?_, fun i => ?_, six.a0, six.b0, six.ne⟩
  · have := @six.steps (Equiv.swap 0 1 m.1, m.2) (Equiv.swap 0 1 m'.1, m'.2) (by
      obtain ⟨i, d⟩ := m
      obtain ⟨j, d'⟩ := m'
      fin_cases i <;> fin_cases j <;> exact h)
    exact Prod.ext ((Equiv.swap 0 1).injective (Prod.ext_iff.1 this).1) (Prod.ext_iff.1 this).2
  all_goals fin_cases i
  exacts [six.zero 1, six.zero 0, six.left 1, six.left 0, six.right 1, six.right 0]

/-- The theorem, when `r` is `C R s` modulo `K`, with `C` even and `R` below `L / 2`, `n = C L`. -/
theorem of_class_multiple [Finite A] {K : AddSubgroup A} (hK : Fibre K a b) (six : Apart ![r, s] a
    b)
    (card : Nat.card A = 4 * n) {H L R : ℕ} (hn : n = (H + 1) * L) (hH : H % 2 = 1) (large : 8 ≤ n)
    (st : Steps (r : A ⧸ K) (s : A ⧸ K)) (hs : ∀ v, s + s ≠ spot a b v)
    (hr : ∀ v, r + r ≠ spot a b v) (one : AddSubgroup.closure {s, a, b} = ⊤)
    (order : addOrderOf (s : A ⧸ K) = n) (top : AddSubgroup.zmultiples (s : A ⧸ K) = ⊤)
    (idx : (AddSubgroup.zmultiples (r : A ⧸ K)).index = H + 1)
    (rc : (r : A ⧸ K) = ((H + 1) * R) • (s : A ⧸ K)) (hR : 1 ≤ R) (hL : 2 * R < L)
    (cop : R.Coprime L)
    (mem : a ∈ AddSubgroup.closure {s, r} ∨ b ∈ AddSubgroup.closure {s, r}) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {r, s, a, b}) 3 := by
  have ha := hK.ha
  have hb := hK.hb
  have mk0 : ∀ v, ((spot a b v : A) : A ⧸ K) = 0 := fun v =>
    (QuotientAddGroup.eq_zero_iff _).2 ((hK.mem _).2 ⟨v, rfl⟩)
  -- the switched squares
  have gen : AddSubgroup.closure {(r : A ⧸ K), (s : A ⧸ K)} = ⊤ := by
    rw [← top_le_iff, ← top, AddSubgroup.zmultiples_le]
    exact AddSubgroup.subset_closure (by simp)
  obtain ⟨c', G⟩ : ∃ c', Grid (r : A ⧸ K) (s : A ⧸ K) L H c' := by
    obtain ⟨l, H', c, G, h1⟩ := exists_grid_index st gen
    obtain rfl : H' = H := by omega
    have h2 : addOrderOf (r : A ⧸ K) = L := by
      have := AddSubgroup.card_mul_index (AddSubgroup.zmultiples (r : A ⧸ K))
      rw [Nat.card_zmultiples, idx, card_quotient hK card, hn, mul_comm] at this
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) this
    have h3 : (L : ℤ) ∣ l := by
      rw [← h2, addOrderOf_dvd_iff_zsmul_eq_zero, G.period]
    have h4 : l ∣ L := by
      have := (G.inj 0 (Nat.zero_le _) 0 (Nat.zero_le _) L 0 (by
        rw [place, place, natCast_zsmul, zero_smul, ← h2, addOrderOf_nsmul_eq_zero, zero_smul])).2
      simpa using this
    have := G.three_le
    obtain rfl := Int.dvd_antisymm (by omega) (by omega) h3 h4
    exact ⟨c, G⟩
  let w := SwitchedTorus.word ((H - 1) / 2)
  have hw : ∀ i < H, w i = (i % 2 : ℕ) := fun i hi => by
    simp only [w, SwitchedTorus.word]
    split_ifs <;> omega
  obtain ⟨V, C₁, C₂⟩ : Grid.GoodAt (r : A ⧸ K) (s : A ⧸ K) H w := by
    obtain ⟨l', H', c, G', h2⟩ := exists_grid_index st.symm (by rwa [Set.pair_comm])
    rw [top, AddSubgroup.index_top] at h2
    obtain rfl : H' = 0 := by omega
    exact G.good_odd st (g := 1) (Nat.dvd_one.1 (G.gcd_dvd G')).symm rfl hH (by omega)
  -- what `n s` is
  obtain ⟨v, hv⟩ : ∃ v, n • s = spot a b v := (hK.mem _).1 ((QuotientAddGroup.eq_zero_iff _).1 (by
    rw [QuotientAddGroup.mk_nsmul, ← order, addOrderOf_nsmul_eq_zero]))
  by_cases ns : n • s ∈ AddSubgroup.zmultiples (a + b)
  swap
  · have h1 : AddSubgroup.closure {s, a + b} = ⊤ := by
      have sm : s ∈ AddSubgroup.closure {s, a + b} := AddSubgroup.subset_closure (by simp)
      have dm : a + b ∈ AddSubgroup.closure {s, a + b} := AddSubgroup.subset_closure (by simp)
      have vm : spot a b v ∈ AddSubgroup.closure {s, a + b} := hv ▸ nsmul_mem sm n
      have both : a ∈ AddSubgroup.closure {s, a + b} ∧ b ∈ AddSubgroup.closure {s, a + b} := by
        have h2 : v = 1 ∨ v = 2 := by
          rw [hv, even_mem hK] at ns
          revert ns
          generalize v = w
          revert w
          decide
        rcases h2 with rfl | rfl
        · exact ⟨vm, (AddSubgroup.add_mem_cancel_left _ vm).1 dm⟩
        · exact ⟨(AddSubgroup.add_mem_cancel_right _ vm).1 dm, vm⟩
      rw [← top_le_iff, ← one, AddSubgroup.closure_le]
      rintro x (rfl | rfl | rfl)
      exacts [sm, both.1, both.2]
    rw [Set.insert_comm]
    refine isHamiltonDecomposableInto_of_index_odd ha hb six.symm ?_ card (by omega) hs hr (by
      rw [h1, AddSubgroup.index_top])
    rw [← top_le_iff, ← one]
    exact AddSubgroup.closure_mono (by
      rintro x (rfl | rfl | rfl) <;> simp)
  -- how `r` differs from the multiple of `s`
  obtain ⟨κ, hκ⟩ : ∃ κ, r = ((H + 1) * R) • s + spot a b κ := by
    obtain ⟨κ, hκ⟩ := (hK.mem _).1 (QuotientAddGroup.eq.1
      ((QuotientAddGroup.mk_nsmul K s ((H + 1) * R)).trans rc.symm))
    exact ⟨κ, by rw [← hκ, add_neg_cancel_left]⟩
  have oκ : (label true κ ^^ label false κ) = true := by
    by_contra h1
    rw [Bool.not_eq_true, ← even_mem hK] at h1
    let Z := AddSubgroup.zmultiples (a + b)
    have h2 : ∀ x ∈ AddSubgroup.closure {s, r}, x ∈ K → x ∈ Z := by
      intro x hx xK
      obtain ⟨i, j, rfl⟩ := AddSubgroup.mem_closure_pair.1 hx
      have h3 : i • s + j • r = (i + j * ((H + 1) * R : ℕ)) • s + j • spot a b κ := by
        rw [hκ, smul_add, ← natCast_zsmul, smul_smul, add_smul, add_assoc]
      have h4 : ((((i + j * ((H + 1) * R : ℕ)) • s : A)) : A ⧸ K) = 0 := by
        have h5 := (QuotientAddGroup.eq_zero_iff _).2 xK
        rwa [h3, QuotientAddGroup.mk_add, QuotientAddGroup.mk_zsmul _ (spot a b κ), mk0, smul_zero,
          add_zero] at h5
      rw [QuotientAddGroup.mk_zsmul, ← addOrderOf_dvd_iff_zsmul_eq_zero, order] at h4
      obtain ⟨c, hc⟩ := h4
      rw [h3, hc, mul_comm, mul_smul, natCast_zsmul]
      exact add_mem (zsmul_mem ns c) (zsmul_mem h1 j)
    rcases mem with h3 | h3
    · exact absurd ((even_mem hK 1).1 (h2 a h3 ((hK.mem _).2 ⟨1, rfl⟩))) (by decide)
    · exact absurd ((even_mem hK 2).1 (h2 b h3 ((hK.mem _).2 ⟨2, rfl⟩))) (by decide)
  obtain ⟨q, qL, hq⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop (by omega)
  have q0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero, Nat.zero_mod] at hq
    omega
  refine of_multiple hK six card hn hH large st G hw V C₁ C₂ order hR hL (q := q) ?_ (by omega) qL
    hκ oκ ns
  have h1 : q * R ≡ 1 [MOD L] := by rw [Nat.ModEq, mul_comm, hq, Nat.mod_eq_of_lt (by omega)]
  have := (Nat.modEq_iff_dvd.1 h1.symm)
  push_cast at this
  exact this

/-- **Two steps equal to their own opposite, and a step of even index**: `s` generates the group
with
`a` and `b`, and `r` a subgroup of even index. When `a` or `b` is a sum of steps `±s`, `±r`, the
edges
split into three Hamilton cycles, in a group of `4 n` elements, `n` from 8. -/
theorem isHamiltonDecomposableInto_of_index_even [Finite A] (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart ![s, r] a b) (card : Nat.card A = 4 * n) (large : 8 ≤ n)
    (hs : ∀ v, s + s ≠ spot a b v) (hr : ∀ v, r + r ≠ spot a b v)
    (one : AddSubgroup.closure {s, a, b} = ⊤) (two : (AddSubgroup.closure {r, a, b}).index % 2 = 0)
    (mem : a ∈ AddSubgroup.closure {s, r} ∨ b ∈ AddSubgroup.closure {s, r}) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 := by
  let K := fibreGroup ha hb
  have hK : Fibre K a b := fibre_fibreGroup ha hb six.a0 six.b0 six.ne
  have gen : AddSubgroup.closure {s, r, a, b} = ⊤ := by
    rw [← top_le_iff, ← one]
    exact AddSubgroup.closure_mono (by rintro x (rfl | rfl | rfl) <;> simp)
  by_cases c1 : (s : A ⧸ K) = r
  · exact isHamiltonDecomposableInto_of_class ha hb six gen (by omega) (Or.inl c1)
  by_cases c2 : (s : A ⧸ K) + r = 0
  · exact isHamiltonDecomposableInto_of_class ha hb six gen (by omega) (Or.inr c2)
  have twice : ∀ t : A, (∀ v, t + t ≠ spot a b v) → (t : A ⧸ K) + t ≠ 0 := fun t ht h1 => by
    obtain ⟨v, hv⟩ := (hK.mem _).1 ((QuotientAddGroup.eq_zero_iff (t + t)).1 h1)
    exact ht v hv
  have st : Steps (s : A ⧸ K) (r : A ⧸ K) := ⟨twice s hs, twice r hr, c1, c2⟩
  have mk0 : ∀ v, ((spot a b v : A) : A ⧸ K) = 0 := fun v =>
    (QuotientAddGroup.eq_zero_iff _).2 ((hK.mem _).2 ⟨v, rfl⟩)
  -- the multiples of a step modulo `K`
  have map_ : ∀ t : A, (AddSubgroup.closure {t, a, b}).map (QuotientAddGroup.mk' K) =
      AddSubgroup.zmultiples (t : A ⧸ K) := fun t => by
    rw [AddMonoidHom.map_closure, Set.image_insert_eq, Set.image_pair]
    have e1 : QuotientAddGroup.mk' K a = 0 := mk0 1
    have e2 : QuotientAddGroup.mk' K b = 0 := mk0 2
    rw [e1, e2, Set.pair_eq_singleton, Set.pair_comm, AddSubgroup.closure_insert_zero,
      ← AddSubgroup.zmultiples_eq_closure]
    rfl
  have top : AddSubgroup.zmultiples (s : A ⧸ K) = ⊤ := by
    rw [← map_, one, AddSubgroup.map_top_of_surjective _ (QuotientAddGroup.mk'_surjective K)]
  have cB := card_quotient hK card
  have order : addOrderOf (s : A ⧸ K) = n := by
    rw [← cB]
    exact addOrderOf_eq_card_of_forall_mem_zmultiples fun x => top ▸ AddSubgroup.mem_top x
  obtain ⟨H, hH⟩ : ∃ H, (AddSubgroup.closure {r, a, b}).index = H + 1 :=
    Nat.exists_eq_succ_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  have oH : H % 2 = 1 := by omega
  have idx : (AddSubgroup.zmultiples (r : A ⧸ K)).index = H + 1 := by
    rw [← map_, AddSubgroup.index_map_eq _ (QuotientAddGroup.mk'_surjective K), hH]
    rw [QuotientAddGroup.ker_mk']
    intro x hx
    obtain ⟨v, rfl⟩ := (hK.mem x).1 hx
    have m1 : a ∈ AddSubgroup.closure {r, a, b} := AddSubgroup.subset_closure (by simp)
    have m2 : b ∈ AddSubgroup.closure {r, a, b} := AddSubgroup.subset_closure (by simp)
    fin_cases v
    exacts [zero_mem _, m1, m2, add_mem m1 m2]
  obtain ⟨L, hL⟩ : ∃ L, L = addOrderOf (r : A ⧸ K) := ⟨_, rfl⟩
  have hn : n = (H + 1) * L := by
    have := AddSubgroup.card_mul_index (AddSubgroup.zmultiples (r : A ⧸ K))
    rw [Nat.card_zmultiples, idx, cB, ← hL] at this
    rw [← this, mul_comm]
  -- `r` as a multiple of `s`
  obtain ⟨m, mn, rc⟩ : ∃ m < n, (r : A ⧸ K) = m • (s : A ⧸ K) := by
    obtain ⟨i, hi⟩ := AddSubgroup.mem_zmultiples_iff.1 (top ▸ AddSubgroup.mem_top (r : A ⧸ K))
    have h1 := Int.emod_nonneg i (show (n : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos i (show (0 : ℤ) < n by omega)
    refine ⟨(i % n).toNat, by omega, ?_⟩
    rw [← natCast_zsmul, Int.toNat_of_nonneg h1, ← order, mod_addOrderOf_zsmul, hi]
  have L0 : 0 < L := hL ▸ addOrderOf_pos _
  have g2 : n.gcd m = H + 1 := by
    have h1 := addOrderOf_nsmul (s : A ⧸ K) (n := m)
    rw [← rc, ← hL, order] at h1
    have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_left n m)
    rw [← h1, mul_comm L] at h2
    exact Nat.eq_of_mul_eq_mul_right L0 (h2.trans hn)
  obtain ⟨R, rfl⟩ : H + 1 ∣ m := g2 ▸ Nat.gcd_dvd_right n m
  have cop : L.Coprime R := by
    rw [hn, Nat.gcd_mul_left] at g2
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos H) (g2.trans (mul_one _).symm)
  have RL' : R < L := by
    rw [hn] at mn
    exact Nat.lt_of_mul_lt_mul_left mn
  have R0 : R ≠ 0 := by
    rintro rfl
    exact st.right (by rw [rc, mul_zero, zero_smul, add_zero])
  have RL : 2 * R ≠ L := fun h1 => st.right (by
    rw [rc, ← add_smul, show (H + 1) * R + (H + 1) * R = n by rw [hn, ← h1]; ring, ← order,
      addOrderOf_nsmul_eq_zero])
  rcases Nat.lt_or_gt_of_ne RL with h1 | h1
  · rw [Set.insert_comm]
    exact of_class_multiple hK six.symm card hn oH large st.symm hs hr one order top idx rc (by
        omega)
      h1 cop.symm mem
  · rw [graph_neg ha hb six, Set.insert_comm]
    have st' : Steps (s : A ⧸ K) ((-r : A) : A ⧸ K) := st.neg
    refine of_class_multiple hK six.neg_right.symm card hn oH large st'.symm hs (fun v h2 => ?_) one
        order
      top ?_ (R := L - R) ?_ (by omega) (by omega) ?_ ?_
    · refine hr v ?_
      rw [← neg_add, neg_eq_iff_add_eq_zero] at h2
      have h3 : spot a b v + spot a b v = 0 := by rw [← spot_plus ha hb, plus_self]; rfl
      exact add_right_cancel (h2.trans h3.symm)
    · rw [QuotientAddGroup.mk_neg, AddSubgroup.zmultiples_neg, idx]
    · rw [QuotientAddGroup.mk_neg, rc, neg_eq_iff_add_eq_zero, ← add_smul,
        show (H + 1) * R + (H + 1) * (L - R) = n by
          rw [← mul_add, hn]; congr 1; omega, ← order, addOrderOf_nsmul_eq_zero]
    · exact (Nat.coprime_self_sub_left (by omega)).2 cop.symm
    · have h2 : AddSubgroup.closure {s, r} ≤ AddSubgroup.closure {s, -r} := by
        rw [AddSubgroup.closure_le]
        rintro x (rfl | rfl)
        · exact AddSubgroup.subset_closure (by simp)
        · exact neg_mem_iff.1 (AddSubgroup.subset_closure (by simp))
      exact mem.imp (fun h => h2 h) fun h => h2 h

end FibreSwitches
