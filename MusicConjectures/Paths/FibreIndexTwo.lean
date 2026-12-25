module

public import MusicConjectures.Paths.FibreSquare

/-!
# Two steps equal to their own opposite: a step of index 2

The six neighbours are `±s`, `±r`, `a` and `b`, with `2 a = 0` and `2 b = 0`, in a finite
commutative
group `A` of `4 n` elements, and `K` is `0`, `a`, `b`, `a + b`.

**`isHamiltonDecomposableInto_of_index_two`**: when `s` generates `A` modulo `K`, `r` generates a
subgroup of index 2 modulo `K`, one of `a`, `b` is a sum of steps `±s`, `±r`, and `n ≥ 8`, the edges
split into three Hamilton cycles.

The quotient by `K` is split with a single switched square, at 0. The two Hamilton cycles can then
be
written down, and an alternating square that serves in `FibreSquare.lean` can be named
(`exists_turn`
finds it). The method is our own.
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

/-- The theorem, with `r = 2 R s + κ` modulo `4 n` elements, `n = 2 L`, for `2 R < L`. -/
theorem of_multiple [Finite A] {K : AddSubgroup A} (hK : Fibre K a b) (six : Apart ![r, s] a b)
    (card : Nat.card A = 4 * n) {L R q : ℕ} (hn : n = 2 * L) (large : 8 ≤ n)
    (st : Steps (r : A ⧸ K) (s : A ⧸ K)) (V : Valid (r : A ⧸ K) (s : A ⧸ K) {0})
    (C₁ : (switched (r : A ⧸ K) (s : A ⧸ K) {0}).Connected)
    (C₂ : (switched (s : A ⧸ K) (r : A ⧸ K) {0}).Connected)
    (order : addOrderOf (s : A ⧸ K) = n) (hR : 1 ≤ R) (hL : 2 * R < L) (hq : L ∣ q * R - 1)
    (q1 : 1 ≤ q) (qL : q < L) {κ : Fin 4} (hr : r = (2 * R) • s + spot a b κ)
    (oκ : (label true κ ^^ label false κ) = true)
    (ns : n • s ∈ AddSubgroup.zmultiples (a + b)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {r, s, a, b}) 3 := by
  have ha := hK.ha
  have hb := hK.hb
  have mk0 : ∀ v, ((spot a b v : A) : A ⧸ K) = 0 := fun v =>
    (QuotientAddGroup.eq_zero_iff _).2 ((hK.mem _).2 ⟨v, rfl⟩)
  obtain ⟨P, P', Q, f, g, h, h', W, W', turn, hG, inj, out', all, all'⟩ :=
    exists_wheels_of hK six st card (by omega) V C₁ C₂
  by_cases hh : (label true h ^^ label false h) = true
  · exact isHamiltonDecomposableInto_of_odd_shift W W' (by omega) (by omega) hh ha hb six.ne turn
        hG inj
  by_cases hh' : (label true h' ^^ label false h') = true
  · exact isHamiltonDecomposableInto_of_odd_shift W' W (by omega) (by omega) hh' ha hb six.ne turn
      (fun x y => (hG x y).trans (exists_swap x y)) (injective_swap inj)
  rw [Bool.not_eq_true] at hh hh'
  obtain ⟨u, su⟩ := W.exists_side hh
  obtain ⟨u', su'⟩ := W'.exists_side hh'
  -- multiples of `s` modulo `K`
  have zero : ∀ i : ℤ, i • (s : A ⧸ K) = 0 ↔ (n : ℤ) ∣ i := fun i => by
    rw [← order, addOrderOf_dvd_iff_zsmul_eq_zero]
  have eq_ : ∀ i j : ℤ, i • (s : A ⧸ K) = j • (s : A ⧸ K) ↔ (n : ℤ) ∣ i - j := fun i j => by
    rw [← zero, sub_smul, sub_eq_zero]
  have rc : (r : A ⧸ K) = (2 * R : ℤ) • (s : A ⧸ K) := by
    rw [hr, QuotientAddGroup.mk_add, mk0, add_zero, QuotientAddGroup.mk_nsmul, ← natCast_zsmul]
    push_cast
    rfl
  have sc : (s : A ⧸ K) = (1 : ℤ) • (s : A ⧸ K) := (one_smul _ _).symm
  -- the edges of the two tours
  have m0 : ∀ x : A ⧸ K, x ∉ ({0} : Set (A ⧸ K)) ↔ x ≠ 0 := fun x => Iff.rfl
  have E1 : ∀ z : A, (z : A ⧸ K) ≠ 0 → (z : A ⧸ K) ≠ s → Link P z (z + r) := fun z h1 h2 =>
    all z r (by simp) (adj_left st h1 (sub_ne_zero.2 h2))
  have E2 : ∀ z : A, (z : A ⧸ K) = 0 ∨ (z : A ⧸ K) = r → Link P z (z + s) := fun z h1 =>
    all z s (by simp) (adj_right st (h1.imp id sub_eq_zero.2))
  have O1 : ∀ z : A, (z : A ⧸ K) ≠ 0 → (z : A ⧸ K) ≠ r → Link P' z (z + s) := fun z h1 h2 =>
    all' z s (by simp) (adj_left st.symm h1 (sub_ne_zero.2 h2))
  have rr : r + r ≠ 0 := fun e => st.left (by rw [← QuotientAddGroup.mk_add, e]; rfl)
  have ss : s + s ≠ 0 := fun e => st.right (by rw [← QuotientAddGroup.mk_add, e]; rfl)
  have rs : r ≠ s := fun e => st.ne (by rw [e])
  have rs' : r + s ≠ 0 := fun e => st.ne_neg (by rw [← QuotientAddGroup.mk_add, e]; rfl)
  -- the classes of the places `k r` and `k r + s`
  obtain ⟨t, ht⟩ := hq
  have qR : 1 ≤ q * R := Nat.mul_pos q1 hR
  have cancel : ∀ k : ℤ, (L : ℤ) ∣ k * R → (L : ℤ) ∣ k := fun k h1 => by
    have h2 : (q : ℤ) * R - 1 = L * t := by exact_mod_cast (by omega : (q * R : ℤ) - 1 = (L * t :
        ℕ))
    have h3 := Int.dvd_sub (h1.mul_left q) (Dvd.intro (t * k) rfl : (L : ℤ) ∣ L * (t * k))
    have h4 : (q : ℤ) * (k * R) - L * (t * k) = k := by linear_combination k * h2
    rwa [h4] at h3
  have kr : ∀ k : ℕ, ((k • r : A) : A ⧸ K) = (2 * R * k : ℤ) • (s : A ⧸ K) := fun k => by
    rw [QuotientAddGroup.mk_nsmul, rc, ← natCast_zsmul, smul_smul]
    congr 1
    ring
  have krs : ∀ k : ℕ, ((k • r + s : A) : A ⧸ K) = (2 * R * k + 1 : ℤ) • (s : A ⧸ K) := fun k => by
    rw [QuotientAddGroup.mk_add, kr, add_smul, one_smul]
  have low : ∀ k : ℕ, 1 ≤ k → k < L → ¬ (n : ℤ) ∣ 2 * R * k := fun k h1 h2 h3 => by
    have h4 : (L : ℤ) ∣ (k : ℤ) * R := by
      obtain ⟨c, hc⟩ := h3
      refine ⟨c, ?_⟩
      have : (n : ℤ) = 2 * L := by exact_mod_cast hn
      rw [this] at hc
      linarith
    have := Int.le_of_dvd (by omega) (cancel k h4)
    omega
  have par : ∀ i : ℤ, i % 2 = 1 → ¬ (n : ℤ) ∣ i := fun i h1 h2 => by
    have := (show (2 : ℤ) ∣ n by omega).trans h2
    omega
  have two_ : ∀ k : ℕ, (2 * R * k : ℤ) % 2 = 0 := fun k => by
    rw [mul_assoc, Int.mul_emod_right]
  have Lr : ((L • r : A) : A ⧸ K) = 0 := by
    rw [kr, zero]
    exact ⟨R, by have : (n : ℤ) = 2 * L := by exact_mod_cast hn
                 rw [this]; ring⟩
  -- the first tour: `r, 2 r, …, L r`, then `L r + s, …, r + s`
  obtain ⟨e, d0⟩ : ∃ e, Dir P e r (r + r) := by
    refine (E1 r (fun h1 => ?_) (fun h1 => st.ne h1)).exists_dir
    exact st.left (by rw [h1, add_zero])
  have up : ∀ k : ℕ, 1 ≤ k → k < L → Dir P e (k • r) (k • r + r) := by
    intro k h1
    induction k, h1 using Nat.le_induction with
    | base => exact fun _ => by rwa [one_smul]
    | succ k h1 ih =>
      intro h2
      have d1 := ih (by omega)
      rw [← succ_nsmul] at d1
      refine d1.next (E1 _ (fun h3 => ?_) fun h3 => ?_) fun h3 => ?_
      · rw [kr, zero] at h3
        exact low _ (by omega) h2 h3
      · rw [kr, sc, smul_smul, mul_one, eq_] at h3
        have := two_ (k + 1)
        exact par _ (by omega) h3
      · rw [succ_nsmul, add_assoc] at h3
        exact rr (by simpa using h3)
  have L1 : (L - 1) • r + r = L • r := by rw [← succ_nsmul]; congr 1; omega
  have dL : Dir P e (L • r) (L • r + s) := by
    have := up (L - 1) (by omega) (by omega)
    rw [L1] at this
    refine this.next (E2 _ (Or.inl Lr)) fun h3 => ?_
    rw [← L1, add_assoc] at h3
    exact rs' (by simpa using h3)
  have down : ∀ i : ℕ, i + 1 < L → Dir P e ((L - 1 - i) • r + r + s) ((L - 1 - i) • r + s) := by
    have link : ∀ k : ℕ, 1 ≤ k → k < L → Link P (k • r + r + s) (k • r + s) := fun k h1 h2 => by
      have := E1 (k • r + s) (fun h3 => ?_) fun h3 => ?_
      · rw [add_right_comm]
        exact this.symm
      · rw [krs, zero] at h3
        have := two_ k
        exact par _ (by omega) h3
      · rw [QuotientAddGroup.mk_add, add_eq_right, kr, zero] at h3
        exact low _ h1 h2 h3
    intro i
    induction i with
    | zero =>
      intro h1
      have := link (L - 1) (by omega) (by omega)
      rw [L1] at this
      rw [Nat.sub_zero, L1]
      refine dL.next this fun h3 => ?_
      rw [← L1, add_right_inj] at h3
      exact rs h3.symm
    | succ i ih =>
      intro h1
      have d1 := ih (by omega)
      have h2 : (L - 1 - (i + 1)) • r + r = (L - 1 - i) • r := by
        rw [← succ_nsmul]; congr 1; omega
      have := link (L - 1 - (i + 1)) (by omega) (by omega)
      rw [h2] at this ⊢
      refine d1.next this fun h3 => ?_
      rw [← h2] at h3
      have h4 : (L - 1 - (i + 1)) • r + (r + r) = (L - 1 - (i + 1)) • r + 0 := by
        rw [add_zero, ← add_assoc]
        exact (add_right_cancel h3).symm
      exact rr (add_left_cancel h4)
  have down' : ∀ k : ℕ, 1 ≤ k → k < L → Dir P (!e) (k • r + s) (k • r + s + r) := fun k h1 h2 => by
    have := (down (L - 1 - k) (by omega)).flip
    rwa [show L - 1 - (L - 1 - k) = k by omega, add_right_comm] at this
  have uup : ∀ k : ℕ, 1 ≤ k → k ≤ L → u (k • r) = u r := by
    intro k h1
    induction k, h1 using Nat.le_induction with
    | base => exact fun _ => by rw [one_smul]
    | succ k h1 ih =>
      intro h2
      rw [succ_nsmul, (up k h1 (by omega)).side su, ih (by omega)]
  have udown : ∀ i : ℕ, i < L → u ((L - i) • r + s) = u r := by
    intro i
    induction i with
    | zero => exact fun _ => by rw [Nat.sub_zero, dL.side su, uup L (by omega) le_rfl]
    | succ i ih =>
      intro h1
      have := (down i (by omega)).side su
      rw [← succ_nsmul, show L - 1 - i + 1 = L - i by omega, ih (by omega)] at this
      rwa [show L - (i + 1) = L - 1 - i by omega]
  have udown' : ∀ k : ℕ, 1 ≤ k → k ≤ L → u (k • r + s) = u r := fun k h1 h2 => by
    have := udown (L - k) (by omega)
    rwa [show L - (L - k) = k by omega] at this
  -- the second tour, from `(2 R + 1) s` to `n s`
  have js : ∀ j : ℕ, ((j • s : A) : A ⧸ K) = (j : ℤ) • (s : A ⧸ K) := fun j => by
    rw [QuotientAddGroup.mk_nsmul, natCast_zsmul]
  have link' : ∀ j : ℕ, 2 * R + 1 ≤ j → j < n → Link P' (j • s) (j • s + s) := fun j h1 h2 => by
    refine O1 _ (fun h3 => ?_) fun h3 => ?_
    · rw [js, zero] at h3
      have := Int.le_of_dvd (by omega) h3
      omega
    · rw [js, rc, eq_] at h3
      have := Int.le_of_dvd (by omega) h3
      omega
  obtain ⟨e', d0'⟩ := (link' (2 * R + 1) le_rfl (by omega)).exists_dir
  have along_ : ∀ j : ℕ, 2 * R + 1 ≤ j → j < n → Dir P' e' (j • s) (j • s + s) := by
    intro j h1
    induction j, h1 using Nat.le_induction with
    | base => exact fun _ => d0'
    | succ j h1 ih =>
      intro h2
      have d1 := ih (by omega)
      rw [← succ_nsmul] at d1
      refine d1.next (link' _ (by omega) h2) fun h3 => ?_
      rw [succ_nsmul, add_assoc] at h3
      exact ss (by simpa using h3)
  have ualong : ∀ j : ℕ, 2 * R + 1 ≤ j → j < n → u' (j • s) = u' ((2 * R + 1) • s) := by
    intro j h1
    induction j, h1 using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ j h1 ih =>
      intro h2
      rw [succ_nsmul, (along_ j h1 (by omega)).side su', ih (by omega)]
  -- the square
  obtain ⟨i, k, k', i1, i2, ⟨k1, k2⟩, ⟨k1', k2'⟩, hk, hk', odd⟩ := exists_turn (L := L) (R := R) (q
      := q)
    (by omega) (by omega) (by omega) (by omega)
    ⟨t, by exact_mod_cast (by omega : (q * R : ℤ) - 1 = (L * t : ℕ))⟩
  lift i to ℕ using by omega
  lift k to ℕ using by omega
  lift k' to ℕ using by omega
  set z := (2 * i + 1) • s with hz
  have dn : ∀ w : ℤ, (L : ℤ) ∣ w → (n : ℤ) ∣ 2 * w := fun w h1 => by
    have : (n : ℤ) = 2 * L := by exact_mod_cast hn
    rw [this]
    exact mul_dvd_mul_left 2 h1
  have in_ : ∀ {x y : A}, (x : A ⧸ K) = y → ∃ v, y = x + spot a b v := fun {x y} h => by
    obtain ⟨v, hv⟩ := (hK.mem _).1 (QuotientAddGroup.eq.1 h)
    exact ⟨v, by rw [← hv, add_neg_cancel_left]⟩
  obtain ⟨v, hv⟩ : ∃ v, z = k • r + s + spot a b v := in_ (by
    rw [krs, js, eq_]
    convert dn _ hk using 1
    push_cast
    ring)
  obtain ⟨w, hw⟩ : ∃ w, z + s = k' • r + spot a b w := in_ (by
    rw [kr, hz, ← succ_nsmul, js, eq_]
    convert dn _ hk' using 1
    push_cast
    ring)
  have Dz : Dir P (!e) z (z + r) := by
    have := (down' k (by omega) (by omega)).add W v
    rwa [add_right_comm _ r, ← hv] at this
  have Dw : Dir P e (z + s) (z + s + r) := by
    have := (up k' (by omega) (by omega)).add W w
    rwa [add_right_comm _ r, ← hw] at this
  have uz : u z = (u r ^^ (label true v ^^ label false v)) := by
    rw [hv, su.spot, udown' k (by omega) (by omega)]
  have uw : u (z + s) = (u r ^^ (label true w ^^ label false w)) := by
    rw [hw, su.spot, uup k' (by omega) (by omega)]
  -- `v` and `w` have different parities
  let Z := AddSubgroup.zmultiples (a + b)
  have vw : (label true v ^^ label false v) ≠ (label true w ^^ label false w) := by
    intro h1
    have h2 : spot a b (plus v w) ∈ Z := by
      rw [even_mem hK, label_plus, label_plus]
      revert h1
      generalize label true v = x₁
      generalize label false v = x₂
      generalize label true w = x₃
      generalize label false w = x₄
      revert x₁ x₂ x₃ x₄
      decide
    have h3 : spot a b κ ∉ Z := fun h3 => by
      rw [even_mem hK, oκ] at h3
      exact absurd h3 (by decide)
    have two : ∀ v, spot a b v + spot a b v = 0 := fun v => by
      rw [← spot_plus ha hb, plus_self]; rfl
    obtain ⟨p, hp⟩ : ∃ p : ℤ, (k' : ℤ) - k = 2 * p + 1 := ⟨((k' : ℤ) - k) / 2, by omega⟩
    -- `s + s` counted in two ways
    have h4 : s + s = ((k' : ℤ) - k) • r + spot a b (plus v w) := by
      have h5 : k • r + s + spot a b v + s = k' • r + spot a b w := by rw [← hv, hw]
      rw [spot_plus ha hb, sub_smul, natCast_zsmul, natCast_zsmul]
      have h6 := two v
      have h7 : s + s = k' • r + spot a b w - k • r - spot a b v := by rw [← h5]; abel
      rw [h7]
      have h8 : -spot a b v = spot a b v := neg_eq_of_add_eq_zero_left h6
      rw [sub_eq_add_neg _ (spot a b v), h8]
      abel
    have h5 : (2 - ((k' : ℤ) - k) * (2 * R)) • s = spot a b κ + spot a b (plus v w) := by
      have h6 : ((k' : ℤ) - k) • spot a b κ = spot a b κ := by
        rw [hp, add_smul, one_smul, mul_comm, mul_smul, two_smul, two, smul_zero, zero_add]
      have h7 : ((k' : ℤ) - k) • r = (((k' : ℤ) - k) * (2 * R)) • s + spot a b κ := by
        rw [hr, smul_add, h6, ← natCast_zsmul, smul_smul]
        push_cast
        rfl
      rw [sub_smul, two_smul, h4, h7]
      abel
    have h6 : (n : ℤ) ∣ 2 - ((k' : ℤ) - k) * (2 * R) := by
      rw [← zero, ← QuotientAddGroup.mk_zsmul, h5, QuotientAddGroup.mk_add, mk0, mk0, add_zero]
    obtain ⟨c, hc⟩ := h6
    rw [hc, mul_comm, mul_smul, natCast_zsmul] at h5
    have h7 : spot a b κ + spot a b (plus v w) ∈ Z := h5 ▸ zsmul_mem ns c
    exact h3 ((add_mem_cancel_right h2).1 h7)
  -- the two edges of the second tour
  have O2 : Dir P' e' z (z + s) := along_ _ (by omega) (by omega)
  have zr : z + r = (2 * i + 1 + 2 * R) • s + spot a b κ := by
    rw [hr, add_smul _ (2 * R), add_assoc]
  have O3 : Dir P' e' (z + r) (z + r + s) := by
    have := (along_ (2 * i + 1 + 2 * R) (by omega) (by omega)).add W' κ
    rwa [add_right_comm _ s, ← zr] at this
  have uo : u' (z + r) ≠ u' z := by
    rw [zr, su'.spot, ualong (2 * i + 1 + 2 * R) (by omega) (by omega), oκ, hz,
      ualong (2 * i + 1) (by omega) (by omega)]
    cases u' ((2 * R + 1) • s) <;> decide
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
  · refine isHamiltonDecomposableInto_of_dir W W' (by omega) large hs' ha hb six.ne turn hG inj su
        su'
      Dz Dw O2 (add_right_comm z s r ▸ O3) ?_ uo.symm (apart (d := r + s) (by abel) n2)
      (apart' (d := r - s) (by abel) n1) (cross (linkD Dz) (fwd z))
      (cross (linkD Dz).symm (bwd z))
    rw [eq_comm, flag, eq_comm]
  · exact isHamiltonDecomposableInto_of_dir W W' (by omega) large hs' ha hb six.ne turn hG inj su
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

/-- The theorem, when `r` is `2 R s` modulo `K` for a number `R` below `L / 2`, with `n = 2 L`. -/
theorem of_class_multiple [Finite A] {K : AddSubgroup A} (hK : Fibre K a b) (six : Apart ![r, s] a
    b)
    (card : Nat.card A = 4 * n) {L R : ℕ} (hn : n = 2 * L) (large : 8 ≤ n)
    (st : Steps (r : A ⧸ K) (s : A ⧸ K)) (hs : ∀ v, s + s ≠ spot a b v)
    (hr : ∀ v, r + r ≠ spot a b v) (one : AddSubgroup.closure {s, a, b} = ⊤)
    (order : addOrderOf (s : A ⧸ K) = n) (top : AddSubgroup.zmultiples (s : A ⧸ K) = ⊤)
    (idx : (AddSubgroup.zmultiples (r : A ⧸ K)).index = 2) (rc : (r : A ⧸ K) = (2 * R) • (s : A ⧸
        K))
    (hR : 1 ≤ R) (hL : 2 * R < L) (cop : R.Coprime L)
    (mem : a ∈ AddSubgroup.closure {s, r} ∨ b ∈ AddSubgroup.closure {s, r}) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {r, s, a, b}) 3 := by
  have ha := hK.ha
  have hb := hK.hb
  have mk0 : ∀ v, ((spot a b v : A) : A ⧸ K) = 0 := fun v =>
    (QuotientAddGroup.eq_zero_iff _).2 ((hK.mem _).2 ⟨v, rfl⟩)
  -- one switched square is enough
  have gen : AddSubgroup.closure {(r : A ⧸ K), (s : A ⧸ K)} = ⊤ := by
    rw [← top_le_iff, ← top, AddSubgroup.zmultiples_le]
    exact AddSubgroup.subset_closure (by simp)
  obtain ⟨V, C₁, C₂⟩ : Valid (r : A ⧸ K) (s : A ⧸ K) {0} ∧
      (switched (r : A ⧸ K) (s : A ⧸ K) {0}).Connected ∧
      (switched (s : A ⧸ K) (r : A ⧸ K) {0}).Connected := by
    obtain ⟨l, H, c, G, h1⟩ := exists_grid_index st gen
    obtain ⟨l', H', c', G', h2⟩ := exists_grid_index st.symm (by rwa [Set.pair_comm])
    obtain rfl : H = 1 := by omega
    rw [top, AddSubgroup.index_top] at h2
    obtain rfl : H' = 0 := by omega
    have h3 := G.good_odd st (g := 1) (Nat.dvd_one.1 (G.gcd_dvd G')).symm rfl rfl le_rfl
    have h4 : Grid.corners (r : A ⧸ K) (s : A ⧸ K) 1 (SwitchedTorus.word ((1 - 1) / 2)) = {0} := by
      ext x
      constructor
      · rintro ⟨i, hi, rfl⟩
        obtain rfl : i = 0 := by omega
        simp [place, SwitchedTorus.word]
      · rintro rfl
        exact ⟨0, one_pos, by simp [place, SwitchedTorus.word]⟩
    rwa [Grid.GoodAt, h4] at h3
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
  obtain ⟨κ, hκ⟩ : ∃ κ, r = (2 * R) • s + spot a b κ := by
    obtain ⟨κ, hκ⟩ := (hK.mem _).1 (QuotientAddGroup.eq.1
      ((QuotientAddGroup.mk_nsmul K s (2 * R)).trans rc.symm))
    exact ⟨κ, by rw [← hκ, add_neg_cancel_left]⟩
  have oκ : (label true κ ^^ label false κ) = true := by
    by_contra h1
    rw [Bool.not_eq_true, ← even_mem hK] at h1
    let Z := AddSubgroup.zmultiples (a + b)
    have h2 : ∀ x ∈ AddSubgroup.closure {s, r}, x ∈ K → x ∈ Z := by
      intro x hx xK
      obtain ⟨i, j, rfl⟩ := AddSubgroup.mem_closure_pair.1 hx
      have h3 : i • s + j • r = (i + j * (2 * R : ℕ)) • s + j • spot a b κ := by
        rw [hκ, smul_add, ← natCast_zsmul, smul_smul, add_smul, add_assoc]
      have h4 : ((((i + j * (2 * R : ℕ)) • s : A)) : A ⧸ K) = 0 := by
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
  refine of_multiple hK six card hn large st V C₁ C₂ order hR hL (q := q) ?_ (by omega) qL hκ oκ ns
  exact (Nat.modEq_iff_dvd' (Nat.mul_pos (by omega) hR)).1 (by
    rw [Nat.ModEq, mul_comm, hq, Nat.mod_eq_of_lt (by omega)])

/-- **Two steps equal to their own opposite, and a step of index 2**: `s` generates the group with
`a` and `b`, and `r` a subgroup of index 2. When `a` or `b` is a sum of steps `±s`, `±r`, the edges
split into three Hamilton cycles, in a group of `4 n` elements, `n` from 8. -/
theorem isHamiltonDecomposableInto_of_index_two [Finite A] (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart ![s, r] a b) (card : Nat.card A = 4 * n) (large : 8 ≤ n)
    (hs : ∀ v, s + s ≠ spot a b v) (hr : ∀ v, r + r ≠ spot a b v)
    (one : AddSubgroup.closure {s, a, b} = ⊤) (two : (AddSubgroup.closure {r, a, b}).index = 2)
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
  have idx : (AddSubgroup.zmultiples (r : A ⧸ K)).index = 2 := by
    rw [← map_, AddSubgroup.index_map_eq _ (QuotientAddGroup.mk'_surjective K), two]
    rw [QuotientAddGroup.ker_mk']
    intro x hx
    obtain ⟨v, rfl⟩ := (hK.mem x).1 hx
    have m1 : a ∈ AddSubgroup.closure {r, a, b} := AddSubgroup.subset_closure (by simp)
    have m2 : b ∈ AddSubgroup.closure {r, a, b} := AddSubgroup.subset_closure (by simp)
    fin_cases v
    exacts [zero_mem _, m1, m2, add_mem m1 m2]
  obtain ⟨L, hL⟩ : ∃ L, L = addOrderOf (r : A ⧸ K) := ⟨_, rfl⟩
  have hn : n = 2 * L := by
    have := AddSubgroup.card_mul_index (AddSubgroup.zmultiples (r : A ⧸ K))
    rw [Nat.card_zmultiples, idx, cB, ← hL] at this
    omega
  -- `r` as a multiple of `s`
  obtain ⟨m, mn, rc⟩ : ∃ m < n, (r : A ⧸ K) = m • (s : A ⧸ K) := by
    obtain ⟨i, hi⟩ := AddSubgroup.mem_zmultiples_iff.1 (top ▸ AddSubgroup.mem_top (r : A ⧸ K))
    have h1 := Int.emod_nonneg i (show (n : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos i (show (0 : ℤ) < n by omega)
    refine ⟨(i % n).toNat, by omega, ?_⟩
    rw [← natCast_zsmul, Int.toNat_of_nonneg h1, ← order, mod_addOrderOf_zsmul, hi]
  have g2 : n.gcd m = 2 := by
    have h1 := addOrderOf_nsmul (s : A ⧸ K) (n := m)
    rw [← rc, ← hL, order] at h1
    have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_left n m)
    rw [← h1, hn, mul_comm 2 L] at h2
    rw [hn, mul_comm 2 L]
    exact Nat.eq_of_mul_eq_mul_left (by omega) h2
  obtain ⟨R, rfl⟩ : 2 ∣ m := g2 ▸ Nat.gcd_dvd_right n m
  have cop : L.Coprime R := by
    rw [hn, Nat.gcd_mul_left] at g2
    exact Nat.eq_of_mul_eq_mul_left two_pos g2
  have R0 : R ≠ 0 := by
    rintro rfl
    rw [mul_zero, Nat.gcd_zero_right] at g2
    omega
  have RL : 2 * R ≠ L := fun h1 => st.right (by
    rw [rc, h1, ← add_smul, ← two_mul, ← hn, ← order, addOrderOf_nsmul_eq_zero])
  rcases Nat.lt_or_gt_of_ne RL with h1 | h1
  · rw [Set.insert_comm]
    exact of_class_multiple hK six.symm card hn large st.symm hs hr one order top idx rc (by omega)
      h1 cop.symm mem
  · rw [graph_neg ha hb six, Set.insert_comm]
    have st' : Steps (s : A ⧸ K) ((-r : A) : A ⧸ K) := st.neg
    refine of_class_multiple hK six.neg_right.symm card hn large st'.symm hs (fun v h2 => ?_) one
        order
      top ?_ (R := L - R) ?_ (by omega) (by omega) ?_ ?_
    · refine hr v ?_
      rw [← neg_add, neg_eq_iff_add_eq_zero] at h2
      have h3 : spot a b v + spot a b v = 0 := by rw [← spot_plus ha hb, plus_self]; rfl
      exact add_right_cancel (h2.trans h3.symm)
    · rw [QuotientAddGroup.mk_neg, AddSubgroup.zmultiples_neg, idx]
    · rw [QuotientAddGroup.mk_neg, rc, neg_eq_iff_add_eq_zero, ← add_smul,
        show 2 * R + 2 * (L - R) = n by omega, ← order, addOrderOf_nsmul_eq_zero]
    · exact (Nat.coprime_self_sub_left (by omega)).2 cop.symm
    · have h2 : AddSubgroup.closure {s, r} ≤ AddSubgroup.closure {s, -r} := by
        rw [AddSubgroup.closure_le]
        rintro x (rfl | rfl)
        · exact AddSubgroup.subset_closure (by simp)
        · exact neg_mem_iff.1 (AddSubgroup.subset_closure (by simp))
      exact mem.imp (fun h => h2 h) fun h => h2 h

end FibreSwitches
