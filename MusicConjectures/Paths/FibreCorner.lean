module

public import MusicConjectures.Paths.FibreDirection

/-!
# Two steps equal to their own opposite: a diagonal and one corner

The six neighbours are `±s`, `±r`, `a` and `b`, with `2 a = 0` and `2 b = 0`, in a finite
commutative group `A` of `8 m` elements, `m` even, and `K` is `0`, `a`, `b`, `a + b`.

**`isHamiltonDecomposableInto_of_corner`**: `d = s - r` generates with `a` and `b` a subgroup of
index 2, `m d` is `0` or `a + b`, and `l d + s + r` is `a` or `b`. When `m - l` is prime to
`m - 1` and to `m + 1`, the edges split into three Hamilton cycles.

On the quotient by `K`, start from the edges `s` in one colour and the edges `r` in the other one.
The closed walk that takes `l` times the steps `s`, `-r` (a diagonal), then `s`, `r` (the corner),
has its edges in the two colours in turn; exchange the colours along it. Each place keeps two edges
of each colour (`balance`). Two edges of the first colour lead from the place `k d` to `(k - l) d`
or `(k - l + 1) d`. On the places `d`, `2 d`, …, `(m - 1) d` this is a rotation by `m - l`
(`red_const`). The second colour is a rotation of `m + 1` places by `m - l`, cut at two places and
joined again (`blue_const`). So both are Hamilton cycles when `m - l` is prime to the two numbers.
The walk closes at `a` or `b`, and so does the first tour: `m - 1` is odd (`even_of_flip`), and
`FibreEven.lean` finishes.

Exchanging the colours round a square keeps the parity of the place where a tour closes. So, when
both tours of the start close at `0` or `a + b`, a walk that closes at `a` or `b` is needed. The
method is our own.
-/

@[expose] public section

namespace CornerWalk

open SimpleGraph ColourSwitch

universe u

variable {B : Type u} [AddCommGroup B] {s r : B} {U V : Set B}

/-! ### Two colours, by the places where each step is taken -/

/-- The edges `x — x + s` for `x` in `U` and `x — x + r` for `x` in `V`. -/
def taken (s r : B) (U V : Set B) : SimpleGraph B :=
  fromRel fun x y => (y = x + s ∧ x ∈ U) ∨ (y = x + r ∧ x ∈ V)

theorem taken_adj (st : Steps s r) {x y : B} : (taken s r U V).Adj x y ↔
    (y = x + s ∧ x ∈ U) ∨ (y = x + r ∧ x ∈ V) ∨ (y = x - s ∧ x - s ∈ U) ∨
      (y = x - r ∧ x - r ∈ V) := by
  have h1 : (x = y + s) ↔ y = x - s := ⟨fun h => by simp [h], fun h => by simp [h]⟩
  have h2 : (x = y + r) ↔ y = x - r := ⟨fun h => by simp [h], fun h => by simp [h]⟩
  rw [taken, fromRel_adj, h1, h2]
  have hs := st.left_ne
  have hr := st.symm.left_ne
  constructor
  · rintro ⟨-, (h | h) | ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact ⟨by simpa using hs, Or.inl (Or.inl ⟨rfl, h⟩)⟩
    · exact ⟨by simpa using hr, Or.inl (Or.inr ⟨rfl, h⟩)⟩
    · exact ⟨fun h' => hs (sub_eq_self.1 h'.symm), Or.inr (Or.inl ⟨rfl, h⟩)⟩
    · exact ⟨fun h' => hr (sub_eq_self.1 h'.symm), Or.inr (Or.inr ⟨rfl, h⟩)⟩

/-- The four neighbours of a place are different. -/
theorem four_ne (st : Steps s r) (x : B) : x + s ≠ x + r ∧ x + s ≠ x - s ∧ x + s ≠ x - r ∧
    x + r ≠ x - s ∧ x + r ≠ x - r ∧ x - s ≠ x - r :=
  ⟨fun h' => st.ne (by simpa using h'),
    fun h' => st.left (by rw [eq_sub_iff_add_eq, add_assoc] at h'; simpa using h'),
    fun h' => st.ne_neg (by rw [eq_sub_iff_add_eq, add_assoc] at h'; simpa using h'),
    fun h' => st.ne_neg (by rw [eq_sub_iff_add_eq, add_assoc, add_comm r] at h'; simpa using h'),
    fun h' => st.right (by rw [eq_sub_iff_add_eq, add_assoc] at h'; simpa using h'),
    fun h' => st.ne (by simpa using h')⟩

open Classical in
/-- Two of the four edges at each place are taken. -/
def Balanced (s r : B) (U V : Set B) : Prop := ∀ x,
  (if x ∈ U then 1 else 0) + (if x ∈ V then 1 else 0) + (if x - s ∈ U then 1 else 0) +
    (if x - r ∈ V then 1 else 0) = 2

theorem Balanced.compl (h : Balanced s r U V) : Balanced s r Uᶜ Vᶜ := by
  intro x
  have := h x
  by_cases p : x ∈ U <;> by_cases q : x ∈ V <;> by_cases v : x - s ∈ U <;>
    by_cases w : x - r ∈ V <;> simp only [Set.mem_compl_iff, p, q, v, w, ite_true, ite_false,
      not_true_eq_false, not_false_eq_true] at this ⊢ <;> omega

theorem Balanced.encard (h : Balanced s r U V) (st : Steps s r) (x : B) :
    ((taken s r U V).neighborSet x).encard = 2 := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := four_ne st x
  have key : ∀ u v : B, u ≠ v → (∀ y, (taken s r U V).Adj x y ↔ y = u ∨ y = v) →
      ((taken s r U V).neighborSet x).encard = 2 := fun u v huv hy => by
    rw [show (taken s r U V).neighborSet x = {u, v} from Set.ext fun y => hy y,
      Set.encard_pair huv]
  have adj := fun y => taken_adj (U := U) (V := V) st (x := x) (y := y)
  have h1 := h x
  by_cases p : x ∈ U <;> by_cases q : x ∈ V <;> by_cases v : x - s ∈ U <;>
    by_cases w : x - r ∈ V <;> simp only [p, q, v, w, ite_true, ite_false] at h1 <;>
    first
      | omega
      | (refine key _ _ e1 fun y => ?_; rw [adj]; simp [p, q, v, w]; done)
      | (refine key _ _ e2 fun y => ?_; rw [adj]; simp [p, q, v, w]; done)
      | (refine key _ _ e3 fun y => ?_; rw [adj]; simp [p, q, v, w]; done)
      | (refine key _ _ e4 fun y => ?_; rw [adj]; simp [p, q, v, w]; done)
      | (refine key _ _ e5 fun y => ?_; rw [adj]; simp [p, q, v, w]; done)
      | (refine key _ _ e6 fun y => ?_; rw [adj]; simp [p, q, v, w])

theorem disjoint_taken (st : Steps s r) : Disjoint (taken s r U V) (taken s r Uᶜ Vᶜ) := by
  rw [disjoint_left]
  intro x y h1 h2
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := four_ne st x
  rw [taken_adj st] at h1 h2
  rcases h1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
    simp only [e1, e2, e3, e4, e5, e6, e1.symm, e2.symm, e3.symm, e4.symm, e5.symm, e6.symm,
      false_and, or_false, false_or, true_and, Set.mem_compl_iff] at h2 <;> tauto

theorem sup_taken (st : Steps s r) :
    taken s r U V ⊔ taken s r Uᶜ Vᶜ = circulantGraph {s, r} := by
  rw [← sup_switched (S := ∅) st]
  ext x y
  rw [sup_adj, sup_adj, taken_adj st, taken_adj st, switched_adj st, switched_adj st.symm]
  simp only [Set.mem_compl_iff, Set.mem_empty_iff_false, not_false_eq_true, and_true, or_self,
    and_false, or_false, false_or]
  tauto

/-! ### Rotations -/

/-- A function that keeps its value along a rotation, except at two places where it has one same
value, is constant. -/
theorem const_of_rotation {α : Type*} {N p t t' : ℕ} (cop : Nat.Coprime p N) (ht : t < N)
    {f : ℕ → α} (go : ∀ i < N, i ≠ t → i ≠ t' → f ((i + p) % N) = f i) (same : f t' = f t) :
    ∀ i < N, f i = f t := by
  have key : ∀ j i, i < N → (i + j * p) % N = t → f i = f t := by
    intro j
    induction j with
    | zero => intro i hi h; rw [zero_mul, add_zero, Nat.mod_eq_of_lt hi] at h; rw [h]
    | succ j ih =>
      intro i hi h
      by_cases h1 : i = t
      · rw [h1]
      by_cases h2 : i = t'
      · rw [h2, same]
      rw [← go i hi h1 h2]
      refine ih _ (Nat.mod_lt _ (by omega)) ?_
      rw [Nat.mod_add_mod, ← h]
      congr 1; ring
  intro i hi
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (i + j * p) % N = t := by
    have : NeZero N := ⟨by omega⟩
    let w := ZMod.unitOfCoprime p cop
    refine ⟨(((t : ZMod N) - i) * ((w⁻¹ : (ZMod N)ˣ) : ZMod N)).val, ?_⟩
    have h1 : ((i + (((t : ZMod N) - i) * ((w⁻¹ : (ZMod N)ˣ) : ZMod N)).val * p : ℕ) : ZMod N) =
        (t : ℕ) := by
      have h2 : ((w⁻¹ : (ZMod N)ˣ) : ZMod N) * (p : ZMod N) = 1 := by
        rw [← ZMod.coe_unitOfCoprime p cop]; exact w.inv_mul
      push_cast
      rw [ZMod.natCast_val, ZMod.cast_id, mul_assoc, h2]
      ring
    have h3 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
    rwa [Nat.mod_eq_of_lt ht] at h3
  exact key j i hi hj

/-- A mark that changes at each step of a rotation of `N` places: `N` is even. -/
theorem even_of_flip {N p : ℕ} (hN : 0 < N) {f : ℕ → Bool}
    (go : ∀ i < N, f ((i + p) % N) = !f i) : N % 2 = 0 := by
  have key : ∀ j, f ((j * p) % N) = (f 0 ^^ decide (j % 2 = 1)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show (j + 1) * p = j * p + p by ring, ← Nat.mod_add_mod, go _ (Nat.mod_lt _ hN), ih]
      rcases Nat.mod_two_eq_zero_or_one j with h | h
      · rw [decide_eq_false (by omega), decide_eq_true (by omega)]; cases f 0 <;> rfl
      · rw [decide_eq_true (by omega), decide_eq_false (by omega)]; cases f 0 <;> rfl
  have h := key N
  rw [Nat.mul_mod_right] at h
  by_contra h1
  rw [decide_eq_true (by omega)] at h
  revert h; cases f 0 <;> decide

/-! ### The walk -/

/-- Where the first colour takes the step `s`: not at `0`, `d`, …, `l d`, with `d = s - r`. -/
def far (s r : B) (l : ℕ) : Set B := {x | ¬ ∃ k ≤ l, x = k • (s - r)}

/-- Where the first colour takes the step `r`: at `d`, …, `l d` and at `-r`. -/
def near (s r : B) (l : ℕ) : Set B := {x | (∃ k, 1 ≤ k ∧ k ≤ l ∧ x = k • (s - r)) ∨ x = -r}

/-- The places: `d = s - r` has order `m`, `s` is not a multiple of it, each place is a multiple of
`d` or `s` further, and the walk closes. -/
structure Corner (s r : B) (m l : ℕ) : Prop where
  order : addOrderOf (s - r) = m
  odd : ∀ k : ℕ, s ≠ k • (s - r)
  cover : ∀ x, (∃ j < m, x = j • (s - r)) ∨ ∃ j < m, x = j • (s - r) + s
  close : l • (s - r) + s + r = 0
  pos : 0 < l
  lt : l + 1 < m

/-! ### Switching the square at `(l + 1) d` (handles `gcd(m - l, m + 1) = 3`) -/

/-- Where the first colour takes the step `s`, after switching the square at `(l + 1) d`. -/
def farSq (s r : B) (l : ℕ) : Set B :=
  far s r l \ {(l + 1) • (s - r), l • (s - r) + s}

/-- Where the first colour takes the step `r`, after switching the square at `(l + 1) d`. -/
def nearSq (s r : B) (l : ℕ) : Set B :=
  near s r l ∪ {(l + 1) • (s - r), (l + 1) • (s - r) + s}

theorem mem_farSq_iff {l : ℕ} {x : B} :
    x ∈ farSq s r l ↔ x ∈ far s r l ∧ x ≠ (l + 1) • (s - r) ∧ x ≠ l • (s - r) + s := by
  simp [farSq]

theorem mem_nearSq_iff {l : ℕ} {x : B} :
    x ∈ nearSq s r l ↔ x ∈ near s r l ∨ x = (l + 1) • (s - r) ∨ x = (l + 1) • (s - r) + s := by
  simp [nearSq]; tauto

theorem r_s' (k : ℕ) : (k + 1) • (s - r) + r = k • (s - r) + s := by rw [succ_nsmul]; abel

namespace Corner

variable {m l : ℕ} (C : Corner s r m l)

include C

theorem inj {i j : ℕ} (hi : i < m) (hj : j < m) (h : i • (s - r) = j • (s - r)) : i = j :=
  nsmul_injOn_Iio_addOrderOf (by rw [C.order]; exact hi) (by rw [C.order]; exact hj) h

theorem full : m • (s - r) = 0 := by rw [← C.order]; exact addOrderOf_nsmul_eq_zero _

theorem neg_r : -r = l • (s - r) + s := (eq_neg_of_add_eq_zero_left C.close).symm

theorem odd' (i k : ℕ) : k • (s - r) ≠ i • (s - r) + s := fun h => by
  refine C.odd (k + (m - 1) * i) ?_
  have h1 : (m * i) • (s - r) = 0 := by rw [mul_comm, mul_smul, C.full, smul_zero]
  have h2 : (m - 1) * i + i = m * i := by
    have := C.lt
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  rw [add_smul, h, add_right_comm, ← add_smul, add_comm i, h2, h1, zero_add]

theorem mem_far {j : ℕ} (hj : j < m) : j • (s - r) ∈ far s r l ↔ l < j := by
  have := C.lt
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra h1
    exact h ⟨j, by omega, rfl⟩
  · rintro ⟨k, h1, h2⟩
    have := C.inj hj (by omega) h2
    omega

theorem mem_far_odd (j : ℕ) : j • (s - r) + s ∈ far s r l := by
  have := C.lt
  rintro ⟨k, h1, h2⟩
  exact C.odd' j k h2.symm

theorem mem_near {j : ℕ} (hj : j < m) : j • (s - r) ∈ near s r l ↔ 1 ≤ j ∧ j ≤ l := by
  have := C.lt
  constructor
  · rintro (⟨k, h1, h2, h3⟩ | h)
    · obtain rfl := C.inj hj (by omega) h3
      exact ⟨h1, h2⟩
    · rw [C.neg_r] at h
      exact absurd h (C.odd' l j)
  · exact fun h => Or.inl ⟨j, h.1, h.2, rfl⟩

theorem mem_near_odd {j : ℕ} (hj : j < m) : j • (s - r) + s ∈ near s r l ↔ j = l := by
  have := C.lt
  constructor
  · rintro (⟨k, h1, h2, h3⟩ | h)
    · exact absurd h3.symm (C.odd' j k)
    · rw [C.neg_r] at h
      exact C.inj hj (by omega) (add_right_cancel h)
  · rintro rfl
    exact Or.inr C.neg_r.symm

/-- Two edges of each colour at each place. -/
theorem balance : Balanced s r (far s r l) (near s r l) := by
  have hl := C.lt
  have h0 := C.pos
  intro x
  rcases C.cover x with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · -- the place before along `s`, and along `r`
    obtain ⟨i, e⟩ : ∃ i : ℕ, j • (s - r) - s = i • (s - r) + s := by
      rcases C.cover (j • (s - r) - s) with ⟨i, hi, h1⟩ | ⟨i, hi, h1⟩
      · exact absurd (sub_eq_iff_eq_add.1 h1) (C.odd' i j)
      · exact ⟨i, h1⟩
    have e2 : j • (s - r) - r ∈ near s r l ↔ j = 0 := by
      constructor
      · rintro (⟨k, h1, h2, h3⟩ | h)
        · refine absurd ?_ (C.odd' k (j + 1))
          rw [succ_nsmul, show j • (s - r) = k • (s - r) + r from sub_eq_iff_eq_add.1 h3]
          abel
        · have : j • (s - r) = 0 := by rwa [sub_eq_neg_self] at h
          exact C.inj hj (by omega) (by rw [this, zero_smul])
      · rintro rfl
        exact Or.inr (by rw [zero_smul, zero_sub])
    simp only [C.mem_far hj, C.mem_near hj, e, C.mem_far_odd, e2]
    split_ifs <;> omega
  · have e1 : j • (s - r) + s - s = j • (s - r) := add_sub_cancel_right _ _
    have e2 : j • (s - r) + s - r ∈ near s r l ↔ j < l := by
      rw [add_sub_assoc, ← succ_nsmul]
      rcases Nat.lt_or_ge (j + 1) m with h | h
      · rw [C.mem_near h]; omega
      · rw [show j + 1 = m by omega, C.full, ← zero_smul ℕ (s - r), C.mem_near (by omega)]
        omega
    simp only [e1, e2, C.mem_far hj, C.mem_near_odd hj, C.mem_far_odd]
    split_ifs <;> omega

/-! ### Both colours are connected -/

theorem mod (k : ℕ) : k • (s - r) = (k % m) • (s - r) := by
  rw [← C.order, mod_addOrderOf_nsmul]

theorem add_close (k : ℕ) : k • (s - r) + s + r = (k + m - l) • (s - r) := by
  have h1 := C.lt
  have h2 : (k + m - l) • (s - r) + l • (s - r) = k • (s - r) := by
    rw [← add_smul, show k + m - l + l = k + m by omega, add_smul, C.full, add_zero]
  rw [← h2, add_assoc, add_assoc, ← add_assoc (l • (s - r)), C.close, add_zero]

theorem s_s {k : ℕ} (hk : l < k + 1) : k • (s - r) + s + s = (k + 1 - l) • (s - r) := by
  have h1 : k • (s - r) + s + s = (k + 1) • (s - r) + s + r := by rw [succ_nsmul]; abel
  rw [h1, C.add_close, C.mod, show k + 1 + m - l = k + 1 - l + m by omega, Nat.add_mod_right,
    ← C.mod]

omit C in
theorem r_s (k : ℕ) : (k + 1) • (s - r) + r = k • (s - r) + s := by rw [succ_nsmul]; abel

theorem r_r {k : ℕ} (hk : l < k) : k • (s - r) + r + r = (k - l - 1) • (s - r) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
  rw [r_s, C.add_close, C.mod, show k + m - l = k + 1 - l - 1 + m by omega, Nat.add_mod_right,
    ← C.mod]

theorem mem_far_r (k : ℕ) : k • (s - r) + r ∈ far s r l := by
  have := C.lt
  rcases Nat.eq_zero_or_pos k with rfl | h
  · rintro ⟨i, h1, h2⟩
    refine C.odd' 0 (i + 1) ?_
    rw [zero_smul, zero_add] at h2 ⊢
    rw [succ_nsmul, ← h2]; abel
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [r_s]
    exact C.mem_far_odd k

theorem mem_near_r {k : ℕ} (hk : k < m) (h1 : k ≠ l + 1) : k • (s - r) + r ∉ near s r l := by
  have := C.lt
  rintro (⟨i, h2, h3, h4⟩ | h)
  · exact C.mem_far_r k ⟨i, h3, h4⟩
  · refine h1 (C.inj hk (by omega) ?_)
    have h2 : k • (s - r) + s = (l + 1) • (s - r) + s := by
      rw [succ_nsmul, add_right_comm, ← C.neg_r, ← h]; abel
    exact add_right_cancel h2

/-! ### Switching the square at `(l + 1) d` (handles `gcd(m - l, m + 1) = 3`) -/

theorem mem_farSq {j : ℕ} (hj : j < m) : j • (s - r) ∈ farSq s r l ↔ l + 1 < j := by
  have hl := C.lt
  rw [mem_farSq_iff, C.mem_far hj]
  refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun h1 => ⟨by omega, ?_, C.odd' l j⟩⟩
  · by_contra h4
    exact h2 (by rw [show j = l + 1 by omega])
  · intro h2; have := C.inj hj hl h2; omega

theorem mem_farSq_odd {j : ℕ} (hj : j < m) : j • (s - r) + s ∈ farSq s r l ↔ j ≠ l := by
  have hl := C.lt
  rw [mem_farSq_iff]
  simp only [C.mem_far_odd, true_and, Ne]
  refine ⟨fun ⟨_, h2⟩ h => h2 (by rw [h]), fun h => ⟨(C.odd' j (l + 1)).symm, fun h2 => ?_⟩⟩
  exact h (C.inj hj (by omega) (add_right_cancel h2))

theorem mem_nearSq {j : ℕ} (hj : j < m) : j • (s - r) ∈ nearSq s r l ↔ 1 ≤ j ∧ j ≤ l + 1 := by
  have hl := C.lt
  rw [mem_nearSq_iff, C.mem_near hj]
  constructor
  · rintro (h | h | h)
    · omega
    · have := C.inj hj hl h; omega
    · exact absurd h (C.odd' (l + 1) j)
  · intro ⟨h1, h2⟩
    rcases eq_or_lt_of_le h2 with rfl | h3
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl ⟨h1, by omega⟩

theorem mem_nearSq_odd {j : ℕ} (hj : j < m) :
    j • (s - r) + s ∈ nearSq s r l ↔ j = l ∨ j = l + 1 := by
  have hl := C.lt
  rw [mem_nearSq_iff, C.mem_near_odd hj]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact absurd h.symm (C.odd' j (l + 1))
    · exact Or.inr (C.inj hj hl (add_right_cancel h))
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)

open Classical in
/-- Two edges of each colour at each place, after switching the square at `(l + 1) d`. -/
theorem balanceSq : Balanced s r (farSq s r l) (nearSq s r l) := by
  have hl := C.lt
  have h0 := C.pos
  have hbal := C.balance
  intro x
  have h := hbal x
  have m1 : ∀ y, (y ∈ farSq s r l) ↔ (y ∈ far s r l ∧ y ≠ (l + 1) • (s - r) ∧ y ≠ l • (s - r) + s) :=
    fun _ => mem_farSq_iff
  have m2 : ∀ y, (y ∈ nearSq s r l) ↔ (y ∈ near s r l ∨ y = (l + 1) • (s - r) ∨ y = (l + 1) • (s - r) + s) :=
    fun _ => mem_nearSq_iff
  have f1 : (l + 1) • (s - r) ∈ far s r l := (C.mem_far hl).2 (by omega)
  have f2 : l • (s - r) + s ∈ far s r l := C.mem_far_odd l
  have n1 : (l + 1) • (s - r) ∉ near s r l := by rw [C.mem_near hl]; omega
  have n2 : (l + 1) • (s - r) + s ∉ near s r l := by rw [C.mem_near_odd hl]; omega
  have ne1 : (l + 1) • (s - r) ≠ l • (s - r) + s := C.odd' l (l + 1)
  have ne2 : (l + 1) • (s - r) ≠ (l + 1) • (s - r) + s := (C.odd' (l + 1) (l + 1))
  have sub1 : (l + 1) • (s - r) + s - s = (l + 1) • (s - r) := add_sub_cancel_right _ _
  have sub2 : l • (s - r) + s + s - s = l • (s - r) + s := add_sub_cancel_right _ _
  have sub3 : (l + 1) • (s - r) + r = l • (s - r) + s := r_s l
  have sub4 : (l + 1) • (s - r) + s + r - r = (l + 1) • (s - r) + s := add_sub_cancel_right _ _
  -- Compare each of the 4 indicator terms at x with `balance x`.
  have dU : (if x ∈ farSq s r l then (1 : ℕ) else 0) +
      (if x = (l + 1) • (s - r) ∨ x = l • (s - r) + s then 1 else 0) =
      if x ∈ far s r l then 1 else 0 := by
    rw [m1]
    by_cases h1 : x = (l + 1) • (s - r)
    · subst h1; simp [f1]
    · by_cases h2 : x = l • (s - r) + s
      · subst h2; simp [f2]
      · simp [h1, h2]
  have dV : (if x ∈ nearSq s r l then (1 : ℕ) else 0) =
      (if x ∈ near s r l then 1 else 0) +
      (if x = (l + 1) • (s - r) ∨ x = (l + 1) • (s - r) + s then 1 else 0) := by
    rw [m2]
    by_cases h1 : x = (l + 1) • (s - r)
    · subst h1; simp [n1]
    · by_cases h2 : x = (l + 1) • (s - r) + s
      · subst h2; simp [n2]
      · simp [h1, h2]
  have dUs : (if x - s ∈ farSq s r l then (1 : ℕ) else 0) +
      (if x = (l + 1) • (s - r) + s ∨ x = l • (s - r) + s + s then 1 else 0) =
      if x - s ∈ far s r l then 1 else 0 := by
    rw [m1]
    by_cases h1 : x = (l + 1) • (s - r) + s
    · subst h1; simp [sub1, f1]
    · by_cases h2 : x = l • (s - r) + s + s
      · subst h2; simp [sub2, f2]
      · have h1' : x - s ≠ (l + 1) • (s - r) := fun e => h1 (sub_eq_iff_eq_add.1 e)
        have h2' : x - s ≠ l • (s - r) + s := fun e => h2 (sub_eq_iff_eq_add.1 e)
        simp [h1, h2, h1', h2']
  have dVr : (if x - r ∈ nearSq s r l then (1 : ℕ) else 0) =
      (if x - r ∈ near s r l then 1 else 0) +
      (if x = l • (s - r) + s ∨ x = (l + 1) • (s - r) + s + r then 1 else 0) := by
    rw [m2]
    by_cases h1 : x = l • (s - r) + s
    · subst h1
      have : l • (s - r) + s - r = (l + 1) • (s - r) := by rw [← sub3]; abel
      simp [this, n1]
    · by_cases h2 : x = (l + 1) • (s - r) + s + r
      · subst h2; simp [sub4, n2]
      · have h1' : x - r ≠ (l + 1) • (s - r) := fun e => h1 (by
          rw [sub_eq_iff_eq_add.1 e, sub3])
        have h2' : x - r ≠ (l + 1) • (s - r) + s := fun e => h2 (sub_eq_iff_eq_add.1 e)
        simp [h1, h2, h1', h2']
  have eq_corner : (l + 1) • (s - r) + s + r = 1 • (s - r) := by
    rw [C.add_close, show l + 1 + m - l = 1 + m by omega, add_smul, C.full, add_zero]
  have eq_other : l • (s - r) + s + s = 1 • (s - r) := by
    rw [C.s_s (by omega), show l + 1 - l = 1 by omega]
  rw [eq_corner] at dVr
  rw [eq_other] at dUs
  have e_pos : (if x = (l + 1) • (s - r) ∨ x = (l + 1) • (s - r) + s then (1 : ℕ) else 0) +
      (if x = l • (s - r) + s ∨ x = 1 • (s - r) then 1 else 0) =
      (if x = (l + 1) • (s - r) ∨ x = l • (s - r) + s then 1 else 0) +
      (if x = (l + 1) • (s - r) + s ∨ x = 1 • (s - r) then 1 else 0) := by
    have ne13 : (l + 1) • (s - r) ≠ s - r := fun e => by
      have := C.inj hl (show 1 < m by omega) (by rwa [one_smul]); omega
    have ne23 : l • (s - r) + s ≠ (l + 1) • (s - r) + s := fun e => by
      have := C.inj (by omega) hl (add_right_cancel e); omega
    have ne24 : l • (s - r) + s ≠ s - r := by simpa [one_smul] using (C.odd' l 1).symm
    have ne34 : (l + 1) • (s - r) + s ≠ s - r := by simpa [one_smul] using (C.odd' (l + 1) 1).symm
    by_cases h1 : x = (l + 1) • (s - r)
    · subst h1; simp [ne1, ne2, ne13]
    · by_cases h2 : x = l • (s - r) + s
      · subst h2; simp [h1, ne23, ne24]
      · by_cases h3 : x = (l + 1) • (s - r) + s
        · subst h3; simp [h1, h2, ne34]
        · by_cases h4 : x = 1 • (s - r)
          · subst h4; simp [ne13.symm, ne24.symm, ne34.symm]
          · simp [h1, h2, h3]
  omega

variable {α : Type*} {F : B → α}

/-- The first colour: a rotation of `m - 1` places. -/
theorem red_const (cop : Nat.Coprime (m - l) (m - 1))
    (hs : ∀ x ∈ far s r l, F (x + s) = F x) (hr : ∀ x ∈ near s r l, F (x + r) = F x) (x : B) :
    F x = F (1 • (s - r)) := by
  have hl := C.lt
  have h0 := C.pos
  have zero : F 0 = F (1 • (s - r)) := by
    have h1 := hr (-r) (Or.inr rfl)
    have h2 := hs _ (C.mem_far_odd l)
    rw [neg_add_cancel, C.neg_r] at h1
    rw [h1, ← h2, C.s_s (by omega), show l + 1 - l = 1 by omega]
  have low : ∀ k, 1 ≤ k → k ≤ l → F ((k + m - l) • (s - r)) = F (k • (s - r)) := by
    intro k h1 h2
    rw [← C.add_close, add_right_comm, hs _ (C.mem_far_r k),
      hr _ ((C.mem_near (by omega)).2 ⟨h1, h2⟩)]
  have high : ∀ k, l < k → k < m → F ((k + 1 - l) • (s - r)) = F (k • (s - r)) := by
    intro k h1 h2
    rw [← C.s_s (by omega), hs _ (C.mem_far_odd k), hs _ ((C.mem_far h2).2 h1)]
  have all := const_of_rotation (t := 0) (t' := 0) (f := fun i => F ((i + 1) • (s - r))) cop
    (by omega) (fun i hi _ _ => by
      rcases Nat.lt_or_ge i l with h1 | h1
      · rw [← low (i + 1) (by omega) (by omega)]
        rcases eq_or_lt_of_le (show i + 1 ≤ l by omega) with h2 | h2
        · rw [show i + (m - l) = m - 1 by omega, Nat.mod_self,
            show i + 1 + m - l = m by omega, C.full, zero]
        · rw [Nat.mod_eq_of_lt (by omega)]; congr 2; omega
      · rw [← high (i + 1) (by omega) (by omega),
          show i + (m - l) = i + 1 - l + (m - 1) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
        congr 2; omega) rfl
  have even_ : ∀ j, F (j • (s - r)) = F (1 • (s - r)) := fun j => by
    rw [C.mod]
    have hj := Nat.mod_lt j (show 0 < m by omega)
    rcases Nat.eq_zero_or_pos (j % m) with h1 | h1
    · rw [h1, zero_smul, zero]
    · have := all (j % m - 1) (by omega)
      simpa [show j % m - 1 + 1 = j % m by omega] using this
  rcases C.cover x with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact even_ j
  · have h1 : j • (s - r) + s + s = (j + 1 + m - l) • (s - r) := by
      rw [← C.add_close, succ_nsmul]; abel
    rw [← hs _ (C.mem_far_odd j), h1, even_]

/-- The second colour: a rotation of `m + 1` places, cut at two places and joined again. -/
theorem blue_const (cop : Nat.Coprime (m - l) (m + 1))
    (hs : ∀ x ∉ far s r l, F (x + s) = F x) (hr : ∀ x ∉ near s r l, F (x + r) = F x) (x : B) :
    F x = F (l • (s - r)) := by
  have hl := C.lt
  have h0 := C.pos
  have far_ : ∀ k ≤ l, F (k • (s - r) + s) = F (k • (s - r)) := fun k h1 =>
    hs _ fun h2 => by have := (C.mem_far (by omega)).1 h2; omega
  have near_ : ∀ k, l < k → k ≤ m → F (k • (s - r) + r) = F (k • (s - r)) := by
    intro k h1 h2
    refine hr _ ?_
    rcases eq_or_lt_of_le h2 with rfl | h2
    · rw [C.full, ← zero_smul ℕ (s - r), C.mem_near (by omega)]; omega
    · rw [C.mem_near h2]; omega
  have all := const_of_rotation (t := l) (t' := l + 1) (f := fun i => F (i • (s - r))) cop
    (by omega) (fun i hi h1 h2 => by
      rcases Nat.lt_or_ge i l with h3 | h3
      · rw [← far_ i h3.le, ← hr (i • (s - r) + s) (by
          rw [C.mem_near_odd (by omega)]; exact h1), C.add_close, Nat.mod_eq_of_lt (by omega)]
        congr 2; omega
      · have h4 : i • (s - r) + r ∉ near s r l := by
          rcases eq_or_lt_of_le (show i ≤ m by omega) with rfl | h4
          · rw [C.full, ← zero_smul ℕ (s - r)]
            exact C.mem_near_r (by omega) (by omega)
          · exact C.mem_near_r h4 h2
        rw [← near_ i (by omega) (by omega), ← hr _ h4, C.r_r (by omega),
          show i + (m - l) = i - l - 1 + (m + 1) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]) (by
      rw [← near_ _ (by omega) hl.le, r_s, far_ l le_rfl])
  have even_ : ∀ j, F (j • (s - r)) = F (l • (s - r)) := fun j => by
    rw [C.mod]
    exact all _ ((Nat.mod_lt j (show 0 < m by omega)).trans (by omega))
  rcases C.cover x with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact even_ j
  · by_cases h1 : j = l
    · rw [h1, far_ l le_rfl]
    · rw [← hr _ (by rw [C.mem_near_odd hj]; exact h1), C.add_close, even_]

/-- Both colours are Hamilton cycles of the quotient. -/
theorem connected (st : Steps s r) (c₁ : Nat.Coprime (m - l) (m - 1))
    (c₂ : Nat.Coprime (m - l) (m + 1)) : (taken s r (far s r l) (near s r l)).Connected ∧
      (taken s r (far s r l)ᶜ (near s r l)ᶜ).Connected := by
  have con : ∀ {G : SimpleGraph B} (t : B), (∀ x, G.connectedComponentMk x =
      G.connectedComponentMk t) → G.Connected := fun {G} t h =>
    ⟨fun x y => ConnectedComponent.exact ((h x).trans (h y).symm)⟩
  constructor
  · refine con _ (C.red_const c₁ (fun x hx => ?_) fun x hx => ?_)
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inl ⟨rfl, hx⟩)).reachable).symm
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inr (Or.inl
        ⟨rfl, hx⟩))).reachable).symm
  · refine con _ (C.blue_const c₂ (fun x hx => ?_) fun x hx => ?_)
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inl ⟨rfl, hx⟩)).reachable).symm
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inr (Or.inl
        ⟨rfl, hx⟩))).reachable).symm

/-- The first colour after switching the square at `(l + 1) d`: still one rotation of `m - 1`
places, with one arc reversed. -/
theorem red_constSq (cop : Nat.Coprime (m - l) (m - 1))
    (hs : ∀ x ∈ farSq s r l, F (x + s) = F x) (hr : ∀ x ∈ nearSq s r l, F (x + r) = F x) (x : B) :
    F x = F (1 • (s - r)) := by
  have hl := C.lt
  have h0 := C.pos
  have sq_s : F (l • (s - r) + s) = F ((l + 1) • (s - r)) := by
    have h := hr ((l + 1) • (s - r)) (mem_nearSq_iff.2 (Or.inr (Or.inl rfl)))
    rwa [r_s] at h
  have zero_eq : F 0 = F ((l + 1) • (s - r)) := by
    have h := hr (-r) (mem_nearSq_iff.2 (Or.inl (Or.inr rfl)))
    rw [neg_add_cancel, C.neg_r] at h
    rw [h, sq_s]
  have low : ∀ k, 1 ≤ k → k ≤ l → F ((k + m - l) • (s - r)) = F (k • (s - r)) := by
    intro k h1 h2
    have hkr : k • (s - r) + r ∈ farSq s r l := by
      rw [mem_farSq_iff]
      refine ⟨C.mem_far_r k, ?_, ?_⟩
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' h1
        rw [r_s]; exact (C.odd' k' (l + 1)).symm
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' h1
        rw [r_s]; intro e; have := C.inj (by omega) (by omega) (add_right_cancel e); omega
    rw [← C.add_close, add_right_comm, hs _ hkr,
      hr _ ((C.mem_nearSq (by omega)).2 ⟨h1, by omega⟩)]
  have high : ∀ k, l + 1 < k → k < m → F ((k + 1 - l) • (s - r)) = F (k • (s - r)) := by
    intro k h1 h2
    rw [← C.s_s (by omega), hs _ ((C.mem_farSq_odd h2).2 (by omega)),
      hs _ ((C.mem_farSq h2).2 h1)]
  let f : ℕ → α := fun i => F ((i + 1) • (s - r))
  have all := const_of_rotation (t := l) (t' := l - 1) (f := f) cop (by omega)
    (fun i hi h1 h2 => by
      dsimp only [f]
      rcases Nat.lt_or_ge i l with h3 | h3
      · rw [← low (i + 1) (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
        congr 2; omega
      · rw [← high (i + 1) (by omega) (by omega),
          show i + (m - l) = i + 1 - l + (m - 1) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
        congr 2; omega)
    (by
      have h1 := low l h0 le_rfl
      rw [show l + m - l = m by omega, C.full, zero_eq] at h1
      simpa [f, show l - 1 + 1 = l by omega] using h1.symm)
  have even_ : ∀ j, F (j • (s - r)) = F (1 • (s - r)) := fun j => by
    have h0' : F (1 • (s - r)) = F ((l + 1) • (s - r)) := by simpa [f] using all 0 (by omega)
    rw [C.mod, h0']
    have hj := Nat.mod_lt j (show 0 < m by omega)
    rcases Nat.eq_zero_or_pos (j % m) with h1 | h1
    · rw [h1, zero_smul, zero_eq]
    · have := all (j % m - 1) (by omega)
      simpa [f, show j % m - 1 + 1 = j % m by omega] using this
  rcases C.cover x with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact even_ j
  · by_cases h1 : j = l
    · rw [h1, sq_s, even_]
    · have h2 : j • (s - r) + s + s = (j + 1 + m - l) • (s - r) := by
        rw [← C.add_close, succ_nsmul]; abel
      rw [← hs _ ((C.mem_farSq_odd hj).2 h1), h2, even_]

/-- The second colour after switching the square at `(l + 1) d`, when `gcd(m - l, m + 1) = 3`. -/
theorem blue_constSq (g3 : Nat.gcd (m - l) (m + 1) = 3)
    (hs : ∀ x ∉ farSq s r l, F (x + s) = F x) (hr : ∀ x ∉ nearSq s r l, F (x + r) = F x) (x : B) :
    F x = F ((l + 1) • (s - r)) := by
  have hl := C.lt
  have h0 := C.pos
  have dM : 3 ∣ m + 1 := g3 ▸ Nat.gcd_dvd_right (m - l) (m + 1)
  have dP : 3 ∣ m - l := g3 ▸ Nat.gcd_dvd_left (m - l) (m + 1)
  have dL : 3 ∣ l + 1 := by
    have : m + 1 = (m - l) + (l + 1) := by omega
    exact (Nat.dvd_add_right dP).1 (this ▸ dM)
  have cop : Nat.Coprime ((m - l) / 3) ((m + 1) / 3) := by
    have hmul : ((m - l) / 3).gcd ((m + 1) / 3) * 3 = 3 := by
      rw [← Nat.gcd_mul_right, Nat.div_mul_cancel dP, Nat.div_mul_cancel dM, g3]
    change ((m - l) / 3).gcd ((m + 1) / 3) = 1
    omega
  set N := (m + 1) / 3 with hN
  set p := (m - l) / 3 with hp
  have hN3 : 3 * N = m + 1 := by omega
  have hp3 : 3 * p = m - l := by omega
  have hNpos : 0 < N := by omega
  -- Helper: any `i < m + 1` with `i ≠ l` and `i ≠ l + 1` and `i ≠ l + 2` preserves `F` along `i ↦ (i + m - l) % (m + 1)`.
  have far_ : ∀ k ≤ l, F (k • (s - r) + s) = F (k • (s - r)) := fun k h1 =>
    hs _ fun h2 => by
      have := (C.mem_far (by omega)).1 (mem_farSq_iff.1 h2).1; omega
  have far_lp1 : F ((l + 1) • (s - r) + s) = F ((l + 1) • (s - r)) :=
    hs _ fun h2 => (mem_farSq_iff.1 h2).2.1 rfl
  have far_ls : F (l • (s - r) + s + s) = F (l • (s - r) + s) :=
    hs _ fun h2 => (mem_farSq_iff.1 h2).2.2 rfl
  have near_ : ∀ k, l + 1 < k → k ≤ m → F (k • (s - r) + r) = F (k • (s - r)) := by
    intro k h1 h2
    refine hr _ ?_
    rcases eq_or_lt_of_le h2 with rfl | h2
    · rw [C.full, ← zero_smul ℕ (s - r), C.mem_nearSq (by omega)]; omega
    · rw [C.mem_nearSq h2]; omega
  have step : ∀ i < m + 1, i ≠ l → i ≠ l + 1 → i ≠ l + 2 →
      F (((i + (m - l)) % (m + 1)) • (s - r)) = F (i • (s - r)) := by
    intro i hi h1 h2 h3
    rcases Nat.lt_or_ge i l with h4 | h4
    · rw [← far_ i h4.le, ← hr (i • (s - r) + s) (by
        rw [C.mem_nearSq_odd (by omega)]; omega), C.add_close, Nat.mod_eq_of_lt (by omega)]
      congr 2; omega
    · have h5 : i • (s - r) + r ∉ nearSq s r l := by
        have hnr : i • (s - r) + r ∉ near s r l := by
          rcases eq_or_lt_of_le (show i ≤ m by omega) with rfl | h6
          · rw [C.full, ← zero_smul ℕ (s - r)]
            exact C.mem_near_r (by omega) (by omega)
          · exact C.mem_near_r h6 h2
        rw [mem_nearSq_iff]
        rintro (h | h | h)
        · exact hnr h
        · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
          rw [r_s] at h; exact C.odd' i' (l + 1) h.symm
        · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
          rw [r_s] at h
          exact h3 (by have := C.inj (by omega) hl (add_right_cancel h); omega)
      rw [← near_ i (by omega) (by omega), ← hr _ h5, C.r_r (by omega),
        show i + (m - l) = i - l - 1 + (m + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  -- Class 0 mod 3: contains `l + 1`.
  have c0 := const_of_rotation (t := (l + 1) / 3) (t' := (l + 1) / 3)
    (f := fun j => F ((3 * j) • (s - r))) cop (by omega)
    (fun j hj h1 _ => by
      have h := step (3 * j) (by omega) (by omega) (by omega) (by omega)
      have e : (3 * j + (m - l)) % (m + 1) = 3 * ((j + p) % N) := by
        rw [show 3 * j + (m - l) = 3 * (j + p) by omega, ← hN3, Nat.mul_mod_mul_left]
      rwa [e] at h) rfl
  -- Class 1 mod 3: contains `1` and `l + 2` (if `l + 2 < m + 1`, else `0` — wait, `l + 1 < m` so `l + 2 ≤ m`!).
  have c1 := const_of_rotation (t := (l + 1) / 3) (t' := (l + 1) / 3)
    (f := fun j => F ((3 * j + 1) • (s - r))) cop (by omega)
    (fun j hj h1 _ => by
      have h := step (3 * j + 1) (by omega) (by omega) (by omega) (by omega)
      have e : (3 * j + 1 + (m - l)) % (m + 1) = 3 * ((j + p) % N) + 1 := by
        have hlt := Nat.mod_lt (j + p) hNpos
        rw [show 3 * j + 1 + (m - l) = 3 * (j + p) + 1 by omega]
        conv_lhs => rw [← Nat.div_add_mod (j + p) N]
        rw [show 3 * (N * ((j + p) / N) + (j + p) % N) + 1 =
            (3 * ((j + p) % N) + 1) + (m + 1) * ((j + p) / N) by rw [← hN3]; ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rwa [e] at h) rfl
  -- Class 2 mod 3: contains `l`.
  have c2 := const_of_rotation (t := (l - 2) / 3) (t' := (l - 2) / 3)
    (f := fun j => F ((3 * j + 2) • (s - r))) cop (by omega)
    (fun j hj h1 _ => by
      have h := step (3 * j + 2) (by omega) (by omega) (by omega) (by omega)
      have e : (3 * j + 2 + (m - l)) % (m + 1) = 3 * ((j + p) % N) + 2 := by
        have hlt := Nat.mod_lt (j + p) hNpos
        rw [show 3 * j + 2 + (m - l) = 3 * (j + p) + 2 by omega]
        conv_lhs => rw [← Nat.div_add_mod (j + p) N]
        rw [show 3 * (N * ((j + p) / N) + (j + p) % N) + 2 =
            (3 * ((j + p) % N) + 2) + (m + 1) * ((j + p) / N) by rw [← hN3]; ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rwa [e] at h) rfl
  -- Bridge from class 0 (`l + 1`) to class 1 (`l + 2`): `(l + 1) d — (l + 1) d + s — (l + 2) d`.
  have b01 : F ((l + 2) • (s - r)) = F ((l + 1) • (s - r)) := by
    have h1 := near_ (l + 2) (by omega) (by omega)
    rw [show (l + 2) • (s - r) + r = (l + 1) • (s - r) + s from r_s (l + 1)] at h1
    rw [← h1, far_lp1]
  -- Bridge from class 2 (`l`) to class 1 (`1`): `l d — l d + s — 1 d`.
  have b21 : F (l • (s - r)) = F (1 • (s - r)) := by
    rw [← far_ l le_rfl, ← far_ls, C.s_s (by omega), show l + 1 - l = 1 by omega]
  have h10 : F (1 • (s - r)) = F ((l + 1) • (s - r)) := by
    have h1 := c1 0 (by omega)
    simp only [mul_zero, zero_add] at h1
    rw [h1, show 3 * ((l + 1) / 3) + 1 = l + 2 by omega, b01]
  have even_ : ∀ j, F (j • (s - r)) = F ((l + 1) • (s - r)) := fun j => by
    rw [C.mod]
    set k := j % m
    have hk : k < m := Nat.mod_lt j (by omega)
    have hmod := Nat.div_add_mod k 3
    have := Nat.mod_lt k (show 0 < 3 by omega)
    rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with h | h | h
    · have := c0 (k / 3) (by omega)
      rw [show 3 * (k / 3) = k by omega, show 3 * ((l + 1) / 3) = l + 1 by omega] at this
      exact this
    · have := c1 (k / 3) (by omega)
      rw [show 3 * (k / 3) + 1 = k by omega, show 3 * ((l + 1) / 3) + 1 = l + 2 by omega, b01] at this
      exact this
    · have := c2 (k / 3) (by omega)
      rw [show 3 * (k / 3) + 2 = k by omega, show 3 * ((l - 2) / 3) + 2 = l by omega, b21, h10] at this
      exact this
  rcases C.cover x with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact even_ j
  · by_cases h1 : j = l
    · rw [h1, far_ l le_rfl, even_]
    · by_cases h2 : j = l + 1
      · rw [h2, far_lp1]
      · rw [← hr _ (by rw [C.mem_nearSq_odd hj]; tauto), C.add_close, even_]

/-- Both colours are Hamilton cycles of the quotient after switching `(l + 1) d`. -/
theorem connectedSq (st : Steps s r) (c₁ : Nat.Coprime (m - l) (m - 1))
    (g3 : Nat.gcd (m - l) (m + 1) = 3) :
    (taken s r (farSq s r l) (nearSq s r l)).Connected ∧
      (taken s r (farSq s r l)ᶜ (nearSq s r l)ᶜ).Connected := by
  have con : ∀ {G : SimpleGraph B} (t : B), (∀ x, G.connectedComponentMk x =
      G.connectedComponentMk t) → G.Connected := fun {G} t h =>
    ⟨fun x y => ConnectedComponent.exact ((h x).trans (h y).symm)⟩
  constructor
  · refine con _ (C.red_constSq c₁ (fun x hx => ?_) fun x hx => ?_)
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inl ⟨rfl, hx⟩)).reachable).symm
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inr (Or.inl
        ⟨rfl, hx⟩))).reachable).symm
  · refine con _ (C.blue_constSq g3 (fun x hx => ?_) fun x hx => ?_)
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inl ⟨rfl, hx⟩)).reachable).symm
    · exact (ConnectedComponent.sound ((taken_adj st).2 (Or.inr (Or.inl
        ⟨rfl, hx⟩))).reachable).symm

end Corner

end CornerWalk

namespace FibreSwitches

open SimpleGraph TurnBlocks Wheel ColourSwitch CornerWalk

universe v

variable {A : Type v} [AddCommGroup A] {a b s r : A} {m l : ℕ}

/-- **The first tour closes at `a` or `b`**: its places cannot all keep the mark of their lift. -/
theorem no_side {K : AddSubgroup A} {P : Equiv.Perm A} {u : A → Bool} (su : Side a b P u)
    (C : Corner (s : A ⧸ K) (r : A ⧸ K) m l) (even : m % 2 = 0) {κ ω : Fin 4}
    (hκ : l • (s - r) + s + r = spot a b κ) (oκ : (label true κ ^^ label false κ) = true)
    (hω : m • (s - r) = spot a b ω) (oω : (label true ω ^^ label false ω) = false)
    (hs : ∀ z : A, (z : A ⧸ K) ∈ far (s : A ⧸ K) r l → u (z + s) = u z)
    (hr : ∀ z : A, (z : A ⧸ K) ∈ near (s : A ⧸ K) r l → u (z + r) = u z) : False := by
  have hl := C.lt
  have h0 := C.pos
  have cls : ∀ k : ℕ, ((k • (s - r) : A) : A ⧸ K) = k • ((s : A ⧸ K) - r) := fun _ => rfl
  have odd_ : ∀ z, u (z + spot a b κ) = !u z := fun z => by rw [su.spot, oκ, Bool.xor_true]
  have even_ : ∀ z, u (z + spot a b ω) = u z := fun z => by rw [su.spot, oω, Bool.xor_false]
  have zero : u (1 • (s - r)) = u 0 := by
    have h1 := hr (-r) (Or.inr rfl)
    have h2 := hs (-r) (by
      rw [QuotientAddGroup.mk_neg, C.neg_r]; exact C.mem_far_odd l)
    rw [neg_add_cancel] at h1
    rw [h1, ← h2, one_smul]; congr 1; abel
  have low : ∀ k, 1 ≤ k → k ≤ l → u ((k + m - l) • (s - r)) = !u (k • (s - r)) := by
    intro k h1 h2
    have e : (k + m - l) • (s - r) + spot a b κ = k • (s - r) + r + s + spot a b ω := by
      rw [← hκ, ← hω, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show k + m - l + l = k + m by omega, add_smul]
      abel
    have h3 := congrArg u e
    rw [odd_, even_, hs _ (by exact C.mem_far_r k),
      hr _ (by exact (C.mem_near (by omega)).2 ⟨h1, h2⟩)] at h3
    rw [← h3, Bool.not_not]
  have high : ∀ k, l < k → k < m → u ((k + 1 - l) • (s - r)) = !u (k • (s - r)) := by
    intro k h1 h2
    have e : (k + 1 - l) • (s - r) + spot a b κ = k • (s - r) + s + s := by
      rw [← hκ, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show k + 1 - l + l = k + 1 by omega, succ_nsmul]
      abel
    have h3 := congrArg u e
    rw [odd_, hs _ (by exact C.mem_far_odd k), hs _ (by exact (C.mem_far h2).2 h1)] at h3
    rw [← h3, Bool.not_not]
  have := even_of_flip (N := m - 1) (p := m - l) (by omega) (f := fun i => u ((i + 1) • (s - r)))
    fun i hi => by
      rcases Nat.lt_or_ge i l with h1 | h1
      · rw [← low (i + 1) (by omega) (by omega)]
        rcases eq_or_lt_of_le (show i + 1 ≤ l by omega) with h2 | h2
        · rw [show i + (m - l) = m - 1 by omega, Nat.mod_self,
            show i + 1 + m - l = m by omega, hω, zero_add, zero, ← even_ 0, zero_add]
        · rw [Nat.mod_eq_of_lt (by omega)]; congr 2; omega
      · rw [← high (i + 1) (by omega) (by omega),
          show i + (m - l) = i + 1 - l + (m - 1) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
        congr 2; omega
  omega

/-- **A diagonal and one corner**: `s - r` generates, with `a` and `b`, a subgroup of index 2 in a
group of `8 m` elements, `m` even; `m (s - r)` is `0` or `a + b`, and `l (s - r) + s + r` is `a` or
`b`. When `m - l` is prime to `m - 1` and to `m + 1`, the edges split into three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_corner [Finite A] (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart ![s, r] a b) (gen : AddSubgroup.closure {s, r, a, b} = ⊤)
    (card : Nat.card A = 8 * m) (even : m % 2 = 0)
    (index : (AddSubgroup.closure {s - r, a, b}).index = 2)
    (turn : m • (s - r) = 0 ∨ m • (s - r) = a + b)
    (close : l • (s - r) + s + r = a ∨ l • (s - r) + s + r = b) (pos : 0 < l) (lt : l + 1 < m)
    (c₁ : Nat.Coprime (m - l) (m - 1)) (c₂ : Nat.Coprime (m - l) (m + 1)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 := by
  classical
  let K := fibreGroup ha hb
  have hK : Fibre K a b := fibre_fibreGroup ha hb six.a0 six.b0 six.ne
  set M := AddSubgroup.closure {s - r, a, b} with hM
  have aM : a ∈ M := AddSubgroup.subset_closure (by simp)
  have bM : b ∈ M := AddSubgroup.subset_closure (by simp)
  have dM : s - r ∈ M := AddSubgroup.subset_closure (by simp)
  have mk0 : ∀ v, ((spot a b v : A) : A ⧸ K) = 0 := fun v =>
    (QuotientAddGroup.eq_zero_iff _).2 ((hK.mem _).2 ⟨v, rfl⟩)
  have cB : Nat.card (A ⧸ K) = 2 * m := card_quotient hK (by omega)
  obtain ⟨κ, hκ, oκ⟩ : ∃ κ, l • (s - r) + s + r = spot a b κ ∧
      (label true κ ^^ label false κ) = true := by
    rcases close with h | h
    exacts [⟨1, h, by decide⟩, ⟨2, h, by decide⟩]
  obtain ⟨ω, hω, oω⟩ : ∃ ω, m • (s - r) = spot a b ω ∧
      (label true ω ^^ label false ω) = false := by
    rcases turn with h | h
    exacts [⟨0, h, by decide⟩, ⟨3, h, by decide⟩]
  -- the multiples of `s - r` in the quotient
  have map_ : M.map (QuotientAddGroup.mk' K) = AddSubgroup.zmultiples ((s : A ⧸ K) - r) := by
    have k1 : QuotientAddGroup.mk' K a = 0 := mk0 1
    have k2 : QuotientAddGroup.mk' K b = 0 := mk0 2
    rw [hM, AddMonoidHom.map_closure, Set.image_insert_eq, Set.image_pair, k1, k2,
      Set.pair_eq_singleton, Set.pair_comm, AddSubgroup.closure_insert_zero,
      ← AddSubgroup.zmultiples_eq_closure]
    rfl
  have index' : (AddSubgroup.zmultiples ((s : A ⧸ K) - r)).index = 2 := by
    rw [← map_, AddSubgroup.index_map_eq _ (QuotientAddGroup.mk'_surjective K), index]
    rw [QuotientAddGroup.ker_mk']
    intro x hx
    obtain ⟨v, rfl⟩ := (hK.mem x).1 hx
    fin_cases v
    exacts [zero_mem _, aM, bM, add_mem aM bM]
  have order : addOrderOf ((s : A ⧸ K) - r) = m := by
    have := AddSubgroup.card_mul_index (AddSubgroup.zmultiples ((s : A ⧸ K) - r))
    rw [Nat.card_zmultiples, index', cB] at this
    omega
  have sM : (s : A ⧸ K) ∉ AddSubgroup.zmultiples ((s : A ⧸ K) - r) := by
    intro h1
    have h2 : (r : A ⧸ K) ∈ AddSubgroup.zmultiples ((s : A ⧸ K) - r) := by
      have := sub_mem h1 (AddSubgroup.mem_zmultiples ((s : A ⧸ K) - r))
      rwa [sub_sub_cancel] at this
    have h3 : AddSubgroup.zmultiples ((s : A ⧸ K) - r) = ⊤ := by
      rw [← top_le_iff, ← closure_class hK gen, AddSubgroup.closure_le]
      rintro x (rfl | rfl)
      exacts [h1, h2]
    rw [h3, AddSubgroup.index_top] at index'
    omega
  have mult : ∀ x ∈ AddSubgroup.zmultiples ((s : A ⧸ K) - r), ∃ j < m,
      x = j • ((s : A ⧸ K) - r) := fun x hx => by
    obtain ⟨j, hj, h1⟩ := Finset.mem_image.1 (mem_zmultiples_iff_mem_range_addOrderOf.1 hx)
    rw [Finset.mem_range, order] at hj
    exact ⟨j, hj, h1.symm⟩
  have C : Corner (s : A ⧸ K) (r : A ⧸ K) m l := by
    refine ⟨order, fun k h1 => sM ?_, fun x => ?_, ?_,
      pos, lt⟩
    · have := AddSubgroup.nsmul_mem_zmultiples ((s : A ⧸ K) - r) k
      rwa [← h1] at this
    · by_cases h1 : x ∈ AddSubgroup.zmultiples ((s : A ⧸ K) - r)
      · exact Or.inl (mult x h1)
      · obtain ⟨j, hj, h2⟩ := mult (x - s) (by
          rw [sub_eq_add_neg x, AddSubgroup.add_mem_iff_of_index_two index', neg_mem_iff]
          exact iff_of_false h1 sM)
        exact Or.inr ⟨j, hj, by rw [← h2, sub_add_cancel]⟩
    · exact (congrArg (fun z : A => (z : A ⧸ K)) hκ).trans (mk0 κ)
  have hz : ∀ i < m, i • ((s : A ⧸ K) - r) = 0 → i = 0 := fun i hi h =>
    C.inj hi (by omega) (by rw [h, zero_smul])
  have st : Steps (s : A ⧸ K) (r : A ⧸ K) := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have h1 := C.add_close 1
      have h2 : (1 + m - l) • ((s : A ⧸ K) - r) = 0 := by rw [← h1, ← h]; abel
      rcases eq_or_lt_of_le (show 1 ≤ l by omega) with h3 | h3
      · rw [← h3] at c₁
        have := (Nat.coprime_self _).1 c₁
        omega
      · have := hz _ (by omega) h2
        omega
    · have h1 := C.close
      have h2 : (l + 1) • ((s : A ⧸ K) - r) = 0 := by
        have h3 : (l + 1) • ((s : A ⧸ K) - r) + (r + r) = 0 := by
          rw [← C.close, succ_nsmul]; abel
        rwa [h, add_zero] at h3
      have := hz _ lt h2
      omega
    · have := hz 1 (by omega) (by rw [one_smul, h, sub_self])
      omega
    · have h1 := C.close
      rw [add_assoc, h, add_zero] at h1
      have := hz l (by omega) h1
      omega
  obtain ⟨con₁, con₂⟩ := C.connected st c₁ c₂
  obtain ⟨P, P', Q, f, g, h, h', W, W', turn', hG, inj, -, all, -⟩ :=
    exists_wheels_of_split hK six st (n := 2 * m) (by omega) (by omega) (sup_taken st)
      (disjoint_taken st) (C.balance.encard st) (C.balance.compl.encard st) con₁ con₂
  refine isHamiltonDecomposableInto_of_odd_shift W W' (by omega) (by omega) ?_ ha hb six.ne turn' hG
    inj
  by_contra hh
  obtain ⟨u, su⟩ := W.exists_side (Bool.not_eq_true _ ▸ hh)
  have link : ∀ {x y : A}, y = P x ∨ y = P.symm x → u y = u x := fun {x y} h => by
    obtain ⟨e, d⟩ := Link.exists_dir h
    exact d.side su
  exact no_side su C even hκ oκ hω oω
    (fun z hz => link (all z s (by simp) ((taken_adj st).2 (Or.inl ⟨rfl, hz⟩))))
    fun z hz => link (all z r (by simp) ((taken_adj st).2 (Or.inr (Or.inl ⟨rfl, hz⟩))))

/-- **The first tour closes at `a` or `b`** after switching the square at `(l + 1) d`. -/
theorem no_sideSq {K : AddSubgroup A} {P : Equiv.Perm A} {u : A → Bool} (su : Side a b P u)
    (C : Corner (s : A ⧸ K) (r : A ⧸ K) m l) (even : m % 2 = 0)
    (cop : Nat.Coprime (m - l) (m - 1)) {κ ω : Fin 4}
    (hκ : l • (s - r) + s + r = spot a b κ) (oκ : (label true κ ^^ label false κ) = true)
    (hω : m • (s - r) = spot a b ω) (oω : (label true ω ^^ label false ω) = false)
    (hs : ∀ z : A, (z : A ⧸ K) ∈ farSq (s : A ⧸ K) r l → u (z + s) = u z)
    (hr : ∀ z : A, (z : A ⧸ K) ∈ nearSq (s : A ⧸ K) r l → u (z + r) = u z) : False := by
  have hl := C.lt
  have h0 := C.pos
  have odd_ : ∀ z, u (z + spot a b κ) = !u z := fun z => by rw [su.spot, oκ, Bool.xor_true]
  have even_ : ∀ z, u (z + spot a b ω) = u z := fun z => by rw [su.spot, oω, Bool.xor_false]
  have sq_s : u (l • (s - r) + s) = u ((l + 1) • (s - r)) := by
    have h := hr ((l + 1) • (s - r)) (mem_nearSq_iff.2 (Or.inr (Or.inl rfl)))
    rwa [r_s'] at h
  have sq_r : u (1 • (s - r)) = !u ((l + 1) • (s - r) + s) := by
    have h := hr ((l + 1) • (s - r) + s) (mem_nearSq_iff.2 (Or.inr (Or.inr rfl)))
    have e' : (l + 1) • (s - r) + s + r = 1 • (s - r) + spot a b κ := by
      rw [← hκ, succ_nsmul, one_smul]; abel
    rw [e', odd_] at h
    have := congrArg (!·) h; simpa using this
  have zero_eq : u 0 = !u ((l + 1) • (s - r)) := by
    have h := hr (-r) (mem_nearSq_iff.2 (Or.inl (Or.inr rfl)))
    rw [neg_add_cancel] at h
    have hneg : u (l • (s - r) + s) = !u (-r) := by
      have := congrArg u (show l • (s - r) + s = (-r) + spot a b κ by rw [← hκ]; abel)
      rwa [odd_] at this
    rw [h, ← sq_s, hneg, Bool.not_not]
  -- Wait: `-r` is `l d + s` modulo `K`, so `u (-r) = !u (l d + s)`!
  -- Thus `u 0 = !u ((l + 1) d)` and `u (2 d) = !u (1 d)`.
  have hlow_r : ∀ k, 1 ≤ k → k ≤ l →
      ((k • (s - r) + r : A) : A ⧸ K) ∈ farSq (s : A ⧸ K) r l := by
    intro k h1 h2
    rw [mem_farSq_iff]
    refine ⟨C.mem_far_r k, ?_, ?_⟩
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' h1
      rw [r_s']; exact (C.odd' k' (l + 1)).symm
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' h1
      rw [r_s']; intro e
      change k' • ((s : A ⧸ K) - r) + s = l • ((s : A ⧸ K) - r) + s at e
      have := C.inj (by omega) (by omega) (add_right_cancel e); omega
  have low : ∀ k, 1 ≤ k → k ≤ l → u ((k + m - l) • (s - r)) = !u (k • (s - r)) := by
    intro k h1 h2
    have e : (k + m - l) • (s - r) + spot a b κ = k • (s - r) + r + s + spot a b ω := by
      rw [← hκ, ← hω, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show k + m - l + l = k + m by omega, add_smul]
      abel
    have h3 := congrArg u e
    rw [odd_, even_, hs _ (hlow_r k h1 h2), hr _ ((C.mem_nearSq (by omega)).2 ⟨h1, by omega⟩)] at h3
    rw [← h3, Bool.not_not]
  have high : ∀ k, l + 1 < k → k < m → u ((k + 1 - l) • (s - r)) = !u (k • (s - r)) := by
    intro k h1 h2
    have e : (k + 1 - l) • (s - r) + spot a b κ = k • (s - r) + s + s := by
      rw [← hκ, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show k + 1 - l + l = k + 1 by omega, succ_nsmul]
      abel
    have h3 := congrArg u e
    rw [odd_, hs _ ((C.mem_farSq_odd h2).2 (by omega)), hs _ ((C.mem_farSq h2).2 h1)] at h3
    rw [← h3, Bool.not_not]
  have two_eq : u (2 • (s - r)) = u (1 • (s - r)) := by
    have e : 2 • (s - r) + spot a b κ = (l + 1) • (s - r) + s + s := by
      rw [← hκ, add_assoc (l • (s - r)), ← add_assoc _ (l • (s - r)), ← add_smul,
        show 2 + l = l + 2 by omega, show l + 2 = (l + 1) + 1 by omega, succ_nsmul]
      abel
    have h3 := congrArg u e
    have h4 : u ((l + 1) • (s - r) + s) = !u (1 • (s - r)) := by
      have := congrArg (!·) sq_r; simpa using this.symm
    rw [odd_, hs _ ((C.mem_farSq_odd hl).2 (by omega)), h4] at h3
    have := congrArg (!·) h3; simpa using this
  -- On the rotation `i ↦ (i + (m - l)) % (m - 1)`, `f i := u ((i + 1) • (s - r))` flips at every
  -- step except `i = l - 1` (gives `u 0 = !u ((l + 1) d)`) and `i = l` (gives `u (2 d) = !u (1 d)`).
  let N := m - 1
  let p := m - l
  let f : ℕ → Bool := fun i => u ((i + 1) • (s - r))
  have step_f : ∀ i < N, i ≠ l - 1 → i ≠ l → f ((i + p) % N) = !f i := by
    intro i hi h1 h2
    dsimp only [f]
    rcases Nat.lt_or_ge i l with h3 | h3
    · rw [← low (i + 1) (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
      congr 2; omega
    · rw [← high (i + 1) (by omega) (by omega),
        show i + p = i + 1 - l + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      congr 2; omega
  have fl_eq : f (l - 1) = f l := by
    have h1 := low l h0 le_rfl
    rw [show l + m - l = m by omega, hω] at h1
    have h1' : u (0 + spot a b ω) = !u (l • (s - r)) := by rwa [zero_add]
    rw [even_] at h1'
    change u ((l - 1 + 1) • (s - r)) = u ((l + 1) • (s - r))
    rw [show l - 1 + 1 = l by omega]
    have h2 : u (l • (s - r)) = !u 0 := by
      have := congrArg (!·) h1'; simpa using this.symm
    rw [h2, zero_eq, Bool.not_not]
  have f1_eq : f 1 = f 0 := by simpa [f] using two_eq
  -- Follow `j ↦ (j * p) % N`: find `a < N` with `(a * p) % N = l`.
  have : NeZero N := ⟨by omega⟩
  let w := ZMod.unitOfCoprime p cop
  let a := ((l : ZMod N) * ((w⁻¹ : (ZMod N)ˣ) : ZMod N)).val
  have ha_lt : a < N := ZMod.val_lt _
  have ha_mod : (a * p) % N = l := by
    have h1 : ((a * p : ℕ) : ZMod N) = ((l : ℕ) : ZMod N) := by
      have h2 : ((w⁻¹ : (ZMod N)ˣ) : ZMod N) * (p : ZMod N) = 1 := by
        rw [← ZMod.coe_unitOfCoprime p cop]; exact w.inv_mul
      push_cast
      rw [ZMod.natCast_val, ZMod.cast_id, mul_assoc, h2, mul_one]
    have h3 : (a * p) % N = l % N := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
    rwa [Nat.mod_eq_of_lt (show l < N by omega)] at h3
  have ha1_mod : ((a + 1) * p) % N = 1 := by
    rw [show (a + 1) * p = a * p + p by ring, ← Nat.mod_add_mod, ha_mod,
      show l + p = 1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hNm1_mod : ((N - 1) * p) % N = l - 1 := by
    have h1 : (((N - 1) * p) + p : ℕ) % N = 0 := by
      rw [show (N - 1) * p + p = N * p by rw [← Nat.succ_mul, Nat.succ_eq_add_one,
          Nat.sub_add_cancel (by omega)], Nat.mul_mod_right]
    have h2 : ((l - 1) + p : ℕ) % N = 0 := by
      rw [show l - 1 + p = N by omega, Nat.mod_self]
    have e : (((N - 1) * p : ℕ) : ZMod N) = ((l - 1 : ℕ) : ZMod N) := by
      have z1 : (((N - 1) * p : ℕ) : ZMod N) + (p : ZMod N) = 0 := by
        rw [← Nat.cast_add, ← ZMod.natCast_mod, h1, Nat.cast_zero]
      have z2 : ((l - 1 : ℕ) : ZMod N) + (p : ZMod N) = 0 := by
        rw [← Nat.cast_add, ← ZMod.natCast_mod, h2, Nat.cast_zero]
      exact add_right_cancel (z1.trans z2.symm)
    have h3 : ((N - 1) * p) % N = (l - 1) % N := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
    rwa [Nat.mod_eq_of_lt (show l - 1 < N by omega)] at h3
  have hinj : ∀ j₁ < N, ∀ j₂ < N, (j₁ * p) % N = (j₂ * p) % N → j₁ = j₂ := by
    intro j₁ h1 j₂ h2 heq
    have hz : ((j₁ : ℕ) : ZMod N) * (p : ZMod N) = ((j₂ : ℕ) : ZMod N) * (p : ZMod N) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']; exact heq
    have hunit : IsUnit (p : ZMod N) := by
      rw [← ZMod.coe_unitOfCoprime p cop]; exact w.isUnit
    have h := hunit.mul_right_cancel hz
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
  have walk : ∀ i < N, ∀ k, (∀ j < k, (i + j * p) % N ≠ l - 1 ∧ (i + j * p) % N ≠ l) →
      f ((i + k * p) % N) = (f i ^^ decide (k % 2 = 1)) := by
    intro i hi k
    induction k with
    | zero => intro _; simp [Nat.mod_eq_of_lt hi]
    | succ k ih =>
      intro h
      rw [show i + (k + 1) * p = (i + k * p) + p by ring, ← Nat.mod_add_mod,
        step_f _ (Nat.mod_lt _ (by omega)) (h k (by omega)).1 (h k (by omega)).2,
        ih (fun j hj => h j (by omega))]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · rw [decide_eq_false (by omega), decide_eq_true (by omega)]; cases f i <;> rfl
      · rw [decide_eq_true (by omega), decide_eq_false (by omega)]; cases f i <;> rfl
  have eq1 : f l = (f 0 ^^ decide (a % 2 = 1)) := by
    have h := walk 0 (by omega) a (fun j hj => by
      simp only [zero_add]
      refine ⟨fun e => ?_, fun e => ?_⟩
      · have := hinj j (by omega) (N - 1) (by omega) (e.trans hNm1_mod.symm); omega
      · have := hinj j (by omega) a ha_lt (e.trans ha_mod.symm); omega)
    simpa [ha_mod] using h
  have eq2 : f (l - 1) = (f 1 ^^ decide ((N - 1 - (a + 1)) % 2 = 1)) := by
    have ha_ne : a + 1 < N := by
      by_contra hcon
      have haN : a = N - 1 := by omega
      have := ha_mod; rw [haN, hNm1_mod] at this; omega
    have step1 : ∀ j, (1 + j * p) % N = ((a + 1 + j) * p) % N := fun j => by
      have := Nat.mod_add_mod ((a + 1) * p) N (j * p)
      rw [ha1_mod] at this
      rw [show (a + 1 + j) * p = (a + 1) * p + j * p by ring, ← this]
    have h := walk 1 (by omega) (N - 1 - (a + 1)) (fun j hj => by
      rw [step1 j]
      refine ⟨fun e => ?_, fun e => ?_⟩
      · have := hinj (a + 1 + j) (by omega) (N - 1) (by omega) (e.trans hNm1_mod.symm); omega
      · have := hinj (a + 1 + j) (by omega) a ha_lt (e.trans ha_mod.symm); omega)
    rw [step1, show a + 1 + (N - 1 - (a + 1)) = N - 1 by omega, hNm1_mod] at h
    exact h
  rw [fl_eq, eq1, f1_eq] at eq2
  have hpar : a % 2 = (N - 1 - (a + 1)) % 2 := by
    by_contra hne
    have : decide (a % 2 = 1) = !decide ((N - 1 - (a + 1)) % 2 = 1) := by
      rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one (N - 1 - (a + 1)) with h2 | h2 <;> simp [h1, h2] at hne ⊢
    rw [this] at eq2
    generalize f 0 = bf at eq2
    generalize decide ((N - 1 - (a + 1)) % 2 = 1) = bc at eq2
    cases bf <;> cases bc <;> simp at eq2
  have ha_lt' : a + 1 < N := by
    by_contra hcon
    have haN : a = N - 1 := by omega
    have := ha_mod; rw [haN, hNm1_mod] at this; omega
  have hN_even : N % 2 = 0 := by omega
  omega

/-- **A diagonal and one corner, with `gcd(m - l, m + 1) = 3`**: switching the single square at
`(l + 1) (s - r)` merges the two blue cycles and keeps the red cycle whole. -/
theorem isHamiltonDecomposableInto_of_corner_three [Finite A] (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart ![s, r] a b) (gen : AddSubgroup.closure {s, r, a, b} = ⊤)
    (card : Nat.card A = 8 * m) (even : m % 2 = 0)
    (index : (AddSubgroup.closure {s - r, a, b}).index = 2)
    (turn : m • (s - r) = 0 ∨ m • (s - r) = a + b)
    (close : l • (s - r) + s + r = a ∨ l • (s - r) + s + r = b) (pos : 0 < l) (lt : l + 1 < m)
    (c₁ : Nat.Coprime (m - l) (m - 1)) (g3 : Nat.gcd (m - l) (m + 1) = 3) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 := by
  classical
  let K := fibreGroup ha hb
  have hK : Fibre K a b := fibre_fibreGroup ha hb six.a0 six.b0 six.ne
  set M := AddSubgroup.closure {s - r, a, b} with hM
  have aM : a ∈ M := AddSubgroup.subset_closure (by simp)
  have bM : b ∈ M := AddSubgroup.subset_closure (by simp)
  have mk0 : ∀ v, ((spot a b v : A) : A ⧸ K) = 0 := fun v =>
    (QuotientAddGroup.eq_zero_iff _).2 ((hK.mem _).2 ⟨v, rfl⟩)
  have cB : Nat.card (A ⧸ K) = 2 * m := card_quotient hK (by omega)
  obtain ⟨κ, hκ, oκ⟩ : ∃ κ, l • (s - r) + s + r = spot a b κ ∧
      (label true κ ^^ label false κ) = true := by
    rcases close with h | h
    exacts [⟨1, h, by decide⟩, ⟨2, h, by decide⟩]
  obtain ⟨ω, hω, oω⟩ : ∃ ω, m • (s - r) = spot a b ω ∧
      (label true ω ^^ label false ω) = false := by
    rcases turn with h | h
    exacts [⟨0, h, by decide⟩, ⟨3, h, by decide⟩]
  have map_ : M.map (QuotientAddGroup.mk' K) = AddSubgroup.zmultiples ((s : A ⧸ K) - r) := by
    have k1 : QuotientAddGroup.mk' K a = 0 := mk0 1
    have k2 : QuotientAddGroup.mk' K b = 0 := mk0 2
    rw [hM, AddMonoidHom.map_closure, Set.image_insert_eq, Set.image_pair, k1, k2,
      Set.pair_eq_singleton, Set.pair_comm, AddSubgroup.closure_insert_zero,
      ← AddSubgroup.zmultiples_eq_closure]
    rfl
  have index' : (AddSubgroup.zmultiples ((s : A ⧸ K) - r)).index = 2 := by
    rw [← map_, AddSubgroup.index_map_eq _ (QuotientAddGroup.mk'_surjective K), index]
    rw [QuotientAddGroup.ker_mk']
    intro x hx
    obtain ⟨v, rfl⟩ := (hK.mem x).1 hx
    fin_cases v
    exacts [zero_mem _, aM, bM, add_mem aM bM]
  have order : addOrderOf ((s : A ⧸ K) - r) = m := by
    have := AddSubgroup.card_mul_index (AddSubgroup.zmultiples ((s : A ⧸ K) - r))
    rw [Nat.card_zmultiples, index', cB] at this
    omega
  have sM : (s : A ⧸ K) ∉ AddSubgroup.zmultiples ((s : A ⧸ K) - r) := by
    intro h1
    have h2 : (r : A ⧸ K) ∈ AddSubgroup.zmultiples ((s : A ⧸ K) - r) := by
      have := sub_mem h1 (AddSubgroup.mem_zmultiples ((s : A ⧸ K) - r))
      rwa [sub_sub_cancel] at this
    have h3 : AddSubgroup.zmultiples ((s : A ⧸ K) - r) = ⊤ := by
      rw [← top_le_iff, ← closure_class hK gen, AddSubgroup.closure_le]
      rintro x (rfl | rfl)
      exacts [h1, h2]
    rw [h3, AddSubgroup.index_top] at index'
    omega
  have mult : ∀ x ∈ AddSubgroup.zmultiples ((s : A ⧸ K) - r), ∃ j < m,
      x = j • ((s : A ⧸ K) - r) := fun x hx => by
    obtain ⟨j, hj, h1⟩ := Finset.mem_image.1 (mem_zmultiples_iff_mem_range_addOrderOf.1 hx)
    rw [Finset.mem_range, order] at hj
    exact ⟨j, hj, h1.symm⟩
  have C : Corner (s : A ⧸ K) (r : A ⧸ K) m l := by
    refine ⟨order, fun k h1 => sM ?_, fun x => ?_, ?_, pos, lt⟩
    · have := AddSubgroup.nsmul_mem_zmultiples ((s : A ⧸ K) - r) k
      rwa [← h1] at this
    · by_cases h1 : x ∈ AddSubgroup.zmultiples ((s : A ⧸ K) - r)
      · exact Or.inl (mult x h1)
      · obtain ⟨j, hj, h2⟩ := mult (x - s) (by
          rw [sub_eq_add_neg x, AddSubgroup.add_mem_iff_of_index_two index', neg_mem_iff]
          exact iff_of_false h1 sM)
        exact Or.inr ⟨j, hj, by rw [← h2, sub_add_cancel]⟩
    · exact (congrArg (fun z : A => (z : A ⧸ K)) hκ).trans (mk0 κ)
  have hz : ∀ i < m, i • ((s : A ⧸ K) - r) = 0 → i = 0 := fun i hi h =>
    C.inj hi (by omega) (by rw [h, zero_smul])
  have st : Steps (s : A ⧸ K) (r : A ⧸ K) := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have h1 := C.add_close 1
      have h2 : (1 + m - l) • ((s : A ⧸ K) - r) = 0 := by rw [← h1, ← h]; abel
      rcases eq_or_lt_of_le (show 1 ≤ l by omega) with h3 | h3
      · rw [← h3] at c₁
        have := (Nat.coprime_self _).1 c₁
        omega
      · have := hz _ (by omega) h2
        omega
    · have h1 := C.close
      have h2 : (l + 1) • ((s : A ⧸ K) - r) = 0 := by
        have h3 : (l + 1) • ((s : A ⧸ K) - r) + (r + r) = 0 := by
          rw [← C.close, succ_nsmul]; abel
        rwa [h, add_zero] at h3
      have := hz _ lt h2
      omega
    · have := hz 1 (by omega) (by rw [one_smul, h, sub_self])
      omega
    · have h1 := C.close
      rw [add_assoc, h, add_zero] at h1
      have := hz l (by omega) h1
      omega
  obtain ⟨con₁, con₂⟩ := C.connectedSq st c₁ g3
  obtain ⟨P, P', Q, f, g, h, h', W, W', turn', hG, inj, -, all, -⟩ :=
    exists_wheels_of_split hK six st (n := 2 * m) (by omega) (by omega) (sup_taken st)
      (disjoint_taken st) (C.balanceSq.encard st) (C.balanceSq.compl.encard st) con₁ con₂
  refine isHamiltonDecomposableInto_of_odd_shift W W' (by omega) (by omega) ?_ ha hb six.ne turn' hG
    inj
  by_contra hh
  obtain ⟨u, su⟩ := W.exists_side (Bool.not_eq_true _ ▸ hh)
  have link : ∀ {x y : A}, y = P x ∨ y = P.symm x → u y = u x := fun {x y} h => by
    obtain ⟨e, d⟩ := Link.exists_dir h
    exact d.side su
  exact no_sideSq su C even c₁ hκ oκ hω oω
    (fun z hz => link (all z s (by simp) ((taken_adj st).2 (Or.inl ⟨rfl, hz⟩))))
    fun z hz => link (all z r (by simp) ((taken_adj st).2 (Or.inr (Or.inl ⟨rfl, hz⟩))))

end FibreSwitches
