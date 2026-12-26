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

/-- A graph is connected when the only functions that keep their value along its two kinds of edges
are the constant ones. -/
theorem connected_of_const (st : Steps s r)
    (h : ∀ F : B → (taken s r U V).ConnectedComponent, (∀ x ∈ U, F (x + s) = F x) →
      (∀ x ∈ V, F (x + r) = F x) → ∃ y, ∀ x, F x = F y) : (taken s r U V).Connected := by
  obtain ⟨y, hy⟩ := h (taken s r U V).connectedComponentMk
    (fun x hx => (ConnectedComponent.sound
      ((taken_adj st).2 (Or.inl ⟨rfl, hx⟩)).reachable).symm)
    fun x hx => (ConnectedComponent.sound
      ((taken_adj st).2 (Or.inr (Or.inl ⟨rfl, hx⟩))).reachable).symm
  have : Nonempty B := ⟨y⟩
  exact ⟨fun u v => ConnectedComponent.exact ((hy u).trans (hy v).symm)⟩

/-! ### Rotations -/

/-- Multiplication by a number prime to `N` is injective modulo `N`. -/
theorem mul_mod_inj {N p : ℕ} (cop : Nat.Coprime p N) :
    ∀ t₁ < N, ∀ t₂ < N, (t₁ * p) % N = (t₂ * p) % N → t₁ = t₂ := fun _ h1 _ h2 h =>
  Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_right_of_coprime cop.symm h) h1 h2

/-- The place `N - 1` of the rotation by `p` is the one before `0`. -/
theorem last_mul_mod {N p t : ℕ} (ht : t < N) (h : (t + p) % N = 0) : ((N - 1) * p) % N = t := by
  refine Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' p ?_) (Nat.mod_lt _ (by omega)) ht
  rw [Nat.ModEq, Nat.mod_add_mod, h, ← Nat.succ_mul, Nat.succ_eq_add_one,
    Nat.sub_add_cancel (by omega), Nat.mul_mod_right]

/-- When `i p` is `j` modulo `N`, the place `i - 1` of the rotation by `p` is `j` after the one
before `0`. -/
theorem pred_mul_mod {N p t i j : ℕ} (hi : 0 < i) (hij : (i * p) % N = j) (ht : t + j < N)
    (h : (t + p) % N = 0) : ((i - 1) * p) % N = t + j := by
  refine Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' p ?_) (Nat.mod_lt _ (by omega)) ht
  rw [Nat.ModEq, Nat.mod_add_mod, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hi, hij,
    add_right_comm, ← Nat.mod_add_mod, h, zero_add, Nat.mod_eq_of_lt (by omega)]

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

/-- A function that keeps its value along a rotation, except at one place, is constant. -/
theorem eq_of_rotation {α : Type*} {N p t : ℕ} (cop : Nat.Coprime p N) (ht : t < N) {f : ℕ → α}
    (go : ∀ j < N, j ≠ t → f ((j + p) % N) = f j) : ∀ j₁ < N, ∀ j₂ < N, f j₁ = f j₂ := by
  have h := const_of_rotation (t' := t) cop ht (fun i hi h _ => go i hi h) rfl
  exact fun j₁ h1 j₂ h2 => (h j₁ h1).trans (h j₂ h2).symm

/-- A mark that changes at each step of a rotation of `N` places, `N` odd, except at one place, is
the same on both sides of that place. -/
theorem eq_of_flip {N p t : ℕ} (odd : N % 2 = 1) (ht : t < N)
    {f : ℕ → Bool} (go : ∀ j < N, j ≠ t → f ((j + p) % N) = !f j) : f t = f ((t + p) % N) := by
  by_contra hne
  have := even_of_flip (N := N) (p := p) (by omega) (f := f) fun i hi => by
    by_cases h : i = t
    · subst h; revert hne; cases f i <;> cases f ((i + p) % N) <;> simp
    · exact go i hi h
  omega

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

/-- One step back along `r` is one step less of `s - r`, then `s`. -/
theorem r_s (k : ℕ) : (k + 1) • (s - r) + r = k • (s - r) + s := by rw [succ_nsmul]; abel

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
  exact ⟨connected_of_const st fun _ hs hr => ⟨_, C.red_const c₁ hs hr⟩,
    connected_of_const st fun _ hs hr => ⟨_, C.blue_const c₂ hs hr⟩⟩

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

/-- **From two cycles of the quotient to three of the group.** The places where the first colour takes
`s` and `r` are two sets `U`, `V` of the quotient by `K`. When each place has two edges of each
colour, both colours are connected, and the lifts of the first one cannot all keep a mark
(`Side`), the edges split into three Hamilton cycles. Every start made by exchanging the colours
along a diagonal, one corner and some squares goes through this. -/
theorem isHamiltonDecomposableInto_of_corner_sets [Finite A] (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart ![s, r] a b) (gen : AddSubgroup.closure {s, r, a, b} = ⊤)
    (card : Nat.card A = 8 * m) (index : (AddSubgroup.closure {s - r, a, b}).index = 2)
    (turn : m • (s - r) = 0 ∨ m • (s - r) = a + b)
    (close : l • (s - r) + s + r = a ∨ l • (s - r) + s + r = b) (pos : 0 < l) (lt : l + 1 < m)
    (one : l ≠ 1)
    (sets : ∀ {K : AddSubgroup A} {κ ω : Fin 4}, Corner (s : A ⧸ K) (r : A ⧸ K) m l →
      Steps (s : A ⧸ K) (r : A ⧸ K) →
      l • (s - r) + s + r = spot a b κ → (label true κ ^^ label false κ) = true →
      m • (s - r) = spot a b ω → (label true ω ^^ label false ω) = false →
      ∃ U V : Set (A ⧸ K), Balanced (s : A ⧸ K) r U V ∧
        ((taken (s : A ⧸ K) r U V).Connected ∧ (taken (s : A ⧸ K) r Uᶜ Vᶜ).Connected) ∧
        ∀ {P : Equiv.Perm A} {u : A → Bool}, Side a b P u →
          (∀ z : A, (z : A ⧸ K) ∈ U → u (z + s) = u z) →
          (∀ z : A, (z : A ⧸ K) ∈ V → u (z + r) = u z) → False) :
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
      have := hz _ (by omega) h2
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
  obtain ⟨U, V, bal, ⟨con₁, con₂⟩, no⟩ := sets C st hκ oκ hω oω
  obtain ⟨P, P', Q, f, g, h, h', W, W', turn', hG, inj, -, all, -⟩ :=
    exists_wheels_of_split hK six st (n := 2 * m) (by omega) (by omega) (sup_taken st)
      (disjoint_taken st) (bal.encard st) (bal.compl.encard st) con₁ con₂
  refine isHamiltonDecomposableInto_of_odd_shift W W' (by omega) (by omega) ?_ ha hb six.ne turn' hG
    inj
  by_contra hh
  obtain ⟨u, su⟩ := W.exists_side (Bool.not_eq_true _ ▸ hh)
  have link : ∀ {x y : A}, y = P x ∨ y = P.symm x → u y = u x := fun {x y} h => by
    obtain ⟨e, d⟩ := Link.exists_dir h
    exact d.side su
  exact no su
    (fun z hz => link (all z s (by simp) ((taken_adj st).2 (Or.inl ⟨rfl, hz⟩))))
    fun z hz => link (all z r (by simp) ((taken_adj st).2 (Or.inr (Or.inl ⟨rfl, hz⟩))))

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
  refine isHamiltonDecomposableInto_of_corner_sets ha hb six gen card index turn close pos lt ?_
    fun C st hκ oκ hω oω => ⟨_, _,
      C.balance,
      C.connected st c₁ c₂,
      fun su => no_side su C even hκ oκ hω oω⟩
  rintro rfl
  have := (Nat.coprime_self _).1 c₁
  omega

end FibreSwitches
