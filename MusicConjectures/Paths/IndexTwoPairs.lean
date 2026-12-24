module

public import MusicConjectures.Paths.IndexTwoColumns

/-!
# A step of index two: which way the switched tours run

`a` and `b` are the steps of a grid and `θ` is a homomorphism to `ZMod 2` with `θ a = 1` and
`θ b = 0`. Then the colour that follows `b` always runs the same way: along `b` where `θ` is 0 and
against `b` where `θ` is 1, whatever squares are switched (`Next`, `dir_of_next`). So two switched
squares are enough to find an edge and its image under `s` that are passed the same way:

* `hasCross_of_same`: squares `s` apart, when `θ s = 0`;
* `hasCross_of_opposite`: squares `s - b` apart, when `θ s = 1`.

`exists_two_switches`: a colour that is one tour is cut in two by one switch more, and a second
switch joins the two pieces when its two edges lie one on each.
-/

@[expose] public section

namespace TourDirection

open SimpleGraph

variable {T : Type*} {C : SimpleGraph T} {f : ℕ → T} {N : ℕ} (R : IsRun C f N)
include R

/-- A direction given at each edge, one edge in and one edge out, is that of the run or its
opposite. -/
theorem IsRun.dir_of_rel {E : T → T → Prop} (h : ∀ {x y}, C.Adj x y → E x y ∨ E y x)
    (out : ∀ {x y z}, E x y → E x z → y = z) (into : ∀ {x y z}, E y x → E z x → y = z)
    (asymm : ∀ {x y}, E x y → ¬ E y x) :
    (∀ x y, C.Adj x y → E x y → Dir f N x y) ∨ (∀ x y, C.Adj x y → E x y → Dir f N y x) := by
  have adj : ∀ k < N, C.Adj (f k) (f (k + 1)) := fun k hk => R.adj.2 ⟨k, hk, rfl⟩
  have ne : ∀ k, k + 1 < N → f k ≠ f (k + 1 + 1) := fun k hk h => by
    have := R.edge (i := k) (j := k + 1) (by omega) hk (by rw [h]; exact Sym2.eq_swap)
    omega
  have key : (∀ k < N, E (f k) (f (k + 1))) ∨ ∀ k < N, E (f (k + 1)) (f k) := by
    rcases Nat.eq_zero_or_pos N with rfl | h0
    · exact Or.inl fun k hk => absurd hk (by omega)
    rcases h (adj 0 h0) with h1 | h1
    · refine Or.inl fun k => ?_
      induction k with
      | zero => exact fun _ => h1
      | succ k ih =>
        intro hk
        exact (h (adj _ hk)).resolve_right fun h2 => ne k hk (into (ih (by omega)) h2)
    · refine Or.inr fun k => ?_
      induction k with
      | zero => exact fun _ => h1
      | succ k ih =>
        intro hk
        exact (h (adj _ hk)).resolve_left fun h2 => ne k hk (out (ih (by omega)) h2)
  refine key.imp (fun key x y hxy e => ?_) fun key x y hxy e => ?_
  · refine (R.dir_or hxy).resolve_right ?_
    rintro ⟨k, hk, rfl, rfl⟩
    exact asymm e (key k hk)
  · refine (R.dir_or hxy).resolve_left ?_
    rintro ⟨k, hk, rfl, rfl⟩
    exact asymm e (key k hk)

/-- **Two exchanges.** The run passes from `u` to `u'` and from `v` to `v'`. Take these two edges
out and join `u` to `v'` and `u'` to `v`: the places split in two parts, told apart by `P`. If two
more edges, from `x` to `x'` and from `y` to `y'`, lie one in each part, the same exchange with them
makes one piece again. -/
theorem IsRun.exists_parts {X : Type*} {u u' v v' : T} (h1 : Dir f N u u') (h2 : Dir f N v v')
    (hne : s(u, u') ≠ s(v, v')) :
    ∃ P : T → Prop, (P u ↔ ¬ P u') ∧ (P u ↔ P v') ∧ (P u' ↔ P v) ∧
      (∀ t t', C.Adj t t' → s(t, t') ≠ s(u, u') → s(t, t') ≠ s(v, v') → (P t ↔ P t')) ∧
      ∀ x x' y y', Dir f N x x' → Dir f N y y' → s(x, x') ≠ s(u, u') → s(x, x') ≠ s(v, v') →
        s(y, y') ≠ s(u, u') → s(y, y') ≠ s(v, v') → (P x ↔ ¬ P y) →
        ∀ F : T → X, (∀ t t', C.Adj t t' → s(t, t') ≠ s(u, u') → s(t, t') ≠ s(v, v') →
          s(t, t') ≠ s(x, x') → s(t, t') ≠ s(y, y') → F t = F t') →
        F u = F v' → F u' = F v → F x = F y' → F x' = F y → ∀ t t', F t = F t' := by
  obtain ⟨i, hi, rfl, rfl⟩ := h1
  obtain ⟨j, hj, rfl, rfl⟩ := h2
  have hij : i ≠ j := by rintro rfl; exact hne rfl
  -- the places after the first edge, up to the second
  have mem : ∀ {p q : ℕ}, q < N → ∀ {m}, m ≤ N →
      ((∃ k, p < k ∧ k ≤ q ∧ f k = f m) ↔ p < m ∧ m ≤ q) := by
    intro p q hq m hm
    constructor
    · rintro ⟨k, k1, k2, hk⟩
      rcases Nat.eq_zero_or_pos m with rfl | m0
      · rw [← R.closed] at hk
        have := R.inj (by omega) (by omega) (by omega) le_rfl hk
        omega
      · have := R.inj (by omega) (by omega) m0 hm hk
        omega
    · rintro ⟨m1, m2⟩
      exact ⟨m, m1, m2, rfl⟩
  have main : ∀ {p q : ℕ}, p < q → q < N → ∃ P : T → Prop,
      ∀ {m}, m ≤ N → (P (f m) ↔ p < m ∧ m ≤ q) :=
    fun {p q} _ hq => ⟨fun t => ∃ k, p < k ∧ k ≤ q ∧ f k = t, fun {m} hm => mem hq hm⟩
  obtain ⟨P, hP⟩ : ∃ P : T → Prop, ∀ {m}, m ≤ N → (P (f m) ↔ min i j < m ∧ m ≤ max i j) :=
    main (by omega) (by omega)
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP (by omega), hP (by omega)]; omega
  · rw [hP (by omega), hP (by omega)]; omega
  · rw [hP (by omega), hP (by omega)]; omega
  · intro t t' htt h1 h2
    obtain ⟨k, hk, h⟩ := R.adj.1 htt
    rw [h] at h1 h2
    have k1 : k ≠ i := by rintro rfl; exact h1 rfl
    have k2 : k ≠ j := by rintro rfl; exact h2 rfl
    have : P (f k) ↔ P (f (k + 1)) := by rw [hP (by omega), hP (by omega)]; omega
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [this, this.symm]
  · rintro _ _ _ _ ⟨k, hk, rfl, rfl⟩ ⟨l, hl, rfl, rfl⟩ n1 n2 n3 n4 hkl F flat e1 e2 e3 e4
    have k1 : k ≠ i := by rintro rfl; exact n1 rfl
    have k2 : k ≠ j := by rintro rfl; exact n2 rfl
    have l1 : l ≠ i := by rintro rfl; exact n3 rfl
    have l2 : l ≠ j := by rintro rfl; exact n4 rfl
    rw [hP (by omega), hP (by omega)] at hkl
    have step : ∀ m < N, m ≠ i → m ≠ j → m ≠ k → m ≠ l → F (f m) = F (f (m + 1)) :=
      fun m hm m1 m2 m3 m4 => flat _ _ (R.adj.2 ⟨m, hm, rfl⟩) (fun h => m1 (R.edge hm hi h))
        (fun h => m2 (R.edge hm hj h)) (fun h => m3 (R.edge hm hk h)) fun h => m4 (R.edge hm hl h)
    -- the same with the edges in the order in which they are met
    have four : ∀ {p q r o : ℕ}, p < q → q < r → r < N → (o < p ∨ r < o) → o < N →
        (∀ m < N, m ≠ p → m ≠ q → m ≠ r → m ≠ o → F (f m) = F (f (m + 1))) →
        F (f p) = F (f (r + 1)) → F (f (p + 1)) = F (f r) → F (f q) = F (f (o + 1)) →
        F (f (q + 1)) = F (f o) → ∀ m ≤ N, F (f m) = F (f p) := by
      intro p q r o pq qr rN ho oN st e1 e2 e3 e4 m hm
      have arc : ∀ {x y : ℕ}, x ≤ y → y ≤ N → (∀ m, x ≤ m → m < y → m ≠ p ∧ m ≠ q ∧ m ≠ r ∧ m ≠ o) →
          F (f x) = F (f y) := fun {x y} hxy hy h =>
        const_run (fun m m1 m2 => st m (by omega) (h m m1 m2).1 (h m m1 m2).2.1 (h m m1 m2).2.2.1
          (h m m1 m2).2.2.2) hxy
      have a1 : F (f (p + 1)) = F (f q) := arc (by omega) (by omega) (by omega)
      have a2 : F (f (q + 1)) = F (f r) := arc (by omega) (by omega) (by omega)
      have cl : F (f N) = F (f 0) := by rw [R.closed]
      rcases ho with ho | ho
      · have a3 : F (f (r + 1)) = F (f N) := arc (by omega) le_rfl (by omega)
        have a4 : F (f 0) = F (f o) := arc (by omega) (by omega) (by omega)
        have a5 : F (f (o + 1)) = F (f p) := arc (by omega) (by omega) (by omega)
        have b : m ≤ o ∨ (o + 1 ≤ m ∧ m ≤ p) ∨ (p + 1 ≤ m ∧ m ≤ q) ∨ (q + 1 ≤ m ∧ m ≤ r) ∨
            r + 1 ≤ m := by omega
        rcases b with b | ⟨b, b'⟩ | ⟨b, b'⟩ | ⟨b, b'⟩ | b
        · have : F (f m) = F (f o) := arc b (by omega) (by omega)
          grind
        · exact arc b' (by omega) (by omega)
        · have : F (f m) = F (f q) := arc b' (by omega) (by omega)
          grind
        · have : F (f m) = F (f r) := arc b' (by omega) (by omega)
          grind
        · have : F (f m) = F (f N) := arc hm le_rfl (by omega)
          grind
      · have a3 : F (f (r + 1)) = F (f o) := arc (by omega) (by omega) (by omega)
        have a4 : F (f (o + 1)) = F (f N) := arc (by omega) le_rfl (by omega)
        have a5 : F (f 0) = F (f p) := arc (by omega) (by omega) (by omega)
        have b : m ≤ p ∨ (p + 1 ≤ m ∧ m ≤ q) ∨ (q + 1 ≤ m ∧ m ≤ r) ∨ (r + 1 ≤ m ∧ m ≤ o) ∨
            o + 1 ≤ m := by omega
        rcases b with b | ⟨b, b'⟩ | ⟨b, b'⟩ | ⟨b, b'⟩ | b
        · exact arc b (by omega) (by omega)
        · have : F (f m) = F (f q) := arc b' (by omega) (by omega)
          grind
        · have : F (f m) = F (f r) := arc b' (by omega) (by omega)
          grind
        · have : F (f m) = F (f o) := arc b' (by omega) (by omega)
          grind
        · have : F (f m) = F (f N) := arc hm le_rfl (by omega)
          grind
    have all : ∃ z, ∀ m ≤ N, F (f m) = z := by
      by_cases hk' : min i j < k ∧ k ≤ max i j
      · have hl' := hkl.1 hk'
        rcases Nat.lt_or_ge i j with h | h
        · exact ⟨_, four (p := i) (q := k) (r := j) (o := l) (by omega) (by omega) hj (by omega) hl
            (fun m a b c d e => step m a b d c e) e1 e2 e3 e4⟩
        · exact ⟨_, four (p := j) (q := k) (r := i) (o := l) (by omega) (by omega) hi (by omega) hl
            (fun m a b c d e => step m a d b c e) e2.symm e1.symm e3 e4⟩
      · have hl' : min i j < l ∧ l ≤ max i j := by tauto
        rcases Nat.lt_or_ge i j with h | h
        · exact ⟨_, four (p := i) (q := l) (r := j) (o := k) (by omega) (by omega) hj (by omega) hk
            (fun m a b c d e => step m a b d e c) e1 e2 e4.symm e3.symm⟩
        · exact ⟨_, four (p := j) (q := l) (r := i) (o := k) (by omega) (by omega) hi (by omega) hk
            (fun m a b c d e => step m a d b e c) e2.symm e1.symm e4.symm e3.symm⟩
    obtain ⟨z, hz⟩ := all
    have : ∀ t, F t = z := fun t => by
      obtain ⟨m, -, hm, rfl⟩ := R.surj t
      exact hz m hm
    intro t t'
    rw [this, this]

end TourDirection

namespace IndexTwo

open SimpleGraph SwitchedTorus ColourSwitch TourDirection ColumnTours

universe u

variable {A : Type u} [AddCommGroup A] {a b s : A} {S : Set A} {θ φ : A →+ ZMod 2}

/-- From `x` to the next place of the colour that follows `b`: along `b` where `θ` is 0, against
`b` where `θ` is 1, and by `a` or `-a` on the side of a switched square. -/
def Next (θ : A →+ ZMod 2) (a b : A) (S : Set A) (x y : A) : Prop :=
  (θ x = 0 ∧ ((y = x + b ∧ x ∉ S ∧ x - a ∉ S) ∨ (y = x + a ∧ x ∈ S) ∨ (y = x - a ∧ x - a ∈ S))) ∨
  (θ x = 1 ∧ ((y = x - b ∧ x - b ∉ S ∧ x - b - a ∉ S) ∨ (y = x + a ∧ x - b ∈ S) ∨
    (y = x - a ∧ x - b - a ∈ S)))

section
variable (st : Steps a b)
include st

theorem adj_of_next {x y : A} (h : Next θ a b S x y) : (switched b a S).Adj x y := by
  rw [switched_adj st.symm, show x - a - b = x - b - a by abel]
  unfold Next at h
  tauto

variable (hS : Valid a b S) (ta : θ a = 1) (tb : θ b = 0)
include hS ta tb

omit st hS in
theorem theta_steps (x : A) : θ (x + a) = θ x + 1 ∧ θ (x - a) = θ x + 1 ∧ θ (x + b) = θ x ∧
    θ (x - b) = θ x := by
  have : ∀ z : ZMod 2, z - 1 = z + 1 := by decide
  simp [ta, tb, this]

omit hS in
theorem next_or {x y : A} (h : (switched b a S).Adj x y) :
    Next θ a b S x y ∨ Next θ a b S y x := by
  have two : ∀ z : ZMod 2, (z = 0 ∧ z + 1 = 1) ∨ (z = 1 ∧ z + 1 = 0) := by decide
  obtain ⟨t1, t2, t3, t4⟩ := theta_steps ta tb x
  rw [switched_adj st.symm, show x - a - b = x - b - a by abel] at h
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rcases two (θ x) with ⟨h0, -⟩ | ⟨h0, -⟩
    · exact Or.inl (Or.inl ⟨h0, Or.inl ⟨rfl, h⟩⟩)
    · exact Or.inr (Or.inr ⟨by rw [t3, h0], Or.inl ⟨by abel, by simpa using h⟩⟩)
  · have e : x + a - b - a = x - b := by abel
    rcases two (θ x) with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h with h | h
    · exact Or.inl (Or.inl ⟨h0, Or.inr (Or.inl ⟨rfl, h⟩)⟩)
    · exact Or.inr (Or.inr ⟨by rw [t1, h1], Or.inr (Or.inr ⟨by abel, by rwa [e]⟩)⟩)
    · exact Or.inr (Or.inl ⟨by rw [t1, h1], Or.inr (Or.inr ⟨by abel, by simpa using h⟩)⟩)
    · exact Or.inl (Or.inr ⟨h0, Or.inr (Or.inl ⟨rfl, h⟩)⟩)
  · rcases two (θ x) with ⟨h0, -⟩ | ⟨h0, -⟩
    · exact Or.inr (Or.inl ⟨by rw [t4, h0], Or.inl ⟨by abel, h⟩⟩)
    · exact Or.inl (Or.inr ⟨h0, Or.inl ⟨rfl, h⟩⟩)
  · have e : x - a - b = x - b - a := by abel
    rcases two (θ x) with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h with h | h
    · exact Or.inl (Or.inl ⟨h0, Or.inr (Or.inr ⟨rfl, h⟩)⟩)
    · exact Or.inr (Or.inr ⟨by rw [t2, h1], Or.inr (Or.inl ⟨by abel, by rwa [e]⟩)⟩)
    · exact Or.inr (Or.inl ⟨by rw [t2, h1], Or.inr (Or.inl ⟨by abel, h⟩)⟩)
    · exact Or.inl (Or.inr ⟨h0, Or.inr (Or.inr ⟨rfl, h⟩)⟩)

omit st ta tb in
theorem next_out {x y z : A} (h : Next θ a b S x y) (h' : Next θ a b S x z) : y = z := by
  have v1 : x - a ∈ S → x ∉ S := fun h => by simpa using (hS _ h).1
  have v2 : x - b - a ∈ S → x - b ∉ S := fun h => by simpa using (hS _ h).1
  have : (0 : ZMod 2) ≠ 1 := by decide
  unfold Next at h h'
  grind

omit st in
/-- `Next` turned round. -/
theorem next_into {x y z : A} (h : Next θ a b S y x) (h' : Next θ a b S z x) : y = z := by
  have v1 : x - a ∈ S → x ∉ S := fun h => by simpa using (hS _ h).1
  have v2 : x - b - a ∈ S → x - b ∉ S := fun h => by simpa using (hS _ h).1
  have ne : (0 : ZMod 2) ≠ 1 := by decide
  have key : ∀ {y}, Next θ a b S y x →
      (θ x = 0 ∧ ((y = x - b ∧ x - b ∉ S ∧ x - b - a ∉ S) ∨ (y = x + a ∧ x - b ∈ S) ∨
        (y = x - a ∧ x - b - a ∈ S))) ∨
      (θ x = 1 ∧ ((y = x + b ∧ x ∉ S ∧ x - a ∉ S) ∨ (y = x + a ∧ x ∈ S) ∨
        (y = x - a ∧ x - a ∈ S))) := by
    intro y h
    obtain ⟨t1, t2, t3, t4⟩ := theta_steps ta tb y
    have o1 : (0 : ZMod 2) + 1 = 1 := by decide
    have o2 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases h with ⟨h0, h | h | h⟩ | ⟨h0, h | h | h⟩ <;> obtain ⟨rfl, k⟩ := h
    · exact Or.inl ⟨by rw [t3, h0], Or.inl ⟨by abel, by simpa using k⟩⟩
    · exact Or.inr ⟨by rw [t1, h0, o1], Or.inr (Or.inr ⟨by abel, by simpa using k⟩)⟩
    · exact Or.inr ⟨by rw [t2, h0, o1], Or.inr (Or.inl ⟨by abel, k⟩)⟩
    · exact Or.inr ⟨by rw [t4, h0], Or.inl ⟨by abel, k⟩⟩
    · exact Or.inl ⟨by rw [t1, h0, o2], Or.inr (Or.inr ⟨by abel, by
        rwa [show y + a - b - a = y - b by abel]⟩)⟩
    · exact Or.inl ⟨by rw [t2, h0, o2], Or.inr (Or.inl ⟨by abel, by
        rwa [show y - a - b = y - b - a by abel]⟩)⟩
  have h := key h
  have h' := key h'
  grind

theorem next_asymm {x y : A} (h : Next θ a b S x y) : ¬ Next θ a b S y x := by
  intro h'
  have ne : (0 : ZMod 2) ≠ 1 := by decide
  obtain ⟨t1, t2, t3, t4⟩ := theta_steps ta tb x
  have o1 : (0 : ZMod 2) + 1 = 1 := by decide
  have o2 : (1 : ZMod 2) + 1 = 0 := by decide
  have v1 : x - a ∈ S → x ∉ S := fun h => by simpa using (hS _ h).1
  have v2 : x - b ∈ S → x ∉ S := fun h => by simpa using (hS _ h).2
  have v3 : x - b - a ∈ S → x - a ∉ S := fun h => by
    have := (hS _ h).2; rwa [show x - b - a + b = x - a by abel] at this
  have b0 := st.right
  have q1 : x ≠ x + b + b := fun h => b0 (by rw [add_assoc] at h; simpa using h)
  have q2 : x ≠ x - b - b := fun h => b0 (by
    rw [sub_sub] at h; exact sub_eq_self.1 h.symm)
  have e1 : x + a - b - a = x - b := by abel
  have e2 : x - a - b = x - b - a := by abel
  have w1 := st.ne
  have w2 := st.ne_neg
  have q3 : x ≠ x + b + a := fun h => w2 (by rw [add_assoc, add_comm b] at h; simpa using h)
  have q4 : x ≠ x + b - a := fun h => w1 (by
    rw [eq_sub_iff_add_eq] at h; exact add_left_cancel h)
  have q5 : x ≠ x - b + a := fun h => w1 (by
    rw [sub_add_eq_add_sub, eq_sub_iff_add_eq] at h; exact (add_left_cancel h).symm)
  have q6 : x ≠ x - b - a := fun h => w2 (by
    rw [sub_sub, add_comm b] at h; exact sub_eq_self.1 h.symm)
  have a0 := st.left
  have q7 : x ≠ x + a + a := fun h => a0 (by rw [add_assoc] at h; simpa using h)
  have q8 : x ≠ x - a - a := fun h => a0 (by
    rw [sub_sub] at h; exact sub_eq_self.1 h.symm)
  have q9 : x ≠ x + a + b := fun h => w2 (by rw [add_assoc] at h; simpa using h)
  have q10 : x ≠ x + a - b := fun h => w1 (by
    rw [eq_sub_iff_add_eq] at h; exact (add_left_cancel h).symm)
  have q11 : x ≠ x - a + b := fun h => w1 (by
    rw [sub_add_eq_add_sub, eq_sub_iff_add_eq] at h; exact add_left_cancel h)
  have q12 : x ≠ x - a - b := fun h => w2 (by
    rw [sub_sub] at h; exact sub_eq_self.1 h.symm)
  rcases h with ⟨h0, h | h | h⟩ | ⟨h0, h | h | h⟩ <;> obtain ⟨rfl, h⟩ := h <;>
    rcases h' with ⟨h1, h' | h' | h'⟩ | ⟨h1, h' | h' | h'⟩ <;> obtain ⟨h2, h'⟩ := h' <;>
    simp only [add_sub_cancel_right, e1, e2, sub_add_cancel, t1, t2, t3, t4, h0, o1, o2] at * <;>
    tauto

/-- The run follows `Next`, or goes against it. -/
theorem dir_of_next {f : ℕ → A} {N : ℕ} (R : IsRun (switched b a S) f N) :
    (∀ x y, Next θ a b S x y → Dir f N x y) ∨ (∀ x y, Next θ a b S x y → Dir f N y x) :=
  (R.dir_of_rel (fun h => next_or st ta tb h) (fun h h' => next_out hS h h')
    (fun h h' => next_into hS ta tb h h') fun h => next_asymm st hS ta tb h).imp
    (fun h x y e => h x y (adj_of_next st e) e) fun h x y e => h x y (adj_of_next st e) e

/-- Two edges that `Next` and `s` agree on give the exchange. -/
theorem hasCross_of_next [Finite A] (h1 : (switched a b S).Connected)
    (h2 : (switched b a S).Connected) {x y : A} (e : Next θ a b S x y)
    (e' : Next θ a b S (x + s) (y + s)) (hxy : φ x ≠ φ y) : HasCross b a s φ := by
  refine hasCross_of_switched st.symm hS.symm h2 h1 fun f N R => ?_
  rcases dir_of_next st hS ta tb R with h | h
  · exact ⟨x, y, h _ _ e, h _ _ e', hxy⟩
  · exact ⟨y, x, h _ _ e, h _ _ e', hxy.symm⟩

/-- **Switched squares `s` apart**, `s` on the side where `θ` is 0. -/
theorem hasCross_of_same [Finite A] (h1 : (switched a b S).Connected)
    (h2 : (switched b a S).Connected) (ts : θ s = 0) (pa : φ a = 1) {x : A} (hx : x ∈ S)
    (hx' : x + s ∈ S) : HasCross b a s φ := by
  have two : ∀ z : ZMod 2, z ≠ z + 1 := by decide
  have ne : φ x ≠ φ (x + a) := by rw [map_add, pa]; exact two _
  have o : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases o (θ x) with h | h
  · refine hasCross_of_next st hS ta tb h1 h2 (x := x) (y := x + a)
      (Or.inl ⟨h, Or.inr (Or.inl ⟨rfl, hx⟩)⟩)
      (Or.inl ⟨by simp [h, ts], Or.inr (Or.inl ⟨by abel, hx'⟩)⟩) ne
  · refine hasCross_of_next st hS ta tb h1 h2 (x := x + a) (y := x)
      (Or.inl ⟨by rw [map_add, h, ta]; decide, Or.inr (Or.inr ⟨by abel, by simpa using hx⟩)⟩)
      (Or.inl ⟨by rw [map_add, map_add, h, ta, ts]; decide, Or.inr (Or.inr ⟨by abel, ?_⟩)⟩)
      ne.symm
    rwa [show x + a + s - a = x + s by abel]

/-- **Switched squares `s - b` apart**, `s` on the side where `θ` is 1. -/
theorem hasCross_of_opposite [Finite A] (h1 : (switched a b S).Connected)
    (h2 : (switched b a S).Connected) (ts : θ s = 1) (pa : φ a = 1) {x : A} (hx : x ∈ S)
    (hx' : x + s - b ∈ S) : HasCross b a s φ := by
  have two : ∀ z : ZMod 2, z ≠ z + 1 := by decide
  have ne : φ x ≠ φ (x + a) := by rw [map_add, pa]; exact two _
  have o : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases o (θ x) with h | h
  · refine hasCross_of_next st hS ta tb h1 h2 (x := x) (y := x + a)
      (Or.inl ⟨h, Or.inr (Or.inl ⟨rfl, hx⟩)⟩)
      (Or.inr ⟨by simp [h, ts], Or.inr (Or.inl ⟨by abel, hx'⟩)⟩) ne
  · refine hasCross_of_next st hS ta tb h1 h2 (x := x + a) (y := x)
      (Or.inl ⟨by rw [map_add, h, ta]; decide, Or.inr (Or.inr ⟨by abel, by simpa using hx⟩)⟩)
      (Or.inr ⟨by rw [map_add, map_add, h, ta, ts]; decide, Or.inr (Or.inr ⟨by abel, ?_⟩)⟩)
      ne.symm
    rwa [show x + a + s - b - a = x + s - b by abel]

/-- The two edges that a switch at `q` takes from the colour are passed opposite ways. -/
theorem dir_square {f : ℕ → A} {N : ℕ} (R : IsRun (switched b a S) f N) {q : A} (h0 : q ∉ S)
    (h1 : q - a ∉ S) (h2 : q + a ∉ S) :
    (Dir f N q (q + b) ∧ Dir f N (q + a + b) (q + a)) ∨
      (Dir f N (q + b) q ∧ Dir f N (q + a) (q + a + b)) := by
  have o : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have o1 : (0 : ZMod 2) + 1 = 1 := by decide
  have o2 : (1 : ZMod 2) + 1 = 0 := by decide
  have key : (Next θ a b S q (q + b) ∧ Next θ a b S (q + a + b) (q + a)) ∨
      (Next θ a b S (q + b) q ∧ Next θ a b S (q + a) (q + a + b)) := by
    rcases o (θ q) with h | h
    · exact Or.inl ⟨Or.inl ⟨h, Or.inl ⟨rfl, h0, h1⟩⟩,
        Or.inr ⟨by simp [h, ta, tb], Or.inl ⟨by abel, by simpa using ⟨h2, h0⟩⟩⟩⟩
    · exact Or.inr ⟨Or.inr ⟨by simp [h, tb], Or.inl ⟨by abel, by simpa using ⟨h0, h1⟩⟩⟩,
        Or.inl ⟨by rw [map_add, h, ta, o2], Or.inl ⟨rfl, h2, by simpa using h0⟩⟩⟩
  rcases dir_of_next st hS ta tb R with h | h
  · exact key.imp (fun k => ⟨h _ _ k.1, h _ _ k.2⟩) fun k => ⟨h _ _ k.1, h _ _ k.2⟩
  · exact key.symm.imp (fun k => ⟨h _ _ k.1, h _ _ k.2⟩) fun k => ⟨h _ _ k.1, h _ _ k.2⟩

/-- **One switch cuts the tour in two parts, a second one joins them.** The parts are told apart by
`P`; the second switch, at `q`, needs an edge of its square in each part. -/
theorem exists_two_switches [Finite A] (hc : (switched b a S).Connected) {p : A} (p0 : p ∉ S)
    (p1 : p - a ∉ S) (p2 : p + a ∉ S) :
    ∃ P : A → Prop, (P p ↔ ¬ P (p + b)) ∧ (P p ↔ P (p + a)) ∧ (P (p + b) ↔ P (p + a + b)) ∧
      (∀ x, (switched b a S).Adj x (x + b) → x ≠ p → x ≠ p + a → (P x ↔ P (x + b))) ∧
      (∀ x, (switched b a S).Adj x (x + a) → (P x ↔ P (x + a))) ∧
      ∀ q, q ∉ S → q - a ∉ S → q + a ∉ S → q ≠ p → q ≠ p + a → q + a ≠ p → (P q ↔ ¬ P (q + a)) →
        (switched b a (insert p (insert q S))).Connected := by
  have e := sup_switched (S := S) st.symm
  obtain ⟨f, N, R⟩ := exists_isRun (G := circulantGraph {b, a})
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
      ⟨‹_›, inferInstance, ⟨e ▸ le_sup_left, encard_neighborSet st.symm hS.symm⟩, hc⟩)
  -- edges of the step `b` are the same only if they start at the same place
  have eb : ∀ {x y : A}, s(x, x + b) = s(y, y + b) → x = y := fun {x y} h => by
    rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, h'⟩
    · exact h
    · rw [h, add_assoc] at h'
      exact absurd (by simpa using h') st.right
  have eab : ∀ {x y : A}, s(x, x + a) ≠ s(y, y + b) := fun {x y} h => by
    rcases Sym2.eq_iff.1 h with ⟨rfl, h⟩ | ⟨h, h'⟩
    · exact st.ne (add_left_cancel h)
    · rw [h, add_assoc] at h'
      exact st.ne_neg (by rw [add_comm]; simpa using h')
  have paa : p ≠ p + a := fun h => st.left_ne (by simpa using h)
  let K := switched b a
  -- the edges that both switches keep
  have keep : ∀ {q t t' : A}, (K S).Adj t t' → s(t, t') ≠ s(p, p + b) →
      s(t, t') ≠ s(p + a, p + a + b) → s(t, t') ≠ s(q, q + b) → s(t, t') ≠ s(q + a, q + a + b) →
      (K (insert p (insert q S))).Adj t t' := by
    have main : ∀ {q t : A}, t ∉ S → t - a ∉ S → s(t, t + b) ≠ s(p, p + b) →
        s(t, t + b) ≠ s(p + a, p + a + b) → s(t, t + b) ≠ s(q, q + b) →
        s(t, t + b) ≠ s(q + a, q + a + b) → (K (insert p (insert q S))).Adj t (t + b) := by
      intro q t h1 h2 n1 n2 n3 n4
      refine adj_left st.symm ?_ ?_
      · rintro (rfl | rfl | h)
        exacts [n1 rfl, n3 rfl, h1 h]
      · rintro (h | h | h)
        · exact n2 (by rw [sub_eq_iff_eq_add.1 h])
        · exact n4 (by rw [sub_eq_iff_eq_add.1 h])
        · exact h2 h
    intro q t t' h n1 n2 n3 n4
    rcases (switched_adj st.symm).1 h with ⟨rfl, h1, h2⟩ | ⟨rfl, k⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, k⟩
    · exact main h1 h2 n1 n2 n3 n4
    · exact adj_right st.symm (k.imp (fun h => Or.inr (Or.inr h)) fun h => Or.inr (Or.inr h))
    · rw [Sym2.eq_swap] at n1 n2 n3 n4
      have := main (q := q) (t := t - b) h1 h2
      rw [sub_add_cancel] at this
      exact (this n1 n2 n3 n4).symm
    · have := adj_right (S := insert p (insert q S)) st.symm (x := t - a)
        (k.imp (fun h => Or.inr (Or.inr h)) fun h => Or.inr (Or.inr h))
      rw [sub_add_cancel] at this
      exact this.symm
  -- the four edges are different
  have two : ∀ {q : A}, q ≠ p → q ≠ p + a → q + a ≠ p →
      s(q, q + b) ≠ s(p, p + b) ∧ s(q, q + b) ≠ s(p + a, p + a + b) ∧
      s(q + a, q + a + b) ≠ s(p, p + b) ∧ s(q + a, q + a + b) ≠ s(p + a, p + a + b) :=
    fun h1 h2 h3 => ⟨fun h => h1 (eb h), fun h => h2 (eb h), fun h => h3 (eb h),
      fun h => h1 (add_right_cancel (eb h))⟩
  have ppa : s(p, p + b) ≠ s(p + a, p + a + b) := fun h => paa (eb h)
  -- the pieces of the new colour, as sets of places
  obtain ⟨P, c1, c2, c3, cl, join⟩ : ∃ P : A → Prop, (P p ↔ ¬ P (p + b)) ∧ (P p ↔ P (p + a)) ∧
      (P (p + b) ↔ P (p + a + b)) ∧
      (∀ t t', (K S).Adj t t' → s(t, t') ≠ s(p, p + b) → s(t, t') ≠ s(p + a, p + a + b) →
        (P t ↔ P t')) ∧
      ∀ q, q ∉ S → q - a ∉ S → q + a ∉ S → q ≠ p → q ≠ p + a → q + a ≠ p → (P q ↔ ¬ P (q + a)) →
        (P q ↔ P (q + b)) → (P (q + a) ↔ P (q + a + b)) → ∀ F : A → Set A,
        (∀ t t', (K S).Adj t t' → s(t, t') ≠ s(p, p + b) → s(t, t') ≠ s(p + a, p + a + b) →
          s(t, t') ≠ s(q, q + b) → s(t, t') ≠ s(q + a, q + a + b) → F t = F t') →
        F p = F (p + a) → F (p + b) = F (p + a + b) → F q = F (q + a) →
        F (q + b) = F (q + a + b) → ∀ t t', F t = F t' := by
    rcases dir_square st hS ta tb R p0 p1 p2 with ⟨d1, d2⟩ | ⟨d1, d2⟩
    · obtain ⟨P, c1, c2, c3, cl, join⟩ := R.exists_parts (X := Set A) d1 d2
        (by rw [Sym2.eq_swap (a := p + a + b)]; exact ppa)
      rw [Sym2.eq_swap (a := p + a + b)] at cl join
      refine ⟨P, c1, c2, c3, cl, fun q q0 q1 q2 n1 n2 n3 hq e1 e2 F fl f1 f2 f3 f4 => ?_⟩
      obtain ⟨m1, m2, m3, m4⟩ := two n1 n2 n3
      rcases dir_square st hS ta tb R q0 q1 q2 with ⟨d1, d2⟩ | ⟨d1, d2⟩
      · exact join _ _ _ _ d1 d2 m1 m2 (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])
          (by rw [← e2]; exact hq) F (by rwa [Sym2.eq_swap (a := q + a + b)]) f1 f2 f3 f4
      · exact join _ _ _ _ d1 d2 (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap]) m3 m4
          (by rw [← e1]; exact hq) F (by rwa [Sym2.eq_swap (a := q + b)]) f1 f2 f4 f3
    · obtain ⟨P, c1, c2, c3, cl, join⟩ := R.exists_parts (X := Set A) d1 d2
        (by rw [Sym2.eq_swap (a := p + b)]; exact ppa)
      rw [Sym2.eq_swap (a := p + b)] at cl join
      refine ⟨P, by tauto, c3, c2, cl, fun q q0 q1 q2 n1 n2 n3 hq e1 e2 F fl f1 f2 f3 f4 => ?_⟩
      obtain ⟨m1, m2, m3, m4⟩ := two n1 n2 n3
      rcases dir_square st hS ta tb R q0 q1 q2 with ⟨d1, d2⟩ | ⟨d1, d2⟩
      · exact join _ _ _ _ d1 d2 m1 m2 (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])
          (by rw [← e2]; exact hq) F (by rwa [Sym2.eq_swap (a := q + a + b)]) f2 f1 f3 f4
      · exact join _ _ _ _ d1 d2 (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap]) m3 m4
          (by rw [← e1]; exact hq) F (by rwa [Sym2.eq_swap (a := q + b)]) f2 f1 f4 f3
  have flat : ∀ x, (K S).Adj x (x + b) → x ≠ p → x ≠ p + a → (P x ↔ P (x + b)) :=
    fun x h n1 n2 => cl _ _ h (fun h => n1 (eb h)) fun h => n2 (eb h)
  refine ⟨P, c1, c2, c3, flat, fun x h => cl _ _ h eab eab,
    fun q q0 q1 q2 n1 n2 n3 hq => ?_⟩
  let G := K (insert p (insert q S))
  have cong : ∀ {x y : A}, G.Adj x y → {z | G.Reachable x z} = {z | G.Reachable y z} :=
    fun h => Set.ext fun z => ⟨fun h' => h.reachable.symm.trans h', fun h' => h.reachable.trans h'⟩
  have rung : ∀ {x : A}, x = p ∨ x = q → G.Adj x (x + a) ∧ G.Adj (x + b) (x + a + b) := by
    intro x hx
    have hx : x ∈ insert p (insert q S) := hx.imp id Or.inl
    refine ⟨adj_right st.symm (Or.inl hx), ?_⟩
    have := adj_right (S := insert p (insert q S)) st.symm (x := x + b)
      (Or.inr (by rwa [add_sub_cancel_right]))
    rwa [add_right_comm] at this
  have all := join q q0 q1 q2 n1 n2 n3 hq
    (flat _ (adj_left st.symm q0 q1) n1 n2)
    (flat _ (adj_left st.symm q2 (by rwa [add_sub_cancel_right])) n3
      fun h => n1 (add_right_cancel h))
    (fun t => {z | G.Reachable t z}) (fun t t' h h1 h2 h3 h4 => cong (keep h h1 h2 h3 h4))
    (cong (rung (Or.inl rfl)).1) (cong (rung (Or.inl rfl)).2) (cong (rung (Or.inr rfl)).1)
    (cong (rung (Or.inr rfl)).2)
  refine (connected_iff _).2 ⟨fun x y => ?_, ⟨0⟩⟩
  have : y ∈ {z | G.Reachable x z} := by rw [all x y]; exact Reachable.refl _
  exact this

end

end IndexTwo
