module

public import MusicConjectures.Paths.FibreLift
public import MusicConjectures.Paths.TwoOwnOpposites
public import KnownResultsPaperLib.Combinatorics.Graph.FourNeighbours

/-!
# Two steps equal to their own opposite, in a group of four times an odd number

The six neighbours are `±s`, `±r`, `a` and `b`, with `2 a = 0` and `2 b = 0`. They generate a
finite commutative group `A`. Let `K` be `0`, `a`, `b`, `a + b`.

**`isHamiltonDecomposableInto_of_odd`**: when `A` has `4 n` elements, with `n` odd and 7 or
more, the edges split into three Hamilton cycles.

The graph of the quotient by `K` has four neighbours, and splits into two Hamilton cycles by the
theorem of Bermond, Favaron and Maheo (`FourNeighbours.lean`). They lift to `A`. Switches along
the fibres then join their lifts and the cycles `0`, `a`, `a + b`, `b`. The method is our own.

`SquareBundleAll.lean` has the theorem for every size, by another way. It uses the lifts of this
file (`exists_wheels`) and `isHamiltonDecomposableInto_of_class`.
-/

@[expose] public section

namespace FibreSwitches

open SimpleGraph TurnBlocks TourDirection Wheel

universe v

variable {A : Type v} [AddCommGroup A] {a b : A} {n m : ℕ} {P P' : Equiv.Perm A}
  {f g : ℕ → Fin 4 → A} {h h' : Fin 4}

/-! ### Which switches -/

/-- The label that the run takes in a fibre, along `t`: there is one at most. -/
theorem exists_label (m i : ℕ) (τ : ℕ → Bool) (t : Bool) :
    ∃ u, ∀ q < m, (q = i ∨ q + 1 = i) → t = decide (q % 2 = 1) → τ q = u := by
  by_cases h1 : t = decide (i % 2 = 1)
  · refine ⟨τ i, fun q _ h2 h3 => ?_⟩
    rcases h2 with rfl | rfl
    · rfl
    · rw [parity_succ, h3] at h1
      cases h4 : decide (q % 2 = 1) <;> simp [h4] at h1
  · refine ⟨τ (i - 1), fun q _ h2 h3 => ?_⟩
    rcases h2 with rfl | rfl
    · exact absurd h3 h1
    · rfl

theorem spot_code : ∀ h' : Fin 4, h' ≠ 0 → ∃ T, h' ≠ turnBy T := by
  intro h' _
  by_cases h1 : h' = turnBy false
  · exact ⟨true, by rw [h1]; decide⟩
  · exact ⟨false, h1⟩

/-- The fibre of a place. -/
theorem near_or (W : Wheel a b n P f h) (z : A) :
    Near f m z ∨ ∃ i, m < i ∧ i < n ∧ ∃ k, z = f i k := by
  obtain ⟨i, hi, k, rfl⟩ := W.exists_at z
  rcases Nat.lt_or_ge m i with h1 | h1
  exacts [Or.inr ⟨i, h1, hi, k, rfl⟩, Or.inl ⟨i, h1, k, rfl⟩]

theorem fibre_eq (W : Wheel a b n P f h) {i j : ℕ} (hi : i < n) (hj : j < n) {k l : Fin 4}
    (e : f i k = f j l) : i = j ∧ k = l := by
  have := W.bij.1 (a₁ := (⟨i, hi⟩, k)) (a₂ := (⟨j, hj⟩, l)) e
  simpa using this

/-- The place where the second tour passes through a fibre. -/
theorem exists_pass (W : Wheel a b n P f h) (W' : Wheel a b n P' g h') (i : ℕ) :
    ∃ j < n, ∃ k, g j 0 = f i k := by
  obtain ⟨j, hj, k, e⟩ := W'.exists_at (f i 0)
  refine ⟨j, hj, k, ?_⟩
  have : g j 0 = g j k + spot a b k := by rw [← W'.add, plus_self]
  rw [this, ← e, ← W.add, plus_right_zero]

/-- One fibre of the second tour for each fibre of the first. -/
theorem pass_unique (W : Wheel a b n P f h) (W' : Wheel a b n P' g h') {i j j' : ℕ} (hj : j < n)
    (hj' : j' < n) {k k' : Fin 4} (e : g j 0 = f i k) (e' : g j' 0 = f i k') : j = j' := by
  have : g j 0 = g j' (plus k' k) := by
    rw [← plus_right_zero (plus k' k), W'.add, e', ← W.add, plus_diff, e]
  exact (fibre_eq W' hj hj' this).1

/-- The first tour does not close at 0, seen from the second: one switch is enough. -/
theorem exists_one (W : Wheel a b n P f h) (W' : Wheel a b n P' g h') (hn : 5 ≤ n) (h0 : h' ≠ 0) :
    ∃ τ D, Beside n (n - 2) f g h' τ D ∧ (!τ (n - 2 - 1)) = (label false h ^^ τ 0) ∧
      ∀ F : A → Bool, W'.Keeps D F → ∀ z z', F z = F z' := by
  obtain ⟨T, hT⟩ := spot_code h' h0
  let τ : ℕ → Bool := fun q => if q = 0 then false else !label false h
  obtain ⟨j, hj, k, e⟩ := exists_pass W W' (n - 1)
  obtain ⟨i, hi, l, e'⟩ := W.exists_at (g (j + 1) 0)
  obtain ⟨u, hu⟩ := exists_label (n - 2) i τ T
  have only : ∀ j' < n, ¬ Near f (n - 2) (g j' 0) → j' = j := by
    intro j' hj' h1
    obtain ⟨i', h2, h3, k', h4⟩ := (near_or W (g j' 0)).resolve_left h1
    obtain rfl : i' = n - 1 := by omega
    exact pass_unique W W' hj' hj h4 e
  have out : ¬ Near f (n - 2) (g j 0) := by
    rintro ⟨i', h2, k', h4⟩
    have := (fibre_eq W (by omega) (by omega) (e.symm.trans h4)).1
    omega
  refine ⟨τ, one j T (!(u ^^ label T l)), ⟨fun j' hj' h1 t x => ?_, fun j' hj' h1 => ?_,
    fun j' hj' t x h1 i' hi' k' h2 q hq h3 h4 => ?_, fun j₁ _ j₂ _ t x h1 h2 => ?_,
    fun j₁ _ j₂ _ t x h1 h2 => ?_⟩, ?_, fun F K => K.one_switch hj h0 hT⟩
  · simp only [one, decide_eq_false_iff_not, not_and]
    rintro rfl
    exact absurd h1 out
  · obtain rfl := only j' hj' h1
    exact ⟨T, !(u ^^ label T l), fun t x => by simp only [one, decide_eq_true_eq, true_and]⟩
  · simp only [one, decide_eq_true_eq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := fibre_eq W (by omega) hi (h2.symm.trans e')
    rw [hu q hq h3 h4]
    cases u <;> cases label t k' <;> simp
  · simp only [one, decide_eq_true_eq] at h1 h2
    rw [h1.1, h2.1]
  · simp only [one, decide_eq_true_eq] at h1 h2
    rw [h1.1, h2.1]
  · have : n - 2 - 1 ≠ 0 := by omega
    simp [τ, this]

/-- Two fibres whose switch along `b` in the run is the same. -/
def Pair (i j : ℕ) : Prop := ∃ q, q % 2 = 1 ∧ (q = i ∨ q + 1 = i) ∧ (q = j ∨ q + 1 = j)

/-- The second tour closes at 0: three switches. -/
theorem exists_three (W : Wheel a b n P f h) (W' : Wheel a b n P' g h') (hn : 6 ≤ n) (h0 : h' = 0) :
    ∃ τ D, Beside n (n - 4) f g h' τ D ∧
      (n % 2 = 1 → (!τ (n - 4 - 1)) = (label false h ^^ τ 0)) ∧
      ∀ F : A → Bool, W'.Keeps D F → ∀ z z', F z = F z' := by
  -- the three fibres outside the run, and where their switches lead
  have three_ : ∃ j₁ < n, ∃ j₂ < n, ∃ j₃ < n, (j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃) ∧
      (∀ j < n, ¬ Near f (n - 4) (g j 0) ↔ j = j₁ ∨ j = j₂ ∨ j = j₃) := by
    obtain ⟨j₁, h1, k₁, e₁⟩ := exists_pass W W' (n - 3)
    obtain ⟨j₂, h2, k₂, e₂⟩ := exists_pass W W' (n - 2)
    obtain ⟨j₃, h3, k₃, e₃⟩ := exists_pass W W' (n - 1)
    refine ⟨j₁, h1, j₂, h2, j₃, h3, ⟨?_, ?_, ?_⟩, fun j hj => ⟨fun h4 => ?_, ?_⟩⟩
    · rintro rfl
      have := (fibre_eq W (by omega) (by omega) (e₁.symm.trans e₂)).1
      omega
    · rintro rfl
      have := (fibre_eq W (by omega) (by omega) (e₁.symm.trans e₃)).1
      omega
    · rintro rfl
      have := (fibre_eq W (by omega) (by omega) (e₂.symm.trans e₃)).1
      omega
    · obtain ⟨i, h5, h6, k, h7⟩ := (near_or W (g j 0)).resolve_left h4
      obtain rfl | rfl | rfl : i = n - 3 ∨ i = n - 2 ∨ i = n - 1 := by omega
      exacts [Or.inl (pass_unique W W' hj h1 h7 e₁), Or.inr (Or.inl (pass_unique W W' hj h2 h7 e₂)),
        Or.inr (Or.inr (pass_unique W W' hj h3 h7 e₃))]
    · rintro (rfl | rfl | rfl) ⟨i', h5, k', h7⟩
      · have := (fibre_eq W (by omega) (by omega) (e₁.symm.trans h7)).1
        omega
      · have := (fibre_eq W (by omega) (by omega) (e₂.symm.trans h7)).1
        omega
      · have := (fibre_eq W (by omega) (by omega) (e₃.symm.trans h7)).1
        omega
  choose! i hi l e using fun j (_ : j < n) => W.exists_at (g (j + 1) 0)
  have inj : ∀ j < n, ∀ j' < n, i j = i j' → j = j' := by
    intro j hj j' hj' h1
    have e1 := e j hj
    have e2 := e j' hj'
    rw [h1] at e1
    have key : g (j + 1) 0 = g (j' + 1) (plus (l j') (l j)) := by
      rw [← plus_right_zero (plus (l j') (l j)), W'.add, e2, ← W.add, plus_diff, e1]
    rw [← W'.step, ← W'.step] at key
    exact (fibre_eq W' hj hj' (P'.injective key)).1
  -- two of the three do not share a switch along `b`
  obtain ⟨j₁, h1, j₂, h2, j₃, h3, ⟨d12, d13, d23⟩, only, free⟩ : ∃ j₁ < n, ∃ j₂ < n, ∃ j₃ < n,
      (j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃) ∧
      (∀ j < n, ¬ Near f (n - 4) (g j 0) ↔ j = j₁ ∨ j = j₂ ∨ j = j₃) ∧ ¬ Pair (i j₁) (i j₂) := by
    obtain ⟨j₁, h1, j₂, h2, j₃, h3, ⟨d12, d13, d23⟩, only⟩ := three_
    by_cases p : Pair (i j₁) (i j₂)
    · refine ⟨j₁, h1, j₃, h3, j₂, h2, ⟨d13, d12, d23.symm⟩, fun j hj => ?_, fun p' => ?_⟩
      · rw [only j hj]
        tauto
      · obtain ⟨q, o, q1, q2⟩ := p
        obtain ⟨q', o', q1', q2'⟩ := p'
        have n1 : i j₁ ≠ i j₂ := fun h4 => d12 (inj _ h1 _ h2 h4)
        have n2 : i j₁ ≠ i j₃ := fun h4 => d13 (inj _ h1 _ h3 h4)
        have n3 : i j₂ ≠ i j₃ := fun h4 => d23 (inj _ h2 _ h3 h4)
        omega
    · exact ⟨j₁, h1, j₂, h2, j₃, h3, ⟨d12, d13, d23⟩, only, p⟩
  let τ : ℕ → Bool := fun q =>
    if q % 2 = 1 then
      (if q = i j₁ ∨ q + 1 = i j₁ then !(label true (l j₁) ^^ false)
        else !(label true (l j₂) ^^ true))
    else if q = 0 then false else !label false h
  obtain ⟨u, hu⟩ := exists_label (n - 4) (i j₃) τ false
  have D_ : ∀ {j t x}, three j₁ j₂ j₃ false (!(u ^^ label false (l j₃))) j t x = true →
      (j = j₁ ∧ t = true ∧ x = false) ∨ (j = j₂ ∧ t = true ∧ x = true) ∨
        (j = j₃ ∧ t = false ∧ x = !(u ^^ label false (l j₃))) := by
    intro j t x h4
    simpa only [three, decide_eq_true_eq, Bool.not_false] using h4
  refine ⟨τ, three j₁ j₂ j₃ false (!(u ^^ label false (l j₃))),
    ⟨fun j hj h4 t x => ?_, fun j hj h4 => ?_, fun j hj t x h4 i' hi' k' h5 q hq h6 h7 => ?_,
      fun j hj j' hj' t x h4 h5 => ?_, fun j hj j' hj' t x h4 h5 => ?_⟩, ?_,
    fun F K => K.three_switches h0 h1 h2 h3⟩
  · by_contra h5
    rw [Bool.not_eq_false] at h5
    refine (only j hj).2 ?_ h4
    rcases D_ h5 with h6 | h6 | h6
    exacts [Or.inl h6.1, Or.inr (Or.inl h6.1), Or.inr (Or.inr h6.1)]
  · have d21 := d12.symm
    have d31 := d13.symm
    have d32 := d23.symm
    rcases (only j hj).1 h4 with rfl | rfl | rfl
    · exact ⟨true, false, fun t x => by simp only [three, decide_eq_true_eq]; tauto⟩
    · exact ⟨true, true, fun t x => by simp only [three, decide_eq_true_eq]; tauto⟩
    · exact ⟨false, !(u ^^ label false (l j)), fun t x => by
        simp only [three, decide_eq_true_eq]; tauto⟩
  · obtain ⟨rfl, rfl⟩ := fibre_eq W (by omega) (hi j hj) (h5.symm.trans (e j hj))
    rcases D_ h4 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have o : q % 2 = 1 := by simpa using h7
      simp only [τ, o, h6, ite_true]
      exact fun h8 => by simp at h8
    · have o : q % 2 = 1 := by simpa using h7
      have h8 : ¬ (q = i j₁ ∨ q + 1 = i j₁) := fun h8 => free ⟨q, o, h8, h6⟩
      simp only [τ, o, h8, ite_true, ite_false]
      exact fun h9 => by simp at h9
    · rw [hu q hq h6 h7]
      cases u <;> cases label false (l j) <;> simp
  · rcases D_ h4 with h6 | h6 | h6 <;> rcases D_ h5 with h7 | h7 | h7 <;>
      first
        | exact h6.1.trans h7.1.symm
        | exact absurd (h6.2.1.symm.trans h7.2.1) (by decide)
        | exact absurd (h6.2.2.symm.trans h7.2.2) (by decide)
  · have e0 : label t h' = false := by rw [h0]; cases t <;> rfl
    rw [e0, Bool.false_xor] at h5
    rcases D_ h4 with h6 | h6 | h6 <;> rcases D_ h5 with h7 | h7 | h7 <;>
      first
        | exact h6.1.trans h7.1.symm
        | exact absurd (h6.2.1.symm.trans h7.2.1) (by decide)
        | exact absurd (h6.2.2.symm.trans h7.2.2) (by decide)
  · intro odd
    have h4 : ¬ (n - 4 - 1) % 2 = 1 := by omega
    have h5 : n - 4 - 1 ≠ 0 := by omega
    simp only [τ, h4, h5, ite_false]
    simp

/-! ### The theorem -/

/-- The part `0`, `a`, `b`, `a + b`. -/
def fibreGroup (ha : a + a = 0) (hb : b + b = 0) : AddSubgroup A where
  carrier := Set.range (spot a b)
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by
    rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
    exact ⟨plus l k, spot_plus ha hb k l⟩
  neg_mem' := by
    rintro _ ⟨k, rfl⟩
    refine ⟨k, (neg_eq_of_add_eq_zero_left ?_).symm⟩
    rw [← spot_plus ha hb, plus_self]
    rfl

theorem fibre_fibreGroup (ha : a + a = 0) (hb : b + b = 0) (a0 : a ≠ 0) (b0 : b ≠ 0) (ab : a ≠ b) :
    Fibre (fibreGroup ha hb) a b := by
  have ab0 : a + b ≠ 0 := fun h => ab (by
    rw [← neg_eq_of_add_eq_zero_left hb]; exact eq_neg_of_add_eq_zero_left h)
  have zero : ∀ p, spot a b p = 0 → p = 0 := by
    intro p h
    fin_cases p
    exacts [rfl, absurd h a0, absurd h b0, absurd h ab0]
  refine ⟨ha, hb, fun p q h => eq_of_plus p q (zero _ ?_), fun z => ?_⟩
  · rw [spot_plus ha hb, h, ← spot_plus ha hb, plus_self]
    rfl
  · exact ⟨fun ⟨v, hv⟩ => ⟨v, hv.symm⟩, fun ⟨v, hv⟩ => ⟨v, hv.symm⟩⟩

/-- The edges of six neighbours. -/
theorem adj_iff {s r : A} (ha : a + a = 0) (hb : b + b = 0) (six : Apart ![s, r] a b) (x y : A) :
    (circulantGraph {s, r, a, b}).Adj x y ↔
      (∃ t ∈ ({s, -s, r, -r} : Set A), y = x + t) ∨ y = x + a ∨ y = x + b := by
  have na : -a = a := neg_eq_of_add_eq_zero_left ha
  have nb : -b = b := neg_eq_of_add_eq_zero_left hb
  have h0 : (0 : A) ∉ ({s, r, a, b} : Set A) := by
    rintro (h | h | h | h)
    exacts [six.zero 0 h.symm, six.zero 1 h.symm, six.a0 h.symm, six.b0 h.symm]
  have n1 : ∀ z : A, x - y = z ↔ y = x + -z := fun z => by
    rw [sub_eq_iff_eq_add, ← sub_eq_add_neg, eq_sub_iff_add_eq, add_comm, eq_comm]
  have n2 : ∀ z : A, y - x = z ↔ y = x + z := fun z => by rw [sub_eq_iff_eq_add, add_comm]
  rw [ColourSwitch.circulantGraph_adj' h0]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, n1, n2, na, nb, or_and_right, exists_or,
    exists_eq_left]
  tauto

/-- Different steps have different classes. -/
theorem class_inj {K : AddSubgroup A} {s r : A} (st : ColourSwitch.Steps (s : A ⧸ K) (r : A ⧸ K)) :
    ∀ t ∈ ({s, -s, r, -r} : Set A), ∀ t' ∈ ({s, -s, r, -r} : Set A),
      (t : A ⧸ K) = t' → t = t' := by
  have e1 : (s : A ⧸ K) ≠ -(s : A ⧸ K) := fun h => st.left (eq_neg_iff_add_eq_zero.1 h)
  have e2 : (r : A ⧸ K) ≠ -(r : A ⧸ K) := fun h => st.right (eq_neg_iff_add_eq_zero.1 h)
  have e3 : (s : A ⧸ K) ≠ -(r : A ⧸ K) := fun h => st.ne_neg (eq_neg_iff_add_eq_zero.1 h)
  have e4 : (r : A ⧸ K) ≠ -(s : A ⧸ K) := fun h => e3 (by rw [h, neg_neg])
  rintro t (rfl | rfl | rfl | rfl) t' (rfl | rfl | rfl | rfl) h <;>
    first
      | rfl
      | exact absurd h st.ne
      | exact absurd h.symm st.ne
      | exact absurd h e1
      | exact absurd h.symm e1
      | exact absurd h e2
      | exact absurd h.symm e2
      | exact absurd h e3
      | exact absurd h.symm e3
      | exact absurd h e4
      | exact absurd h.symm e4
      | exact absurd (neg_injective h) st.ne
      | exact absurd (neg_injective h).symm st.ne

/-- The edges of the quotient. -/
theorem four_adj {K : AddSubgroup A} {s r : A} (st : ColourSwitch.Steps (s : A ⧸ K) (r : A ⧸ K))
    (x y : A ⧸ K) : (circulantGraph {(s : A ⧸ K), (r : A ⧸ K)}).Adj x y ↔
      ∃ t ∈ ({s, -s, r, -r} : Set A), y = x + (t : A ⧸ K) := by
  have h0 : (0 : A ⧸ K) ∉ ({(s : A ⧸ K), (r : A ⧸ K)} : Set (A ⧸ K)) := by
    rintro (h | h)
    · exact st.left (by rw [← h, add_zero])
    · exact st.right (by rw [← Set.mem_singleton_iff.1 h, add_zero])
  have n1 : ∀ z : A ⧸ K, x - y = z ↔ y = x + -z := fun z => by
    rw [sub_eq_iff_eq_add, ← sub_eq_add_neg, eq_sub_iff_add_eq, add_comm, eq_comm]
  have n2 : ∀ z : A ⧸ K, y - x = z ↔ y = x + z := fun z => by rw [sub_eq_iff_eq_add, add_comm]
  rw [ColourSwitch.circulantGraph_adj' h0]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, n1, n2, or_and_right, exists_or,
    exists_eq_left, QuotientAddGroup.mk_neg]
  tauto

/-- The moves of the two lifted tours and round the fibres are the edges. -/
theorem moves_adj {K : AddSubgroup A} {s r : A} {Q : Equiv.Perm A} {G₀ G₁ : SimpleGraph (A ⧸ K)}
    (ha : a + a = 0) (hb : b + b = 0) (six : Apart ![s, r] a b)
    (neg : ∀ t ∈ ({s, -s, r, -r} : Set A), -t ∈ ({s, -s, r, -r} : Set A))
    (cover : ∀ x : A, ∀ t ∈ ({s, -s, r, -r} : Set A), G₀.Adj (x : A ⧸ K) ((x + t : A) : A ⧸ K) ∨
      G₁.Adj (x : A ⧸ K) ((x + t : A) : A ⧸ K))
    (out : ∀ z, ∃ t ∈ ({s, -s, r, -r} : Set A), P z = z + t)
    (out' : ∀ z, ∃ t ∈ ({s, -s, r, -r} : Set A), P' z = z + t)
    (all : ∀ z : A, ∀ t ∈ ({s, -s, r, -r} : Set A), G₀.Adj (z : A ⧸ K) ((z + t : A) : A ⧸ K) →
      z + t = P z ∨ z + t = P.symm z)
    (all' : ∀ z : A, ∀ t ∈ ({s, -s, r, -r} : Set A), G₁.Adj (z : A ⧸ K) ((z + t : A) : A ⧸ K) →
      z + t = P' z ∨ z + t = P'.symm z)
    (turn : ∀ y, (Q y = y + a ∧ Q.symm y = y + b) ∨ (Q y = y + b ∧ Q.symm y = y + a)) (x y : A) :
    (circulantGraph {s, r, a, b}).Adj x y ↔ ∃ m, y = move ![P, P', Q] x m := by
  rw [adj_iff ha hb six]
  constructor
  · rintro (⟨t, ht, rfl⟩ | h4 | h4)
    · rcases cover x t ht with h5 | h5
      · rcases all x t ht h5 with h6 | h6
        exacts [⟨(0, true), h6⟩, ⟨(0, false), h6⟩]
      · rcases all' x t ht h5 with h6 | h6
        exacts [⟨(1, true), h6⟩, ⟨(1, false), h6⟩]
    · rcases turn x with ⟨h5, h6⟩ | ⟨h5, h6⟩
      exacts [⟨(2, true), h4.trans h5.symm⟩, ⟨(2, false), h4.trans h6.symm⟩]
    · rcases turn x with ⟨h5, h6⟩ | ⟨h5, h6⟩
      exacts [⟨(2, false), h4.trans h6.symm⟩, ⟨(2, true), h4.trans h5.symm⟩]
  · have bwd : ∀ {R : Equiv.Perm A}, (∀ z, ∃ t ∈ ({s, -s, r, -r} : Set A), R z = z + t) →
        ∃ t ∈ ({s, -s, r, -r} : Set A), R.symm x = x + t := by
      intro R hR
      obtain ⟨t, ht, h4⟩ := hR (R.symm x)
      refine ⟨-t, neg t ht, ?_⟩
      rw [Equiv.apply_symm_apply] at h4
      rw [← sub_eq_add_neg, eq_sub_iff_add_eq, ← h4]
    rintro ⟨⟨i, d⟩, rfl⟩
    fin_cases i <;> cases d
    · exact Or.inl (bwd out)
    · exact Or.inl (out x)
    · exact Or.inl (bwd out')
    · exact Or.inl (out' x)
    · rcases turn x with ⟨-, h5⟩ | ⟨-, h5⟩
      exacts [Or.inr (Or.inr h5), Or.inr (Or.inl h5)]
    · rcases turn x with ⟨h5, -⟩ | ⟨h5, -⟩
      exacts [Or.inr (Or.inl h5), Or.inr (Or.inr h5)]

/-- These moves are all different. -/
theorem moves_inj {K : AddSubgroup A} {Q : Equiv.Perm A} {G₀ G₁ : SimpleGraph (A ⧸ K)}
    (hK : Fibre K a b) (ab : a ≠ b)
    (edge : ∀ z : A, G₀.Adj (z : A ⧸ K) (P z : A)) (edge' : ∀ z : A, G₁.Adj (z : A ⧸ K) (P' z : A))
    (back : ∀ z, P (P z) ≠ z) (back' : ∀ z, P' (P' z) ≠ z)
    (dis : ∀ x y, G₀.Adj x y → G₁.Adj x y → False)
    (turn : ∀ y, (Q y = y + a ∧ Q.symm y = y + b) ∨ (Q y = y + b ∧ Q.symm y = y + a)) (x : A) :
    Function.Injective (move ![P, P', Q] x) := by
  have mk0 : ∀ v, ((spot a b v : A) : A ⧸ K) = 0 := fun v =>
    (QuotientAddGroup.eq_zero_iff _).2 ((hK.mem _).2 ⟨v, rfl⟩)
  have p2 : G₀.Adj (x : A ⧸ K) (P.symm x : A) := by
    have := (edge (P.symm x)).symm
    rwa [Equiv.apply_symm_apply] at this
  have q2 : G₁.Adj (x : A ⧸ K) (P'.symm x : A) := by
    have := (edge' (P'.symm x)).symm
    rwa [Equiv.apply_symm_apply] at this
  have ka : ((x + a : A) : A ⧸ K) = x := by
    rw [QuotientAddGroup.mk_add]; exact (congrArg _ (mk0 1)).trans (add_zero _)
  have kb : ((x + b : A) : A ⧸ K) = x := by
    rw [QuotientAddGroup.mk_add]; exact (congrArg _ (mk0 2)).trans (add_zero _)
  have t1 : ((Q x : A) : A ⧸ K) = x ∧ ((Q.symm x : A) : A ⧸ K) = x ∧ Q x ≠ Q.symm x := by
    rcases turn x with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rw [h5, h6]
    exacts [⟨ka, kb, fun e => ab (add_left_cancel e)⟩,
      ⟨kb, ka, fun e => ab (add_left_cancel e).symm⟩]
  have pp : P x ≠ P.symm x := fun e => back x (by rw [e, Equiv.apply_symm_apply])
  have qq : P' x ≠ P'.symm x := fun e => back' x (by rw [e, Equiv.apply_symm_apply])
  have ad : ∀ {G : SimpleGraph (A ⧸ K)} {y z : A}, G.Adj (x : A ⧸ K) y → (z : A ⧸ K) = x →
      y ≠ z := by
    rintro G y z h5 h6 rfl
    rw [h6] at h5
    exact G.loopless.irrefl _ h5
  have cr : ∀ {y z : A}, G₀.Adj (x : A ⧸ K) y → G₁.Adj (x : A ⧸ K) z → y ≠ z := by
    rintro y z h5 h6 rfl
    exact dis _ _ h5 h6
  have p1 := edge x
  have q1 := edge' x
  rintro ⟨i, d⟩ ⟨j, d'⟩ e
  fin_cases i <;> fin_cases j <;> cases d <;> cases d' <;>
    first
      | rfl
      | exact absurd e pp
      | exact absurd e.symm pp
      | exact absurd e qq
      | exact absurd e.symm qq
      | exact absurd e t1.2.2
      | exact absurd e.symm t1.2.2
      | exact absurd e (cr p1 q1)
      | exact absurd e (cr p1 q2)
      | exact absurd e (cr p2 q1)
      | exact absurd e (cr p2 q2)
      | exact absurd e.symm (cr p1 q1)
      | exact absurd e.symm (cr p1 q2)
      | exact absurd e.symm (cr p2 q1)
      | exact absurd e.symm (cr p2 q2)
      | exact absurd e (ad p1 t1.1)
      | exact absurd e (ad p1 t1.2.1)
      | exact absurd e (ad p2 t1.1)
      | exact absurd e (ad p2 t1.2.1)
      | exact absurd e (ad q1 t1.1)
      | exact absurd e (ad q1 t1.2.1)
      | exact absurd e (ad q2 t1.1)
      | exact absurd e (ad q2 t1.2.1)
      | exact absurd e.symm (ad p1 t1.1)
      | exact absurd e.symm (ad p1 t1.2.1)
      | exact absurd e.symm (ad p2 t1.1)
      | exact absurd e.symm (ad p2 t1.2.1)
      | exact absurd e.symm (ad q1 t1.1)
      | exact absurd e.symm (ad q1 t1.2.1)
      | exact absurd e.symm (ad q2 t1.1)
      | exact absurd e.symm (ad q2 t1.2.1)

/-- The step `r` turned round. -/
theorem _root_.TurnBlocks.Apart.neg_right {s r : A} (six : Apart ![s, r] a b) :
    Apart ![s, -r] a b := by
  have far : ∀ {m m' : Fin 2 × Bool}, m ≠ m' → (bif m.2 then ![s, r] m.1 else -![s, r] m.1) ≠
      bif m'.2 then ![s, r] m'.1 else -![s, r] m'.1 := fun h e => h (six.steps e)
  have ss : s ≠ -s := far (m := (0, true)) (m' := (0, false)) (by decide)
  have rr : r ≠ -r := far (m := (1, true)) (m' := (1, false)) (by decide)
  have sr : s ≠ r := far (m := (0, true)) (m' := (1, true)) (by decide)
  have sr' : s ≠ -r := far (m := (0, true)) (m' := (1, false)) (by decide)
  have rs' : -s ≠ r := far (m := (0, false)) (m' := (1, true)) (by decide)
  have rs : -s ≠ -r := far (m := (0, false)) (m' := (1, false)) (by decide)
  have ⟨ra, ra'⟩ : r ≠ a ∧ -r ≠ a := six.left 1
  have ⟨rb, rb'⟩ : r ≠ b ∧ -r ≠ b := six.right 1
  refine ⟨?_, ?_, ?_, ?_, six.a0, six.b0, six.ne⟩
  · rintro ⟨i, d⟩ ⟨j, d'⟩ h
    fin_cases i <;> fin_cases j <;> cases d <;> cases d' <;> simp at h ⊢ <;> tauto
  all_goals intro i; fin_cases i
  exacts [six.zero 0, neg_ne_zero.2 (six.zero 1), six.left 0,
    ⟨ra', by simpa using ra⟩, six.right 0, ⟨rb', by simpa using rb⟩]

theorem graph_neg {s r : A} (ha : a + a = 0) (hb : b + b = 0) (six : Apart ![s, r] a b) :
    circulantGraph {s, r, a, b} = circulantGraph {s, -r, a, b} := by
  ext x y
  rw [adj_iff ha hb six, adj_iff ha hb six.neg_right]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, neg_neg, or_and_right, exists_or,
    exists_eq_left]
  tauto

/-- **One class.** When `s` and `r`, or `s` and `-r`, have the same class modulo `K`, a theorem of
`TwoOwnOpposites.lean` applies. -/
theorem isHamiltonDecomposableInto_of_class [Finite A] {s r : A} (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart ![s, r] a b) (gen : AddSubgroup.closure {s, r, a, b} = ⊤)
    (card : 12 ≤ Nat.card A) (c : (s : A ⧸ fibreGroup ha hb) = r ∨
      (s : A ⧸ fibreGroup ha hb) + r = 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 := by
  let K := fibreGroup ha hb
  have hK : Fibre K a b := fibre_fibreGroup ha hb six.a0 six.b0 six.ne
  -- the six neighbours
  have far : ∀ {m m' : Fin 2 × Bool}, m ≠ m' → (bif m.2 then ![s, r] m.1 else -![s, r] m.1) ≠
      bif m'.2 then ![s, r] m'.1 else -![s, r] m'.1 := fun h e => h (six.steps e)
  have ss : s ≠ -s := far (m := (0, true)) (m' := (0, false)) (by decide)
  have rr : r ≠ -r := far (m := (1, true)) (m' := (1, false)) (by decide)
  have sr : s ≠ r := far (m := (0, true)) (m' := (1, true)) (by decide)
  have sr' : s ≠ -r := far (m := (0, true)) (m' := (1, false)) (by decide)
  have rs' : -s ≠ r := far (m := (0, false)) (m' := (1, true)) (by decide)
  have rs : -s ≠ -r := far (m := (0, false)) (m' := (1, false)) (by decide)
  have ⟨sa, sa'⟩ : s ≠ a ∧ -s ≠ a := six.left 0
  have ⟨sb, sb'⟩ : s ≠ b ∧ -s ≠ b := six.right 0
  have ⟨ra, ra'⟩ : r ≠ a ∧ -r ≠ a := six.left 1
  have ⟨rb, rb'⟩ : r ≠ b ∧ -r ≠ b := six.right 1
  have ab := six.ne
  -- one class: a theorem of `TwoOwnOpposites.lean`
  have differ : ∀ {v}, v ≠ 0 → ∀ {r'}, r' = s + spot a b v →
      r' = s + a ∨ r' = s + b ∨ r' = s + (a + b) := by
    intro v hv r' h
    fin_cases v
    exacts [absurd rfl hv, Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]
  have in_ : ∀ {x y : A}, (x : A ⧸ K) = y → ∃ v, y = x + spot a b v := fun {x y} h => by
    obtain ⟨v, hv⟩ := (hK.mem _).1 (QuotientAddGroup.eq.1 h)
    exact ⟨v, by rw [← hv, add_neg_cancel_left]⟩
  rcases c with c1 | c2
  · obtain ⟨v, hv⟩ := in_ c1
    refine isHamiltonDecomposableInto_of_differ ha hb six.a0 six.b0 ?_ (differ ?_ hv) gen card
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      simp only [not_false_eq_true, List.nodup_nil, and_true]
      tauto
    · rintro rfl
      exact sr (hv.trans (add_zero s)).symm
  · obtain ⟨v, hv⟩ := in_ (x := s) (y := -r) (eq_neg_of_add_eq_zero_left c2)
    have e : ∀ y ∈ ({s, r, a, b} : Set A), y ∈ AddSubgroup.closure {s, -r, a, b} := by
      have m : ∀ y ∈ ({s, -r, a, b} : Set A), y ∈ AddSubgroup.closure {s, -r, a, b} := fun y hy =>
        AddSubgroup.subset_closure hy
      rintro y (rfl | rfl | rfl | rfl)
      exacts [m _ (by simp), by simpa using neg_mem (m (-y) (by simp)), m _ (by simp),
        m _ (by simp)]
    have gen' : AddSubgroup.closure {s, -r, a, b} = ⊤ := by
      rw [← top_le_iff, ← gen, AddSubgroup.closure_le]
      exact e
    have six' := six.neg_right
    have eG := graph_neg ha hb six
    rw [eG]
    refine isHamiltonDecomposableInto_of_differ ha hb six.a0 six.b0 ?_ (differ ?_ hv) gen'
      card
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, neg_neg]
      simp only [not_false_eq_true, List.nodup_nil, and_true]
      have := rr.symm
      tauto
    · rintro rfl
      exact sr' (hv.trans (add_zero s)).symm

/-- The classes of `s` and `r` generate the quotient. -/
theorem closure_class {K : AddSubgroup A} {s r : A} (hK : Fibre K a b)
    (gen : AddSubgroup.closure {s, r, a, b} = ⊤) :
    AddSubgroup.closure {(s : A ⧸ K), (r : A ⧸ K)} = ⊤ := by
  have mk0 : ∀ v, ((spot a b v : A) : A ⧸ K) = 0 := fun v =>
    (QuotientAddGroup.eq_zero_iff _).2 ((hK.mem _).2 ⟨v, rfl⟩)
  rw [← top_le_iff]
  intro z _
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective z
  have hz : z ∈ AddSubgroup.closure {s, r, a, b} := gen ▸ AddSubgroup.mem_top z
  induction hz using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl
    · exact AddSubgroup.subset_closure (by simp)
    · exact AddSubgroup.subset_closure (by simp)
    · exact (mk0 1).symm ▸ zero_mem _
    · exact (mk0 2).symm ▸ zero_mem _
  | zero => exact zero_mem _
  | add x y _ _ h1 h2 => exact add_mem (h1 trivial) (h2 trivial)
  | neg x _ h1 => exact neg_mem (h1 trivial)

/-- `K` has four elements. -/
theorem card_fibreGroup {K : AddSubgroup A} (hK : Fibre K a b) : Nat.card K = 4 := by
  have h1 : (K : Set A) = Set.range (spot a b) := Set.ext fun z =>
    (hK.mem z).trans ⟨fun ⟨v, hv⟩ => ⟨v, hv.symm⟩, fun ⟨v, hv⟩ => ⟨v, hv.symm⟩⟩
  change Nat.card (K : Set A) = 4
  rw [h1, Nat.card_congr (Equiv.ofInjective _ hK.inj).symm, Nat.card_fin]

/-- The quotient has a quarter of the elements. -/
theorem card_quotient [Finite A] {K : AddSubgroup A} (hK : Fibre K a b)
    (card : Nat.card A = 4 * n) : Nat.card (A ⧸ K) = n := by
  have := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K
  rw [card_fibreGroup hK, card] at this
  omega

/-- **Two Hamilton cycles of the quotient, lifted.** `C₁` and `C₂` share out the edges of the
quotient, and the moves of their lifts with those round the fibres are the six neighbours. -/
theorem exists_wheels_of_split [Finite A] {K : AddSubgroup A} {s r : A} (hK : Fibre K a b)
    (six : Apart ![s, r] a b) (st : ColourSwitch.Steps (s : A ⧸ K) (r : A ⧸ K))
    (card : Nat.card A = 4 * n) (hn : 3 ≤ n) {C₁ C₂ : SimpleGraph (A ⧸ K)}
    (e' : C₁ ⊔ C₂ = circulantGraph {(s : A ⧸ K), (r : A ⧸ K)}) (dis' : Disjoint C₁ C₂)
    (two₁ : ∀ x, (C₁.neighborSet x).encard = 2) (two₂ : ∀ x, (C₂.neighborSet x).encard = 2)
    (con₁ : C₁.Connected) (con₂ : C₂.Connected) :
    ∃ (P P' Q : Equiv.Perm A) (f g : ℕ → Fin 4 → A) (h h' : Fin 4),
      Wheel a b n P f h ∧ Wheel a b n P' g h' ∧
      (∀ y, (Q y = y + a ∧ Q.symm y = y + b) ∨ (Q y = y + b ∧ Q.symm y = y + a)) ∧
      (∀ x y, (circulantGraph {s, r, a, b}).Adj x y ↔ ∃ m, y = move ![P, P', Q] x m) ∧
      (∀ x, Function.Injective (move ![P, P', Q] x)) ∧
      (∀ z, ∃ t ∈ ({s, -s, r, -r} : Set A), P' z = z + t) ∧
      (∀ z : A, ∀ t ∈ ({s, -s, r, -r} : Set A),
        C₁.Adj (z : A ⧸ K) ((z + t : A) : A ⧸ K) → z + t = P z ∨ z + t = P.symm z) ∧
      ∀ z : A, ∀ t ∈ ({s, -s, r, -r} : Set A),
        C₂.Adj (z : A ⧸ K) ((z + t : A) : A ⧸ K) → z + t = P' z ∨ z + t = P'.symm z := by
  classical
  have ha := hK.ha
  have hb := hK.hb
  have ab := six.ne
  have cB := card_quotient hK card
  let H : Fin 2 → SimpleGraph (A ⧸ K) := ![C₁, C₂]
  have key : ∀ {L}, L ≤ circulantGraph {(s : A ⧸ K), (r : A ⧸ K)} →
      (∀ x, (L.neighborSet x).encard = 2) → L.Connected →
        PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph
          (circulantGraph {(s : A ⧸ K), (r : A ⧸ K)}) L := fun h1 h2 h3 =>
    PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
      ⟨inferInstance, inferInstance, ⟨h1, h2⟩, h3⟩
  have h1 : ∀ i, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph
      (circulantGraph {(s : A ⧸ K), (r : A ⧸ K)}) (H i) := Fin.forall_fin_two.2
    ⟨key (e' ▸ le_sup_left) two₁ con₁, key (e' ▸ le_sup_right) two₂ con₂⟩
  let S : Set A := {s, -s, r, -r}
  have neg : ∀ t ∈ S, -t ∈ S := by
    rintro t (rfl | rfl | rfl | rfl) <;> simp [S]
  have one_ : ∀ t ∈ S, ∀ t' ∈ S, (t : A ⧸ K) = t' → t = t' := class_inj st
  have base := four_adj st
  have run_ : ∀ i, ∃ c, IsRun (H i) c n := by
    intro i
    obtain ⟨c, N, R⟩ := exists_isRun (h1 i)
    have h4 : n ≤ N := by
      have sur : Function.Surjective fun j : Fin N => c (j + 1) := fun t => by
        obtain ⟨j, h5, h6, h7⟩ := R.surj t
        exact ⟨⟨j - 1, by omega⟩, by simpa [show j - 1 + 1 = j by omega] using h7⟩
      have := Nat.card_le_card_of_surjective _ sur
      rwa [cB, Nat.card_fin] at this
    obtain ⟨P, f, h, W, -⟩ := exists_wheel hK one_ R (by omega)
      (fun x y hxy => (base x y).1 ((PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff.1
        (h1 i)).1 hxy)) neg
    have := Nat.card_congr (Equiv.ofBijective _ W.bij)
    rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, card] at this
    obtain rfl : N = n := by omega
    exact ⟨c, R⟩
  choose c R using run_
  have lift_ := fun i => exists_wheel hK one_ (R i) (by omega)
    (fun x y hxy => (base x y).1 ((PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff.1
      (h1 i)).1 hxy)) neg
  obtain ⟨P, f, h, W, add, out, edge, back, all⟩ := lift_ 0
  obtain ⟨P', g, h', W', add', out', edge', back', all'⟩ := lift_ 1
  obtain ⟨Q, -, turn⟩ := exists_round ha hb W.bij fun i p => by
    change f i p = f i 0 + spot a b p
    rw [← W.add, plus_right_zero]
  have cover : ∀ x : A, ∀ t ∈ S, (H 0).Adj (x : A ⧸ K) ((x + t : A) : A ⧸ K) ∨
      (H 1).Adj (x : A ⧸ K) ((x + t : A) : A ⧸ K) := fun x t ht => by
    have h5 : (H 0 ⊔ H 1).Adj (x : A ⧸ K) ((x + t : A) : A ⧸ K) := by
      change (C₁ ⊔ C₂).Adj _ _
      rw [e', base]
      exact ⟨t, ht, rfl⟩
    exact h5
  have dis : ∀ x y, (H 0).Adj x y → (H 1).Adj x y → False := fun x y h4 h5 =>
    disjoint_left.1 dis' x y h4 h5
  have hG := moves_adj ha hb six neg cover out out' all all' turn
  have inj := moves_inj hK six.ne edge edge' back back' dis turn
  exact ⟨P, P', Q, f, g, h, h', W, W', turn, hG, inj, out', all, all'⟩

/-- **Two Hamilton cycles of the quotient, lifted.** They come from given switches `T`, and their
moves
with those round the fibres are the six neighbours. -/
theorem exists_wheels_of [Finite A] {K : AddSubgroup A} {s r : A} (hK : Fibre K a b)
    (six : Apart ![s, r] a b) (st : ColourSwitch.Steps (s : A ⧸ K) (r : A ⧸ K))
    (card : Nat.card A = 4 * n) (hn : 3 ≤ n) {T : Set (A ⧸ K)}
    (V : ColourSwitch.Valid (s : A ⧸ K) (r : A ⧸ K) T)
    (C₁ : (ColourSwitch.switched (s : A ⧸ K) (r : A ⧸ K) T).Connected)
    (C₂ : (ColourSwitch.switched (r : A ⧸ K) (s : A ⧸ K) T).Connected) :
    ∃ (P P' Q : Equiv.Perm A) (f g : ℕ → Fin 4 → A) (h h' : Fin 4),
      Wheel a b n P f h ∧ Wheel a b n P' g h' ∧
      (∀ y, (Q y = y + a ∧ Q.symm y = y + b) ∨ (Q y = y + b ∧ Q.symm y = y + a)) ∧
      (∀ x y, (circulantGraph {s, r, a, b}).Adj x y ↔ ∃ m, y = move ![P, P', Q] x m) ∧
      (∀ x, Function.Injective (move ![P, P', Q] x)) ∧
      (∀ z, ∃ t ∈ ({s, -s, r, -r} : Set A), P' z = z + t) ∧
      (∀ z : A, ∀ t ∈ ({s, -s, r, -r} : Set A),
        (ColourSwitch.switched (s : A ⧸ K) (r : A ⧸ K) T).Adj (z : A ⧸ K)
          ((z + t : A) : A ⧸ K) → z + t = P z ∨ z + t = P.symm z) ∧
      ∀ z : A, ∀ t ∈ ({s, -s, r, -r} : Set A),
        (ColourSwitch.switched (r : A ⧸ K) (s : A ⧸ K) T).Adj (z : A ⧸ K)
          ((z + t : A) : A ⧸ K) → z + t = P' z ∨ z + t = P'.symm z :=
  exists_wheels_of_split hK six st card hn (ColourSwitch.sup_switched st)
    (ColourSwitch.disjoint_switched st) (ColourSwitch.encard_neighborSet st V)
    (ColourSwitch.encard_neighborSet st.symm V.symm) C₁ C₂

/-- **The two Hamilton cycles of the quotient, lifted.** They come from switches `S`, and their
moves
with those round the fibres are the six neighbours. -/
theorem exists_wheels [Finite A] {K : AddSubgroup A} {s r : A} (hK : Fibre K a b)
    (six : Apart ![s, r] a b) (gen : AddSubgroup.closure {s, r, a, b} = ⊤)
    (st : ColourSwitch.Steps (s : A ⧸ K) (r : A ⧸ K)) (card : Nat.card A = 4 * n) (hn : 3 ≤ n) :
    ∃ (S : Set (A ⧸ K)) (P P' Q : Equiv.Perm A) (f g : ℕ → Fin 4 → A) (h h' : Fin 4),
      ColourSwitch.Valid (s : A ⧸ K) (r : A ⧸ K) S ∧ Wheel a b n P f h ∧ Wheel a b n P' g h' ∧
      (∀ z v, P (z + spot a b v) = P z + spot a b v) ∧
      (∀ z v, P' (z + spot a b v) = P' z + spot a b v) ∧
      (∀ y, (Q y = y + a ∧ Q.symm y = y + b) ∨ (Q y = y + b ∧ Q.symm y = y + a)) ∧
      (∀ x y, (circulantGraph {s, r, a, b}).Adj x y ↔ ∃ m, y = move ![P, P', Q] x m) ∧
      (∀ x, Function.Injective (move ![P, P', Q] x)) ∧
      ∀ z : A, ∀ t ∈ ({s, -s, r, -r} : Set A),
        (ColourSwitch.switched (s : A ⧸ K) (r : A ⧸ K) S).Adj (z : A ⧸ K)
          ((z + t : A) : A ⧸ K) → z + t = P z ∨ z + t = P.symm z := by
  obtain ⟨T, V, C₁, C₂⟩ := st.good (closure_class hK gen)
  obtain ⟨P, P', Q, f, g, h, h', W, W', turn, hG, inj, -, all, -⟩ :=
    exists_wheels_of hK six st card hn V C₁ C₂
  exact ⟨T, P, P', Q, f, g, h, h', V, W, W', W.comm, W'.comm, turn, hG, inj, all⟩

/-- **Two steps equal to their own opposite, in a group of `4 n` elements with `n` odd**: three
Hamilton cycles, for `n` from 7. -/
theorem isHamiltonDecomposableInto_of_odd [Finite A] {s r : A} (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart ![s, r] a b) (gen : AddSubgroup.closure {s, r, a, b} = ⊤)
    (card : Nat.card A = 4 * n) (odd : n % 2 = 1) (large : 7 ≤ n) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 := by
  let K := fibreGroup ha hb
  have hK : Fibre K a b := fibre_fibreGroup ha hb six.a0 six.b0 six.ne
  by_cases c1 : (s : A ⧸ K) = r
  · exact isHamiltonDecomposableInto_of_class ha hb six gen (by omega) (Or.inl c1)
  by_cases c2 : (s : A ⧸ K) + r = 0
  · exact isHamiltonDecomposableInto_of_class ha hb six gen (by omega) (Or.inr c2)
  have cB := card_quotient hK card
  have ss : s ≠ -s := fun e => absurd (six.steps (a₁ := (0, true)) (a₂ := (0, false)) e) (by decide)
  have rr : r ≠ -r := fun e => absurd (six.steps (a₁ := (1, true)) (a₂ := (1, false)) e) (by decide)
  have twice : ∀ t : A, t ≠ -t → (t : A ⧸ K) + t ≠ 0 := by
    intro t ht h1
    have h2 : addOrderOf (t : A ⧸ K) ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero (by rw [two_nsmul, h1])
    have h3 : addOrderOf (t : A ⧸ K) ∣ n := cB ▸ addOrderOf_dvd_natCard _
    have h4 : addOrderOf (t : A ⧸ K) = 1 := by
      have h5 := (Nat.dvd_prime Nat.prime_two).1 h2
      rcases h5 with h5 | h5
      · exact h5
      · rw [h5] at h3
        omega
    obtain ⟨v, hv⟩ := (hK.mem _).1 ((QuotientAddGroup.eq_zero_iff t).1
      (AddMonoid.addOrderOf_eq_one_iff.1 h4))
    refine ht (eq_neg_of_add_eq_zero_left ?_)
    rw [hv, ← spot_plus ha hb, plus_self]
    rfl
  obtain ⟨S, P, P', Q, f, g, h, h', -, W, W', add, add', turn, hG, inj, -⟩ :=
    exists_wheels hK six gen ⟨twice s ss, twice r rr, c1, c2⟩ card (by omega)
  by_cases c0 : h' = 0
  · obtain ⟨τ, D, B, last, second⟩ := exists_three W W' (by omega) c0
    exact B.isHamiltonDecomposableInto W W' (by omega) (by omega) ha hb six.ne add add' turn hG inj
      (fun F K => K.one_long (by omega) (by omega) (last odd)) second
  · obtain ⟨τ, D, B, last, second⟩ := exists_one W W' (by omega) c0
    exact B.isHamiltonDecomposableInto W W' (by omega) (by omega) ha hb six.ne add add' turn hG inj
      (fun F K => K.one_long (by omega) (by omega) last) second

end FibreSwitches
