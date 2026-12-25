module

public import MusicConjectures.Paths.FibreTree
public import MusicConjectures.Paths.TourDirection

/-!
# A Hamilton cycle of the quotient, lifted

`K` is the part `0`, `a`, `b`, `a + b` of a finite commutative group `A`. A Hamilton cycle of
the quotient by `K`, with steps `±s`, `±r`, lifts to a permutation of `A` and to a `Wheel`
(`exists_wheel`). `fits`: when the switches of a run on one tour and the switches on another one
do not meet.
-/

@[expose] public section

namespace FibreSwitches

open SimpleGraph TurnBlocks TourDirection

universe v

variable {A : Type v} [AddCommGroup A] {a b : A}

/-- The four places of a fibre through 0. -/
structure Fibre (K : AddSubgroup A) (a b : A) : Prop where
  ha : a + a = 0
  hb : b + b = 0
  inj : Function.Injective (spot a b)
  mem : ∀ z, z ∈ K ↔ ∃ v, z = spot a b v

/-- **A Hamilton cycle of the quotient, lifted**, with steps in `S`. -/
theorem exists_wheel [Finite A] {K : AddSubgroup A} (hK : Fibre K a b) {S : Set A}
    (one_ : ∀ t ∈ S, ∀ t' ∈ S, (t : A ⧸ K) = t' → t = t') {C : SimpleGraph (A ⧸ K)}
    {c : ℕ → A ⧸ K} {n : ℕ} (R : IsRun C c n) (hn : 3 ≤ n)
    (steps : ∀ x y, C.Adj x y → ∃ t ∈ S, y = x + (t : A ⧸ K)) (neg : ∀ t ∈ S, -t ∈ S) :
    ∃ (P : Equiv.Perm A) (f : ℕ → Fin 4 → A) (h : Fin 4), Wheel a b n P f h ∧
      (∀ z v, P (z + spot a b v) = P z + spot a b v) ∧
      (∀ z, ∃ t ∈ S, P z = z + t) ∧ (∀ z : A, C.Adj (z : A ⧸ K) (P z : A)) ∧
      (∀ z, P (P z) ≠ z) ∧
      ∀ z : A, ∀ t ∈ S, C.Adj (z : A ⧸ K) ((z + t : A) : A ⧸ K) →
        z + t = P z ∨ z + t = P.symm z := by
  classical
  have adj : ∀ i < n, C.Adj (c i) (c (i + 1)) := fun i hi => R.adj.2 ⟨i, hi, rfl⟩
  choose! d hd hd' using fun i (hi : i < n) => steps _ _ (adj i hi)
  obtain ⟨x₀, hx₀⟩ := QuotientAddGroup.mk_surjective (c 0)
  obtain ⟨x, x0, xs⟩ : ∃ x : ℕ → A, x 0 = x₀ ∧ ∀ i, x (i + 1) = x i + d (i % n) :=
    ⟨fun i => Nat.rec x₀ (fun i y => y + d (i % n)) i, rfl, fun _ => rfl⟩
  have pos : 0 < n := by omega
  -- the class of each place
  have cls : ∀ i ≤ n, ((x i : A) : A ⧸ K) = c i := by
    intro i
    induction i with
    | zero => exact fun _ => x0 ▸ hx₀
    | succ i ih =>
      intro hi
      rw [xs, Nat.mod_eq_of_lt (by omega), hd' i (by omega), ← ih (by omega)]
      rfl
  obtain ⟨h, hh⟩ : ∃ h, x n = x 0 + spot a b h := by
    have : -(x 0) + x n ∈ K := QuotientAddGroup.eq.1 (by
      rw [cls 0 (by omega), cls n le_rfl, R.closed])
    obtain ⟨v, hv⟩ := (hK.mem _).1 this
    exact ⟨v, by rw [← hv]; abel⟩
  have turn : ∀ i, x (i + n) = x i + spot a b h := by
    intro i
    induction i with
    | zero => rw [Nat.zero_add, hh]
    | succ i ih =>
      rw [show i + 1 + n = i + n + 1 by omega, xs, xs, ih, Nat.add_mod_right]
      abel
  let f : ℕ → Fin 4 → A := fun i k => x i + spot a b k
  have fcls : ∀ i ≤ n, ∀ k, ((f i k : A) : A ⧸ K) = c i := fun i hi k => by
    rw [← cls i hi]
    exact QuotientAddGroup.mk_add_of_mem (x i) ((hK.mem _).2 ⟨k, rfl⟩)
  have cinj : ∀ i < n, ∀ j < n, c i = c j → i = j := by
    intro i hi j hj e
    rcases Nat.eq_zero_or_pos i with rfl | h1 <;> rcases Nat.eq_zero_or_pos j with rfl | h2
    · rfl
    · have := R.inj (by omega) le_rfl h2 hj.le (R.closed.trans e)
      omega
    · have := R.inj h1 hi.le (by omega) le_rfl (e.trans R.closed.symm)
      omega
    · exact R.inj h1 hi.le h2 hj.le e
  have bij : Function.Bijective fun z : Fin n × Fin 4 => f z.1 z.2 := by
    constructor
    · rintro ⟨i, k⟩ ⟨j, l⟩ e
      have e' : f i k = f j l := e
      have h1 : i = j := Fin.ext (cinj i i.2 j j.2 (by
        rw [← fcls i i.2.le k, ← fcls j j.2.le l, e']))
      subst h1
      rw [hK.inj (add_left_cancel e')]
    · intro z
      obtain ⟨i, h1, h2, h3⟩ := R.surj (z : A ⧸ K)
      obtain ⟨j, hj, e⟩ : ∃ j < n, c j = z := by
        rcases h2.lt_or_eq with h4 | rfl
        exacts [⟨i, h4, h3⟩, ⟨0, pos, R.closed ▸ h3⟩]
      have : -(x j) + z ∈ K := QuotientAddGroup.eq.1 ((cls j hj.le).trans e)
      obtain ⟨v, hv⟩ := (hK.mem _).1 this
      exact ⟨(⟨j, hj⟩, v), by change x j + spot a b v = z; rw [← hv]; abel⟩
  -- the step out of a class
  let E := Equiv.ofBijective _ bij
  let δ : A → A := fun z => d (E.symm z).1
  have δat : ∀ i < n, ∀ k, δ (f i k) = d i := fun i hi k => by
    have : E.symm (f i k) = (⟨i, hi⟩, k) := E.symm_apply_eq.2 rfl
    simp [δ, this]
  have at_ : ∀ z, ∃ i < n, ∃ k, z = f i k := fun z => by
    obtain ⟨⟨i, k⟩, rfl⟩ := bij.2 z
    exact ⟨i, i.2, k, rfl⟩
  have fturn : ∀ i k, f (i + n) k = f i (plus h k) := fun i k => by
    simp only [f, turn, spot_plus hK.ha hK.hb]
    abel
  have go : ∀ i < n, ∀ k, f i k + δ (f i k) = f (i + 1) k := fun i hi k => by
    rw [δat i hi]
    simp only [f, xs, Nat.mod_eq_of_lt hi]
    abel
  have sur : Function.Surjective fun z => z + δ z := by
    intro y
    obtain ⟨i, hi, k, rfl⟩ := at_ y
    rcases Nat.eq_zero_or_pos i with rfl | h1
    · refine ⟨f (n - 1) (plus h k), ?_⟩
      change f (n - 1) _ + δ _ = _
      rw [go _ (by omega), show n - 1 + 1 = 0 + n by omega, fturn, plus_twice]
    · refine ⟨f (i - 1) k, ?_⟩
      change f (i - 1) _ + δ _ = _
      rw [go _ (by omega), show i - 1 + 1 = i by omega]
  let P : Equiv.Perm A := Equiv.ofBijective _ (Finite.surjective_iff_bijective.1 sur)
  have hP : ∀ z, P z = z + δ z := fun _ => rfl
  have add : ∀ i k v, f i (plus v k) = f i k + spot a b v := fun i k v => by
    simp only [f, spot_plus hK.ha hK.hb]
    abel
  have step : ∀ i k, P (f i k) = f (i + 1) k := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro k
      rcases Nat.lt_or_ge i n with h1 | h1
      · exact go i h1 k
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
        rw [fturn, ih j (by omega), show j + n + 1 = j + 1 + n by omega, fturn]
  have edge : ∀ z : A, C.Adj (z : A ⧸ K) (P z : A) := by
    intro z
    obtain ⟨i, hi, k, rfl⟩ := at_ z
    rw [step, fcls i hi.le, fcls (i + 1) hi]
    exact adj i hi
  refine ⟨P, f, h, ⟨pos, bij, fturn, step, add⟩, fun z v => ?_, fun z => ?_, edge, fun z e => ?_,
    fun z t ht h1 => ?_⟩
  · obtain ⟨i, hi, k, rfl⟩ := at_ z
    rw [← add, step, step, add]
  · obtain ⟨i, hi, k, rfl⟩ := at_ z
    exact ⟨d i, hd i hi, by rw [hP, δat i hi]⟩
  · obtain ⟨i, hi, k, rfl⟩ := at_ z
    rw [step, step] at e
    have e1 := congrArg (fun z : A => (z : A ⧸ K)) e
    simp only [fcls i hi.le] at e1
    rcases Nat.lt_or_ge (i + 1) n with h1 | h1
    · rw [fcls _ (by omega)] at e1
      have := R.edge hi h1 (by rw [Sym2.eq_swap, e1])
      omega
    · obtain rfl : i = n - 1 := by omega
      rw [show n - 1 + 1 + 1 = 1 + n by omega, fturn, fcls 1 (by omega)] at e1
      have := R.edge (i := 0) (j := n - 1) (by omega) (by omega) (by
        rw [show n - 1 + 1 = n by omega, R.closed, ← e1, Sym2.eq_swap])
      omega
  · obtain ⟨i, hi, h2⟩ := R.adj.1 h1
    have same : ∀ z t : A, t ∈ S → (z : A ⧸ K) = c i → ((z + t : A) : A ⧸ K) = c (i + 1) →
        z + t = P z := by
      intro z t ht h3 h4
      obtain ⟨j, hj, k, rfl⟩ := at_ z
      obtain rfl := cinj j hj i hi (by rw [← fcls j hj.le k, h3])
      rw [hP, δat j hj]
      congr 1
      refine one_ t ht _ (hd j hj) (add_left_cancel (a := ((f j k : A) : A ⧸ K)) ?_)
      rw [← QuotientAddGroup.mk_add, h4, h3]
      exact hd' j hj
    rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl (same z t ht h3 h4)
    · right
      rw [Equiv.eq_symm_apply, ← same (z + t) (-t) (neg t ht) h4 (by rw [add_neg_cancel_right, h3]),
        add_neg_cancel_right]

/-! ### The switches of the two tours together -/

variable {n m : ℕ} {P P' : Equiv.Perm A} {f g : ℕ → Fin 4 → A} {h h' : Fin 4} {τ : ℕ → Bool}
  {D : ℕ → Bool → Bool → Bool}

/-- The switches `D` of the second tour beside the run of the first one. -/
structure Beside (n m : ℕ) (f g : ℕ → Fin 4 → A) (h' : Fin 4) (τ : ℕ → Bool)
    (D : ℕ → Bool → Bool → Bool) : Prop where
  /-- One switch leaves each fibre outside the run, and none leaves a fibre of the run. -/
  near : ∀ j < n, Near f m (g j 0) → ∀ t l, D j t l = false
  far : ∀ j < n, ¬ Near f m (g j 0) → ∃ T x, ∀ t l, D j t l = true ↔ t = T ∧ l = x
  /-- Where a switch arrives, it does not take an edge of the run. -/
  free : ∀ j < n, ∀ t l, D j t l = true → ∀ i ≤ m, ∀ k, g (j + 1) 0 = f i k → ∀ q < m,
    (q = i ∨ q + 1 = i) → t = decide (q % 2 = 1) → τ q ≠ (label t k ^^ l)
  /-- No two switches meet. -/
  same : ∀ j < n, ∀ j' < n, ∀ t l, D j t l = true → D j' t l = true → j = j'
  same' : ∀ j < n, ∀ j' < n, ∀ t l, D j t l = true → D j' t (label t h' ^^ l) = true → j = j'

theorem Beside.fits (B : Beside n m f g h' τ D) (W : Wheel a b n P f h) (W' : Wheel a b n P' g h')
    (hn : 3 ≤ n) (hm : m < n) (add : ∀ z v, P (z + spot a b v) = P z + spot a b v)
    (add' : ∀ z v, P' (z + spot a b v) = P' z + spot a b v) :
    Fits a b ![P, P'] ![W.mark (run m τ), W'.mark D] := by
  -- a mark of the first tour stays among the fibres of the run
  have n1 : ∀ t z, W.mark (run m τ) t z = true → Near f m z := by
    intro t z h1
    obtain ⟨i, hi, k, rfl⟩ := W.exists_at z
    rw [W.mark_at _ hi] at h1
    simp only [run, decide_eq_true_eq] at h1
    exact ⟨i, h1.1.le, k, rfl⟩
  have n2 : ∀ t z, W.mark (run m τ) t (P.symm z) = true → Near f m z := by
    intro t z h1
    obtain ⟨i, hi, k, h2⟩ := W.exists_at (P.symm z)
    rw [h2, W.mark_at _ hi] at h1
    simp only [run, decide_eq_true_eq] at h1
    exact ⟨i + 1, h1.1, k, by rw [← W.step, ← h2, Equiv.apply_symm_apply]⟩
  have f1 : ∀ t z, W'.mark D t z = true → ¬ Near f m z := by
    intro t z h1 h2
    obtain ⟨j, hj, k, rfl⟩ := W'.exists_at z
    rw [W'.mark_at _ hj, B.near j hj ((near_iff W W' j k 0).1 h2)] at h1
    exact Bool.false_ne_true h1
  -- the marks of the run at one place
  have r1 : ∀ i ≤ m, ∀ k t, W.mark (run m τ) t (f i k) = true →
      i < m ∧ t = decide (i % 2 = 1) ∧ label t k = τ i := by
    intro i hi k t h1
    rw [W.mark_at _ (by omega)] at h1
    simpa only [run, decide_eq_true_eq] using h1
  have r2 : ∀ i ≤ m, ∀ k t, W.mark (run m τ) t (P.symm (f i k)) = true →
      ∃ q < m, q + 1 = i ∧ t = decide (q % 2 = 1) ∧ label t k = τ q := by
    intro i hi k t h1
    rcases Nat.eq_zero_or_pos i with rfl | h2
    · have h3 : f 0 k = f (n - 1 + 1) (plus h k) := by
        rw [show n - 1 + 1 = 0 + n by omega, W.turn, plus_twice]
      rw [h3, W.back, W.mark_at _ (by omega)] at h1
      simp only [run, decide_eq_true_eq] at h1
      omega
    · obtain ⟨q, rfl⟩ : ∃ q, i = q + 1 := ⟨i - 1, by omega⟩
      rw [W.back, W.mark_at _ (by omega)] at h1
      simp only [run, decide_eq_true_eq] at h1
      exact ⟨q, h1.1, rfl, h1.2.1, h1.2.2⟩
  -- one direction and one label for each gap
  have o1 : ∀ z, (W.mark (run m τ) false z && W.mark (run m τ) true z) = false := by
    intro z
    obtain ⟨i, hi, k, rfl⟩ := W.exists_at z
    rw [W.mark_at _ hi, W.mark_at _ hi]
    simp only [run, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases h1 : i % 2 = 1 <;> simp [h1]
  have o2 : ∀ z, (W'.mark D false z && W'.mark D true z) = false := by
    intro z
    obtain ⟨j, hj, k, rfl⟩ := W'.exists_at z
    rw [W'.mark_at _ hj, W'.mark_at _ hj]
    by_cases h1 : Near f m (g j 0)
    · rw [B.near j hj h1, Bool.false_and]
    · obtain ⟨T, x, h2⟩ := B.far j hj h1
      by_contra h3
      rw [Bool.not_eq_false, Bool.and_eq_true] at h3
      exact Bool.false_ne_true (((h2 _ _).1 h3.1).1.trans ((h2 _ _).1 h3.2).1.symm)
  refine ⟨Fin.forall_fin_two.2 ⟨fun t z => ?_, fun t z => ?_⟩,
    Fin.forall_fin_two.2 ⟨W.mark_symm (run m τ), W'.mark_symm D⟩, Fin.forall_fin_two.2 ⟨o1, o2⟩,
    fun t z => ?_, fun t z => ?_, fun t z => ?_⟩
  · rw [← spot_turnBy]; exact add z _
  · rw [← spot_turnBy]; exact add' z _
  · change (W.mark (run m τ) t z && W.mark (run m τ) t (P.symm z)) = false
    by_contra h1
    rw [Bool.not_eq_false, Bool.and_eq_true] at h1
    obtain ⟨i, hi, k, rfl⟩ := n1 t z h1.1
    obtain ⟨-, h2, -⟩ := r1 i hi k t h1.1
    obtain ⟨q, -, rfl, h3, -⟩ := r2 i hi k t h1.2
    rw [h2, decide_eq_decide] at h3
    omega
  · change (W'.mark D t z && W'.mark D t (P'.symm z)) = false
    by_contra h1
    rw [Bool.not_eq_false, Bool.and_eq_true] at h1
    obtain ⟨h1, h2⟩ := h1
    obtain ⟨j, hj, k, rfl⟩ := W'.exists_at z
    rw [W'.mark_at _ hj] at h1
    rcases Nat.eq_zero_or_pos j with rfl | h3
    · have h3 : g 0 k = g (n - 1 + 1) (plus h' k) := by
        rw [show n - 1 + 1 = 0 + n by omega, W'.turn, plus_twice]
      rw [h3, W'.back, W'.mark_at _ (by omega), label_plus] at h2
      have := B.same' 0 (by omega) (n - 1) (by omega) t _ h1 h2
      omega
    · obtain ⟨j, rfl⟩ : ∃ q, j = q + 1 := ⟨j - 1, by omega⟩
      rw [W'.back, W'.mark_at _ (by omega)] at h2
      have := B.same _ hj j (by omega) t _ h1 h2
      omega
  · change ((W.mark (run m τ) t z || W.mark (run m τ) t (P.symm z)) &&
      (W'.mark D t z || W'.mark D t (P'.symm z))) = false
    by_contra h1
    rw [Bool.not_eq_false, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h1
    obtain ⟨h1, h2⟩ := h1
    have h3 : Near f m z := h1.elim (n1 t z) (n2 t z)
    replace h2 := h2.resolve_left fun h2 => f1 t z h2 h3
    obtain ⟨i, hi, k, rfl⟩ := h3
    obtain ⟨j, hj, l, h4⟩ := W'.exists_at (P'.symm (f i k))
    rw [h4, W'.mark_at _ hj] at h2
    have h5 : f i k = g (j + 1) l := by rw [← W'.step, ← h4, Equiv.apply_symm_apply]
    have h6 : g (j + 1) 0 = f i (plus l k) := by
      rw [W.add, h5, ← W'.add, plus_self]
    have h7 := B.free j hj t _ h2 i hi _ h6
    have e : (label t (plus l k) ^^ label t l) = label t k := by
      rw [label_plus]
      cases label t l <;> cases label t k <;> rfl
    rw [e] at h7
    rcases h1 with h1 | h1
    · obtain ⟨h8, h9, h10⟩ := r1 i hi k t h1
      exact h7 i h8 (Or.inl rfl) h9 h10.symm
    · obtain ⟨q, h8, h9, h10, h11⟩ := r2 i hi k t h1
      exact h7 q h8 (Or.inr h9) h10 h11.symm

/-- The third colour is in one piece, for the switches of the two tours. -/
theorem Beside.fibre (B : Beside n m f g h' τ D) (W : Wheel a b n P f h) (W' : Wheel a b n P' g h')
    (hm : m < n) (F : A → Bool)
    (h1 : ∀ (c : Fin 2) t z, (![W.mark (run m τ), W'.mark D] : Fin 2 → Bool → A → Bool) c t z =
        true →
      F ((![P, P'] : Fin 2 → Equiv.Perm A) c z) = F z)
    (h2 : ∀ t z, (∀ c : Fin 2, (![W.mark (run m τ), W'.mark D] : Fin 2 → Bool → A → Bool) c t z =
      false ∧ (![W.mark (run m τ), W'.mark D] : Fin 2 → Bool → A → Bool) c t
        (((![P, P'] : Fin 2 → Equiv.Perm A) c).symm z) = false) → F (z + along a b t) = F z) (z z'
            : A) :
    F z = F z' := by
  refine fibres W W' (e := W'.mark D) hm (fun t z h3 => ?_) ?_ (h1 0) (h1 1)
    (fun t z h3 h4 h5 h6 => h2 t z (Fin.forall_fin_two.2 ⟨⟨h3, h4⟩, ⟨h5, h6⟩⟩)) z z'
  · obtain ⟨j, hj, k, rfl⟩ := W'.exists_at z
    rw [W'.mark_at _ hj, B.near j hj ((near_iff W W' j k 0).1 h3)]
  · intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro h3
      rcases Nat.lt_or_ge j n with h4 | h4
      · obtain ⟨T, x, h5⟩ := B.far j h4 h3
        exact ⟨T, x, fun t k => by rw [W'.mark_at _ h4]; exact h5 t _⟩
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h4
        obtain ⟨T, x, h5⟩ := ih i (by have := W.pos; omega) fun h6 => h3 (by
          rw [W'.turn]
          exact (near_iff W W' i 0 _).1 h6)
        refine ⟨T, label T h' ^^ x, fun t k => ?_⟩
        rw [W'.turn, h5, label_plus]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨rfl, by cases label t h' <;> cases label t k <;> rfl⟩
        · rintro ⟨rfl, h6⟩
          exact ⟨rfl, by rw [h6]; cases label t h' <;> cases x <;> rfl⟩

/-- **Three tours from two wheels.** The moves of the two wheels and `a`, `b` are the edges of
`G`. -/
theorem Beside.isHamiltonDecomposableInto [Finite A] {G : SimpleGraph A} {Q : Equiv.Perm A}
    (B : Beside n m f g h' τ D) (W : Wheel a b n P f h) (W' : Wheel a b n P' g h')
    (hn : 3 ≤ n) (hm : m < n) (ha : a + a = 0) (hb : b + b = 0) (ab : a ≠ b)
    (add : ∀ z v, P (z + spot a b v) = P z + spot a b v)
    (add' : ∀ z v, P' (z + spot a b v) = P' z + spot a b v)
    (turn : ∀ y, (Q y = y + a ∧ Q.symm y = y + b) ∨ (Q y = y + b ∧ Q.symm y = y + a))
    (hG : ∀ x y, G.Adj x y ↔ ∃ m, y = move ![P, P', Q] x m)
    (inj : ∀ x, Function.Injective (move ![P, P', Q] x))
    (first : ∀ F : A → Bool, W.Keeps (run m τ) F → ∀ z z', F z = F z')
    (second : ∀ F : A → Bool, W'.Keeps D F → ∀ z z', F z = F z') :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  refine isHamiltonDecomposableInto_of_switches (P := ![P, P'])
    (e := ![W.mark (run m τ), W'.mark D]) ha hb ab turn hG inj (B.fits W W' hn hm add add')
    (Fin.forall_fin_two.2 ⟨fun F h1 h2 h3 => first F ⟨h1, h2, h3⟩,
      fun F h1 h2 h3 => second F ⟨h1, h2, h3⟩⟩)
    (B.fibre W W' hm)

end FibreSwitches
