module

public import MusicConjectures.Paths.ClassOrder

/-!
# Joining an odd number of elements, two joins at a time

`a` and `b` generate a commutative group with an odd number of elements. The elements start apart,
and one move joins `x`, `x + t` and `x + 2 t`, where `t` is `a` or `b` and the three are still
apart. These moves join all the elements (`join_all`): first each line along `a`, then the lines
along `b`. They also do after one join along `a` and one along `b`, at two places chosen here
(`exists_join_all`).

What is joined is told by the set of functions to `Bool` that take one value on joined elements, as
in `StrandTours.lean`.
-/

@[expose] public section

namespace HostLayers

variable {Q : Type*} [AddCommGroup Q] {a b : Q} {C : Set (Q → Bool) → Prop} {R : Set (Q → Bool)}

/-- The moves: two joins in a row along `t`. -/
def Moves (C : Set (Q → Bool) → Prop) (t : Q) : Prop :=
  ∀ R, C R → ∀ x, (∃ Y ∈ R, Y x ≠ Y (x + t)) →
    (∃ Y ∈ R, Y x = Y (x + t) ∧ Y (x + t) ≠ Y (x + t + t)) →
    C {Y ∈ R | Y x = Y (x + t) ∧ Y (x + t) = Y (x + t + t)}

/-- An even number of joins in a row. -/
theorem Moves.row {t : Q} (mv : Moves C t) (x : Q) (n : ℕ)
    (cut : ∀ c, 1 ≤ c → c ≤ 2 * n → ∃ Y ∈ R, ∀ i ≤ 2 * n, Y (x + i • t) = decide (c ≤ i))
    (h : C R) : C {Y ∈ R | ∀ i < 2 * n, Y (x + i • t) = Y (x + (i + 1) • t)} := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have ih := ih (fun c h1 h2 => by
      obtain ⟨Y, hY, e⟩ := cut c h1 (by omega)
      exact ⟨Y, hY, fun i hi => e i (by omega)⟩)
    have e1 : x + (2 * n) • t + t = x + (2 * n + 1) • t := by rw [add_smul _ 1, one_smul, add_assoc]
    have e2 : x + (2 * n) • t + t + t = x + (2 * n + 1 + 1) • t := by
      rw [e1, add_smul (2 * n + 1) 1, one_smul, ← add_assoc]
    have low : ∀ c, 2 * n < c → c ≤ 2 * (n + 1) → ∃ Y ∈ R, (∀ i < 2 * n,
        Y (x + i • t) = Y (x + (i + 1) • t)) ∧
          ∀ i ≤ 2 * (n + 1), Y (x + i • t) = decide (c ≤ i) := by
      intro c h1 h2
      obtain ⟨Y, hY, e⟩ := cut c (by omega) h2
      refine ⟨Y, hY, fun i hi => ?_, e⟩
      rw [e i (by omega), e (i + 1) (by omega)]
      simp only [show ¬ c ≤ i by omega, show ¬ c ≤ i + 1 by omega]
    have := mv _ ih (x + (2 * n) • t) (by
        obtain ⟨Y, hY, l, e⟩ := low (2 * n + 1) (by omega) (by omega)
        refine ⟨Y, ⟨hY, l⟩, ?_⟩
        rw [e1, e _ (by omega), e _ (by omega)]
        simp) (by
        obtain ⟨Y, hY, l, e⟩ := low (2 * n + 2) (by omega) (by omega)
        refine ⟨Y, ⟨hY, l⟩, ?_⟩
        rw [e2, e1, e _ (by omega), e _ (by omega), e _ (by omega)]
        simp)
    rw [e2, e1] at this
    convert this using 1
    ext Y
    simp only [Set.mem_ofPred_eq, and_assoc]
    refine and_congr_right fun _ => ⟨fun h => ⟨fun i hi => h i (by omega), h _ (by omega),
      h _ (by omega)⟩, ?_⟩
    rintro ⟨h1, h2, h3⟩ i hi
    rcases (by omega : i < 2 * n ∨ i = 2 * n ∨ i = 2 * n + 1) with h | rfl | rfl
    exacts [h1 i h, h2, h3]

/-- The common part of the two theorems: `sp` says if two joins are made already. -/
private theorem join_aux [Finite Q] (sp : Prop) (gen : AddSubgroup.closure {a, b} = ⊤)
    (odd : Odd (Nat.card Q)) (ha : a ≠ 0) (hb : b ≠ 0) (ma : Moves C a) (mb : Moves C b) :
    ∃ y, y ≠ 0 ∧ y ≠ a ∧
      (C {Y | sp → Y 0 = Y a ∧ Y y = Y (y + b)} → C {Y | ∀ x x', Y x = Y x'}) := by
  classical
  obtain ⟨m, n, hn, card, e, he⟩ := exists_coords (a := b) (b := a) (by rwa [Set.pair_comm])
  rw [card, Nat.odd_mul] at odd
  obtain ⟨⟨m', hm'⟩, n', hn'⟩ := odd
  have n3 : n ≠ 1 := fun h => ha (AddMonoid.addOrderOf_eq_one_iff.1 (hn ▸ h))
  let J : Q → ℕ := fun x => (e x).1
  let I : Q → ℕ := fun x => (e x).2
  let pt : ℕ → ℕ → Q := fun j i => j • b + i • a
  have Jm : ∀ x, J x < m := fun x => (e x).1.2
  have In : ∀ x, I x < n := fun x => (e x).2.2
  have hpt : ∀ x, x = pt (J x) (I x) := he
  have uniq : ∀ j i, j < m → i < n → J (pt j i) = j ∧ I (pt j i) = i := by
    intro j i hj hi
    have h1 := he (e.symm (⟨j, hj⟩, ⟨i, hi⟩))
    rw [e.apply_symm_apply] at h1
    have h2 : e (pt j i) = (⟨j, hj⟩, ⟨i, hi⟩) := (e.symm_apply_eq.1 h1).symm
    simp only [J, I, h2, and_self]
  have p0 : pt 0 0 = 0 := by simp [pt]
  have p1 : pt 0 1 = a := by simp [pt]
  have pa : ∀ j i k, pt j i + k • a = pt j (i + k) := fun j i k => by
    simp only [pt, add_smul, add_assoc]
  have pb : ∀ j, (0 : Q) + j • b = pt j 0 := fun j => by simp [pt]
  let y := pt 0 (n - 1)
  have hy := uniq 0 (n - 1) (by omega) (by omega)
  have ny : ∀ j i, j < m → i < n → (j ≠ 0 ∨ i ≠ n - 1) → pt j i ≠ y := by
    intro j i hj hi h h'
    have := uniq j i hj hi
    rw [h'] at this
    have h1 := this.1.symm.trans hy.1
    have h2 := this.2.symm.trans hy.2
    omega
  have y0 : (0 : Q) ≠ y := p0 ▸ ny 0 0 (by omega) (by omega) (by omega)
  have ya : a ≠ y := by
    have := ny 0 1 (by omega) (by omega) (by omega)
    rwa [p1] at this
  have yb : y + b ≠ y := by simpa using hb
  refine ⟨y, y0.symm, ya.symm, fun start => ?_⟩
  -- a function that takes the same value at `y` and at `y + b`
  let fix : (Q → Bool) → Q → Bool := fun Y w => if sp ∧ w = y then Y (y + b) else Y w
  have off : ∀ Y w, (sp → w ≠ y) → fix Y w = Y w := fun Y w h => by
    simp only [fix]
    exact ite_eq_right fun h' => h h'.1 h'.2
  let B : Set (Q → Bool) := {Y | sp → Y 0 = Y a ∧ Y y = Y (y + b)}
  have inB : ∀ Y, (sp → Y 0 = Y a) → fix Y ∈ B := fun Y h hs => by
    rw [off Y 0 fun _ => y0, off Y a fun _ => ya, off Y (y + b) fun _ => yb]
    exact ⟨h hs, by simp [fix, hs]⟩
  let len : ℕ → ℕ := fun j => if sp ∧ j = 0 then n - 1 else n
  have ln : ∀ j, len j ≤ n := fun j => by simp only [len]; split_ifs <;> omega
  have off' : ∀ Y j i, j < m → i < len j → fix Y (pt j i) = Y (pt j i) := fun Y j i hj hi =>
    off _ _ fun hs => ny j i hj (lt_of_lt_of_le hi (ln j)) (by
      by_cases h : j = 0
      · right
        simp only [len, hs, h, true_and, ite_true] at hi
        omega
      · exact Or.inl h)
  let S : ℕ → Set (Q → Bool) := fun k => {Y | Y ∈ B ∧ ∀ j < k, ∀ i, i + 1 < len j →
    Y (pt j i) = Y (pt j (i + 1))}
  -- the lines along `a`
  have lines : ∀ k ≤ m, C (S k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have : S 0 = B := by ext Y; simp [S]
      rw [this]; exact start
    | succ k ih =>
      intro hk
      have h := ih (by omega)
      have cut : ∀ c, (sp → k = 0 → 2 ≤ c) → ∃ Y ∈ S k, ∀ i < len k,
          Y (pt k i) = decide (c ≤ i) := by
        intro c hc
        obtain ⟨Z, hZ⟩ : ∃ Z : Q → Bool, ∀ w, Z w = decide (J w = k ∧ c ≤ I w) :=
          ⟨_, fun _ => rfl⟩
        refine ⟨fix Z, ⟨inB _ fun hs => ?_, ?_⟩, ?_⟩
        · have u0 := uniq 0 0 (by omega) (by omega)
          have u1 := uniq 0 1 (by omega) (by omega)
          rw [p0] at u0
          rw [p1] at u1
          simp only [hZ, u0, u1]
          by_cases h0 : k = 0
          · have := hc hs h0
            simp only [show ¬ c ≤ 0 by omega, show ¬ c ≤ 1 by omega]
          · simp only [show ¬ (0 = k) by omega, false_and]
        · intro j hj i hi
          have := ln j
          rw [off' Z j i (by omega) (by omega), off' Z j (i + 1) (by omega) hi]
          simp only [hZ, uniq j i (by omega) (by omega), uniq j (i + 1) (by omega) (by omega),
            show ¬ (j = k) by omega, false_and]
        · intro i hi
          have := ln k
          rw [off' Z k i (by omega) hi]
          simp only [hZ, uniq k i (by omega) (by omega), true_and]
      by_cases hs : sp ∧ k = 0
      · obtain ⟨hs, rfl⟩ := hs
        have l0 : len 0 = n - 1 := by simp [len, hs]
        have := ma.row (R := S 0) (pt 0 1) (n' - 1) (fun c h1 h2 => by
          obtain ⟨Y, hY, e⟩ := cut (c + 1) (by omega)
          refine ⟨Y, hY, fun i hi => ?_⟩
          rw [pa, e _ (by omega)]
          simp only [decide_eq_decide]
          omega) h
        convert this using 1
        ext Y
        simp only [S, Set.mem_ofPred_eq, pa]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨⟨h1, by simp⟩, fun i hi => ?_⟩
          rw [← add_assoc]
          exact h2 0 (by omega) (1 + i) (by omega)
        · rintro ⟨⟨h1, -⟩, h2⟩
          refine ⟨h1, fun j hj i hi => ?_⟩
          obtain rfl : j = 0 := by omega
          rcases i with _ | i
          · rw [p0, p1]; exact (h1 hs).1
          · have := h2 i (by omega)
            rwa [← add_assoc, add_comm 1 i] at this
      · have l0 : len k = n := by simp [len, hs]
        have := ma.row (R := S k) (pt k 0) n' (fun c h1 h2 => by
          obtain ⟨Y, hY, e⟩ := cut c (fun h h' => absurd ⟨h, h'⟩ hs)
          refine ⟨Y, hY, fun i hi => ?_⟩
          rw [pa, zero_add, e _ (by omega)]) h
        convert this using 1
        ext Y
        simp only [S, Set.mem_ofPred_eq, pa, zero_add]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, fun j hj => h2 j (by omega)⟩, fun i hi => h2 k (by omega) i (by omega)⟩
        · rintro ⟨⟨h1, h3⟩, h2⟩
          refine ⟨h1, fun j hj i hi => ?_⟩
          rcases (by omega : j < k ∨ j = k) with h | rfl
          exacts [h3 j h i hi, h2 i (by omega)]
  -- the lines are joined along `b`
  have last := mb.row (R := S m) 0 m' (fun c h1 h2 => by
    obtain ⟨Z, hZ⟩ : ∃ Z : Q → Bool, ∀ w, Z w = decide (c ≤ J w) := ⟨_, fun _ => rfl⟩
    refine ⟨fix Z, ⟨inB _ fun hs => ?_, ?_⟩, ?_⟩
    · have u0 := uniq 0 0 (by omega) (by omega)
      have u1 := uniq 0 1 (by omega) (by omega)
      rw [p0] at u0
      rw [p1] at u1
      simp only [hZ, u0, u1]
    · intro j hj i hi
      have := ln j
      rw [off' Z j i (by omega) (by omega), off' Z j (i + 1) (by omega) hi]
      simp only [hZ, uniq j i (by omega) (by omega), uniq j (i + 1) (by omega) (by omega)]
    · intro i hi
      have : 0 < len i := by simp only [len]; split_ifs <;> omega
      rw [pb, off' Z i 0 (by omega) this]
      simp only [hZ, uniq i 0 (by omega) (by omega)]) (lines m le_rfl)
  convert last using 1
  ext Y
  constructor
  · intro h
    exact ⟨⟨fun _ => ⟨h _ _, h _ _⟩, fun _ _ _ _ => h _ _⟩, fun _ _ => h _ _⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have k1 : ∀ i, i < m → Y (pt i 0) = Y 0 := by
      intro i
      induction i with
      | zero => intro _; rw [p0]
      | succ i ih =>
        intro hi
        have := h3 i (by omega)
        rw [pb, pb] at this
        rw [← this, ih (by omega)]
    have k2 : ∀ j < m, ∀ i, i < len j → Y (pt j i) = Y 0 := by
      intro j hj i
      induction i with
      | zero => intro _; exact k1 j hj
      | succ i ih => intro hi; rw [← h2 j hj i hi, ih (by omega)]
    have k3 : ∀ x, (sp → x ≠ y) → Y x = Y 0 := by
      intro x hx
      rw [hpt x]
      refine k2 _ (Jm x) _ ?_
      have := In x
      simp only [len]
      split_ifs with h
      · have : I x ≠ n - 1 := fun h' => hx h.1 (by rw [hpt x, h.2, h'])
        omega
      · exact this
    have k4 : ∀ x, Y x = Y 0 := by
      intro x
      by_cases h : sp ∧ x = y
      · obtain ⟨hs, rfl⟩ := h
        rw [(h1 hs).2, k3 _ fun _ => yb]
      · exact k3 x fun hs h' => h ⟨hs, h'⟩
    exact fun x x' => (k4 x).trans (k4 x').symm

/-- **All elements, two joins at a time.** -/
theorem join_all [Finite Q] (gen : AddSubgroup.closure {a, b} = ⊤) (odd : Odd (Nat.card Q))
    (ha : a ≠ 0) (hb : b ≠ 0) (ma : Moves C a) (mb : Moves C b) (h : C Set.univ) :
    C {Y | ∀ x x', Y x = Y x'} := by
  obtain ⟨y, -, -, h'⟩ := join_aux False gen odd ha hb ma mb
  exact h' (by simpa using h)

/-- **The same after one join along `a`, at 0, and one along `b`, at `y`.** -/
theorem exists_join_all [Finite Q] (gen : AddSubgroup.closure {a, b} = ⊤)
    (odd : Odd (Nat.card Q)) (ha : a ≠ 0) (hb : b ≠ 0) (ma : Moves C a) (mb : Moves C b) :
    ∃ y, y ≠ 0 ∧ y ≠ a ∧
      (C {Y | Y 0 = Y a ∧ Y y = Y (y + b)} → C {Y | ∀ x x', Y x = Y x'}) := by
  obtain ⟨y, h1, h2, h'⟩ := join_aux True gen odd ha hb ma mb
  exact ⟨y, h1, h2, fun h => h' (by simpa using h)⟩

end HostLayers
