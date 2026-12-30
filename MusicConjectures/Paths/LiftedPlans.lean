module

public import MusicConjectures.Paths.LiftedJoin

/-!
# Any two lifted tours can be joined

`isHamiltonDecomposableInto_of_bundles`: two tours modulo the step `s`, with an odd number `d ≥ 7`
of classes, `s` of odd order, and more than one closed tour in each bundle. The two bundles and the
step `s` split into three Hamilton cycles.

`LiftedChoice.lean` chooses three places in a row of one tour and the heights; here the gaps of the
other tour are listed: `planA` when the three places are at the columns 2, `x` and `Y`, with `Y` odd
and `Y < x`, and `planB` when they are at the columns 2, 3 and 4. `Fits` says what a plan must give;
`of_places` and `of_path` join the bundles from it, and serve an even number of classes too
(`LiftedTwoOdd.lean`, `LiftedSameClass.lean`).
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers

universe v

variable {A : Type v} [AddCommGroup A] {s : A} {m d k : ℕ} {c c' h : ℤ} {p q : ℤ → A}

/-- The heights of `planA`. -/
def rA (h : ℤ) (e e' Y g : ℕ) : ℤ :=
  h + 2 * (if g < Y then e else e' : ℕ) + (if g % 2 = 1 then 0 else 1)

/-- The state of `planA`. -/
def stA (e e' x Y g : ℕ) : Option ℕ :=
  if (g = x ∧ x % 2 = 1) ∨ (g ≠ x ∧ g % 2 = 0 ∧ 4 ≤ g) then some (if g < Y then e else e') else none

/-- The gaps `3` to `x - 2` and `x + 1` to `d - 1`, an odd gap first and the even one after it. -/
theorem planA {e e' x Y : ℕ} (hd : d % 2 = 1) (hY : Y % 2 = 1) (Y3 : 3 ≤ Y) (hYx : Y < x) (hx : x <
    d)
    (hkm : (2 * k + 1) ∣ m) (hk : 2 * k < m) (he : e < k) (he' : e' < k)
    (hh : ((2 * k + 1 : ℕ) : ℤ) ∣ h) (hc : ((2 * k + 1 : ℕ) : ℤ) ∣ c) :
    Plan m d k c h e e' x Y 3 (x - 1) (x + 1) (rA h e e' Y) (stA e e' x Y) := by
  have ek : ∀ g, (if g < Y then e else e') < k := fun g => by split <;> assumption
  have next : ∀ g, (g + 1 < Y ↔ g < Y) →
      (if g + 1 < Y then e else e') = if g < Y then e else e' := fun g hg => by simp only [hg]
  exact {
    lo3 := le_rfl
    loY := Y3
    Yhi := by omega
    hiu := by omega
    ud := by omega
    hid := by omega
    x3 := by omega
    xd := hx
    xY := by omega
    cover := fun g hg => by omega
    free := by unfold Used; omega
    st2 := ite_eq_right (by omega)
    std := ite_eq_right (by omega)
    tr := fun g h2 hg => by
      by_cases hU : Used d 3 (x - 1) (x + 1) g
      · have hU' := hU
        unfold Used at hU'
        rcases Nat.mod_two_eq_zero_or_one g with h1 | h1
        · rw [show stA e e' x Y g = some (if g < Y then e else e') from ite_eq_left (by omega),
            show stA e e' x Y (g + 1) = none from ite_eq_right (by omega)]
          refine Trans.second _ (ek g) fun y => ?_
          simp only [hU, true_and, rA, ite_eq_right (show ¬ g % 2 = 1 by omega)]
        · rw [show stA e e' x Y g = none from ite_eq_right (by omega),
            show stA e e' x Y (g + 1) = some (if g < Y then e else e') from
              (ite_eq_left (by omega)).trans (congrArg some (next g (by omega)))]
          refine Trans.first _ (ek g) fun y => ?_
          simp only [hU, true_and, rA, ite_eq_left h1, add_zero]
      · have hU' := hU
        unfold Used at hU'
        have h3 : stA e e' x Y (g + 1) = stA e e' x Y g := by
          by_cases h1 : (g = x ∧ x % 2 = 1) ∨ (g ≠ x ∧ g % 2 = 0 ∧ 4 ≤ g)
          · exact (ite_eq_left (by omega)).trans
              ((congrArg some (next g (by omega))).trans (ite_eq_left h1).symm)
          · exact (ite_eq_right (by omega)).trans (ite_eq_right h1).symm
        rw [h3]
        exact Trans.idle _ fun y h' => hU h'.1
    side := fun g _ _ h' => by
      unfold rA at h'
      have := small h' (by split_ifs <;> omega) (by split_ifs <;> omega)
      split_ifs at this <;> omega
    wrap := fun hU i hi h' => by
      have h1 : ((2 * k + 1 : ℕ) : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.2 hkm
      have h2 := Int.dvd_sub (Int.dvd_sub (h1.trans h') hh) hc
      unfold Used at hU
      have h3 := ek (d - 1)
      rw [rA, ite_eq_right (show ¬ (d - 1) % 2 = 1 by omega)] at h2
      generalize (if d - 1 < Y then e else e') = e₀ at h2 h3
      have := small h2 (by omega) (by omega)
      omega
    below := fun hY' => by
      rw [rA, ite_eq_left (show Y - 1 < Y by omega), ite_eq_right (show ¬ (Y - 1) % 2 = 1 by omega)]
    above := fun _ => by
      rw [rA, ite_eq_right (lt_irrefl Y), ite_eq_left hY, add_zero] }

/-- The heights of `planB`. -/
def rB (h : ℤ) (e' g : ℕ) : ℤ := h + 2 * e' + (if g % 2 = 0 then 0 else 1)

/-- The state of `planB`. -/
def stB (d e' g : ℕ) : Option ℕ := if g % 2 = 1 ∧ 5 ≤ g ∧ g < d then some e' else none

/-- The gaps `4` to `d - 2`, an even gap first and the odd one after it. -/
theorem planB {e e' : ℕ} (hd : d % 2 = 1) (h5 : 5 ≤ d) (hk : 2 * k < m) (he' : e' < k) :
    Plan m d k c h e e' 3 4 4 (d - 1) d (rB h e') (stB d e') where
  lo3 := by omega
  loY := le_rfl
  Yhi := by omega
  hiu := by omega
  ud := le_rfl
  hid := by omega
  x3 := le_rfl
  xd := by omega
  xY := by omega
  cover g hg := by omega
  free := by unfold Used; omega
  st2 := ite_eq_right (by omega)
  std := ite_eq_right (by omega)
  tr g h2 hg := by
    by_cases hU : Used d 4 (d - 1) d g
    · have hU' := hU
      unfold Used at hU'
      rcases Nat.mod_two_eq_zero_or_one g with h1 | h1
      · rw [show stB d e' g = none from ite_eq_right (by omega),
          show stB d e' (g + 1) = some e' from ite_eq_left (by omega)]
        refine Trans.first _ he' fun y => ?_
        simp only [hU, true_and, rB, ite_eq_left h1, add_zero]
      · rw [show stB d e' g = some e' from ite_eq_left (by omega),
          show stB d e' (g + 1) = none from ite_eq_right (by omega)]
        refine Trans.second _ he' fun y => ?_
        simp only [hU, true_and, rB, ite_eq_right (show ¬ g % 2 = 0 by omega)]
    · have hU' := hU
      unfold Used at hU'
      rw [show stB d e' g = none from ite_eq_right (by omega),
        show stB d e' (g + 1) = none from ite_eq_right (by omega)]
      exact Trans.idle _ fun y h' => hU h'.1
  side g _ _ h' := by
    unfold rB at h'
    have := small h' (by split_ifs <;> omega) (by split_ifs <;> omega)
    split_ifs at this <;> omega
  wrap hU := by unfold Used at hU; omega
  below h' := by omega
  above _ := by simp [rB]

/-! ### Reading a tour from another place -/

/-- Read from the place `u`, forwards or backwards, and `z` steps higher. -/
theorem Tour.read (T : Tour s m d p c) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (u z : ℤ) :
    Tour s m d (fun n => p (ε * n + u) + z • s) (ε * c) ∧
      graph s (fun n => p (ε * n + u) + z • s) = graph s p := by
  rcases hε with rfl | rfl
  · simp only [one_mul]
    exact ⟨(T.move u).lift z, by rw [graph_lift, graph_move]⟩
  · have e : (fun n : ℤ => p (-1 * n + u) + z • s) = fun n => (fun i => p (-i)) (n + -u) + z • s :=
      by
      funext n; congr 2; ring
    rw [e, neg_one_mul]
    exact ⟨(T.flip.move (-u)).lift z, by
      rw [graph_lift]
      exact (graph_move (p := fun i => p (-i)) (-u)).trans graph_flip⟩

theorem gcd_sign {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : Int.gcd (ε * c) m = Int.gcd c m := by
  rcases hε with rfl | rfl <;> simp

/-- The rows and the heights of a first bundle that is one tour after its exchanges, and lets the
columns `2, x, Y` meet the second bundle, whose heights are moved by `a` and `b`. -/
def Fits (s : A) (m d k j : ℕ) (c : ℤ) (x Y : ℕ) (a b : ℤ) : Prop :=
  ∃ (z ρ₁ ρ₂ : ℤ) (lo hi u : ℕ) (r : ℕ → ℤ), Layout m d k c ρ₁ ρ₂ x Y lo hi u r ∧
    (∀ p : ℤ → A, Tour s m d p c →
      (graph s p \ rungs s p (squares d c (chosen m d k lo hi u r)) ⊔
        posts s p (squares d c (chosen m d k lo hi u r))).Connected) ∧
    (((∀ y, Od m k y → ¬ Ev m j (y - (a + z))) ∧ ∀ y, Od m j (y - (b + z)) →
        ¬ (m : ℤ) ∣ y - ρ₁ ∧ ¬ (m : ℤ) ∣ y - ρ₂) ∨
      ((∀ y, Od m k y → ¬ Od m j (y - (a + z))) ∧ ∀ y, Ev m j (y - (b + z)) →
        ¬ (m : ℤ) ∣ y - ρ₁ ∧ ¬ (m : ℤ) ∣ y - ρ₂))

/-- Two bundles, three places in a row of the second in the columns `2, x + 2, y₀ + 2` of the
first, with their heights. -/
theorem of_heights [Finite A] (T : Tour s m d p c) (T' : Tour s m d q c') (hd : 3 ≤ d) (hm : 3 ≤ m)
    {j : ℕ} (k1 : 1 ≤ k) (j1 : 1 ≤ j) (k2 : 2 * k < m) (j2 : 2 * j < m)
    (j3 : Int.gcd c' m = 2 * j + 1) (D : Disjoint (graph s p) (graph s q)) {G : SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) {i ε ε' : ℤ} {x y₀ : ℕ}
    (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1) {τ₀ τ₁ τ₂ η₀ η₁ η₂ n n' : ℤ}
    (h₀ : q i = pt s p τ₀ η₀) (h₁ : q (i + ε') = pt s p τ₁ η₁) (h₂ : q (i + 2 * ε') = pt s p τ₂ η₂)
    (hn : ε * (τ₁ - τ₀) - x = d * n) (hn' : ε * (τ₂ - τ₀) - y₀ = d * n')
    (fit : Fits s m d k j (ε * c) (x + 2) (y₀ + 2) η₀ (η₂ + ε * n' * c)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  -- the first tour, read so that the place `i` of the second is in the column 2
  obtain ⟨T₁, G₁⟩ := T.read hε (τ₀ - 2 * ε) 0
  set p' := fun n => p (ε * n + (τ₀ - 2 * ε)) + (0 : ℤ) • s with hp'
  have ε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
  have at' : ∀ {l τ η : ℤ} (g : ℕ) (r : ℤ), q l = pt s p τ η → ε * (τ - τ₀) - (g - 2) = d * r →
      ∀ y, pt s q l y = pt s p' g (y + (η + ε * r * c)) := by
    intro l τ η g r h3 h1 y
    have h2 : τ = ε * g + (τ₀ - 2 * ε) + (ε * r) * d := by
      linear_combination ε * h1 - (τ - τ₀) * ε2
    rw [h2, T.pt_shift] at h3
    simp only [pt, hp'] at h3 ⊢
    rw [h3]; module
  obtain ⟨z, ρ₁, ρ₂, lo, hi, u, r, P, row, H⟩ := fit
  have ha := at' 2 0 h₀ (by simp)
  rw [mul_zero, zero_mul, add_zero] at ha
  have hw := at' (x + 2) n h₁ (by push_cast; linarith)
  have hb := at' (y₀ + 2) n' h₂ (by push_cast; linarith)
  generalize η₁ + ε * n * c = w at *
  generalize η₂ + ε * n' * c = b at *
  generalize η₀ = a at *
  have go : ∀ {q' : ℤ → A} {c'' : ℤ}, Tour s m d q' c'' → graph s q' = graph s q →
      Int.gcd c'' m = 2 * j + 1 → (∀ y, pt s q' 1 y = pt s p' (x + 2 : ℕ) (y + (w + z))) →
      ((∀ y, pt s q' 0 y = pt s p' 2 (y + (a + z))) ∧
        (∀ y, pt s q' 2 y = pt s p' (y₀ + 2 : ℕ) (y + (b + z))) ∧
        (∀ y, Od m k y → ¬ Ev m j (y - (a + z))) ∧ ∀ y, Od m j (y - (b + z)) →
          ¬ (m : ℤ) ∣ y - ρ₁ ∧ ¬ (m : ℤ) ∣ y - ρ₂) ∨
      ((∀ y, pt s q' 2 y = pt s p' 2 (y + (a + z))) ∧
        (∀ y, pt s q' 0 y = pt s p' (y₀ + 2 : ℕ) (y + (b + z))) ∧
        (∀ y, Od m k y → ¬ Od m j (y - (a + z))) ∧ ∀ y, Ev m j (y - (b + z)) →
          ¬ (m : ℤ) ∣ y - ρ₁ ∧ ¬ (m : ℤ) ∣ y - ρ₂) →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
    intro q' c'' T₂ G₂ g₂' q1 hq
    have D' : Disjoint (graph s p') (graph s q') := by rw [G₁, G₂]; exact D
    have hG' : graph s p' ⊔ graph s q' ⊔ circulantGraph {s} = G := by rw [G₁, G₂]; exact hG
    exact isHamiltonDecomposableInto_of_layout T₁ T₂ hd hm k1 j1 k2 j2 g₂' P (row _ T₁) D' hG' q1 hq
  have lifted : ∀ (l : ℤ) (g : ℕ) (a : ℤ), (∀ y, pt s q l y = pt s p' g (y + a)) →
      ∀ y, q l + z • s + y • s = pt s p' g (y + (a + z)) := by
    intro l g a h1 y
    have := h1 (y + z)
    rw [show y + z + a = y + (a + z) by ring] at this
    rw [← this, pt]; module
  rcases H with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨T₂, G₂⟩ := T'.read hε' i z
    refine go T₂ G₂ (by rw [gcd_sign hε', j3]) ?_ (Or.inl ⟨?_, ?_, h1, h2⟩)
    · intro y; rw [← lifted _ _ _ hw]; simp only [pt]; congr 3; ring
    · intro y; have := lifted _ _ _ ha y; push_cast at this; rw [← this]; simp only [pt]
      congr 3; ring
    · intro y; rw [← lifted _ _ _ hb]; simp only [pt]; congr 3; ring
  · have hε₂ : -ε' = 1 ∨ -ε' = -1 := by omega
    obtain ⟨T₂, G₂⟩ := T'.read hε₂ (i + 2 * ε') z
    refine go T₂ G₂ (by rw [gcd_sign hε₂, j3]) ?_ (Or.inr ⟨?_, ?_, h1, h2⟩)
    · intro y; rw [← lifted _ _ _ hw]; simp only [pt]; congr 3; ring
    · intro y; have := lifted _ _ _ ha y; push_cast at this; rw [← this]; simp only [pt]
      congr 3; ring
    · intro y; rw [← lifted _ _ _ hb]; simp only [pt]; congr 3; ring

/-- Two bundles, three places in a row of the second in the columns `2, x + 2, y₀ + 2` of the
first. -/
theorem of_places [Finite A] (T : Tour s m d p c) (T' : Tour s m d q c') (hd : 3 ≤ d) (hm : 3 ≤ m)
    {j : ℕ} (k1 : 1 ≤ k) (j1 : 1 ≤ j) (k2 : 2 * k < m) (j2 : 2 * j < m)
    (j3 : Int.gcd c' m = 2 * j + 1) (D : Disjoint (graph s p) (graph s q)) {G : SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) {τ η : ℤ → ℤ}
    (hτ : ∀ i, q i = pt s p (τ i) (η i)) {i ε ε' : ℤ} {x y₀ : ℕ} (hε : ε = 1 ∨ ε = -1)
    (hε' : ε' = 1 ∨ ε' = -1) (hX : (d : ℤ) ∣ ε * (τ (i + ε') - τ i) - x)
    (hY : (d : ℤ) ∣ ε * (τ (i + 2 * ε') - τ i) - y₀)
    (fit : ∀ a b, Fits s m d k j (ε * c) (x + 2) (y₀ + 2) a b) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  obtain ⟨n, hn⟩ := hX
  obtain ⟨n', hn'⟩ := hY
  exact of_heights T T' hd hm k1 j1 k2 j2 j3 D hG hε hε' (hτ _) (hτ _) (hτ _) hn hn' (fit _ _)

/-- Two bundles, three places in a row of the second well placed for the first. -/
theorem of_path [Finite A] (T : Tour s m d p c) (T' : Tour s m d q c') (hd : d % 2 = 1) (h5 : 5 ≤ d)
    (m0 : 0 < m) (o₁ : Int.gcd c m % 2 = 1) (o₂ : Int.gcd c' m % 2 = 1) (g₁ : Int.gcd c m ≠ 1)
    (g₂ : Int.gcd c' m ≠ 1) (D : Disjoint (graph s p) (graph s q)) {G : SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) {τ η : ℤ → ℤ}
    (hτ : ∀ i, q i = pt s p (τ i) (η i)) (P : Path d τ) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  obtain ⟨i, ε, ε', X, Y, hε, hε', ⟨n, hn⟩, ⟨n', hn'⟩, hXY⟩ := P
  have odd : ∀ {c : ℤ}, Int.gcd c m % 2 = 1 → Int.gcd c m ≠ 1 → ∃ k, 1 ≤ k ∧ 2 * k < m ∧ Int.gcd c m
      = 2 * k + 1 ∧
      (2 * k + 1) ∣ m := by
    intro c h4 h1
    have h2 : Int.gcd c m ∣ m := by exact_mod_cast Int.gcd_dvd_right c (m : ℤ)
    have h3 := Nat.le_of_dvd m0 h2
    have h5 : 2 * (Int.gcd c m / 2) + 1 = Int.gcd c m := by omega
    exact ⟨Int.gcd c m / 2, by omega, by omega, by omega, by rwa [h5]⟩
  obtain ⟨k, k1, k2, k3, k4⟩ := odd o₁ g₁
  obtain ⟨j, j1, j2, j3, j4⟩ := odd o₂ g₂
  have X0 : 1 ≤ X := by omega
  have Y0 : 1 ≤ Y := by omega
  obtain ⟨x, rfl⟩ : ∃ x : ℕ, X = x := ⟨X.toNat, by omega⟩
  obtain ⟨y₀, rfl⟩ : ∃ x : ℕ, Y = x := ⟨Y.toNat, by omega⟩
  refine of_places T T' (by omega) (by omega) k1 j1 k2 j2 j3 D hG hτ hε hε' ⟨n, hn⟩ ⟨n', hn'⟩
    fun a b => ?_
  obtain ⟨z, h, e, e', hh, he, he', H⟩ := (Nat.mod_two_eq_zero_or_one m).elim
    (fun hm => exists_heights_even hm m0 k1 k4 j4 a b)
    fun hm => exists_heights hm k1 k4 j1 j2 a b
  have g₁' : Int.gcd (ε * c) m = 2 * k + 1 := by rw [gcd_sign hε, k3]
  have hc : ((2 * k + 1 : ℕ) : ℤ) ∣ ε * c := by rw [← g₁']; exact Int.gcd_dvd_left _ _
  rcases hXY with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
  · have P := planA (d := d) (x := x + 2) (Y := y₀ + 2) hd (by omega) (by omega) (by omega)
      (by omega) k4 k2 he he' hh hc
    exact ⟨z, _, _, _, _, _, _, P.toLayout,
      fun _ T₁ => P.connected T₁ (by omega) (by omega) k1 k2 g₁' hh, H⟩
  · obtain rfl : x = 1 := by omega
    obtain rfl : y₀ = 2 := by omega
    have P := planB (c := ε * c) (h := h) (e := e) hd (by omega) k2 he'
    exact ⟨z, _, _, _, _, _, _, P.toLayout,
      fun _ T₁ => P.connected T₁ (by omega) (by omega) k1 k2 g₁' hh, H⟩

/-- The places of the second tour, as places of the first, are periodic. -/
theorem places_add (T : Tour s m d p c) (T' : Tour s m d q c') {τ η : ℤ → ℤ}
    (hτ : ∀ i, q i = pt s p (τ i) (η i)) (i : ℤ) : (d : ℤ) ∣ τ (i + d) - τ i := by
  refine T.inj (y := η (i + d) - c') (y' := η i) ?_
  have h1 := hτ (i + d)
  rw [T'.shift, hτ i] at h1
  simp only [pt] at h1 ⊢
  rw [sub_smul, ← add_sub_assoc, ← h1, add_sub_cancel_right]

/-- Two places in a row of the second tour are in different columns of the first. -/
theorem places_succ (T : Tour s m d p c) (T' : Tour s m d q c') (hd : 2 ≤ d) {τ η : ℤ → ℤ}
    (hτ : ∀ i, q i = pt s p (τ i) (η i)) (i : ℤ) : ¬ (d : ℤ) ∣ τ (i + 1) - τ i := by
  rintro ⟨n, hn⟩
  have h1 := hτ (i + 1)
  rw [show τ (i + 1) = τ i + n * d by linarith, T.pt_shift] at h1
  have h2 : pt s q (i + 1) 0 = pt s q i (η (i + 1) + n * c - η i) := by
    simp only [pt, h1, hτ i]; module
  have := small (T'.inj h2) (by omega) (by omega)
  omega

/-- **Two bundles joined.** -/
theorem isHamiltonDecomposableInto_of_bundles [Finite A] (T : Tour s m d p c) (T' : Tour s m d q c')
    (hd : d % 2 = 1) (h7 : 7 ≤ d) (m0 : 0 < m) (o₁ : Int.gcd c m % 2 = 1)
    (o₂ : Int.gcd c' m % 2 = 1) (g₁ : Int.gcd c m ≠ 1) (g₂ : Int.gcd c' m ≠ 1)
    (D : Disjoint (graph s p) (graph s q)) {G : SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  choose τ η hτ using fun i => T.surj (q i)
  choose κ θ hκ using fun i => T'.surj (p i)
  have two : ∀ {p : ℤ → A} {c : ℤ}, Tour s m d p c → ∀ {i i' y : ℤ}, p i = pt s p i' y →
      (d : ℤ) ∣ i - i' := by
    intro p c T i i' y h
    exact T.inj (y := 0) (y' := y) (by rw [← h]; simp [pt])
  have hp := of_path T T' hd (by omega) m0 o₁ o₂ g₁ g₂ D hG hτ
  have hq := of_path T' T hd (by omega) m0 o₂ o₁ g₂ g₁ D.symm (G := G)
    (by rw [sup_comm (graph s q)]; exact hG) hκ
  refine (exists_path hd h7 (τ := τ) (κ := κ) (places_add T T' hτ)
    (places_succ T T' (by omega) hτ) fun i j => ?_).elim hp hq
  constructor
  · rintro ⟨n, hn⟩
    have h1 := hτ i
    rw [show τ i = j + n * d by linarith, T.pt_shift] at h1
    refine two T' (y := θ j + (η i + n * c)) ?_
    rw [h1]
    have := hκ j
    simp only [pt] at this ⊢
    rw [this]; module
  · rintro ⟨n, hn⟩
    have h1 := hκ j
    rw [show κ j = i + (-n) * d by linarith, T'.pt_shift] at h1
    refine dvd_sub_comm.1 (two T (y := η i + (θ j + -n * c')) ?_)
    rw [h1]
    have := hτ i
    simp only [pt] at this ⊢
    rw [this]; module

end LiftedTours
