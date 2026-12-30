module

public import MusicConjectures.Paths.ParallelRows

/-!
# The columns, with one exchange between two that run the same way

What is left of the step `s` in `LiftedParallel.lean`, on the grid of the first tour: the columns
0 to `N`, `N` odd. The first tour gives its last gap away whole, so that the columns `N` and 0 are
one, and makes exchanges in other gaps. The second tour joins the columns 1, `Q` and `R` by a block
of `2 k` exchanges, and the columns 0 and `Y` by one exchange, at the height `2 k` of the column 0.
`Q` is even, `R` and `Y` are odd.

* `Grid.balance`: a labelling by integers that agrees with all this does not change along the column 0.
  Write `u g` for the change at the exchanges of the gap `g`, `a` and `b` for the changes at the two
  halves of the block, and `δ` for the change at the last exchange. The changes of each column add up
  to 0; going from the column 1 to `N` this gives `2 δ = 0`.
* `Grid.const'`: then all changes are 0, and the labelling is constant.
-/

@[expose] public section

namespace LiftedTours

/-- The heights `j < 2 k` of the parity `σ`. -/
def Blk (m k σ : ℕ) (y : ℤ) : Prop := ∃ j : ℕ, j < 2 * k ∧ j % 2 = σ ∧ (m : ℤ) ∣ y - j

theorem Blk.per {m k σ : ℕ} {y y' : ℤ} (h : (m : ℤ) ∣ y - y') (h' : Blk m k σ y) :
    Blk m k σ y' := by
  obtain ⟨j, h1, h2, h3⟩ := h'
  exact ⟨j, h1, h2, by convert Int.dvd_sub h3 h using 1; ring⟩

/-- The edges of the step `s` that the second tour takes, on the grid of the first. -/
def Other (m k σ Q R Y : ℕ) (h₀ h₁ h₂ h₃ : ℤ) (g : ℕ) (y : ℤ) : Prop :=
  g = 0 ∧ (m : ℤ) ∣ y - 2 * k ∨ g = 1 ∧ Blk m k σ (y - h₀) ∨
    g = Q ∧ (Blk m k σ (y - h₁) ∨ Blk m k (1 - σ) (y - h₁)) ∨
      g = R ∧ Blk m k (1 - σ) (y - h₂) ∨ g = Y ∧ (m : ℤ) ∣ y - (h₃ + 2 * k)

open Classical in
/-- The sum of `f` over a period, at the places `P`. -/
noncomputable def sumOn (m : ℕ) (P : ℤ → Prop) (f : ℤ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range m, if P i then f i else 0

section sums

variable {m : ℕ} {P P' : ℤ → Prop} {f f' : ℤ → ℤ}

theorem sumOn_congr (h : ∀ y, P y ↔ P' y) (h' : ∀ y, P y → f y = f' y) :
    sumOn m P f = sumOn m P' f' := by
  classical
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : P i
  · rw [ite_eq_left hi, ite_eq_left ((h _).1 hi), h' _ hi]
  · rw [ite_eq_right hi, ite_eq_right (mt (h _).2 hi)]

theorem sumOn_shift (hP : ∀ y y', (m : ℤ) ∣ y - y' → P y → P y')
    (hf : ∀ y y', (m : ℤ) ∣ y - y' → f y = f y') (t : ℤ) :
    sumOn m (fun y => P (y + t)) (fun y => f (y + t)) = sumOn m P f := by
  classical
  have := sum_shift (m := m) (f := fun y => if P y then f y else 0) (fun y => by
    have e1 : (m : ℤ) ∣ y + m - y := by simp
    have e2 : (m : ℤ) ∣ y - (y + m) := by simp
    simp only [show P (y + m) ↔ P y from ⟨hP _ _ e1, hP _ _ e2⟩, hf _ _ e1]) t
  unfold sumOn
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => by simp only [add_comm]

theorem sumOn_none (h : ∀ y, ¬ P y) : sumOn m P f = 0 := by
  classical
  exact Finset.sum_eq_zero fun i _ => ite_eq_right (h _)

theorem sumOn_zero (h : ∀ y, P y → f y = 0) : sumOn m P f = 0 := by
  classical
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : P i
  · rw [ite_eq_left hi, h _ hi]
  · rw [ite_eq_right hi]

/-- One place only gives something. -/
theorem sumOn_single {r : ℕ} (hr : r < m) (h : P r)
    (h' : ∀ i : ℕ, i < m → i ≠ r → P i → f i = 0) : sumOn m P f = f r := by
  classical
  unfold sumOn
  rw [Finset.sum_eq_single r]
  · rw [ite_eq_left h]
  · intro i hi hir
    by_cases hP : P i
    · rw [ite_eq_left hP, h' i (Finset.mem_range.1 hi) hir hP]
    · rw [ite_eq_right hP]
  · exact fun h => absurd (Finset.mem_range.2 hr) h

theorem sumOn_dvd (hm : 0 < m) (hf : ∀ y y', (m : ℤ) ∣ y - y' → f y = f y') (r : ℤ) :
    sumOn m (fun y => (m : ℤ) ∣ y - r) f = f r := by
  have h := sumOn_shift (m := m) (P := fun y => (m : ℤ) ∣ y - r) (f := f)
    (fun y y' h h' => by convert Int.dvd_sub h' h using 1; ring) hf r
  rw [← h, sumOn_single (r := 0) hm (by simp)]
  · simp
  · intro i hi h0 h1
    rw [add_sub_cancel_right] at h1
    have := Int.le_of_dvd (by omega) h1
    omega

/-- A sum in three parts. -/
theorem sum_three {P₁ P₂ P₃ : ℤ → Prop} (h12 : ∀ y, P₁ y → ¬ P₂ y) (h13 : ∀ y, P₁ y → ¬ P₃ y)
    (h23 : ∀ y, P₂ y → ¬ P₃ y) (h0 : ∀ y, ¬ P₁ y → ¬ P₂ y → ¬ P₃ y → f y = 0) :
    ∑ i ∈ Finset.range m, f i = sumOn m P₁ f + sumOn m P₂ f + sumOn m P₃ f := by
  classical
  unfold sumOn
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : P₁ i
  · rw [ite_eq_left h1, ite_eq_right (h12 _ h1), ite_eq_right (h13 _ h1), add_zero, add_zero]
  by_cases h2 : P₂ i
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (h23 _ h2), zero_add, add_zero]
  by_cases h3 : P₃ i
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, zero_add, zero_add]
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, h0 _ h1 h2 h3]; rfl

end sums

/-- Numbers `u g` for the gaps, with `u g + u (g - 1)` given by three numbers `a`, `b`, `δ`. -/
theorem run_eq_zero {N Q R Y : ℕ} {a b δ : ℤ} {u : ℕ → ℤ} (hN : N % 2 = 1) (hQ : Q % 2 = 0)
    (Q0 : 0 < Q) (hR : R % 2 = 1) (QR : Q < R) (RN : R ≤ N) (hY : Y % 2 = 1) (Y1 : 1 < Y)
    (YN : Y < N) (YR : Y ≠ R) (u0 : u 0 = 0)
    (col : ∀ g, 1 ≤ g → g < N → u g + u (g - 1) + (if g = 1 then a else if g = Q then a + b
      else if g = R then b else if g = 0 ∨ g = Y then δ else 0) = 0)
    (colN : u (N - 1) + (if N = 1 then a else if N = Q then a + b
      else if N = R then b else if N = 0 ∨ N = Y then δ else 0) + δ = 0) :
    δ = 0 ∧ (a = 0 ∧ b = 0 ∨ u (Q - 1) = 0 ∧ u Q = 0 →
      (a = 0 ∧ b = 0) ∧ ∀ g < N, u g = 0) := by
  -- the numbers that are given, as a sum
  have w : ∀ g, 1 ≤ g → (if g = 1 then a else if g = Q then a + b else if g = R then b
      else if g = 0 ∨ g = Y then δ else 0) = (if g = 1 then a else 0) +
      (if g = Q then a + b else 0) + (if g = R then b else 0) + if g = Y then δ else 0 := by
    intro g h1
    by_cases e1 : g = 1
    · simp [e1, show 1 ≠ Q by omega, show 1 ≠ R by omega, show 1 ≠ Y by omega]
    by_cases e2 : g = Q
    · simp [e2, show Q ≠ 1 by omega, show Q ≠ R by omega, show Q ≠ Y by omega]
    by_cases e3 : g = R
    · simp [e3, show R ≠ 1 by omega, show R ≠ Q by omega, YR.symm]
    · simp [e1, e2, e3, show g ≠ 0 by omega]
  let I : ℕ → ℤ → ℕ → ℤ := fun T x g => if T ≤ g then x else 0
  have I1 : ∀ T x g, I T x (g + 1) = I T x g + if g + 1 = T then x else 0 := by
    intro T x g
    simp only [I]
    split_ifs <;> omega
  have hi : ∀ T x g, T ≤ g → I T x g = x := fun T x g h => ite_eq_left h
  have lo : ∀ T x g, g < T → I T x g = 0 := fun T x g h => ite_eq_right (by omega)
  have run : ∀ g, 1 ≤ g → g < N → (g % 2 = 0 → u g = a - I Q (a + b) g + I R b g + I Y δ g) ∧
      (g % 2 = 1 → -u g = a - I Q (a + b) g + I R b g + I Y δ g) := by
    intro g h1
    induction g, h1 using Nat.le_induction with
    | base =>
      intro h2
      have := col 1 le_rfl h2
      rw [Nat.sub_self, u0, ite_eq_left rfl] at this
      rw [lo Q _ _ (by omega), lo R _ _ (by omega), lo Y _ _ (by omega)]
      constructor
      · omega
      · intro _; linarith
    | succ g h1 ih =>
      intro h2
      have h3 := col (g + 1) (by omega) h2
      have h4 := ih (by omega)
      rw [Nat.add_sub_cancel, w _ (by omega), ite_eq_right (show ¬ g + 1 = 1 by omega)] at h3
      rw [I1, I1, I1]
      constructor
      · intro e
        have := h4.2 (by omega)
        rw [ite_eq_right (show ¬ g + 1 = R by omega), ite_eq_right (show ¬ g + 1 = Y by omega)]
          at h3 ⊢
        linarith
      · intro e
        have := h4.1 (by omega)
        rw [ite_eq_right (show ¬ g + 1 = Q by omega)] at h3 ⊢
        linarith
  have hδ : δ = 0 := by
    have h4 := (run (N - 1) (by omega) (by omega)).1 (by omega)
    rw [hi Q _ _ (by omega), hi Y _ _ (by omega)] at h4
    rw [w N (by omega), ite_eq_right (show ¬ N = 1 by omega), ite_eq_right (show ¬ N = Q by omega),
      ite_eq_right (show ¬ N = Y by omega)] at colN
    have h5 : I R b (N - 1) + (if N = R then b else 0) = b := by
      have := I1 R b (N - 1)
      rw [Nat.sub_add_cancel (by omega), hi R b N RN] at this
      exact this.symm
    linarith
  refine ⟨hδ, fun h => ?_⟩
  have hab : a = 0 ∧ b = 0 := by
    rcases h with h | ⟨e1, e2⟩
    · exact h
    have h4 := (run (Q - 1) (by omega) (by omega)).2 (by omega)
    have h5 := (run Q (by omega) (by omega)).1 hQ
    have z : ∀ g, I Y δ g = 0 := fun g => by simp [I, hδ]
    rw [lo Q _ _ (by omega), lo R _ _ (by omega), z] at h4
    rw [hi Q _ _ le_rfl, lo R _ _ QR, z] at h5
    constructor <;> linarith
  refine ⟨hab, fun g hg => ?_⟩
  rcases Nat.eq_zero_or_pos g with rfl | h1
  · exact u0
  have h4 := run g h1 hg
  simp only [I, hδ, hab.1, hab.2, add_zero, ite_self, sub_zero, neg_eq_zero] at h4
  rcases Nat.mod_two_eq_zero_or_one g with e | e
  exacts [h4.1 e, h4.2 e]

/-- The grid of `Grid.const'`, labelled. -/
structure Grid {α : Type*} (m k σ N Q R Y : ℕ) (h₀ h₁ h₂ h₃ c : ℤ) (B : ℕ → ℤ → Prop)
    (κ : ℕ → ℤ → α) : Prop where
  hm : 0 < m
  kk : 2 * k < m
  hσ : σ < 2
  hN : N % 2 = 1
  hQ : Q % 2 = 0
  Q0 : 0 < Q
  hR : R % 2 = 1
  QR : Q < R
  RN : R ≤ N
  hY : Y % 2 = 1
  Y1 : 1 < Y
  YN : Y < N
  YR : Y ≠ R
  hc : c % 2 = 0
  m2 : m % 2 = 0
  per : ∀ g y y', (m : ℤ) ∣ y - y' → κ g y = κ g y'
  perB : ∀ g y y', (m : ℤ) ∣ y - y' → B g y → B g y'
  B0 : ∀ y, ¬ B 0 y
  BN : ∀ y, ¬ B N y
  link : ∀ g < N, ∀ y, B g y → κ g y = κ (g + 1) y ∧ κ g (y + 1) = κ (g + 1) (y + 1)
  side : ∀ g y, B g y → ¬ B (g + 1) y
  one : ∀ g, 1 ≤ g → g < N → 1 ≤ k ∧ (g + 1 = Q ∨ g = Q) ∨ ∃ r, ∀ y, B g y ↔ (m : ℤ) ∣ y - r
  iso : 1 ≤ k → ∀ y, ¬ B (Q - 1) y ∧ ¬ B Q y
  last : ∀ y, B (N - 1) y → y % 2 = 1
  free : ∀ g y, Other m k σ Q R Y h₀ h₁ h₂ h₃ g y → ¬ B g y ∧ (1 ≤ g → ¬ B (g - 1) y)
  lastR : R = N → ∀ y, Blk m k (1 - σ) (y - h₂) → y % 2 = 1
  vert : ∀ g, 1 ≤ g → g < N → ∀ y, ¬ B g y → ¬ B (g - 1) y →
    ¬ Other m k σ Q R Y h₀ h₁ h₂ h₃ g y → κ g y = κ g (y + 1)
  vertN : ∀ y : ℤ, y % 2 = 1 → ¬ B (N - 1) y → ¬ Other m k σ Q R Y h₀ h₁ h₂ h₃ N y →
    κ N y = κ N (y + 1)
  vert0 : ∀ y : ℤ, y % 2 = 0 → ¬ (m : ℤ) ∣ y - 2 * k → κ 0 y = κ 0 (y + 1)
  zig : ∀ y, κ N y = κ 0 (y + c)
  blk0 : ∀ y, Blk m k σ y → κ 1 (h₀ + y) = κ Q (h₁ + y) ∧ κ 1 (h₀ + y + 1) = κ Q (h₁ + y + 1)
  blk1 : ∀ y, Blk m k (1 - σ) y → κ Q (h₁ + y) = κ R (h₂ + y) ∧
    κ Q (h₁ + y + 1) = κ R (h₂ + y + 1)
  lone : κ 0 (2 * k) = κ Y (h₃ + 2 * k) ∧ κ 0 (2 * k + 1) = κ Y (h₃ + 2 * k + 1)

namespace Grid

variable {m k σ N Q R Y : ℕ} {h₀ h₁ h₂ h₃ c : ℤ} {B : ℕ → ℤ → Prop} {κ : ℕ → ℤ → ℤ}
  (G : Grid m k σ N Q R Y h₀ h₁ h₂ h₃ c B κ)

/-- The change of the labelling along the edge of `s` at the height `y` of the column `g`. -/
def dif (κ : ℕ → ℤ → ℤ) (g : ℕ) (y : ℤ) : ℤ := κ g (y + 1) - κ g y

include G

theorem dif_per (g : ℕ) (y y' : ℤ) (h : (m : ℤ) ∣ y - y') : dif κ g y = dif κ g y' := by
  rw [dif, dif, G.per g _ _ h, G.per g (y + 1) (y' + 1) (by convert h using 1; ring)]

omit G in
theorem other_per (g : ℕ) (y y' : ℤ) (h : (m : ℤ) ∣ y - y')
    (h' : Other m k σ Q R Y h₀ h₁ h₂ h₃ g y) : Other m k σ Q R Y h₀ h₁ h₂ h₃ g y' := by
  have e : ∀ t : ℤ, (m : ℤ) ∣ y - t - (y' - t) := fun t => by convert h using 1; ring
  have e' : ∀ t : ℤ, (m : ℤ) ∣ y - t → (m : ℤ) ∣ y' - t := fun t h1 => by
    convert Int.dvd_sub h1 h using 1; ring
  exact h'.imp (And.imp_right (e' _)) (Or.imp (And.imp_right (Blk.per (e _)))
    (Or.imp (And.imp_right (Or.imp (Blk.per (e _)) (Blk.per (e _))))
      (Or.imp (And.imp_right (Blk.per (e _))) (And.imp_right (e' _)))))

theorem sum_dif (g : ℕ) : ∑ i ∈ Finset.range m, dif κ g i = 0 :=
  sum_change (per_of_dvd (G.per g)) 1

/-- What the second tour gives to the sum of each column. -/
theorem sum_other (g : ℕ) (hg : g ≤ N) :
    sumOn m (Other m k σ Q R Y h₀ h₁ h₂ h₃ g) (dif κ g) =
      if g = 1 then sumOn m (fun y => Blk m k σ (y - h₀)) (dif κ 1)
      else if g = Q then sumOn m (fun y => Blk m k σ (y - h₀)) (dif κ 1) +
        sumOn m (fun y => Blk m k (1 - σ) (y - h₂)) (dif κ R)
      else if g = R then sumOn m (fun y => Blk m k (1 - σ) (y - h₂)) (dif κ R)
      else if g = 0 ∨ g = Y then dif κ 0 (2 * k) else 0 := by
  have := G.hQ; have := G.Q0; have := G.hR; have := G.QR; have := G.hY; have := G.Y1; have := G.YR
  have hσ := G.hσ
  have pB : ∀ τ (t : ℤ) (y y' : ℤ), (m : ℤ) ∣ y - y' → Blk m k τ (y - t) → Blk m k τ (y' - t) :=
    fun τ t y y' h => Blk.per (by convert h using 1; ring)
  have dY : dif κ Y (h₃ + 2 * k) = dif κ 0 (2 * k) := by rw [dif, dif, ← G.lone.1, ← G.lone.2]
  split_ifs with h1 h2 h3 h4
  · subst h1
    exact sumOn_congr (fun y => ⟨fun h => by
      rcases h with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      exacts [by omega, h, by omega, by omega, by omega], fun h => Or.inr (Or.inl ⟨rfl, h⟩)⟩)
      fun _ _ => rfl
  · subst h2
    have e0 : sumOn m (fun y => Blk m k σ (y - h₀)) (dif κ 1) =
        sumOn m (fun y => Blk m k σ (y - h₁)) (dif κ g) := by
      rw [← sumOn_shift (pB σ h₀) (G.dif_per 1) h₀, ← sumOn_shift (pB σ h₁) (G.dif_per g) h₁]
      refine sumOn_congr (fun y => by simp only [add_sub_cancel_right]) fun y hy => ?_
      rw [add_sub_cancel_right] at hy
      have := G.blk0 y hy
      rw [dif, dif, add_comm y, add_comm y, this.1, this.2]
    have e1 : sumOn m (fun y => Blk m k (1 - σ) (y - h₂)) (dif κ R) =
        sumOn m (fun y => Blk m k (1 - σ) (y - h₁)) (dif κ g) := by
      rw [← sumOn_shift (pB _ h₂) (G.dif_per R) h₂, ← sumOn_shift (pB _ h₁) (G.dif_per g) h₁]
      refine sumOn_congr (fun y => by simp only [add_sub_cancel_right]) fun y hy => ?_
      rw [add_sub_cancel_right] at hy
      have := G.blk1 y hy
      rw [dif, dif, add_comm y, add_comm y, this.1, this.2]
    rw [e0, e1]
    classical
    unfold sumOn
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have iff : Other m k σ g R Y h₀ h₁ h₂ h₃ g i ↔
        Blk m k σ (i - h₁) ∨ Blk m k (1 - σ) (i - h₁) := ⟨fun h => by
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      exacts [by omega, by omega, h, by omega, by omega],
      fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))⟩
    have no : Blk m k σ (i - h₁) → ¬ Blk m k (1 - σ) (i - h₁) := by
      rintro ⟨j, a1, a2, a3⟩ ⟨j', b1, b2, b3⟩
      have := G.kk
      have := small (Int.dvd_sub a3 b3) (by omega) (by omega)
      omega
    by_cases a1 : Blk m k σ (i - h₁)
    · rw [ite_eq_left (iff.2 (Or.inl a1)), ite_eq_left a1, ite_eq_right (no a1), add_zero]
    by_cases a2 : Blk m k (1 - σ) (i - h₁)
    · rw [ite_eq_left (iff.2 (Or.inr a2)), ite_eq_right a1, ite_eq_left a2, zero_add]
    · rw [ite_eq_right (fun h => (iff.1 h).elim a1 a2), ite_eq_right a1, ite_eq_right a2, add_zero]
  · subst h3
    exact sumOn_congr (fun y => ⟨fun h => by
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
      exacts [by omega, by omega, by omega, h, by omega],
      fun h => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))⟩) fun _ _ => rfl
  · rcases h4 with rfl | rfl
    · rw [← sumOn_dvd G.hm (G.dif_per 0)]
      exact sumOn_congr (fun y => ⟨fun h => by
        rcases h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
        exacts [h, by omega, by omega, by omega, by omega], fun h => Or.inl ⟨rfl, h⟩⟩)
        fun _ _ => rfl
    · rw [← dY, ← sumOn_dvd G.hm (G.dif_per g)]
      exact sumOn_congr (fun y => ⟨fun h => by
        rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
        exacts [by omega, by omega, by omega, by omega, h],
        fun h => Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩)))⟩) fun _ _ => rfl
  · refine sumOn_none fun y h => ?_
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    exacts [h4 (Or.inl h), h1 h, h2 h, h3 h, h4 (Or.inr h)]

/-- **No change at the exchange beside the gap given away**, and none in sum elsewhere. -/
theorem balance : dif κ 0 (2 * k) = 0 ∧ sumOn m (fun y => Blk m k σ (y - h₀)) (dif κ 1) = 0 ∧
    sumOn m (fun y => Blk m k (1 - σ) (y - h₂)) (dif κ R) = 0 ∧
      ∀ g < N, sumOn m (B g) (dif κ g) = 0 := by
  have := G.hQ; have := G.Q0; have := G.hR; have := G.QR; have := G.RN; have := G.hY
  have := G.Y1; have := G.YN; have := G.YR; have := G.hN
  have so := G.sum_other
  set a := sumOn m (fun y => Blk m k σ (y - h₀)) (dif κ 1)
  set b := sumOn m (fun y => Blk m k (1 - σ) (y - h₂)) (dif κ R)
  set δ := dif κ 0 (2 * k)
  let u : ℕ → ℤ := fun g => sumOn m (B g) (dif κ g)
  have u0 : u 0 = 0 := sumOn_none G.B0
  have low : ∀ g, 1 ≤ g → g ≤ N → sumOn m (B (g - 1)) (dif κ g) = u (g - 1) := by
    intro g h1 h2
    refine sumOn_congr (fun _ => Iff.rfl) fun y hy => ?_
    have := G.link (g - 1) (by omega) y hy
    rw [Nat.sub_add_cancel h1] at this
    rw [dif, dif, this.1, this.2]
  have sd : ∀ g, 1 ≤ g → ∀ y, B g y → ¬ B (g - 1) y := fun g h1 y h h' => by
    have := G.side _ y h'
    rw [Nat.sub_add_cancel h1] at this
    exact this h
  have col : ∀ g, 1 ≤ g → g < N → u g + u (g - 1) +
      sumOn m (Other m k σ Q R Y h₀ h₁ h₂ h₃ g) (dif κ g) = 0 := by
    intro g h1 h2
    rw [← low g h1 h2.le, ← G.sum_dif g]
    exact (sum_three (sd g h1) (fun y h h' => (G.free g y h').1 h)
      (fun y h h' => (G.free g y h').2 h1 h)
      fun y a1 a2 a3 => sub_eq_zero.2 (G.vert g h1 h2 y a1 a2 a3).symm).symm
  have h2m : (2 : ℤ) ∣ m := by exact_mod_cast Nat.dvd_of_mod_eq_zero G.m2
  have hc := G.hc
  have oN : ∀ y, Other m k σ Q R Y h₀ h₁ h₂ h₃ N y → y % 2 = 1 := by
    rintro y (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, h'⟩ | ⟨h, -⟩)
    exacts [by omega, by omega, by omega, G.lastR h.symm y h', by omega]
  have colN : u (N - 1) + sumOn m (Other m k σ Q R Y h₀ h₁ h₂ h₃ N) (dif κ N) + δ = 0 := by
    have e : sumOn m (fun y => (m : ℤ) ∣ y + c - 2 * k) (dif κ N) = dif κ 0 (2 * k) := by
      rw [← sumOn_dvd G.hm (G.dif_per 0), ← sumOn_shift (fun y y' h h' => by
        convert Int.dvd_sub h' h using 1; ring) (G.dif_per 0) c]
      refine sumOn_congr (fun _ => Iff.rfl) fun y _ => ?_
      rw [dif, dif, G.zig, G.zig, add_right_comm]
    change _ + _ + dif κ 0 (2 * k) = 0
    rw [← e, ← low N (by omega) le_rfl, ← G.sum_dif N]
    refine (sum_three (fun y h h' => (G.free N y h').2 (by omega) h) (fun y h h' => ?_)
      (fun y h h' => ?_) fun y a1 a2 a3 => ?_).symm
    · have := G.last y h; have := h2m.trans h'; omega
    · have := oN y h; have := h2m.trans h'; omega
    · rw [dif, sub_eq_zero]
      rcases Int.emod_two_eq_zero_or_one y with h | h
      · rw [G.zig, G.zig, add_right_comm]
        exact (G.vert0 _ (by omega) a3).symm
      · exact (G.vertN y h a1 a2).symm
  obtain ⟨hδ, H⟩ := run_eq_zero (a := a) (b := b) (δ := δ) G.hN G.hQ G.Q0 G.hR G.QR G.RN G.hY G.Y1
    G.YN G.YR u0 (fun g h1 h2 => by rw [← so g h2.le]; exact col g h1 h2)
    (by rw [← so N le_rfl]; exact colN)
  have hab : a = 0 ∧ b = 0 := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      exact ⟨sumOn_none fun y ⟨j, h, _⟩ => by omega, sumOn_none fun y ⟨j, h, _⟩ => by omega⟩
    · exact (H (Or.inr ⟨sumOn_none fun y => (G.iso h y).1, sumOn_none fun y => (G.iso h y).2⟩)).1
  exact ⟨hδ, hab.1, hab.2, fun g hg => (H (Or.inl hab)).2 g hg⟩

/-- No change along any edge of `s`. -/
theorem dif_zero {g : ℕ} (hg : g ≤ N) (y : ℤ) : dif κ g y = 0 := by
  have := G.hQ; have := G.Q0; have := G.hR; have := G.QR; have := G.RN; have := G.hY
  have := G.Y1; have := G.YN; have := G.YR; have := G.hN; have := G.hc; have := G.hσ
  have := G.kk
  have h2m : (2 : ℤ) ∣ m := by exact_mod_cast Nat.dvd_of_mod_eq_zero G.m2
  obtain ⟨hδ, ha, hb, hu⟩ := G.balance
  -- the exchanges of the first tour
  have own : ∀ g < N, ∀ y, B g y → dif κ g y = 0 := by
    intro g hg y hy
    rcases Nat.eq_zero_or_pos g with rfl | h1
    · exact absurd hy (G.B0 y)
    rcases G.one g h1 hg with ⟨hk, rfl | rfl⟩ | ⟨r, hr⟩
    · exact absurd hy (G.iso hk y).1
    · exact absurd hy (G.iso hk y).2
    · have h := hu g hg
      rw [sumOn_congr hr fun _ _ => rfl, sumOn_dvd G.hm (G.dif_per g)] at h
      rw [G.dif_per g y r ((hr y).1 hy), h]
  have own' : ∀ g, 1 ≤ g → g ≤ N → ∀ y, B (g - 1) y → dif κ g y = 0 := by
    intro g h1 h2 y hy
    have h3 := own (g - 1) (by omega) y hy
    have h4 := G.link (g - 1) (by omega) y hy
    rw [Nat.sub_add_cancel h1] at h4
    rwa [dif, h4.1, h4.2] at h3
  -- the columns 1 to `N - 1`, off the block
  have off : ∀ g, 1 ≤ g → g < N → ∀ y, ¬ (g = 1 ∧ Blk m k σ (y - h₀)) →
      ¬ (g = Q ∧ (Blk m k σ (y - h₁) ∨ Blk m k (1 - σ) (y - h₁))) →
      ¬ (g = R ∧ Blk m k (1 - σ) (y - h₂)) → dif κ g y = 0 := by
    intro g h1 h2 y n1 n2 n3
    by_cases b1 : B g y
    · exact own g h2 y b1
    by_cases b2 : B (g - 1) y
    · exact own' g h1 h2.le y b2
    by_cases b3 : g = Y ∧ (m : ℤ) ∣ y - (h₃ + 2 * k)
    · obtain ⟨rfl, h⟩ := b3
      rw [G.dif_per g _ _ h, dif, ← G.lone.1, ← G.lone.2]; exact hδ
    · refine sub_eq_zero.2 (G.vert g h1 h2 y b1 b2 ?_).symm
      rintro (⟨h, -⟩ | h | h | h | h)
      exacts [by omega, n1 h, n2 h, n3 h, b3 h]
  have ev0 : ∀ y : ℤ, y % 2 = 0 → dif κ 0 y = 0 := by
    intro y hy
    by_cases h : (m : ℤ) ∣ y - 2 * k
    · rw [G.dif_per 0 _ _ h, hδ]
    · exact sub_eq_zero.2 (G.vert0 y hy h).symm
  have zg : ∀ y, dif κ N y = dif κ 0 (y + c) := fun y => by
    rw [dif, dif, G.zig, G.zig, add_right_comm]
  have offN : ∀ y, ¬ (N = R ∧ Blk m k (1 - σ) (y - h₂)) → dif κ N y = 0 := by
    intro y n3
    rcases Int.emod_two_eq_zero_or_one y with h | h
    · rw [zg]; exact ev0 _ (by omega)
    by_cases b2 : B (N - 1) y
    · exact own' N (by omega) le_rfl y b2
    · refine sub_eq_zero.2 (G.vertN y h b2 ?_).symm
      rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | h | ⟨h, -⟩)
      exacts [by omega, by omega, by omega, n3 h, by omega]
  have offR : ∀ y, ¬ Blk m k (1 - σ) (y - h₂) → dif κ R y = 0 := by
    intro y hy
    rcases Nat.lt_or_ge R N with h | h
    · exact off R (by omega) h y (by omega) (by omega) fun h => hy h.2
    · obtain rfl : R = N := by omega
      exact offN y fun h => hy h.2
  -- the block
  have parity : ∀ {τ : ℕ} {j : ℕ}, j < 2 * k → Blk m k τ (j : ℤ) → j % 2 = τ := by
    rintro τ j hj ⟨i, h1, h2, h3⟩
    have := small h3 (by omega) (by omega)
    omega
  have mem : ∀ {j : ℕ}, j < 2 * k → Blk m k (j % 2) (j : ℤ) := fun hj => ⟨_, hj, rfl, by simp⟩
  have lnk : ∀ j : ℕ, j < 2 * k → dif κ Q (h₁ + j) =
      if j % 2 = σ then dif κ 1 (h₀ + j) else dif κ R (h₂ + j) := by
    intro j hj
    have h := mem hj
    split_ifs with e
    · rw [e] at h
      have := G.blk0 _ h
      rw [dif, dif, this.1, this.2]
    · rw [show j % 2 = 1 - σ by omega] at h
      have := G.blk1 _ h
      rw [dif, dif, this.1, this.2]
  have inner : ∀ j : ℕ, 1 ≤ j → j + 1 < 2 * k → dif κ Q (h₁ + j) = 0 := by
    intro j h1 h2
    have p1 := mem (j := j - 1) (by omega)
    have p2 := mem (j := j + 1) (by omega)
    have c1 : ((j - 1 : ℕ) : ℤ) = j - 1 := by omega
    by_cases e : j % 2 = σ
    · rw [show (j - 1) % 2 = 1 - σ by omega] at p1
      rw [show (j + 1) % 2 = 1 - σ by omega] at p2
      have q1 := (G.blk1 _ p1).2
      have q2 := (G.blk1 _ p2).1
      have h := offR (h₂ + j) (by
        rw [add_sub_cancel_left]; intro h; have := parity (by omega) h; omega)
      rw [c1] at q1
      push_cast at q2
      rw [show h₁ + ((j : ℤ) - 1) + 1 = h₁ + j by ring,
        show h₂ + ((j : ℤ) - 1) + 1 = h₂ + j by ring] at q1
      rw [dif, add_assoc] at h ⊢
      rw [q1, q2]; exact h
    · rw [show (j - 1) % 2 = σ by omega] at p1
      rw [show (j + 1) % 2 = σ by omega] at p2
      have q1 := (G.blk0 _ p1).2
      have q2 := (G.blk0 _ p2).1
      have h := off 1 le_rfl (by omega) (h₀ + j) (by
        rw [add_sub_cancel_left]; rintro ⟨-, h⟩; have := parity (by omega) h; omega)
        (by omega) (by omega)
      rw [c1] at q1
      push_cast at q2
      rw [show h₁ + ((j : ℤ) - 1) + 1 = h₁ + j by ring,
        show h₀ + ((j : ℤ) - 1) + 1 = h₀ + j by ring] at q1
      rw [dif, add_assoc] at h ⊢
      rw [← q1, ← q2]; exact h
  have pB : ∀ τ (t : ℤ) (y y' : ℤ), (m : ℤ) ∣ y - y' → Blk m k τ (y - t) → Blk m k τ (y' - t) :=
    fun τ t y y' h => Blk.per (by convert h using 1; ring)
  -- the two ends of the block: one is alone in each half
  have ends : ∀ j : ℕ, j < 2 * k → dif κ Q (h₁ + j) = 0 := by
    intro j hj
    by_cases hi : 1 ≤ j ∧ j + 1 < 2 * k
    · exact inner j hi.1 hi.2
    rw [lnk j hj]
    have rest : ∀ i : ℕ, i < 2 * k → i % 2 = j % 2 → i ≠ j → dif κ Q (h₁ + i) = 0 :=
      fun i h1 h2 h3 => inner i (by omega) (by omega)
    split_ifs with e
    · rw [← sumOn_shift (pB σ h₀) (G.dif_per 1) h₀, sumOn_single (r := j) (by omega)
        (by rw [add_sub_cancel_right, ← e]; exact mem hj) (fun i h1 h2 h3 => ?_), add_comm] at ha
      · exact ha
      · rw [add_sub_cancel_right] at h3
        obtain ⟨i', a1, a2, a3⟩ := h3
        obtain rfl : i = i' := by have := small a3 (by omega) (by omega); omega
        have := rest i a1 (by omega) h2
        rwa [lnk i a1, ite_eq_left a2, add_comm] at this
    · rw [← sumOn_shift (pB _ h₂) (G.dif_per R) h₂, sumOn_single (r := j) (by omega)
        (by rw [add_sub_cancel_right, show 1 - σ = j % 2 by omega]; exact mem hj)
        (fun i h1 h2 h3 => ?_), add_comm] at hb
      · exact hb
      · rw [add_sub_cancel_right] at h3
        obtain ⟨i', a1, a2, a3⟩ := h3
        obtain rfl : i = i' := by have := small a3 (by omega) (by omega); omega
        have := rest i a1 (by omega) h2
        rwa [lnk i a1, ite_eq_right (by omega), add_comm] at this
  have at_blk : ∀ {τ g : ℕ} {t y : ℤ}, (∀ j : ℕ, j < 2 * k → j % 2 = τ → dif κ g (t + j) = 0) →
      Blk m k τ (y - t) → dif κ g y = 0 := by
    rintro τ g t y h ⟨j, a1, a2, a3⟩
    rw [G.dif_per g y (t + j) (by convert a3 using 1; ring), h j a1 a2]
  have b0 : ∀ y, Blk m k σ (y - h₀) → dif κ 1 y = 0 := fun y => at_blk fun j a1 a2 => by
    have := ends j a1; rwa [lnk j a1, ite_eq_left a2] at this
  have b2 : ∀ y, Blk m k (1 - σ) (y - h₂) → dif κ R y = 0 := fun y => at_blk fun j a1 a2 => by
    have := ends j a1; rwa [lnk j a1, ite_eq_right (by omega)] at this
  rcases Nat.eq_zero_or_pos g with rfl | h1
  · rcases Int.emod_two_eq_zero_or_one y with h | h
    · exact ev0 y h
    · have := zg (y - c)
      rw [sub_add_cancel] at this
      rw [← this]
      by_cases h' : N = R ∧ Blk m k (1 - σ) (y - c - h₂)
      · rw [h'.1]; exact b2 _ h'.2
      · exact offN _ h'
  rcases Nat.lt_or_ge g N with h2 | h2
  · by_cases n1 : g = 1 ∧ Blk m k σ (y - h₀)
    · rw [n1.1]; exact b0 y n1.2
    by_cases n2 : g = Q ∧ (Blk m k σ (y - h₁) ∨ Blk m k (1 - σ) (y - h₁))
    · obtain ⟨rfl, h | h⟩ := n2
      exacts [at_blk (fun j a1 _ => ends j a1) h, at_blk (fun j a1 _ => ends j a1) h]
    by_cases n3 : g = R ∧ Blk m k (1 - σ) (y - h₂)
    · rw [n3.1]; exact b2 y n3.2
    · exact off g h1 h2 y n1 n2 n3
  · obtain rfl : g = N := by omega
    by_cases n3 : g = R ∧ Blk m k (1 - σ) (y - h₂)
    · rw [n3.1]; exact b2 y n3.2
    · exact offN y n3

/-- **The columns are one.** -/
theorem const {g : ℕ} (hg : g ≤ N) (y : ℤ) : κ g y = κ 0 0 := by
  have := G.hQ; have := G.Q0; have := G.hR; have := G.QR; have := G.RN; have := G.hN
  have := G.hσ
  have flat : ∀ g ≤ N, ∀ y y', κ g y = κ g y' := by
    have h : ∀ g ≤ N, ∀ y, κ g y = κ g 0 := by
      intro g hg y
      have st : ∀ y, κ g (y + 1) = κ g y := fun y => sub_eq_zero.1 (G.dif_zero hg y)
      induction y using Int.induction_on with
      | zero => rfl
      | succ n ih => rw [st, ih]
      | pred n ih => rw [← st, sub_add_cancel, ih]
    exact fun g hg y y' => (h g hg y).trans (h g hg y').symm
  have next : ∀ g, 1 ≤ g → g < N → (1 ≤ k → g + 1 ≠ Q ∧ g ≠ Q) → κ g 0 = κ (g + 1) 0 := by
    intro g h1 h2 h3
    rcases G.one g h1 h2 with ⟨hk, h⟩ | ⟨r, hr⟩
    · have := h3 hk; omega
    · rw [flat g h2.le 0 r, flat (g + 1) h2 0 r]
      exact (G.link g h2 r ((hr r).2 (by simp))).1
  have run : ∀ lo hi, 1 ≤ lo → hi ≤ N → (1 ≤ k → hi < Q ∨ Q < lo) → ∀ g, lo ≤ g → g ≤ hi →
      κ g 0 = κ lo 0 := by
    intro lo hi h1 h2 h3 g h4
    induction g, h4 using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ g h4 ih =>
      intro h5
      rw [← next g (by omega) (by omega) fun hk => by have := h3 hk; omega, ih (by omega)]
  have z : κ N 0 = κ 0 0 := (G.zig 0).trans (flat 0 (by omega) _ _)
  rw [flat g hg y 0, ← z]
  rcases Nat.eq_zero_or_pos g with rfl | h1
  · exact z.symm
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rw [run 1 N le_rfl le_rfl (by omega) g h1 hg, run 1 N le_rfl le_rfl (by omega) N (by omega)
      le_rfl]
  have right : ∀ g, Q < g → g ≤ N → κ g 0 = κ N 0 := fun g h2 h3 => by
    rw [run (Q + 1) N (by omega) le_rfl (by omega) g h2 h3,
      run (Q + 1) N (by omega) le_rfl (by omega) N (by omega) le_rfl]
  have s0 : Blk m k σ (σ : ℤ) := ⟨σ, by omega, Nat.mod_eq_of_lt G.hσ, by simp⟩
  have s1 : Blk m k (1 - σ) ((1 - σ : ℕ) : ℤ) := ⟨1 - σ, by omega, by omega, by simp⟩
  have q1 : κ 1 0 = κ Q 0 := by
    rw [flat 1 (by omega) 0 (h₀ + σ), flat Q (by omega) 0 (h₁ + σ)]; exact (G.blk0 _ s0).1
  have q2 : κ Q 0 = κ R 0 := by
    rw [flat R (by omega) 0 (h₂ + (1 - σ : ℕ)), flat Q (by omega) 0 (h₁ + (1 - σ : ℕ))]
    exact (G.blk1 _ s1).1
  rcases lt_trichotomy g Q with h2 | rfl | h2
  · rw [run 1 (Q - 1) le_rfl (by omega) (by omega) g h1 (by omega), q1, q2, right R G.QR G.RN]
  · rw [q2, right R G.QR G.RN]
  · exact right g h2 hg

end Grid

open Classical in
/-- **The columns are one**, for labels of any kind. -/
theorem Grid.const' {α : Type*} {m k σ N Q R Y : ℕ} {h₀ h₁ h₂ h₃ c : ℤ} {B : ℕ → ℤ → Prop}
    {ρ : ℕ → ℤ → α} (G : Grid m k σ N Q R Y h₀ h₁ h₂ h₃ c B ρ) {g : ℕ} (hg : g ≤ N) (y : ℤ) :
    ρ g y = ρ 0 0 := by
  have H : Grid m k σ N Q R Y h₀ h₁ h₂ h₃ c B
      (fun g y => if ρ g y = ρ 0 0 then (1 : ℤ) else 0) :=
    { G with
      per := fun g y y' h => by simp only [G.per g y y' h]
      link := fun g hg y h => by
        have := G.link g hg y h; exact ⟨by simp only [this.1], by simp only [this.2]⟩
      vert := fun g h1 h2 y h3 h4 h5 => by simp only [G.vert g h1 h2 y h3 h4 h5]
      vertN := fun y h1 h2 h3 => by simp only [G.vertN y h1 h2 h3]
      vert0 := fun y h1 h2 => by simp only [G.vert0 y h1 h2]
      zig := fun y => by simp only [G.zig y]
      blk0 := fun y h => by
        have := G.blk0 y h; exact ⟨by simp only [this.1], by simp only [this.2]⟩
      blk1 := fun y h => by
        have := G.blk1 y h; exact ⟨by simp only [this.1], by simp only [this.2]⟩
      lone := ⟨by simp only [G.lone.1], by simp only [G.lone.2]⟩ }
  by_contra h
  have := H.const hg y
  simp only [h, ite_true, ite_false] at this
  omega

end LiftedTours
