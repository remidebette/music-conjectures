module

public import MusicConjectures.Paths.FibreLabels

/-!
# Three tours from one alternating square

Two Hamilton cycles of the quotient are lifted and both close at `0` or `a + b`. Take a square whose
edges are in turn on the first lifted tour (`x — y`, `x' — y'`) and on the second (`x' — x`,
`y' — y`). **`isHamiltonDecomposableInto_of_square`**: if the directions fit, there are three
Hamilton cycles. A run of switches makes one tour of the first colour, two switches leave two tours
of the second one, and an exchange of the four edges of the square joins these two and keeps the
first colour in one piece.
-/

@[expose] public section

namespace FibreSwitches

open SimpleGraph TurnBlocks Wheel

universe v

variable {A : Type v} [AddCommGroup A] {a b : A} {n m j : ℕ} {P P' : Equiv.Perm A}
  {f g : ℕ → Fin 4 → A} {h h' : Fin 4} {x y x' y' w w' : A}

theorem plus_comm : ∀ k l, plus k l = plus l k := by decide

theorem plus_assoc : ∀ k l v, plus k (plus l v) = plus (plus k l) v := by decide

theorem plus_swap : ∀ h v k, plus h (plus (plus h v) k) = plus (plus h v) (plus h k) := by decide

theorem Wheel.iterate (W : Wheel a b n P f h) (j i : ℕ) (k : Fin 4) :
    (P ^ j) (f i k) = f (i + j) k := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, W.step, Nat.add_assoc]

/-- A tour can be counted from any place, which gets any number. -/
theorem Wheel.exists_rotate (W : Wheel a b n P f h) {i : ℕ} (hi : i < n) (z : A) :
    ∃ f', Wheel a b n P f' h ∧ f' i 0 = z := by
  obtain ⟨j, hj, v, rfl⟩ := W.exists_at z
  let f' : ℕ → Fin 4 → A := fun l k => f (l + (j + n - i)) (plus (plus h v) k)
  refine ⟨f', ⟨W.pos, ?_, fun l k => ?_, fun l k => ?_, fun l k w => ?_⟩, ?_⟩
  · have h1 : Function.Bijective fun q : Fin n × Fin 4 => (q.1, plus (plus h v) q.2) :=
      ⟨fun p q e => by
        simp only [Prod.mk.injEq] at e
        refine Prod.ext e.1 ?_
        rw [← plus_twice (plus h v) p.2, e.2, plus_twice],
        fun q => ⟨(q.1, plus (plus h v) q.2), by simp only [plus_twice]⟩⟩
    have h2 := (P ^ (j + n - i)).bijective.comp (W.bij.comp h1)
    convert h2 using 2 with q
    exact (W.iterate _ _ _).symm
  · simp only [f']
    rw [show l + n + (j + n - i) = l + (j + n - i) + n by omega, W.turn, plus_swap]
  · simp only [f']
    rw [W.step, show l + (j + n - i) + 1 = l + 1 + (j + n - i) by omega]
  · simp only [f']
    rw [← W.add, plus_assoc, plus_assoc, plus_comm w]
  · simp only [f']
    rw [show i + (j + n - i) = j + n by omega, W.turn, plus_right_zero, plus_twice]

omit [AddCommGroup A] in
/-- Four edges and their four corners. `w` and `w'` are where the edges `x' — y'` and `y' — y`
leave. -/
theorem even_square [DecidableEq A] (d1 : x ≠ y) (d2 : x ≠ x') (d3 : x ≠ y') (d4 : y ≠ x')
    (d5 : y ≠ y') (d6 : x' ≠ y') (hy : P x = y) (hx' : P' x' = x)
    (hv : (w' = y' ∧ P' w' = y) ∨ (w' = y ∧ P' w' = y'))
    (hw : (w = x' ∧ P w = y') ∨ (w = y' ∧ P w = x')) (z : A) :
    (decide (z = x ∨ z = w)).toNat + (decide (P.symm z = x ∨ P.symm z = w)).toNat =
      (decide (z = x' ∨ z = w')).toNat + (decide (P'.symm z = x' ∨ P'.symm z = w')).toNat := by
  simp only [Equiv.symm_apply_eq, hy, hx']
  by_cases h1 : z = x <;> by_cases h2 : z = y <;> by_cases h3 : z = x' <;> by_cases h4 : z = y' <;>
    rcases hw with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rcases hv with ⟨rfl, e'⟩ | ⟨rfl, e'⟩ <;>
    rw [e, e'] <;> simp_all

/-- A choice of direction, at the four places of a fibre. -/
theorem Wheel.Side.spot {u : A → Bool} (s : Side a b P u) (z : A) (v : Fin 4) :
    u (z + spot a b v) = (u z ^^ (label true v ^^ label false v)) := by
  have h2 := s.along (z + FibreSwitches.along a b false) true
  rw [s.along z false, Bool.not_not, add_assoc] at h2
  fin_cases v
  exacts [(congrArg u (add_zero z)).trans (Bool.xor_false _).symm,
    (s.along z false).trans (Bool.xor_true _).symm, (s.along z true).trans (Bool.xor_true _).symm,
    h2.trans (Bool.xor_false _).symm]

/-- The theorem, once the switches are chosen. -/
theorem of_labels [Finite A] {G : SimpleGraph A} {Q : Equiv.Perm A} {τ : ℕ → Bool}
    {d t₁ l₁ t₂ l₂ : Bool} {k : Fin 4} (B : Beside n m f g h' τ (both j t₁ l₁ t₂ l₂))
    (W : Wheel a b n P f h) (W' : Wheel a b n P' g h') (hn : 3 ≤ n) (hm : m < n) (odd : m % 2 = 1)
    (last : (!τ (m - 1)) = (label false h ^^ τ 0)) (j0 : 0 < j) (jn : j < n)
    (C : Cut h' d t₁ l₁ t₂ l₂ k) (ha : a + a = 0) (hb : b + b = 0) (ab : a ≠ b)
    (turn : ∀ y, (Q y = y + a ∧ Q.symm y = y + b) ∨ (Q y = y + b ∧ Q.symm y = y + a))
    (hG : ∀ x y, G.Adj x y ↔ ∃ m, y = move ![P, P', Q] x m)
    (inj : ∀ x, Function.Injective (move ![P, P', Q] x)) {u u' : A → Bool} (s : Side a b P u)
    (s' : Side a b P' u') (gx : g 0 k = x) (gy : g j (plus (turnBy d) k) = y)
    (d1 : x ≠ y) (d2 : x ≠ x') (d3 : x ≠ y') (d4 : y ≠ x') (d5 : y ≠ y') (d6 : x' ≠ y')
    (hy : P x = y) (hx' : P' x' = x)
    (hv : (w' = y' ∧ P' w' = y) ∨ (w' = y ∧ P' w' = y'))
    (hw : (w = x' ∧ P w = y' ∧ u w = u x) ∨ (w = y' ∧ P w = x' ∧ u w ≠ u x))
    (m1 : ∀ t, W.mark (run m τ) t x = false) (m2 : ∀ t, W.mark (run m τ) t w = false)
    (m3 : ∀ t, W'.mark (both j t₁ l₁ t₂ l₂) t x' = false)
    (m4 : ∀ t, W'.mark (both j t₁ l₁ t₂ l₂) t w' = false) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  classical
  have fit := B.fits W W' hn hm W.comm W'.comm
  have xw : x ≠ w := by
    rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [d2, d3]
  have xw' : x' ≠ w' := by
    rcases hv with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [d6, d4.symm]
  refine isHamiltonDecomposableInto_of_exchange (P := ![P, P'])
    (e := ![W.mark (run m τ), W'.mark (both j t₁ l₁ t₂ l₂)])
    (s := ![fun z => decide (z = x ∨ z = w), fun z => decide (z = x' ∨ z = w')])
    ha hb ab turn hG inj fit (Fin.forall_fin_two.2 ⟨fun z h1 => ?_, fun z h1 => ?_⟩)
    (even_square d1 d2 d3 d4 d5 d6 hy hx' hv (hw.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1,
        h.2.1⟩))
    (Fin.forall_fin_two.2 ⟨fun F h1 h2 h3 h4 => ?_, fun F h1 h2 h3 h4 => ?_⟩) (B.fibre W W' hm)
  · change (W.mark (run m τ) false z || W.mark (run m τ) true z) = false
    rcases of_decide_eq_true h1 with rfl | rfl
    exacts [by rw [m1, m1]; rfl, by rw [m2, m2]; rfl]
  · change (W'.mark (both j t₁ l₁ t₂ l₂) false z || W'.mark (both j t₁ l₁ t₂ l₂) true z) = false
    rcases of_decide_eq_true h1 with rfl | rfl
    exacts [by rw [m3, m3]; rfl, by rw [m4, m4]; rfl]
  · have e1 : F x = F x' := hx' ▸ h2 x' (decide_eq_true (Or.inl rfl))
    have e2 : F y = F y' := by
      have := h2 w' (decide_eq_true (Or.inr rfl))
      rcases hv with ⟨rfl, h5⟩ | ⟨rfl, h5⟩
      exacts [h5 ▸ this, (h5 ▸ this).symm]
    have K : W.Keeps (run m τ) F := by
      refine Keeps.of_exchange ha hb (fit.out 0) s xw m1 m2 (fun z h5 h6 h7 h8 =>
        h1 z (decide_eq_false (not_or.2 ⟨h5, h6⟩)) h7 h8) h3 h4 (Or.inl ?_)
      simp only [start, finish, hy]
      rcases hw with ⟨rfl, h5, h6⟩ | ⟨rfl, h5, h6⟩
      · rw [h5, h6]
        cases u x <;> exact ⟨by first | exact e1 | exact e2, by first | exact e1 | exact e2⟩
      · rw [h5, show u w = !u x by revert h6; cases u w <;> cases u x <;> decide]
        cases u x <;> exact ⟨by first | exact e1 | exact e2, by first | exact e1 | exact e2⟩
    exact K.one_long hm.le odd last
  · have e1 : F y = F x := hy ▸ h2 x (decide_eq_true (Or.inl rfl))
    obtain ⟨G', K', ne⟩ := W'.exists_cut j0 jn C
    have K : W'.Keeps (both j t₁ l₁ t₂ l₂) F := by
      refine Keeps.of_exchange ha hb (fit.out 1) s' xw' m3 m4 (fun z h5 h6 h7 h8 =>
        h1 z (decide_eq_false (not_or.2 ⟨h5, h6⟩)) h7 h8) h3 h4 (Or.inr ⟨G', K', fun e => ne ?_⟩)
      rw [gx, gy, ← hx', K'.go _ (m3 _) (m3 _), e]
      rcases hv with ⟨rfl, h5⟩ | ⟨rfl, -⟩
      exacts [by rw [← h5, K'.go _ (m4 _) (m4 _)], rfl]
    exact K.of_cut j0 jn C (by rw [gx, gy, e1])

/-- The two switches of the second tour, one at each of the two fibres `x`, `y` that the run leaves
out. -/
theorem beside_two (W : Wheel a b n P f h) (W' : Wheel a b n P' g h') (large : 8 ≤ n)
    {τ : ℕ → Bool} {d t₁ l₁ t₂ l₂ : Bool} {i₁ i₂ : ℕ} {κ₁ κ₂ : Fin 4} (gx : g 0 0 = x)
    (fx : f (n - 2) 0 = x) (ys : ∀ v, f (n - 1) v = y + spot a b v) (gy : y = g j (turnBy d))
    (j0 : j ≠ 0) (jn : j < n) (hi₁ : i₁ < n) (e₁ : g 1 0 = f i₁ κ₁) (hi₂ : i₂ < n)
    (e₂ : g (j + 1) 0 = f i₂ κ₂) (f1 : Free (n - 3) τ i₁ κ₁ t₁ l₁) (f2 : Free (n - 3) τ i₂ κ₂ t₂ l₂)
    (diff : t₁ = t₂ → l₁ ≠ l₂ ∧ h' = 0) :
    Beside n (n - 3) f g h' τ (both j t₁ l₁ t₂ l₂) := by
  have D_ : ∀ {i t l}, both j t₁ l₁ t₂ l₂ i t l = true →
      (i = 0 ∧ t = t₁ ∧ l = l₁) ∨ (i = j ∧ t = t₂ ∧ l = l₂) := fun h1 => of_decide_eq_true h1
  have out : ∀ i < n, ¬ Near f (n - 3) (g i 0) ↔ i = 0 ∨ i = j := by
    intro i hi
    constructor
    · intro h1
      obtain ⟨l, h2, h3, k, h4⟩ := (near_or W (g i 0)).resolve_left h1
      obtain rfl | rfl : l = n - 2 ∨ l = n - 1 := by omega
      · refine Or.inl (pass_unique W W' hi W'.pos h4 (k' := 0) ?_)
        rw [gx, fx]
      · refine Or.inr (pass_unique W W' hi jn h4 (k' := turnBy d) ?_)
        rw [ys, gy, ← W'.add, plus_self]
    · rintro (rfl | rfl) ⟨l, h2, k, h4⟩
      · rw [gx, ← fx] at h4
        have := (fibre_eq W (by omega) (by omega) h4).1
        omega
      · have h5 : g i 0 = f (n - 1) (turnBy d) := by rw [ys, gy, ← W'.add, plus_self]
        have := (fibre_eq W (by omega) (by omega) (h5.symm.trans h4)).1
        omega
  refine ⟨fun i hi h1 t l => ?_, fun i hi h1 => ?_, fun i hi t l h1 i' hi' k h2 p hp h3 h4 => ?_,
    fun i hi i' hi' t l h1 h2 => ?_, fun i hi i' hi' t l h1 h2 => ?_⟩
  · by_contra h2
    rw [Bool.not_eq_false] at h2
    exact (out i hi).2 ((D_ h2).imp (fun h => h.1) fun h => h.1) h1
  · rcases (out i hi).1 h1 with rfl | rfl
    · exact ⟨t₁, l₁, fun t l => by simp [both, j0.symm]⟩
    · exact ⟨t₂, l₂, fun t l => by simp [both, j0]⟩
  · rcases D_ h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := fibre_eq W (by omega) hi₁ (h2.symm.trans e₁)
      exact f1 p hp h3 h4
    · obtain ⟨rfl, rfl⟩ := fibre_eq W (by omega) hi₂ (h2.symm.trans e₂)
      exact f2 p hp h3 h4
  · rcases D_ h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases D_ h2 with ⟨rfl, h3, h4⟩ | ⟨rfl, h3, h4⟩
    exacts [rfl, absurd h4 (diff h3).1, absurd h4.symm (diff h3.symm).1, rfl]
  · rcases D_ h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases D_ h2 with ⟨rfl, h3, h4⟩ | ⟨rfl, h3, h4⟩
    · rfl
    · obtain ⟨h5, rfl⟩ := diff h3
      rw [show label t 0 = false by cases t <;> rfl, Bool.false_xor] at h4
      exact absurd h4 h5
    · obtain ⟨h5, rfl⟩ := diff h3.symm
      rw [show label t 0 = false by cases t <;> rfl, Bool.false_xor] at h4
      exact absurd h4.symm h5
    · rfl

/-- The two tours counted from `x`, which is at the place `n - 2` of the first one and at the place
`0` of the second one. Then `y`, with the other direction, is one step along `a` or `b` beside the
place `j`. -/
theorem exists_frame (W : Wheel a b n P f h) (W' : Wheel a b n P' g h') (hn : 3 ≤ n)
    {u' : A → Bool} (s' : Side a b P' u') (hy : P x = y) (ne : u' x ≠ u' y) :
    ∃ (f g : ℕ → Fin 4 → A) (j : ℕ) (d : Bool), Wheel a b n P f h ∧ Wheel a b n P' g h' ∧
      f (n - 2) 0 = x ∧ (∀ v, f (n - 1) v = y + spot a b v) ∧ g 0 0 = x ∧
      y = g j (turnBy d) ∧ j ≠ 0 ∧ j < n := by
  obtain ⟨f, W, fx⟩ := W.exists_rotate (i := n - 2) (by omega) x
  obtain ⟨g, W', gx⟩ := W'.exists_rotate W'.pos x
  have fy : f (n - 1) 0 = y := by rw [← hy, ← fx, W.step]; congr 1; omega
  -- the place of `y` on the second tour
  obtain ⟨j, jn, ky, gy⟩ := W'.exists_at y
  have side : ∀ i k, u' (g i k) = (u' x ^^ (label true k ^^ label false k)) := by
    intro i
    induction i with
    | zero =>
      intro k
      rw [← plus_right_zero k, W'.add, s'.spot, gx, plus_right_zero]
    | succ i ih => exact fun k => by rw [← W'.step, s'.go, ih]
  obtain ⟨d, rfl⟩ : ∃ d, ky = turnBy d := by
    have h1 := side j ky
    rw [← gy] at h1
    have h2 : (label true ky ^^ label false ky) = true := by
      by_contra h2
      rw [Bool.not_eq_true] at h2
      rw [h2, Bool.xor_false] at h1
      exact ne h1.symm
    revert h2
    generalize ky = v
    revert v
    decide
  refine ⟨f, g, j, d, W, W', fx, fun v => by rw [← fy, ← W.add, plus_right_zero], gx, gy, ?_, jn⟩
  rintro rfl
  have := (fibre_eq W (i := n - 1) (j := n - 2) (k := 0) (l := turnBy d) (by omega) (by omega) (by
    rw [fy, gy, ← plus_right_zero (turnBy d), W'.add, W.add, gx, fx])).1
  omega

/-- **Three tours from one alternating square.** `x — y` and `x' — y'` are on the first tour,
`x' — x` and `y' — y` on the second one, both in the same direction. The two other conditions are on
the directions `u`, `u'` along the two tours. -/
theorem isHamiltonDecomposableInto_of_square [Finite A] {G : SimpleGraph A} {Q : Equiv.Perm A}
    (W : Wheel a b n P f h) (W' : Wheel a b n P' g h') (even : n % 2 = 0) (large : 8 ≤ n)
    (hh' : h' = 0 ∨ h' = 3) (ha : a + a = 0) (hb : b + b = 0) (ab : a ≠ b)
    (turn : ∀ y, (Q y = y + a ∧ Q.symm y = y + b) ∨ (Q y = y + b ∧ Q.symm y = y + a))
    (hG : ∀ x y, G.Adj x y ↔ ∃ m, y = move ![P, P', Q] x m)
    (inj : ∀ x, Function.Injective (move ![P, P', Q] x)) {u u' : A → Bool} (s : Side a b P u)
    (s' : Side a b P' u') (hy : P x = y) (hx' : P' x' = x) (hy' : P' y' = y)
    (hw : (P x' = y' ∧ u x' = u x) ∨ (P y' = x' ∧ u y' ≠ u x)) (ne : u' x ≠ u' y)
    (c1 : ∀ v, y' ≠ x + spot a b v) (c2 : ∀ v, x' ≠ y + spot a b v)
    (c3 : ∀ v, P' x ≠ y + spot a b v) (c4 : ∀ v, P' y ≠ x + spot a b v) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  obtain ⟨w, hw⟩ : ∃ w, (w = x' ∧ P w = y' ∧ u w = u x) ∨ (w = y' ∧ P w = x' ∧ u w ≠ u x) := by
    rcases hw with h1 | h1
    exacts [⟨x', Or.inl ⟨rfl, h1⟩⟩, ⟨y', Or.inr ⟨rfl, h1⟩⟩]
  clear * - W W' even large hh' ha hb ab turn hG inj s s' hy hx' hy' hw ne c1 c2 c3 c4
  obtain ⟨f, g, j, d, W, W', fx, ys, gx, gy, j0, jn⟩ := exists_frame W W' (by omega) s' hy ne
  have back0 : ∀ v, g (n - 1) (plus h' v) = x' + spot a b v := fun v => by
    apply P'.injective
    rw [W'.step, W'.comm, hx', show n - 1 + 1 = 0 + n by omega, W'.turn, plus_twice, ← gx, ← W'.add,
      plus_right_zero]
  have backj : ∀ v, g (j - 1) (plus v (turnBy d)) = y' + spot a b v := fun v => by
    apply P'.injective
    rw [W'.step, W'.comm, hy', show j - 1 + 1 = j by omega, W'.add, gy]
  have j1 : j ≠ 1 := by
    rintro rfl
    refine c3 (turnBy d) ?_
    rw [gy, ← W'.add, plus_self, ← gx, W'.step]
  have jl : j ≠ n - 1 := by
    rintro rfl
    refine c4 (plus h' (turnBy d)) ?_
    rw [gy, W'.step, show n - 1 + 1 = 0 + n by omega, W'.turn, ← gx, ← W'.add, plus_right_zero]
  -- the fibres where the two switches arrive
  obtain ⟨i₁, hi₁, κ₁, e₁⟩ := W.exists_at (g 1 0)
  obtain ⟨i₂, hi₂, κ₂, e₂⟩ := W.exists_at (g (j + 1) 0)
  have i12 : i₁ ≠ i₂ := by
    rintro rfl
    have h1 : g (0 + 1) 0 = g (j + 1) (plus κ₂ κ₁) := by
      rw [← plus_right_zero (plus κ₂ κ₁), W'.add, e₂, ← W.add, plus_diff, ← e₁]
    rw [← W'.step, ← W'.step] at h1
    exact j0 (fibre_eq W' W'.pos jn (P'.injective h1)).1.symm
  -- the other edge of the square on the first tour
  obtain ⟨q, hq, κ, ew⟩ := W.exists_at w
  have xs : ∀ v, f (n - 2) v = x + spot a b v := fun v => by rw [← fx, ← W.add, plus_right_zero]
  have x'x : ∀ v, x' ≠ x + spot a b v := fun v e => by
    have h1 := back0 v
    rw [e, add_assoc, ← spot_plus ha hb, plus_self, show x + spot a b 0 = x from add_zero x, ← gx]
        at h1
    have := (fibre_eq W' (by omega) W'.pos h1).1
    omega
  have y'y : ∀ v, y' ≠ y + spot a b v := fun v e => by
    have h1 := backj v
    rw [e, add_assoc, ← spot_plus ha hb, plus_self, show y + spot a b 0 = y from add_zero y, gy]
        at h1
    have := (fibre_eq W' (by omega) jn h1).1
    omega
  have qm : q < n - 3 := by
    have w1 : ∀ v, w ≠ x + spot a b v := by
      rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [x'x, c1]
    have w2 : ∀ v, w ≠ y + spot a b v := by
      rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [c2, y'y]
    have w3 : ∀ v, P w ≠ x + spot a b v := by
      rcases hw with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ <;> rw [h1]
      exacts [c1, x'x]
    have h1 : q ≠ n - 2 := by rintro rfl; exact w1 κ (ew.trans (xs κ))
    have h2 : q ≠ n - 1 := by rintro rfl; exact w2 κ (ew.trans (ys κ))
    have h3 : q ≠ n - 3 := by
      rintro rfl
      refine w3 κ ?_
      rw [ew, W.step, ← xs]
      congr 1
      omega
    omega
  obtain ⟨τ, t₁, l₁, t₂, l₂, v, C, last, f1, f2, free, diff⟩ := exists_labels (m := n - 3) (h := h')
    (by omega) (by omega) i12 qm κ₁ κ₂ κ 0 hh' d (label false h)
  rw [plus_right_zero] at C
  have B := beside_two W W' large gx fx ys gy j0 jn hi₁ e₁ hi₂ e₂ f1 f2 diff
  have uv : ∀ z z', u z = u z' → u (z + spot a b v) = u (z' + spot a b v) := fun z z' e => by
    rw [s.spot, s.spot, e]
  have uv' : ∀ z z', u z ≠ u z' → u (z + spot a b v) ≠ u (z' + spot a b v) := fun z z' e e' => by
    have h1 := s.along z' false
    have h2 := uv z (z' + along a b false) (by
      rw [h1]; revert e; cases u z <;> cases u z' <;> decide)
    rw [add_right_comm, s.along, e'] at h2
    revert h2
    cases u (z' + spot a b v) <;> decide
  have cancel : ∀ {z z' : A}, z ≠ z' → z + spot a b v ≠ z' + spot a b v := fun e e' =>
    e (add_right_cancel e')
  have zero : ∀ z : A, z + spot a b 0 = z := fun z => add_zero z
  have xy : x ≠ y := fun e => ne (by rw [e])
  refine of_labels (x := x + spot a b v) (y := y + spot a b v) (x' := x' + spot a b v)
    (y' := y' + spot a b v) (w := w + spot a b v) (w' := y' + spot a b v) B W W' (by omega)
    (by omega) (by omega) last (by omega) jn C ha hb ab turn hG inj s s' ?_ ?_ (cancel xy)
    (cancel fun e => x'x 0 ?_) (cancel fun e => c1 0 ?_) (cancel fun e => c2 0 ?_)
    (cancel fun e => y'y 0 ?_) (cancel fun e => ?_)
    ?_ ?_ ?_ ?_ (fun t => ?_) (fun t => ?_) (fun t => ?_) fun t => ?_
  · rw [← gx, ← W'.add, plus_right_zero]
  · rw [gy, ← W'.add, plus_comm]
  · rw [zero, e]
  · rw [zero, e]
  · rw [zero, e]
  · rw [zero, e]
  · exact xy (by rw [← hx', ← hy', e])
  · rw [W.comm, hy]
  · rw [W'.comm, hx']
  · exact Or.inl ⟨rfl, by rw [W'.comm, hy']⟩
  · rcases hw with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
    · exact Or.inl ⟨rfl, by rw [W.comm, h1], uv _ _ h2⟩
    · exact Or.inr ⟨rfl, by rw [W.comm, h1], uv' _ _ h2⟩
  · rw [← xs, W.mark_at _ (by omega)]
    simp only [run, decide_eq_false_iff_not, not_and]
    omega
  · rw [ew, ← W.add, W.mark_at _ hq]
    simp only [run, decide_eq_false_iff_not, not_and]
    rintro - rfl
    exact free
  · rw [← back0, W'.mark_at _ (by omega)]
    simp only [both, decide_eq_false_iff_not]
    omega
  · rw [← backj, W'.mark_at _ (by omega)]
    simp only [both, decide_eq_false_iff_not]
    omega

end FibreSwitches
