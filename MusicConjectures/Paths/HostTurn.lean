module

public import MusicConjectures.Paths.HostLayers

/-!
# A long cycle that joins the layers: two trades a whole turn apart

`HostLayers.lean` closes the gaps between the layers two by two. When their number is odd, one gap
is left. This file closes the first gap for both colours of the layers: one trade near `x`, for one
colour, and one near `x + m a`, for the other, where `m` is the number of layers.

* `Strands.One.slide`: an exchange can be moved along whole strands.
* `exists_two_steps`: two ways to share four steps between two colours leave a choice of two steps
  that suits both orders of the two trades.
* `Core.turn`: the first gap is closed for both colours, with the host in one piece.
* **`Core.line`**: a line of any number of layers, with enough room in each.
-/

@[expose] public section

namespace Strands

variable {A : Type*} [DecidableEq A] {π : Equiv.Perm A} {σ : A × Bool → A × Bool} {a b : A}

/-- **An exchange moved up by one strand** leaves one tour if it did before. -/
theorem One.slide (hj : Joining σ) (h : One π (exch σ a b)) (hab : a ≠ b)
    (wa : Whole σ a ∧ Whole σ (π a)) (wb : Whole σ b ∧ Whole σ (π b)) (s1 : π a ≠ a)
    (s2 : π a ≠ b) (s3 : π b ≠ a) (s4 : π b ≠ b) :
    One π (exch σ (π a) (π b)) := by
  intro P hP
  have hab' : π a ≠ π b := fun h => hab (π.injective h)
  have m : ∀ x, P (π x, false) = P (x, true) := fun x => hP.1 (x, true)
  have p1 : P (a, true) = P (a, false) := by
    have := hP.2 (a, false)
    rwa [exch_of_ne s1.symm s3.symm, wa.1] at this
  have p2 : P (b, true) = P (b, false) := by
    have := hP.2 (b, false)
    rwa [exch_of_ne s2.symm s4.symm, wb.1] at this
  have p3 : ∀ β, P (π b, β) = P (π a, β) := fun β => by
    have := hP.2 (π a, β); rwa [exch_left] at this
  -- the middle ends change sides
  let R : A × Bool → Bool := fun e =>
    if e = (a, true) ∨ e = (b, true) ∨ e = (π a, false) ∨ e = (π b, false) then P (π a, true)
    else P e
  have hR : Inv π (exch σ a b) R := by
    constructor
    · rintro ⟨x, _ | _⟩
      · have : tie π (x, false) = (π.symm x, true) := rfl
        have h := hP.1 (x, false)
        rw [this] at h ⊢
        simp only [R, Prod.mk.injEq, and_true, Bool.false_eq_true, and_false, or_false, false_or,
          reduceCtorEq, Equiv.symm_apply_eq, h]
      · have : tie π (x, true) = (π x, false) := rfl
        have h := hP.1 (x, true)
        rw [this] at h ⊢
        simp only [R, Prod.mk.injEq, and_true, Bool.false_eq_true, and_false, or_false, false_or,
          reduceCtorEq, π.injective.eq_iff, h]
    · rintro ⟨x, β⟩
      have low : P (b, false) = P (a, false) := by
        rw [← p2, ← m, p3, m, p1]
      have q3 := p3 true
      by_cases h1 : x = a
      · subst h1
        rw [exch_left]
        cases β <;> simp [R, s1.symm, s2.symm, s3.symm, s4.symm, low]
      by_cases h2 : x = b
      · subst h2
        rw [exch_right hab]
        cases β <;> simp [R, s1.symm, s2.symm, s3.symm, s4.symm, low]
      rw [exch_of_ne (e := (x, β)) h1 h2]
      by_cases h3 : x = π a
      · subst h3
        rw [wa.2]
        cases β <;> simp [R, s1, s2]
      by_cases h4 : x = π b
      · subst h4
        rw [wb.2]
        cases β <;> simp [R, s3, s4, q3]
      have old := hP.2 (x, β)
      rw [exch_of_ne (e := (x, β)) h3 h4] at old
      have off : ∀ e : A × Bool, e.1 ≠ a → e.1 ≠ b → e.1 ≠ π a → e.1 ≠ π b → R e = P e := by
        rintro ⟨y, γ⟩ g1 g2 g3 g4
        simp only at g1 g2 g3 g4
        simp [R, g1, g2, g3, g4]
      rw [off _ (hj.fst_ne wa.1 h1) (hj.fst_ne wb.1 h2) (hj.fst_ne wa.2 h3) (hj.fst_ne wb.2 h4),
        off _ h1 h2 h3 h4, old]
  have all := h R hR
  have top : P (a, false) = P (π a, true) := by
    have := all (a, false) (π a, true)
    simpa [R, hab, s1, s2, s1.symm, s3.symm] using this
  have same : ∀ e, R e = P e := by
    intro e
    by_cases h : e = (a, true) ∨ e = (b, true) ∨ e = (π a, false) ∨ e = (π b, false)
    · simp only [R, h, ite_true]
      rcases h with rfl | rfl | rfl | rfl
      · rw [p1, top]
      · rw [← m b, p3, m a, p1, top]
      · rw [m a, p1, top]
      · rw [p3, m a, p1, top]
    · simp only [R, h, ite_false]
  exact fun e e' => by rw [← same e, ← same e']; exact all e e'

end Strands

namespace HostLayers

open SimpleGraph EdgeColours Strands

variable {A ι : Type*} [AddCommGroup A] [DecidableEq A] {G : SimpleGraph A} {κ₀ κ : Sym2 A → ι}
  {p q r : ι} {Q : Set ι} {a x : A} {m : ℕ} {ℓ : A → ℕ} {U : Finset A}
  {σ : A × Bool → A × Bool} {F W : Finset A} {n : ι → ℕ} {X : ι → SimpleGraph A}

/-- Two colours share four steps in two ways, `0, 1` with `2, 3` and `i, j` with `k, l`: two of the
steps have different colours, one read in the first way and the other in the second, both ways
round. -/
theorem exists_two_steps : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ∃ f h : Fin 4, f ≠ h ∧ ((f < 2 ∧ (h = k ∨ h = l)) ∨ (2 ≤ f ∧ (h = i ∨ h = j))) ∧
      ((h < 2 ∧ (f = k ∨ f = l)) ∨ (2 ≤ h ∧ (f = i ∨ f = j))) := by
  decide

/-- The choice of two steps at `x` and at `y`. -/
theorem exists_steps (B : Setting G κ₀ p {q, r} a m ℓ U) (hqr : q ≠ r) (hU : U.card ≤ 4) (x y : A) :
    ∃ f ∈ U, ∃ h ∈ U, f ≠ h ∧ (∃ s t, ((s = q ∧ t = r) ∨ (s = r ∧ t = q)) ∧
        (part G κ₀ s).Adj x (x + f) ∧ (part G κ₀ t).Adj y (y + h)) ∧
      ∃ s t, ((s = q ∧ t = r) ∨ (s = r ∧ t = q)) ∧
        (part G κ₀ s).Adj x (x + h) ∧ (part G κ₀ t).Adj y (y + f) := by
  -- the four steps in their colours at a point
  have four : ∀ x, ∃ e : Fin 4 → A, Function.Injective e ∧ (∀ i, e i ∈ U) ∧
      (∀ i < 2, (part G κ₀ q).Adj x (x + e i)) ∧ ∀ i, 2 ≤ i → (part G κ₀ r).Adj x (x + e i) := by
    intro x
    obtain ⟨f, hf, h, hh, h1, e1, e2⟩ := B.two q (by simp) x
    obtain ⟨f', hf', h', hh', h1', e1', e2'⟩ := B.two r (by simp) x
    have no : ∀ {u v}, (part G κ₀ q).Adj x (x + u) → (part G κ₀ r).Adj x (x + v) → u ≠ v := by
      rintro u v h1 h2 rfl
      exact hqr (h1.2.symm.trans h2.2)
    have n1 := no e1 e1'
    have n2 := no e1 e2'
    have n3 := no e2 e1'
    have n4 := no e2 e2'
    have m1 := n1.symm
    have m2 := n2.symm
    have m3 := n3.symm
    have m4 := n4.symm
    have m5 := h1.symm
    have m6 := h1'.symm
    refine ⟨![f, h, f', h'], ?_, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i; fin_cases i <;> assumption
    · intro i hi; fin_cases i <;> first | assumption | exact absurd hi (by decide)
    · intro i hi; fin_cases i <;> first | assumption | exact absurd hi (by decide)
  obtain ⟨e, e0, e1, e2, e3⟩ := four x
  obtain ⟨e', e0', e1', e2', e3'⟩ := four y
  have onto : ∀ u ∈ U, ∃ i, e i = u := by
    have im : Finset.univ.image e = U := Finset.eq_of_subset_of_card_le
      (fun u hu => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu; exact e1 i)
      (by rw [Finset.card_image_of_injective _ e0]; simpa using hU)
    intro u hu
    rw [← im] at hu
    obtain ⟨i, -, h⟩ := Finset.mem_image.1 hu
    exact ⟨i, h⟩
  choose g hg using fun i => onto _ (e1' i)
  have ne : ∀ {i j}, i ≠ j → g i ≠ g j := fun h h' => h (e0' (by rw [← hg, ← hg, h']))
  obtain ⟨f, h, fh, h1, h2⟩ := exists_two_steps (g 0) (g 1) (g 2) (g 3) (ne (by decide))
    (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide))
  have key : ∀ f h : Fin 4,
      ((f < 2 ∧ (h = g 2 ∨ h = g 3)) ∨ (2 ≤ f ∧ (h = g 0 ∨ h = g 1))) →
      ∃ s t, ((s = q ∧ t = r) ∨ (s = r ∧ t = q)) ∧
        (part G κ₀ s).Adj x (x + e f) ∧ (part G κ₀ t).Adj y (y + e h) := by
    rintro f h (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨q, r, Or.inl ⟨rfl, rfl⟩, e2 f h1, ?_⟩
      rcases h2 with rfl | rfl <;> rw [hg] <;> exact e3' _ (by decide)
    · refine ⟨r, q, Or.inr ⟨rfl, rfl⟩, e3 f h1, ?_⟩
      rcases h2 with rfl | rfl <;> rw [hg] <;> exact e2' _ (by decide)
  exact ⟨_, e1 f, _, e1 h, fun h' => fh (e0 h'), key f h h1, key h f h2⟩

/-- The two trades of a turn change the colours of at most four points in each of the first two
layers, and move at most four strands, all of the first layer. -/
theorem turn_low (B : Setting G κ₀ p Q a m ℓ U) {f h : A} (hf : f ∈ U) (hh : h ∈ U) (hm : 1 < m)
    (hx : ℓ x = 0) (hy : ℓ (x + m • a) = 0) (i : ℕ) :
    count ℓ ({x, x + a, x + f, x + f + a} ∪
        {x + m • a, x + m • a + a, x + h + m • a, x + h + m • a + a}) i ≤ (if i ≤ 1 then 4 else 0) ∧
      count ℓ ({x, x + f} ∪ {x + m • a, x + h + m • a}) i ≤ if i = 0 then 4 else 0 := by
  have l1 : ℓ (x + f) = 0 := by rw [B.flat f hf, hx]
  have l2 : ℓ (x + h + m • a) = 0 := by rw [add_right_comm, B.flat h hh, hy]
  have l3 : ∀ y, ℓ y = 0 → ℓ (y + a) = 1 := fun y hy => by rw [B.up _ (by omega), hy]
  have c0 := count_layer (T := {x, x + f, x + m • a, x + h + m • a}) (ℓ := ℓ) Finset.card_le_four
    (g := 0) (by simp [hx, hy, l1, l2]) i
  have c1 := count_layer (T := {x + a, x + f + a, x + m • a + a, x + h + m • a + a}) (ℓ := ℓ)
    Finset.card_le_four (g := 1) (by simp [l3, hx, hy, l1, l2]) i
  have e : ({x, x + a, x + f, x + f + a} ∪
      {x + m • a, x + m • a + a, x + h + m • a, x + h + m • a + a} : Finset A) =
      {x, x + f, x + m • a, x + h + m • a} ∪
        {x + a, x + f + a, x + m • a + a, x + h + m • a + a} := by
    ext v
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have e' : ({x, x + f} ∪ {x + m • a, x + h + m • a} : Finset A) =
      {x, x + f, x + m • a, x + h + m • a} := by
    ext v
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have c := count_union {x, x + f, x + m • a, x + h + m • a}
    {x + a, x + f + a, x + m • a + a, x + h + m • a + a} i (ℓ := ℓ)
  rw [e, e']
  refine ⟨?_, c0⟩
  split_ifs at c0 c1 ⊢ <;> omega

/-- **The second exchange goes once round**: an exchange near `x + a` can be made near `x + m a`. -/
theorem slide_turn (step : a + a ≠ 0) (far : ∀ u ∈ U, u ≠ 0 ∧ u ≠ a ∧ u + a ≠ 0)
    (hj : Joining σ) (hm : 1 ≤ m) {f h : A} (hf : f ∈ U) (hh : h ∈ U)
    (wh : ∀ u ∈ insert 0 U, ∀ j ≤ m + 1, Whole σ (x + u + j • a))
    (apart : ∀ u ∈ insert 0 U, ∀ v ∈ insert 0 U, ∀ j, 1 ≤ j → j ≤ m → x + u + j • a ≠ x + v)
    (o : Strands.One (Equiv.addRight a) (exch (exch σ (x + f) x) (x + a) (x + h + a))) :
    Strands.One (Equiv.addRight a) (exch (exch σ x (x + f)) (x + m • a) (x + h + m • a)) ∧
      Whole (exch σ x (x + f)) (x + m • a) ∧ Whole (exch σ x (x + f)) (x + h + m • a) := by
  have iU : ∀ {u}, u ∈ U → u ∈ insert 0 U := fun h => Finset.mem_insert_of_mem h
  have i0 : (0 : A) ∈ insert 0 U := Finset.mem_insert_self _ _
  have hxf : x + f ≠ x := fun h' => (far f hf).1 (by simpa using h')
  have w0 : ∀ j ≤ m + 1, Whole σ (x + j • a) := fun j hj => by simpa using wh 0 i0 j hj
  have ap0 : ∀ v ∈ insert 0 U, ∀ j, 1 ≤ j → j ≤ m → x + j • a ≠ x + v := fun v hv j h1 h2 => by
    simpa using apart 0 i0 v hv j h1 h2
  have ap1 : ∀ j, 1 ≤ j → j ≤ m → x + j • a ≠ x := fun j h1 h2 => by
    simpa using ap0 0 i0 j h1 h2
  have ap2 : ∀ u ∈ insert 0 U, ∀ j, 1 ≤ j → j ≤ m → x + u + j • a ≠ x := fun u hu j h1 h2 => by
    simpa using apart u hu 0 i0 j h1 h2
  have wx : Whole σ x := by simpa using w0 0 (by omega)
  have wf : Whole σ (x + f) := by simpa using wh f (iU hf) 0 (by omega)
  have J : Joining (exch σ x (x + f)) := hj.exch hxf.symm wx wf
  have W0 : ∀ j, 1 ≤ j → j ≤ m → Whole (exch σ x (x + f)) (x + j • a) := fun j h1 h2 =>
    (w0 j (by omega)).exch (ap1 j h1 h2) (ap0 f (iU hf) j h1 h2)
  have Wh : ∀ j, 1 ≤ j → j ≤ m → Whole (exch σ x (x + f)) (x + h + j • a) := fun j h1 h2 =>
    (wh h (iU hh) j (by omega)).exch (ap2 h (iU hh) j h1 h2) (apart h (iU hh) f (iU hf) j h1 h2)
  -- the second exchange goes once round
  have slide : ∀ j, 1 ≤ j → j ≤ m → Strands.One (Equiv.addRight a)
      (exch (exch σ x (x + f)) (x + j • a) (x + h + j • a)) := by
    intro j h1
    induction j, h1 using Nat.le_induction with
    | base =>
      intro _
      rw [one_smul, exch_comm hxf.symm]
      exact o
    | succ j h1 ih =>
      intro h2
      have e0 : ∀ y : A, y + (j + 1) • a = Equiv.addRight a (y + j • a) := fun y => by
        change _ = y + j • a + a
        rw [add_smul, one_smul, add_assoc]
      have ha : a ≠ 0 := fun h => step (by rw [h, add_zero])
      obtain ⟨u0, u1, u2⟩ := far h hh
      rw [e0 x, e0 (x + h)]
      refine (ih (by omega)).slide J ?_ ⟨W0 j h1 (by omega), e0 x ▸ W0 (j + 1) (by omega) h2⟩
        ⟨Wh j h1 (by omega), e0 (x + h) ▸ Wh (j + 1) (by omega) h2⟩ ?_ ?_ ?_ ?_
      · exact fun h' => u0 (by simpa using h')
      · exact fun h' => ha (by simpa using h')
      · intro h'
        change x + j • a + a = x + h + j • a at h'
        exact u1 (add_left_cancel (a := x + j • a) (by rw [h']; abel)).symm
      · intro h'
        change x + h + j • a + a = x + j • a at h'
        refine u2 (add_left_cancel (a := x + j • a) ?_)
        rw [add_zero]
        exact (by abel : x + j • a + (h + a) = x + h + j • a + a).trans h'
      · exact fun h' => ha (by simpa using h')
  exact ⟨slide m (by omega) le_rfl, W0 m (by omega) le_rfl, Wh m (by omega) le_rfl⟩

/-- Both colours have closed one gap. -/
theorem update_two [DecidableEq ι] {s t : ι} (st : s ≠ t)
    (hst : (s = q ∧ t = r) ∨ (s = r ∧ t = q)) :
    Function.update (Function.update (fun _ : ι => 0) s (0 + 1)) t
      (Function.update (fun _ : ι => 0) s (0 + 1) t + 1) =
      fun i => if i = q ∨ i = r then 1 else 0 := by
  funext i
  rw [Function.update_of_ne st.symm]
  by_cases h1 : i = t
  · subst h1
    rw [Function.update_self, ite_eq_left]
    rcases hst with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  by_cases h2 : i = s
  · subst h2
    rw [Function.update_of_ne h1, Function.update_self, ite_eq_left]
    rcases hst with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  rw [Function.update_of_ne h1, Function.update_of_ne h2, ite_eq_right]
  rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto

/-- **The first gap, for both colours**, when the order of the two trades is known. -/
theorem Core.turn_of [Finite A] [DecidableEq ι] (hqr : q ≠ r) (B : Setting G κ₀ p {q, r} a m ℓ U)
    (C : Core G κ₀ X p {q, r} a ℓ κ σ F W fun _ => 0) (hm : 2 ≤ m) (hx : ℓ x = 0)
    (lm : ℓ (x + m • a) = 0)
    (hF : x ∉ F ∧ x + a ∉ F ∧ x + m • a ∉ F ∧ x + m • a + a ∉ F) {f h : A} (hf : f ∈ U)
    (hh : h ∈ U) (wx : Whole σ x) (wf : Whole σ (x + f))
    (o : Strands.One (Equiv.addRight a) (exch (exch σ x (x + f)) (x + m • a) (x + h + m • a)) ∧
      Whole (exch σ x (x + f)) (x + m • a) ∧ Whole (exch σ x (x + f)) (x + h + m • a))
    (hc : ∃ s t, ((s = q ∧ t = r) ∨ (s = r ∧ t = q)) ∧
      (part G κ₀ s).Adj x (x + f) ∧ (part G κ₀ t).Adj (x + m • a) (x + m • a + h)) :
    ∃ κ' σ' T T', (∀ i, count ℓ T i ≤ (if i ≤ 1 then 4 else 0) ∧
        count ℓ T' i ≤ if i = 0 then 4 else 0) ∧
      Core G κ₀ X p {q, r} a ℓ κ' σ' (F ∪ T) (W ∪ T') (fun i => if i = q ∨ i = r then 1 else 0) ∧
      Strands.One (Equiv.addRight a) σ' := by
  obtain ⟨s, t, hst, e1, e2⟩ := hc
  have hs : s ∈ ({q, r} : Set ι) := by rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have ht : t ∈ ({q, r} : Set ι) := by rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have st : s ≠ t := by
    rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hqr, hqr.symm]
  have move : ∀ {v w}, v ∉ F → ∀ {i}, (part G κ₀ i).Adj v w → (part G κ i).Adj v w :=
    fun hv _ h => ⟨h.1, (C.free _ hv _).trans h.2⟩
  have g1 : (part G κ s).Adj (x + a) (x + f + a) := move hF.2.1 (by
    have := B.lift s hs f hf x (by omega) e1; rwa [add_right_comm] at this)
  have g0 := move hF.1 e1
  have C1 := C.trade B hs hx (by omega) hf wx wf g0 g1
  have hhm : x + m • a + h = x + h + m • a := add_right_comm _ _ _
  have hps : t ≠ p := fun h' => B.out (h' ▸ ht)
  have hsp : p ≠ s := fun h' => B.out (h' ▸ hs)
  have S : Square G κ p s x (x + a) (x + f) (x + f + a) := by
    have p1 : (part G κ p).Adj x (x + a) := by simpa [pt, wx false] using C.link (x, false)
    have p2 : (part G κ p).Adj (x + f) (x + f + a) := by
      simpa [pt, wf false] using C.link (x + f, false)
    obtain ⟨u0, u1, u2⟩ := B.far f hf
    exact ⟨p1, p2, g0, g1, fun h => u2 (by rw [add_assoc] at h; simpa using h.symm),
      fun h => u1 (by simpa using h.symm)⟩
  have same := part_trade_other hps st.symm S
  have C2 := C1.trade (x := x + m • a) (u := h) B ht
    (by rw [Function.update_of_ne st.symm, lm]) (by rw [Function.update_of_ne st.symm]; omega) hh
    o.2.1 (by rw [hhm]; exact o.2.2)
    (by rw [same]; exact move hF.2.2.1 e2)
    (by
      rw [same]
      refine move hF.2.2.2 ?_
      have := B.lift t ht h hh (x + m • a) (by omega) e2
      rwa [add_right_comm (x + m • a)] at this)
  rw [update_two st hst, hhm, Finset.union_assoc, Finset.union_assoc] at C2
  exact ⟨_, _, _, _, turn_low B hf hh (by omega) hx lm, C2, o.1⟩

/-- **The first gap, for both colours.** The strands are whole along `m + 2` places from `x` and
from its neighbours, the colours did not change at the ends of the two trades, and `m a` is not the
difference of two steps of the layers. -/
theorem Core.turn [Finite A] [DecidableEq ι] (hqr : q ≠ r) (B : Setting G κ₀ p {q, r} a m ℓ U)
    (C : Core G κ₀ X p {q, r} a ℓ κ σ F W fun _ => 0) (one : Strands.One (Equiv.addRight a) σ)
    (hU : U.card ≤ 4) (hm : 2 ≤ m) (round : ∀ x, ℓ x = 0 → ℓ (x + m • a) = 0)
    (off : ∀ u ∈ insert 0 U, ∀ v ∈ insert 0 U, m • a + u ≠ v) (hx : ℓ x = 0)
    (free : ∀ u ∈ insert 0 U, ∀ j ≤ m + 1, x + u + j • a ∉ W)
    (hF : x ∉ F ∧ x + a ∉ F ∧ x + m • a ∉ F ∧ x + m • a + a ∉ F) :
    ∃ κ' σ' T T', (∀ i, count ℓ T i ≤ (if i ≤ 1 then 4 else 0) ∧
        count ℓ T' i ≤ if i = 0 then 4 else 0) ∧
      Core G κ₀ X p {q, r} a ℓ κ' σ' (F ∪ T) (W ∪ T') (fun i => if i = q ∨ i = r then 1 else 0) ∧
      Strands.One (Equiv.addRight a) σ' := by
  have iU : ∀ {u}, u ∈ U → u ∈ insert 0 U := fun h => Finset.mem_insert_of_mem h
  have i0 : (0 : A) ∈ insert 0 U := Finset.mem_insert_self _ _
  have wh : ∀ u ∈ insert 0 U, ∀ j ≤ m + 1, Whole σ (x + u + j • a) := fun u hu j hj =>
    C.wh _ (free u hu j hj)
  have lu : ∀ u ∈ insert 0 U, ∀ x, ℓ (x + u) = ℓ x := fun u hu x => by
    rcases Finset.mem_insert.1 hu with rfl | hu
    · rw [add_zero]
    · exact B.flat u hu x
  have lj : ∀ u ∈ insert 0 U, ∀ j < m, ℓ (x + u + j • a) = j := by
    intro u hu j
    induction j with
    | zero => exact fun _ => by rw [zero_smul, add_zero, lu u hu, hx]
    | succ j ih =>
      intro hj
      rw [add_smul, one_smul, ← add_assoc, B.up _ (by rw [ih (by omega)]; exact hj), ih (by omega)]
  -- a strand that was passed is not met again
  have apart : ∀ u ∈ insert 0 U, ∀ v ∈ insert 0 U, ∀ j, 1 ≤ j → j ≤ m → x + u + j • a ≠ x + v := by
    intro u hu v hv j h1 h2 h
    rcases h2.eq_or_lt with rfl | h2
    · refine off u hu v hv ?_
      rw [add_assoc] at h
      rw [add_comm]
      exact add_left_cancel h
    · have := congrArg ℓ h
      rw [lj u hu j h2, lu v hv, hx] at this
      omega
  obtain ⟨f, hf, h, hh, fh, c1, c2⟩ := exists_steps B hqr hU x (x + m • a)
  have w : ∀ u ∈ insert 0 U, Whole σ (x + u) ∧ Whole σ (x + u + a) := fun u hu =>
    ⟨by simpa using wh u hu 0 (by omega), by simpa using wh u hu 1 (by omega)⟩
  have l1 : ∀ u ∈ insert 0 U, ℓ (x + u + a) = 1 := fun u hu => by
    simpa using lj u hu 1 (by omega)
  have w0 := w 0 i0
  have l0 := l1 0 i0
  rw [add_zero] at w0 l0
  have := one_or_one C.join one (a := x + f) (b := x) (c := x + h)
    (fun h' => (B.far f hf).1 (by simpa using h')) (fun h' => fh (add_left_cancel h'))
    (fun h' => (B.far h hh).1 (by simpa using h'.symm)) (w f (iU hf)) w0 (w h (iU hh)) (by
      have l2 := l1 f (iU hf)
      have l3 := l1 h (iU hh)
      have l4 := lu f (iU hf) x
      have l5 := lu h (iU hh) x
      intro v hv w hw g
      have g := congrArg ℓ g
      simp only [List.mem_cons, List.not_mem_nil, or_false, Equiv.coe_addRight] at hv hw g
      rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> omega)
  rcases this with o | o
  · exact C.turn_of hqr B hm hx (round x hx) hF hf hh w0.1 (w f (iU hf)).1
      (slide_turn B.step B.far C.join (by omega) hf hh wh apart o) c1
  · exact C.turn_of hqr B hm hx (round x hx) hF hh hf w0.1 (w h (iU hh)).1
      (slide_turn B.step B.far C.join (by omega) hh hf wh apart o) c2

/-- **Room for a whole turn.** Each strand that is not whole spoils at most two places of the first
layer for each step, and each point whose colours changed spoils at most two. -/
theorem exists_free_turn [Fintype A] (B : Setting G κ₀ p Q a m ℓ U) (F W : Finset A) (hm : 2 ≤ m)
    (round : ∀ x, ℓ x = 0 → ℓ (x + m • a) = 0)
    (room : (U.card + 1) * (2 * (W.filter fun v => ℓ v < m).card) +
      2 * (count ℓ F 0 + count ℓ F 1) < count ℓ Finset.univ 0) :
    ∃ x, ℓ x = 0 ∧ (∀ u ∈ insert 0 U, ∀ j ≤ m + 1, x + u + j • a ∉ W) ∧
      x ∉ F ∧ x + a ∉ F ∧ x + m • a ∉ F ∧ x + m • a + a ∉ F := by
  by_contra hcon
  push Not at hcon
  let V := W.filter fun v => ℓ v < m
  let T : A → Finset A := fun u =>
    (V.image fun v => v - ℓ v • a - u) ∪ V.image fun v => v - (ℓ v + m) • a - u
  let F0 := F.filter fun v => ℓ v = 0
  let F1 := F.filter fun v => ℓ v = 1
  let T' := (F0 ∪ F0.image (· - m • a)) ∪ (F1.image (· - a) ∪ F1.image (· - a - m • a))
  have hT : ∀ u, (T u).card ≤ 2 * V.card := fun u => by
    refine (Finset.card_union_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add Finset.card_image_le Finset.card_image_le
  have hT' : T'.card ≤ 2 * (count ℓ F 0 + count ℓ F 1) := by
    have h1 := Finset.card_union_le (F0 ∪ F0.image (· - m • a))
      (F1.image (· - a) ∪ F1.image (· - a - m • a))
    have h2 := Finset.card_union_le F0 (F0.image (· - m • a))
    have h3 := Finset.card_union_le (F1.image (· - a)) (F1.image (· - a - m • a))
    have h4 := Finset.card_image_le (s := F0) (f := (· - m • a))
    have h5 := Finset.card_image_le (s := F1) (f := (· - a))
    have h6 := Finset.card_image_le (s := F1) (f := (· - a - m • a))
    change _ ≤ 2 * (F0.card + F1.card)
    change T'.card ≤ _ at h1
    omega
  have sub : (Finset.univ.filter fun v => ℓ v = 0) ⊆ (insert 0 U).biUnion T ∪ T' := by
    intro x hx
    have hx : ℓ x = 0 := by simpa using hx
    have la : ∀ y, ℓ y = 0 → ℓ (y + a) = 1 := fun y hy => by rw [B.up _ (by omega), hy]
    by_cases far : ∀ u ∈ insert 0 U, ∀ j ≤ m + 1, x + u + j • a ∉ W
    · refine Finset.mem_union_right _ ?_
      have h := hcon x hx far
      simp only [T', F0, F1, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      by_cases h1 : x ∈ F
      · exact Or.inl (Or.inl ⟨h1, hx⟩)
      by_cases h2 : x + a ∈ F
      · exact Or.inr (Or.inl ⟨_, ⟨h2, la x hx⟩, by abel⟩)
      by_cases h3 : x + m • a ∈ F
      · exact Or.inl (Or.inr ⟨_, ⟨h3, round x hx⟩, by abel⟩)
      · exact Or.inr (Or.inr ⟨_, ⟨h h1 h2 h3, la _ (round x hx)⟩, by abel⟩)
    refine Finset.mem_union_left _ ?_
    push Not at far
    obtain ⟨u, hu, j, hj, h⟩ := far
    have l0 : ℓ (x + u) = 0 := by
      rcases Finset.mem_insert.1 hu with rfl | hu
      · rw [add_zero, hx]
      · rw [B.flat u hu, hx]
    have lj : ∀ y, ℓ y = 0 → ∀ j < m, ℓ (y + j • a) = j := by
      intro y hy j
      induction j with
      | zero => exact fun _ => by rw [zero_smul, add_zero, hy]
      | succ j ih =>
        intro hj
        rw [add_smul, one_smul, ← add_assoc, B.up _ (by rw [ih (by omega)]; exact hj),
          ih (by omega)]
    refine Finset.mem_biUnion.2 ⟨u, hu, ?_⟩
    simp only [T, V, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    by_cases h' : j < m
    · have l := lj _ l0 j h'
      exact Or.inl ⟨_, ⟨h, by omega⟩, by rw [l]; abel⟩
    · obtain ⟨i, rfl⟩ : ∃ i, j = m + i := ⟨j - m, by omega⟩
      rw [add_smul, ← add_assoc] at h
      have l := lj _ (round _ l0) i (by omega)
      refine Or.inr ⟨_, ⟨h, by omega⟩, ?_⟩
      rw [l, add_smul]
      abel
  have h1 := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_biUnion_le_card_mul (insert 0 U) T _ fun u _ => hT u
  have h3 := Nat.mul_le_mul_right (2 * V.card) (Finset.card_insert_le (0 : A) U)
  exact absurd (h1.trans (add_le_add (h2.trans h3) hT')) (not_le.2 room)

/-- Room in the layers `0, …, m - 1`, each with at least `N` points, for a line of layers. When `m`
is even, `m a` is not the difference of two steps of the layers. -/
def Line (a : A) (m : ℕ) (ℓ : A → ℕ) (U F W : Finset A) (N : ℕ) : Prop :=
  (∀ g, g + 2 < m → 3 * (count ℓ W g + count ℓ W (g + 1)) +
      (count ℓ F g + count ℓ F (g + 1) + count ℓ F (g + 2)) + 28 < N) ∧
    (m % 2 = 1 ∨ (m % 2 = 0 ∧
      10 * (W.filter fun v => ℓ v < m).card + 2 * (count ℓ F 0 + count ℓ F 1) < N ∧
      (∀ x, ℓ x = 0 → ℓ (x + m • a) = 0) ∧
      ∀ u ∈ insert 0 U, ∀ v ∈ insert 0 U, m • a + u ≠ v))

omit [AddCommGroup A] in
theorem count_two (T : Finset A) (g : ℕ) : count ℓ T g + count ℓ T (g + 1) ≤ T.card := by
  rw [count, count, ← Finset.card_union_of_disjoint]
  · exact Finset.card_le_card (by grind)
  · rw [Finset.disjoint_left]; grind

/-- **A line of layers**, of any length: the two colours join the layers `0, …, m - 1`, and the host
stays in one piece. The colours change at no more than 8 points in each of these layers, and at no
more than 4 in the first and in the last one. Nothing changes elsewhere. -/
theorem Core.line [Fintype A] [DecidableEq ι] (hqr : q ≠ r) (B : Setting G κ₀ p {q, r} a m ℓ U)
    (C : Core G κ₀ X p {q, r} a ℓ κ σ F W fun _ => 0) (one : Strands.One (Equiv.addRight a) σ)
    (hU : U.card ≤ 4) {N : ℕ} (hN : ∀ g < m, N ≤ count ℓ Finset.univ g)
    (h : Line a m ℓ U F W N) :
    ∃ κ' σ' T T' n', Core G κ₀ X p {q, r} a ℓ κ' σ' (F ∪ T) (W ∪ T') n' ∧
      Strands.One (Equiv.addRight a) σ' ∧ n' q + 1 = m ∧ n' r + 1 = m ∧
      (∀ i, count ℓ T i ≤ (if i + 1 < m then 4 else 0) + if 0 < i ∧ i < m then 4 else 0) ∧
      ∀ i, count ℓ T' i ≤ if i + 1 < m then 4 else 0 := by
  -- the gaps from `s` on, for both colours
  have both : ∀ {κ σ F W s t n}, Core G κ₀ X p {q, r} a ℓ κ σ F W n →
      Strands.One (Equiv.addRight a) σ → n q = s → n r = s → m = s + 2 * t + 1 →
      (∀ g, s ≤ g → g + 2 < m → 3 * (count ℓ W g + count ℓ W (g + 1)) +
        (count ℓ F g + count ℓ F (g + 1) + count ℓ F (g + 2)) +
          (if g = s then 24 else 28) < N) →
      ∃ κ' σ' T T' n', Core G κ₀ X p {q, r} a ℓ κ' σ' (F ∪ T) (W ∪ T') n' ∧
        Strands.One (Equiv.addRight a) σ' ∧ n' q + 1 = m ∧ n' r + 1 = m ∧
        (∀ i, count ℓ T i ≤ (if s ≤ i ∧ i + 1 < m then 4 else 0) +
          if s < i ∧ i < m then 4 else 0) ∧
        ∀ i, count ℓ T' i ≤ if s ≤ i ∧ i + 1 < m then 4 else 0 := by
    intro κ σ F W s t n C one h1 h2 hm room
    obtain ⟨κ₁, σ₁, T₁, S₁, C₁, one₁, c₁, d₁⟩ := C.close B one (q := q) (by simp) h1
      (fun g sg hg => lt_of_lt_of_le (by
        have := room g sg hg
        split_ifs at this <;> omega) (hN g (by omega))) t (by omega)
    obtain ⟨κ₂, σ₂, T₂, S₂, C₂, one₂, c₂, d₂⟩ := C₁.close B one₁ (q := r) (by simp)
      (by rw [Function.update_of_ne hqr.symm, h2])
      (fun g sg hg => lt_of_lt_of_le (by
        have := room g sg hg
        have k0 := count_union F T₁ g (ℓ := ℓ)
        have k1 := count_union F T₁ (g + 1) (ℓ := ℓ)
        have k2 := count_union F T₁ (g + 2) (ℓ := ℓ)
        have k3 := count_union W S₁ g (ℓ := ℓ)
        have k4 := count_union W S₁ (g + 1) (ℓ := ℓ)
        have h0 : count ℓ T₁ g ≤ if g = s then 2 else 4 :=
          (c₁ g).trans (by split_ifs <;> omega)
        have h1 : count ℓ T₁ (g + 1) ≤ 4 := (c₁ _).trans (by split_ifs <;> omega)
        have h2 : count ℓ T₁ (g + 2) ≤ 4 := (c₁ _).trans (by split_ifs <;> omega)
        have h3 : count ℓ S₁ g ≤ 2 := (d₁ _).trans (by split_ifs <;> omega)
        have h4 : count ℓ S₁ (g + 1) ≤ 2 := (d₁ _).trans (by split_ifs <;> omega)
        split_ifs at this h0 <;> omega) (hN g (by omega))) t (by omega)
    rw [Finset.union_assoc, Finset.union_assoc] at C₂
    refine ⟨κ₂, σ₂, _, _, _, C₂, one₂, ?_, ?_, fun i => ?_, fun i => ?_⟩
    · rw [Function.update_of_ne hqr, Function.update_self, hm]
    · rw [Function.update_self, hm]
    · have k := count_union T₁ T₂ i (ℓ := ℓ)
      have h1 := c₁ i
      have h2 := c₂ i
      split_ifs at h1 h2 ⊢ <;> omega
    · have k := count_union S₁ S₂ i (ℓ := ℓ)
      have h1 := d₁ i
      have h2 := d₂ i
      split_ifs at h1 h2 ⊢ <;> omega
  obtain ⟨h2, h1 | ⟨h1, h3, round, off⟩⟩ := h
  · obtain ⟨κ', σ', T, T', n', C', one', e1, e2, c, d⟩ := both C one (s := 0) (t := m / 2) rfl rfl
      (by omega) fun g _ hg => by have := h2 g hg; split_ifs <;> omega
    exact ⟨κ', σ', T, T', n', C', one', e1, e2, fun i => (c i).trans (by split_ifs <;> omega),
      fun i => (d i).trans (by split_ifs <;> omega)⟩
  · by_cases m0 : m = 0
    · subst m0
      exact absurd (add_zero (0 : A)) (by simpa using off 0 (by simp) 0 (by simp))
    obtain ⟨x, hx, free, hF⟩ := exists_free_turn B F W (by omega) round
      (lt_of_le_of_lt (by
        have := Nat.mul_le_mul_right (2 * (W.filter fun v => ℓ v < m).card)
          (by omega : U.card + 1 ≤ 5)
        omega) (h3.trans_le (hN 0 (by omega))))
    obtain ⟨κ₁, σ₁, T₁, S₁, c₁, C₁, one₁⟩ := C.turn hqr B one hU (by omega) round off hx free hF
    obtain ⟨κ', σ', T, T', n', C', one', e1, e2, c, d⟩ := both C₁ one₁ (s := 1) (t := m / 2 - 1)
      (by simp) (by simp) (by omega) fun g sg hg => by
        have := h2 g hg
        have k0 := count_union F T₁ g (ℓ := ℓ)
        have k1 := count_union F T₁ (g + 1) (ℓ := ℓ)
        have k2 := count_union F T₁ (g + 2) (ℓ := ℓ)
        have k3 := count_union W S₁ g (ℓ := ℓ)
        have k4 := count_union W S₁ (g + 1) (ℓ := ℓ)
        have h0 : count ℓ T₁ g ≤ if g = 1 then 4 else 0 :=
          (c₁ g).1.trans (by split_ifs <;> omega)
        have h1 : count ℓ T₁ (g + 1) ≤ 0 := (c₁ _).1.trans (by split_ifs <;> omega)
        have h2 : count ℓ T₁ (g + 2) ≤ 0 := (c₁ _).1.trans (by split_ifs <;> omega)
        have h3 : count ℓ S₁ g ≤ 0 := (c₁ _).2.trans (by split_ifs <;> omega)
        have h4 : count ℓ S₁ (g + 1) ≤ 0 := (c₁ _).2.trans (by simp)
        split_ifs at h0 <;> split_ifs <;> omega
    rw [Finset.union_assoc, Finset.union_assoc] at C'
    refine ⟨κ', σ', _, _, n', C', one', e1, e2, fun i => ?_, fun i => ?_⟩
    · have k := count_union T₁ T i (ℓ := ℓ)
      have h1 := c i
      have h2 := (c₁ i).1
      split_ifs at h1 h2 ⊢ <;> omega
    · have k := count_union S₁ T' i (ℓ := ℓ)
      have h1 := d i
      have h2 := (c₁ i).2
      split_ifs at h1 h2 ⊢ <;> omega

end HostLayers
