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
* **`exists_one`**: any number of layers, with enough room in each.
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
  {σ : A × Bool → A × Bool} {F : Finset A} {n : ι → ℕ}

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

/-- **The first gap, for both colours.** Nothing was touched along `m + 2` places from `x` and from
its neighbours, and `m a` is not the difference of two steps of the layers. -/
theorem Core.turn [Finite A] [DecidableEq ι] (hqr : q ≠ r) (B : Setting G κ₀ p {q, r} a m ℓ U)
    (C : Core G κ₀ p {q, r} a ℓ κ₀ σ F fun _ => 0) (one : Strands.One (Equiv.addRight a) σ)
    (hU : U.card ≤ 4) (hm : 2 ≤ m) (round : ∀ x, ℓ (x + m • a) = ℓ x)
    (off : ∀ u ∈ insert 0 U, ∀ v ∈ insert 0 U, m • a + u ≠ v) (hx : ℓ x = 0)
    (free : ∀ u ∈ insert 0 U, ∀ j ≤ m + 1, x + u + j • a ∉ F) :
    ∃ κ' σ' F', F'.card ≤ F.card + 8 ∧ Core G κ₀ p {q, r} a ℓ κ' σ' F' (fun i =>
      if i = q ∨ i = r then 1 else 0) ∧ Strands.One (Equiv.addRight a) σ' := by
  have iU : ∀ {u}, u ∈ U → u ∈ insert 0 U := fun h => Finset.mem_insert_of_mem h
  have i0 : (0 : A) ∈ insert 0 U := Finset.mem_insert_self _ _
  have wh : ∀ u ∈ insert 0 U, ∀ j ≤ m + 1, Whole σ (x + u + j • a) := fun u hu j hj =>
    (C.free _ (free u hu j hj)).1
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
  have key : ∀ f ∈ U, ∀ h ∈ U, f ≠ h →
      Strands.One (Equiv.addRight a) (exch (exch σ (x + f) x) (x + a) (x + h + a)) →
      (∃ s t, ((s = q ∧ t = r) ∨ (s = r ∧ t = q)) ∧
        (part G κ₀ s).Adj x (x + f) ∧ (part G κ₀ t).Adj (x + m • a) (x + m • a + h)) →
      ∃ κ' σ' F', F'.card ≤ F.card + 8 ∧ Core G κ₀ p {q, r} a ℓ κ' σ' F' (fun i =>
        if i = q ∨ i = r then 1 else 0) ∧ Strands.One (Equiv.addRight a) σ' := by
    rintro f hf h hh fh o ⟨s, t, hst, e1, e2⟩
    have hs : s ∈ ({q, r} : Set ι) := by rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have ht : t ∈ ({q, r} : Set ι) := by rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have st : s ≠ t := by
      rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hqr, hqr.symm]
    have hxf : x + f ≠ x := fun h' => (B.far f hf).1 (by simpa using h')
    have w0 : ∀ j ≤ m + 1, Whole σ (x + j • a) := fun j hj => by simpa using wh 0 i0 j hj
    have ap0 : ∀ v ∈ insert 0 U, ∀ j, 1 ≤ j → j ≤ m → x + j • a ≠ x + v := fun v hv j h1 h2 => by
      simpa using apart 0 i0 v hv j h1 h2
    have ap1 : ∀ j, 1 ≤ j → j ≤ m → x + j • a ≠ x := fun j h1 h2 => by
      simpa using ap0 0 i0 j h1 h2
    have ap2 : ∀ u ∈ insert 0 U, ∀ j, 1 ≤ j → j ≤ m → x + u + j • a ≠ x := fun u hu j h1 h2 => by
      simpa using apart u hu 0 i0 j h1 h2
    have wx : Whole σ x := by simpa using w0 0 (by omega)
    have wf : Whole σ (x + f) := by simpa using wh f (iU hf) 0 (by omega)
    have J : Joining (exch σ x (x + f)) := C.join.exch hxf.symm wx wf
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
        have hs := B.step
        have ha : a ≠ 0 := fun h => hs (by rw [h, add_zero])
        obtain ⟨u0, u1, u2⟩ := B.far h hh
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
    have C1 := C.trade B hs hx (by omega) hf wx wf e1
      (by have := B.lift s hs f hf x (by omega) e1; rwa [add_right_comm] at this)
    have lm : ℓ (x + m • a) = 0 := by rw [round, hx]
    have hhm : x + m • a + h = x + h + m • a := add_right_comm _ _ _
    have hps : t ≠ p := fun h' => B.out (h' ▸ ht)
    have hsp : p ≠ s := fun h' => B.out (h' ▸ hs)
    have S : Square G κ₀ p s x (x + a) (x + f) (x + f + a) := by
      have p1 : (part G κ₀ p).Adj x (x + a) := by simpa [pt, wx false] using C.link (x, false)
      have p2 : (part G κ₀ p).Adj (x + f) (x + f + a) := by
        simpa [pt, wf false] using C.link (x + f, false)
      obtain ⟨u0, u1, u2⟩ := B.far f hf
      exact ⟨p1, p2, e1,
        by have := B.lift s hs f hf x (by omega) e1; rwa [add_right_comm] at this,
        fun h => u2 (by rw [add_assoc] at h; simpa using h.symm),
        fun h => u1 (by simpa using h.symm)⟩
    have same := part_trade_other hps st.symm S
    have C2 := C1.trade (x := x + m • a) (u := h) B ht
      (by rw [Function.update_of_ne st.symm, lm]) (by rw [Function.update_of_ne st.symm]; omega) hh
      (W0 m (by omega) le_rfl) (by rw [hhm]; exact Wh m (by omega) le_rfl) (by rwa [same])
      (by
        rw [same]
        have := B.lift t ht h hh (x + m • a) (by omega) e2
        rwa [add_right_comm (x + m • a)] at this)
    have e : Function.update (Function.update (fun _ : ι => 0) s (0 + 1)) t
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
    rw [e, hhm] at C2
    refine ⟨_, _, _, ?_, C2, slide m (by omega) le_rfl⟩
    refine (Finset.card_union_le _ _).trans ?_
    refine (add_le_add (Finset.card_union_le _ _) Finset.card_le_four).trans ?_
    have : Finset.card {x, x + a, x + f, x + f + a} ≤ 4 := Finset.card_le_four
    omega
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
  · exact key f hf h hh fh o c1
  · exact key h hh f hf fh.symm o c2

/-- **Room for a whole turn.** Each touched point spoils at most two places of the first layer for
each step. -/
theorem exists_free_turn [Fintype A] (B : Setting G κ₀ p Q a m ℓ U) (F : Finset A) (hm : 2 ≤ m)
    (round : ∀ x, ℓ (x + m • a) = ℓ x)
    (room : (U.card + 1) * (2 * F.card) < count ℓ Finset.univ 0) :
    ∃ x, ℓ x = 0 ∧ ∀ u ∈ insert 0 U, ∀ j ≤ m + 1, x + u + j • a ∉ F := by
  by_contra hcon
  push Not at hcon
  let T : A → Finset A := fun u =>
    (F.image fun v => v - ℓ v • a - u) ∪ F.image fun v => v - (ℓ v + m) • a - u
  have hT : ∀ u, (T u).card ≤ 2 * F.card := fun u => by
    refine (Finset.card_union_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add Finset.card_image_le Finset.card_image_le
  have sub : (Finset.univ.filter fun v => ℓ v = 0) ⊆ (insert 0 U).biUnion T := by
    intro x hx
    have hx : ℓ x = 0 := by simpa using hx
    obtain ⟨u, hu, j, hj, h⟩ := hcon x hx
    have l0 : ℓ (x + u) = 0 := by
      rcases Finset.mem_insert.1 hu with rfl | hu
      · rw [add_zero, hx]
      · rw [B.flat u hu, hx]
    have lj : ∀ j < m, ℓ (x + u + j • a) = j := by
      intro j
      induction j with
      | zero => exact fun _ => by rw [zero_smul, add_zero, l0]
      | succ j ih =>
        intro hj
        rw [add_smul, one_smul, ← add_assoc, B.up _ (by rw [ih (by omega)]; exact hj),
          ih (by omega)]
    refine Finset.mem_biUnion.2 ⟨u, hu, ?_⟩
    simp only [T, Finset.mem_union, Finset.mem_image]
    by_cases h' : j < m
    · exact Or.inl ⟨_, h, by rw [lj j h']; abel⟩
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + m := ⟨j - m, by omega⟩
      refine Or.inr ⟨_, h, ?_⟩
      rw [add_smul, ← add_assoc, round, lj i (by omega), add_smul]
      abel
  have := (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul _ _ _ fun u _ => hT u)
  exact absurd (this.trans (Nat.mul_le_mul_right _ (Finset.card_insert_le (0 : A) U)))
    (not_le.2 room)

/-- **Two colours in the layers, any number of layers.** When the number is even, `m a` is not the
difference of two steps of the layers, and there is a little more room. -/
theorem exists_one [Fintype A] [DecidableEq ι] (hqr : q ≠ r) (B : Setting G κ₀ p {q, r} a m ℓ U)
    (C : Core G κ₀ p {q, r} a ℓ κ₀ σ F fun _ => 0) (one : Strands.One (Equiv.addRight a) σ)
    (hU : U.card ≤ 4) (lt : ∀ x, ℓ x < m) {N : ℕ} (hN : ∀ g < m, N ≤ count ℓ Finset.univ g)
    (h : (m % 2 = 1 ∧ 5 * (F.card + 21) < N) ∨
      (m % 2 = 0 ∧ 5 * (2 * F.card + 29) < N ∧ (∀ x, ℓ (x + m • a) = ℓ x) ∧
        ∀ u ∈ insert 0 U, ∀ v ∈ insert 0 U, m • a + u ≠ v)) :
    ∃ κ, Fair G κ ∧ EdgeColours.One G κ p ∧ EdgeColours.One G κ q ∧ EdgeColours.One G κ r ∧
      ∀ i, i ≠ p → i ≠ q → i ≠ r → part G κ i = part G κ₀ i := by
  have m0 : 0 < m := (Nat.zero_le _).trans_lt (lt 0)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, round, off⟩
  · exact C.exists_one hqr B one (s := 0) (t := m / 2) ⟨rfl, rfl⟩ (by omega) lt fun g hg =>
      (Nat.mul_le_mul_right _ (by omega : U.card + 1 ≤ 5)).trans_lt (h2.trans_le (hN g hg))
  · obtain ⟨x, hx, free⟩ := exists_free_turn B F (by omega) round
      ((Nat.mul_le_mul (by omega : U.card + 1 ≤ 5)
        (by omega : 2 * F.card ≤ 2 * F.card + 29)).trans_lt (h2.trans_le (hN 0 m0)))
    obtain ⟨κ', σ', F', hF, C', one'⟩ := C.turn hqr B one hU (by omega) round off hx free
    exact C'.exists_one hqr B one' (s := 1) (t := m / 2 - 1) ⟨by simp, by simp⟩ (by omega) lt
      fun g hg => (Nat.mul_le_mul (by omega : U.card + 1 ≤ 5)
        (by omega : F'.card + 21 ≤ 2 * F.card + 29)).trans_lt (h2.trans_le (hN g hg))

end HostLayers
