module

public import MusicConjectures.Paths.HalvesPaired

/-!
# Squares with three gaps, and two squares across

A step `s` of a finite commutative group and one bundle of tours through `2 h` classes modulo `s`,
in the order `0, 1, …, 2 h - 1`. A second step `c` goes from the class `i` to the class `i + h`.

Squares of the bundle and `s` go from each class to the next, except from `h - 1`, `h` and
`2 h - 1`. They leave three pieces of `s`: the class `h` alone, and two rows of classes. Two
squares of `c` and `s`, from the class `0` to `h` and from `h - 1` to `2 h - 1`, join the pieces.

* `LiftedTours.isTree_of_connected`: squares that join all classes are a tree, if they are one less
  than the classes.
* **`LiftedTours.exists_gaps`**: the squares leave one tour of the bundle and one of `s`, for any
  two squares of `c` in these classes that avoid three places.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers Strands

/-- Squares that join all classes and are one less than the classes are a tree. -/
theorem isTree_of_connected {Q : Type*} [Fintype Q] [DecidableEq Q] {μ : Fin 3 → Equiv.Perm Q}
    {E : Fin 3 → Finset Q} (conn : (⨆ r, cols (μ r) (E r)).Connected)
    (card : ∑ r, (E r).card + 1 = Fintype.card Q) : (⨆ r, cols (μ r) (E r)).IsTree := by
  classical
  refine isTree_iff_connected_and_card.2 ⟨conn, ?_⟩
  refine le_antisymm ?_ conn.card_vert_le_card_edgeSet_add_one
  have sub : (⨆ r, cols (μ r) (E r)).edgeSet ⊆
      ((Finset.univ.sigma E).image fun i => s(i.2, μ i.1 i.2) : Finset (Sym2 Q)) := by
    intro e he
    induction e with | _ a b
    rw [mem_edgeSet, iSup_adj] at he
    obtain ⟨r, h⟩ := he
    rw [cols, fromRel_adj] at h
    rw [Finset.mem_coe, Finset.mem_image]
    rcases h.2 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    exacts [⟨⟨r, a⟩, by simpa using h1, rfl⟩, ⟨⟨r, b⟩, by simpa using h1, Sym2.eq_swap⟩]
  have h1 := Set.ncard_le_ncard sub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  have h2 := h1.trans Finset.card_image_le
  rw [Finset.card_sigma] at h2
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  omega

/-- **The tree with three gaps.** -/
theorem connected_gaps {Q : Type*} [DecidableEq Q] {μ : Fin 3 → Equiv.Perm Q} {e : ℕ → Q} {h : ℕ}
    (h2 : 2 ≤ h) (next : ∀ i, e (i + 1) = μ 0 (e i)) (e0 : ∀ i < h + h, e i ≠ e (i + 1))
    (surj : ∀ q, ∃ i < h + h, e i = q) {E : Fin 3 → Finset Q}
    (row : ∀ i < h + h, i + 1 ≠ h → i ≠ h → i + 1 ≠ h + h → e i ∈ E 0)
    (one : (cols (μ 1) (E 1)).Adj (e 0) (e h))
    (two : (cols (μ 2) (E 2)).Adj (e (h - 1)) (e (h + h - 1))) :
    (⨆ r, cols (μ r) (E r)).Connected := by
  set T := ⨆ r, cols (μ r) (E r) with hT
  have le : ∀ r, cols (μ r) (E r) ≤ T := fun r => le_iSup (fun r => cols (μ r) (E r)) r
  have adj : ∀ i < h + h, i + 1 ≠ h → i ≠ h → i + 1 ≠ h + h → T.Adj (e i) (e (i + 1)) :=
    fun i h1 h2 h3 h4 => le 0 ((fromRel_adj _ _ _).2
      ⟨e0 i h1, Or.inl ⟨row i h1 h2 h3 h4, next i⟩⟩)
  have low : ∀ i, i < h → T.Reachable (e 0) (e i) := by
    intro i
    induction i with
    | zero => exact fun _ => .rfl
    | succ i ih =>
      exact fun hi => (ih (by omega)).trans
        (adj i (by omega) (by omega) (by omega) (by omega)).reachable
  have high : ∀ i, h + 1 + i < h + h → T.Reachable (e (h + 1)) (e (h + 1 + i)) := by
    intro i
    induction i with
    | zero => exact fun _ => .rfl
    | succ i ih =>
      exact fun hi => (ih (by omega)).trans
        (adj (h + 1 + i) (by omega) (by omega) (by omega) (by omega)).reachable
  have mid : T.Reachable (e 0) (e (h + 1)) := by
    have := high (h - 2) (by omega)
    rw [show h + 1 + (h - 2) = h + h - 1 by omega] at this
    exact ((low (h - 1) (by omega)).trans (le 2 two).reachable).trans this.symm
  have all : ∀ q, T.Reachable (e 0) q := by
    intro q
    obtain ⟨i, hi, rfl⟩ := surj q
    rcases Nat.lt_trichotomy i h with h1 | rfl | h1
    · exact low i h1
    · exact (le 1 one).reachable
    · have := high (i - (h + 1)) (by omega)
      rw [show h + 1 + (i - (h + 1)) = i by omega] at this
      exact mid.trans this
  exact (connected_iff _).2 ⟨fun a b => (all a).symm.trans (all b), ⟨e 0⟩⟩

variable {A : Type*} [AddCommGroup A] {s : A}

/-- Two squares of a step `c` that are away from the squares of a bundle. -/
theorem noShared_across [DecidableEq A] {ν : Equiv.Perm A} {c : A} {B : Finset A} {v₁ v₂ : A}
    (touch : ∀ b ∈ B, ν b ∉ B)
    (far : ∀ w ∈ ({v₁, v₁ + c, v₂, v₂ + c} : Set A), w ∉ B ∧ ν.symm w ∉ B) (c0 : c ≠ 0)
    (h1 : v₁ ≠ v₂) (h2 : v₁ ≠ v₂ + c) (h3 : v₂ ≠ v₁ + c) :
    NoShared ![ν, Equiv.addRight c, Equiv.addRight c] ![B, {v₁}, {v₂}] := by
  have f1 := far v₁ (by simp)
  have f2 := far (v₁ + c) (by simp)
  have f3 := far v₂ (by simp)
  have f4 := far (v₂ + c) (by simp)
  have sw : ∀ {b w}, b ∈ B → ν.symm w ∉ B → ν b ≠ w := fun hb hw h => hw (by rw [← h]; simpa)
  have mw : ∀ {b w}, b ∈ B → w ∉ B → b ≠ w := fun hb hw h => hw (h ▸ hb)
  refine forall_fin_three.2 ⟨forall_fin_three.2 ⟨fun a ha b hb => ?_, fun a ha b hb => ?_,
    fun a ha b hb => ?_⟩, forall_fin_three.2 ⟨fun a ha b hb => ?_, fun a ha b hb => ?_,
    fun a ha b hb => ?_⟩, forall_fin_three.2 ⟨fun a ha b hb => ?_, fun a ha b hb => ?_,
    fun a ha b hb => ?_⟩⟩
  all_goals
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Finset.mem_singleton]
      at ha hb
    try subst ha
    try subst hb
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Equiv.coe_addRight]
  · exact ⟨fun _ => trivial, fun h => touch _ hb (h ▸ ha), fun _ => trivial⟩
  · exact ⟨fun h => absurd h (mw ha f1.1), mw ha f2.1, fun h => absurd h (sw ha f2.2)⟩
  · exact ⟨fun h => absurd h (mw ha f3.1), mw ha f4.1, fun h => absurd h (sw ha f4.2)⟩
  · exact ⟨fun h => absurd h.symm (mw hb f1.1), (sw hb f1.2).symm,
      fun h => absurd h.symm (sw hb f2.2)⟩
  · exact ⟨fun _ => trivial, fun h => c0 (left_eq_add.1 h), fun _ => trivial⟩
  · exact ⟨fun h => absurd h h1, h2, fun h => absurd (add_right_cancel h) h1⟩
  · exact ⟨fun h => absurd h.symm (mw hb f3.1), (sw hb f3.2).symm,
      fun h => absurd h.symm (sw hb f4.2)⟩
  · exact ⟨fun h => absurd h h1.symm, h3, fun h => absurd (add_right_cancel h) h1.symm⟩
  · exact ⟨fun _ => trivial, fun h => c0 (left_eq_add.1 h), fun _ => trivial⟩

/-- **Squares with three gaps.** A bundle with an even shift goes through `h + h` classes, `h ≥ 5`,
and the step `c` goes from each class to the one `h` places further. There are three places `X` such
that any two squares of `c`, from the class `0` to `h` or back and from the class `h - 1` to
`2 h - 1` or back, that avoid `X` are part of a set of squares that leaves one tour of the bundle
and one of `s`. -/
theorem exists_gaps [Finite A] [DecidableEq A] {m h : ℕ} {γ : ℤ} {p : ℤ → A} {c : A}
    (T : Tour s m (h + h) p γ) (h5 : 5 ≤ h) (hm : 3 ≤ m) (m2 : 2 ∣ m) (even : γ % 2 = 0)
    (c0 : c ≠ 0) (across : ∀ i, cls s (p i + c) = cls s (p (i + h))) :
    ∃ (ν : Equiv.Perm A) (X : Fin 3 → A), Along s p ν ∧ ∀ v₁ v₂ : A,
      (cls s v₁ = cls s (p 0) ∨ cls s v₁ = cls s (p h)) →
      (cls s v₂ = cls s (p (h - 1 : ℕ)) ∨ cls s v₂ = cls s (p (h + h - 1 : ℕ))) →
      v₁ ≠ X 0 → v₁ + c ≠ X 0 → v₂ ≠ X 1 → v₂ + c ≠ X 1 → v₂ ≠ X 2 → v₂ + c ≠ X 2 →
      ∃ B : Finset A, Free s B ∧ One ν (sw s B) ∧
        NoShared ![ν, Equiv.addRight c, Equiv.addRight c] ![B, {v₁}, {v₂}] ∧
        StepOne s ![ν, Equiv.addRight c, Equiv.addRight c] ![B, {v₁}, {v₂}] := by
  classical
  let _ : Fintype (A ⧸ AddSubgroup.zmultiples s) := Fintype.ofFinite _
  obtain ⟨ν', μ', L, hν', H', hμ', move', round', nz, order⟩ :=
    exists_ways (by omega) hm fun _ : Fin 3 => T
  have hν := hν' 0
  have H := H' 0
  have hμ := hμ' 0
  have move := move' 0
  have round := round' 0
  have : NeZero (Int.gcd γ m) := nz 0
  clear hν' H' hμ' move' round'
  generalize ν' 0 = ν at *
  generalize μ' 0 = μ at *
  have g2 : 2 ∣ Int.gcd γ m := Int.dvd_gcd (Int.dvd_of_emod_eq_zero even) (by exact_mod_cast m2)
  have gm : Int.gcd γ m ≤ m := Nat.le_of_dvd (by omega) (by
    exact_mod_cast Int.gcd_dvd_right γ (m : ℤ))
  have gp := NeZero.pos (Int.gcd γ m)
  have hN : Fintype.card (A ⧸ AddSubgroup.zmultiples s) = h + h := by
    rw [← Nat.card_eq_fintype_card, T.card_classes (by omega)]
  -- the classes, in their order
  let e : ℕ → A ⧸ AddSubgroup.zmultiples s := fun i => cls s (p i)
  have next : ∀ i, e (i + 1) = μ (e i) := fun i => by
    have := hν i 0
    simp only [pt, zero_smul, add_zero] at this
    simp only [e]
    rw [← hμ, this]; push_cast; rfl
  have inj : ∀ {i j : ℕ}, i < h + h → j < h + h → i ≠ j → e i ≠ e j := by
    intro i j h1 h2 h3 h4
    obtain ⟨z, hz⟩ := cls_eq.1 h4
    have := T.inj (i := (j : ℕ)) (i' := (i : ℕ)) (y := 0) (y' := z) (by simp [pt, hz])
    have := Int.eq_zero_of_abs_lt_dvd this (by rw [abs_lt]; omega)
    exact h3 (by omega)
  have surj : ∀ q, ∃ i < h + h, e i = q := by
    intro q
    have b : Function.Bijective fun i : Fin (h + h) => e i :=
      (Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j hij => by
        by_contra hh
        exact inj i.2 j.2 (fun h => hh (Fin.ext h)) hij, by simp [hN]⟩
    obtain ⟨i, hi⟩ := b.2 q
    exact ⟨i, i.2, hi⟩
  have wrap : ∀ i, e (i + (h + h)) = e i := fun i => by
    simp only [e]
    have := T.shift i
    push_cast at this ⊢
    rw [this, cls_shift]
  have ec : ∀ i : ℕ, cls s (p i) + cls s c = e (i + h) := fun i => by
    have := across i
    simp only [e]; push_cast; exact this
  -- the squares of the bundle
  let E₀ := ((Finset.univ.erase (e (h - 1))).erase (e h)).erase (e (h + h - 1))
  have mE : ∀ {q}, q ∈ E₀ ↔ q ≠ e (h + h - 1) ∧ q ≠ e h ∧ q ≠ e (h - 1) := by simp [E₀]
  have cE : E₀.card + 3 = h + h := by
    have h1 := Finset.card_erase_add_one (Finset.mem_univ (e (h - 1)))
    have h2 := Finset.card_erase_add_one (a := e h) (s := Finset.univ.erase (e (h - 1)))
      (Finset.mem_erase.2 ⟨inj (by omega) (by omega) (by omega), Finset.mem_univ _⟩)
    have h3 := Finset.card_erase_add_one (a := e (h + h - 1))
      (s := (Finset.univ.erase (e (h - 1))).erase (e h)) (Finset.mem_erase.2
        ⟨inj (by omega) (by omega) (by omega), Finset.mem_erase.2
          ⟨inj (by omega) (by omega) (by omega), Finset.mem_univ _⟩⟩)
    rw [Finset.card_univ, hN] at h1
    change (((Finset.univ.erase (e (h - 1))).erase (e h)).erase (e (h + h - 1))).card + 3 = _
    omega
  obtain ⟨x, a, k, ha, lt, hx, new, all⟩ := exists_first_tower H (by omega) (order ▸ gm) hμ round
    move (K := E₀) (by omega) (Or.inl ⟨by omega, by rw [Nat.odd_iff]; omega⟩) (e 1)
  refine ⟨ν, ![x (e 0), ν (x (e (h - 2))), ν (x (e (h + h - 2)))], hν, ?_⟩
  intro v₁ v₂ c1 c2 n1 n2 n3 n4 n5 n6
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at n1 n2 n3 n4 n5 n6
  have shc : ∀ (y : A), cls s (y + c) = cls s y + cls s c := fun _ => rfl
  have c1' : cls s v₁ = e 0 ∧ cls s (v₁ + c) = e h ∨ cls s v₁ = e h ∧ cls s (v₁ + c) = e 0 := by
    rcases c1 with h1 | h1
    · refine Or.inl ⟨by simpa [e] using h1, ?_⟩
      rw [shc, h1]; simpa using ec 0
    · refine Or.inr ⟨h1, ?_⟩
      rw [shc, h1, ec, ← zero_add (h + h), wrap]
  have c2' : cls s v₂ = e (h - 1) ∧ cls s (v₂ + c) = e (h + h - 1) ∨
      cls s v₂ = e (h + h - 1) ∧ cls s (v₂ + c) = e (h - 1) := by
    rcases c2 with h1 | h1
    · refine Or.inl ⟨h1, ?_⟩
      rw [shc, h1, ec, show h - 1 + h = h + h - 1 by omega]
    · refine Or.inr ⟨h1, ?_⟩
      rw [shc, h1, ec, show h + h - 1 + h = h - 1 + (h + h) by omega, wrap]
  have far' : ∀ y, ∀ z : ℤ, ν y ≠ y + z • s := fun y z h =>
    move (cls s y) (by rw [← hμ, h, cls_shift])
  -- which squares meet a class
  have base : ∀ {y i}, i + 1 < h + h → cls s y = e (i + 1) → ν.symm y ∈ E₀.image x →
      y = ν (x (e i)) := by
    intro y i hi hy hm
    obtain ⟨q, hq, h1⟩ := Finset.mem_image.1 hm
    have h2 : q = e i := by
      rw [← hx q, h1]
      exact μ.injective (by rw [← hμ, Equiv.apply_symm_apply, hy, next])
    rw [← h2, h1, Equiv.apply_symm_apply]
  have start : ∀ {y i}, cls s y = e i → y ∈ E₀.image x → y = x (e i) ∧ e i ∈ E₀ := by
    intro y i hy hm
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hm
    rw [hx] at hy
    exact ⟨by rw [hy], hy ▸ hq⟩
  have o0 : ∀ {y}, cls s y = e 0 → y ≠ x (e 0) → y ∉ E₀.image x ∧ ν.symm y ∉ E₀.image x := by
    intro y hy hn
    refine ⟨fun hm => hn (start hy hm).1, fun hm => ?_⟩
    obtain ⟨q, hq, h1⟩ := Finset.mem_image.1 hm
    have h2 : q = e (h + h - 1) := by
      rw [← hx q, h1]
      refine μ.injective ?_
      rw [← hμ, Equiv.apply_symm_apply, hy, ← next, show h + h - 1 + 1 = 0 + (h + h) by omega, wrap]
    exact (mE.1 hq).1 h2
  have oh : ∀ {y}, cls s y = e h → y ∉ E₀.image x ∧ ν.symm y ∉ E₀.image x := by
    intro y hy
    refine ⟨fun hm => (mE.1 (start hy hm).2).2.1 rfl, fun hm => ?_⟩
    obtain ⟨q, hq, h1⟩ := Finset.mem_image.1 hm
    have h2 : q = e (h - 1) := by
      rw [← hx q, h1]
      refine μ.injective ?_
      rw [← hμ, Equiv.apply_symm_apply, hy, ← next, show h - 1 + 1 = h by omega]
    exact (mE.1 hq).2.2 h2
  have ol : ∀ {y}, cls s y = e (h - 1) → y ≠ ν (x (e (h - 2))) →
      y ∉ E₀.image x ∧ ν.symm y ∉ E₀.image x := fun {y} hy hn =>
    ⟨fun hm => (mE.1 (start hy hm).2).2.2 rfl, fun hm => hn (base (by omega) (by
      rw [hy]; congr 1; omega) hm)⟩
  have oL : ∀ {y}, cls s y = e (h + h - 1) → y ≠ ν (x (e (h + h - 2))) →
      y ∉ E₀.image x ∧ ν.symm y ∉ E₀.image x := fun {y} hy hn =>
    ⟨fun hm => (mE.1 (start hy hm).2).1 rfl, fun hm => hn (base (by omega) (by
      rw [hy]; congr 1; omega) hm)⟩
  have far : ∀ w ∈ ({v₁, v₁ + c, v₂, v₂ + c} : Set A),
      w ∉ E₀.image x ∧ ν.symm w ∉ E₀.image x := by
    rintro w (rfl | rfl | rfl | rfl)
    · exact c1'.elim (fun h => o0 h.1 n1) fun h => oh h.1
    · exact c1'.elim (fun h => oh h.2) fun h => o0 h.2 n2
    · exact c2'.elim (fun h => ol h.1 n3) fun h => oL h.1 n5
    · exact c2'.elim (fun h => oL h.2 n6) fun h => ol h.2 n4
  -- the classes of the four places
  have apart : ∀ {w w'}, (cls s w = e 0 ∨ cls s w = e h) →
      (cls s w' = e (h - 1) ∨ cls s w' = e (h + h - 1)) → w ≠ w' := by
    rintro w w' (h1 | h1) (h2 | h2) rfl <;> rw [h1] at h2
    exacts [inj (by omega) (by omega) (by omega) h2, inj (by omega) (by omega) (by omega) h2,
      inj (by omega) (by omega) (by omega) h2, inj (by omega) (by omega) (by omega) h2]
  have r1 : cls s v₁ = e 0 ∨ cls s v₁ = e h := c1'.imp And.left And.left
  have r1' : cls s (v₁ + c) = e 0 ∨ cls s (v₁ + c) = e h := (c1'.imp And.right And.right).symm
  have r2 : cls s v₂ = e (h - 1) ∨ cls s v₂ = e (h + h - 1) := c2'.imp And.left And.left
  have r2' : cls s (v₂ + c) = e (h - 1) ∨ cls s (v₂ + c) = e (h + h - 1) :=
    (c2'.imp And.right And.right).symm
  have touch : ∀ b ∈ E₀.image x, ν b ∉ E₀.image x := fun b hb hb' => by
    obtain ⟨f, o⟩ := all (fun i => decide (Even i)) fun i _ => by
      rw [ne_eq, decide_eq_decide, Nat.even_add_one]; exact iff_not_self
    exact o.no_touch H.comm f far' (Finset.mem_union_left _ hb) (Finset.mem_union_left _ hb')
  have ns := noShared_across touch far c0 (apart r1 r2) (apart r1 r2') (apart r1' r2).symm
  -- one tour of `s`, before the stack
  let κ : Equiv.Perm (A ⧸ AddSubgroup.zmultiples s) := Equiv.addRight (cls s c)
  let E : Fin 3 → Finset (A ⧸ AddSubgroup.zmultiples s) := ![E₀, {cls s v₁}, {cls s v₂}]
  let xs : Fin 3 → A ⧸ AddSubgroup.zmultiples s → A :=
    ![x, Function.update x (cls s v₁) v₁, Function.update x (cls s v₂) v₂]
  have up : ∀ v q, cls s (Function.update x (cls s v) v q) = q := fun v q => by
    by_cases h : q = cls s v
    · subst h; simp
    · rw [Function.update_of_ne h, hx]
  have im : (fun r => (E r).image (xs r)) = ![E₀.image x, {v₁}, {v₂}] := by
    funext r; fin_cases r <;> simp [E, xs]
  have ene : ∀ i < h + h, e i ≠ e (i + 1) := fun i _ h => move (e i) (by rw [← next, ← h])
  have cross : ∀ {v i j}, cls s v = e i ∧ cls s (v + c) = e j ∨ cls s v = e j ∧
      cls s (v + c) = e i →
      i < h + h → j < h + h → i ≠ j → (cols κ {cls s v}).Adj (e i) (e j) := by
    intro v i j hv hi hj ij
    refine (fromRel_adj _ _ _).2 ⟨inj hi hj ij, ?_⟩
    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by simp [h1], by rw [← h1, ← h2]; rfl⟩
    · exact Or.inr ⟨by simp [h1], by rw [← h1, ← h2]; rfl⟩
  have step : StepOne s ![ν, Equiv.addRight c, Equiv.addRight c] ![E₀.image x, {v₁}, {v₂}] := by
    have := stepOne_of_tree (ν := ![ν, Equiv.addRight c, Equiv.addRight c]) (μ := ![μ, κ, κ])
      (E := E) (x := xs) (forall_fin_three.2 ⟨hμ, fun _ => rfl, fun _ => rfl⟩)
      (forall_fin_three.2 ⟨hx, up v₁, up v₂⟩)
      (isTree_of_connected (connected_gaps (e := e) (h := h) (by omega) next ene surj
        (fun i h1 h2 h3 h4 => mE.2 ⟨inj h1 (by omega) (by omega), inj h1 (by omega) (by omega),
          inj h1 (by omega) (by omega)⟩) (cross c1' (by omega) (by omega) (by omega))
        (cross c2' (by omega) (by omega) (by omega))) ?_) ?_ (by rw [im]; exact ns)
    · rwa [im] at this
    all_goals
      rw [Fin.sum_univ_three, hN]
      change E₀.card + 1 + 1 + 1 = _
      omega
  -- the stack
  have a2 : cls s (ν a) = e 2 := by rw [hμ, ha, ← next]
  have a3 : cls s (ν (ν a)) = e 3 := by rw [hμ, a2, ← next]
  have off : ∀ {y i j}, cls s y = e j → 1 ≤ j → j < 4 → i < 2 * k → L 0 y = L 0 a + (i : ℕ) →
      Off ![ν, Equiv.addRight c, Equiv.addRight c] ![E₀.image x, {v₁}, {v₂}] y := by
    intro y i j hy h1 h4 hi hL
    have main : ∀ {z}, L 0 z = L 0 a + (i : ℕ) → z ∉ E₀.image x := by
      intro z hz hm
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hm
      exact new i hi q hq hz
    have n0 : ∀ {w}, (cls s w = e 0 ∨ cls s w = e h) ∨ (cls s w = e (h - 1) ∨
        cls s w = e (h + h - 1)) → y ≠ w := by
      rintro w hw rfl
      rcases hw with (h2 | h2) | h2 | h2 <;> rw [hy] at h2 <;>
        exact inj (by omega) (by omega) (by omega) h2
    refine forall_fin_three.2 ⟨⟨main hL, main ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · change L 0 (ν.symm y) = _
      rw [← H.next, Equiv.apply_symm_apply, hL]
    · simpa using n0 (Or.inl r1)
    · simpa [← sub_eq_add_neg, sub_eq_iff_eq_add] using n0 (Or.inl r1')
    · simpa using n0 (Or.inr r2)
    · simpa [← sub_eq_add_neg, sub_eq_iff_eq_add] using n0 (Or.inr r2')
  have W : Site s ![ν, Equiv.addRight c, Equiv.addRight c] ![E₀.image x, {v₁}, {v₂}] 0 a (ν a)
      (ν (ν a)) (twoByTwo 0 (fun _ => true) k) :=
    { comm := H.comm
      ab := rfl
      bc := rfl
      nab := by rw [ha, a2]; exact inj (by omega) (by omega) (by omega)
      nac := by rw [ha, a3]; exact inj (by omega) (by omega) (by omega)
      nbc := by rw [a2, a3]; exact inj (by omega) (by omega) (by omega)
      lt := fun i hi => (mem_all.1 hi).trans lt
      off := fun i hi => ⟨
        off (j := 1) (by rw [cls_height, ha]) (by omega) (by omega) (mem_all.1 hi)
          (H.add_nsmul _ _),
        off (j := 2) (by rw [cls_height, a2]) (by omega) (by omega) (mem_all.1 hi)
          (by rw [H.add_nsmul, H.next]),
        off (j := 3) (by rw [cls_height, a3]) (by omega) (by omega) (mem_all.1 hi)
          (by rw [H.add_nsmul, H.next, H.next])⟩ }
  obtain ⟨t, z, alt⟩ := step.exists_tower ns lt W
  obtain ⟨free, o⟩ := all t fun i hi =>
    alt i (mem_all.2 (Nat.lt_of_succ_lt hi)) (mem_all.2 hi)
  have pe : put ![E₀.image x, {v₁}, {v₂}] 0 (tower s a (ν a) (twoByTwo 0 (fun _ => true) k) t) =
      ![E₀.image x ∪ tower s a (ν a) (twoByTwo 0 (fun _ => true) k) t, {v₁}, {v₂}] := by
    funext r; fin_cases r <;> simp [put]
  exact ⟨_, free, o, pe ▸ W.noShared ns, pe ▸ z⟩

end LiftedTours
