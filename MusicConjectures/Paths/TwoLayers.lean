module

public import MusicConjectures.Paths.EvenLayers

/-!
# Six neighbours, two layers and two steep tours

`b` and `c` stay in a layer `H`, and `a` leads from each of two layers to the other. If `a` alone
makes two tours, there is one gap between the layers, and few exchanges are needed.

* `one_of_two`: one exchange joins the two steep tours, and a second one, between two places of the
  same tour, leaves them in one piece. This serves when `2 a` and one of `b`, `c` are in the same
  half of the layer (`layered_two`).
* **`isHamiltonDecomposableInto_of_two_layers`**: the theorem in any finite commutative group.

If neither `b` nor `c` is in the half of `2 a`, a map to `ZMod 2` stands in the way, and
`EvenLayers.lean` makes three exchanges.

The preprint of Q. Peng and P. Wu (December 2026, zenodo.25071137), unconfirmed, claims these
cases.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers TourDirection ColourSwitch

universe u

variable {T : Type u} [AddCommGroup T] {C : Bool → SimpleGraph T}
  {e : Bool → ℕ → Option (T × T)} {s : T} {B : Finset T}

/-! ### Two exchanges in one gap -/

/-- Equal from place to place, up to the first place that is not whole. -/
theorem climb_steps {α : Type*} {G : T → α} {x : T} {j : ℕ}
    (h : ∀ n, 0 < n → n < j → G (x + n • s) = G (x + n • s + s)) :
    ∀ n, 0 < n → n ≤ j → G (x + n • s) = G (x + s) := by
  intro n h1
  induction n, Nat.succ_le_of_lt h1 using Nat.le_induction with
  | base => intro _; simp
  | succ n hn ih => intro h2; rw [succ_nsmul, ← add_assoc, ← h n hn h2, ih hn (by omega)]

/-- **Two exchanges in the only gap.** `u v` joins two tours, and `p`, `q` are places of the tour of
`u`. There is one steep tour. -/
theorem one_of_two {σ : (Fin (1 + 1) × T) × Bool → (Fin (1 + 1) × T) × Bool}
    (S : State C 1 B e σ) {u v p q : T} {M i j : ℕ} (hM : (M + 1) • s = 0)
    (hp : p = u + i • s) (hj : 0 < j) (hjM : j ≤ M) (hq : q = p + j • s)
    (inj : ∀ n ≤ M, ∀ n' ≤ M, n • s = n' • s → n = n')
    (apart : ∀ n n' : ℕ, u + n • s ≠ v + n' • s)
    (cover : ∀ t, ∃ n ≤ M, t = u + n • s ∨ t = v + n • s) {r : Bool}
    (e1 : e r 0 = some (u, v) ∨ e r 0 = some (v, u))
    (e2 : e (!r) 0 = some (p, q) ∨ e (!r) 0 = some (q, p)) (e3 : ∀ r, e r 1 = none) :
    One (up 1 s) σ := by
  intro P ⟨hP, hS⟩
  obtain ⟨L, hL⟩ : ∃ L : T → Bool, ∀ t, L t = P (pt 1 0 t, false) := ⟨_, fun _ => rfl⟩
  have vert : ∀ t, P (pt 1 1 t, false) = P (pt 1 0 t, true) := fun t => by
    have := hP (pt 1 0 t, true)
    rwa [tie, ite_eq_left rfl, up_pt one_pos] at this
  have mid : ∀ t, P (pt 1 1 t, true) = P (pt 1 0 t, true) := fun t => by
    have := hS (pt 1 1 t, true)
    rw [S.whole le_rfl (by intro r' p' q' h; rw [e3] at h; cases h) true] at this
    rw [← this, ← vert]; rfl
  have high : ∀ t, P (pt 1 0 t, true) = L (t + s) := fun t => by
    have := hP (pt 1 1 t, true)
    rw [tie, ite_eq_left rfl, up_last] at this
    rw [hL, this, mid]
  have two : ∀ {r' x y}, e r' 0 = some (x, y) ∨ e r' 0 = some (y, x) →
      L x = L y ∧ L (x + s) = L (y + s) := fun {r' x y} h => by
    rw [hL, hL, ← high, ← high]
    rcases h with h | h
    · rw [← (S.done h false).1, ← (S.done h true).1, hS, hS]; exact ⟨rfl, rfl⟩
    · rw [← (S.done h false).2, ← (S.done h true).2, hS, hS]; exact ⟨rfl, rfl⟩
  have whole : ∀ t, t ≠ u → t ≠ v → t ≠ p → t ≠ q → L t = L (t + s) := fun t h1 h2 h3 h4 => by
    rw [hL, ← high]
    have := hS (pt 1 0 t, true)
    rwa [S.whole (Nat.zero_le _) (fun r' p' q' h => ?_) true] at this
    obtain rfl | rfl : r' = r ∨ r' = !r := by cases r <;> cases r' <;> simp
    · rcases e1 with k | k <;> rw [k] at h <;> cases h
      exacts [⟨h1, h2⟩, ⟨h2, h1⟩]
    · rcases e2 with k | k <;> rw [k] at h <;> cases h
      exacts [⟨h3, h4⟩, ⟨h4, h3⟩]
  have ne : ∀ (w : T) {n n'}, n ≤ M → n' ≤ M → n ≠ n' → w + n • s ≠ w + n' • s :=
    fun w {n n'} h1 h2 h3 h => h3 (inj n h1 n' h2 (add_left_cancel h))
  have back : ∀ w : T, w + (M + 1) • s = w := fun w => by rw [hM, add_zero]
  have zero : ∀ w : T, w + 0 • s = w := fun w => by rw [zero_smul, add_zero]
  obtain ⟨u1, u2⟩ := two e1
  obtain ⟨p1, p2⟩ := two e2
  -- the tour of `v`
  have hpu : ∀ n : ℕ, p + n • s = u + (i + n) • s := fun n => by rw [hp, add_assoc, ← add_smul]
  have hqu : q = u + (i + j) • s := by rw [hq, hpu]
  have cv := climb_steps (G := L) (x := v) (j := M + 1) fun n h1 h2 => whole _
    (by rw [← zero u]; exact (apart _ _).symm)
    (by nth_rw 2 [← zero v]; exact ne v (by omega) (Nat.zero_le _) h1.ne')
    (by rw [hp]; exact (apart _ _).symm) (by rw [hqu]; exact (apart _ _).symm)
  have v1 : L v = L (v + s) := by
    have := cv (M + 1) (by omega) le_rfl
    rwa [back] at this
  -- so `u` is as good as whole
  have hu : L u = L (u + s) := by rw [u1, v1, u2]
  have good : ∀ t, (∀ n : ℕ, t ≠ v + n • s) → t ≠ p → t ≠ q → L t = L (t + s) :=
    fun t h1 h2 h3 => by
      by_cases h : t = u
      · rw [h, hu]
      · exact whole t h (by simpa using h1 0) h2 h3
  have nv : ∀ n n' : ℕ, p + n • s ≠ v + n' • s := fun n n' => by rw [hpu]; exact apart _ _
  have c1 := climb_steps (G := L) (x := p) (j := j) fun n h1 h2 => good _ (nv n)
    (by nth_rw 2 [← zero p]; exact ne p (by omega) (Nat.zero_le _) h1.ne')
    (by rw [hq]; exact ne p (by omega) hjM h2.ne)
  have hqn : ∀ n : ℕ, q + n • s = p + (j + n) • s := fun n => by rw [hq, add_assoc, ← add_smul]
  have c2 := climb_steps (G := L) (x := q) (j := M + 1 - j) fun n h1 h2 => good _
    (fun n' => by rw [hqn]; exact nv _ _)
    (by rw [hqn]; nth_rw 2 [← zero p]; exact ne p (by omega) (Nat.zero_le _) (by omega))
    (by rw [hqn, hq]; exact ne p (by omega) hjM (by omega))
  have q1 : L q = L (p + s) := by rw [hq]; exact c1 j hj le_rfl
  have q2 : L p = L (q + s) := by
    have := c2 (M + 1 - j) (by omega) le_rfl
    rwa [hqn, show j + (M + 1 - j) = M + 1 by omega, back] at this
  have hp' : L p = L (p + s) := by rw [p1, q1]
  have hq' : L q = L (q + s) := by rw [← p1, q2]
  have all' : ∀ t, L t = L (t + s) := fun t => by
    obtain ⟨n, hn, rfl | rfl⟩ := cover t
    · by_cases h1 : u + n • s = p
      · rw [h1, hp']
      by_cases h2 : u + n • s = q
      · rw [h2, hq']
      exact good _ (apart n) h1 h2
    · rcases Nat.eq_zero_or_pos n with rfl | h0
      · rw [zero, v1]
      · rw [cv n h0 (by omega), add_assoc, ← succ_nsmul, cv (n + 1) (by omega) (by omega)]
  have run : ∀ (w : T) (n : ℕ), L (w + n • s) = L w := fun w n => by
    induction n with
    | zero => rw [zero]
    | succ n ih => rw [succ_nsmul, ← add_assoc, ← all', ih]
  have all : ∀ t, L t = L u := fun t => by
    obtain ⟨n, -, rfl | rfl⟩ := cover t
    · exact run u n
    · rw [run, ← u1]
  have fin : ∀ x, P x = L u := by
    rintro ⟨x, β⟩
    obtain ⟨g, hg, t, rfl⟩ := exists_pt x
    rcases Nat.eq_zero_or_pos g with rfl | h0
    · cases β
      · rw [← hL, all]
      · rw [high, all]
    · obtain rfl : g = 1 := by omega
      cases β
      · rw [vert, high, all]
      · rw [mid, high, all]
  intro x y
  rw [fin x, fin y]

/-- At each place one cycle has an edge of the step `q`, and the other one of the step `p`. -/
theorem exists_both {p q : T} (st : Steps p q) (hD : ∀ r v, ((C r).neighborSet v).encard = 2)
    (hsup : C false ⊔ C true = circulantGraph {p, q}) (t : T) : ∃ r y z,
      (y = t + q ∨ y = t - q) ∧ (z = t + p ∨ z = t - p) ∧ (C r).Adj t y ∧ (C !r).Adj t z := by
  have ex : ∀ {y}, (circulantGraph {p, q}).Adj t y → ∃ r, (C r).Adj t y := fun h => by
    rw [← hsup] at h
    exact h.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  have ad : ∀ {d}, d ≠ 0 → (d = p ∨ d = -p ∨ d = q) → (circulantGraph {p, q}).Adj t (t + d) := by
    intro d h0 h
    rw [circulantGraph_adj]
    refine ⟨fun h' => h0 (by simpa using h'), ?_⟩
    rcases h with rfl | rfl | rfl <;> simp
  obtain ⟨r, hr⟩ := ex (ad st.symm.left_ne (Or.inr (Or.inr rfl)))
  obtain ⟨r₁, h₁⟩ := ex (ad st.left_ne (Or.inl rfl))
  by_cases h : r₁ = r
  swap
  · obtain rfl : r₁ = !r := by cases r <;> cases r₁ <;> simp at h ⊢
    exact ⟨r, _, _, Or.inl rfl, Or.inl rfl, hr, h₁⟩
  subst h
  obtain ⟨r₂, h₂⟩ := ex (ad (neg_ne_zero.2 st.left_ne) (Or.inr (Or.inl rfl)))
  by_cases h : r₂ = r₁
  swap
  · obtain rfl : r₂ = !r₁ := by cases r₁ <;> cases r₂ <;> simp at h ⊢
    exact ⟨r₁, _, _, Or.inl rfl, Or.inr (sub_eq_add_neg _ _).symm, hr, h₂⟩
  subst h
  exfalso
  obtain ⟨x, y, hxy, h⟩ := Set.encard_eq_two.1 (hD r₂ t)
  have m : ∀ {w}, (C r₂).Adj t w → w = x ∨ w = y := fun h' => by
    rw [← mem_neighborSet, h] at h'; simpa using h'
  have d1 : t + p ≠ t + q := fun h => st.ne (add_left_cancel h)
  have d2 : t + p ≠ t + -p := fun h => st.left (by
    have := add_left_cancel h
    nth_rw 1 [this]; simp)
  have d3 : t + q ≠ t + -p := fun h => st.ne_neg (by
    have := add_left_cancel h
    rw [this, add_neg_cancel])
  rcases m hr with a | a <;> rcases m h₁ with b | b <;> rcases m h₂ with c | c <;>
    first
    | exact d1 (b.trans a.symm)
    | exact d2 (b.trans c.symm)
    | exact d3 (a.trans c.symm)

/-- An edge of the step `q` in one cycle and one of the step `p` in the other, with four different
ends. -/
theorem exists_apart_steps [Finite T] {p q : T} (st : Steps p q)
    (hD : ∀ r v, ((C r).neighborSet v).encard = 2)
    (hsup : C false ⊔ C true = circulantGraph {p, q}) (hT : 19 ≤ Nat.card T) :
    ∃ r x y u v, (y = x + q ∨ y = x - q) ∧ (v = u + p ∨ v = u - p) ∧ (C r).Adj x y ∧
      (C !r).Adj u v ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v := by
  classical
  have := Fintype.ofFinite T
  rw [Nat.card_eq_fintype_card] at hT
  -- the places near `t`
  let F : T → Finset T := fun t => (({0, q, -q} : Finset T) ×ˢ ({0, p, -p} : Finset T)).image
    fun d => t + d.1 - d.2
  have hF : ∀ t, (F t).card ≤ 9 := fun t => Finset.card_image_le.trans (by
    rw [Finset.card_product]
    exact Nat.mul_le_mul Finset.card_le_three Finset.card_le_three)
  have pick : ∀ E : Finset T, E.card ≤ 18 → ∃ x, x ∉ E := fun E hE => by
    by_contra h
    push Not at h
    have : E = Finset.univ := Finset.eq_univ_iff_forall.2 h
    rw [this, Finset.card_univ] at hE
    omega
  have far : ∀ {x u y v : T}, u ∉ F x → (y = x + q ∨ y = x - q) → (v = u + p ∨ v = u - p) →
      x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v := by
    intro x u y v h hy hv
    have h : ∀ d ∈ ({0, q, -q} : Finset T), ∀ d' ∈ ({0, p, -p} : Finset T), x + d - d' ≠ u :=
      fun d hd d' hd' h' => h (Finset.mem_image.2 ⟨(d, d'), Finset.mk_mem_product hd hd', h'⟩)
    have z : ∀ d ∈ ({0, q, -q} : Finset T), x + d ≠ u ∧ x + d ≠ v := fun d hd => by
      refine ⟨by simpa using h d hd 0 (by simp), fun h' => ?_⟩
      rcases hv with rfl | rfl
      · exact h d hd p (by simp) (by rw [h']; abel)
      · exact h d hd (-p) (by simp) (by rw [h']; abel)
    have z0 := z 0 (by simp)
    rw [add_zero] at z0
    refine ⟨z0.1, z0.2, ?_⟩
    rcases hy with rfl | rfl
    · exact z q (by simp)
    · rw [sub_eq_add_neg]; exact z (-q) (by simp)
  have sym : ∀ {x u}, u ∉ F x → x ∉ F u := by
    intro x u h h'
    refine h ?_
    obtain ⟨⟨d, d'⟩, hd, e⟩ := Finset.mem_image.1 h'
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hd
    refine Finset.mem_image.2 ⟨(-d, -d'), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, neg_eq_zero, neg_inj]
      obtain ⟨h1, h2⟩ := hd
      constructor
      · rcases h1 with h | h | h <;> simp [h]
      · rcases h2 with h | h | h <;> simp [h]
    · dsimp only at e ⊢
      rw [← e]; abel
  have both := exists_both st hD hsup
  obtain ⟨t₂, h₂⟩ := pick (F 0) ((hF 0).trans (by omega))
  obtain ⟨t₃, h₃⟩ := pick (F 0 ∪ F t₂) ((Finset.card_union_le _ _).trans (by
    have := hF 0; have := hF t₂; omega))
  rw [Finset.notMem_union] at h₃
  obtain ⟨r₁, y₁, z₁, a₁, b₁, c₁, d₁⟩ := both 0
  obtain ⟨r₂, y₂, z₂, a₂, b₂, c₂, d₂⟩ := both t₂
  obtain ⟨r₃, y₃, z₃, a₃, b₃, c₃, d₃⟩ := both t₃
  rcases (by cases r₁ <;> cases r₂ <;> cases r₃ <;> simp : r₁ = r₂ ∨ r₁ = r₃ ∨ r₂ = r₃) with
    rfl | rfl | rfl
  · exact ⟨_, _, _, _, _, a₁, b₂, c₁, d₂, far h₂ a₁ b₂⟩
  · exact ⟨_, _, _, _, _, a₁, b₃, c₁, d₃, far h₃.1 a₁ b₃⟩
  · exact ⟨_, _, _, _, _, a₂, b₃, c₂, d₃, far h₃.2 a₂ b₃⟩

/-- **Two layers of 19 places or more.** They lead back to the first layer moved by `s`, whose
multiples are half of the layer; `q` is in this half, and `p` in the other. Then there are three
Hamilton cycles. -/
theorem layered_two [Finite T] {p q : T} (st : Steps p q)
    (hpq : AddSubgroup.closure {p, q} = ⊤) (hT : 19 ≤ Nat.card T)
    (hs : (AddSubgroup.zmultiples s).index = 2) (np : p ∉ AddSubgroup.zmultiples s)
    (nq : q ∈ AddSubgroup.zmultiples s) : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (circulantGraph {p, q}) 2 ⊔ steep (Equiv.addRight s) 2) 3 := by
  classical
  obtain ⟨C, hC, hd, hsup⟩ := exists_two_cycles st hpq
  have hD : ∀ r v, ((C r).neighborSet v).encard = 2 := fun r v =>
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      (hC r)).2.2.1.2 v
  obtain ⟨r, x, y, u, v, hy, hv, axy, auv, n1, n2, n3, n4⟩ := exists_apart_steps st hD hsup hT
  -- the places
  have o0 : 0 < addOrderOf s := addOrderOf_pos s
  obtain ⟨M, hM⟩ : ∃ M, addOrderOf s = M + 1 := ⟨addOrderOf s - 1, by omega⟩
  have hMs : (M + 1) • s = 0 := by rw [← hM]; exact addOrderOf_nsmul_eq_zero s
  have mem : ∀ {x}, x ∈ AddSubgroup.zmultiples s → ∃ n ≤ M, x = n • s := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := (mem_zmultiples_iff_mem_range_addOrderOf (x := s)).1 hx |> fun h => by
      simpa using h
    exact ⟨n, by omega, rfl⟩
  have inj : ∀ n ≤ M, ∀ n' ≤ M, n • s = n' • s → n = n' := fun n h1 n' h2 h => by
    have h3 := nsmul_eq_nsmul_iff_modEq.1 h
    rw [hM] at h3
    exact h3.eq_of_lt_of_lt (by omega) (by omega)
  have two : ∀ {x y}, x ∉ AddSubgroup.zmultiples s → y ∉ AddSubgroup.zmultiples s →
      x - y ∈ AddSubgroup.zmultiples s := fun {x y} h1 h2 => by
    have := (AddSubgroup.add_mem_iff_of_index_two hs (a := x) (b := -y)).2
      (by simp [h1, h2])
    rwa [← sub_eq_add_neg] at this
  have hvu : v - u ∉ AddSubgroup.zmultiples s := by
    rcases hv with rfl | rfl
    · rwa [add_sub_cancel_left]
    · rwa [sub_sub_cancel_left, neg_mem_iff]
  have hyx : y - x ∈ AddSubgroup.zmultiples s := by
    rcases hy with rfl | rfl
    · rwa [add_sub_cancel_left]
    · rwa [sub_sub_cancel_left, neg_mem_iff]
  obtain ⟨j, hj, hj'⟩ := mem hyx
  have ey : y = x + j • s := by rw [← hj']; abel
  have j0 : 0 < j := Nat.pos_of_ne_zero fun h => axy.ne (by rw [ey, h]; simp)
  have S0 : State C 1 (∅ : Finset T) (fun _ _ => none) fun a => (a.1, !a.2) := State.start
  have S1 := S0.put (r := !r) (g := 0) (p := u) (q := v) rfl (by simp) (Nat.zero_le _) auv
    (by simp) (by simp)
  have S2 := S1.put (r := r) (g := 0) (p := x) (q := y) (by simp [put])
    (fun p' q' h => by
      have h : u = p' ∧ v = q' := by simpa [put] using h
      rw [← h.1, ← h.2]
      exact ⟨n1, n2, n3, n4⟩) (Nat.zero_le _) axy (by simp) (by simp [put])
  have e1 : ∀ u' v', (u' = u ∧ v' = v ∨ u' = v ∧ v' = u) →
      put (put (fun _ _ => none) (!r) 0 u v) r 0 x y (!r) 0 = some (u', v') ∨
      put (put (fun _ _ => none) (!r) 0 u v) r 0 x y (!r) 0 = some (v', u') := by
    rintro u' v' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [put]
  -- `u'` is the end of `u v` in the tour of `x`
  have key : ∀ u' v', (u' = u ∧ v' = v ∨ u' = v ∧ v' = u) → v' - u' ∉ AddSubgroup.zmultiples s →
      x - u' ∈ AddSubgroup.zmultiples s → Strands.One (up 1 s)
        (exch (exch (fun a : (Fin (1 + 1) × T) × Bool => (a.1, !a.2)) (pt 1 0 u) (pt 1 0 v))
          (pt 1 0 x) (pt 1 0 y)) := by
    intro u' v' h h1 h2
    obtain ⟨i, -, hi'⟩ := mem h2
    refine one_of_two S2 (u := u') (v := v') (p := x) (q := y) (M := M) (i := i) (j := j)
      (r := !r) hMs (by rw [← hi']; abel) j0 hj ey inj (fun n n' h => h1 ?_) (fun t => ?_)
      (e1 u' v' h) (by simp [put]) (by simp [put])
    · have : v' - u' = n • s - n' • s := by rw [sub_eq_sub_iff_add_eq_add, ← h]; abel
      rw [this]
      exact sub_mem (AddSubgroup.nsmul_mem_zmultiples s n) (AddSubgroup.nsmul_mem_zmultiples s n')
    · by_cases h3 : t - u' ∈ AddSubgroup.zmultiples s
      · obtain ⟨n, hn, h⟩ := mem h3
        exact ⟨n, hn, Or.inl (by rw [← h]; abel)⟩
      · have h4 := two h3 h1
        rw [sub_sub_sub_cancel_right] at h4
        obtain ⟨n, hn, h⟩ := mem h4
        exact ⟨n, hn, Or.inr (by rw [← h]; abel)⟩
  have one : Strands.One (up 1 s)
        (exch (exch (fun a : (Fin (1 + 1) × T) × Bool => (a.1, !a.2)) (pt 1 0 u) (pt 1 0 v))
          (pt 1 0 x) (pt 1 0 y)) := by
    by_cases h : x - u ∈ AddSubgroup.zmultiples s
    · exact key u v (Or.inl ⟨rfl, rfl⟩) hvu h
    · refine key v u (Or.inr ⟨rfl, rfl⟩) (by rwa [← neg_sub, neg_mem_iff]) ?_
      have := two h hvu
      rwa [sub_sub_sub_cancel_right] at this
  have s0 : s ≠ 0 := by
    rintro rfl
    rw [AddSubgroup.zmultiples_zero_eq_bot, AddSubgroup.index_bot] at hs
    omega
  rw [← hsup]
  refine S2.isHamiltonDecomposableInto hC hd (Or.inr ⟨rfl, s0, by omega⟩) (fun r' g hg => ?_)
    (fun r' => by simp [put]) one
  obtain rfl : g = 0 := by omega
  obtain rfl | rfl : r' = r ∨ r' = !r := by cases r <;> cases r' <;> simp
  all_goals simp [put]

/-- **Six neighbours, two layers, two steep tours.** `a`, `b`, `c` generate a finite commutative
group. `b` and `c` reach a subgroup `H` of 19 elements or more with two classes. The multiples of
`2 a` are half of `H`, and hold `b` or `c`. Then the graph splits into three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_two_layers {A : Type u} [AddCommGroup A] [Finite A]
    {a b c : A} {H : AddSubgroup A} (st : Steps b c) (hH : AddSubgroup.closure {b, c} = H)
    (hg : AddSubgroup.closure {a, b, c} = ⊤) (hx : H.index = 2) (hN : 19 ≤ Nat.card H)
    (hs : (AddSubgroup.zmultiples (2 • a)).relIndex H = 2)
    (h : b ∈ AddSubgroup.zmultiples (2 • a) ∨ c ∈ AddSubgroup.zmultiples (2 • a)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
  have main : ∀ {b c : A}, Steps b c → AddSubgroup.closure {b, c} = H →
      AddSubgroup.closure {a, b, c} = ⊤ → c ∈ AddSubgroup.zmultiples (2 • a) →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
    intro b c st hH hg hc
    obtain ⟨b', c', s, eb, ec, es, st', cl, hidx, ⟨ψ⟩⟩ := exists_layers st hH hg (by omega)
    refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1 ?_
    rw [hx] at es ⊢
    rw [← es, hidx] at hs
    have nc : c' ∈ AddSubgroup.zmultiples s := by
      obtain ⟨k, hk⟩ := hc
      exact ⟨k, Subtype.ext (by simpa [es, ec] using hk)⟩
    refine layered_two st' cl hN hs (fun nb => ?_) nc
    have : AddSubgroup.closure {b', c'} ≤ AddSubgroup.zmultiples s := by
      rw [AddSubgroup.closure_le]
      rintro x (rfl | rfl) <;> assumption
    rw [cl, top_le_iff] at this
    rw [this, AddSubgroup.index_top] at hs
    omega
  rcases h with h | h
  · rw [Set.pair_comm] at hH hg ⊢
    exact main st.symm hH hg h
  · exact main st hH hg h

end LayerStages
