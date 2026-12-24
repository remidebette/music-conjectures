module

public import KnownResults.Combinatorics.Graph.IGraphPattern

/-!
# How a window fits on an I-graph

Let `a`, `b` generate `ZMod n`, and let the I-graph with steps `a`, `b` have `t` outer cycles and `t'` inner ones. Then
`n = t * t' * N`, an outer cycle has `t' * N` notes and an inner one `t * N`, and `t'` steps of `a` are `t * V` steps of
`b`, with `V` prime to `N`. A window of `t` rows whose columns `c` have the **position** `pos c`, congruent to `(c / t')
* V` modulo `N`, fits on the I-graph when `ρ` sends each column to the next one of its class modulo `t'`, in the cyclic
  order of positions.

* **`SimpleGraph.exists_frame`**: the numbers `N` and `V`.
* **`SimpleGraph.Frame.fits`**: the criterion.

**Source.** Ours.
-/

@[expose] public section

namespace SimpleGraph

variable {n : ℕ} {a b : ZMod n} {t t' N V : ℕ}

/-- The arithmetic of an I-graph with `t` outer and `t'` inner cycles. -/
structure Frame (a b : ZMod n) (t t' N V : ℕ) : Prop where
  posT : 0 < t
  posT' : 0 < t'
  posN : 0 < N
  card : n = t * t' * N
  row : ∀ c l c' l' : ℕ, c • a + l • b = c' • a + l' • b → l ≡ l' [MOD t]
  col : ∀ c l c' l' : ℕ, c • a + l • b = c' • a + l' • b → c ≡ c' [MOD t']
  ordA : addOrderOf a = t' * N
  ordB : addOrderOf b = t * N
  rel : t' • a = (t * V) • b
  lt : V < N
  coprime : V.Coprime N
  cop : t.Coprime t'
  span : AddSubgroup.closure {a, b} = ⊤
  idxA : (AddSubgroup.zmultiples a).index = t
  idxB : (AddSubgroup.zmultiples b).index = t'

private theorem index_dvd_val [NeZero n] (a : ZMod n) : (AddSubgroup.zmultiples a).index ∣ a.val := by
  have h1 := addOrderOf_mul_index a
  have h2 : addOrderOf a = n / n.gcd a.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    exact ZMod.addOrderOf_coe _ (NeZero.ne n)
  have h3 : addOrderOf a * n.gcd a.val = n := by rw [h2]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  rw [Nat.eq_of_mul_eq_mul_left (addOrderOf_pos a) (h1.trans h3.symm)]
  exact Nat.gcd_dvd_right _ _

private theorem row_aux [NeZero n] (hab : AddSubgroup.closure {a, b} = ⊤) {c l c' l' : ℕ}
    (h : c • a + l • b = c' • a + l' • b) : l ≡ l' [MOD (AddSubgroup.zmultiples a).index] := by
  set t := (AddSubgroup.zmultiples a).index
  have ht : t ∣ n := ⟨_, (addOrderOf_mul_index a).symm.trans (mul_comm _ _)⟩
  let f := ZMod.castHom ht (ZMod t)
  have ha : f a = 0 := by
    rw [← ZMod.natCast_zmod_val a, map_natCast]; exact (ZMod.natCast_eq_zero_iff _ _).2 (index_dvd_val a)
  obtain ⟨i, j, hij⟩ := AddSubgroup.mem_closure_pair.1 (hab ▸ AddSubgroup.mem_top (1 : ZMod n))
  have h1 : (j : ZMod t) * f b = 1 := by
    have := congrArg f hij
    rw [map_add, map_zsmul, map_zsmul, ha, smul_zero, zero_add, map_one, zsmul_eq_mul] at this
    exact this
  have h2 : (l : ZMod t) * f b = l' * f b := by
    have := congrArg f h
    rw [map_add, map_add, map_nsmul, map_nsmul, map_nsmul, map_nsmul, ha, smul_zero, smul_zero, zero_add, zero_add,
      nsmul_eq_mul, nsmul_eq_mul] at this
    exact this
  refine (ZMod.natCast_eq_natCast_iff _ _ _).1 ?_
  linear_combination (j : ZMod t) * h2 + (l' - l : ZMod t) * h1

theorem exists_frame [NeZero n] (hab : AddSubgroup.closure {a, b} = ⊤) :
    ∃ N V, Frame a b (AddSubgroup.zmultiples a).index (AddSubgroup.zmultiples b).index N V := by
  set t := (AddSubgroup.zmultiples a).index with ht
  set t' := (AddSubgroup.zmultiples b).index with ht'
  have h1 := addOrderOf_mul_index a
  have h2 := addOrderOf_mul_index b
  rw [← ht] at h1
  rw [← ht'] at h2
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have t0 : 0 < t := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  have t0' : 0 < t' := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  have hba : AddSubgroup.closure {b, a} = ⊤ := by rwa [Set.pair_comm]
  have hrow : ∀ c l c' l' : ℕ, c • a + l • b = c' • a + l' • b → l ≡ l' [MOD t] := fun _ _ _ _ h => row_aux hab h
  have hcol : ∀ c l c' l' : ℕ, c • a + l • b = c' • a + l' • b → c ≡ c' [MOD t'] := fun _ _ _ _ h =>
    row_aux hba (by rwa [add_comm, add_comm (_ • b)])
  have hd : t.Coprime t' := by
    have hdn : t.gcd t' ∣ n := (Nat.gcd_dvd_left _ _).trans ⟨_, (h1.symm.trans (mul_comm _ _))⟩
    let f := ZMod.castHom hdn (ZMod (t.gcd t'))
    have ha : f a = 0 := by
      rw [← ZMod.natCast_zmod_val a, map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).2 ((Nat.gcd_dvd_left _ _).trans (index_dvd_val a))
    have hb : f b = 0 := by
      rw [← ZMod.natCast_zmod_val b, map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).2 ((Nat.gcd_dvd_right _ _).trans (index_dvd_val b))
    obtain ⟨i, j, hij⟩ := AddSubgroup.mem_closure_pair.1 (hab ▸ AddSubgroup.mem_top (1 : ZMod n))
    have h3 : ((1 : ℕ) : ZMod (t.gcd t')) = 0 := by
      have := congrArg f hij
      rw [map_add, map_zsmul, map_zsmul, ha, hb, smul_zero, smul_zero, zero_add, map_one] at this
      rw [Nat.cast_one]; exact this.symm
    exact Nat.dvd_one.1 ((ZMod.natCast_eq_zero_iff _ _).1 h3)
  obtain ⟨N, hN⟩ : t * t' ∣ n := hd.mul_dvd_of_dvd_of_dvd ⟨_, (h1.symm.trans (mul_comm _ _))⟩ ⟨_,
      (h2.symm.trans (mul_comm _ _))⟩
  have hN0 : 0 < N := by rcases Nat.eq_zero_or_pos N with rfl | h; · omega
                         · exact h
  have oA : addOrderOf a = t' * N := Nat.eq_of_mul_eq_mul_right t0 (by rw [h1]; nlinarith)
  have oB : addOrderOf b = t * N := Nat.eq_of_mul_eq_mul_right t0' (by rw [h2]; nlinarith)
  -- `t'` steps of `a`
  obtain ⟨m, hm, hm'⟩ : ∃ m < t * N, m • b = t' • a := by
    have h3 : t' • a ∈ AddSubgroup.zmultiples b := AddSubgroup.nsmul_index_mem _ a
    classical
    rw [mem_zmultiples_iff_mem_range_addOrderOf, Finset.mem_image] at h3
    obtain ⟨m, h4, h5⟩ := h3
    exact ⟨m, by rwa [Finset.mem_range, oB] at h4, h5⟩
  obtain ⟨V, rfl⟩ : t ∣ m := by
    have := hrow 0 m t' 0 (by rw [zero_smul, zero_smul, zero_add, add_zero, hm'])
    exact (Nat.modEq_zero_iff_dvd).1 this
  refine ⟨N, V, t0, t0', hN0, hN, hrow, hcol, oA, oB, hm'.symm, Nat.lt_of_mul_lt_mul_left hm, ?_, hd, hab, rfl, rfl⟩
  obtain ⟨x, hx⟩ := Nat.gcd_dvd_left V N
  obtain ⟨y, hy⟩ := Nat.gcd_dvd_right V N
  set g := V.gcd N with hg
  have h3 : (y * t') • a = 0 := by
    have h4 : y * (t * V) = x * (t * N) := by
      calc y * (t * V) = y * (t * (g * x)) := by rw [← hx]
        _ = x * (t * (g * y)) := by ring
        _ = x * (t * N) := by rw [← hy]
    rw [mul_smul, ← hm', ← mul_smul, h4, mul_smul, ← oB,
      addOrderOf_nsmul_eq_zero, smul_zero]
  have h4 := Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero (by
      rintro rfl; omega)) t0') (addOrderOf_dvd_of_nsmul_eq_zero h3)
  rw [oA] at h4
  have h5 : N ≤ y := by rw [mul_comm] at h4; exact Nat.le_of_mul_le_mul_right h4 t0'
  have h6 : g * y ≤ 1 * y := by omega
  have h7 : g ≤ 1 := Nat.le_of_mul_le_mul_right h6 (by omega)
  have h8 : 0 < g := Nat.gcd_pos_of_pos_right _ hN0
  change g = 1
  omega

namespace Frame

/-- One line in terms of positions: `k` turns of `t` steps of `b` lead from column `c` to column `c'`. -/
theorem hit (F : Frame a b t t' N V) {pos : ℕ → ℕ} {c c' k : ℕ} (hc : pos c ≡ c / t' * V [MOD N])
    (hc' : pos c' ≡ c' / t' * V [MOD N]) :
    c • a + (k * t) • b = c' • a ↔ c % t' = c' % t' ∧ pos c + k ≡ pos c' [MOD N] := by
  have key : ∀ d : ℕ, d • a = (d % t') • a + (d / t' * V * t) • b := fun d => by
    conv_lhs => rw [← Nat.mod_add_div d t', add_smul, mul_comm t', mul_smul, F.rel, ← mul_smul]
    rw [show d / t' * (t * V) = d / t' * V * t by ring]
  have h1 : c % t' = c' % t' → (c • a + (k * t) • b = c' • a ↔ pos c + k ≡ pos c' [MOD N]) := fun h => by
    rw [key c, key c', h, add_assoc, add_right_inj, ← add_smul, ← add_mul, nsmul_eq_nsmul_iff_modEq, F.ordB,
        mul_comm t N]
    rw [Nat.ModEq.mul_right_cancel_iff' F.posT.ne']
    exact ⟨fun h => ((hc.add_right k).trans h).trans hc'.symm, fun h => ((hc.add_right k).symm.trans h).trans hc'⟩
  refine ⟨fun h => ?_, fun h => (h1 h.1).2 h.2⟩
  have h2 : c % t' = c' % t' := F.col c (k * t) c' 0 (by rw [h, zero_smul, add_zero])
  exact ⟨h2, (h1 h2).1 h⟩

theorem inj (F : Frame a b t t' N V) {W : ℕ} (hW : W ≤ t' * N) {c l c' l' : ℕ} (hc : c < W) (hl : l < t) (hc' : c' < W)
    (hl' : l' < t) (h : gridNote a b c l = gridNote a b c' l') : c = c' ∧ l = l' := by
  have h1 : l = l' := Nat.ModEq.eq_of_lt_of_lt (F.row c l c' l' h) hl hl'
  subst h1
  have h2 : c • a = c' • a := add_right_cancel h
  rw [nsmul_eq_nsmul_iff_modEq, F.ordA] at h2
  exact ⟨h2.eq_of_lt_of_lt (by omega) (by omega), rfl⟩

/-- What is left of a note after some steps. -/
theorem back [NeZero n] (a x y : ZMod n) (i : ℕ) (h : x = i • a + y) : ∃ i' : ℕ, x + i' • a = y := by
  refine ⟨i * (n - 1), ?_⟩
  have h1 : i * (n - 1) + i = n * i := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    simp; ring
  rw [h, add_right_comm, ← add_smul, add_comm i, h1, mul_smul, nsmul_eq_mul n, ZMod.natCast_self, zero_mul, zero_add]

/-- **When a window of `t` rows fits.** -/
theorem fits [NeZero n] (F : Frame a b t t' N V) {P : GridPattern} (pos : ℕ → ℕ) (hT : P.T = t) (hWs : P.W ≤ t' * N)
    (hWt : t' ≤ P.W) (hτ : ∀ l < P.T, P.τ l = l ∧ P.τ' l = l)
    (hpos : ∀ c < P.W, pos c < N ∧ pos c ≡ c / t' * V [MOD N])
    (hρ : ∀ c < P.W, ∃ k, 0 < k ∧ P.ρ c < P.W ∧ P.ρ c % t' = c % t' ∧
      (pos c + k = pos (P.ρ c) ∨ pos c + k = pos (P.ρ c) + N) ∧
      ∀ c' < P.W, c' % t' = c % t' → ¬ (pos c < pos c' ∧ pos c' < pos c + k) ∧ ¬ pos c' + N < pos c + k)
    (hO : (∀ l < P.T, P.O (P.W - 1) l = false) ∨ P.W = t' * N)
    (hI : (∀ c < P.W, P.I c (P.T - 1) = false ∧ P.I (P.ρ' c) (P.T - 1) = false) ∨
      ∀ c < P.W, P.ρ' c < P.W ∧ P.ρ' c • a + t • b = c • a) : P.Fits a b := by
  have ht := F.posT
  have ht' := F.posT'
  have hN := F.posN
  have inj : ∀ c < P.W, ∀ l < P.T, ∀ c' < P.W, ∀ l' < P.T, gridNote a b c l = gridNote a b c' l' → c = c' ∧ l = l' :=
    fun c hc l hl c' hc' l' hl' h => F.inj hWs hc (hT ▸ hl) hc' (hT ▸ hl') h
  have turn : (t' * N) • a = 0 := by rw [← F.ordA]; exact addOrderOf_nsmul_eq_zero a
  refine ⟨inj, fun l hl => ⟨t' * N - P.W, ?_, fun i hi c hc l' hl' h => ?_⟩, fun c hc => ?_, fun x => ?_, fun x => ?_,
      ?_, ?_⟩
  · rw [(hτ l hl).1]
    unfold gridNote
    rw [add_right_comm, ← add_smul, show P.W - 1 + (t' * N - P.W + 1) = t' * N by omega, turn, zero_smul]
  · have h1 : gridNote a b (P.W - 1 + (i + 1)) l = gridNote a b c l' := by
      rw [← h]; unfold gridNote; rw [add_smul, add_right_comm]
    have := F.inj (W := t' * N) le_rfl (by omega) (hT ▸ hl) (by omega) (hT ▸ hl') h1
    omega
  · obtain ⟨k, hk, hc1, hc2, hc3, hc4⟩ := hρ c hc
    have p1 := hpos c hc
    have p2 := hpos _ hc1
    have hkN : k ≤ N := by have := (hc4 c hc rfl).2; omega
    have hkt : (k - 1) * t + t = k * t := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      simp; ring
    refine ⟨(k - 1) * t, ?_, fun i hi c' hc' l hl h => ?_⟩
    · have h1 : c • a + (k * t) • b = P.ρ c • a := (F.hit p1.2 p2.2).2 ⟨hc2.symm, by
        rcases hc3 with h | h
        · rw [h]
        · rw [h]; exact (Nat.add_mod_right _ _)⟩
      unfold gridNote
      rw [zero_smul, add_zero, ← h1, add_assoc, ← add_smul, show P.T - 1 + ((k - 1) * t + 1) = k * t by omega]
    · -- an earlier return would be a turn less
      have h1 : c • a + (t + i) • b = c' • a + l • b := by
        have h2 : gridNote a b c (P.T - 1) + (i + 1) • b = c • a + (t + i) • b := by
          unfold gridNote; rw [add_assoc, ← add_smul, show P.T - 1 + (i + 1) = t + i by omega]
        exact h2.symm.trans h
      have h2 : l ≤ t + i := by omega
      obtain ⟨k', hk'⟩ := (Nat.modEq_iff_dvd' h2).1 (F.row _ _ _ _ h1).symm
      have h3 : t + i = k' * t + l := by rw [mul_comm]; omega
      rw [h3, add_smul, ← add_assoc] at h1
      obtain ⟨h4, h5⟩ := (F.hit p1.2 (hpos c' hc').2).1 (add_right_cancel h1)
      have h6 : 0 < k' := by rcases Nat.eq_zero_or_pos k' with rfl | h; · omega
                             · exact h
      have h7 : k' < k := by
        by_contra h
        have : k * t ≤ k' * t := Nat.mul_le_mul_right _ (by omega)
        omega
      have h8 := hc4 c' hc' h4.symm
      have p3 := (hpos c' hc').1
      have h9 : pos c + k' = pos c' ∨ pos c + k' = pos c' + N := by
        rcases lt_or_ge (pos c + k') N with h | h
        · exact .inl (h5.eq_of_lt_of_lt h p3)
        · right
          have : (pos c + k' - N) ≡ pos c' [MOD N] := by
            refine Nat.ModEq.trans ?_ h5
            conv_rhs => rw [← Nat.sub_add_cancel h]
            exact (Nat.add_mod_right _ _).symm
          have := this.eq_of_lt_of_lt (by omega) p3
          omega
      omega
  · obtain ⟨i, j, hj, h⟩ := exists_grid F.span x
    obtain ⟨i', h'⟩ := back a x (j • b) i h
    exact ⟨i', 0, by omega, j, by rw [hT, ← F.idxA]; exact hj, by rw [h']; unfold gridNote; rw [zero_smul, zero_add]⟩
  · obtain ⟨i, j, hj, h⟩ := exists_grid (a := b) (b := a) (by rw [Set.pair_comm]; exact F.span) x
    obtain ⟨i', h'⟩ := back b x (j • a) i h
    rw [F.idxB] at hj
    exact ⟨i', j, by omega, 0, by omega, by rw [h']; unfold gridNote; rw [zero_smul, add_zero]⟩
  · rcases hO with h | h
    · exact .inl fun l hl => ⟨h l hl, by rw [(hτ l hl).2]; exact h l hl⟩
    · refine .inr fun l hl => ?_
      rw [(hτ l hl).2]
      refine ⟨hl, ?_⟩
      unfold gridNote
      rw [add_right_comm, ← succ_nsmul, show P.W - 1 + 1 = t' * N by have := Nat.mul_pos ht' hN; omega, turn, zero_smul]
  · refine hI.imp id fun h c hc => ⟨(h c hc).1, ?_⟩
    have := (h c hc).2
    unfold gridNote
    rw [add_assoc, ← succ_nsmul, show P.T - 1 + 1 = t by omega, this, zero_smul, add_zero]

end Frame

end SimpleGraph
