module

public import MusicConjectures.Paths.TurnCheck

/-!
# Two steps equal to their own opposite, as a permutation

`a` and `b` are two elements of order 2 of a finite commutative group. Their edges form the
cycles `0`, `a`, `a + b`, `b`. `exists_round` chooses a way round each cycle, a permutation that
serves as a step for `TurnBlocks.lean`. `two_moves` and `three_moves`: its moves, with one or
two ordinary steps, are the edges of the graph.
-/

@[expose] public section

namespace TurnBlocks

open SimpleGraph

universe v

variable {A : Type v} [AddCommGroup A]

/-- The place of a layer. -/
def spot (a b : A) : Fin 4 → A := ![0, a, b, a + b]

theorem spot_plus {a b : A} (ha : a + a = 0) (hb : b + b = 0) (p x : Fin 4) :
    spot a b (plus x p) = spot a b p + spot a b x := by
  have e1 : a + (a + b) = b := by rw [← add_assoc, ha, zero_add]
  have e2 : b + (a + b) = a := by rw [add_left_comm, hb, add_zero]
  have e3 : a + b + a = b := by rw [add_comm, e1]
  have e4 : a + b + b = a := by rw [add_assoc, hb, add_zero]
  have e5 : a + b + (a + b) = 0 := by rw [← add_assoc, e3, hb]
  fin_cases p <;> fin_cases x <;>
    first
      | exact (add_zero _).symm
      | exact (zero_add _).symm
      | exact ha.symm
      | exact hb.symm
      | exact add_comm a b
      | exact rfl
      | exact e1.symm
      | exact e2.symm
      | exact e3.symm
      | exact e4.symm
      | exact e5.symm

theorem plus_self (p : Fin 4) : plus p p = 0 := by decide +revert

theorem eq_of_plus (p q : Fin 4) : plus q p = 0 → p = q := by decide +revert

theorem round_plus (p : Fin 4) : (round p = plus 1 p ∧ round.symm p = plus 2 p) ∨
    (round p = plus 2 p ∧ round.symm p = plus 1 p) := by decide +revert

/-- A permutation that goes round each cycle of `a` and `b`, seen in the places `f i p`. -/
theorem exists_round {ι : Type*} {a b : A} (ha : a + a = 0) (hb : b + b = 0) {f : ι × Fin 4 → A}
    (bij : Function.Bijective f) (hf : ∀ i p, f (i, p) = f (i, 0) + spot a b p) :
    ∃ Q : Equiv.Perm A, (∀ i p, Q (f (i, p)) = f (i, round p)) ∧
      ∀ y, (Q y = y + a ∧ Q.symm y = y + b) ∨ (Q y = y + b ∧ Q.symm y = y + a) := by
  let E := Equiv.ofBijective f bij
  let Q : Equiv.Perm A := E.symm.trans ((Equiv.prodCongr (Equiv.refl _) round).trans E)
  have hQ : ∀ i p, Q (f (i, p)) = f (i, round p) := by
    intro i p
    have : E.symm (f (i, p)) = (i, p) := E.symm_apply_eq.2 rfl
    simp only [Q, Equiv.trans_apply, this]
    rfl
  have hQ' : ∀ i p, Q.symm (f (i, p)) = f (i, round.symm p) := by
    intro i p
    rw [Equiv.symm_apply_eq, hQ, Equiv.apply_symm_apply]
  refine ⟨Q, hQ, fun y => ?_⟩
  obtain ⟨⟨i, p⟩, rfl⟩ := bij.2 y
  rw [hQ, hQ', hf i p, hf i (round p), hf i (round.symm p)]
  rcases round_plus p with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h1, h2, spot_plus ha hb, spot_plus ha hb, ← add_assoc, ← add_assoc]
  exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]

theorem exists_moves {ν : ℕ} {q : Fin (ν + 1) × Bool → Prop} : (∃ m, q m) ↔
    (∃ i : Fin ν, q (i.castSucc, true) ∨ q (i.castSucc, false)) ∨ q (Fin.last ν, true) ∨
      q (Fin.last ν, false) := by
  constructor
  · rintro ⟨⟨i, d⟩, h⟩
    induction i using Fin.lastCases with
    | last => cases d <;> simp [h]
    | cast i => exact Or.inl ⟨i, by cases d <;> simp [h]⟩
  · rintro (⟨i, h | h⟩ | h | h) <;> exact ⟨_, h⟩

/-- The steps `u` and the elements `a`, `b`: all moves are different and none is 0. -/
structure Apart {ν : ℕ} (u : Fin ν → A) (a b : A) : Prop where
  steps : Function.Injective fun m : Fin ν × Bool => bif m.2 then u m.1 else -u m.1
  zero : ∀ i, u i ≠ 0
  left : ∀ i, u i ≠ a ∧ -u i ≠ a
  right : ∀ i, u i ≠ b ∧ -u i ≠ b
  a0 : a ≠ 0
  b0 : b ≠ 0
  ne : a ≠ b

theorem Apart.of_nodup {s r a b : A} (a0 : a ≠ 0) (b0 : b ≠ 0)
    (six : [s, -s, r, -r, a, b].Nodup) : Apart ![s, r] a b := by
  have ab : a ≠ b := by simp at six; tauto
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at six
  have s0 : s ≠ 0 := by rintro rfl; simp at six
  have r0 : r ≠ 0 := by rintro rfl; simp at six
  refine ⟨?_, ?_, ?_, ?_, a0, b0, ab⟩
  · rintro ⟨i, d⟩ ⟨j, d'⟩ h
    fin_cases i <;> fin_cases j <;> cases d <;> cases d' <;> simp at h ⊢ <;> tauto
  all_goals intro i; fin_cases i
  exacts [s0, r0, ⟨six.1.2.2.2.1, six.2.1.2.2.1⟩, ⟨six.2.2.1.2.1, six.2.2.2.1.1⟩,
    ⟨six.1.2.2.2.2, six.2.1.2.2.2⟩, ⟨six.2.2.1.2.2, six.2.2.2.1.2⟩]

/-- The moves along the steps `u` and round the cycles are the edges of the graph. -/
theorem moves {ν : ℕ} {u : Fin ν → A} {a b : A} (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart u a b) {Q : Equiv.Perm A}
    (turn : ∀ y, (Q y = y + a ∧ Q.symm y = y + b) ∨ (Q y = y + b ∧ Q.symm y = y + a))
    {P : Fin (ν + 1) → Equiv.Perm A} (hP : ∀ i : Fin ν, P i.castSucc = Equiv.addRight (u i))
    (hQ : P (Fin.last ν) = Q) :
    (∀ y y', (circulantGraph (Set.range u ∪ {a, b})).Adj y y' ↔ ∃ m, y' = move P y m) ∧
      ∀ y, Function.Injective (move P y) := by
  have na : -a = a := neg_eq_of_add_eq_zero_left ha
  have nb : -b = b := neg_eq_of_add_eq_zero_left hb
  have m1 : ∀ y i, move P y (Fin.castSucc i, true) = y + u i := fun y i => by simp [move, hP]
  have m2 : ∀ y i, move P y (Fin.castSucc i, false) = y + -u i := fun y i => by
    simp [move, hP]
  have m3 : ∀ y, move P y (Fin.last ν, true) = Q y := fun y => by simp [move, hQ]
  have m4 : ∀ y, move P y (Fin.last ν, false) = Q.symm y := fun y => by simp [move, hQ]
  constructor
  · intro y y'
    have h0 : (0 : A) ∉ Set.range u ∪ {a, b} := by
      rintro (⟨i, h⟩ | h | h)
      exacts [six.zero i h, six.a0 h.symm, six.b0 h.symm]
    have key : (circulantGraph (Set.range u ∪ {a, b})).Adj y y' ↔
        (∃ i, y' = y + u i ∨ y' = y + -u i) ∨ y' = y + a ∨ y' = y + b := by
      have n1 : ∀ x : A, y - y' = x ↔ y' = y + -x := fun x => by
        rw [sub_eq_iff_eq_add, ← sub_eq_add_neg, eq_sub_iff_add_eq, add_comm, eq_comm]
      have n2 : ∀ x : A, y' - y = x ↔ y' = y + x := fun x => by rw [sub_eq_iff_eq_add, add_comm]
      rw [ColourSwitch.circulantGraph_adj' h0]
      simp only [Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff,
        eq_comm (b := y - y'), eq_comm (b := y' - y), n1, n2, na, nb, exists_or]
      tauto
    rw [key, exists_moves]
    simp only [m1, m2, m3, m4]
    rcases turn y with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    rw [or_comm (a := y' = y + b)]
  · intro y
    have far : ∀ i d, move P y (Fin.castSucc i, d) ≠ y + a ∧ move P y (Fin.castSucc i, d) ≠ y + b :=
      fun i d => by
        cases d
        · rw [m2]; exact ⟨fun h => (six.left i).2 (add_left_cancel h),
            fun h => (six.right i).2 (add_left_cancel h)⟩
        · rw [m1]; exact ⟨fun h => (six.left i).1 (add_left_cancel h),
            fun h => (six.right i).1 (add_left_cancel h)⟩
    have last : ∀ d, move P y (Fin.last ν, d) = y + a ∨ move P y (Fin.last ν, d) = y + b := by
      intro d
      rcases turn y with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases d <;> simp [m3, m4, h1, h2]
    rintro ⟨i, d⟩ ⟨j, d'⟩ h
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        have ab : y + a ≠ y + b := fun h => six.ne (add_left_cancel h)
        rcases turn y with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases d <;> cases d' <;>
          simp only [m3, m4, h1, h2] at h <;>
          first | rfl | exact absurd h ab | exact absurd h.symm ab
      | cast j =>
        rcases last d with k | k <;> rw [k] at h
        exacts [absurd h.symm (far j d').1, absurd h.symm (far j d').2]
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rcases last d' with k | k <;> rw [k] at h
        exacts [absurd h (far i d).1, absurd h (far i d).2]
      | cast j =>
        have := six.steps (a₁ := (i, d)) (a₂ := (j, d')) (by
          cases d <;> cases d' <;> simp only [m1, m2] at h <;> simpa using h)
        simp only [Prod.mk.injEq] at this
        rw [this.1, this.2]

/-- The places of the layers. -/
theorem layers [Finite A] {s a b : A} (ha : a + a = 0) (hb : b + b = 0) (a0 : a ≠ 0) (b0 : b ≠ 0)
    (ab : a ≠ b) (gen : AddSubgroup.closure {s, a, b} = ⊤) :
    ∃ n, Nat.card A = n * 4 ∧ (∃ c, n • s = spot a b c) ∧
      Function.Bijective fun z : Fin n × Fin 4 => z.1.1 • s + spot a b z.2 := by
  have na : -a = a := neg_eq_of_add_eq_zero_left ha
  have nb : -b = b := neg_eq_of_add_eq_zero_left hb
  have ab0 : a + b ≠ 0 := fun h => ab (by rw [← nb]; exact eq_neg_of_add_eq_zero_left h)
  have inj : Function.Injective (spot a b) := by
    have zero : ∀ p, spot a b p = 0 → p = 0 := by
      intro p h
      fin_cases p
      exacts [rfl, absurd h a0, absurd h b0, absurd h ab0]
    intro p q h
    exact eq_of_plus p q (zero _ (by
      rw [spot_plus ha hb, h, ← spot_plus ha hb, plus_self]; rfl))
  let K : AddSubgroup A :=
    { carrier := Set.range (spot a b)
      zero_mem' := ⟨0, rfl⟩
      add_mem' := by
        rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
        exact ⟨plus q p, spot_plus ha hb p q⟩
      neg_mem' := by
        rintro _ ⟨p, rfl⟩
        refine ⟨p, eq_neg_of_add_eq_zero_left ?_⟩
        rw [← spot_plus ha hb, plus_self]; rfl }
  have cK : Nat.card K = 4 := by
    change Nat.card (Set.range (spot a b)) = 4
    rw [Nat.card_congr (Equiv.ofInjective _ inj).symm, Nat.card_fin]
  have top : AddSubgroup.zmultiples s ⊔ K = ⊤ := by
    rw [← top_le_iff, ← gen, AddSubgroup.closure_le]
    rintro _ (rfl | rfl | rfl)
    · exact AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples _)
    · exact AddSubgroup.mem_sup_right ⟨1, rfl⟩
    · exact AddSubgroup.mem_sup_right ⟨2, rfl⟩
  have all : ∀ y : A ⧸ K, y ∈ AddSubgroup.zmultiples (s : A ⧸ K) := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨_, ⟨k, rfl⟩, q, hq, rfl⟩ := AddSubgroup.mem_sup.1 (top ▸ AddSubgroup.mem_top x)
    refine ⟨k, ?_⟩
    change k • (s : A ⧸ K) = ((k • s + q : A) : A ⧸ K)
    rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff q).2 hq, add_zero]
    rfl
  have cQ := addOrderOf_eq_card_of_forall_mem_zmultiples all
  have card : Nat.card A = addOrderOf (s : A ⧸ K) * 4 := by
    rw [cQ, ← cK]; exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K
  refine ⟨addOrderOf (s : A ⧸ K), card, ?_, ?_⟩
  · have : ((addOrderOf (s : A ⧸ K) • s : A) : A ⧸ K) = 0 := addOrderOf_nsmul_eq_zero (s : A ⧸ K)
    obtain ⟨c, hc⟩ := (QuotientAddGroup.eq_zero_iff _).1 this
    exact ⟨c, hc.symm⟩
  · refine (Nat.bijective_iff_surjective_and_card _).2
      ⟨fun x => ?_, by rw [card, Nat.card_prod, Nat.card_fin, Nat.card_fin]⟩
    have pos : 0 < addOrderOf (s : A ⧸ K) := addOrderOf_pos _
    obtain ⟨k, hk⟩ := all x
    have e : ((k % addOrderOf (s : A ⧸ K)).toNat : ℤ) = k % addOrderOf (s : A ⧸ K) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hk' : (((k % addOrderOf (s : A ⧸ K)).toNat • s : A) : A ⧸ K) = x := by
      change (k % addOrderOf (s : A ⧸ K)).toNat • (s : A ⧸ K) = x
      rw [← natCast_zsmul, e, mod_addOrderOf_zsmul]
      exact hk
    obtain ⟨p, hp⟩ := QuotientAddGroup.eq.1 hk'
    refine ⟨(⟨(k % addOrderOf (s : A ⧸ K)).toNat, by
      have := Int.emod_lt_of_pos k (b := addOrderOf (s : A ⧸ K)) (by omega)
      omega⟩, p), ?_⟩
    simp only [hp]
    abel

end TurnBlocks
