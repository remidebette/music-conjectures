module

public import MusicConjectures.Paths.TurnStocks

/-!
# Two steps equal to their own opposite, and two that differ by them

The six neighbours are `±s`, `±r`, `a` and `b`, with `2 a = 0`, `2 b = 0` and `r = s + x`, where
`x` is `a`, `b` or `a + b`. Here `s` and `r` reach `x`, so that `OwnOpposites.lean` does not
apply when `x` is `a` or `b`.

**`isHamiltonDecomposableInto_of_differ`**: in any finite commutative group of 12 elements or
more, the graph splits into three Hamilton cycles. The layers are the copies of `0`, `a`, `b`,
`a + b`, and `s` climbs from one to the next. Blocks of two layers are inserted
(`TurnBlocks.lean`) in starts of 3 and 4 layers (`TurnStocks.lean`).
-/

@[expose] public section

namespace TurnBlocks

open SimpleGraph StepBlocks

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

theorem mem_six : ∀ m : Fin 3 × Bool, m ∈ [((0 : Fin 3), true), (0, false), (1, true), (1, false),
    (2, true), (2, false)] := by decide

omit [AddCommGroup A] in
/-- Six moves with different values. -/
theorem injective_of_nodup {f : Fin 3 × Bool → A} (h : [f (0, true), f (0, false), f (1, true),
    f (1, false), f (2, true), f (2, false)].Nodup) : Function.Injective f := fun m m' e =>
  List.inj_on_of_nodup_map (f := f)
    (l := [(0, true), (0, false), (1, true), (1, false), (2, true), (2, false)])
    h (mem_six m) (mem_six m') e

theorem exists_six {q : Fin 3 × Bool → Prop} : (∃ m, q m) ↔ q (0, true) ∨ q (0, false) ∨
    q (1, true) ∨ q (1, false) ∨ q (2, true) ∨ q (2, false) := by
  constructor
  · rintro ⟨m, h⟩
    have := mem_six m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [h, true_or, or_true]
  · rintro (h | h | h | h | h | h) <;> exact ⟨_, h⟩

theorem round_plus (p : Fin 4) : (round p = plus 1 p ∧ round.symm p = plus 2 p) ∨
    (round p = plus 2 p ∧ round.symm p = plus 1 p) := by decide +revert

/-- For each `x` and closing, and each number of layers from 3, a start and a block. -/
theorem exists_turn (x c : Fin 4) (hx : x ≠ 0) {n : ℕ} (hn : 3 ≤ n) :
    ∃ T : Turn, T.Good ∧ T.x = x ∧ T.c = c ∧ ∃ k, n = T.n + k * T.d := by
  obtain ⟨k, hk⟩ : ∃ k, n = 3 + k * 2 ∨ n = 4 + k * 2 := ⟨(n - 3) / 2, by omega⟩
  fin_cases x
  · exact absurd rfl hx
  all_goals fin_cases c <;> rcases hk with hk | hk
  · exact ⟨turn103, turn103_good, rfl, rfl, k, hk⟩
  · exact ⟨turn104, turn104_good, rfl, rfl, k, hk⟩
  · exact ⟨turn113, turn113_good, rfl, rfl, k, hk⟩
  · exact ⟨turn114, turn114_good, rfl, rfl, k, hk⟩
  · exact ⟨turn123, turn123_good, rfl, rfl, k, hk⟩
  · exact ⟨turn124, turn124_good, rfl, rfl, k, hk⟩
  · exact ⟨turn133, turn133_good, rfl, rfl, k, hk⟩
  · exact ⟨turn134, turn134_good, rfl, rfl, k, hk⟩
  · exact ⟨turn203, turn203_good, rfl, rfl, k, hk⟩
  · exact ⟨turn204, turn204_good, rfl, rfl, k, hk⟩
  · exact ⟨turn213, turn213_good, rfl, rfl, k, hk⟩
  · exact ⟨turn214, turn214_good, rfl, rfl, k, hk⟩
  · exact ⟨turn223, turn223_good, rfl, rfl, k, hk⟩
  · exact ⟨turn224, turn224_good, rfl, rfl, k, hk⟩
  · exact ⟨turn233, turn233_good, rfl, rfl, k, hk⟩
  · exact ⟨turn234, turn234_good, rfl, rfl, k, hk⟩
  · exact ⟨turn303, turn303_good, rfl, rfl, k, hk⟩
  · exact ⟨turn304, turn304_good, rfl, rfl, k, hk⟩
  · exact ⟨turn313, turn313_good, rfl, rfl, k, hk⟩
  · exact ⟨turn314, turn314_good, rfl, rfl, k, hk⟩
  · exact ⟨turn323, turn323_good, rfl, rfl, k, hk⟩
  · exact ⟨turn324, turn324_good, rfl, rfl, k, hk⟩
  · exact ⟨turn333, turn333_good, rfl, rfl, k, hk⟩
  · exact ⟨turn334, turn334_good, rfl, rfl, k, hk⟩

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

/-- **Two steps equal to their own opposite, and two that differ by them**: three Hamilton cycles,
in every finite commutative group of 12 elements or more. -/
theorem isHamiltonDecomposableInto_of_differ [Finite A] {s r a b : A} (ha : a + a = 0)
    (hb : b + b = 0) (a0 : a ≠ 0) (b0 : b ≠ 0) (six : [s, -s, r, -r, a, b].Nodup)
    (hr : r = s + a ∨ r = s + b ∨ r = s + (a + b)) (gen : AddSubgroup.closure {s, r, a, b} = ⊤)
    (card : 12 ≤ Nat.card A) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 := by
  have na : -a = a := neg_eq_of_add_eq_zero_left ha
  have nb : -b = b := neg_eq_of_add_eq_zero_left hb
  have ab : a ≠ b := by simp at six; tauto
  obtain ⟨x, hx, rx⟩ : ∃ x : Fin 4, x ≠ 0 ∧ r = s + spot a b x := by
    rcases hr with h | h | h
    exacts [⟨1, by decide, h⟩, ⟨2, by decide, h⟩, ⟨3, by decide, h⟩]
  have gen' : AddSubgroup.closure {s, a, b} = ⊤ := by
    rw [← top_le_iff, ← gen, AddSubgroup.closure_le]
    have m : ∀ y ∈ ({s, a, b} : Set A), y ∈ AddSubgroup.closure {s, a, b} := fun y hy =>
      AddSubgroup.subset_closure hy
    rintro _ (rfl | rfl | rfl | rfl)
    · exact m _ (by simp)
    · rcases hr with h | h | h <;> rw [h]
      · exact add_mem (m _ (by simp)) (m _ (by simp))
      · exact add_mem (m _ (by simp)) (m _ (by simp))
      · exact add_mem (m _ (by simp)) (add_mem (m _ (by simp)) (m _ (by simp)))
    · exact m _ (by simp)
    · exact m _ (by simp)
  obtain ⟨n, hn, ⟨c, hc⟩, bij⟩ := layers ha hb a0 b0 ab gen'
  obtain ⟨T, good, rfl, rfl, k, rfl⟩ := exists_turn x c hx (n := n) (by omega)
  let E := Equiv.ofBijective _ bij
  let Q : Equiv.Perm A := E.symm.trans ((Equiv.prodCongr (Equiv.refl _) round).trans E)
  have hQ : ∀ l < T.n + k * T.d, ∀ p, Q (l • s + spot a b p) = l • s + spot a b (round p) := by
    intro l hl p
    have : E.symm (l • s + spot a b p) = (⟨l, hl⟩, p) := E.symm_apply_eq.2 rfl
    simp only [Q, Equiv.trans_apply, this]
    rfl
  have hQ' : ∀ l < T.n + k * T.d, ∀ p,
      Q.symm (l • s + spot a b p) = l • s + spot a b (round.symm p) := by
    intro l hl p
    rw [Equiv.symm_apply_eq, hQ l hl, Equiv.apply_symm_apply]
  -- going round adds `a` or `b`, and going back adds the other
  have turn : ∀ y, (Q y = y + a ∧ Q.symm y = y + b) ∨ (Q y = y + b ∧ Q.symm y = y + a) := by
    intro y
    obtain ⟨⟨⟨l, hl⟩, p⟩, rfl⟩ := bij.2 y
    simp only [hQ l hl, hQ' l hl, add_assoc]
    rcases round_plus p with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, spot_plus ha hb, spot_plus ha hb]
    exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]
  let P : Fin 3 → Equiv.Perm A := ![Equiv.addRight s, Equiv.addRight r, Q]
  have moves : ∀ y, move P y (0, true) = y + s ∧ move P y (0, false) = y + -s ∧
      move P y (1, true) = y + r ∧ move P y (1, false) = y + -r ∧
      move P y (2, true) = Q y ∧ move P y (2, false) = Q.symm y := fun y =>
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have s0 : s ≠ 0 := by rintro rfl; simp at six
  have r0 : r ≠ 0 := by rintro rfl; simp at six
  refine isHamiltonDecomposableInto_of_block (P := P) good.start good.1
    (fun i hi => funext (good.2.2.1.1 i hi)) good.block k (fun l p => l • s + spot a b p) bij
    (fun p => ?_) (fun l hl i p => ?_) (fun y y' => ?_) fun y => ?_
  · rw [hc, zero_smul, zero_add, spot_plus ha hb, add_comm]
  · fin_cases i
    · change l • s + spot a b p + s = (l + 1) • s + spot a b (plus 0 p)
      rw [spot_plus ha hb, succ_nsmul]
      change _ = l • s + s + (spot a b p + 0)
      abel
    · change l • s + spot a b p + r = (l + 1) • s + spot a b (plus T.x p)
      rw [spot_plus ha hb, succ_nsmul, rx]
      abel
    · exact hQ l hl p
  · have key : (∃ m, y' = move P y m) ↔ y' = y + s ∨ y' = y + -s ∨ y' = y + r ∨ y' = y + -r ∨
        y' = y + a ∨ y' = y + b := by
      obtain ⟨m1, m2, m3, m4, m5, m6⟩ := moves y
      rw [exists_six, m1, m2, m3, m4, m5, m6]
      rcases turn y with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      rw [or_comm (a := y' = y + b)]
    rw [circulantGraph_adj, key]
    have n1 : ∀ x : A, y - y' = x ↔ y' = y + -x := fun x => by
      rw [sub_eq_iff_eq_add, ← sub_eq_add_neg, eq_sub_iff_add_eq, add_comm, eq_comm]
    have n2 : ∀ x : A, y' - y = x ↔ y' = y + x := fun x => by rw [sub_eq_iff_eq_add, add_comm]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, n1, n2, na, nb]
    constructor
    · rintro ⟨-, (h | h | h | h) | (h | h | h | h)⟩ <;> simp only [h, true_or, or_true]
    · intro h
      refine ⟨?_, ?_⟩
      · rintro rfl
        simp only [left_eq_add, neg_eq_zero] at h
        rcases h with h | h | h | h | h | h
        exacts [s0 h, s0 h, r0 h, r0 h, a0 h, b0 h]
      · rcases h with h | h | h | h | h | h <;> simp only [h, true_or, or_true]
  · obtain ⟨m1, m2, m3, m4, m5, m6⟩ := moves y
    have six' : [y + s, y + -s, y + r, y + -r, y + a, y + b].Nodup :=
      six.map (add_right_injective y)
    refine injective_of_nodup ?_
    rw [m1, m2, m3, m4, m5, m6]
    rcases turn y with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact six'
    · exact ((((((List.Perm.swap _ _ _).cons _).cons _).cons _).cons _).nodup_iff).1 six'

end TurnBlocks
