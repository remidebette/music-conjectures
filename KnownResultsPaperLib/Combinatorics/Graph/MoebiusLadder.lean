module

public import KnownResultsPaperLib.Combinatorics.Graph.TurnBlocks
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Tactic.Module

/-!
# Two steps equal to their own opposite, one of them a multiple of the third step

`s`, `a`, `b` generate a finite commutative group, `2 a = 2 b = 0`, and `a` is a multiple of `s`.
With `s` and `a` alone the graph is a Möbius ladder, a circle whose opposite places are joined;
`b` takes one ladder to a second one.

**`TurnBlocks.isHamiltonDecomposableInto_of_mem`**: the graph splits into two Hamilton cycles.

This is the case `n s₁ = s₂ or s₃` in the proof of Theorem 3.6, p. 56, of G. Fan, D. R. Lick and
J. Liu, *Pseudo-Cartesian product and hamiltonian decompositions of Cayley graphs on abelian
groups*, Discrete Math. 158 (1996) 49–62, where the colour switches are given by a figure. Here the
switches are our own: `a = n s`, the layer `l` holds `l s`, `l s + b`, `l s + a + b`, `l s + a`, and
the layer `n` is the layer 0 turned over. One gap between layers has no switch, and the others have
one each, at the places 0, 1 and at the places 1, 2 in turn. So two layers more change nothing
(`TurnBlocks.lean`).
-/

@[expose] public section

namespace TurnBlocks

namespace Ladder

/-- Once round the four places of a layer. -/
def turn : Equiv.Perm (Fin 4) := ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩

/-- The step `s` climbs, and the other goes round the four places of a layer. -/
def round : Fin 2 → Equiv.Perm (Fin 4) := ![1, turn]

/-- Which step climbs. -/
def climb : Fin 2 → Bool := ![true, false]

/-- No switch above; below, the switch of the last layer, turned over. -/
def first : Row 2 (Fin 4) := ![![0, 0, 0, 0], ![1, 1, 0, 1]]

/-- No switch below, one above at the places 0 and 1. -/
def second : Row 2 (Fin 4) := ![![1, 1, 0, 0], ![0, 1, 1, 1]]

/-- No switch below, one above at the places 1 and 2. -/
def second' : Row 2 (Fin 4) := ![![0, 1, 1, 0], ![1, 0, 1, 1]]

/-- A switch below at the places 0 and 1, one above at the places 1 and 2. -/
def low : Row 2 (Fin 4) := ![![0, 1, 1, 0], ![0, 0, 1, 1]]

/-- A switch below at the places 1 and 2, one above at the places 0 and 1. -/
def high : Row 2 (Fin 4) := ![![1, 1, 0, 0], ![0, 0, 1, 1]]

/-- Two layers. -/
def even (l : ℕ) : Row 2 (Fin 4) := if l = 0 then first else second

/-- Three layers. -/
def odd (l : ℕ) : Row 2 (Fin 4) := if l = 0 then first else if l = 1 then second' else high

/-- Two layers to insert. -/
def block (l : ℕ) : Row 2 (Fin 4) := if l = 0 then low else high

theorem good_even : Good round climb 0 even 2 Fin.revPerm := by
  refine ⟨by unfold Two; decide, fun c F hF hs => ?_⟩
  have h0 := hF 0 (by omega)
  have h1 := hF 1 (by omega)
  fin_cases c <;>
    simp [Fin.forall_fin_succ, even, first, second, round, climb, turn] at h0 h1 hs <;>
    intro l hl <;> interval_cases l <;> simp [Fin.forall_fin_succ] <;> grind

theorem good_odd : Good round climb 0 odd 3 Fin.revPerm := by
  refine ⟨by unfold Two; decide, fun c F hF hs => ?_⟩
  have h0 := hF 0 (by omega)
  have h1 := hF 1 (by omega)
  have h2 := hF 2 (by omega)
  fin_cases c <;>
    simp [Fin.forall_fin_succ, odd, first, second', high, round, climb, turn] at h0 h1 h2 hs <;>
    intro l hl <;> interval_cases l <;> simp [Fin.forall_fin_succ] <;> grind

theorem good_block : Block round climb block 2 high := by
  refine ⟨by omega, by decide, by unfold Two; decide, fun c F hF => ?_⟩
  have h0 := hF 0 (by omega)
  have h1 := hF 1 (by omega)
  fin_cases c <;>
    simp [Fin.forall_fin_succ, Fin.exists_fin_succ, block, low, high, round, climb, turn]
      at h0 h1 ⊢ <;>
    refine ⟨by grind, fun l hl => ?_⟩ <;> interval_cases l <;> grind

/-- The start and the block serve for any number `n ≥ 2` of layers. -/
theorem exists_good {n : ℕ} (hn : 2 ≤ n) :
    ∃ w, Good round climb 0 w n Fin.revPerm := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have := (good_even.repeat (κ := high) (by omega) (by decide) good_block k).1
    exact ⟨_, by rwa [show 2 * (k + 1) = 2 + k * 2 by ring]⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have := (good_odd.repeat (κ := high) (by omega) (by decide) good_block k).1
    exact ⟨_, by rwa [show 2 * (k + 1) + 1 = 3 + k * 2 by ring]⟩

end Ladder

open SimpleGraph

variable {A : Type*} [AddCommGroup A] {s a b : A}

/-- The places of a layer: `0`, `b`, `a + b`, `a`. -/
def corner (a b : A) : Fin 4 → A := ![0, b, a + b, a]

/-- The layers: `l s` and the four places, when `n s = a`. -/
theorem corner_bijective [Finite A] (gen : AddSubgroup.closure {s, a, b} = ⊤) (hb : b + b = 0)
    {n : ℕ} (hn : n • s = a) (ord : addOrderOf s = 2 * n) (nb : b ∉ AddSubgroup.zmultiples s) :
    Function.Bijective fun z : Fin n × Fin 4 => z.1.1 • s + corner a b z.2 := by
  have n0 : 0 < n := by have := addOrderOf_pos s; omega
  -- the coordinates of a place
  let u : Fin 4 → ℕ := ![0, 0, n, n]
  let v : Fin 4 → ℕ := ![0, 1, 1, 0]
  have form : ∀ (l : ℕ) (p : Fin 4), l • s + corner a b p = (l + u p) • s + v p • b := by
    intro l p
    rw [add_smul, add_assoc]
    congr 1
    fin_cases p <;> simp [corner, u, v, hn]
  have low : ∀ {x y : ℕ}, x < 2 * n → y < 2 * n → x • s = y • s → x = y := fun hx hy h =>
    nsmul_injOn_Iio_addOrderOf (by simpa [ord] using hx) (by simpa [ord] using hy) h
  constructor
  · rintro ⟨⟨l, hl⟩, p⟩ ⟨⟨l', hl'⟩, p'⟩ h
    replace h : l • s + corner a b p = l' • s + corner a b p' := h
    rw [form, form] at h
    have hu : ∀ p, (u p = 0 ∨ u p = n) := fun p => by fin_cases p <;> simp [u]
    have hv : v p = v p' := by
      have h01 : ∀ p, v p = 0 ∨ v p = 1 := fun p => by fin_cases p <;> simp [v]
      have mem : ∀ k : ℕ, k • s ∈ AddSubgroup.zmultiples s := fun k =>
        AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples s) k
      rcases h01 p with e | e <;> rcases h01 p' with e' | e' <;> rw [e, e'] at h ⊢
      · refine absurd ?_ nb
        rw [zero_smul, add_zero, one_smul] at h
        rw [← sub_eq_iff_eq_add'.2 h]
        exact sub_mem (mem _) (mem _)
      · refine absurd ?_ nb
        rw [zero_smul, add_zero, one_smul] at h
        rw [← sub_eq_iff_eq_add'.2 h.symm]
        exact sub_mem (mem _) (mem _)
    rw [hv] at h
    have h2 : l + u p = l' + u p' :=
      low (by have := hu p; omega) (by have := hu p'; omega) (add_right_cancel h)
    have h3 : u p = u p' := by rcases hu p with e | e <;> rcases hu p' with e' | e' <;> omega
    obtain rfl : l = l' := by omega
    have : p = p' := by
      have n1 := n0.ne'
      revert hv h3
      fin_cases p <;> fin_cases p' <;> simp [u, v, n1, n1.symm]
    rw [this]
  · intro x
    have ha : a ∈ AddSubgroup.zmultiples s := hn ▸ AddSubgroup.nsmul_mem _
      (AddSubgroup.mem_zmultiples s) n
    have top : AddSubgroup.zmultiples s ⊔ AddSubgroup.zmultiples b = ⊤ := by
      rw [eq_top_iff, ← gen, AddSubgroup.closure_le]
      rintro y (rfl | rfl | rfl)
      exacts [AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples y), AddSubgroup.mem_sup_left ha,
        AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples y)]
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 (top ▸ AddSubgroup.mem_top x)
    obtain ⟨i, hi, rfl⟩ : ∃ i < 2 * n, i • s = y := by
      classical
      simpa [ord] using mem_zmultiples_iff_mem_range_addOrderOf.1 hy
    obtain ⟨j, hj⟩ : ∃ j : Fin 2, j.1 • b = z := by
      obtain ⟨k, rfl⟩ := hz
      rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
      · exact ⟨0, by
          change (0 : ℕ) • b = (2 * m) • b
          rw [show (2 * m) • b = m • (b + b) by module, hb, smul_zero, zero_smul]⟩
      · exact ⟨1, by
          change (1 : ℕ) • b = (2 * m + 1) • b
          rw [show (2 * m + 1) • b = m • (b + b) + b by module, hb, smul_zero, zero_add, one_smul]⟩
    rw [← hj]
    rcases Nat.lt_or_ge i n with h | h
    · refine ⟨(⟨i, h⟩, if j = 0 then 0 else 1), ?_⟩
      change i • s + _ = _
      rw [form]
      fin_cases j <;> simp [u, v]
    · refine ⟨(⟨i - n, by omega⟩, if j = 0 then 3 else 2), ?_⟩
      change (i - n) • s + _ = _
      rw [form]
      fin_cases j <;> simp [u, v, Nat.sub_add_cancel h]

/-- **Two steps equal to their own opposite, one of them a multiple of the third step**: the graph
splits into two Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_mem [Finite A] (gen : AddSubgroup.closure {s, a, b} = ⊤)
    (s2 : s + s ≠ 0) (ha : a + a = 0) (hb : b + b = 0) (a0 : a ≠ 0) (b0 : b ≠ 0) (ab : a ≠ b)
    (mem : a ∈ AddSubgroup.zmultiples s) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, a, b}) 2 := by
  classical
  have half : ∀ {y : A}, y ∈ AddSubgroup.zmultiples s → y + y = 0 → y ≠ 0 →
      ∃ n, n • s = y ∧ addOrderOf s = 2 * n := by
    intro y hy h2 h0
    obtain ⟨n, hn, rfl⟩ : ∃ n < addOrderOf s, n • s = y := by
      simpa using mem_zmultiples_iff_mem_range_addOrderOf.1 hy
    refine ⟨n, rfl, ?_⟩
    obtain ⟨k, hk⟩ : addOrderOf s ∣ n + n :=
      addOrderOf_dvd_iff_nsmul_eq_zero.2 (by rw [add_smul]; exact h2)
    have n0 : n ≠ 0 := by rintro rfl; exact h0 (zero_smul _ _)
    have : k = 1 := by
      have h1 : k ≠ 0 := by rintro rfl; omega
      have h3 : k < 2 := by
        by_contra h
        have := Nat.mul_le_mul_left (addOrderOf s) (show 2 ≤ k by omega)
        omega
      omega
    rw [this] at hk
    omega
  obtain ⟨n, hn, ord⟩ := half mem ha a0
  have nb : b ∉ AddSubgroup.zmultiples s := fun h => by
    obtain ⟨m, hm, ord'⟩ := half h hb b0
    exact ab (by rw [← hn, ← hm, show n = m by omega])
  have n2 : 2 ≤ n := by
    by_contra h
    have h1 : n ≠ 0 := by rintro rfl; exact a0 (by rw [← hn, zero_smul])
    obtain rfl : n = 1 := by omega
    exact s2 (by rw [← two_nsmul, show 2 = addOrderOf s from ord.symm, addOrderOf_nsmul_eq_zero])
  have bij := corner_bijective gen hb hn ord nb
  let E := Equiv.ofBijective _ bij
  let Q : Equiv.Perm A :=
    E.symm.trans (((Equiv.refl (Fin n)).prodCongr Ladder.turn).trans E)
  have hQ : ∀ l < n, ∀ p, Q (l • s + corner a b p) = l • s + corner a b (Ladder.turn p) := by
    intro l hl p
    change E (((Equiv.refl (Fin n)).prodCongr Ladder.turn) (E.symm (E (⟨l, hl⟩, p)))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  -- one way round is the step `a` and the other the step `b`
  have two : ∀ y, (Q y = y + b ∧ Q.symm y = y + a) ∨ (Q y = y + a ∧ Q.symm y = y + b) := by
    intro y
    obtain ⟨⟨⟨l, hl⟩, p⟩, rfl⟩ := bij.2 y
    have back : ∀ p q, Ladder.turn q = p →
        Q.symm (l • s + corner a b p) = l • s + corner a b q := fun p q h => by
      rw [Equiv.symm_apply_eq, hQ l hl, h]
    change (Q (l • s + corner a b p) = l • s + corner a b p + b ∧
      Q.symm (l • s + corner a b p) = l • s + corner a b p + a) ∨
      (Q (l • s + corner a b p) = l • s + corner a b p + a ∧
      Q.symm (l • s + corner a b p) = l • s + corner a b p + b)
    rw [hQ l hl, back p (Ladder.turn.symm p) (Equiv.apply_symm_apply _ _)]
    simp only [add_assoc, add_right_inj]
    fin_cases p
    · exact Or.inl ⟨(zero_add b).symm, (zero_add a).symm⟩
    · exact Or.inr ⟨add_comm a b, hb.symm⟩
    · refine Or.inl ⟨?_, ?_⟩
      · change a = a + b + b
        rw [add_assoc, hb, add_zero]
      · change b = a + b + a
        rw [add_right_comm, ha, zero_add]
    · exact Or.inr ⟨ha.symm, rfl⟩
  obtain ⟨w, hw⟩ := Ladder.exists_good n2
  let P : Fin 2 → Equiv.Perm A := ![Equiv.addRight s, Q]
  have mv : ∀ y, move P y (0, true) = y + s ∧ move P y (0, false) = y + -s ∧
      move P y (1, true) = Q y ∧ move P y (1, false) = Q.symm y := fun y => ⟨rfl, rfl, rfl, rfl⟩
  have na : -a = a := neg_eq_of_add_eq_zero_left ha
  have nb' : -b = b := neg_eq_of_add_eq_zero_left hb
  have s0 : s ≠ 0 := by rintro rfl; exact s2 (add_zero 0)
  have ns : s ≠ -s := fun h => s2 (by nth_rw 2 [h]; exact add_neg_cancel s)
  have own : ∀ {y : A}, y + y = 0 → s ≠ y ∧ -s ≠ y := fun hy =>
    ⟨fun h => s2 (h ▸ hy), fun h => s2 (by rw [← h, ← neg_add, neg_eq_zero] at hy; exact hy)⟩
  refine isHamiltonDecomposableInto_of_good (P := P) hw (by omega)
    (fun l p => l • s + corner a b p) bij (fun p => ?_) (fun l hl i p => ?_) (fun y y' => ?_)
    fun y => ?_
  · change n • s + corner a b p = 0 • s + corner a b (Fin.rev p)
    rw [hn, zero_smul, zero_add]
    fin_cases p
    · exact add_zero a
    · rfl
    · change a + (a + b) = b
      rw [← add_assoc, ha, zero_add]
    · exact ha
  · fin_cases i
    · change l • s + corner a b p + s = (l + 1) • s + corner a b p
      rw [succ_nsmul]; abel
    · exact hQ l hl p
  · obtain ⟨m1, m2, m3, m4⟩ := mv y
    have ex : (∃ m, y' = move P y m) ↔ y' = y + s ∨ y' = y + -s ∨ y' = y + a ∨ y' = y + b := by
      simp only [Prod.exists, Fin.exists_fin_two, Bool.exists_bool, m1, m2, m3, m4]
      rcases two y with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> tauto
    have n1 : ∀ x : A, y - y' = x ↔ y' = y + -x := fun x => by
      rw [sub_eq_iff_eq_add, ← sub_eq_add_neg, eq_sub_iff_add_eq, add_comm, eq_comm]
    have n2 : ∀ x : A, y' - y = x ↔ y' = y + x := fun x => by rw [sub_eq_iff_eq_add, add_comm]
    rw [ex, circulantGraph_adj]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, n1, n2, na, nb']
    constructor
    · tauto
    · intro h
      refine ⟨?_, by tauto⟩
      rintro rfl
      simp [s0, a0, b0] at h
  · obtain ⟨m1, m2, m3, m4⟩ := mv y
    have key : ∀ {c d : A}, move P y (1, true) = y + c → move P y (1, false) = y + d →
        [s, -s, c, d].Nodup → Function.Injective (move P y) := by
      intro c d h1 h2 nd
      let num : Fin 2 × Bool → Fin 4 := fun m =>
        bif m.2 then ![0, 2] m.1 else ![1, 3] m.1
      have inj : Function.Injective num := by decide
      have e : move P y = fun m => y + [s, -s, c, d].get (num m) := by
        funext ⟨i, u⟩
        fin_cases i <;> cases u
        exacts [rfl, rfl, h2, h1]
      rw [e]
      exact (add_right_injective y).comp ((List.nodup_iff_injective_get.1 nd).comp inj)
    have oa := own ha
    have ob := own hb
    rcases two y with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact key h1 h2 (by simp [ns, oa, ob, ab.symm])
    · exact key h1 h2 (by simp [ns, oa, ob, ab])

end TurnBlocks
