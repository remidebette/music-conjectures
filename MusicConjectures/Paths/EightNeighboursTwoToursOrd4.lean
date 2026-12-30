module

public import MusicConjectures.Paths.EightNeighbours
public import MusicConjectures.Paths.TwoTourStepOrd4

/-!
# Eight neighbours: `z` of order 4 when both other steps generate the index-2 subgroup

Applies `TwoTourStep.isHamiltonDecomposableInto_of_double_ord4` to give a clean, hypothesis-free
theorem when `addOrderOf z = 4` and both remaining steps `u, v ∈ E = ⟨y⟩` generate `E`:

* **`EightSteps.isHamiltonDecomposableInto_of_two_tours_ord4_two_gen`**: when `⟨y⟩` has index 2,
  `z ∉ ⟨y⟩` has odd index `g ≥ 5` and `addOrderOf z = 4`, and the two remaining steps `u, v` both
  generate `⟨y⟩`, the graph splits into four Hamilton cycles.

Writing `u = n_u • y` and `v = n_v • y` with `1 ≤ n_u, n_v < g` (replacing a step by its opposite
if needed), both `n_u` and `n_v` are odd since they are coprime to `2 g`. Taking `D 0` to be the
cycle of `u` and `D 1` to be the cycle of `v`, the single choice `a = 0`, `a₂ = (2 g - n_u) • y`,
`p = g • y`, `p₂ = (g + n_v) • y` places both `a₂` and `p₂` in `{g + 1, …, 2 g - 1}` modulo
`M = 2 g`, avoiding the entire window `{1, …, g - 1}`, and gives odd offset sum
`(g - n_u) + n_v ≡ 1 (mod 2)`.

The method is our own.
-/

@[expose] public section

namespace EightSteps

open SimpleGraph SymmetricSteps PaperLib.SimpleGraph

variable {A : Type*} [AddCommGroup A] [Finite A]

/-- **Eight neighbours, `z` of order 4, both remaining steps generate `⟨y⟩`**: the graph splits
into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_two_tours_ord4_two_gen [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (zero : 0 ∉ S) (_neg : ∀ x ∈ S, -x ∈ S) {y z u v : A}
    (_hy : y ∈ S) (_hz : z ∈ S) (_hu : u ∈ S) (_hv : v ∈ S)
    (two : (AddSubgroup.zmultiples y).index = 2) (out : z ∉ AddSubgroup.zmultiples y)
    (odd : Odd (AddSubgroup.zmultiples z).index) (five : 5 ≤ (AddSubgroup.zmultiples z).index)
    (ord4 : addOrderOf z = 4)
    (hgenu : AddSubgroup.zmultiples u = AddSubgroup.zmultiples y)
    (hgenv : AddSubgroup.zmultiples v = AddSubgroup.zmultiples y)
    (hS : S = {y, -y, z, -z, u, -u, v, -v}) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  have := Fintype.ofFinite A
  set E := AddSubgroup.zmultiples y with hE
  set g := (AddSubgroup.zmultiples z).index with hg
  set M := addOrderOf y with hM
  have g2 : g % 2 = 1 := Nat.odd_iff.1 odd
  have hM_eq : M = 2 * g := by
    have c1 := (AddSubgroup.zmultiples y).index_mul_card
    have c2 := (AddSubgroup.zmultiples z).index_mul_card
    rw [← hE, two, hE, Nat.card_zmultiples, ← hM] at c1
    rw [Nat.card_zmultiples, ← hg, ord4] at c2
    omega
  have hy_dvd : ∀ n : ℤ, n • y = 0 ↔ (M : ℤ) ∣ n := fun n => addOrderOf_dvd_iff_zsmul_eq_zero.symm
  have huE : u ∈ E := hgenu ▸ AddSubgroup.mem_zmultiples u
  have hvE : v ∈ E := hgenv ▸ AddSubgroup.mem_zmultiples v
  have hM_ge10 : 10 ≤ M := by omega
  have y2 : y + y ≠ 0 := fun h => by
    have := Int.le_of_dvd (by omega) ((hy_dvd 2).1 (by rw [two_smul, h]))
    omega
  have y0 : y ≠ 0 := fun h => y2 (by rw [h, add_zero])
  have z0 : z ≠ 0 := fun h => by
    have h0 := addOrderOf_zero (G := A); rw [← h, ord4] at h0; omega
  -- Helper: any generator `w` of `E` is `n • y` (up to sign) with `1 ≤ n < g` and `n` odd.
  have norm_gen : ∀ w : A, AddSubgroup.zmultiples w = E →
      ∃ n : ℤ, 1 ≤ n ∧ n < g ∧ n % 2 = 1 ∧ (w = n • y ∨ -w = n • y) := by
    intro w hw
    have hwE : w ∈ E := hw ▸ AddSubgroup.mem_zmultiples w
    obtain ⟨k, hk⟩ := hwE
    let r : ℤ := k % (M : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hr1 : r < M := Int.emod_lt_of_pos _ (by omega)
    have hwr : r • y = w := by
      rw [← hk, show r = k - (M : ℤ) * (k / M) by exact Int.emod_def k M, sub_smul,
        mul_smul, show (M : ℤ) • ((k / M) • y) = (k / M) • ((M : ℤ) • y) by
          rw [← mul_smul, mul_comm, mul_smul],
        (hy_dvd M).2 (dvd_refl _), smul_zero, sub_zero]
    have hcop : Int.gcd r M = 1 := by
      have hord : addOrderOf w = M := by
        have hc : Nat.card (AddSubgroup.zmultiples w) = Nat.card E := by rw [hw]
        rwa [Nat.card_zmultiples, hE, Nat.card_zmultiples, ← hM] at hc
      have hgcd_pos : 0 < Int.gcd r M := by
        by_contra h
        have h0 : Int.gcd r M = 0 := Nat.eq_zero_of_not_pos h
        have hr_zero : r = 0 := Int.gcd_eq_zero_iff.1 h0 |>.1
        rw [hr_zero, zero_smul] at hwr
        rw [← hwr, addOrderOf_zero] at hord
        omega
      set d := Int.gcd r M with hd_def
      have hdvdM_nat : d ∣ M := by exact_mod_cast Int.gcd_dvd_right r M
      have hdvd : ((M / d : ℕ) : ℤ) • w = 0 := by
        rw [← hwr, ← mul_smul, hy_dvd]
        obtain ⟨q, hq⟩ := Int.gcd_dvd_left r M
        rw [← hd_def] at hq
        refine ⟨q, ?_⟩
        rw [hq]
        have hmul : (M / d : ℕ) * d = M := Nat.div_mul_cancel hdvdM_nat
        calc ((M / d : ℕ) : ℤ) * ((d : ℤ) * q)
            = (((M / d : ℕ) * d : ℕ) : ℤ) * q := by push_cast; ring
          _ = (M : ℤ) * q := by rw [hmul]
      have hM_le : M ≤ M / d := by
        have hns : (M / d) • w = 0 := by rwa [← natCast_zsmul]
        have := addOrderOf_le_of_nsmul_eq_zero (x := w)
          (Nat.div_pos (Nat.le_of_dvd (by omega) hdvdM_nat) hgcd_pos) hns
        omega
      have hmul := Nat.div_mul_cancel hdvdM_nat
      nlinarith
    have hrodd : r % 2 = 1 := by
      by_contra h
      have h2r : (2 : ℤ) ∣ r := by omega
      have h2M : (2 : ℤ) ∣ (M : ℤ) := ⟨g, by omega⟩
      have h2g : (2 : ℕ) ∣ Int.gcd r M := by exact_mod_cast Int.dvd_gcd h2r h2M
      rw [hcop] at h2g; omega
    have hrg : r ≠ g := fun h => by
      have hgd : (g : ℤ) ∣ (Int.gcd r M : ℤ) := by
        have h1 : (g : ℤ) ∣ r := by rw [h]
        have h2 : (g : ℤ) ∣ (M : ℤ) := ⟨2, by omega⟩
        exact_mod_cast Int.dvd_gcd h1 h2
      have : g ≤ 1 := Nat.le_of_dvd (by omega) (by rw [hcop] at hgd; exact_mod_cast hgd)
      omega
    rcases lt_or_gt_of_ne hrg with hlt | hgt
    · exact ⟨r, by omega, hlt, hrodd, Or.inl hwr.symm⟩
    · refine ⟨M - r, by omega, by omega, by omega, Or.inr ?_⟩
      rw [← hwr, sub_smul, (hy_dvd M).2 (dvd_refl _), zero_sub]
  obtain ⟨nu, hnu1, hnu2, hnu_odd, hu_eq⟩ := norm_gen u hgenu
  obtain ⟨nv, hnv1, hnv2, hnv_odd, hv_eq⟩ := norm_gen v hgenv
  -- Replace `u`/`v` signs so that `u = nu • y` and `v = nv • y` (the graph only depends on `{±u, ±v}`).
  let u' : A := nu • y
  let v' : A := nv • y
  have hS_uv : ∀ x : A, x ∈ S ↔ x = y ∨ x = -y ∨ x = z ∨ x = -z ∨
      x = u' ∨ x = -u' ∨ x = v' ∨ x = -v' := fun x => by
    rw [hS]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hu_eq with hu' | hu' <;> rcases hv_eq with hv' | hv'
    · have h1 : u = u' := hu'; have h2 : v = v' := hv'; rw [h1, h2]
    · have h1 : u = u' := hu'; have h2 : v = -v' := by rw [show v' = -v from hv'.symm, neg_neg]
      rw [h1, h2]; simp only [neg_neg]
      exact ⟨fun h => by rcases h with h|h|h|h|h|h|h|h <;> simp [h],
             fun h => by rcases h with h|h|h|h|h|h|h|h <;> simp [h]⟩
    · have h1 : u = -u' := by rw [show u' = -u from hu'.symm, neg_neg]
      have h2 : v = v' := hv'; rw [h1, h2]; simp only [neg_neg]
      exact ⟨fun h => by rcases h with h|h|h|h|h|h|h|h <;> simp [h],
             fun h => by rcases h with h|h|h|h|h|h|h|h <;> simp [h]⟩
    · have h1 : u = -u' := by rw [show u' = -u from hu'.symm, neg_neg]
      have h2 : v = -v' := by rw [show v' = -v from hv'.symm, neg_neg]
      rw [h1, h2]; simp only [neg_neg]
      exact ⟨fun h => by rcases h with h|h|h|h|h|h|h|h <;> simp [h],
             fun h => by rcases h with h|h|h|h|h|h|h|h <;> simp [h]⟩
  -- `u', v', y, z` are all pairwise distinct up to sign (since `S.card = 8`).
  have hcard_eq : ({y, -y, z, -z, u', -u', v', -v'} : Finset A).card = 8 := by
    have heq : S = {y, -y, z, -z, u', -u', v', -v'} := by
      ext x; rw [hS_uv]; simp
    rwa [← heq]
  have hnodup : [y, -y, z, -z, u', -u', v', -v'].Nodup := by
    have hmem : ∀ (a : A) (l : List A), a ∈ l →
        (insert a l.toFinset).card ≤ l.length := fun a l ha => by
      rw [Finset.insert_eq_of_mem (List.mem_toFinset.2 ha)]
      exact List.toFinset_card_le l
    by_contra hnd
    have hlt : ([y, -y, z, -z, u', -u', v', -v'] : List A).toFinset.card <
        [y, -y, z, -z, u', -u', v', -v'].length := by
      have hne : ∀ l : List A, ¬ l.Nodup → l.toFinset.card < l.length := by
        intro l
        induction l with
        | nil => intro h; exact absurd List.nodup_nil h
        | cons a t ih =>
          intro h
          rw [List.nodup_cons] at h
          by_cases ha : a ∈ t
          · calc (a :: t).toFinset.card
                = t.toFinset.card := by
                    rw [List.toFinset_cons, Finset.insert_eq_of_mem (List.mem_toFinset.2 ha)]
              _ ≤ t.length := List.toFinset_card_le t
              _ < (a :: t).length := Nat.lt_succ_self _
          · have hnt : ¬ t.Nodup := fun ht => h ⟨ha, ht⟩
            calc (a :: t).toFinset.card
                ≤ t.toFinset.card + 1 := by
                    rw [List.toFinset_cons]; exact Finset.card_insert_le _ _
              _ < t.length + 1 := Nat.succ_lt_succ (ih hnt)
              _ = (a :: t).length := rfl
      exact hne _ hnd
    have hto : ([y, -y, z, -z, u', -u', v', -v'] : List A).toFinset =
        {y, -y, z, -z, u', -u', v', -v'} := by simp
    rw [hto, hcard_eq] at hlt
    exact absurd hlt (by simp)
  -- Subtype elements `uSub, vSub : E` and the two cycle graphs `D 0, D 1` on `E`.
  let uSub : E := ⟨u', ⟨nu, rfl⟩⟩
  let vSub : E := ⟨v', ⟨nv, rfl⟩⟩
  have hgenu' : AddSubgroup.zmultiples u' = E := by
    rcases hu_eq with hu' | hu'
    · rwa [show u' = u from hu'.symm]
    · rw [show u' = -u from hu'.symm, AddSubgroup.zmultiples_neg, hgenu]
  have hgenv' : AddSubgroup.zmultiples v' = E := by
    rcases hv_eq with hv' | hv'
    · rwa [show v' = v from hv'.symm]
    · rw [show v' = -v from hv'.symm, AddSubgroup.zmultiples_neg, hgenv]
  have u'0 : u' ≠ 0 := fun h => by
    rw [show u' = nu • y from rfl, hy_dvd] at h
    have := Int.le_of_dvd (by omega) h; omega
  have v'0 : v' ≠ 0 := fun h => by
    rw [show v' = nv • y from rfl, hy_dvd] at h
    have := Int.le_of_dvd (by omega) h; omega
  have u'2 : u' + u' ≠ 0 := fun h => by
    have := Int.le_of_dvd (by omega) ((hy_dvd (2 * nu)).1 (by rw [mul_smul, two_smul]; exact h))
    omega
  have v'2 : v' + v' ≠ 0 := fun h => by
    have := Int.le_of_dvd (by omega) ((hy_dvd (2 * nv)).1 (by rw [mul_smul, two_smul]; exact h))
    omega
  have hu'Sub0 : uSub ≠ 0 := fun h => u'0 (congrArg Subtype.val h)
  have hv'Sub0 : vSub ≠ 0 := fun h => v'0 (congrArg Subtype.val h)
  have hu'Sub2 : uSub + uSub ≠ 0 := fun h => u'2 (congrArg Subtype.val h)
  have hv'Sub2 : vSub + vSub ≠ 0 := fun h => v'2 (congrArg Subtype.val h)
  let D : Fin 2 → SimpleGraph E := ![circulantGraph {uSub}, circulantGraph {vSub}]
  have degD : ∀ r w, ((D r).neighborSet w).encard = 2 := fun r w => by
    fin_cases r
    · exact FreeSquares.encard_step hu'Sub2 w
    · exact FreeSquares.encard_step hv'Sub2 w
  have conn_step : ∀ (w : E), AddSubgroup.zmultiples (w : A) = E →
      (circulantGraph ({w} : Set E)).Connected := fun w hw => by
    have hw0 : w ≠ 0 := by
      intro h; have : (w : A) = 0 := congrArg Subtype.val h
      rw [this, AddSubgroup.zmultiples_zero_eq_bot] at hw
      have := AddSubgroup.mem_zmultiples y
      rw [← hE, ← hw] at this
      exact y0 this
    refine ⟨fun x₁ x₂ => ?_⟩
    have hdiff : ((x₂ - x₁ : E) : A) ∈ AddSubgroup.zmultiples (w : A) := hw.symm ▸ (x₂ - x₁).2
    obtain ⟨k, hk⟩ := hdiff
    have hwalk : ∀ (n : ℕ) (x : E), (circulantGraph ({w} : Set E)).Reachable x (x + n • w) := by
      intro n x
      induction n with
      | zero => simp
      | succ n ih =>
        refine ih.trans (Adj.reachable ?_)
        rw [LiftedTours.step_adj hw0]
        left; rw [succ_nsmul]; abel
    have hneg : ∀ (n : ℕ) (x : E), (circulantGraph ({w} : Set E)).Reachable x (x - n • w) := by
      intro n x
      induction n with
      | zero => simp
      | succ n ih =>
        refine ih.trans (Adj.reachable ?_)
        rw [LiftedTours.step_adj hw0]
        right; rw [succ_nsmul]; abel
    have hxe : x₂ = x₁ + k • w := Subtype.ext (by
      change (x₂ : A) = (x₁ : A) + k • (w : A)
      have hk' : k • (w : A) = (x₂ : A) - (x₁ : A) := hk
      rw [hk']; abel)
    rw [hxe]
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · simpa using hwalk n x₁
    · simpa [sub_eq_add_neg] using hneg n x₁
  have connD : ∀ r, (D r).Connected := fun r => by
    fin_cases r
    · exact conn_step uSub hgenu'
    · exact conn_step vSub hgenv'
  have disD : Disjoint (D 0) (D 1) := by
    rw [disjoint_left]
    intro x₁ x₂ h1 h2
    change (circulantGraph {uSub}).Adj x₁ x₂ at h1
    change (circulantGraph {vSub}).Adj x₁ x₂ at h2
    rw [LiftedTours.step_adj hu'Sub0] at h1
    rw [LiftedTours.step_adj hv'Sub0] at h2
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have hsub : uSub = vSub := add_left_cancel (h1.symm.trans h2)
      exact hnodup.2.2.2.2.1.2.1 (congrArg Subtype.val hsub)
    · have hsub : uSub = -vSub := by
        have h := h1.symm.trans h2; rw [sub_eq_add_neg] at h; exact add_left_cancel h
      exact hnodup.2.2.2.2.1.2.2 (congrArg Subtype.val hsub)
    · have hsub : -uSub = vSub := by
        have h := h1.symm.trans h2; rw [sub_eq_add_neg] at h; exact add_left_cancel h
      exact hnodup.2.2.2.2.2.1.1 (congrArg Subtype.val hsub)
    · have hsub : -uSub = -vSub := by
        have h := h1.symm.trans h2; rw [sub_eq_add_neg, sub_eq_add_neg] at h
        exact add_left_cancel h
      exact hnodup.2.2.2.2.2.1.2 (congrArg Subtype.val hsub)
  have stepD : ∀ r x₁ x₂, (D r).Adj x₁ x₂ → (x₂ : A) - x₁ ≠ y := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
    intro r x₁ x₂ h heq
    fin_cases r
    · change (circulantGraph {uSub}).Adj x₁ x₂ at h
      rw [LiftedTours.step_adj hu'Sub0] at h
      rcases h with h | h
      · have : u' = y := by
          have hv : (x₂ : A) = (x₁ : A) + u' := congrArg Subtype.val h
          rw [← heq, hv]; abel
        exact hnodup.1.2.2.2.1 this.symm
      · have : -u' = y := by
          have hv : (x₂ : A) = (x₁ : A) - u' := congrArg Subtype.val h
          rw [← heq, hv]; abel
        exact hnodup.1.2.2.2.2.1 this.symm
    · change (circulantGraph {vSub}).Adj x₁ x₂ at h
      rw [LiftedTours.step_adj hv'Sub0] at h
      rcases h with h | h
      · have : v' = y := by
          have hv : (x₂ : A) = (x₁ : A) + v' := congrArg Subtype.val h
          rw [← heq, hv]; abel
        exact hnodup.1.2.2.2.2.2.1 this.symm
      · have : -v' = y := by
          have hv : (x₂ : A) = (x₁ : A) - v' := congrArg Subtype.val h
          rw [← heq, hv]; abel
        exact hnodup.1.2.2.2.2.2.2 this.symm
  -- The explicit pair: `a = 0`, `a₂ = (2 g - nu) • y`, `p = g • y`, `p₂ = (g + nv) • y`.
  let aE : E := ⟨0, zero_mem _⟩
  let a2E : E := ⟨((2 * g : ℤ) - nu) • y, ⟨(2 * g : ℤ) - nu, rfl⟩⟩
  let pE : E := ⟨(g : ℤ) • y, ⟨g, rfl⟩⟩
  let p2E : E := ⟨((g : ℤ) + nv) • y, ⟨(g : ℤ) + nv, rfl⟩⟩
  have aD : (D 0).Adj aE a2E := by
    rw [show D 0 = circulantGraph {uSub} from rfl, LiftedTours.step_adj hu'Sub0]; right
    refine Subtype.ext ?_
    change ((2 * g : ℤ) - nu) • y = 0 - nu • y
    rw [sub_smul, show (2 * g : ℤ) = (M : ℤ) by omega, (hy_dvd M).2 (dvd_refl _)]
  have pD : (D 1).Adj pE p2E := by
    rw [show D 1 = circulantGraph {vSub} from rfl, LiftedTours.step_adj hv'Sub0]; left
    refine Subtype.ext ?_
    change ((g : ℤ) + nv) • y = (g : ℤ) • y + nv • y
    exact add_smul _ _ _
  refine TwoTourStep.isHamiltonDecomposableInto_of_double_ord4 rfl two out odd five ord4 degD
    connD disD stepD ?_ fun w₁ w₂ => ?_
  · refine ⟨aE, a2E, pE, p2E, 0, (2 * g : ℤ) - nu, g, (g : ℤ) + nv, aD, pD,
      by simp [aE], rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have := Int.eq_zero_of_abs_lt_dvd (by
        have h' := (Dvd.intro_left 2 rfl : (g : ℤ) ∣ 2 * g).sub h
        convert h' using 1) (abs_lt.2 ⟨by omega, by omega⟩)
      omega
    · change (g : ℤ) ∣ (g : ℤ) - 0; simp
    · intro h; have := Int.le_of_dvd (by omega) h; omega
    · intro h; have := Int.le_of_dvd (by omega) h; omega
    · right
      have h1 : (((2 * g : ℤ) - nu) - 0) % (g : ℤ) = (g : ℤ) - nu := by
        rw [sub_zero, show (2 * g : ℤ) - nu = ((g : ℤ) - nu) + (g : ℤ) by ring,
          Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      have h2 : (((g : ℤ) + nv) - g) % (g : ℤ) = nv := by
        rw [add_sub_cancel_left, Int.emod_eq_of_lt (by omega) (by omega)]
      change ((((2 * g : ℤ) - nu) - 0) % (g : ℤ) + (((g : ℤ) + nv) - g) % (g : ℤ)) % 2 = 1
      rw [h1, h2]; omega
    · intro n hn1 hn2 h
      have h1 : -(2 * (g : ℤ)) < 0 + 1 + n - ((2 * g : ℤ) - nu) := by omega
      have h2 : 0 + 1 + n - ((2 * g : ℤ) - nu) < 2 * (g : ℤ) := by omega
      have := Int.eq_zero_of_abs_lt_dvd (by rwa [← hM, hM_eq, Nat.cast_mul, Nat.cast_ofNat] at h)
        (abs_lt.2 ⟨h1, h2⟩)
      omega
    · intro n hn1 hn2 h
      have h1 : -(2 * (g : ℤ)) < 0 + 1 + n - ((g : ℤ) + nv) := by omega
      have h2 : 0 + 1 + n - ((g : ℤ) + nv) < 2 * (g : ℤ) := by omega
      have := Int.eq_zero_of_abs_lt_dvd (by rwa [← hM, hM_eq, Nat.cast_mul, Nat.cast_ofNat] at h)
        (abs_lt.2 ⟨h1, h2⟩)
      omega
  · have cov : ∀ a : A, a ∈ E ∨ a - z ∈ E := fun a => by
      by_cases h : a ∈ E
      · exact Or.inl h
      · refine Or.inr ?_
        rw [sub_eq_add_neg, AddSubgroup.add_mem_iff_of_index_two two, neg_mem_iff]
        exact iff_of_false h out
    have dbl : (∃ r, (TwoTourStep.double z (D r)).Adj w₁ w₂) ↔
        w₂ = w₁ + u' ∨ w₂ = w₁ - u' ∨ w₂ = w₁ + v' ∨ w₂ = w₁ - v' := by
      constructor
      · rintro ⟨r, x₁, x₂, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · fin_cases r
          · change (circulantGraph {uSub}).Adj x₁ x₂ at h
            rw [LiftedTours.step_adj hu'Sub0] at h
            rcases h with h | h <;> have hv := congrArg Subtype.val h
            · left; exact hv
            · right; left; exact hv
          · change (circulantGraph {vSub}).Adj x₁ x₂ at h
            rw [LiftedTours.step_adj hv'Sub0] at h
            rcases h with h | h <;> have hv := congrArg Subtype.val h
            · right; right; left; exact hv
            · right; right; right; exact hv
        · fin_cases r
          · change (circulantGraph {uSub}).Adj x₁ x₂ at h
            rw [LiftedTours.step_adj hu'Sub0] at h
            rcases h with h | h <;> have hv : (x₂ : A) = _ := congrArg Subtype.val h
            · left; rw [hv]; change (x₁ : A) + u' + z = (x₁ : A) + z + u'; abel
            · right; left; rw [hv]; change (x₁ : A) - u' + z = (x₁ : A) + z - u'; abel
          · change (circulantGraph {vSub}).Adj x₁ x₂ at h
            rw [LiftedTours.step_adj hv'Sub0] at h
            rcases h with h | h <;> have hv : (x₂ : A) = _ := congrArg Subtype.val h
            · right; right; left; rw [hv]; change (x₁ : A) + v' + z = (x₁ : A) + z + v'; abel
            · right; right; right; rw [hv]; change (x₁ : A) - v' + z = (x₁ : A) + z - v'; abel
      · intro h
        have go : ∀ (r : Fin 2) (s : A) (hs : s ∈ E),
            (∀ x₁ x₂ : E, (D r).Adj x₁ x₂ ↔ (x₂ : A) = x₁ + s ∨ (x₂ : A) = x₁ - s) →
            w₂ = w₁ + s ∨ w₂ = w₁ - s → (TwoTourStep.double z (D r)).Adj w₁ w₂ := by
          intro r s hs hD hw
          rcases cov w₁ with h1 | h1
          · have h2 : w₂ ∈ E := by
              rcases hw with rfl | rfl
              · exact add_mem h1 hs
              · exact sub_mem h1 hs
            refine ⟨⟨w₁, h1⟩, ⟨w₂, h2⟩, (hD _ _).2 hw, Or.inl ⟨rfl, rfl⟩⟩
          · have h2 : w₂ - z ∈ E := by
              rcases hw with rfl | rfl
              · rw [show w₁ + s - z = (w₁ - z) + s by abel]; exact add_mem h1 hs
              · rw [show w₁ - s - z = (w₁ - z) - s by abel]; exact sub_mem h1 hs
            refine ⟨⟨w₁ - z, h1⟩, ⟨w₂ - z, h2⟩, (hD _ _).2 ?_,
              Or.inr ⟨(sub_add_cancel _ _).symm, (sub_add_cancel _ _).symm⟩⟩
            rcases hw with rfl | rfl
            · left; change w₁ + s - z = w₁ - z + s; abel
            · right; change w₁ - s - z = w₁ - z - s; abel
        rcases h with h | h | h | h
        · exact ⟨0, go 0 u' ⟨nu, rfl⟩ (fun x₁ x₂ => by
            change (circulantGraph {uSub}).Adj x₁ x₂ ↔ _
            rw [LiftedTours.step_adj hu'Sub0]; simp [Subtype.ext_iff, uSub]) (Or.inl h)⟩
        · exact ⟨0, go 0 u' ⟨nu, rfl⟩ (fun x₁ x₂ => by
            change (circulantGraph {uSub}).Adj x₁ x₂ ↔ _
            rw [LiftedTours.step_adj hu'Sub0]; simp [Subtype.ext_iff, uSub]) (Or.inr h)⟩
        · exact ⟨1, go 1 v' ⟨nv, rfl⟩ (fun x₁ x₂ => by
            change (circulantGraph {vSub}).Adj x₁ x₂ ↔ _
            rw [LiftedTours.step_adj hv'Sub0]; simp [Subtype.ext_iff, vSub]) (Or.inl h)⟩
        · exact ⟨1, go 1 v' ⟨nv, rfl⟩ (fun x₁ x₂ => by
            change (circulantGraph {vSub}).Adj x₁ x₂ ↔ _
            rw [LiftedTours.step_adj hv'Sub0]; simp [Subtype.ext_iff, vSub]) (Or.inr h)⟩
    rw [dbl, LiftedTours.step_adj y0, LiftedTours.step_adj z0,
      ColourSwitch.circulantGraph_adj' (by simpa using zero), Finset.mem_coe, Finset.mem_coe,
      hS_uv, hS_uv]
    have e1 : ∀ x : A, w₂ - w₁ = x ↔ w₂ = w₁ + x := fun x => by rw [sub_eq_iff_eq_add']
    have e2 : ∀ x : A, w₂ - w₁ = -x ↔ w₂ = w₁ - x := fun x => by rw [e1, sub_eq_add_neg]
    have e3 : ∀ x : A, w₁ - w₂ = x ↔ w₂ = w₁ - x := fun x => by
      rw [← e2, ← neg_sub w₂ w₁, neg_eq_iff_eq_neg]
    have e4 : ∀ x : A, w₁ - w₂ = -x ↔ w₂ = w₁ + x := fun x => by rw [e3, sub_neg_eq_add]
    rw [e1 y, e2 y, e1 z, e2 z, e1 u', e2 u', e1 v', e2 v',
        e3 y, e4 y, e3 z, e4 z, e3 u', e4 u', e3 v', e4 v']
    generalize (w₂ = w₁ + y) = P₁, (w₂ = w₁ - y) = P₂, (w₂ = w₁ + z) = P₃, (w₂ = w₁ - z) = P₄,
      (w₂ = w₁ + u') = P₅, (w₂ = w₁ - u') = P₆, (w₂ = w₁ + v') = P₇, (w₂ = w₁ - v') = P₈
    clear * -
    tauto

end EightSteps
