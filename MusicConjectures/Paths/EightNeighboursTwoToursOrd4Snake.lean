module

public import MusicConjectures.Paths.TwoTourStepOrd4

/-!
# Eight neighbours: a step with two tours, `z` of order 4, `u` generates `⟨y⟩`, `v = ±d • u`

Proves the **exact-divisor snake** family of `addOrderOf z = 4` (covering 90 of the 171 remaining
`one_gen_odd_other_odd` note-clock cases up to 100 notes):

* **`EightSteps.isHamiltonDecomposableInto_of_two_tours_ord4_snake`**: `y` makes two tours
  (`E = ⟨y⟩` of index 2), `z ∉ E` has order 4 and odd index `g ≥ 5`, `u` generates `E`, and
  `v = d • u` (or `-d • u`) for an odd divisor `d` of `g` with `3 ≤ d < g`.

Write `M = 2 g = d * m` with `m = 2 * (g / d) ≥ 6` even. On `ZMod M` (pushed to `E` along
`k ↦ k • u`), we split `Cay(ZMod M, {±1, ±d})` into two explicit Hamilton cycles:

* `D 0` takes all `+d` edges with `x < M - d` and the `+1` edges with
  `((x % d) % 2 = 0 ∧ M - d ≤ x) ∨ ((x % d) % 2 = 1 ∧ x < d)` (a boustrophedon snake across the
  `d` cosets of `⟨d⟩`);
* `D 1` takes the complement (the `d` wrap-around `+d` edges and the remaining `+1` edges).

In `y`-coordinates at `α = 0`, the `v`-edge `(0, -v)` lies in `D 1` (at `x = M - d`) and the
`v`-edge `(g • y, g • y + v)` lies in `D 0` (at `x = g < M - d`), feeding directly into
`TwoTourStep.isHamiltonDecomposableInto_of_double_ord4`.
-/

@[expose] public section

namespace EightSteps

open SimpleGraph PaperLib.SimpleGraph

variable {A : Type*} [AddCommGroup A] [Finite A]

private lemma nodup_of_toFinset_card_eq' {α : Type*} [DecidableEq α] :
    ∀ l : List α, l.toFinset.card = l.length → l.Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    simp only [List.toFinset_cons, List.length_cons] at h
    by_cases ha : a ∈ t.toFinset
    · rw [Finset.insert_eq_of_mem ha] at h
      have hle : t.toFinset.card ≤ t.length := List.toFinset_card_le t
      omega
    · rw [Finset.card_insert_of_notMem ha] at h
      exact List.nodup_cons.2 ⟨fun hm => ha (List.mem_toFinset.2 hm),
        nodup_of_toFinset_card_eq' t (by omega)⟩

/-- Helper: adjacency in `cycleGraph M` for `3 ≤ M`, written purely in `ℕ`. -/
private lemma cycleGraph_adj_nat {M : ℕ} (hM : 3 ≤ M) (a b : Fin M) :
    (SimpleGraph.cycleGraph M).Adj a b ↔
      b.1 = (a.1 + 1) % M ∨ a.1 = (b.1 + 1) % M := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 2 := ⟨M - 2, by omega⟩
  rw [SimpleGraph.cycleGraph_adj]
  have h1 : ∀ x y : Fin (n + 2), x - y = 1 ↔ x.1 = (y.1 + 1) % (n + 2) := by
    intro x y
    have hx := x.2; have hy := y.2
    have hval : (1 : Fin (n + 2)).1 = 1 := by
      change 1 % (n + 2) = 1; exact Nat.mod_eq_of_lt (by omega)
    constructor
    · intro h
      have hv := congrArg Fin.val h
      rw [Fin.val_sub, hval] at hv
      have hsub : (n + 2 - y.1) + x.1 = x.1 + (n + 2 - y.1) := add_comm _ _
      by_cases hyx : y.1 ≤ x.1
      · have hmod : (n + 2 - y.1 + x.1) % (n + 2) = x.1 - y.1 := by
          rw [show n + 2 - y.1 + x.1 = (n + 2) + (x.1 - y.1) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hv
        rw [Nat.mod_eq_of_lt (by omega : y.1 + 1 < n + 2)]; omega
      · have hmod : (n + 2 - y.1 + x.1) % (n + 2) = n + 2 - y.1 + x.1 :=
          Nat.mod_eq_of_lt (by omega)
        rw [hmod] at hv
        have hy_eq : y.1 = n + 1 := by omega
        have hx_eq : x.1 = 0 := by omega
        rw [hy_eq, hx_eq, show n + 1 + 1 = n + 2 by omega, Nat.mod_self]
    · intro h
      apply Fin.ext
      rw [Fin.val_sub, hval, h]
      by_cases hyn : y.1 + 1 < n + 2
      · rw [Nat.mod_eq_of_lt hyn, show n + 2 - y.1 + (y.1 + 1) = (n + 2) + 1 by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < n + 2)]
      · have hy_eq : y.1 = n + 1 := by omega
        rw [hy_eq, show n + 1 + 1 = n + 2 by omega, Nat.mod_self, add_zero,
          show n + 2 - (n + 1) = 1 by omega, Nat.mod_eq_of_lt (by omega : 1 < n + 2)]
  rw [h1 a b, h1 b a, or_comm]

/-- Helper: `cycleGraph M` on `Fin M` has vertex degree 2 when `3 ≤ M`. -/
private lemma cycleGraph_deg_two {M : ℕ} (hM : 3 ≤ M) (v : Fin M) :
    ((SimpleGraph.cycleGraph M).neighborSet v).encard = 2 := by
  have hv := v.2
  have h1 : (SimpleGraph.cycleGraph M).neighborSet v =
      ({⟨(v.1 + 1) % M, Nat.mod_lt _ (by omega)⟩,
        ⟨(v.1 + M - 1) % M, Nat.mod_lt _ (by omega)⟩} : Finset (Fin M)) := by
    ext w
    have hw := w.2
    simp only [SimpleGraph.mem_neighborSet, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, cycleGraph_adj_nat hM]
    have hback : v.1 = (w.1 + 1) % M ↔ w.1 = (v.1 + M - 1) % M := by
      by_cases hv0 : v.1 = 0
      · rw [hv0, zero_add, show M - 1 = M - 1 from rfl, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
        by_cases hw_last : w.1 + 1 = M
        · rw [hw_last, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega : w.1 + 1 < M)]; omega
      · rw [show v.1 + M - 1 = M + (v.1 - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega : v.1 - 1 < M)]
        by_cases hw_last : w.1 + 1 = M
        · rw [hw_last, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega : w.1 + 1 < M)]; omega
    rw [hback]
  rw [h1, Set.encard_coe_eq_coe_finsetCard]
  have hne : (⟨(v.1 + 1) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) ≠
      ⟨(v.1 + M - 1) % M, Nat.mod_lt _ (by omega)⟩ := by
    intro h
    have hv' : (v.1 + 1) % M = (v.1 + M - 1) % M := congrArg Fin.val h
    by_cases hv0 : v.1 = 0
    · rw [hv0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega : 1 < M),
        Nat.mod_eq_of_lt (by omega : M - 1 < M)] at hv'; omega
    · by_cases hvl : v.1 + 1 = M
      · rw [hvl, Nat.mod_self, show v.1 + M - 1 = M + (v.1 - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega : v.1 - 1 < M)] at hv'; omega
      · rw [Nat.mod_eq_of_lt (by omega : v.1 + 1 < M),
          show v.1 + M - 1 = M + (v.1 - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega : v.1 - 1 < M)] at hv'; omega
  rw [Finset.card_pair hne]
  rfl

/-- Helper: `cycleGraph M` on `Fin M` is connected when `3 ≤ M`. -/
private lemma cycleGraph_connected {M : ℕ} (hM : 3 ≤ M) :
    (SimpleGraph.cycleGraph M).Connected := by
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun u v => ?_⟩
  have reach0 : ∀ n : ℕ, (hn : n < M) →
      (SimpleGraph.cycleGraph M).Reachable ⟨0, by omega⟩ ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      rw [cycleGraph_adj_nat hM]
      left
      exact (Nat.mod_eq_of_lt hk).symm
  exact (reach0 u.1 u.2).symm.trans (reach0 v.1 v.2)

/-- Snake bijection `f0` for `D 0` on `Fin (d * m)`. -/
private def snakeF0 (d m : ℕ) (hm : 0 < m) (i : Fin (d * m)) : Fin (d * m) :=
  let r := i.1 / m
  let q := i.1 % m
  let j := if r % 2 = 0 then q else m - 1 - q
  ⟨j * d + r, by
    have hr : r < d := Nat.div_lt_of_lt_mul (mul_comm d m ▸ i.2)
    have hq : q < m := Nat.mod_lt i.1 hm
    have hj : j < m := by dsimp [j]; split_ifs <;> omega
    have h1 : j * d + d ≤ m * d := by
      have := Nat.mul_le_mul_right d (show j + 1 ≤ m by omega)
      simpa [Nat.succ_mul] using this
    calc j * d + r < j * d + d := by omega
      _ ≤ m * d := h1
      _ = d * m := mul_comm m d⟩

/-- Snake bijection `f1` for `D 1` on `Fin (d * m)`. -/
private def snakeF1 (d m : ℕ) (hd : 1 ≤ d) (hm : 2 ≤ m) (i : Fin (d * m)) : Fin (d * m) :=
  if h : i.1 < 2 * (d - 1) then
    let r := i.1 / 2
    let p := i.1 % 2
    let j := if r % 2 = 0 then 0 else m - 1
    ⟨j * d + r + p, by
      have hr : r < d - 1 := by omega
      have hp : p < 2 := by omega
      have hj : j ≤ m - 1 := by dsimp [j]; split_ifs <;> omega
      have hmd : (m - 1) * d + d = m * d := by
        calc (m - 1) * d + d = (m - 1 + 1) * d := (Nat.succ_mul (m - 1) d).symm
          _ = m * d := by rw [Nat.sub_add_cancel (by omega)]
      have h1 : j * d ≤ (m - 1) * d := Nat.mul_le_mul_right d hj
      have h2 : r + p < d := by omega
      calc j * d + r + p < j * d + d := by omega
        _ ≤ (m - 1) * d + d := by omega
        _ = m * d := hmd
        _ = d * m := mul_comm m d⟩
  else
    ⟨i.1 - (d - 1), by
      have := i.2
      omega⟩

private lemma snakeF0_inj {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    Function.Injective (snakeF0 d m hm) := by
  intro a b h
  have hv := congrArg Fin.val h
  dsimp [snakeF0] at hv
  have ha_r : a.1 / m < d := Nat.div_lt_of_lt_mul (mul_comm d m ▸ a.2)
  have hb_r : b.1 / m < d := Nat.div_lt_of_lt_mul (mul_comm d m ▸ b.2)
  have ha_q : a.1 % m < m := Nat.mod_lt a.1 hm
  have hb_q : b.1 % m < m := Nat.mod_lt b.1 hm
  have hr_eq : a.1 / m = b.1 / m := by
    have h1 := congrArg (· % d) hv
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt ha_r, Nat.mod_eq_of_lt hb_r] at h1
    exact h1
  have hj_eq : (if a.1 / m % 2 = 0 then a.1 % m else m - 1 - a.1 % m) =
      (if b.1 / m % 2 = 0 then b.1 % m else m - 1 - b.1 % m) := by
    rw [hr_eq] at hv
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_right_cancel (by rwa [hr_eq]))
  have hq_eq : a.1 % m = b.1 % m := by
    rw [hr_eq] at hj_eq
    split_ifs at hj_eq <;> omega
  apply Fin.ext
  have ha_div := Nat.div_add_mod a.1 m
  have hb_div := Nat.div_add_mod b.1 m
  rw [hr_eq, hq_eq] at ha_div
  omega

private lemma snakeF1_inj {d m : ℕ} (hd : 1 ≤ d) (hd_odd : d % 2 = 1) (hm : 2 ≤ m) :
    Function.Injective (snakeF1 d m hd hm) := by
  intro a b h
  have hv := congrArg Fin.val h
  dsimp only [snakeF1] at hv
  have hmd : (m - 1) * d + d = m * d := by
    calc (m - 1) * d + d = (m - 1 + 1) * d := (Nat.succ_mul (m - 1) d).symm
      _ = m * d := by rw [Nat.sub_add_cancel (by omega)]
  have hmd_pos : 0 < (m - 1) * d := Nat.mul_pos (by omega) (by omega)
  by_cases ha : a.1 < 2 * (d - 1) <;> by_cases hb : b.1 < 2 * (d - 1)
  · simp only [ha, hb, ↓reduceDIte] at hv
    have ha_r : a.1 / 2 < d - 1 := by omega
    have hb_r : b.1 / 2 < d - 1 := by omega
    have ha_p : a.1 % 2 < 2 := by omega
    have hb_p : b.1 % 2 < 2 := by omega
    have hmod_eq : (a.1 / 2 + a.1 % 2) % d = (b.1 / 2 + b.1 % 2) % d := by
      have h1 := congrArg (· % d) hv
      have hl : ((if a.1 / 2 % 2 = 0 then 0 else m - 1) * d + a.1 / 2 + a.1 % 2) % d =
          (a.1 / 2 + a.1 % 2) % d := by
        rw [add_assoc, Nat.mul_add_mod_self_right]
      have hr : ((if b.1 / 2 % 2 = 0 then 0 else m - 1) * d + b.1 / 2 + b.1 % 2) % d =
          (b.1 / 2 + b.1 % 2) % d := by
        rw [add_assoc, Nat.mul_add_mod_self_right]
      rwa [hl, hr] at h1
    have hs_eq : a.1 / 2 + a.1 % 2 = b.1 / 2 + b.1 % 2 := by
      rw [Nat.mod_eq_of_lt (by omega : a.1 / 2 + a.1 % 2 < d),
        Nat.mod_eq_of_lt (by omega : b.1 / 2 + b.1 % 2 < d)] at hmod_eq
      exact hmod_eq
    have hj_eq : (if a.1 / 2 % 2 = 0 then 0 else m - 1) * d =
        (if b.1 / 2 % 2 = 0 then 0 else m - 1) * d := by omega
    by_cases h1 : a.1 / 2 % 2 = 0 <;> by_cases h2 : b.1 / 2 % 2 = 0
    · apply Fin.ext; omega
    · simp only [h1, h2, ↓reduceIte, zero_mul] at hj_eq; omega
    · simp only [h1, h2, ↓reduceIte, zero_mul] at hj_eq; omega
    · apply Fin.ext; omega
  · exfalso
    simp only [ha, hb, ↓reduceDIte] at hv
    have ha_r : a.1 / 2 < d - 1 := by omega
    have ha_p : a.1 % 2 < 2 := by omega
    have hb_lt : b.1 < m * d := mul_comm d m ▸ b.2
    by_cases h1 : a.1 / 2 % 2 = 0
    · simp only [h1, ↓reduceIte, zero_mul, zero_add] at hv; omega
    · simp only [h1, ↓reduceIte] at hv; omega
  · exfalso
    simp only [ha, hb, ↓reduceDIte] at hv
    have hb_r : b.1 / 2 < d - 1 := by omega
    have hb_p : b.1 % 2 < 2 := by omega
    have ha_lt : a.1 < m * d := mul_comm d m ▸ a.2
    by_cases h1 : b.1 / 2 % 2 = 0
    · simp only [h1, ↓reduceIte, zero_mul, zero_add] at hv; omega
    · simp only [h1, ↓reduceIte] at hv; omega
  · simp only [ha, hb, ↓reduceDIte] at hv
    apply Fin.ext; omega

private def isSnakeE0U (d m x : ℕ) : Prop :=
  ((x % d) % 2 = 0 ∧ d * m - d ≤ x) ∨ ((x % d) % 2 = 1 ∧ x < d)

private def isSnakeE0D (d m x : ℕ) : Prop := x < d * m - d

private instance (d m x : ℕ) : Decidable (isSnakeE0U d m x) := by
  dsimp [isSnakeE0U]; infer_instance

private instance (d m x : ℕ) : Decidable (isSnakeE0D d m x) := by
  dsimp [isSnakeE0D]; infer_instance

/-- The graph `G_snake` on `Fin (d * m)` representing `Cay(Z/(d*m), {±1, ±d})`. -/
private def snakeAdj (d m : ℕ) (x y : Fin (d * m)) : Prop :=
  y.1 = (x.1 + 1) % (d * m) ∨ x.1 = (y.1 + 1) % (d * m) ∨
  y.1 = (x.1 + d) % (d * m) ∨ x.1 = (y.1 + d) % (d * m)

/-- Every consecutive step of `snakeF0` is a `D 0`-edge! -/
private lemma snakeF0_step {d m : ℕ} (hd : 3 ≤ d) (hd_odd : d % 2 = 1) (hm : 6 ≤ m)
    (i : Fin (d * m)) :
    let x := snakeF0 d m (by omega) i
    let y := snakeF0 d m (by omega) ⟨(i.1 + 1) % (d * m), Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))⟩
    (y.1 = (x.1 + 1) % (d * m) ∧ isSnakeE0U d m x.1) ∨
    (y.1 = (x.1 + d) % (d * m) ∧ isSnakeE0D d m x.1) ∨
    (x.1 = (y.1 + d) % (d * m) ∧ isSnakeE0D d m y.1) := by
  have hm0 : 0 < m := by omega
  have hM_pos : 0 < d * m := Nat.mul_pos (by omega) hm0
  set r := i.1 / m
  set q := i.1 % m
  have hr : r < d := Nat.div_lt_of_lt_mul (mul_comm d m ▸ i.2)
  have hq : q < m := Nat.mod_lt i.1 hm0
  have hi_eq : i.1 = r * m + q := by
    have := Nat.div_add_mod i.1 m; rw [mul_comm] at this; exact this.symm
  have hlast : (m - 1) * d = d * m - d := by
    rw [mul_comm (m - 1) d, Nat.mul_sub_left_distrib, mul_one]
  have hdm_ge : d ≤ d * m := Nat.le_mul_of_pos_right d hm0
  by_cases hqm : q + 1 < m
  · -- same row r, q → q + 1
    have hnext_lt : i.1 + 1 < d * m := by
      have : r * m + m ≤ d * m := by
        have := Nat.mul_le_mul_right m (show r + 1 ≤ d by omega)
        simpa [Nat.succ_mul] using this
      omega
    have hnext : (i.1 + 1) % (d * m) = i.1 + 1 := Nat.mod_eq_of_lt hnext_lt
    have hnr : (i.1 + 1) / m = r := by
      rw [hi_eq, show r * m + q + 1 = m * r + (q + 1) by ring,
        Nat.mul_add_div hm0, Nat.div_eq_of_lt hqm, add_zero]
    have hnq : (i.1 + 1) % m = q + 1 := by
      rw [hi_eq, show r * m + q + 1 = m * r + (q + 1) by ring,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hqm]
    by_cases hre : r % 2 = 0
    · right; left
      change ((if (i.1 + 1) % (d * m) / m % 2 = 0 then (i.1 + 1) % (d * m) % m else m - 1 - (i.1 + 1) % (d * m) % m) * d + (i.1 + 1) % (d * m) / m =
        ((if r % 2 = 0 then q else m - 1 - q) * d + r + d) % (d * m)) ∧
        (if r % 2 = 0 then q else m - 1 - q) * d + r < d * m - d
      simp only [hnext, hnr, hnq, hre, ↓reduceIte]
      have hqd : q * d + r < d * m - d := by
        have : (q + 1) * d ≤ (m - 1) * d := Nat.mul_le_mul_right d (by omega)
        have : q * d + d ≤ d * m - d := by simpa [Nat.succ_mul, hlast] using this
        omega
      constructor
      · rw [Nat.mod_eq_of_lt (by omega : q * d + r + d < d * m)]
        ring
      · exact hqd
    · right; right
      change ((if r % 2 = 0 then q else m - 1 - q) * d + r =
        ((if (i.1 + 1) % (d * m) / m % 2 = 0 then (i.1 + 1) % (d * m) % m else m - 1 - (i.1 + 1) % (d * m) % m) * d + (i.1 + 1) % (d * m) / m + d) % (d * m)) ∧
        (if (i.1 + 1) % (d * m) / m % 2 = 0 then (i.1 + 1) % (d * m) % m else m - 1 - (i.1 + 1) % (d * m) % m) * d + (i.1 + 1) % (d * m) / m < d * m - d
      simp only [hnext, hnr, hnq, hre, ↓reduceIte]
      have h1 : (m - 1 - (q + 1)) * d + d = (m - 1 - q) * d := by
        calc (m - 1 - (q + 1)) * d + d = (m - 1 - (q + 1) + 1) * d := (Nat.succ_mul _ d).symm
          _ = (m - 1 - q) * d := by congr 1; omega
      have h2 : (m - 1 - q) * d + r < d * m := by
        have : (m - 1 - q) * d ≤ (m - 1) * d := Nat.mul_le_mul_right d (by omega)
        omega
      have h3 : (m - 1 - (q + 1)) * d + r < d * m - d := by
        have : (m - 1 - (q + 1)) * d ≤ (m - 2) * d := Nat.mul_le_mul_right d (by omega)
        have : (m - 2) * d + d = d * m - d := by
          calc (m - 2) * d + d = (m - 2 + 1) * d := (Nat.succ_mul _ d).symm
            _ = (m - 1) * d := by congr 1; omega
            _ = d * m - d := hlast
        omega
      constructor
      · rw [Nat.mod_eq_of_lt (by omega : (m - 1 - (q + 1)) * d + r + d < d * m)]
        omega
      · exact h3
  · -- end of row r: q = m - 1
    have hq_eq : q = m - 1 := by omega
    by_cases hrl : r + 1 < d
    · -- transition r → r + 1
      have hnext_eq : i.1 + 1 = (r + 1) * m := by rw [hi_eq, hq_eq]; nlinarith
      have hnext_lt : i.1 + 1 < d * m := by
        rw [hnext_eq]
        exact (Nat.mul_le_mul_right m (show r + 1 ≤ d by omega)).lt_of_ne (by
          intro h; have := Nat.eq_of_mul_eq_mul_right hm0 h; omega)
      have hnext : (i.1 + 1) % (d * m) = (r + 1) * m := by
        rw [Nat.mod_eq_of_lt hnext_lt, hnext_eq]
      have hnr : ((r + 1) * m) / m = r + 1 := Nat.mul_div_left (r + 1) hm0
      have hnq : ((r + 1) * m) % m = 0 := Nat.mul_mod_left (r + 1) m
      left
      change ((if (i.1 + 1) % (d * m) / m % 2 = 0 then (i.1 + 1) % (d * m) % m else m - 1 - (i.1 + 1) % (d * m) % m) * d + (i.1 + 1) % (d * m) / m =
        ((if r % 2 = 0 then q else m - 1 - q) * d + r + 1) % (d * m)) ∧
        isSnakeE0U d m ((if r % 2 = 0 then q else m - 1 - q) * d + r)
      simp only [hnext, hnr, hnq, hq_eq]
      by_cases hre : r % 2 = 0
      · have hr1e : ¬ (r + 1) % 2 = 0 := by omega
        simp only [hre, hr1e, ↓reduceIte, Nat.sub_zero, isSnakeE0U]
        have hx_eq : (m - 1) * d + r = d * m - d + r := by rw [hlast]
        have hx_mod : ((m - 1) * d + r) % d = r := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
        constructor
        · rw [Nat.mod_eq_of_lt (by omega : (m - 1) * d + r + 1 < d * m)]; omega
        · left; exact ⟨by rw [hx_mod]; exact hre, by omega⟩
      · have hr1e : (r + 1) % 2 = 0 := by omega
        simp only [hre, hr1e, ↓reduceIte, Nat.sub_self, zero_mul, zero_add, isSnakeE0U]
        constructor
        · rw [Nat.mod_eq_of_lt (by omega : r + 1 < d * m)]
        · right; exact ⟨by rw [Nat.mod_eq_of_lt hr]; omega, hr⟩
    · -- wrap r = d - 1 (even!) back to 0!
      have hr_eq : r = d - 1 := by omega
      have hre : r % 2 = 0 := by omega
      have hnext_eq : i.1 + 1 = d * m := by rw [hi_eq, hr_eq, hq_eq]; nlinarith
      have hnext : (i.1 + 1) % (d * m) = 0 := by rw [hnext_eq, Nat.mod_self]
      left
      change ((if (i.1 + 1) % (d * m) / m % 2 = 0 then (i.1 + 1) % (d * m) % m else m - 1 - (i.1 + 1) % (d * m) % m) * d + (i.1 + 1) % (d * m) / m =
        ((if r % 2 = 0 then q else m - 1 - q) * d + r + 1) % (d * m)) ∧
        isSnakeE0U d m ((if r % 2 = 0 then q else m - 1 - q) * d + r)
      simp only [hnext, hq_eq, Nat.zero_div, Nat.zero_mod, hre, ↓reduceIte, zero_mul, zero_add, isSnakeE0U]
      have hx_eq : (m - 1) * d + r = d * m - 1 := by rw [hlast, hr_eq]; omega
      have hx_mod : ((m - 1) * d + r) % d = r := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
      constructor
      · rw [hx_eq, show d * m - 1 + 1 = d * m by omega, Nat.mod_self]
      · left; exact ⟨by rw [hx_mod]; exact hre, by omega⟩

/-- Every consecutive step of `snakeF1` is a `D 1`-edge! -/
private lemma snakeF1_step {d m : ℕ} (hd : 3 ≤ d) (hd_odd : d % 2 = 1) (hm : 6 ≤ m)
    (i : Fin (d * m)) :
    let x := snakeF1 d m (by omega) (by omega) i
    let y := snakeF1 d m (by omega) (by omega)
      ⟨(i.1 + 1) % (d * m), Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))⟩
    (y.1 = (x.1 + 1) % (d * m) ∧ ¬ isSnakeE0U d m x.1) ∨
    (y.1 = (x.1 + d) % (d * m) ∧ ¬ isSnakeE0D d m x.1) ∨
    (x.1 = (y.1 + d) % (d * m) ∧ ¬ isSnakeE0D d m y.1) := by
  have hM_ge : 18 ≤ d * m := by nlinarith
  have hdm_ge : d ≤ d * m := Nat.le_mul_of_pos_right d (by omega)
  have hlast : (m - 1) * d = d * m - d := by
    rw [mul_comm (m - 1) d, Nat.mul_sub_left_distrib, mul_one]
  have hmd : (m - 1) * d + d = d * m := by rw [hlast]; omega
  by_cases hi1 : i.1 < 2 * (d - 1)
  · have hi_next_lt : i.1 + 1 < d * m := by
      calc i.1 + 1 ≤ 2 * (d - 1) := by omega
        _ ≤ d * 2 := by omega
        _ < d * m := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have hnext : (i.1 + 1) % (d * m) = i.1 + 1 := Nat.mod_eq_of_lt hi_next_lt
    by_cases hp : i.1 % 2 = 0
    · -- inside pair r: (j_r * d + r) → (j_r * d + r + 1) via +1 edge
      have hnext1 : i.1 + 1 < 2 * (d - 1) := by omega
      have hnr : (i.1 + 1) / 2 = i.1 / 2 := by omega
      have hnp : (i.1 + 1) % 2 = 1 := by omega
      set r := i.1 / 2 with hr_def
      have hr : r < d - 1 := by omega
      left
      simp only [snakeF1, isSnakeE0U, hnext, dite_eq_left hi1, dite_eq_left hnext1, hnr, hnp, hp, ← hr_def]
      by_cases hre : r % 2 = 0
      · simp only [hre, ↓reduceIte, zero_mul, zero_add, add_zero]
        have hrmod : r % d = r := Nat.mod_eq_of_lt (by omega)
        constructor
        · exact (Nat.mod_eq_of_lt (by omega : r + 1 < d * m)).symm
        · rintro (⟨_, hge⟩ | ⟨hodd, _⟩)
          · have : d * 2 ≤ d * m := Nat.mul_le_mul_left d (by omega); omega
          · rw [hrmod] at hodd; omega
      · simp only [hre, ↓reduceIte, add_zero]
        have hx_mod : ((m - 1) * d + r) % d = r := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        constructor
        · exact (Nat.mod_eq_of_lt (by omega : (m - 1) * d + r + 1 < d * m)).symm
        · rintro (⟨hev, _⟩ | ⟨_, hlt⟩)
          · rw [hx_mod] at hev; omega
          · have : d ≤ (m - 1) * d := Nat.le_mul_of_pos_left d (by omega); omega
    · -- between pair r and next!
      have hp1 : i.1 % 2 = 1 := by omega
      set r := i.1 / 2 with hr_def
      have hr : r < d - 1 := by omega
      by_cases hnext1 : i.1 + 1 < 2 * (d - 1)
      · have hnr : (i.1 + 1) / 2 = r + 1 := by omega
        have hnp : (i.1 + 1) % 2 = 0 := by omega
        by_cases hre : r % 2 = 0
        · -- r even (j=0) → r+1 odd (j=m-1): x = r+1, y = (m-1)*d + (r+1) → x = (y + d) % M!
          have hr1e : ¬ (r + 1) % 2 = 0 := by omega
          right; right
          simp only [snakeF1, isSnakeE0D, hnext, dite_eq_left hi1, dite_eq_left hnext1, hnr, hnp, hp1, ← hr_def]
          simp only [hre, hr1e, ↓reduceIte, zero_mul, zero_add, add_zero]
          constructor
          · rw [show (m - 1) * d + (r + 1) + d = d * m + (r + 1) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : r + 1 < d * m)]
          · omega
        · -- r odd (j=m-1) → r+1 even (j=0): x = (m-1)*d + (r+1), y = r+1 → y = (x + d) % M!
          have hr1e : (r + 1) % 2 = 0 := by omega
          right; left
          simp only [snakeF1, isSnakeE0D, hnext, dite_eq_left hi1, dite_eq_left hnext1, hnr, hnp, hp1, ← hr_def]
          simp only [hre, hr1e, ↓reduceIte, zero_mul, zero_add, add_zero]
          constructor
          · rw [show (m - 1) * d + r + 1 + d = d * m + (r + 1) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : r + 1 < d * m)]
          · omega
      · -- last pair: i.1 = 2*(d-1) - 1, r = d - 2 (odd!), x = (m-1)*d + (d-1) = M-1, y = d-1!
        have hr_eq : r = d - 2 := by omega
        have hre : ¬ r % 2 = 0 := by omega
        right; left
        simp only [snakeF1, isSnakeE0D, hnext, dite_eq_left hi1, dite_eq_right hnext1, hp1, ← hr_def, hre, ↓reduceIte]
        have hx_eq : (m - 1) * d + r + 1 = d * m - 1 := by omega
        have hy_eq : i.1 + 1 - (d - 1) = d - 1 := by omega
        constructor
        · rw [hx_eq, hy_eq, show d * m - 1 + d = d * m + (d - 1) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : d - 1 < d * m)]
        · omega
  · -- tail: d - 1 ≤ x ≤ (m - 1) * d
    by_cases hlast_i : i.1 + 1 < d * m
    · have hnext : (i.1 + 1) % (d * m) = i.1 + 1 := Nat.mod_eq_of_lt hlast_i
      have hnext_neg : ¬ i.1 + 1 < 2 * (d - 1) := by omega
      left
      simp only [snakeF1, isSnakeE0U, hnext, dite_eq_right hi1, dite_eq_right hnext_neg]
      have hx_lo : d - 1 ≤ i.1 - (d - 1) := by omega
      have hx_hi : i.1 - (d - 1) < d * m - d := by omega
      constructor
      · rw [Nat.mod_eq_of_lt (by omega : i.1 - (d - 1) + 1 < d * m)]; omega
      · rintro (⟨_, hge⟩ | ⟨hodd, hlt⟩)
        · omega
        · have hx_eq : i.1 - (d - 1) = d - 1 := by omega
          rw [hx_eq, Nat.mod_eq_of_lt (by omega : d - 1 < d)] at hodd
          omega
    · -- wrap: i.1 = d * m - 1, x = (m - 1) * d, y = 0!
      have hi_eq : i.1 = d * m - 1 := by have := i.2; omega
      have hnext : (i.1 + 1) % (d * m) = 0 := by
        rw [hi_eq, show d * m - 1 + 1 = d * m by omega, Nat.mod_self]
      right; left
      simp only [snakeF1, isSnakeE0D, hnext, dite_eq_right hi1, dite_eq_left (by omega : 0 < 2 * (d - 1))]
      simp only [Nat.zero_div, Nat.zero_mod, ↓reduceIte, zero_mul, add_zero]
      have hx_eq : i.1 - (d - 1) = d * m - d := by omega
      constructor
      · rw [hx_eq, show d * m - d + d = d * m by omega, Nat.mod_self]
      · omega

/-- **Eight neighbours, `z` of order 4, `u` generates `⟨y⟩`, and `v = ±d • u` for an odd
divisor `d` of `g` with `3 ≤ d < g`**: the graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_two_tours_ord4_snake [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S) {y z u v : A}
    (hy : y ∈ S) (hz : z ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (two : (AddSubgroup.zmultiples y).index = 2) (out : z ∉ AddSubgroup.zmultiples y)
    (odd : Odd (AddSubgroup.zmultiples z).index) (five : 5 ≤ (AddSubgroup.zmultiples z).index)
    (ord4 : addOrderOf z = 4)
    (hgenu : AddSubgroup.zmultiples u = AddSubgroup.zmultiples y)
    {d : ℕ} (hd3 : 3 ≤ d) (hd_odd : Odd d) (hd_dvd : d ∣ (AddSubgroup.zmultiples z).index)
    (hd_lt : d < (AddSubgroup.zmultiples z).index)
    (hv_eq : v = d • u ∨ v = -(d • u))
    (hS : S = {y, -y, z, -z, u, -u, v, -v}) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  classical
  have := Fintype.ofFinite A
  set E := AddSubgroup.zmultiples y with hE
  set g := (AddSubgroup.zmultiples z).index with hg
  set M := addOrderOf y with hM
  have g2 : g % 2 = 1 := Nat.odd_iff.1 odd
  have d2 : d % 2 = 1 := Nat.odd_iff.1 hd_odd
  have hM_eq : M = 2 * g := by
    have c1 := (AddSubgroup.zmultiples y).index_mul_card
    have c2 := (AddSubgroup.zmultiples z).index_mul_card
    rw [← hE, two, hE, Nat.card_zmultiples, ← hM] at c1
    rw [Nat.card_zmultiples, ← hg, ord4] at c2
    omega
  obtain ⟨k, hk⟩ := hd_dvd
  have hk_odd : k % 2 = 1 := by
    by_contra h
    have : (d * k) % 2 = 0 := by
      have hk2 : 2 ∣ k := by omega
      have : 2 ∣ d * k := dvd_mul_of_dvd_right hk2 d
      omega
    omega
  have hk_ge3 : 3 ≤ k := by
    have : 2 ≤ k := by
      by_contra h; have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> omega
    omega
  set m := 2 * k with hm_def
  have hm_ge6 : 6 ≤ m := by omega
  have hM_dm : M = d * m := by rw [hM_eq, hm_def, hk]; ring
  have hM_pos : 0 < M := by omega
  have hM_ge10 : 10 ≤ M := by omega
  have hu_ord : addOrderOf u = M := by
    have := Nat.card_zmultiples u
    rw [hgenu, hE, Nat.card_zmultiples, ← hM] at this
    exact this.symm
  have hu_dvd : ∀ n : ℤ, n • u = 0 ↔ (M : ℤ) ∣ n := fun n => by
    rw [← hu_ord]; exact addOrderOf_dvd_iff_zsmul_eq_zero.symm
  have hu' : ∀ n₁ n₂ : ℤ, n₁ • u = n₂ • u ↔ (M : ℤ) ∣ n₁ - n₂ := fun n₁ n₂ => by
    rw [← sub_eq_zero, ← sub_smul, hu_dvd]
  have hy_dvd : ∀ n : ℤ, n • y = 0 ↔ (M : ℤ) ∣ n := fun n =>
    addOrderOf_dvd_iff_zsmul_eq_zero.symm
  have hdm_ge : 18 ≤ d * m := by nlinarith
  have hy' : ∀ n₁ n₂ : ℤ, n₁ • y = n₂ • y ↔ (M : ℤ) ∣ n₁ - n₂ := fun n₁ n₂ => by
    rw [← sub_eq_zero, ← sub_smul, hy_dvd]
  have huE : u ∈ E := hgenu ▸ AddSubgroup.mem_zmultiples u
  have hvE : v ∈ E := by
    rcases hv_eq with rfl | rfl
    · exact E.nsmul_mem huE d
    · exact neg_mem (E.nsmul_mem huE d)
  have hnodup : [y, -y, z, -z, u, -u, v, -v].Nodup := by
    apply nodup_of_toFinset_card_eq'
    have heq : [y, -y, z, -z, u, -u, v, -v].toFinset = S := by
      ext x; simp [hS]
    rw [heq, eight]; rfl
  -- Bijection φ : Fin (d * m) ≃ E sending x ↦ x • u
  let φ_fn : Fin (d * m) → E := fun x => ⟨(x.1 : ℤ) • u, E.zsmul_mem huE _⟩
  have hφ_inj : Function.Injective φ_fn := by
    intro a b h
    have hdvd := (hu' a.1 b.1).1 (congrArg Subtype.val h)
    have h0 := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 ⟨by have := a.2; have := b.2; omega,
      by have := a.2; have := b.2; omega⟩)
    exact Fin.ext (by omega)
  have hcard_eq : Fintype.card (Fin (d * m)) = Fintype.card E := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hE, Nat.card_zmultiples, ← hM, hM_dm]
  let φ : Fin (d * m) ≃ E := Equiv.ofBijective φ_fn ((Fintype.bijective_iff_injective_and_card φ_fn).2 ⟨hφ_inj, hcard_eq⟩)
  -- Bijections e0, e1 : Fin (d * m) ≃ E for the two snake Hamilton cycles
  let e0 : Fin (d * m) ≃ E :=
    (Equiv.ofBijective (snakeF0 d m (by omega))
      ((Fintype.bijective_iff_injective_and_card _).2 ⟨snakeF0_inj (by omega) (by omega), rfl⟩)).trans φ
  let e1 : Fin (d * m) ≃ E :=
    (Equiv.ofBijective (snakeF1 d m (by omega) (by omega))
      ((Fintype.bijective_iff_injective_and_card _).2 ⟨snakeF1_inj (by omega) d2 (by omega), rfl⟩)).trans φ
  -- Define D 0 (complement snake, containing (0, -v)) and D 1 (main snake, containing (g•y, g•y+v))
  let D0 : SimpleGraph E := (SimpleGraph.cycleGraph (d * m)).map e1.toEmbedding
  let D1 : SimpleGraph E := (SimpleGraph.cycleGraph (d * m)).map e0.toEmbedding
  let D : Fin 2 → SimpleGraph E := fun r => if r = 0 then D0 else D1
  -- Key property: D1 embeds into E0 edges, D0 embeds into E1 edges!
  let isU0 : Fin (d * m) → Fin (d * m) → Prop := fun x y =>
    (y.1 = (x.1 + 1) % (d * m) ∧ isSnakeE0U d m x.1) ∨
    (y.1 = (x.1 + d) % (d * m) ∧ isSnakeE0D d m x.1)
  let isU1 : Fin (d * m) → Fin (d * m) → Prop := fun x y =>
    (y.1 = (x.1 + 1) % (d * m) ∧ ¬ isSnakeE0U d m x.1) ∨
    (y.1 = (x.1 + d) % (d * m) ∧ ¬ isSnakeE0D d m x.1)
  have hD1_sub : ∀ x y : Fin (d * m), D1.Adj (φ x) (φ y) → isU0 x y ∨ isU0 y x := by
    intro x y h
    rw [show D1 = (SimpleGraph.cycleGraph (d * m)).map e0.toEmbedding from rfl,
      SimpleGraph.map_adj] at h
    obtain ⟨i, j, hij, hi, hj⟩ := h
    rw [cycleGraph_adj_nat (by omega)] at hij
    have hstep : ∀ a b : Fin (d * m), b.1 = (a.1 + 1) % (d * m) →
        isU0 (snakeF0 d m (by omega) a) (snakeF0 d m (by omega) b) ∨
        isU0 (snakeF0 d m (by omega) b) (snakeF0 d m (by omega) a) := by
      intro a b hab
      have hb : b = ⟨(a.1 + 1) % (d * m), Nat.mod_lt _ (by omega)⟩ := Fin.ext hab
      rw [hb]
      rcases snakeF0_step hd3 d2 hm_ge6 a with h1 | h1 | h1
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (Or.inr h1)
    have hfx : snakeF0 d m (by omega) i = x := φ.injective hi
    have hfy : snakeF0 d m (by omega) j = y := φ.injective hj
    rcases hij with hij | hij
    · have := hstep i j hij; rwa [hfx, hfy] at this
    · have := hstep j i hij; rwa [hfx, hfy, or_comm] at this
  have hD0_sub : ∀ x y : Fin (d * m), D0.Adj (φ x) (φ y) → isU1 x y ∨ isU1 y x := by
    intro x y h
    rw [show D0 = (SimpleGraph.cycleGraph (d * m)).map e1.toEmbedding from rfl,
      SimpleGraph.map_adj] at h
    obtain ⟨i, j, hij, hi, hj⟩ := h
    rw [cycleGraph_adj_nat (by omega)] at hij
    have hstep : ∀ a b : Fin (d * m), b.1 = (a.1 + 1) % (d * m) →
        isU1 (snakeF1 d m (by omega) (by omega) a) (snakeF1 d m (by omega) (by omega) b) ∨
        isU1 (snakeF1 d m (by omega) (by omega) b) (snakeF1 d m (by omega) (by omega) a) := by
      intro a b hab
      have hb : b = ⟨(a.1 + 1) % (d * m), Nat.mod_lt _ (by omega)⟩ := Fin.ext hab
      rw [hb]
      rcases snakeF1_step hd3 d2 hm_ge6 a with h1 | h1 | h1
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (Or.inr h1)
    have hfx : snakeF1 d m (by omega) (by omega) i = x := φ.injective hi
    have hfy : snakeF1 d m (by omega) (by omega) j = y := φ.injective hj
    rcases hij with hij | hij
    · have := hstep i j hij; rwa [hfx, hfy] at this
    · have := hstep j i hij; rwa [hfx, hfy, or_comm] at this
  -- Disjointness of D 0 and D 1
  have hne_1d : ∀ x y : Fin (d * m), y.1 = (x.1 + 1) % (d * m) → y.1 = (x.1 + d) % (d * m) → False := by
    intro x y h1 h2
    have h3 : (x.1 + 1) % (d * m) = (x.1 + d) % (d * m) := h1.symm.trans h2
    have hx := x.2
    by_cases hlt1 : x.1 + 1 < d * m <;> by_cases hltd : x.1 + d < d * m
    · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hltd] at h3; omega
    · rw [Nat.mod_eq_of_lt hlt1, show x.1 + d = d * m + (x.1 + d - d * m) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h3; omega
    · omega
    · rw [show x.1 + 1 = d * m by omega, Nat.mod_self,
        show x.1 + d = d * m + (d - 1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : d - 1 < d * m)] at h3; omega
  have hne_1neg1 : ∀ x y : Fin (d * m), y.1 = (x.1 + 1) % (d * m) → x.1 = (y.1 + 1) % (d * m) → False := by
    intro x y h1 h2
    have hx := x.2; have hy := y.2
    by_cases h1l : x.1 + 1 < d * m <;> by_cases h2l : y.1 + 1 < d * m
    · rw [Nat.mod_eq_of_lt h1l] at h1; rw [Nat.mod_eq_of_lt h2l] at h2; omega
    · rw [Nat.mod_eq_of_lt h1l] at h1
      rw [show y.1 + 1 = d * m by omega, Nat.mod_self] at h2; omega
    · rw [show x.1 + 1 = d * m by omega, Nat.mod_self] at h1
      rw [Nat.mod_eq_of_lt h2l] at h2; omega
    · rw [show x.1 + 1 = d * m by omega, Nat.mod_self] at h1
      rw [show y.1 + 1 = d * m by omega, Nat.mod_self] at h2; omega
  have hne_dnegd : ∀ x y : Fin (d * m), y.1 = (x.1 + d) % (d * m) → x.1 = (y.1 + d) % (d * m) → False := by
    intro x y h1 h2
    have hx := x.2; have hy := y.2
    by_cases h1l : x.1 + d < d * m <;> by_cases h2l : y.1 + d < d * m
    · rw [Nat.mod_eq_of_lt h1l] at h1; rw [Nat.mod_eq_of_lt h2l] at h2; omega
    · rw [Nat.mod_eq_of_lt h1l] at h1
      rw [show y.1 + d = d * m + (y.1 + d - d * m) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)] at h2; omega
    · rw [show x.1 + d = d * m + (x.1 + d - d * m) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)] at h1
      rw [Nat.mod_eq_of_lt h2l] at h2; omega
    · rw [show x.1 + d = d * m + (x.1 + d - d * m) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)] at h1
      rw [show y.1 + d = d * m + (y.1 + d - d * m) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)] at h2; omega
  have hne_1negd : ∀ x y : Fin (d * m), y.1 = (x.1 + 1) % (d * m) → x.1 = (y.1 + d) % (d * m) → False := by
    intro x y h1 h2
    have hx := x.2; have hy := y.2
    by_cases h1l : x.1 + 1 < d * m <;> by_cases h2l : y.1 + d < d * m
    · rw [Nat.mod_eq_of_lt h1l] at h1; rw [Nat.mod_eq_of_lt h2l] at h2; omega
    · rw [Nat.mod_eq_of_lt h1l] at h1
      rw [show y.1 + d = d * m + (y.1 + d - d * m) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)] at h2; omega
    · rw [show x.1 + 1 = d * m by omega, Nat.mod_self] at h1
      rw [Nat.mod_eq_of_lt h2l] at h2; omega
    · rw [show x.1 + 1 = d * m by omega, Nat.mod_self] at h1
      rw [show y.1 + d = d * m + (y.1 + d - d * m) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)] at h2; omega
  have disD : Disjoint (D 0) (D 1) := by
    rw [disjoint_iff_inf_le]
    intro a b ⟨h0, h1⟩
    change D0.Adj a b at h0; change D1.Adj a b at h1
    obtain ⟨x, rfl⟩ := φ.surjective a
    obtain ⟨y, rfl⟩ := φ.surjective b
    have hs0 := hD0_sub x y h0
    have hs1 := hD1_sub x y h1
    rcases hs0 with (⟨h0a, h0b⟩ | ⟨h0a, h0b⟩) | (⟨h0a, h0b⟩ | ⟨h0a, h0b⟩) <;>
      rcases hs1 with (⟨h1a, h1b⟩ | ⟨h1a, h1b⟩) | (⟨h1a, h1b⟩ | ⟨h1a, h1b⟩)
    · exact h0b h1b
    · exact hne_1d x y h0a h1a
    · exact hne_1neg1 x y h0a h1a
    · exact hne_1negd x y h0a h1a
    · exact hne_1d x y h1a h0a
    · exact h0b h1b
    · exact hne_1negd y x h1a h0a
    · exact hne_dnegd x y h0a h1a
    · exact hne_1neg1 x y h1a h0a
    · exact hne_1negd y x h0a h1a
    · exact h0b h1b
    · exact hne_1d y x h0a h1a
    · exact hne_1negd x y h1a h0a
    · exact hne_dnegd y x h0a h1a
    · exact hne_1d y x h1a h0a
    · exact h0b h1b
  -- Degree 2 and connectivity from cycleGraph
  have deg_map : ∀ (e : Fin (d * m) ≃ E) (w : E),
      (((SimpleGraph.cycleGraph (d * m)).map e.toEmbedding).neighborSet w).encard = 2 := by
    intro e w
    have hset : ((SimpleGraph.cycleGraph (d * m)).map e.toEmbedding).neighborSet w =
        e '' (SimpleGraph.cycleGraph (d * m)).neighborSet (e.symm w) := by
      ext v
      simp only [SimpleGraph.mem_neighborSet, Set.mem_image, SimpleGraph.map_adj]
      constructor
      · rintro ⟨a, b, hab, rfl, rfl⟩
        exact ⟨b, by simpa using hab, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨e.symm w, b, hb, by simp, rfl⟩
    rw [hset, Function.Injective.encard_image e.injective]
    exact cycleGraph_deg_two (by omega) _
  have conn_map : ∀ (e : Fin (d * m) ≃ E),
      ((SimpleGraph.cycleGraph (d * m)).map e.toEmbedding).Connected := by
    intro e
    have : Nonempty E := ⟨e ⟨0, by omega⟩⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨p⟩ := (cycleGraph_connected (by omega : 3 ≤ d * m)).preconnected (e.symm a) (e.symm b)
    have hp : ((SimpleGraph.cycleGraph (d * m)).map e.toEmbedding).Reachable
        (e (e.symm a)) (e (e.symm b)) := by
      refine ⟨p.map ({ toFun := e, map_rel' := fun {x y} hxy =>
        (SimpleGraph.map_adj _ _ _ _).2 ⟨x, y, hxy, rfl, rfl⟩ } :
        SimpleGraph.cycleGraph (d * m) →g _)⟩
    simpa using hp
  have degD : ∀ r w, ((D r).neighborSet w).encard = 2 := fun r w => by
    fin_cases r <;> [exact deg_map e1 w; exact deg_map e0 w]
  have connD : ∀ r, (D r).Connected := fun r => by
    fin_cases r <;> [exact conn_map e1; exact conn_map e0]
  -- Exact edge characterization of D 0 ⊔ D 1 = Cay(E, {±u, ±v})
  set F := S \ {y, -y, z, -z} with hF
  have memF : ∀ {x}, x ∈ F ↔ x ∈ S ∧ x ≠ y ∧ x ≠ -y ∧ x ≠ z ∧ x ≠ -z := fun {x} => by simp [hF]
  have hF_eq : ∀ x, x ∈ F ↔ x = u ∨ x = -u ∨ x = v ∨ x = -v := by
    intro x
    have hnd := hnodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rw [memF, hS]; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      rcases h1 with h | h | h | h | h | h | h | h
      · exact (h2 h).elim
      · exact (h3 h).elim
      · exact (h4 h).elim
      · exact (h5 h).elim
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨by simp, Ne.symm hnd.1.2.2.2.1, Ne.symm hnd.2.1.2.2.1,
          Ne.symm hnd.2.2.1.2.1, Ne.symm hnd.2.2.2.1.1⟩
      · exact ⟨by simp, Ne.symm hnd.1.2.2.2.2.1, Ne.symm hnd.2.1.2.2.2.1,
          Ne.symm hnd.2.2.1.2.2.1, Ne.symm hnd.2.2.2.1.2.1⟩
      · exact ⟨by simp, Ne.symm hnd.1.2.2.2.2.2.1, Ne.symm hnd.2.1.2.2.2.2.1,
          Ne.symm hnd.2.2.1.2.2.2.1, Ne.symm hnd.2.2.2.1.2.2.1⟩
      · exact ⟨by simp, Ne.symm hnd.1.2.2.2.2.2.2, Ne.symm hnd.2.1.2.2.2.2.2,
          Ne.symm hnd.2.2.1.2.2.2.2, Ne.symm hnd.2.2.2.1.2.2.2⟩
  have hF_ud : ∀ x, x ∈ F ↔ x = u ∨ x = -u ∨ x = d • u ∨ x = -(d • u) := fun x => by
    rw [hF_eq]
    rcases hv_eq with h | h <;> simp [h, or_comm, or_left_comm]
  have hφ_add : ∀ x : Fin (d * m), ∀ s : ℕ,
      (φ ⟨(x.1 + s) % (d * m), Nat.mod_lt _ (by omega)⟩ : A) = (φ x : A) + s • u := by
    intro x s
    rw [← natCast_zsmul]
    change (((x.1 + s) % (d * m) : ℕ) : ℤ) • u = (x.1 : ℤ) • u + (s : ℤ) • u
    rw [← add_smul]
    refine (hu' _ _).2 ?_
    refine ⟨-(((x.1 + s) / (d * m) : ℕ) : ℤ), ?_⟩
    have hdiv : ((d * m : ℕ) : ℤ) * (((x.1 + s) / (d * m) : ℕ) : ℤ) +
        (((x.1 + s) % (d * m) : ℕ) : ℤ) = (x.1 : ℤ) + (s : ℤ) := by
      exact_mod_cast Nat.div_add_mod (x.1 + s) (d * m)
    have hM_eq' : (M : ℤ) = ((d * m : ℕ) : ℤ) := by exact_mod_cast hM_dm
    rw [hM_eq']; linarith
  have hsup_sub : ∀ a b : E, (∃ r, (D r).Adj a b) → (a : A) - b ∈ F ∨ (b : A) - a ∈ F := by
    intro a b ⟨r, hr⟩
    obtain ⟨x, rfl⟩ := φ.surjective a
    obtain ⟨y, rfl⟩ := φ.surjective b
    have hstep : isU0 x y ∨ isU0 y x ∨ isU1 x y ∨ isU1 y x := by
      fin_cases r
      · rcases hD0_sub x y hr with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · rcases hD1_sub x y hr with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    have hfwd : ∀ p q : Fin (d * m),
        (q.1 = (p.1 + 1) % (d * m) ∨ q.1 = (p.1 + d) % (d * m)) →
        (φ p : A) - φ q ∈ F ∨ (φ q : A) - φ p ∈ F := by
      intro p q hpq
      right; rw [hF_ud]
      rcases hpq with h | h
      · have hq : q = ⟨(p.1 + 1) % (d * m), Nat.mod_lt _ (by omega)⟩ := Fin.ext h
        rw [hq, hφ_add p 1, add_sub_cancel_left, one_smul]; exact Or.inl rfl
      · have hq : q = ⟨(p.1 + d) % (d * m), Nat.mod_lt _ (by omega)⟩ := Fin.ext h
        rw [hq, hφ_add p d, add_sub_cancel_left]; exact Or.inr (Or.inr (Or.inl rfl))
    rcases hstep with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
    · exact hfwd x y (Or.inl h)
    · exact hfwd x y (Or.inr h)
    · exact (hfwd y x (Or.inl h)).symm
    · exact (hfwd y x (Or.inr h)).symm
    · exact hfwd x y (Or.inl h)
    · exact hfwd x y (Or.inr h)
    · exact (hfwd y x (Or.inl h)).symm
    · exact (hfwd y x (Or.inr h)).symm
  -- Since D 0 and D 1 are disjoint 2-regular subgraphs of Cay(E, {±u, ±v}) (which is 4-regular),
  -- they partition its edges!
  have hdis_pair : ∀ a b : E, ¬ ((D 0).Adj a b ∧ (D 1).Adj a b) := fun a b ⟨h0, h1⟩ => by
    have : (D 0 ⊓ D 1).Adj a b := ⟨h0, h1⟩; rw [disD.eq_bot] at this; exact this
  have hsup_eq : ∀ a b : E, (∃ r, (D r).Adj a b) ↔ (a : A) - b ∈ F ∨ (b : A) - a ∈ F := by
    intro a b
    refine ⟨hsup_sub a b, fun hab => ?_⟩
    -- Count degree of D 0 ⊔ D 1 at a: it is 4, and its neighborSet ⊆ Cay(E, F).neighborSet a (size 4)!
    set S_nb : Finset E :=
      ({⟨(a : A) + u, E.add_mem a.2 huE⟩,
        ⟨(a : A) - u, E.sub_mem a.2 huE⟩,
        ⟨(a : A) + d • u, E.add_mem a.2 (E.nsmul_mem huE d)⟩,
        ⟨(a : A) - d • u, E.sub_mem a.2 (E.nsmul_mem huE d)⟩} : Finset E)
    have hnb_sub : (D 0 ⊔ D 1).neighborSet a ⊆ (S_nb : Set E) := by
      intro w hw
      have hsub := hsup_sub a w (by
        rcases hw with h0 | h1
        · exact ⟨0, h0⟩
        · exact ⟨1, h1⟩)
      have hmem : (w : A) - a ∈ F := by
        rcases hsub with h | h
        · have hw' := (hF_ud ((a : A) - w)).1 h
          rw [hF_ud]
          have : (w : A) - a = -((a : A) - w) := by abel
          rw [this]
          rcases hw' with h' | h' | h' | h' <;> simp [h']
        · exact h
      simp only [Finset.mem_coe, S_nb, Finset.mem_insert, Finset.mem_singleton]
      rcases (hF_ud _).1 hmem with h | h | h | h
      · left; exact Subtype.ext (by change (w : A) = a + u; rw [← h]; abel)
      · right; left; exact Subtype.ext (by change (w : A) = a - u; rw [sub_eq_add_neg, ← h]; abel)
      · right; right; left; exact Subtype.ext (by change (w : A) = a + d • u; rw [← h]; abel)
      · right; right; right; exact Subtype.ext (by change (w : A) = a - d • u; rw [sub_eq_add_neg, ← h]; abel)
    have hS_le : S_nb.card ≤ 4 := by
      calc S_nb.card ≤ ({⟨(a : A) - u, _⟩, ⟨(a : A) + d • u, _⟩, ⟨(a : A) - d • u, _⟩} : Finset E).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ ({⟨(a : A) + d • u, _⟩, ⟨(a : A) - d • u, _⟩} : Finset E).card + 1 + 1 := by
            gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({⟨(a : A) - d • u, _⟩} : Finset E).card + 1 + 1 + 1 := by
            gcongr; exact Finset.card_insert_le _ _
        _ = 4 := by simp
    have hdis_nb : Disjoint ((D 0).neighborSet a) ((D 1).neighborSet a) := by
      rw [Set.disjoint_left]; intro w hw0 hw1; exact hdis_pair a w ⟨hw0, hw1⟩
    have hunion_card : ((D 0 ⊔ D 1).neighborSet a).encard = 4 := by
      have hu_eq : (D 0 ⊔ D 1).neighborSet a = (D 0).neighborSet a ∪ (D 1).neighborSet a := by
        ext w; simp [SimpleGraph.mem_neighborSet]
      rw [hu_eq, Set.encard_union_eq hdis_nb, degD 0 a, degD 1 a]; norm_num
    have hEq_set : (D 0 ⊔ D 1).neighborSet a = (S_nb : Set E) := by
      have hsub' : ((D 0 ⊔ D 1).neighborSet a) ⊆ (S_nb : Set E) := hnb_sub
      have hf : ((D 0 ⊔ D 1).neighborSet a).Finite := S_nb.finite_toSet.subset hsub'
      rw [← hf.coe_toFinset] at hsub' hunion_card ⊢
      congr 1
      apply Finset.eq_of_subset_of_card_le (Finset.coe_subset.1 hsub')
      rw [Set.encard_coe_eq_coe_finsetCard] at hunion_card
      have hc : hf.toFinset.card = 4 := by exact_mod_cast hunion_card
      omega
    have hb_in : b ∈ S_nb := by
      simp only [S_nb, Finset.mem_insert, Finset.mem_singleton]
      have hmem : (b : A) - a ∈ F := by
        rcases hab with h | h
        · have hw' := (hF_ud ((a : A) - b)).1 h
          rw [hF_ud]
          have : (b : A) - a = -((a : A) - b) := by abel
          rw [this]
          rcases hw' with h' | h' | h' | h' <;> simp [h']
        · exact h
      rcases (hF_ud _).1 hmem with h | h | h | h
      · left; exact Subtype.ext (by change (b : A) = a + u; rw [← h]; abel)
      · right; left; exact Subtype.ext (by change (b : A) = a - u; rw [sub_eq_add_neg, ← h]; abel)
      · right; right; left; exact Subtype.ext (by change (b : A) = a + d • u; rw [← h]; abel)
      · right; right; right; exact Subtype.ext (by change (b : A) = a - d • u; rw [sub_eq_add_neg, ← h]; abel)
    have hb_nb : b ∈ (D 0 ⊔ D 1).neighborSet a := by rw [hEq_set]; exact hb_in
    rcases hb_nb with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  have zeroF : 0 ∉ F := fun h => zero (memF.1 h).1
  have inE_F : ∀ x ∈ F, x ∈ E := fun x hx => by
    rcases (hF_eq x).1 hx with rfl | rfl | rfl | rfl
    exacts [huE, neg_mem huE, hvE, neg_mem hvE]
  have stepD : ∀ r w₁ w₂, (D r).Adj w₁ w₂ → (w₂ : A) - w₁ ≠ y := fun r w₁ w₂ h h' => by
    rcases (hsup_eq w₁ w₂).1 ⟨r, h⟩ with h1 | h1
    · exact (memF.1 h1).2.2.1 (by rw [← neg_sub, h'])
    · exact (memF.1 h1).2.1 h'
  have hG_iff : ∀ w₁ w₂ : A, (circulantGraph (S : Set A)).Adj w₁ w₂ ↔
      (∃ r, (TwoTourStep.double z (D r)).Adj w₁ w₂) ∨
        (circulantGraph {y}).Adj w₁ w₂ ∨ (circulantGraph {z}).Adj w₁ w₂ := by
    intro w₁ w₂
    have y0 : y ≠ 0 := fun h => zero (h ▸ hy)
    have z0 : z ≠ 0 := fun h => zero (h ▸ hz)
    have memS : ∀ x, x ∈ S ↔ x = y ∨ x = -y ∨ x = z ∨ x = -z ∨ x ∈ F := fun x => by
      rw [memF]
      constructor
      · intro hx
        by_cases h1 : x = y
        · exact Or.inl h1
        by_cases h2 : x = -y
        · exact Or.inr (Or.inl h2)
        by_cases h3 : x = z
        · exact Or.inr (Or.inr (Or.inl h3))
        by_cases h4 : x = -z
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, h1, h2, h3, h4⟩)))
      · rintro (rfl | rfl | rfl | rfl | h)
        exacts [hy, neg _ hy, hz, neg _ hz, h.1]
    have cov : ∀ a, a ∈ E ∨ a - z ∈ E := fun a => by
      by_cases h : a ∈ E
      · exact Or.inl h
      · refine Or.inr ?_
        rw [sub_eq_add_neg, AddSubgroup.add_mem_iff_of_index_two two, neg_mem_iff]
        tauto
    have dbl : (∃ r, (TwoTourStep.double z (D r)).Adj w₁ w₂) ↔ w₁ - w₂ ∈ F ∨ w₂ - w₁ ∈ F := by
      constructor
      · rintro ⟨r, a, b, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact (hsup_eq a b).1 ⟨r, h⟩
        · simpa using (hsup_eq a b).1 ⟨r, h⟩
      · intro h
        have hdE : w₂ - w₁ ∈ E := by
          rcases h with h | h
          · rw [← neg_sub]; exact neg_mem (inE_F _ h)
          · exact inE_F _ h
        rcases cov w₁ with hw1 | hw1
        · have hw2 : w₂ ∈ E := by simpa using add_mem hdE hw1
          obtain ⟨r, hr⟩ := (hsup_eq ⟨w₁, hw1⟩ ⟨w₂, hw2⟩).2 h
          exact ⟨r, _, _, hr, Or.inl ⟨rfl, rfl⟩⟩
        · have hw2 : w₂ - z ∈ E := by
            rw [show w₂ - z = w₂ - w₁ + (w₁ - z) by abel]; exact add_mem hdE hw1
          obtain ⟨r, hr⟩ := (hsup_eq ⟨w₁ - z, hw1⟩ ⟨w₂ - z, hw2⟩).2 (by simpa using h)
          exact ⟨r, _, _, hr, Or.inr ⟨(sub_add_cancel _ _).symm, (sub_add_cancel _ _).symm⟩⟩
    rw [dbl, LiftedTours.step_adj y0, LiftedTours.step_adj z0, ColourSwitch.circulantGraph_adj'
      (by simpa using zero), Finset.mem_coe, Finset.mem_coe, memS, memS]
    have e1 : ∀ x : A, w₂ - w₁ = x ↔ w₂ = w₁ + x := fun x => by rw [sub_eq_iff_eq_add']
    have e2 : ∀ x : A, w₂ - w₁ = -x ↔ w₂ = w₁ - x := fun x => by rw [e1, sub_eq_add_neg]
    have e3 : ∀ x : A, w₁ - w₂ = x ↔ w₂ = w₁ - x := fun x => by
      rw [← e2, ← neg_sub w₂ w₁, neg_eq_iff_eq_neg]
    have e4 : ∀ x : A, w₁ - w₂ = -x ↔ w₂ = w₁ + x := fun x => by rw [e3, sub_neg_eq_add]
    rw [e1 y, e2 y, e1 z, e2 z, e3 y, e4 y, e3 z, e4 z]
    generalize (w₂ = w₁ + y) = P₁, (w₂ = w₁ - y) = P₂, (w₂ = w₁ + z) = P₃, (w₂ = w₁ - z) = P₄,
      (w₁ - w₂ ∈ F) = P₅, (w₂ - w₁ ∈ F) = P₆
    clear * -
    tauto
  -- Now exhibit the explicit pair of edges:
  --   (0, -(d • u)) in D 0 (since x = M - d is in D 0's wrap-around +d edges!)
  --   (g • y, g • y + d • u) in D 1 (since g < M - d is in D 1's +d edges!)
  have hg_u_eq : (g : ℤ) • u = (g : ℤ) • y := by
    obtain ⟨nu, hnu⟩ := huE
    dsimp only at hnu
    have hnu_odd : nu % 2 = 1 := by
      by_contra h
      have h2u : (2 : ℤ) ∣ nu := by omega
      obtain ⟨t, ht⟩ := h2u
      have : (g : ℤ) • u = 0 := by
        rw [← hnu, smul_smul, ht, show (g : ℤ) * (2 * t) = t * (M : ℤ) by
          rw [hM_eq]; push_cast; ring, mul_smul,
          (hy_dvd M).2 (dvd_refl _), smul_zero]
      have := Int.le_of_dvd (by omega) ((hu_dvd g).1 this)
      omega
    rw [← hnu, smul_smul]
    set t := nu / 2
    have hnu_even : nu = 2 * t + 1 := by omega
    apply (hy' ((g : ℤ) * nu) (g : ℤ)).2
    refine ⟨t, ?_⟩
    rw [hnu_even, hM_eq]; push_cast; ring
  -- Express d • u as nd • y with 0 < nd < g
  have hd_u_E : d • u ∈ E := E.nsmul_mem huE d
  obtain ⟨nd0, hnd0⟩ := hd_u_E
  dsimp only at hnd0
  set nd1 : ℤ := nd0 % M
  have hnd1_lo : 0 < nd1 := by
    have hnn : 0 ≤ nd1 := Int.emod_nonneg nd0 (by omega)
    by_contra h
    have : nd1 = 0 := by omega
    have h0 : d • u = 0 := by
      rw [← hnd0]; exact (hy' nd0 0).2 (by
        have := Int.emod_add_mul_ediv nd0 M; refine ⟨nd0 / M, by omega⟩) |> fun t => by simpa using t
    have := Int.le_of_dvd (by omega) ((hu_dvd d).1 (by rwa [← natCast_zsmul] at h0))
    omega
  have hnd1_hi : nd1 < M := Int.emod_lt_of_pos nd0 (by omega)
  have hnd1_smul : nd1 • y = d • u := by
    rw [← hnd0]; exact (hy' _ _).2 ⟨-(nd0 / M), by have := Int.emod_add_mul_ediv nd0 M; linarith⟩
  have hnd1_odd : nd1 % 2 = 1 := by
    obtain ⟨nu, hnu⟩ := huE
    dsimp only at hnu
    have hnu_odd : nu % 2 = 1 := by
      by_contra h
      have h2u : (2 : ℤ) ∣ nu := by omega
      obtain ⟨t, ht⟩ := h2u
      have : (g : ℤ) • u = 0 := by
        rw [← hnu, smul_smul, ht, show (g : ℤ) * (2 * t) = t * (M : ℤ) by
          rw [hM_eq]; push_cast; ring, mul_smul,
          (hy_dvd M).2 (dvd_refl _), smul_zero]
      have := Int.le_of_dvd (by omega) ((hu_dvd g).1 this)
      omega
    obtain ⟨q, hq⟩ := (hy' nd1 ((d : ℤ) * nu)).1 (by
      rw [hnd1_smul, ← hnu, mul_smul, natCast_zsmul])
    have : nd1 - (d : ℤ) * nu = 2 * ((g : ℤ) * q) := by rw [hq, hM_eq]; push_cast; ring
    have hdnu_odd : ((d : ℤ) * nu) % 2 = 1 := by
      rw [Int.mul_emod, show (d : ℤ) % 2 = 1 by omega, hnu_odd]; norm_num
    omega
  have hnd1_neg : nd1 ≠ g := by
    intro h
    have : (g : ℤ) • u = (d : ℤ) • u := by
      rw [hg_u_eq, ← h, hnd1_smul, natCast_zsmul]
    have hgd := (hu' g d).1 this
    have := Int.eq_zero_of_abs_lt_dvd hgd (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  set w : A := if nd1 < g then d • u else -(d • u)
  set nw : ℤ := if nd1 < g then nd1 else (M : ℤ) - nd1
  have hnw_lo : 0 < nw := by dsimp [nw]; split_ifs <;> omega
  have hnw_hi : nw < g := by dsimp [nw]; split_ifs <;> omega
  have hnw_odd : nw % 2 = 1 := by dsimp [nw]; split_ifs <;> omega
  have hw_smul : nw • y = w := by
    dsimp [w, nw]; split_ifs
    · exact hnd1_smul
    · rw [sub_smul, (hy_dvd M).2 (dvd_refl _), zero_sub, hnd1_smul]
  have hw_pm : w = d • u ∨ w = -(d • u) := by dsimp [w]; split_ifs <;> [left; right] <;> rfl
  -- Edge (φ (M - d), φ 0) is in D 0 (from snakeF1 wrap-around)!
  have hD0_wrap : D0.Adj (φ ⟨d * m - d, by omega⟩) (φ ⟨0, by omega⟩) := by
    have ha : snakeF1 d m (by omega) (by omega) ⟨d * m - 1, by omega⟩ = ⟨d * m - d, by omega⟩ := by
      have hnot : ¬ d * m - 1 < 2 * (d - 1) := by
        have : d * 2 < d * m := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      apply Fin.ext; dsimp [snakeF1]; rw [dite_eq_right hnot]
      change d * m - 1 - (d - 1) = d * m - d; omega
    have hb : snakeF1 d m (by omega) (by omega) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      apply Fin.ext; dsimp [snakeF1]; rw [dite_eq_left (by omega)]; simp
    change ((SimpleGraph.cycleGraph (d * m)).map e1.toEmbedding).Adj (φ ⟨d * m - d, _⟩) (φ ⟨0, _⟩)
    rw [SimpleGraph.map_adj]
    refine ⟨⟨d * m - 1, by omega⟩, ⟨0, by omega⟩, ?_, congrArg φ ha, congrArg φ hb⟩
    rw [cycleGraph_adj_nat (by omega)]; left
    show 0 = (d * m - 1 + 1) % (d * m)
    rw [show d * m - 1 + 1 = d * m by omega, Nat.mod_self]
  -- Edge (φ g, φ (g + d)) is in D 1 (from snakeF0)!
  have hD1_mid : D1.Adj (φ ⟨g, by omega⟩) (φ ⟨g + d, by omega⟩) := by
    have hq_lt : k < m := by omega
    have hq1_lt : k + 1 < m := by omega
    have hk_lt : k < d * m := by nlinarith
    have hk1_lt : k + 1 < d * m := by nlinarith
    have ha : snakeF0 d m (by omega) ⟨k, hk_lt⟩ = ⟨g, by omega⟩ := by
      apply Fin.ext; dsimp [snakeF0]
      rw [Nat.div_eq_of_lt hq_lt, Nat.mod_eq_of_lt hq_lt]
      simp only [Nat.zero_mod, ↓reduceIte, add_zero, hk, mul_comm]
    have hb : snakeF0 d m (by omega) ⟨k + 1, hk1_lt⟩ = ⟨g + d, by omega⟩ := by
      apply Fin.ext; dsimp [snakeF0]
      rw [Nat.div_eq_of_lt hq1_lt, Nat.mod_eq_of_lt hq1_lt]
      simp only [Nat.zero_mod, ↓reduceIte, add_zero, hk]
      ring
    change ((SimpleGraph.cycleGraph (d * m)).map e0.toEmbedding).Adj (φ ⟨g, _⟩) (φ ⟨g + d, _⟩)
    rw [SimpleGraph.map_adj]
    refine ⟨⟨k, hk_lt⟩, ⟨k + 1, hk1_lt⟩, ?_, congrArg φ ha, congrArg φ hb⟩
    rw [cycleGraph_adj_nat (by omega)]; left
    show k + 1 = (k + 1) % (d * m)
    exact (Nat.mod_eq_of_lt hk1_lt).symm
  -- Translate those two edges to E-elements!
  have hφ_negd : (φ ⟨d * m - d, by omega⟩ : A) = -(d • u) := by
    rw [← natCast_zsmul]
    change ((d * m - d : ℕ) : ℤ) • u = -((d : ℤ) • u)
    rw [← neg_smul]
    refine (hu' _ _).2 ?_
    refine ⟨1, ?_⟩
    have hM_eq' : (M : ℤ) = (d * m : ℕ) := by exact_mod_cast hM_dm
    push_cast at hM_eq' ⊢
    omega
  have hφ_0 : (φ ⟨0, by omega⟩ : A) = 0 := by
    change ((0 : ℕ) : ℤ) • u = 0; simp
  have hφ_g : (φ ⟨g, by omega⟩ : A) = (g : ℤ) • y := by
    change ((g : ℕ) : ℤ) • u = (g : ℤ) • y; exact hg_u_eq
  have hφ_gd : (φ ⟨g + d, by omega⟩ : A) = (g : ℤ) • y + d • u := by
    rw [← natCast_zsmul]
    change ((g + d : ℕ) : ℤ) • u = (g : ℤ) • y + (d : ℤ) • u
    rw [Nat.cast_add, add_smul, hg_u_eq]
  -- Pick α = 0, a₂ = -nw (when w = d•u) or α = 0 with swapped sign (when w = -(d•u)):
  -- Both cases give a = 0, a₂ = -w, p = g•y, p₂ = g•y + w!
  rcases hw_pm with hw | hw
  · refine TwoTourStep.isHamiltonDecomposableInto_of_double_ord4 rfl two out odd five ord4
      degD connD disD stepD ?_ hG_iff
    refine ⟨φ ⟨0, by omega⟩, φ ⟨d * m - d, by omega⟩,
      φ ⟨g, by omega⟩, φ ⟨g + d, by omega⟩,
      0, -nw, g, (g : ℤ) + nw,
      hD0_wrap.symm, hD1_mid,
      by rw [hφ_0, zero_smul],
      by rw [hφ_negd, neg_smul, hw_smul, hw],
      hφ_g,
      by rw [hφ_gd, add_smul, hw_smul, hw],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have := Int.le_of_dvd (by omega) (show (g : ℤ) ∣ nw by simpa using h.neg_right)
      omega
    · change (g : ℤ) ∣ (g : ℤ) - 0; simp
    · intro h; have := Int.le_of_dvd (by omega) (show (M : ℤ) ∣ g by simpa using h); omega
    · intro h; have := Int.le_of_dvd (by omega) (show (M : ℤ) ∣ g + nw by simpa using h); omega
    · right
      have h1 : (-nw - 0) % (g : ℤ) = (g : ℤ) - nw := by
        rw [sub_zero, show -nw = ((g : ℤ) - nw) - (g : ℤ) by ring,
          Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      have h2 : ((g : ℤ) + nw - g) % (g : ℤ) = nw := by
        rw [add_sub_cancel_left, Int.emod_eq_of_lt (by omega) (by omega)]
      change ((-nw - 0) % (g : ℤ) + ((g : ℤ) + nw - g) % (g : ℤ)) % 2 = 1
      rw [h1, h2]; omega
    · intro n hn1 hn2 h
      have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by omega, by omega⟩); omega
    · intro n hn1 hn2 h
      have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by omega, by omega⟩); omega
  · -- w = -(d • u): swap D 0 ↔ D 1 and take α = g, a₂ = g - nw, π = 0, π₂ = nw
    let Dswap : Fin 2 → SimpleGraph E := fun r => D (1 - r)
    have hGS : ∀ w₁ w₂ : A, (circulantGraph (S : Set A)).Adj w₁ w₂ ↔
        (∃ r, (TwoTourStep.double z (Dswap r)).Adj w₁ w₂) ∨
          (circulantGraph {y}).Adj w₁ w₂ ∨ (circulantGraph {z}).Adj w₁ w₂ := by
      intro w₁ w₂
      rw [hG_iff]
      constructor <;> rintro (⟨r, hr⟩ | h)
      · exact Or.inl ⟨1 - r, by simpa [Dswap] using hr⟩
      · exact Or.inr h
      · exact Or.inl ⟨1 - r, hr⟩
      · exact Or.inr h
    refine TwoTourStep.isHamiltonDecomposableInto_of_double_ord4 rfl two out odd five ord4
      (fun r w => degD (1 - r) w) (fun r => connD (1 - r)) disD.symm (fun r => stepD (1 - r)) ?_ hGS
    refine ⟨φ ⟨g, by omega⟩, φ ⟨g + d, by omega⟩,
      φ ⟨0, by omega⟩, φ ⟨d * m - d, by omega⟩,
      g, (g : ℤ) - nw, 0, nw,
      hD1_mid, hD0_wrap.symm,
      hφ_g,
      by
        rw [hφ_gd, sub_smul, sub_eq_add_neg]
        congr 1
        rw [hw_smul, hw, neg_neg],
      by rw [hφ_0, zero_smul],
      by rw [hφ_negd, hw_smul, hw],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have := Int.le_of_dvd (by omega) (show (g : ℤ) ∣ nw by simpa [sub_sub_cancel_left] using h.neg_right)
      omega
    · exact ⟨-1, by ring⟩
    · intro h
      have := Int.le_of_dvd (by omega) (show (M : ℤ) ∣ g by simpa [zero_sub] using h.neg_right)
      omega
    · intro h
      have := Int.le_of_dvd (by omega) (show (M : ℤ) ∣ (g : ℤ) - nw by simpa using h.neg_right)
      omega
    · right
      have h1 : (((g : ℤ) - nw) - g) % (g : ℤ) = (g : ℤ) - nw := by
        rw [show (g : ℤ) - nw - g = ((g : ℤ) - nw) - (g : ℤ) by ring,
          Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      have h2 : (nw - 0) % (g : ℤ) = nw := by
        rw [sub_zero, Int.emod_eq_of_lt (by omega) (by omega)]
      change ((((g : ℤ) - nw) - g) % (g : ℤ) + (nw - 0) % (g : ℤ)) % 2 = 1
      rw [h1, h2]; omega
    · intro n hn1 hn2 h
      have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by omega, by omega⟩); omega
    · intro n hn1 hn2 h
      have h1 : (g : ℤ) + 1 + n - nw = (g : ℤ) + 1 + n - nw := rfl
      have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by omega, by omega⟩); omega

end EightSteps
