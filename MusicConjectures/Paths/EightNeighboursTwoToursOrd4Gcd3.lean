module

public import MusicConjectures.Paths.TwoTourStepOrd4

/-!
# Eight neighbours: a step with two tours, `z` of order 4, `u` generates `⟨y⟩`, `gcd(v, g) = 3`

Proves the **2-square diagonal flip** family of `addOrderOf z = 4` (covering all
`one_gen_odd_other_odd` note-clock cases where `gcd(w, g) = 3`, including all 18 remaining
`gcd(w, g) = 3` cases up to 100 notes with `w > 3`, e.g. `w = 9, 15, 21, ...`):

* **`EightSteps.isHamiltonDecomposableInto_of_two_tours_ord4_gcd3`**: `y` makes two tours
  (`E = ⟨y⟩` of index 2), `z ∉ E` has order 4 and odd index `g ≥ 5`, `u` generates `E`, and
  `v = ±w • u` for an odd `w` with `3 ≤ w`, `w + 1 < g`, and `Nat.gcd w g = 3`.

On `ZMod M` (`M = 2 * g`, pushed to `E` along `k ↦ k • u`), we start from the two Cayley cycles
`C_1` (`G0`) and `C_w` (`G1`, 3 disjoint cycles) and flip the **two squares** at `0` and `w + 1`:
* The 4 flipped `1`-edges are `{0, w, w + 1, 2 * w + 1}` (now in `G1`).
* The 4 flipped `w`-edges are `{0, 1, w + 1, w + 2}` (now in `G0`).

The resulting Hamilton cycles have explicit elementary bijections `diagF0` (an involution!) and
`diagF1` (4 affine pieces by residue mod 3). Moreover, `1`-edge `(1, 0)` is in `G1` and
`(g + 1, g + 2)` is always in `G0` (since `g + 1` is even and `g ≠ w`), feeding directly into
`TwoTourStep.isHamiltonDecomposableInto_of_double_ord4` after orienting `u = nu • y` with
`0 < nu < g`.
-/

@[expose] public section

namespace EightSteps

open SimpleGraph PaperLib.SimpleGraph

variable {A : Type*} [AddCommGroup A] [Finite A]

private lemma cycleGraph_adj_nat' {M : ℕ} (hM : 3 ≤ M) (a b : Fin M) :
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

private lemma cycleGraph_deg_two' {M : ℕ} (hM : 3 ≤ M) (v : Fin M) :
    ((SimpleGraph.cycleGraph M).neighborSet v).encard = 2 := by
  have hv := v.2
  have h1 : (SimpleGraph.cycleGraph M).neighborSet v =
      ({⟨(v.1 + 1) % M, Nat.mod_lt _ (by omega)⟩,
        ⟨(v.1 + M - 1) % M, Nat.mod_lt _ (by omega)⟩} : Finset (Fin M)) := by
    ext w
    have hw := w.2
    simp only [SimpleGraph.mem_neighborSet, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, cycleGraph_adj_nat' hM]
    have hback : v.1 = (w.1 + 1) % M ↔ w.1 = (v.1 + M - 1) % M := by
      by_cases hv0 : v.1 = 0
      · rw [hv0]
        constructor
        · intro h
          by_cases hw1 : w.1 + 1 < M
          · rw [Nat.mod_eq_of_lt hw1] at h; omega
          · rw [show w.1 + 1 = M by omega, Nat.mod_self] at h
            rw [show 0 + M - 1 = M - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega
        · intro h
          rw [show 0 + M - 1 = M - 1 by omega, Nat.mod_eq_of_lt (by omega)] at h
          rw [h, show M - 1 + 1 = M by omega, Nat.mod_self]
      · rw [show v.1 + M - 1 = M + (v.1 - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega : v.1 - 1 < M)]
        constructor
        · intro h
          by_cases hw1 : w.1 + 1 < M
          · rw [Nat.mod_eq_of_lt hw1] at h; omega
          · rw [show w.1 + 1 = M by omega, Nat.mod_self] at h; omega
        · intro h; rw [h, show v.1 - 1 + 1 = v.1 by omega, Nat.mod_eq_of_lt hv]
    rw [hback]
  have hne : (⟨(v.1 + 1) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) ≠
      ⟨(v.1 + M - 1) % M, Nat.mod_lt _ (by omega)⟩ := by
    intro h
    have hv' := congrArg Fin.val h
    dsimp at hv'
    by_cases hv0 : v.1 = 0
    · rw [hv0, Nat.mod_eq_of_lt (by omega : 1 < M),
        show 0 + M - 1 = M - 1 by omega, Nat.mod_eq_of_lt (by omega)] at hv'; omega
    · by_cases hv1 : v.1 + 1 < M
      · rw [Nat.mod_eq_of_lt hv1, show v.1 + M - 1 = M + (v.1 - 1) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv'; omega
      · rw [show v.1 + 1 = M by omega, Nat.mod_self,
          show v.1 + M - 1 = M + (v.1 - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)] at hv'; omega
  rw [h1, Set.encard_coe_eq_coe_finsetCard, Finset.card_pair hne]; rfl

private lemma cycleGraph_connected' {M : ℕ} (hM : 3 ≤ M) :
    (SimpleGraph.cycleGraph M).Connected := by
  have reach0 : ∀ (n : ℕ) (hn : n < M),
      (SimpleGraph.cycleGraph M).Reachable ⟨0, by omega⟩ ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      rw [cycleGraph_adj_nat' hM]
      left
      rw [Nat.mod_eq_of_lt (by omega : k + 1 < M)]
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  exact ⟨fun a b => (reach0 a.1 a.2).symm.trans (reach0 b.1 b.2)⟩

/-! ### Explicit 2-square bijections on `Fin M` (`M = 2 * g`, `gcd(w, g) = 3`) -/

private def diagF0 (M w : ℕ) (hw : 2 * w + 2 < M) (i : Fin M) : Fin M :=
  if h0 : i.1 = 0 then ⟨0, by omega⟩
  else if h1 : i.1 ≤ w then ⟨w + 1 - i.1, by omega⟩
  else if h2 : i.1 = w + 1 then ⟨w + 1, by omega⟩
  else if h3 : i.1 ≤ 2 * w + 1 then ⟨3 * w + 3 - i.1, by omega⟩
  else i

private lemma diagF0_val {M w : ℕ} (hw : 2 * w + 2 < M) (i : Fin M) :
    (diagF0 M w hw i).1 =
      if i.1 = 0 then 0
      else if i.1 ≤ w then w + 1 - i.1
      else if i.1 = w + 1 then w + 1
      else if i.1 ≤ 2 * w + 1 then 3 * w + 3 - i.1
      else i.1 := by
  dsimp only [diagF0]
  split_ifs <;> rfl

private lemma diagF0_invol {M w : ℕ} (hw : 2 * w + 2 < M) (i : Fin M) :
    diagF0 M w hw (diagF0 M w hw i) = i := by
  apply Fin.ext
  rw [diagF0_val, diagF0_val]
  by_cases c0 : i.1 = 0
  · simp [c0]
  by_cases c1 : i.1 ≤ w
  · simp only [c0, c1, ↓reduceIte]
    rw [if_neg (by omega), if_pos (by omega)]; omega
  by_cases c2 : i.1 = w + 1
  · simp [c2]
  by_cases c3 : i.1 ≤ 2 * w + 1
  · simp only [c0, c1, c2, c3, ↓reduceIte]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
  · simp only [c0, c1, c2, c3, ↓reduceIte]

private lemma diagF0_bij {M w : ℕ} (hw : 2 * w + 2 < M) :
    Function.Bijective (diagF0 M w hw) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, rfl⟩
  intro a b h
  have := congrArg (diagF0 M w hw) h
  rwa [diagF0_invol, diagF0_invol] at this

private lemma diagF0_adj_step {M w : ℕ} (hw_ge : 3 ≤ w) (hw : 2 * w + 2 < M)
    {a b : Fin M} (h : (SimpleGraph.cycleGraph M).Adj a b) :
    let u := diagF0 M w hw a
    let v := diagF0 M w hw b
    let dir : ℕ → ℕ → Prop := fun x y =>
      (y = (x + 1) % M ∧ x ≠ 0 ∧ x ≠ w ∧ x ≠ w + 1 ∧ x ≠ 2 * w + 1) ∨
      (y = (x + w) % M ∧ (x = 0 ∨ x = 1 ∨ x = w + 1 ∨ x = w + 2))
    dir u.1 v.1 ∨ dir v.1 u.1 := by
  have hM : 3 ≤ M := by omega
  have hstep := (cycleGraph_adj_nat' hM a b).1 h
  have hdir : ∀ i j : Fin M, j.1 = (i.1 + 1) % M →
      let u := (diagF0 M w hw i).1
      let v := (diagF0 M w hw j).1
      ((v = (u + 1) % M ∧ u ≠ 0 ∧ u ≠ w ∧ u ≠ w + 1 ∧ u ≠ 2 * w + 1) ∨
       (v = (u + w) % M ∧ (u = 0 ∨ u = 1 ∨ u = w + 1 ∨ u = w + 2))) ∨
      ((u = (v + 1) % M ∧ v ≠ 0 ∧ v ≠ w ∧ v ≠ w + 1 ∧ v ≠ 2 * w + 1) ∨
       (u = (v + w) % M ∧ (v = 0 ∨ v = 1 ∨ v = w + 1 ∨ v = w + 2))) := by
    intro i j hij
    have hi := i.2; have hj := j.2
    rw [diagF0_val hw i, diagF0_val hw j]
    have hcases : j.1 = i.1 + 1 ∨ (i.1 = M - 1 ∧ j.1 = 0) := by
      by_cases h1 : i.1 + 1 < M
      · left; rwa [Nat.mod_eq_of_lt h1] at hij
      · right; rw [show i.1 + 1 = M by omega, Nat.mod_self] at hij; omega
    rcases hcases with hji | ⟨hiM, hj0⟩
    · by_cases c0 : i.1 = 0
      · left; right
        rw [if_pos c0, if_neg (by omega), if_pos (by omega)]
        exact ⟨by rw [zero_add, Nat.mod_eq_of_lt (by omega)]; omega, Or.inl rfl⟩
      by_cases c1 : i.1 < w
      · right; left
        rw [ite_eq_right c0, ite_eq_left (by omega : i.1 ≤ w),
          ite_eq_right (by omega : ¬ j.1 = 0), ite_eq_left (by omega : j.1 ≤ w)]
        exact ⟨by rw [Nat.mod_eq_of_lt (by omega : w + 1 - j.1 + 1 < M)]; omega,
          by omega, by omega, by omega, by omega⟩
      by_cases c2 : i.1 = w
      · left; right
        rw [ite_eq_right c0, ite_eq_left (by omega : i.1 ≤ w),
          ite_eq_right (by omega : ¬ j.1 = 0), ite_eq_right (by omega : ¬ j.1 ≤ w),
          ite_eq_left (by omega : j.1 = w + 1)]
        exact ⟨by rw [show w + 1 - i.1 + w = w + 1 by omega, Nat.mod_eq_of_lt (by omega)],
          Or.inr (Or.inl (by omega))⟩
      by_cases c3 : i.1 = w + 1
      · left; right
        rw [ite_eq_right c0, ite_eq_right (by omega : ¬ i.1 ≤ w), ite_eq_left c3,
          ite_eq_right (by omega : ¬ j.1 = 0), ite_eq_right (by omega : ¬ j.1 ≤ w),
          ite_eq_right (by omega : ¬ j.1 = w + 1), ite_eq_left (by omega : j.1 ≤ 2 * w + 1)]
        exact ⟨by rw [show w + 1 + w = 2 * w + 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega,
          Or.inr (Or.inr (Or.inl rfl))⟩
      by_cases c4 : i.1 < 2 * w + 1
      · right; left
        rw [ite_eq_right c0, ite_eq_right (by omega : ¬ i.1 ≤ w), ite_eq_right c3,
          ite_eq_left (by omega : i.1 ≤ 2 * w + 1),
          ite_eq_right (by omega : ¬ j.1 = 0), ite_eq_right (by omega : ¬ j.1 ≤ w),
          ite_eq_right (by omega : ¬ j.1 = w + 1), ite_eq_left (by omega : j.1 ≤ 2 * w + 1)]
        exact ⟨by rw [Nat.mod_eq_of_lt (by omega : 3 * w + 3 - j.1 + 1 < M)]; omega,
          by omega, by omega, by omega, by omega⟩
      by_cases c5 : i.1 = 2 * w + 1
      · left; right
        rw [ite_eq_right c0, ite_eq_right (by omega : ¬ i.1 ≤ w), ite_eq_right c3,
          ite_eq_left (by omega : i.1 ≤ 2 * w + 1),
          ite_eq_right (by omega : ¬ j.1 = 0), ite_eq_right (by omega : ¬ j.1 ≤ w),
          ite_eq_right (by omega : ¬ j.1 = w + 1), ite_eq_right (by omega : ¬ j.1 ≤ 2 * w + 1)]
        exact ⟨by rw [show 3 * w + 3 - i.1 + w = 2 * w + 2 by omega, Nat.mod_eq_of_lt (by omega)]; omega,
          Or.inr (Or.inr (Or.inr (by omega)))⟩
      · left; left
        rw [ite_eq_right c0, ite_eq_right (by omega : ¬ i.1 ≤ w), ite_eq_right c3,
          ite_eq_right (by omega : ¬ i.1 ≤ 2 * w + 1),
          ite_eq_right (by omega : ¬ j.1 = 0), ite_eq_right (by omega : ¬ j.1 ≤ w),
          ite_eq_right (by omega : ¬ j.1 = w + 1), ite_eq_right (by omega : ¬ j.1 ≤ 2 * w + 1)]
        exact ⟨by rw [hji, Nat.mod_eq_of_lt (by omega : i.1 + 1 < M)],
          by omega, by omega, by omega, by omega⟩
    · left; left
      rw [ite_eq_right (by omega : ¬ i.1 = 0), ite_eq_right (by omega : ¬ i.1 ≤ w),
        ite_eq_right (by omega : ¬ i.1 = w + 1), ite_eq_right (by omega : ¬ i.1 ≤ 2 * w + 1),
        ite_eq_left hj0]
      exact ⟨by rw [hiM, show M - 1 + 1 = M by omega, Nat.mod_self],
        by omega, by omega, by omega, by omega⟩
  rcases hstep with h1 | h1
  · exact hdir a b h1
  · exact (hdir b a h1).symm

private def diagF1 (M w : ℕ) (hMpos : 0 < M) (hw_lt : w + 1 < M) (i : Fin M) : Fin M :=
  let m := M / 3
  haveI : NeZero M := ⟨by omega⟩
  if i.1 < m then
    ⟨((-((i.1 * w : ℕ) : ℤ) : ZMod M)).val, ZMod.val_lt _⟩
  else if i.1 = m then
    ⟨w + 1, hw_lt⟩
  else if i.1 ≤ 2 * m then
    ⟨(((w + 2 : ℤ) - (((i.1 - (m + 1)) * w : ℕ) : ℤ) : ZMod M)).val, ZMod.val_lt _⟩
  else
    ⟨(((2 * w + 1 : ℤ) + (((i.1 - (2 * m + 1)) * w : ℕ) : ℤ) : ZMod M)).val, ZMod.val_lt _⟩

private lemma diagF1_val {M w : ℕ} (hMpos : 0 < M) (hw_lt : w + 1 < M) (i : Fin M) :
    haveI : NeZero M := ⟨by omega⟩
    (diagF1 M w hMpos hw_lt i).1 =
      let m := M / 3
      if i.1 < m then ((-((i.1 * w : ℕ) : ℤ) : ZMod M)).val
      else if i.1 = m then w + 1
      else if i.1 ≤ 2 * m then (((w + 2 : ℤ) - (((i.1 - (m + 1)) * w : ℕ) : ℤ) : ZMod M)).val
      else (((2 * w + 1 : ℤ) + (((i.1 - (2 * m + 1)) * w : ℕ) : ℤ) : ZMod M)).val := by
  dsimp only [diagF1]
  split_ifs <;> rfl

private lemma diagF1_val_mod3 {M w : ℕ} (hM3 : 3 ∣ M) (hw3 : 3 ∣ w) (hMpos : 0 < M)
    (hw_lt : w + 1 < M) (i : Fin M) :
    (diagF1 M w hMpos hw_lt i).1 % 3 =
      let m := M / 3
      if i.1 < m then 0
      else if i.1 = m then 1
      else if i.1 ≤ 2 * m then 2
      else 1 := by
  haveI : NeZero M := ⟨by omega⟩
  have hmod_zmod : ∀ (z : ℤ), ((z : ZMod M).val : ℤ) % 3 = z % 3 := fun z => by
    rw [ZMod.val_intCast]
    exact Int.emod_emod_of_dvd z (by exact_mod_cast hM3)
  have h_eq : ∀ (z : ℤ) (r : ℕ), z % 3 = (r : ℤ) → (z : ZMod M).val % 3 = r := fun z r hz => by
    have := hmod_zmod z; rw [hz] at this; exact_mod_cast this
  rw [diagF1_val]
  dsimp only
  split_ifs
  · rw [← Int.cast_neg]
    refine h_eq _ 0 ?_
    obtain ⟨t, ht⟩ := hw3; rw [ht]; push_cast
    have : -((i.1 : ℤ) * (3 * (t : ℤ))) = 3 * (-(i.1 : ℤ) * t) := by ring
    rw [this, Int.mul_emod_right]
  · obtain ⟨t, ht⟩ := hw3; rw [ht]; omega
  · rw [← Int.cast_sub]
    refine h_eq ((w + 2 : ℤ) - (((i.1 - (M / 3 + 1)) * w : ℕ) : ℤ)) 2 ?_
    obtain ⟨t, ht⟩ := hw3
    have hsub : (w + 2 : ℤ) - (((i.1 - (M / 3 + 1)) * w : ℕ) : ℤ) =
        3 * ((t : ℤ) - ((i.1 - (M / 3 + 1) : ℕ) : ℤ) * t) + 2 := by
      rw [ht]; push_cast [Nat.cast_mul]; ring
    rw [hsub]; omega
  · rw [← Int.cast_add]
    refine h_eq ((2 * w + 1 : ℤ) + (((i.1 - (2 * (M / 3) + 1)) * w : ℕ) : ℤ)) 1 ?_
    obtain ⟨t, ht⟩ := hw3
    have hsub : (2 * w + 1 : ℤ) + (((i.1 - (2 * (M / 3) + 1)) * w : ℕ) : ℤ) =
        3 * (2 * (t : ℤ) + ((i.1 - (2 * (M / 3) + 1) : ℕ) : ℤ) * t) + 1 := by
      rw [ht]; push_cast [Nat.cast_mul]; ring
    rw [hsub]; omega

private lemma diagF1_mul_w_zero {M w m : ℕ} (hM : M = 3 * m) (hm_pos : 0 < m) (hw3 : 3 ∣ w)
    (hw_cop : Nat.gcd (w / 3) m = 1) (z : ℤ)
    (h : ((z * (w : ℤ) : ℤ) : ZMod M) = 0) : (m : ℤ) ∣ z := by
  haveI : NeZero M := ⟨by omega⟩
  have hdvdM : (M : ℤ) ∣ z * (w : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 h
  obtain ⟨t, ht⟩ := hw3
  have hwt : w / 3 = t := by omega
  rw [hwt] at hw_cop
  have hdvd' : (m : ℤ) ∣ z * (t : ℤ) := by
    rw [hM, ht] at hdvdM; push_cast at hdvdM
    exact (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).1
      (by simpa [mul_assoc, mul_left_comm, mul_comm] using hdvdM)
  have hnat : m ∣ z.natAbs * t := by
    have h1 : (m : ℤ) ∣ (z.natAbs : ℤ) * (t : ℤ) := by
      rcases Int.natAbs_eq z with hz | hz
      · rw [← hz]; exact hdvd'
      · rw [show (z.natAbs : ℤ) = -z by omega, neg_mul]; exact dvd_neg.2 hdvd'
    exact_mod_cast h1
  have hcop_mt : Nat.Coprime m t := by
    rw [Nat.Coprime, Nat.gcd_comm]; exact hw_cop
  have hdm : m ∣ z.natAbs := hcop_mt.dvd_of_dvd_mul_right hnat
  have hdm' : (m : ℤ) ∣ (z.natAbs : ℤ) := by exact_mod_cast hdm
  rcases Int.natAbs_eq z with hz | hz
  · rwa [hz]
  · rw [hz]; exact dvd_neg.2 hdm'

private lemma diagF1_bij {M w g : ℕ} (hM : M = 2 * g) (hg_pos : 3 ≤ g)
    (hw_odd : Odd w) (hw_gcd : Nat.gcd w g = 3) (hw_lt : w + 1 < M) :
    Function.Bijective (diagF1 M w (by omega) hw_lt) := by
  have hw3 : 3 ∣ w := by have := Nat.gcd_dvd_left w g; rwa [hw_gcd] at this
  have hg3 : 3 ∣ g := by have := Nat.gcd_dvd_right w g; rwa [hw_gcd] at this
  have hM3 : 3 ∣ M := dvd_trans hg3 ⟨2, by omega⟩
  set m := M / 3 with hm_def
  have hm_eq : M = 3 * m := by obtain ⟨k, hk⟩ := hM3; omega
  have hm_pos : 0 < m := by omega
  haveI : NeZero M := ⟨by omega⟩
  have hw_cop : Nat.gcd (w / 3) m = 1 := by
    obtain ⟨t, ht⟩ := hw3; obtain ⟨k, hk⟩ := hg3
    have hm_k : m = 2 * k := by omega
    have hwt : w / 3 = t := by omega
    rw [hwt, hm_k]
    have htk : Nat.gcd t k = 1 := by
      have : 3 * Nat.gcd t k = Nat.gcd (3 * t) (3 * k) := (Nat.gcd_mul_left 3 t k).symm
      rw [← ht, ← hk, hw_gcd] at this; omega
    have ht_odd : Nat.Coprime t 2 := by
      obtain ⟨r, hr⟩ := hw_odd
      exact Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega))
    exact Nat.Coprime.mul_right ht_odd htk
  have hmul_zero : ∀ z : ℤ, ((z * (w : ℤ) : ℤ) : ZMod M) = 0 → (m : ℤ) ∣ z :=
    fun z hz => diagF1_mul_w_zero hm_eq hm_pos hw3 hw_cop z hz
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, rfl⟩
  intro a b hab
  have ha := a.2; have hb := b.2
  have hmod := congrArg (fun x : Fin M => x.1 % 3) hab
  rw [diagF1_val_mod3 hM3 hw3 (by omega) hw_lt a,
      diagF1_val_mod3 hM3 hw3 (by omega) hw_lt b] at hmod
  have hv := congrArg Fin.val hab
  rw [diagF1_val, diagF1_val] at hv
  have hm_eq' : M / 3 = m := rfl
  simp only [hm_eq'] at hv hmod
  by_cases ha0 : a.1 < m <;> by_cases hb0 : b.1 < m
  · simp only [ha0, hb0, ↓reduceIte] at hv
    have he := ZMod.val_injective M hv
    have hz : ((((b.1 : ℤ) - (a.1 : ℤ)) * (w : ℤ) : ℤ) : ZMod M) = 0 := by
      push_cast at he ⊢; linear_combination he
    have h0 := Int.eq_zero_of_abs_lt_dvd (hmul_zero _ hz) (by rw [abs_lt]; omega)
    exact Fin.ext (by omega)
  · simp only [ha0, hb0, ↓reduceIte] at hmod; split_ifs at hmod <;> omega
  · simp only [ha0, hb0, ↓reduceIte] at hmod; split_ifs at hmod <;> omega
  · by_cases ha1 : a.1 = m <;> by_cases hb1 : b.1 = m
    · exact Fin.ext (by omega)
    · by_cases hb2 : b.1 ≤ 2 * m
      · rw [ite_eq_right ha0, ite_eq_left ha1, ite_eq_right hb0, ite_eq_right hb1, ite_eq_left hb2] at hmod; omega
      · rw [ite_eq_right ha0, ite_eq_left ha1, ite_eq_right hb0, ite_eq_right hb1, ite_eq_right hb2] at hv
        have hwv : ((w + 1 : ℤ) : ZMod M).val = w + 1 := by
          rw [show ((w + 1 : ℤ) : ZMod M) = ((w + 1 : ℕ) : ZMod M) by push_cast; rfl,
            ZMod.val_natCast, Nat.mod_eq_of_lt hw_lt]
        have he : ((w + 1 : ℤ) : ZMod M) =
            ((2 * w + 1 : ℤ) + (((b.1 - (2 * m + 1)) * w : ℕ) : ℤ) : ZMod M) :=
          ZMod.val_injective M (by rw [hwv]; exact hv)
        have hz : (((1 + ((b.1 - (2 * m + 1) : ℕ) : ℤ)) * (w : ℤ) : ℤ) : ZMod M) = 0 := by
          push_cast at he ⊢; linear_combination -he
        have := Int.le_of_dvd (by omega : 0 < 1 + ((b.1 - (2 * m + 1) : ℕ) : ℤ)) (hmul_zero _ hz)
        omega
    · by_cases ha2 : a.1 ≤ 2 * m
      · rw [ite_eq_right ha0, ite_eq_right ha1, ite_eq_left ha2, ite_eq_right hb0, ite_eq_left hb1] at hmod; omega
      · rw [ite_eq_right ha0, ite_eq_right ha1, ite_eq_right ha2, ite_eq_right hb0, ite_eq_left hb1] at hv
        have hwv : ((w + 1 : ℤ) : ZMod M).val = w + 1 := by
          rw [show ((w + 1 : ℤ) : ZMod M) = ((w + 1 : ℕ) : ZMod M) by push_cast; rfl,
            ZMod.val_natCast, Nat.mod_eq_of_lt hw_lt]
        have he : ((2 * w + 1 : ℤ) + (((a.1 - (2 * m + 1)) * w : ℕ) : ℤ) : ZMod M) =
            ((w + 1 : ℤ) : ZMod M) :=
          ZMod.val_injective M (by rw [hwv]; exact hv)
        have hz : (((1 + ((a.1 - (2 * m + 1) : ℕ) : ℤ)) * (w : ℤ) : ℤ) : ZMod M) = 0 := by
          push_cast at he ⊢; linear_combination he
        have := Int.le_of_dvd (by omega : 0 < 1 + ((a.1 - (2 * m + 1) : ℕ) : ℤ)) (hmul_zero _ hz)
        omega
    · by_cases ha2 : a.1 ≤ 2 * m <;> by_cases hb2 : b.1 ≤ 2 * m
      · simp only [ha0, hb0, ha1, hb1, ha2, hb2, ↓reduceIte] at hv
        have he := ZMod.val_injective M hv
        have hz : (((((b.1 - (m + 1) : ℕ) : ℤ) - ((a.1 - (m + 1) : ℕ) : ℤ)) * (w : ℤ) : ℤ) : ZMod M) = 0 := by
          push_cast at he ⊢; linear_combination he
        have h0 := Int.eq_zero_of_abs_lt_dvd (hmul_zero _ hz) (by rw [abs_lt]; omega)
        exact Fin.ext (by omega)
      · simp only [ha0, hb0, ha1, hb1, ha2, hb2, ↓reduceIte] at hmod; omega
      · simp only [ha0, hb0, ha1, hb1, ha2, hb2, ↓reduceIte] at hmod; omega
      · simp only [ha0, hb0, ha1, hb1, ha2, hb2, ↓reduceIte] at hv
        have he := ZMod.val_injective M hv
        have hz : (((((a.1 - (2 * m + 1) : ℕ) : ℤ) - ((b.1 - (2 * m + 1) : ℕ) : ℤ)) * (w : ℤ) : ℤ) : ZMod M) = 0 := by
          push_cast at he ⊢; linear_combination he
        have h0 := Int.eq_zero_of_abs_lt_dvd (hmul_zero _ hz) (by rw [abs_lt]; omega)
        exact Fin.ext (by omega)

private lemma diagF1_adj_step {M w : ℕ} (hM3 : 3 ∣ M) (hw3 : 3 ∣ w)
    (hw_cop : Nat.gcd (w / 3) (M / 3) = 1) (hMpos : 0 < M)
    (hw_ge : 3 ≤ w) (hw_lt : 2 * w + 2 < M) {a b : Fin M}
    (h : (SimpleGraph.cycleGraph M).Adj a b) :
    let u := diagF1 M w hMpos (by omega) a
    let v := diagF1 M w hMpos (by omega) b
    let dir : ℕ → ℕ → Prop := fun x y =>
      (y = (x + 1) % M ∧ (x = 0 ∨ x = w ∨ x = w + 1 ∨ x = 2 * w + 1)) ∨
      (y = (x + w) % M ∧ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ w + 1 ∧ x ≠ w + 2)
    dir u.1 v.1 ∨ dir v.1 u.1 := by
  haveI : NeZero M := ⟨by omega⟩
  have hM : 3 ≤ M := by omega
  set m := M / 3 with hm_def
  have hm_eq : M = 3 * m := by obtain ⟨k, hk⟩ := hM3; omega
  have hm_pos : 0 < m := by omega
  have hmw : ((m * w : ℕ) : ZMod M) = 0 := by
    obtain ⟨t, ht⟩ := hw3
    exact (ZMod.natCast_eq_zero_iff (m * w) M).2 ⟨t, by rw [hm_eq, ht]; ring⟩
  have hval_add : ∀ (z₁ z₂ : ZMod M) (s : ℕ), z₁ = z₂ + (s : ZMod M) →
      z₁.val = (z₂.val + s) % M := fun z₁ z₂ s hz => by
    rw [hz, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have hval_mod3 : ∀ (z : ℤ), ((z : ZMod M).val : ℤ) % 3 = z % 3 := fun z => by
    rw [ZMod.val_intCast]
    exact Int.emod_emod_of_dvd z (by exact_mod_cast hM3)
  have hwz : (w : ℤ) % 3 = 0 := by obtain ⟨t, ht⟩ := hw3; rw [ht]; push_cast; omega
  have hw_mod0 : w % 3 = 0 := by obtain ⟨t, ht⟩ := hw3; omega
  have hstep := (cycleGraph_adj_nat' hM a b).1 h
  have hdir : ∀ i j : Fin M, j.1 = (i.1 + 1) % M →
      let u := (diagF1 M w hMpos (by omega) i).1
      let v := (diagF1 M w hMpos (by omega) j).1
      ((v = (u + 1) % M ∧ (u = 0 ∨ u = w ∨ u = w + 1 ∨ u = 2 * w + 1)) ∨
       (v = (u + w) % M ∧ u ≠ 0 ∧ u ≠ 1 ∧ u ≠ w + 1 ∧ u ≠ w + 2)) ∨
      ((u = (v + 1) % M ∧ (v = 0 ∨ v = w ∨ v = w + 1 ∨ v = 2 * w + 1)) ∨
       (u = (v + w) % M ∧ v ≠ 0 ∧ v ≠ 1 ∧ v ≠ w + 1 ∧ v ≠ w + 2)) := by
    intro i j hij
    have hi := i.2; have hj := j.2
    rw [diagF1_val hMpos (by omega) i, diagF1_val hMpos (by omega) j]
    simp only [← hm_def]
    have hcases : j.1 = i.1 + 1 ∨ (i.1 = M - 1 ∧ j.1 = 0) := by
      by_cases h1 : i.1 + 1 < M
      · left; rwa [Nat.mod_eq_of_lt h1] at hij
      · right; rw [show i.1 + 1 = M by omega, Nat.mod_self] at hij; omega
    rcases hcases with hji | ⟨hiM, hj0⟩
    · by_cases c0 : i.1 + 1 < m
      · right; right
        simp only [show i.1 < m by omega, c0, hji, ↓reduceIte]
        have hstep_z : ((-((i.1 * w : ℕ) : ℤ) : ZMod M)) =
            ((-(((i.1 + 1) * w : ℕ) : ℤ) : ZMod M)) + (w : ZMod M) := by
          push_cast; ring
        have hmv : ((-(((i.1 + 1) * w : ℕ) : ℤ) : ZMod M)).val % 3 = 0 := by
          have := hval_mod3 (-(((i.1 + 1) * w : ℕ) : ℤ))
          obtain ⟨t, ht⟩ := hw3
          have hz : (-(((i.1 + 1) * w : ℕ) : ℤ)) % 3 = 0 := by
            have : -(((i.1 + 1) * w : ℕ) : ℤ) = 3 * (-((i.1 + 1 : ℤ) * t)) := by rw [ht]; push_cast; ring
            rw [this, Int.mul_emod_right]
          rw [hz] at this; exact_mod_cast this
        have hne0 : ((-(((i.1 + 1) * w : ℕ) : ℤ) : ZMod M)).val ≠ 0 := by
          intro h0
          have hz : ((((i.1 + 1 : ℕ) : ℤ) * (w : ℤ) : ℤ) : ZMod M) = 0 := by
            have := ZMod.val_injective M (by simpa using h0 :
              ((-(((i.1 + 1) * w : ℕ) : ℤ) : ZMod M)).val = (0 : ZMod M).val)
            push_cast at this ⊢; linear_combination -this
          have := Int.le_of_dvd (by omega : 0 < (i.1 : ℤ) + 1)
            (diagF1_mul_w_zero hm_eq hm_pos hw3 hw_cop _ hz)
          omega
        exact ⟨hval_add _ _ w hstep_z, hne0, by omega, by omega, by omega⟩
      · by_cases c1 : i.1 = m - 1
        · left; left
          have hjm : j.1 = m := by omega
          simp only [show i.1 < m by omega, show ¬ j.1 < m by omega, hjm, ↓reduceIte]
          have hwi : ((-((i.1 * w : ℕ) : ℤ) : ZMod M)) = (w : ZMod M) := by
            have : (i.1 * w + w : ℕ) = m * w := by
              rw [show i.1 * w + w = (i.1 + 1) * w by ring, show i.1 + 1 = m by omega]
            have hadd : ((i.1 * w : ℕ) : ZMod M) + (w : ZMod M) = 0 := by
              rw [← Nat.cast_add, this, hmw]
            push_cast at hadd ⊢; linear_combination -hadd
          rw [ite_eq_right (by omega : ¬ m < m),
            hwi, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : w < M)]
          exact ⟨(Nat.mod_eq_of_lt (by omega : w + 1 < M)).symm, Or.inr (Or.inl rfl)⟩
        · by_cases c2 : i.1 = m
          · left; left
            have hjm1 : j.1 = m + 1 := by omega
            simp only [show ¬ i.1 < m by omega, c2, lt_irrefl, show ¬ j.1 < m by omega,
              show ¬ j.1 = m by omega, show j.1 ≤ 2 * m by omega, hjm1,
              show ¬ m + 1 < m by omega, show ¬ m + 1 = m by omega,
              show m + 1 ≤ 2 * m by omega, ↓reduceIte,
              Nat.sub_self, zero_mul, Nat.cast_zero, sub_zero]
            have hv2 : (((w + 2 : ℤ) : ZMod M) - ((0 : ℤ) : ZMod M)).val = w + 2 := by
              rw [Int.cast_zero, sub_zero,
                show ((w + 2 : ℤ) : ZMod M) = ((w + 2 : ℕ) : ZMod M) by push_cast; rfl,
                ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
            rw [hv2]
            exact ⟨(Nat.mod_eq_of_lt (by omega : w + 1 + 1 < M)).symm, Or.inr (Or.inr (Or.inl trivial))⟩
          · by_cases c3 : i.1 < 2 * m
            · right; right
              simp only [show ¬ i.1 < m by omega, c2, show i.1 ≤ 2 * m by omega,
                show ¬ j.1 < m by omega, show ¬ j.1 = m by omega, show j.1 ≤ 2 * m by omega, ↓reduceIte]
              have hsub_eq : j.1 - (m + 1) = (i.1 - (m + 1)) + 1 := by omega
              have hstep_z : (((w + 2 : ℤ) - (((i.1 - (m + 1)) * w : ℕ) : ℤ) : ZMod M)) =
                  (((w + 2 : ℤ) - (((j.1 - (m + 1)) * w : ℕ) : ℤ) : ZMod M)) + (w : ZMod M) := by
                rw [hsub_eq]; push_cast; ring
              have hmv : (((w + 2 : ℤ) - (((j.1 - (m + 1)) * w : ℕ) : ℤ) : ZMod M)).val % 3 = 2 := by
                have := hval_mod3 ((w + 2 : ℤ) - (((j.1 - (m + 1)) * w : ℕ) : ℤ))
                obtain ⟨t, ht⟩ := hw3
                have hz : ((w + 2 : ℤ) - (((j.1 - (m + 1)) * w : ℕ) : ℤ)) % 3 = 2 := by
                  have hsub : (w + 2 : ℤ) - (((j.1 - (m + 1)) * w : ℕ) : ℤ) =
                      3 * ((t : ℤ) - ((j.1 - (m + 1) : ℕ) : ℤ) * t) + 2 := by rw [ht]; push_cast; ring
                  rw [hsub]; omega
                rw [hz] at this; exact_mod_cast this
              have hne_w2 : (((w + 2 : ℤ) - (((j.1 - (m + 1)) * w : ℕ) : ℤ) : ZMod M)).val ≠ w + 2 := by
                intro he
                have h1' : (((w + 2 : ℤ) - (((j.1 - (m + 1)) * w : ℕ) : ℤ) : ZMod M)) =
                    ((w + 2 : ℕ) : ZMod M) :=
                  ZMod.val_injective M (by rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : w + 2 < M)])
                have hz : ((((j.1 - (m + 1) : ℕ) : ℤ) * (w : ℤ) : ℤ) : ZMod M) = 0 := by
                  push_cast at h1' ⊢; linear_combination -h1'
                have := Int.le_of_dvd (by omega : 0 < ((j.1 - (m + 1) : ℕ) : ℤ))
                  (diagF1_mul_w_zero hm_eq hm_pos hw3 hw_cop _ hz)
                omega
              exact ⟨hval_add _ _ w hstep_z,
                by intro h0; rw [h0] at hmv; omega,
                by intro h1; rw [h1] at hmv; omega,
                by intro h1; rw [h1] at hmv; omega,
                hne_w2⟩
            · by_cases c4 : i.1 = 2 * m
              · right; left
                have hjm : j.1 = 2 * m + 1 := by omega
                have hsub_zero : j.1 - (2 * m + 1) = 0 := by omega
                have hwi : (((w + 2 : ℤ) - (((2 * m - (m + 1)) * w : ℕ) : ℤ) : ZMod M)) =
                    ((2 * w + 2 : ℕ) : ZMod M) := by
                  have hsub : (2 * m - (m + 1)) * w + w = m * w := by
                    have : 2 * m - (m + 1) + 1 = m := by omega
                    rw [show (2 * m - (m + 1)) * w + w = (2 * m - (m + 1) + 1) * w by ring, this]
                  have he : (((2 * m - (m + 1)) * w : ℕ) : ZMod M) + (w : ZMod M) = 0 := by
                    rw [← Nat.cast_add, hsub, hmw]
                  rw [show (((w + 2 : ℤ) - (((2 * m - (m + 1)) * w : ℕ) : ℤ) : ZMod M)) =
                      (w : ZMod M) + 2 - (((2 * m - (m + 1)) * w : ℕ) : ZMod M) by push_cast; ring,
                      show ((2 * w + 2 : ℕ) : ZMod M) = 2 * (w : ZMod M) + 2 by push_cast; ring]
                  linear_combination -he
                have h2w1 : ((2 * w + 1 : ℤ) : ZMod M).val = 2 * w + 1 := by
                  rw [show ((2 * w + 1 : ℤ) : ZMod M) = ((2 * w + 1 : ℕ) : ZMod M) by push_cast; rfl,
                    ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
                simp only [c4, hjm, show ¬ 2 * m < m by omega, show ¬ 2 * m = m by omega,
                  show 2 * m ≤ 2 * m by omega, show ¬ 2 * m + 1 < m by omega,
                  show ¬ 2 * m + 1 = m by omega, show ¬ 2 * m + 1 ≤ 2 * m by omega,
                  Nat.sub_self, zero_mul, Nat.cast_zero, ↓reduceIte]
                have hwi' : (((w + 2 : ℤ) : ZMod M) - ((((2 * m - (m + 1)) * w : ℕ) : ℤ) : ZMod M)) = ((2 * w + 2 : ℕ) : ZMod M) := by
                  rw [← hwi]
                have h2w1' : (((2 * w + 1 : ℤ) : ZMod M) + ((0 : ℤ) : ZMod M)).val = 2 * w + 1 := by
                  rw [Int.cast_zero, add_zero, h2w1]
                change (((w + 2 : ℤ) : ZMod M) - ((((2 * m - (m + 1)) * w : ℕ) : ℤ) : ZMod M)).val = _ ∧ _
                rw [hwi', ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 * w + 2 < M)]
                exact ⟨by rw [h2w1', Nat.mod_eq_of_lt (by omega : 2 * w + 1 + 1 < M)],
                  Or.inr (Or.inr (Or.inr h2w1'))⟩
              · left; right
                simp only [show ¬ i.1 < m by omega, c2, show ¬ i.1 ≤ 2 * m by omega,
                  show ¬ j.1 < m by omega, show ¬ j.1 = m by omega, show ¬ j.1 ≤ 2 * m by omega, ↓reduceIte]
                have hsub_eq : j.1 - (2 * m + 1) = (i.1 - (2 * m + 1)) + 1 := by omega
                have hstep_z : (((2 * w + 1 : ℤ) + (((j.1 - (2 * m + 1)) * w : ℕ) : ℤ) : ZMod M)) =
                    (((2 * w + 1 : ℤ) + (((i.1 - (2 * m + 1)) * w : ℕ) : ℤ) : ZMod M)) + (w : ZMod M) := by
                  rw [hsub_eq]; push_cast; ring
                have hmv : (((2 * w + 1 : ℤ) + (((i.1 - (2 * m + 1)) * w : ℕ) : ℤ) : ZMod M)).val % 3 = 1 := by
                  have := hval_mod3 ((2 * w + 1 : ℤ) + (((i.1 - (2 * m + 1)) * w : ℕ) : ℤ))
                  obtain ⟨t, ht⟩ := hw3
                  have hz : ((2 * w + 1 : ℤ) + (((i.1 - (2 * m + 1)) * w : ℕ) : ℤ)) % 3 = 1 := by
                    have hsub : (2 * w + 1 : ℤ) + (((i.1 - (2 * m + 1)) * w : ℕ) : ℤ) =
                        3 * (2 * (t : ℤ) + ((i.1 - (2 * m + 1) : ℕ) : ℤ) * t) + 1 := by rw [ht]; push_cast; ring
                    rw [hsub]; omega
                  rw [hz] at this; exact_mod_cast this
                have hne_w1 : (((2 * w + 1 : ℤ) + (((i.1 - (2 * m + 1)) * w : ℕ) : ℤ) : ZMod M)).val ≠ w + 1 := by
                  intro he
                  have h1' : ((2 * w + 1 : ℤ) + (((i.1 - (2 * m + 1)) * w : ℕ) : ℤ) : ZMod M) =
                      ((w + 1 : ℕ) : ZMod M) :=
                    ZMod.val_injective M (by rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : w + 1 < M)])
                  have hz : ((((1 + (i.1 - (2 * m + 1) : ℕ)) : ℤ) * (w : ℤ) : ℤ) : ZMod M) = 0 := by
                    push_cast at h1' ⊢; linear_combination h1'
                  have := Int.le_of_dvd (by omega : 0 < (1 + (i.1 - (2 * m + 1) : ℕ) : ℤ))
                    (diagF1_mul_w_zero hm_eq hm_pos hw3 hw_cop _ hz)
                  omega
                have hne_1 : (((2 * w + 1 : ℤ) + (((i.1 - (2 * m + 1)) * w : ℕ) : ℤ) : ZMod M)).val ≠ 1 := by
                  intro he
                  have h1' : ((2 * w + 1 : ℤ) + (((i.1 - (2 * m + 1)) * w : ℕ) : ℤ) : ZMod M) = (1 : ZMod M) :=
                    ZMod.val_injective M (by rwa [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < M)])
                  have hz : ((((2 + (i.1 - (2 * m + 1) : ℕ)) : ℤ) * (w : ℤ) : ℤ) : ZMod M) = 0 := by
                    push_cast at h1' ⊢; linear_combination h1'
                  have := Int.le_of_dvd (by omega : 0 < (2 + (i.1 - (2 * m + 1) : ℕ) : ℤ))
                    (diagF1_mul_w_zero hm_eq hm_pos hw3 hw_cop _ hz)
                  omega
                exact ⟨hval_add _ _ w hstep_z, by omega, hne_1, hne_w1, by omega⟩
    · right; left
      simp only [show ¬ i.1 < m by omega, show ¬ i.1 = m by omega, show ¬ i.1 ≤ 2 * m by omega,
        hj0, show 0 < m by omega, ↓reduceIte, zero_mul, Nat.cast_zero,
        neg_zero, Int.cast_zero, ZMod.val_zero]
      have hz : ((2 * w + 1 : ℤ) + (((i.1 - (2 * m + 1)) * w : ℕ) : ℤ) : ZMod M) = (1 : ZMod M) := by
        have hsub : (i.1 - (2 * m + 1)) * w + 2 * w = m * w := by
          have : i.1 - (2 * m + 1) + 2 = m := by omega
          rw [show (i.1 - (2 * m + 1)) * w + 2 * w = (i.1 - (2 * m + 1) + 2) * w by ring, this]
        have he : (((i.1 - (2 * m + 1)) * w : ℕ) : ZMod M) + 2 * (w : ZMod M) = 0 := by
          rw [show (2 : ZMod M) * (w : ZMod M) = ((2 * w : ℕ) : ZMod M) by push_cast; ring,
            ← Nat.cast_add, hsub, hmw]
        rw [show ((2 * w + 1 : ℤ) + (((i.1 - (2 * m + 1)) * w : ℕ) : ℤ) : ZMod M) =
            (2 * (w : ZMod M) + (((i.1 - (2 * m + 1)) * w : ℕ) : ZMod M)) + 1 by push_cast; ring]
        linear_combination he
      have hz' : (((2 * w + 1 : ℤ) : ZMod M) + ((((i.1 - (2 * m + 1)) * w : ℕ) : ℤ) : ZMod M)) = (1 : ZMod M) := by
        rw [← hz]
      change (((2 * w + 1 : ℤ) : ZMod M) + ((((i.1 - (2 * m + 1)) * w : ℕ) : ℤ) : ZMod M)).val = _ ∧ _
      rw [hz', ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < M)]
      exact ⟨rfl, Or.inl trivial⟩
  rcases hstep with h1 | h1
  · exact hdir a b h1
  · exact (hdir b a h1).symm

/-- **Eight neighbours, `z` of order 4, `u` generates `⟨y⟩`, `v = ±w • u` with `gcd(w, g) = 3`**:
the graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_two_tours_ord4_gcd3 [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (zero : 0 ∉ S) (_neg : ∀ x ∈ S, -x ∈ S) {y z u v : A}
    (_hy : y ∈ S) (_hz : z ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (two : (AddSubgroup.zmultiples y).index = 2) (out : z ∉ AddSubgroup.zmultiples y)
    (odd : Odd (AddSubgroup.zmultiples z).index) (five : 5 ≤ (AddSubgroup.zmultiples z).index)
    (ord4 : addOrderOf z = 4)
    (hgenu : AddSubgroup.zmultiples u = AddSubgroup.zmultiples y)
    {w : ℕ} (hw_ge : 3 ≤ w) (hw_lt : w + 1 < (AddSubgroup.zmultiples z).index)
    (hw_odd : Odd w) (hw_gcd : Nat.gcd w (AddSubgroup.zmultiples z).index = 3)
    (hv_eq : v = (w : ℤ) • u ∨ v = -((w : ℤ) • u))
    (hS : S = {y, -y, z, -z, u, -u, v, -v}) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  classical
  have := Fintype.ofFinite A
  set g := (AddSubgroup.zmultiples z).index with hg
  set M := addOrderOf y with hM
  set E := AddSubgroup.zmultiples y with hE
  have hM_eq : M = 2 * g := by
    have h1 := (AddSubgroup.zmultiples y).index_mul_card
    have h2 := (AddSubgroup.zmultiples z).index_mul_card
    rw [two, Nat.card_zmultiples] at h1
    rw [← hg, Nat.card_zmultiples, ord4] at h2
    omega
  have hg3 : 3 ∣ g := by have := Nat.gcd_dvd_right w g; rwa [hw_gcd] at this
  have hw3 : 3 ∣ w := by have := Nat.gcd_dvd_left w g; rwa [hw_gcd] at this
  have hM3 : 3 ∣ M := dvd_trans hg3 ⟨2, by omega⟩
  have h2w : 2 * w + 2 < M := by omega
  have hM_ge : 18 ≤ M := by
    have : 9 ≤ g := by obtain ⟨k, hk⟩ := hg3; obtain ⟨r, hr⟩ := odd; omega
    omega
  have hM_pos : 0 < M := by omega
  have hM3_ge : 3 ≤ M := by omega
  haveI : NeZero M := ⟨by omega⟩
  have huE : u ∈ E := hgenu ▸ AddSubgroup.mem_zmultiples u
  obtain ⟨nu0, hnu0⟩ := huE
  have hy_dvd : ∀ n : ℤ, n • y = 0 ↔ (M : ℤ) ∣ n := fun n => addOrderOf_dvd_iff_zsmul_eq_zero.symm
  have hnu_pos : ∃ (u' : A) (nu : ℤ), (u' = u ∨ u' = -u) ∧
      u' = nu • y ∧ 0 < nu ∧ nu < g ∧
      AddSubgroup.zmultiples u' = E ∧
      (v = (w : ℤ) • u' ∨ v = -((w : ℤ) • u')) := by
    set r := nu0 % (M : ℤ) with hr_def
    have hr0 : 0 ≤ r := Int.emod_nonneg nu0 (by omega)
    have hrM : r < M := Int.emod_lt_of_pos nu0 (by omega)
    have hru : r • y = u := by
      rw [← hnu0]
      have : nu0 - r = (M : ℤ) * (nu0 / M) := by
        have := Int.emod_add_mul_ediv nu0 M; omega
      exact sub_eq_zero.1 (by
        rw [← sub_smul, show r - nu0 = -(nu0 - r) by ring, this]
        exact (hy_dvd _).2 ⟨-(nu0 / M), by ring⟩)
    have hr_ne0 : r ≠ 0 := fun h0 => by
      rw [h0, zero_smul] at hru; exact zero (hru ▸ hu)
    have hr_ne_g : r ≠ g := fun h0 => by
      have : (2 : ℤ) • u = 0 := by
        rw [← hru, h0, ← mul_smul]; exact (hy_dvd _).2 ⟨1, by omega⟩
      have hcard_u : Nat.card (AddSubgroup.zmultiples u) = addOrderOf u := Nat.card_zmultiples u
      rw [hgenu, Nat.card_zmultiples] at hcard_u
      have hle : addOrderOf u ≤ 2 := addOrderOf_le_of_nsmul_eq_zero two_pos (by exact_mod_cast this)
      omega
    by_cases hlt : r < g
    · exact ⟨u, r, Or.inl rfl, hru.symm, by omega, hlt, hgenu, hv_eq⟩
    · refine ⟨-u, (M : ℤ) - r, Or.inr rfl, ?_, by omega, by omega, ?_, ?_⟩
      · rw [sub_smul, (hy_dvd _).2 (dvd_refl _), zero_sub, hru]
      · rw [AddSubgroup.zmultiples_neg, hgenu]
      · rcases hv_eq with h | h
        · right; rw [h]; module
        · left; rw [h]; module
  obtain ⟨u', nu, hu'_eq, hnu_eq, hnu_gt0, hnu_lt_g, hgenu', hv_eq'⟩ := hnu_pos
  have hu'_ord : addOrderOf u' = M := by
    rw [← Nat.card_zmultiples, hgenu', Nat.card_zmultiples]
  have hu'_dvd : ∀ n : ℤ, n • u' = 0 ↔ (M : ℤ) ∣ n := fun n => by
    rw [← hu'_ord]; exact addOrderOf_dvd_iff_zsmul_eq_zero.symm
  have hphi_bij : Function.Bijective (fun i : Fin M => (⟨(i.1 : ℤ) • u', hgenu' ▸ ⟨i.1, rfl⟩⟩ : E)) := by
    have hcardE : Fintype.card E = M := by
      rw [← Nat.card_eq_fintype_card, Nat.card_zmultiples]
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by rw [Fintype.card_fin, hcardE]⟩
    intro a b h
    have ha := a.2; have hb := b.2
    have h1 : ((a.1 : ℤ) - (b.1 : ℤ)) • u' = 0 := by
      rw [sub_smul, sub_eq_zero]; exact congrArg Subtype.val h
    have h0 := Int.eq_zero_of_abs_lt_dvd ((hu'_dvd _).1 h1) (by rw [abs_lt]; omega)
    exact Fin.ext (by omega)
  let phi : Fin M ≃ E := Equiv.ofBijective _ hphi_bij
  let e0 : Fin M ≃ E := (Equiv.ofBijective _ (diagF0_bij h2w)).trans phi
  let e1 : Fin M ≃ E := (Equiv.ofBijective _ (diagF1_bij hM_eq (by omega) hw_odd hw_gcd (by omega))).trans phi
  let G0 : SimpleGraph E := (SimpleGraph.cycleGraph M).map e0.toEmbedding
  let G1 : SimpleGraph E := (SimpleGraph.cycleGraph M).map e1.toEmbedding
  let D : Fin 2 → SimpleGraph E := ![G1, G0]
  have hmap_deg : ∀ (e : Fin M ≃ E) (x : E),
      (((SimpleGraph.cycleGraph M).map e.toEmbedding).neighborSet x).encard = 2 := by
    intro e x
    have hset : ((SimpleGraph.cycleGraph M).map e.toEmbedding).neighborSet x =
        e '' (SimpleGraph.cycleGraph M).neighborSet (e.symm x) := by
      ext y
      simp only [SimpleGraph.mem_neighborSet, SimpleGraph.map_adj, Set.mem_image,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨a, b, hab, rfl, rfl⟩; exact ⟨b, by simpa using hab, rfl⟩
      · rintro ⟨b, hb, rfl⟩; exact ⟨e.symm x, b, hb, e.apply_symm_apply x, rfl⟩
    rw [hset, e.injective.encard_image]
    exact cycleGraph_deg_two' hM3_ge _
  have hmap_conn : ∀ (e : Fin M ≃ E),
      ((SimpleGraph.cycleGraph M).map e.toEmbedding).Connected := by
    intro e
    have hmap : ∀ {a b : Fin M}, (SimpleGraph.cycleGraph M).Reachable a b →
        ((SimpleGraph.cycleGraph M).map e.toEmbedding).Reachable (e a) (e b) := by
      rintro a b ⟨q⟩
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons hab _ ih =>
        have h' : ((SimpleGraph.cycleGraph M).map e.toEmbedding).Adj (e _) (e _) :=
          (SimpleGraph.map_adj _ _ _ _).2 ⟨_, _, hab, rfl, rfl⟩
        exact h'.reachable.trans ih
    refine { preconnected := fun x y => ?_, nonempty := ⟨e ⟨0, hM_pos⟩⟩ }
    simpa using hmap ((cycleGraph_connected' hM3_ge).preconnected (e.symm x) (e.symm y))
  have hdeg : ∀ r x, ((D r).neighborSet x).encard = 2 := fun r x => by
    fin_cases r
    · exact hmap_deg e1 x
    · exact hmap_deg e0 x
  have hconn : ∀ r, (D r).Connected := fun r => by
    fin_cases r
    · exact hmap_conn e1
    · exact hmap_conn e0
  have hw_cop : Nat.gcd (w / 3) (M / 3) = 1 := by
    obtain ⟨t, ht⟩ := hw3; obtain ⟨k, hk⟩ := hg3
    have hm_k : M / 3 = 2 * k := by omega
    have hwt : w / 3 = t := by omega
    rw [hwt, hm_k]
    have htk : Nat.gcd t k = 1 := by
      have : 3 * Nat.gcd t k = Nat.gcd (3 * t) (3 * k) := (Nat.gcd_mul_left 3 t k).symm
      rw [← ht, ← hk, hw_gcd] at this; omega
    have ht_odd : Nat.Coprime t 2 := by
      obtain ⟨r, hr⟩ := hw_odd
      exact Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega))
    exact Nat.Coprime.mul_right ht_odd htk
  have hG0_adj : ∀ a b : Fin M, G0.Adj (phi a) (phi b) →
      (b.1 = (a.1 + 1) % M ∧ a.1 ≠ 0 ∧ a.1 ≠ w ∧ a.1 ≠ w + 1 ∧ a.1 ≠ 2 * w + 1) ∨
      (b.1 = (a.1 + w) % M ∧ (a.1 = 0 ∨ a.1 = 1 ∨ a.1 = w + 1 ∨ a.1 = w + 2)) ∨
      (a.1 = (b.1 + 1) % M ∧ b.1 ≠ 0 ∧ b.1 ≠ w ∧ b.1 ≠ w + 1 ∧ b.1 ≠ 2 * w + 1) ∨
      (a.1 = (b.1 + w) % M ∧ (b.1 = 0 ∨ b.1 = 1 ∨ b.1 = w + 1 ∨ b.1 = w + 2)) := by
    intro a b hab
    obtain ⟨i, j, hij, hi, hj⟩ := (SimpleGraph.map_adj _ _ _ _).1 hab
    have hia : diagF0 M w h2w i = a := phi.injective hi
    have hjb : diagF0 M w h2w j = b := phi.injective hj
    have hd := diagF0_adj_step hw_ge h2w hij
    rw [hia, hjb] at hd
    rcases hd with (h | h) | (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hG1_adj : ∀ a b : Fin M, G1.Adj (phi a) (phi b) →
      (b.1 = (a.1 + 1) % M ∧ (a.1 = 0 ∨ a.1 = w ∨ a.1 = w + 1 ∨ a.1 = 2 * w + 1)) ∨
      (b.1 = (a.1 + w) % M ∧ a.1 ≠ 0 ∧ a.1 ≠ 1 ∧ a.1 ≠ w + 1 ∧ a.1 ≠ w + 2) ∨
      (a.1 = (b.1 + 1) % M ∧ (b.1 = 0 ∨ b.1 = w ∨ b.1 = w + 1 ∨ b.1 = 2 * w + 1)) ∨
      (a.1 = (b.1 + w) % M ∧ b.1 ≠ 0 ∧ b.1 ≠ 1 ∧ b.1 ≠ w + 1 ∧ b.1 ≠ w + 2) := by
    intro a b hab
    obtain ⟨i, j, hij, hi, hj⟩ := (SimpleGraph.map_adj _ _ _ _).1 hab
    have hia : diagF1 M w hM_pos (by omega) i = a := phi.injective hi
    have hjb : diagF1 M w hM_pos (by omega) j = b := phi.injective hj
    have hd := diagF1_adj_step hM3 hw3 hw_cop hM_pos hw_ge h2w hij
    rw [hia, hjb] at hd
    rcases hd with (h | h) | (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hdis : Disjoint (D 0) (D 1) := by
    have hmod_inj : ∀ (p q s : ℕ), p < M → q < M → s < M →
        p = (q + s) % M → q = (p + s) % M → s = 0 ∨ 2 * s = M := by
      intro p q s hp hq hs h1 h2
      have h3 : (q + 2 * s) % M = q := by
        calc (q + 2 * s) % M
            = ((q + s) + s) % M := by rw [show q + 2 * s = (q + s) + s by ring]
          _ = ((q + s) % M + s % M) % M := Nat.add_mod _ _ _
          _ = (p + s % M) % M := by rw [← h1]
          _ = (p + s) % M := by rw [Nat.mod_eq_of_lt hs]
          _ = q := h2.symm
      by_cases hlt : q + 2 * s < M
      · have h3' : q + 2 * s = q := by rwa [Nat.mod_eq_of_lt hlt] at h3
        left; omega
      · by_cases hlt2 : q + 2 * s - M < M
        · have h3' : q + 2 * s - M = q := by
            rw [show q + 2 * s = M + (q + 2 * s - M) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt hlt2] at h3
            exact h3
          right; omega
        · have hlt3 : q + 2 * s - 2 * M < M := by omega
          have h3' : q + 2 * s - 2 * M = q := by
            rw [show q + 2 * s = (q + 2 * s - 2 * M) + M * 2 by omega,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt3] at h3
            exact h3
          omega
    have hmod_1w : ∀ (p q : ℕ), p < M → q < M →
        p = (q + 1) % M → p = (q + w) % M → False := by
      intro p q _ hq h1 h2
      have h3 : (q + 1) % M = (q + w) % M := h1.symm.trans h2
      have h4 : ((q + 1 : ℕ) : ZMod M) = ((q + w : ℕ) : ZMod M) := by
        rw [← ZMod.natCast_mod (q + 1) M, h3, ZMod.natCast_mod]
      have h5 : (1 : ZMod M) = (w : ZMod M) := by push_cast at h4; linear_combination h4
      have h6 := congrArg ZMod.val h5
      rw [ZMod.val_one_eq_one_mod, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt (by omega : w < M)] at h6
      omega
    have hmod_1w_opp : ∀ (p q : ℕ), p < M → q < M →
        p = (q + 1) % M → q = (p + w) % M → False := by
      intro p q _ _ h1 h2
      have h3 : (p + w + 1) % M = p := by
        rw [Nat.add_mod (p + w) 1 M, ← h2, Nat.mod_eq_of_lt (by omega : 1 < M), ← h1]
      have h4 : ((p + (w + 1) : ℕ) : ZMod M) = (p : ZMod M) := by
        rw [← ZMod.natCast_mod (p + (w + 1)) M, show p + (w + 1) = p + w + 1 by ring, h3]
      have h5 : ((w + 1 : ℕ) : ZMod M) = 0 := by
        rw [Nat.cast_add] at h4; exact add_eq_left.1 h4
      have h6 := congrArg ZMod.val h5
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : w + 1 < M), ZMod.val_zero] at h6
      omega
    have hmod_eq_s : ∀ (p q p' s : ℕ), p < M → q < M → p' < M →
        p = (q + s) % M → p' = (q + s) % M → p = p' := fun _ _ _ _ _ _ _ h1 h2 => h1.trans h2.symm
    have hmod_cancel : ∀ (p q q' s : ℕ), p < M → q < M → q' < M → s < M →
        p = (q + s) % M → p = (q' + s) % M → q = q' := by
      intro p q q' s _ hq hq' _ h1 h2
      have h3 : ((q + s : ℕ) : ZMod M) = ((q' + s : ℕ) : ZMod M) := by
        rw [← ZMod.natCast_mod (q + s) M, ← h1, h2, ZMod.natCast_mod]
      have h4 : (q : ZMod M) = (q' : ZMod M) := by push_cast at h3; linear_combination h3
      have h5 := congrArg ZMod.val h4
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq'] at h5
    rw [SimpleGraph.disjoint_left]
    intro x y h1 h0
    obtain ⟨a, rfl⟩ := phi.surjective x
    obtain ⟨b, rfl⟩ := phi.surjective y
    have ha := a.2; have hb := b.2
    rcases hG1_adj a b h1 with ⟨h1b, h1c⟩ | ⟨h1b, h1c⟩ | ⟨h1a, h1c⟩ | ⟨h1a, h1c⟩ <;>
    rcases hG0_adj a b h0 with ⟨h0b, h0c⟩ | ⟨h0b, h0c⟩ | ⟨h0a, h0c⟩ | ⟨h0a, h0c⟩
    · rcases h1c with h | h | h | h <;> exact absurd h (by
        rcases h0c with ⟨n0, nw, nw1, n2w1⟩; omega)
    · exact hmod_1w b.1 a.1 hb ha h1b h0b
    · have := hmod_inj b.1 a.1 1 hb ha (by omega) h1b h0a; omega
    · exact hmod_1w_opp b.1 a.1 hb ha h1b h0a
    · exact hmod_1w b.1 a.1 hb ha h0b h1b
    · rcases h0c with h | h | h | h <;> exact absurd h (by
        rcases h1c with ⟨n0, n1, nw1, nw2⟩; omega)
    · exact hmod_1w_opp a.1 b.1 ha hb h0a h1b
    · have := hmod_inj b.1 a.1 w hb ha (by omega) h1b h0a; omega
    · have := hmod_inj a.1 b.1 1 ha hb (by omega) h1a h0b; omega
    · exact hmod_1w_opp a.1 b.1 ha hb h1a h0b
    · rcases h1c with h | h | h | h <;> exact absurd h (by
        rcases h0c with ⟨n0, nw, nw1, n2w1⟩; omega)
    · exact hmod_1w a.1 b.1 ha hb h1a h0a
    · exact hmod_1w_opp b.1 a.1 hb ha h0b h1a
    · have := hmod_inj a.1 b.1 w ha hb (by omega) h1a h0b; omega
    · exact hmod_1w a.1 b.1 ha hb h0a h1a
    · rcases h0c with h | h | h | h <;> exact absurd h (by
        rcases h1c with ⟨n0, n1, nw1, nw2⟩; omega)
  have hcard_le6 : ∀ (a₁ a₂ a₃ a₄ a₅ a₆ : A),
      ({a₁, a₂, a₃, a₄, a₅, a₆} : Finset A).card ≤ 6 := fun a₁ a₂ a₃ a₄ a₅ a₆ =>
    calc ({a₁, a₂, a₃, a₄, a₅, a₆} : Finset A).card
        ≤ ({a₂, a₃, a₄, a₅, a₆} : Finset A).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({a₃, a₄, a₅, a₆} : Finset A).card + 2 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ ({a₄, a₅, a₆} : Finset A).card + 3 := Nat.add_le_add_right (Finset.card_insert_le _ _) 2
      _ ≤ ({a₅, a₆} : Finset A).card + 4 := Nat.add_le_add_right (Finset.card_insert_le _ _) 3
      _ ≤ ({a₆} : Finset A).card + 5 := Nat.add_le_add_right (Finset.card_insert_le _ _) 4
      _ = 6 := by simp
  have hv_diff : ∀ s : ℤ, (s : ZMod M) = (w : ZMod M) ∨ (s : ZMod M) = -(w : ZMod M) →
      (s • u' = v ∨ s • u' = -v) := fun s hs => by
    rcases hs with hs | hs
    · have hd : (M : ℤ) ∣ s - w :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 (by push_cast; exact sub_eq_zero.2 hs)
      have he : s • u' = (w : ℤ) • u' := sub_eq_zero.1 (by rw [← sub_smul]; exact (hu'_dvd _).2 hd)
      rcases hv_eq' with h | h
      · exact Or.inl (he.trans h.symm)
      · exact Or.inr (by rw [he, h, neg_neg])
    · have hd : (M : ℤ) ∣ s + w :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 (by push_cast; linear_combination hs)
      have he : s • u' = -((w : ℤ) • u') :=
        sub_eq_zero.1 (by rw [sub_neg_eq_add, ← add_smul]; exact (hu'_dvd _).2 hd)
      rcases hv_eq' with h | h
      · exact Or.inr (by rw [he, h])
      · exact Or.inl (he.trans h.symm)
  have h1_diff : ∀ s : ℤ, (s : ZMod M) = 1 → s • u' = u' := fun s hs => by
    have hd : (M : ℤ) ∣ s - 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 (by push_cast; exact sub_eq_zero.2 hs)
    exact sub_eq_zero.1 (by
      have := (hu'_dvd (s - 1)).2 hd
      rwa [sub_smul, one_smul] at this)
  have hmod_step : ∀ (c d s : ℕ), c = (d + s) % M →
      (((c : ℤ) - (d : ℤ) : ℤ) : ZMod M) = (s : ZMod M) := fun c d s h => by
    have h1 : (c : ZMod M) = ((d + s : ℕ) : ZMod M) := by
      rw [← ZMod.natCast_mod c M, show c % M = (d + s) % M by rw [h, Nat.mod_mod], ZMod.natCast_mod]
    push_cast at h1 ⊢; linear_combination h1
  have hstep_D_to_S : ∀ r (i j : Fin M), (D r).Adj (phi i) (phi j) →
      (phi j : A) - (phi i : A) = u' ∨ (phi j : A) - (phi i : A) = -u' ∨
      (phi j : A) - (phi i : A) = v ∨ (phi j : A) - (phi i : A) = -v := by
    intro r i j hr
    rw [show (phi j : A) - (phi i : A) = ((j.1 : ℤ) - (i.1 : ℤ)) • u' by simp [phi, sub_smul]]
    fin_cases r
    · rcases hG1_adj i j hr with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · left; exact h1_diff _ (by simpa using hmod_step j.1 i.1 1 h)
      · exact Or.inr (Or.inr (hv_diff _ (Or.inl (hmod_step j.1 i.1 w h))))
      · right; left
        have := h1_diff (-((j.1 : ℤ) - i.1)) (by
          have h' := hmod_step i.1 j.1 1 h; push_cast at h' ⊢; linear_combination h')
        rw [neg_smul] at this
        have h2 := congrArg Neg.neg this
        rwa [neg_neg] at h2
      · exact Or.inr (Or.inr (hv_diff _ (Or.inr (by
          have h' := hmod_step i.1 j.1 w h; push_cast at h' ⊢; linear_combination -h'))))
    · rcases hG0_adj i j hr with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · left; exact h1_diff _ (by simpa using hmod_step j.1 i.1 1 h)
      · exact Or.inr (Or.inr (hv_diff _ (Or.inl (hmod_step j.1 i.1 w h))))
      · right; left
        have := h1_diff (-((j.1 : ℤ) - i.1)) (by
          have h' := hmod_step i.1 j.1 1 h; push_cast at h' ⊢; linear_combination h')
        rw [neg_smul] at this
        have h2 := congrArg Neg.neg this
        rwa [neg_neg] at h2
      · exact Or.inr (Or.inr (hv_diff _ (Or.inr (by
          have h' := hmod_step i.1 j.1 w h; push_cast at h' ⊢; linear_combination -h'))))
  have hneq_y : u' ≠ y ∧ u' ≠ -y ∧ v ≠ y ∧ v ≠ -y := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have hu_pm : u = y ∨ u = -y := by
        rcases hu'_eq with h' | h'
        · exact Or.inl (h'.symm.trans h)
        · exact Or.inr (neg_eq_iff_eq_neg.1 (h'.symm.trans h))
      have hsub' : S ⊆ {y, -y, z, -z, v, -v} := fun x hx => by
        rw [hS] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hu_pm with rfl | rfl <;>
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have := (Finset.card_le_card hsub').trans (hcard_le6 y (-y) z (-z) v (-v)); omega
    · have hu_pm : u = -y ∨ u = y := by
        rcases hu'_eq with h' | h'
        · exact Or.inl (h'.symm.trans h)
        · exact Or.inr (neg_injective (h'.symm.trans h))
      have hsub' : S ⊆ {y, -y, z, -z, v, -v} := fun x hx => by
        rw [hS] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hu_pm with rfl | rfl <;>
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have := (Finset.card_le_card hsub').trans (hcard_le6 y (-y) z (-z) v (-v)); omega
    · have hsub' : S ⊆ {y, -y, z, -z, u, -u} := fun x hx => by
        rw [hS] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rw [h] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have := (Finset.card_le_card hsub').trans (hcard_le6 y (-y) z (-z) u (-u)); omega
    · have hsub' : S ⊆ {y, -y, z, -z, u, -u} := fun x hx => by
        rw [hS] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rw [h] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have := (Finset.card_le_card hsub').trans (hcard_le6 y (-y) z (-z) u (-u)); omega
  have hstep : ∀ r x x', (D r).Adj x x' → (x' : A) - x ≠ y := by
    intro r x x' hxx' heq
    obtain ⟨i, rfl⟩ := phi.surjective x
    obtain ⟨j, rfl⟩ := phi.surjective x'
    rcases hstep_D_to_S r i j hxx' with h | h | h | h
    · exact hneq_y.1 (h.symm.trans heq)
    · exact hneq_y.2.1 (neg_eq_iff_eq_neg.1 (h.symm.trans heq))
    · exact hneq_y.2.2.1 (h.symm.trans heq)
    · exact hneq_y.2.2.2 (neg_eq_iff_eq_neg.1 (h.symm.trans heq))
  have hpair : ∃ (a a₂ p p₂ : E) (α α₂ π π₂ : ℤ),
      (D 0).Adj a a₂ ∧ (D 1).Adj p p₂ ∧ (a : A) = α • y ∧
      (a₂ : A) = α₂ • y ∧ (p : A) = π • y ∧ (p₂ : A) = π₂ • y ∧
      ¬ (g : ℤ) ∣ α₂ - α ∧ (g : ℤ) ∣ π - α ∧ ¬ (M : ℤ) ∣ π - α ∧ ¬ (M : ℤ) ∣ π₂ - α ∧
      ((π₂ - π) % g = 0 ∨ ((α₂ - α) % g + (π₂ - π) % g) % 2 = 1) ∧
      (∀ n : ℤ, 0 ≤ n → n ≤ g - 2 → ¬ (M : ℤ) ∣ α + 1 + n - α₂) ∧
      (∀ n : ℤ, 0 ≤ n → n ≤ g - 2 → ¬ (M : ℤ) ∣ α + 1 + n - π₂) := by
    have hnu_odd : Odd nu := by
      by_contra hnot
      rw [Int.not_odd_iff_even] at hnot
      obtain ⟨k, hk⟩ := hnot
      have hy_in : y ∈ AddSubgroup.zmultiples (y + y) := by
        have : E ≤ AddSubgroup.zmultiples (y + y) := by
          rw [← hgenu', AddSubgroup.zmultiples_le]
          exact ⟨k, by
            change k • (y + y) = u'
            rw [hnu_eq, hk, zsmul_add, add_smul]⟩
        exact this (AddSubgroup.mem_zmultiples y)
      obtain ⟨m, hm⟩ := hy_in
      have hm' : m • (y + y) = y := hm
      have hd : (M : ℤ) ∣ 2 * m - 1 := (hy_dvd _).1 (by
        have h2m : (2 * m) • y = y := by rw [mul_comm, mul_smul, two_zsmul, hm']
        rw [sub_smul, one_smul, h2m, sub_self])
      obtain ⟨q, hq⟩ := hd
      have hMq : (M : ℤ) = 2 * (g : ℤ) := by exact_mod_cast hM_eq
      rw [hMq] at hq
      have h2_eq : 2 * (m - (g : ℤ) * q) = 1 := by linarith
      omega
    have hg_even_u : g • u' = g • y := by
      obtain ⟨t, ht⟩ := hnu_odd
      rw [show (g : ℕ) • u' = (g : ℤ) • u' from (natCast_zsmul u' g).symm,
          show (g : ℕ) • y = (g : ℤ) • y from (natCast_zsmul y g).symm,
          hnu_eq, ← mul_smul, ht]
      exact sub_eq_zero.1 (by
        have hMq : (M : ℤ) = 2 * (g : ℤ) := by exact_mod_cast hM_eq
        rw [← sub_smul, show (g : ℤ) * (2 * t + 1) - g = (M : ℤ) * t by rw [hMq]; ring]
        exact (hy_dvd _).2 ⟨t, rfl⟩)
    have h01_G1 : G1.Adj (phi ⟨1, by omega⟩) (phi ⟨0, by omega⟩) := by
      refine (SimpleGraph.map_adj _ _ _ _).2 ⟨⟨M - 1, by omega⟩, ⟨0, by omega⟩, ?_, ?_, ?_⟩
      · rw [cycleGraph_adj_nat' hM3_ge]; left
        rw [show M - 1 + 1 = M by omega, Nat.mod_self]
      · apply congrArg phi; apply Fin.ext
        change (diagF1 M w hM_pos (by omega) ⟨M - 1, by omega⟩).1 = 1
        rw [diagF1_val]
        set m := M / 3
        have hm_eq : M = 3 * m := by obtain ⟨k, hk⟩ := hM3; omega
        simp only [show ¬ M - 1 < m by omega, show ¬ M - 1 = m by omega,
          show ¬ M - 1 ≤ 2 * m by omega, ↓reduceIte]
        have hmw : ((m * w : ℕ) : ZMod M) = 0 := by
          obtain ⟨t, ht⟩ := hw3
          exact (ZMod.natCast_eq_zero_iff (m * w) M).2 ⟨t, by rw [hm_eq, ht]; ring⟩
        have hsub : (M - 1 - (2 * m + 1)) * w + 2 * w = m * w := by
          have : M - 1 - (2 * m + 1) + 2 = m := by omega
          rw [show (M - 1 - (2 * m + 1)) * w + 2 * w = (M - 1 - (2 * m + 1) + 2) * w by ring, this]
        have he : (((M - 1 - (2 * m + 1)) * w : ℕ) : ZMod M) + 2 * (w : ZMod M) = 0 := by
          rw [show (2 : ZMod M) * (w : ZMod M) = ((2 * w : ℕ) : ZMod M) by push_cast; ring,
            ← Nat.cast_add, hsub, hmw]
        have hz : (((2 * w + 1 : ℤ) : ZMod M) + ((((M - 1 - (2 * m + 1)) * w : ℕ) : ℤ) : ZMod M)) = (1 : ZMod M) := by
          rw [Int.cast_natCast, show (((2 * w + 1 : ℤ) : ZMod M)) = 2 * (w : ZMod M) + 1 by push_cast; ring]
          linear_combination he
        change (((2 * w + 1 : ℤ) : ZMod M) + ((((M - 1 - (2 * m + 1)) * w : ℕ) : ℤ) : ZMod M)).val = 1
        rw [hz, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < M)]
      · apply congrArg phi; apply Fin.ext
        change (diagF1 M w hM_pos (by omega) ⟨0, hM_pos⟩).1 = 0
        rw [diagF1_val]
        simp [show 0 < M / 3 by obtain ⟨k, hk⟩ := hM3; omega]
    have hgg_G0 : G0.Adj (phi ⟨g + 1, by omega⟩) (phi ⟨g + 2, by omega⟩) := by
      have hg_odd := Nat.odd_iff.1 odd
      have hw_o := Nat.odd_iff.1 hw_odd
      refine (SimpleGraph.map_adj _ _ _ _).2 ⟨diagF0 M w h2w ⟨g + 1, by omega⟩, diagF0 M w h2w ⟨g + 2, by omega⟩, ?_,
        congrArg phi (diagF0_invol h2w ⟨g + 1, by omega⟩),
        congrArg phi (diagF0_invol h2w ⟨g + 2, by omega⟩)⟩
      rw [cycleGraph_adj_nat' hM3_ge, diagF0_val, diagF0_val]
      dsimp only
      by_cases c1 : g + 1 ≤ w
      · right
        rw [ite_eq_right (by omega : ¬ g + 1 = 0), ite_eq_left c1,
          ite_eq_right (by omega : ¬ g + 2 = 0), ite_eq_left (by omega : g + 2 ≤ w)]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      by_cases c2 : g + 1 ≤ 2 * w + 1
      · right
        rw [ite_eq_right (by omega : ¬ g + 1 = 0), ite_eq_right c1,
          ite_eq_right (by omega : ¬ g + 1 = w + 1), ite_eq_left c2,
          ite_eq_right (by omega : ¬ g + 2 = 0), ite_eq_right (by omega : ¬ g + 2 ≤ w),
          ite_eq_right (by omega : ¬ g + 2 = w + 1), ite_eq_left (by omega : g + 2 ≤ 2 * w + 1)]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · left
        rw [ite_eq_right (by omega : ¬ g + 1 = 0), ite_eq_right c1,
          ite_eq_right (by omega : ¬ g + 1 = w + 1), ite_eq_right c2,
          ite_eq_right (by omega : ¬ g + 2 = 0), ite_eq_right (by omega : ¬ g + 2 ≤ w),
          ite_eq_right (by omega : ¬ g + 2 = w + 1), ite_eq_right (by omega : ¬ g + 2 ≤ 2 * w + 1)]
        rw [Nat.mod_eq_of_lt (by omega)]
    refine ⟨phi ⟨1, by omega⟩, phi ⟨0, by omega⟩,
      phi ⟨g + 1, by omega⟩, phi ⟨g + 2, by omega⟩,
      nu, 0, g + nu, g + 2 * nu,
      h01_G1, hgg_G0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [phi, hnu_eq]
    · simp [phi]
    · change ((g + 1 : ℕ) : ℤ) • u' = (g + nu) • y
      have hg_z : (g : ℤ) • u' = (g : ℤ) • y := by
        simpa [natCast_zsmul] using hg_even_u
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, hg_z, hnu_eq, add_smul]
    · change ((g + 2 : ℕ) : ℤ) • u' = (g + 2 * nu) • y
      have hg_z : (g : ℤ) • u' = (g : ℤ) • y := by
        simpa [natCast_zsmul] using hg_even_u
      rw [Nat.cast_add, show (2 : ℕ) = 1 + 1 from rfl, Nat.cast_add, Nat.cast_one,
        add_smul, add_smul, one_smul, hg_z, hnu_eq, add_smul, two_mul, add_smul]
    · intro hd
      have hd' : (g : ℤ) ∣ nu := dvd_neg.1 (by simpa using hd)
      have := Int.le_of_dvd (by omega : 0 < nu) hd'; omega
    · exact ⟨1, by ring⟩
    · intro hd
      have hd' : (M : ℤ) ∣ (g : ℤ) := by rwa [show g + nu - nu = (g : ℤ) by ring] at hd
      have := Int.le_of_dvd (by omega : 0 < (g : ℤ)) hd'; omega
    · intro hd
      have hd' : (M : ℤ) ∣ (g : ℤ) + nu := by rwa [show g + 2 * nu - nu = (g : ℤ) + nu by ring] at hd
      have := Int.le_of_dvd (by omega : 0 < (g : ℤ) + nu) hd'; omega
    · right
      have h1 : (0 - nu) % (g : ℤ) = (g : ℤ) - nu := by
        rw [zero_sub, show -nu = (g : ℤ) - nu - (g : ℤ) by ring,
          Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      have h2 : (g + 2 * nu - (g + nu)) % (g : ℤ) = nu := by
        rw [show g + 2 * nu - (g + nu) = nu by ring, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [h1, h2, show (g : ℤ) - nu + nu = (g : ℤ) by ring]
      exact_mod_cast Nat.odd_iff.1 odd
    · intro n hn1 hn2 hd
      have hd' : (M : ℤ) ∣ nu + 1 + n := by simpa using hd
      have := Int.le_of_dvd (by omega : 0 < nu + 1 + n) hd'; omega
    · intro n hn1 hn2 hd
      have hpos : 0 < (g : ℤ) + nu - (n + 1) := by omega
      have hd' : (M : ℤ) ∣ (g : ℤ) + nu - (n + 1) := by
        have h1 : (M : ℤ) ∣ -(nu + 1 + n - (g + 2 * nu)) := dvd_neg.2 hd
        rwa [show -(nu + 1 + n - (g + 2 * nu)) = (g : ℤ) + nu - (n + 1) by ring] at h1
      have hle := Int.le_of_dvd hpos hd'
      omega
  have hG : ∀ x x' : A, (circulantGraph (S : Set A)).Adj x x' ↔
      (∃ r, (TwoTourStep.double z (D r)).Adj x x') ∨
      (circulantGraph {y}).Adj x x' ∨ (circulantGraph {z}).Adj x x' := by
    intro x x'
    have hmem_S : ∀ d : A, d ∈ S ↔
        d = y ∨ d = -y ∨ d = z ∨ d = -z ∨ d = u' ∨ d = -u' ∨ d = v ∨ d = -v := by
      intro d; rw [hS]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hu'_eq with rfl | rfl
      · rfl
      · constructor <;> intro h <;> rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hE_iff : ∀ a b : A,
        (∃ r, (TwoTourStep.double z (D r)).Adj a b) ↔
        b - a = u' ∨ b - a = -u' ∨ b - a = v ∨ b - a = -v := by
      intro a b
      have hstep_D : ∀ e1 e2 : E,
          (∃ r, (D r).Adj e1 e2) ↔
          (e2 : A) - e1 = u' ∨ (e2 : A) - e1 = -u' ∨ (e2 : A) - e1 = v ∨ (e2 : A) - e1 = -v := by
        intro e1 e2
        obtain ⟨i, rfl⟩ := phi.surjective e1
        obtain ⟨j, rfl⟩ := phi.surjective e2
        refine ⟨fun ⟨r, hr⟩ => hstep_D_to_S r i j hr, fun hd => ?_⟩
        let Cay : SimpleGraph E :=
          { Adj := fun p q => (q : A) - p = u' ∨ (q : A) - p = -u' ∨ (q : A) - p = v ∨ (q : A) - p = -v
            symm := ⟨fun p q h => by
              rcases h with h | h | h | h
              · exact Or.inr (Or.inl (by rw [← h]; abel))
              · exact Or.inl (by rw [← neg_sub (q : A) (p : A), h, neg_neg])
              · exact Or.inr (Or.inr (Or.inr (by rw [← h]; abel)))
              · exact Or.inr (Or.inr (Or.inl (by rw [← neg_sub (q : A) (p : A), h, neg_neg])))⟩
            loopless := ⟨fun p h => by
              rw [sub_self] at h
              rcases h with h | h | h | h
              · exact zero (by
                  rcases hu'_eq with rfl | rfl
                  · exact h ▸ hu
                  · have h0 : u = 0 := neg_eq_zero.1 h.symm; exact h0 ▸ hu)
              · have h' := neg_eq_zero.1 h.symm
                exact zero (by
                  rcases hu'_eq with rfl | rfl
                  · exact h' ▸ hu
                  · exact neg_eq_zero.1 h' ▸ hu)
              · exact zero (h ▸ hv)
              · exact zero (neg_eq_zero.1 h.symm ▸ hv)⟩ }
        have hsub_D : ∀ r, D r ≤ Cay := fun r p q hpq => by
          obtain ⟨p', rfl⟩ := phi.surjective p
          obtain ⟨q', rfl⟩ := phi.surjective q
          exact hstep_D_to_S r p' q' hpq
        have hu_memE : u' ∈ E := hgenu' ▸ AddSubgroup.mem_zmultiples u'
        have hv_mem : v ∈ E := by
          rcases hv_eq' with h | h <;> rw [h]
          · exact E.zsmul_mem hu_memE _
          · exact E.neg_mem (E.zsmul_mem hu_memE _)
        have hcard_cay : (Cay.neighborSet (phi i)).encard ≤ 4 := by
          let T : Finset E :=
            {⟨(phi i : A) + u', E.add_mem (phi i).2 hu_memE⟩,
             ⟨(phi i : A) - u', E.sub_mem (phi i).2 hu_memE⟩,
             ⟨(phi i : A) + v, E.add_mem (phi i).2 hv_mem⟩,
             ⟨(phi i : A) - v, E.sub_mem (phi i).2 hv_mem⟩}
          have hsubT : Cay.neighborSet (phi i) ⊆ (T : Set E) := fun q hq => by
            simp only [SimpleGraph.mem_neighborSet, Cay, Finset.mem_coe, T,
              Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hq ⊢
            rcases hq with h | h | h | h
            · left; exact eq_add_of_sub_eq' h
            · right; left; exact eq_sub_of_add_eq (by
                have := congrArg (· + (phi i : A)) h
                rw [sub_add_cancel] at this
                rw [this]; abel)
            · right; right; left; exact eq_add_of_sub_eq' h
            · right; right; right; exact eq_sub_of_add_eq (by
                have := congrArg (· + (phi i : A)) h
                rw [sub_add_cancel] at this
                rw [this]; abel)
          have hTcard : T.card ≤ 4 :=
            calc T.card ≤ _ + 1 := Finset.card_insert_le _ _
              _ ≤ _ + 2 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
              _ ≤ _ + 3 := Nat.add_le_add_right (Finset.card_insert_le _ _) 2
              _ = 4 := by simp
          calc (Cay.neighborSet (phi i)).encard
              ≤ (T : Set E).encard := Set.encard_le_encard hsubT
            _ = (T.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard T
            _ ≤ 4 := by exact_mod_cast hTcard
        have hdis_nb : Disjoint ((D 0).neighborSet (phi i)) ((D 1).neighborSet (phi i)) :=
          Set.disjoint_left.2 fun q h0 h1 => by
            have h0' : (D 0).Adj (phi i) q := h0
            have h1' : (D 1).Adj (phi i) q := h1
            exact (SimpleGraph.disjoint_left.1 hdis) (phi i) q h0' h1'
        have hunion_sub : (D 0).neighborSet (phi i) ∪ (D 1).neighborSet (phi i) ⊆
            Cay.neighborSet (phi i) :=
          Set.union_subset (fun q hq => hsub_D 0 hq) (fun q hq => hsub_D 1 hq)
        have hcard_union : ((D 0).neighborSet (phi i) ∪ (D 1).neighborSet (phi i)).encard = 4 := by
          rw [Set.encard_union_eq hdis_nb, hdeg 0, hdeg 1]; norm_num
        have hEq_nb : (D 0).neighborSet (phi i) ∪ (D 1).neighborSet (phi i) =
            Cay.neighborSet (phi i) :=
          (Set.toFinite _).eq_of_subset_of_encard_le hunion_sub (by rw [hcard_union]; exact hcard_cay)
        have hmem_u : phi j ∈ Cay.neighborSet (phi i) := hd
        rw [← hEq_nb] at hmem_u
        exact hmem_u.elim (fun h0 => ⟨0, h0⟩) (fun h1 => ⟨1, h1⟩)
      have hcov : ∀ c : A, c ∈ E ∨ c - z ∈ E := fun c => by
        by_cases h : c ∈ E
        · exact Or.inl h
        · refine Or.inr ?_
          rw [sub_eq_add_neg, AddSubgroup.add_mem_iff_of_index_two two, neg_mem_iff]
          tauto
      have hD_double : ∀ (p q : A),
          (∃ r, (TwoTourStep.double z (D r)).Adj p q) ↔
          (∃ (e1 e2 : E), (∃ r, (D r).Adj e1 e2) ∧
            ((p = e1 ∧ q = e2) ∨ (p = (e1 : A) + z ∧ q = (e2 : A) + z))) := fun p q => by
        constructor
        · rintro ⟨r, e1, e2, hr, h1 | h1⟩
          · exact ⟨e1, e2, ⟨r, hr⟩, Or.inl h1⟩
          · exact ⟨e1, e2, ⟨r, hr⟩, Or.inr h1⟩
        · rintro ⟨e1, e2, ⟨r, hr⟩, h1 | h1⟩
          · exact ⟨r, e1, e2, hr, Or.inl h1⟩
          · exact ⟨r, e1, e2, hr, Or.inr h1⟩
      constructor
      · intro h
        obtain ⟨e1, e2, hd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hD_double a b).1 h
        · exact (hstep_D e1 e2).1 hd
        · have := (hstep_D e1 e2).1 hd
          rwa [show ((e2 : A) + z) - ((e1 : A) + z) = (e2 : A) - e1 by abel]
      · intro h
        have hu_memE : u' ∈ E := hgenu' ▸ AddSubgroup.mem_zmultiples u'
        have hv_memE : v ∈ E := by
          rcases hv_eq' with h' | h' <;> rw [h']
          · exact E.zsmul_mem hu_memE _
          · exact E.neg_mem (E.zsmul_mem hu_memE _)
        have hstep_E : ∀ d : A, (d = u' ∨ d = -u' ∨ d = v ∨ d = -v) → d ∈ E := by
          rintro d (rfl | rfl | rfl | rfl)
          · exact hu_memE
          · exact E.neg_mem hu_memE
          · exact hv_memE
          · exact E.neg_mem hv_memE
        rcases hcov a with ha | ha
        · have hb : b ∈ E := by simpa using E.add_mem (hstep_E (b - a) h) ha
          exact (hD_double a b).2 ⟨⟨a, ha⟩, ⟨b, hb⟩, (hstep_D ⟨a, ha⟩ ⟨b, hb⟩).2 h, Or.inl ⟨rfl, rfl⟩⟩
        · have hb : b - z ∈ E := by
            have := E.add_mem (hstep_E (b - a) h) ha
            rwa [show (b - a) + (a - z) = b - z by abel] at this
          exact (hD_double a b).2 ⟨⟨a - z, ha⟩, ⟨b - z, hb⟩,
            (hstep_D ⟨a - z, ha⟩ ⟨b - z, hb⟩).2 (by simpa [sub_sub_sub_cancel_right] using h),
            Or.inr ⟨by dsimp; abel, by dsimp; abel⟩⟩
    rw [circulantGraph_adj]
    have hne_step : ∀ {d : A}, (d = y ∨ d = -y ∨ d = z ∨ d = -z ∨
        d = u' ∨ d = -u' ∨ d = v ∨ d = -v) → d ≠ 0 := fun hd h0 => by
      subst h0
      exact zero ((hmem_S 0).2 hd)
    constructor
    · rintro ⟨hne, hx | hx⟩
      · have hx' : x' - x ∈ S := by
          have := _neg _ hx; rwa [neg_sub] at this
        rcases (hmem_S _).1 hx' with h | h | h | h | h | h | h | h
        · exact Or.inr (Or.inl (by rw [circulantGraph_adj]; exact ⟨hne, Or.inr h⟩))
        · exact Or.inr (Or.inl (by rw [circulantGraph_adj]; exact ⟨hne, Or.inl (by rwa [← neg_eq_iff_eq_neg, neg_sub] at h)⟩))
        · exact Or.inr (Or.inr (by rw [circulantGraph_adj]; exact ⟨hne, Or.inr h⟩))
        · exact Or.inr (Or.inr (by rw [circulantGraph_adj]; exact ⟨hne, Or.inl (by rwa [← neg_eq_iff_eq_neg, neg_sub] at h)⟩))
        · exact Or.inl ((hE_iff x x').2 (Or.inl h))
        · exact Or.inl ((hE_iff x x').2 (Or.inr (Or.inl h)))
        · exact Or.inl ((hE_iff x x').2 (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inl ((hE_iff x x').2 (Or.inr (Or.inr (Or.inr h))))
      · rcases (hmem_S _).1 hx with h | h | h | h | h | h | h | h
        · exact Or.inr (Or.inl (by rw [circulantGraph_adj]; exact ⟨hne, Or.inr h⟩))
        · exact Or.inr (Or.inl (by rw [circulantGraph_adj]; exact ⟨hne, Or.inl (by rwa [← neg_eq_iff_eq_neg, neg_sub] at h)⟩))
        · exact Or.inr (Or.inr (by rw [circulantGraph_adj]; exact ⟨hne, Or.inr h⟩))
        · exact Or.inr (Or.inr (by rw [circulantGraph_adj]; exact ⟨hne, Or.inl (by rwa [← neg_eq_iff_eq_neg, neg_sub] at h)⟩))
        · exact Or.inl ((hE_iff x x').2 (Or.inl h))
        · exact Or.inl ((hE_iff x x').2 (Or.inr (Or.inl h)))
        · exact Or.inl ((hE_iff x x').2 (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inl ((hE_iff x x').2 (Or.inr (Or.inr (Or.inr h))))
    · rintro (h | h | h)
      · have hd := (hE_iff x x').1 h
        have hne : x ≠ x' := fun he => by
          subst he; rw [sub_self] at hd
          rcases hd with h' | h' | h' | h'
          · exact hne_step (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))) rfl
          · exact hne_step (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))) rfl
          · exact hne_step (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))))) rfl
          · exact hne_step (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))))) rfl
        exact ⟨hne, Or.inr ((hmem_S _).2 (Or.inr (Or.inr (Or.inr (Or.inr hd)))))⟩
      · rw [circulantGraph_adj] at h
        refine ⟨h.1, ?_⟩
        rcases h.2 with hy1 | hy1
        · exact Or.inl ((hmem_S _).2 (Or.inl (by simpa using hy1)))
        · exact Or.inr ((hmem_S _).2 (Or.inl (by simpa using hy1)))
      · rw [circulantGraph_adj] at h
        refine ⟨h.1, ?_⟩
        rcases h.2 with hz1 | hz1
        · exact Or.inl ((hmem_S _).2 (Or.inr (Or.inr (Or.inl (by simpa using hz1)))))
        · exact Or.inr ((hmem_S _).2 (Or.inr (Or.inr (Or.inl (by simpa using hz1)))))
  exact TwoTourStep.isHamiltonDecomposableInto_of_double_ord4 hE two out odd five ord4 hdeg hconn
    hdis hstep hpair hG

end EightSteps
