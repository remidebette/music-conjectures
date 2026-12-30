module

public import MusicConjectures.Paths.TwoTourStepOrd4

/-!
# Eight neighbours: a step with two tours, `z` of order 4, `u` generates `⟨y⟩`, odd `gcd(w, g) ≥ 3`

Proves the **general `(d - 1)`-square diagonal flip** family for `addOrderOf z = 4` (covering
every `one_gen_odd_other_odd` note-clock case where `d = gcd(w, g)` is odd, `d ≥ 3`, and
`(d - 1) * (w + 1) < 2 * g`, including **all 26** remaining `one_gen` odd+odd note-clock cases
up to 100 notes — both `d = 3` and `d = 5`!):

* **`EightSteps.isHamiltonDecomposableInto_of_two_tours_ord4_gcd`**: `y` makes two tours
  (`E = ⟨y⟩` of index 2), `z ∉ E` has order 4 and odd index `g ≥ 5`, `u` generates `E`, and
  `v = ±w • u` for an odd `w` with `3 ≤ w`, `w + 1 < g`, `d = Nat.gcd w g`, `3 ≤ d`, and
  `(d - 1) * (w + 1) < 2 * g`.

On `ZMod M` (`M = 2 * g`, pushed to `E` along `k ↦ k • u`), we start from the Cayley graphs
`C_1` (`G0`) and `C_w` (`G1`, `d` disjoint cycles) and flip the `d - 1` diagonal squares at
`x_j = j * (w + 1)` (`0 ≤ j < d - 1`):
* The `2 * (d - 1)` flipped `1`-edges are `{j * (w + 1), j * (w + 1) + w}` (moved to `G1`).
* The `2 * (d - 1)` flipped `w`-edges are `{j * (w + 1), j * (w + 1) + 1}` (moved to `G0`).

The resulting Hamilton cycles have explicit elementary bijections:
* **`diagF0`**: reverses each interior segment `[j(w+1)+1, j(w+1)+w]` in place (an involution!).
* **`diagF1`**: a closed-form boustrophedon snake across the `d` cosets of `w * ℤ` (each block of
  length `m = M / d`).

Moreover, `1`-edge `(1, 0)` is in `G1` and `(g + 1, g + 2)` is always in `G0` (since `g + 1` is
even, while for every `j`, `j * (w + 1)` is even and `j * (w + 1) + w` is odd; wait — check
parity: `w + 1` is even so `j * (w + 1)` is even, and `g + 1` is NOT equal to any `j * (w + 1)`
because `d ∣ g` and `d ∣ w`? No, check `g + 1 = j * (w + 1)` → `g + 1 ≡ j (mod d)` and
`g + 1 ≡ 1 (mod d)` → `j ≡ 1 (mod d)` → `j = 1`, which gives `g = w`, impossible since `w + 1 < g`!).
This feeds directly into `TwoTourStep.isHamiltonDecomposableInto_of_double_ord4` after orienting
`u = nu • y` with `0 < nu < g`.
-/

@[expose] public section

namespace EightSteps

open SimpleGraph PaperLib.SimpleGraph

variable {A : Type*} [AddCommGroup A] [Finite A]

private lemma cycleGraph_adj_nat_g {M : ℕ} (hM : 3 ≤ M) (a b : Fin M) :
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
        rw [hy_eq, show n + 1 + 1 = n + 2 by omega, Nat.mod_self]
        rw [show n + 2 - (n + 1) + 0 = 1 by omega, Nat.mod_eq_of_lt (by omega : 1 < n + 2)]
  rw [h1 a b, h1 b a, or_comm]

private lemma cycleGraph_deg_two_g {M : ℕ} (hM : 3 ≤ M) (v : Fin M) :
    ((SimpleGraph.cycleGraph M).neighborSet v).encard = 2 := by
  let vp : Fin M := ⟨(v.1 + 1) % M, Nat.mod_lt _ (by omega)⟩
  let vm : Fin M := ⟨(v.1 + M - 1) % M, Nat.mod_lt _ (by omega)⟩
  have hv := v.2
  have hne : vp ≠ vm := by
    intro h
    have hv' := congrArg Fin.val h
    dsimp [vp, vm] at hv'
    by_cases h1 : v.1 = 0
    · rw [h1, zero_add, Nat.mod_eq_of_lt (by omega : 1 < M),
        show 0 + M - 1 = M - 1 by omega, Nat.mod_eq_of_lt (by omega : M - 1 < M)] at hv'; omega
    · by_cases h2 : v.1 = M - 1
      · rw [h2, show M - 1 + 1 = M by omega, Nat.mod_self,
          show M - 1 + M - 1 = M + (M - 2) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega : M - 2 < M)] at hv'; omega
      · rw [Nat.mod_eq_of_lt (by omega : v.1 + 1 < M),
          show v.1 + M - 1 = M + (v.1 - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega : v.1 - 1 < M)] at hv'; omega
  have hset : (SimpleGraph.cycleGraph M).neighborSet v = {vp, vm} := by
    ext u
    simp only [SimpleGraph.mem_neighborSet, cycleGraph_adj_nat_g hM, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro (h | h)
      · left; exact Fin.ext h
      · right; apply Fin.ext; dsimp [vm]
        have hu := u.2
        by_cases huM : u.1 + 1 < M
        · rw [Nat.mod_eq_of_lt huM] at h
          rw [h, show u.1 + 1 + M - 1 = M + u.1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hu]
        · have hu_eq : u.1 = M - 1 := by omega
          rw [hu_eq, show M - 1 + 1 = M by omega, Nat.mod_self] at h
          rw [h, zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M), hu_eq]
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · right; dsimp [vm]
        by_cases hv0 : v.1 = 0
        · rw [hv0]; simp only [zero_add]
          have h1 : (M - 1) % M = M - 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1, show M - 1 + 1 = M by omega, Nat.mod_self]
        · rw [show v.1 + M - 1 = M + (v.1 - 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega : v.1 - 1 < M),
            show v.1 - 1 + 1 = v.1 by omega, Nat.mod_eq_of_lt hv]
  rw [hset, Set.encard_pair hne]

private lemma cycleGraph_connected_g {M : ℕ} (hM : 3 ≤ M) :
    (SimpleGraph.cycleGraph M).Connected := by
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  refine SimpleGraph.Connected.mk (fun a b => ?_)
  have hreach0 : ∀ k : ℕ, (hk : k < M) →
      (SimpleGraph.cycleGraph M).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      rw [cycleGraph_adj_nat_g hM]
      left; exact (Nat.mod_eq_of_lt hk).symm
  exact (hreach0 a.1 a.2).symm.trans (hreach0 b.1 b.2)

private def inSq1 (d w a : ℕ) : Prop :=
  ∃ j : ℕ, j < d - 1 ∧ (a = j * (w + 1) ∨ a = j * (w + 1) + w)

private def inSqw (d w a : ℕ) : Prop :=
  ∃ j : ℕ, j < d - 1 ∧ (a = j * (w + 1) ∨ a = j * (w + 1) + 1)

private def diagF0 (M d w : ℕ) (hM : (d - 1) * (w + 1) < M) (i : Fin M) : Fin M :=
  if h : i.1 < (d - 1) * (w + 1) then
    let q := i.1 / (w + 1)
    let r := i.1 % (w + 1)
    if hr0 : r = 0 then i
    else ⟨q * (w + 1) + (w + 1 - r), by
      have hq : q < d - 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at h)
      have hr : r < w + 1 := Nat.mod_lt i.1 (by omega)
      have hrp : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have h1 : q * (w + 1) + (w + 1 - r) < (q + 1) * (w + 1) := by
        rw [add_mul, one_mul]; omega
      have h2 : (q + 1) * (w + 1) ≤ (d - 1) * (w + 1) :=
        Nat.mul_le_mul_right (w + 1) (by omega)
      omega⟩
  else i

private lemma diagF0_invol {M d w : ℕ} (hM : (d - 1) * (w + 1) < M) (i : Fin M) :
    diagF0 M d w hM (diagF0 M d w hM i) = i := by
  have hdiv_mul : ∀ q t : ℕ, t < w + 1 → (q * (w + 1) + t) / (w + 1) = q := fun q t ht => by
    rw [mul_comm q (w + 1), Nat.mul_add_div (by omega : 0 < w + 1), Nat.div_eq_of_lt ht, add_zero]
  have hmod_mul : ∀ q t : ℕ, t < w + 1 → (q * (w + 1) + t) % (w + 1) = t := fun q t ht => by
    rw [mul_comm q (w + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  by_cases h1 : i.1 < (d - 1) * (w + 1)
  · by_cases h2 : i.1 % (w + 1) = 0
    · simp only [diagF0, h1, h2, ↓reduceDIte]
    · have hq : i.1 / (w + 1) < d - 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at h1)
      have hr_lt : i.1 % (w + 1) < w + 1 := Nat.mod_lt i.1 (by omega)
      have hr_pos : 1 ≤ i.1 % (w + 1) := Nat.pos_of_ne_zero h2
      have hlt2 : i.1 / (w + 1) * (w + 1) + (w + 1 - i.1 % (w + 1)) < (d - 1) * (w + 1) := by
        have h' : i.1 / (w + 1) * (w + 1) + (w + 1 - i.1 % (w + 1)) <
            (i.1 / (w + 1) + 1) * (w + 1) := by rw [add_mul, one_mul]; omega
        have h'' : (i.1 / (w + 1) + 1) * (w + 1) ≤ (d - 1) * (w + 1) :=
          Nat.mul_le_mul_right (w + 1) (by omega)
        omega
      have hstep1 : diagF0 M d w hM i =
          ⟨i.1 / (w + 1) * (w + 1) + (w + 1 - i.1 % (w + 1)), by omega⟩ := by
        simp only [diagF0, h1, h2, ↓reduceDIte]
      rw [hstep1]
      have hdm := hdiv_mul (i.1 / (w + 1)) (w + 1 - i.1 % (w + 1)) (by omega)
      have hmm := hmod_mul (i.1 / (w + 1)) (w + 1 - i.1 % (w + 1)) (by omega)
      simp only [diagF0, hlt2, ↓reduceDIte, hmm, show ¬ (w + 1 - i.1 % (w + 1)) = 0 by omega, hdm]
      apply Fin.ext; dsimp only
      have hi_eq : (w + 1) * (i.1 / (w + 1)) + i.1 % (w + 1) = i.1 := Nat.div_add_mod i.1 (w + 1)
      have := mul_comm (w + 1) (i.1 / (w + 1))
      omega
  · simp only [diagF0, h1, ↓reduceDIte]

private lemma diagF0_bij {M d w : ℕ} (hM : (d - 1) * (w + 1) < M) :
    Function.Bijective (diagF0 M d w hM) :=
  (Function.Involutive.bijective (diagF0_invol hM))

private lemma diagF0_adj_step {M d w : ℕ} (hM : (d - 1) * (w + 1) < M) (hd : 3 ≤ d)
    (hw : 3 ≤ w) (a b : Fin M)
    (h : (SimpleGraph.cycleGraph M).Adj a b) :
    let u := diagF0 M d w hM a
    let v := diagF0 M d w hM b
    ((v.1 = (u.1 + 1) % M ∧ ¬ inSq1 d w u.1) ∨
     (v.1 = (u.1 + w) % M ∧ inSqw d w u.1) ∨
     (u.1 = (v.1 + 1) % M ∧ ¬ inSq1 d w v.1) ∨
     (u.1 = (v.1 + w) % M ∧ inSqw d w v.1)) := by
  have hM3 : 3 ≤ M := by
    have : 2 * 4 ≤ (d - 1) * (w + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hstep := (cycleGraph_adj_nat_g hM3 a b).1 h
  have hval : ∀ i : Fin M, (diagF0 M d w hM i).1 =
      if i.1 < (d - 1) * (w + 1) then
        if i.1 % (w + 1) = 0 then i.1
        else (i.1 / (w + 1)) * (w + 1) + (w + 1 - i.1 % (w + 1))
      else i.1 := fun i => by
    dsimp only [diagF0]; split_ifs <;> rfl
  have hnot_sq1_of_ge : ∀ x : ℕ, (d - 1) * (w + 1) ≤ x → ¬ inSq1 d w x := by
    intro x hx ⟨j, hj, hje⟩
    have : (j + 1) * (w + 1) ≤ (d - 1) * (w + 1) := Nat.mul_le_mul_right (w + 1) (by omega)
    rw [add_mul, one_mul] at this
    rcases hje with rfl | rfl <;> omega
  have hnot_sq1_of_inner : ∀ q r : ℕ, q < d - 1 → 1 ≤ r → r < w →
      ¬ inSq1 d w (q * (w + 1) + r) := by
    intro q r _ hr1 hr2 ⟨j, _, hje⟩
    have hmod_l : (q * (w + 1) + r) % (w + 1) = r := by
      rw [mul_comm q (w + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r < w + 1)]
    rcases hje with heq | heq
    · have := congrArg (· % (w + 1)) heq
      rw [hmod_l, Nat.mul_mod_left] at this; omega
    · have := congrArg (· % (w + 1)) heq
      rw [hmod_l, mul_comm j (w + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : w < w + 1)] at this; omega
  have hdir : ∀ i j : Fin M, j.1 = (i.1 + 1) % M →
      let u := diagF0 M d w hM i
      let v := diagF0 M d w hM j
      ((v.1 = (u.1 + 1) % M ∧ ¬ inSq1 d w u.1) ∨
       (v.1 = (u.1 + w) % M ∧ inSqw d w u.1) ∨
       (u.1 = (v.1 + 1) % M ∧ ¬ inSq1 d w v.1) ∨
       (u.1 = (v.1 + w) % M ∧ inSqw d w v.1)) := by
    intro i j hij
    have hi := i.2; have hj := j.2
    simp only [hval]
    by_cases hwrap : i.1 + 1 < M
    · have hji : j.1 = i.1 + 1 := by rw [hij, Nat.mod_eq_of_lt hwrap]
      by_cases c1 : i.1 < (d - 1) * (w + 1)
      · set q := i.1 / (w + 1)
        set r := i.1 % (w + 1)
        have hq : q < d - 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at c1)
        have hr_lt : r < w + 1 := Nat.mod_lt i.1 (by omega)
        have hi_eq : i.1 = q * (w + 1) + r := by
          have := Nat.div_add_mod i.1 (w + 1); rw [mul_comm] at this; exact this.symm
        have hj_lt : j.1 < (d - 1) * (w + 1) ↔
            ¬ (q = d - 2 ∧ r = w) := by
          constructor
          · intro hjl ⟨hqe, hre⟩
            have : j.1 = (d - 1) * (w + 1) := by
              rw [hji, hi_eq, hqe, hre, show (d - 2) * (w + 1) + w + 1 = (d - 1) * (w + 1) by
                have : d - 2 + 1 = d - 1 := by omega
                rw [show (d - 2) * (w + 1) + w + 1 = (d - 2 + 1) * (w + 1) by ring, this]]
            omega
          · intro hne
            have hq_next : (q < d - 2) ∨ (q = d - 2 ∧ r < w) := by omega
            rcases hq_next with hq2 | ⟨_, hr2⟩
            · have : (q + 1) * (w + 1) ≤ (d - 2) * (w + 1) :=
                Nat.mul_le_mul_right (w + 1) (by omega)
              have : (d - 2) * (w + 1) < (d - 1) * (w + 1) := by
                have : (d - 2 + 1) * (w + 1) = (d - 1) * (w + 1) := by
                  congr 1; omega
                rw [add_mul, one_mul] at this; omega
              rw [hji, hi_eq]; rw [add_mul, one_mul] at *; omega
            · have : (q + 1) * (w + 1) = (d - 1) * (w + 1) := by congr 1; omega
              rw [hji, hi_eq]; rw [add_mul, one_mul] at this; omega
        by_cases cr0 : r = 0
        · -- i = q*(w+1), j = q*(w+1)+1, u = q*(w+1), v = q*(w+1)+w => +w step, u in inSqw
          right; left
          have hjl : j.1 < (d - 1) * (w + 1) := hj_lt.2 (by omega)
          have hdiv_j : j.1 / (w + 1) = q := by
            rw [hji, hi_eq, cr0, add_zero, mul_comm q (w + 1), Nat.mul_add_div (by omega : 0 < w + 1),
              Nat.div_eq_of_lt (by omega : 1 < w + 1), add_zero]
          have hmod_j : j.1 % (w + 1) = 1 := by
            rw [hji, hi_eq, cr0, add_zero, mul_comm q (w + 1), Nat.mul_add_mod,
              Nat.mod_eq_of_lt (by omega : 1 < w + 1)]
          rw [ite_eq_left c1, ite_eq_left cr0, ite_eq_left hjl,
            ite_eq_right (by omega : ¬ j.1 % (w + 1) = 0), hdiv_j, hmod_j]
          refine ⟨?_, ⟨q, hq, Or.inl (by rw [hi_eq, cr0, add_zero])⟩⟩
          rw [hi_eq, cr0, add_zero,
            show q * (w + 1) + (w + 1 - 1) = q * (w + 1) + w by omega,
            Nat.mod_eq_of_lt]
          have : (q + 1) * (w + 1) ≤ (d - 1) * (w + 1) :=
            Nat.mul_le_mul_right (w + 1) (by omega)
          rw [add_mul, one_mul] at this; omega
        · by_cases crw : r < w
          · -- 1 ≤ r < w: u = q*(w+1)+(w+1-r), v = q*(w+1)+(w-r) => u = v + 1, ¬inSq1 v
            right; right; left
            have hjl : j.1 < (d - 1) * (w + 1) := hj_lt.2 (by omega)
            have hdiv_j : j.1 / (w + 1) = q := by
              rw [hji, hi_eq, show q * (w + 1) + r + 1 = (w + 1) * q + (r + 1) by ring,
                Nat.mul_add_div (by omega : 0 < w + 1),
                Nat.div_eq_of_lt (by omega : r + 1 < w + 1), add_zero]
            have hmod_j : j.1 % (w + 1) = r + 1 := by
              rw [hji, hi_eq, show q * (w + 1) + r + 1 = (w + 1) * q + (r + 1) by ring,
                Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r + 1 < w + 1)]
            rw [ite_eq_left c1, ite_eq_right cr0, ite_eq_left hjl,
              ite_eq_right (by omega : ¬ j.1 % (w + 1) = 0), hdiv_j, hmod_j]
            refine ⟨?_, hnot_sq1_of_inner q (w + 1 - (r + 1)) hq (by omega) (by omega)⟩
            have : (q + 1) * (w + 1) ≤ (d - 1) * (w + 1) :=
              Nat.mul_le_mul_right (w + 1) (by omega)
            rw [add_mul, one_mul] at this
            rw [Nat.mod_eq_of_lt (by omega : q * (w + 1) + (w + 1 - (r + 1)) + 1 < M)]
            omega
          · -- r = w: i = q*(w+1)+w, u = q*(w+1)+1, v = (q+1)*(w+1) => u + w = v, v in inSqw
            have hre : r = w := by omega
            right; left
            have hval_j : (if j.1 < (d - 1) * (w + 1) then
                if j.1 % (w + 1) = 0 then j.1
                else (j.1 / (w + 1)) * (w + 1) + (w + 1 - j.1 % (w + 1))
              else j.1) = (q + 1) * (w + 1) := by
              have hjeq : j.1 = (q + 1) * (w + 1) := by
                rw [hji, hi_eq, hre, show q * (w + 1) + w + 1 = (q + 1) * (w + 1) by ring]
              rw [hjeq]; split_ifs with hlt hmod
              · rfl
              · exfalso; exact hmod (Nat.mul_mod_left (q + 1) (w + 1))
              · rfl
            rw [ite_eq_left c1, ite_eq_right cr0, hval_j, hre]
            refine ⟨?_, ⟨q, hq, Or.inr (by omega)⟩⟩
            have : (q + 1) * (w + 1) ≤ (d - 1) * (w + 1) :=
              Nat.mul_le_mul_right (w + 1) (by omega)
            rw [show q * (w + 1) + (w + 1 - w) + w = (q + 1) * (w + 1) by
              rw [add_mul, one_mul]; omega, Nat.mod_eq_of_lt (by omega)]
      · -- i ≥ (d-1)*(w+1): u = i, v = i + 1, ¬inSq1 u
        left
        have hj_ge : ¬ j.1 < (d - 1) * (w + 1) := by omega
        rw [ite_eq_right c1, ite_eq_right hj_ge]
        exact ⟨by rw [hji, Nat.mod_eq_of_lt hwrap], hnot_sq1_of_ge i.1 (by omega)⟩
    · -- wraparound: i = M - 1, j = 0, u = M - 1, v = 0
      left
      have hiM : i.1 = M - 1 := by omega
      have hj0 : j.1 = 0 := by rw [hij, hiM, show M - 1 + 1 = M by omega, Nat.mod_self]
      have h0_lt : 0 < (d - 1) * (w + 1) := Nat.mul_pos (by omega) (by omega)
      rw [ite_eq_right (by omega : ¬ i.1 < (d - 1) * (w + 1)),
        ite_eq_left (by omega : j.1 < (d - 1) * (w + 1)),
        ite_eq_left (by rw [hj0]; simp)]
      exact ⟨by rw [hj0, hiM, show M - 1 + 1 = M by omega, Nat.mod_self],
        hnot_sq1_of_ge i.1 (by omega)⟩
  rcases hstep with h1 | h1
  · exact hdir a b h1
  · rcases hdir b a h1 with h' | h' | h' | h'
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr h'))
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')

private def diagF1 (M d w : ℕ) (hMpos : 0 < M) (i : Fin M) : Fin M :=
  let m := M / d
  let s := (d - 1) / 2
  haveI : NeZero M := ⟨by omega⟩
  if i.1 < m then
    ⟨((-((i.1 * w : ℕ) : ℤ) : ℤ) : ZMod M).val, ZMod.val_lt _⟩
  else if i.1 < (s + 1) * m then
    let q := i.1 / m - 1
    let t := i.1 % m
    if t = 0 then
      ⟨((((2 * q + 1) * (w + 1) : ℕ) : ℤ) : ZMod M).val, ZMod.val_lt _⟩
    else
      ⟨((((2 * q + 2 : ℤ) - (t : ℤ)) * (w : ℤ) + (2 * q + 2 : ℤ)) : ZMod M).val, ZMod.val_lt _⟩
  else if i.1 = (s + 1) * m then
    ⟨((((2 * s * (w + 1) : ℕ) : ℤ)) : ZMod M).val, ZMod.val_lt _⟩
  else
    let k := i.1 - ((s + 1) * m + 1)
    let p := k / m
    let t := k % m
    let q := s - 1 - p
    if t < m - 1 then
      ⟨((((2 * q + 2 : ℤ) + (t : ℤ)) * (w : ℤ) + (2 * q + 1 : ℤ)) : ZMod M).val, ZMod.val_lt _⟩
    else
      ⟨((((2 * q * (w + 1) : ℕ) : ℤ)) : ZMod M).val, ZMod.val_lt _⟩

private lemma diagF1_val {M d w : ℕ} (hMpos : 0 < M) (i : Fin M) :
    haveI : NeZero M := ⟨by omega⟩
    (diagF1 M d w hMpos i).1 =
      let m := M / d
      let s := (d - 1) / 2
      if i.1 < m then
        ((-((i.1 * w : ℕ) : ℤ) : ℤ) : ZMod M).val
      else if i.1 < (s + 1) * m then
        let q := i.1 / m - 1
        let t := i.1 % m
        if t = 0 then
          ((((2 * q + 1) * (w + 1) : ℕ) : ℤ) : ZMod M).val
        else
          ((((2 * q + 2 : ℤ) - (t : ℤ)) * (w : ℤ) + (2 * q + 2 : ℤ)) : ZMod M).val
      else if i.1 = (s + 1) * m then
        ((((2 * s * (w + 1) : ℕ) : ℤ)) : ZMod M).val
      else
        let k := i.1 - ((s + 1) * m + 1)
        let p := k / m
        let t := k % m
        let q := s - 1 - p
        if t < m - 1 then
          ((((2 * q + 2 : ℤ) + (t : ℤ)) * (w : ℤ) + (2 * q + 1 : ℤ)) : ZMod M).val
        else
          ((((2 * q * (w + 1) : ℕ) : ℤ)) : ZMod M).val := by
  dsimp only [diagF1]
  split_ifs <;> rfl

private lemma diagF1_mul_w_zero {M d w m : ℕ} (hd : 0 < d) (hm_pos : 0 < m) (hM : M = d * m)
    (hw_d : d ∣ w) (hw_cop : Nat.gcd (w / d) m = 1) (z : ℤ)
    (h : ((z * (w : ℤ) : ℤ) : ZMod M) = 0) : (m : ℤ) ∣ z := by
  have hMpos : 0 < M := hM ▸ Nat.mul_pos hd hm_pos
  haveI : NeZero M := ⟨by omega⟩
  have hdvdM : (M : ℤ) ∣ z * (w : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 h
  obtain ⟨u, hu⟩ := hw_d
  have hwu : w / d = u := by
    rw [hu, Nat.mul_div_cancel_left u hd]
  rw [hwu] at hw_cop
  have hdvd' : (m : ℤ) ∣ z * (u : ℤ) := by
    rw [hM, hu] at hdvdM; push_cast at hdvdM
    exact (mul_dvd_mul_iff_left (by exact_mod_cast hd.ne' : (d : ℤ) ≠ 0)).1
      (by simpa [mul_assoc, mul_left_comm, mul_comm] using hdvdM)
  have hnat : m ∣ z.natAbs * u := by
    have h1 : (m : ℤ) ∣ (z.natAbs : ℤ) * (u : ℤ) := by
      rcases Int.natAbs_eq z with hz | hz
      · rw [← hz]; exact hdvd'
      · rw [show (z.natAbs : ℤ) = -z by omega, neg_mul]; exact dvd_neg.2 hdvd'
    exact_mod_cast h1
  have hcop : Nat.Coprime m u := by
    rw [Nat.Coprime, Nat.gcd_comm]; exact hw_cop
  have hmz : m ∣ z.natAbs := hcop.dvd_of_dvd_mul_right hnat
  exact Int.natCast_dvd.2 hmz

private lemma diagF1_mul_w_eq {M d w m : ℕ} (hd : 0 < d) (hM : M = d * m) (hm_pos : 0 < m)
    (hw_d : d ∣ w) (hw_cop : Nat.gcd (w / d) m = 1) (c₁ c₂ : ℤ)
    (h : ((c₁ * (w : ℤ) : ℤ) : ZMod M) = ((c₂ * (w : ℤ) : ℤ) : ZMod M)) :
    c₁ % (m : ℤ) = c₂ % (m : ℤ) := by
  have hsub : (((c₁ - c₂) * (w : ℤ) : ℤ) : ZMod M) = 0 := by
    push_cast at h ⊢; linear_combination h
  have hdvd := diagF1_mul_w_zero hd hm_pos hM hw_d hw_cop (c₁ - c₂) hsub
  obtain ⟨k, hk⟩ := hdvd
  have : c₁ = c₂ + (m : ℤ) * k := by linarith
  rw [this, Int.add_mul_emod_self_left]

private lemma diagF1_zmod_mod_d {M d : ℕ} (hd : 0 < d) (hdM : d ∣ M) (hMpos : 0 < M) (z : ℤ) :
    haveI : NeZero M := ⟨by omega⟩
    ((z : ZMod M).val : ℤ) % (d : ℤ) = z % (d : ℤ) := by
  haveI : NeZero M := ⟨by omega⟩
  rw [ZMod.val_intCast]
  exact Int.emod_emod_of_dvd z (by exact_mod_cast hdM)

/-- Residue-and-coefficient characterization of `diagF1`: for every `i : Fin M`,
`(diagF1 i)` equals `((coeff i) * w + (res i))` in `ZMod M`, where `res i < d` and the pair
`(res i, coeff i mod m)` determines `i` uniquely! -/
private def diagF1Res (M d : ℕ) (i : Fin M) : ℕ :=
  let m := M / d
  let s := (d - 1) / 2
  if i.1 < m then 0
  else if i.1 < (s + 1) * m then
    let q := i.1 / m - 1
    let t := i.1 % m
    if t = 0 then 2 * q + 1 else 2 * q + 2
  else if i.1 = (s + 1) * m then 2 * s
  else
    let k := i.1 - ((s + 1) * m + 1)
    let p := k / m
    let t := k % m
    let q := s - 1 - p
    if t < m - 1 then 2 * q + 1 else 2 * q

private def diagF1Coeff (M d : ℕ) (i : Fin M) : ℤ :=
  let m := M / d
  let s := (d - 1) / 2
  if i.1 < m then -(i.1 : ℤ)
  else if i.1 < (s + 1) * m then
    let q := i.1 / m - 1
    let t := i.1 % m
    if t = 0 then (2 * q + 1 : ℤ) else (2 * q + 2 : ℤ) - (t : ℤ)
  else if i.1 = (s + 1) * m then (2 * s : ℤ)
  else
    let k := i.1 - ((s + 1) * m + 1)
    let p := k / m
    let t := k % m
    let q := s - 1 - p
    if t < m - 1 then (2 * q + 2 : ℤ) + (t : ℤ) else (2 * q : ℤ)

private lemma diagF1_eq_coeff_res {M d w : ℕ} (hMpos : 0 < M) (i : Fin M) :
    haveI : NeZero M := ⟨by omega⟩
    ((diagF1 M d w hMpos i).1 : ZMod M) =
      (((diagF1Coeff M d i) * (w : ℤ) + (diagF1Res M d i : ℤ) : ℤ) : ZMod M) := by
  haveI : NeZero M := ⟨by omega⟩
  rw [diagF1_val]
  dsimp only [diagF1Coeff, diagF1Res]
  split_ifs <;> (rw [ZMod.natCast_zmod_val]; push_cast; ring)

private lemma diagF1Res_lt {M d : ℕ} (hd : 3 ≤ d) (hd_odd : Odd d) (hM : M = d * (M / d))
    (hm_pos : 0 < M / d) (i : Fin M) : diagF1Res M d i < d := by
  set m := M / d with hm_def
  set s := (d - 1) / 2 with hs_def
  have hs_eq : d = 2 * s + 1 := by obtain ⟨k, hk⟩ := hd_odd; omega
  have hi : i.1 < d * m := hM ▸ i.2
  dsimp only [diagF1Res]
  rw [← hm_def, ← hs_def]
  split_ifs with h1 h2 h3 h4
  · omega
  · have hq : i.1 / m < s + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at h2)
    have hq0 : 1 ≤ i.1 / m := (Nat.le_div_iff_mul_le hm_pos).2 (by change 1 * m ≤ i.1; omega)
    omega
  · have hq : i.1 / m < s + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at h2)
    have hq0 : 1 ≤ i.1 / m := (Nat.le_div_iff_mul_le hm_pos).2 (by change 1 * m ≤ i.1; omega)
    omega
  · omega
  · have : s - 1 - (i.1 - ((s + 1) * m + 1)) / m ≤ s - 1 := Nat.sub_le _ _
    omega
  · have : s - 1 - (i.1 - ((s + 1) * m + 1)) / m ≤ s - 1 := Nat.sub_le _ _
    omega

private lemma diagF1_val_mod_d {M d w : ℕ} (hd : 3 ≤ d) (hd_odd : Odd d) (hdM : d ∣ M)
    (hw_d : d ∣ w) (hMpos : 0 < M) (hm_pos : 0 < M / d) (i : Fin M) :
    (diagF1 M d w hMpos i).1 % d = diagF1Res M d i := by
  haveI : NeZero M := ⟨by omega⟩
  have hM : M = d * (M / d) := (Nat.mul_div_cancel' hdM).symm
  have hres_lt : diagF1Res M d i < d := diagF1Res_lt hd hd_odd hM hm_pos i
  have heq : ((diagF1 M d w hMpos i).1 : ZMod M) =
      (((diagF1Coeff M d i) * (w : ℤ) + (diagF1Res M d i : ℤ) : ℤ) : ZMod M) :=
    diagF1_eq_coeff_res hMpos i
  have hval : (diagF1 M d w hMpos i).1 =
      (((diagF1Coeff M d i) * (w : ℤ) + (diagF1Res M d i : ℤ) : ℤ) : ZMod M).val := by
    have := congrArg ZMod.val heq
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (diagF1 M d w hMpos i).2] at this
  have hm := diagF1_zmod_mod_d (by omega : 0 < d) hdM hMpos
    (diagF1Coeff M d i * (w : ℤ) + (diagF1Res M d i : ℤ))
  rw [← hval] at hm
  obtain ⟨u, hu⟩ := hw_d
  have hrhs : (diagF1Coeff M d i * (w : ℤ) + (diagF1Res M d i : ℤ)) % (d : ℤ) =
      (diagF1Res M d i : ℤ) := by
    rw [hu]; push_cast
    rw [show diagF1Coeff M d i * ((d : ℤ) * u) + (diagF1Res M d i : ℤ) =
      (diagF1Res M d i : ℤ) + (d : ℤ) * (diagF1Coeff M d i * u) by ring,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hres_lt)]
  rw [hrhs] at hm
  exact_mod_cast hm

private lemma diagF1_bij {M d w : ℕ} (hd : 3 ≤ d) (hd_odd : Odd d) (hdM : d ∣ M)
    (hw_d : d ∣ w) (hw_cop : Nat.gcd (w / d) (M / d) = 1) (hMpos : 0 < M)
    (hm_ge : 2 ≤ M / d) :
    Function.Bijective (diagF1 M d w hMpos) := by
  haveI : NeZero M := ⟨by omega⟩
  set m := M / d
  set s := (d - 1) / 2
  have hM : M = d * m := (Nat.mul_div_cancel' hdM).symm
  have hs_eq : d = 2 * s + 1 := by obtain ⟨k, hk⟩ := hd_odd; omega
  have hm_pos : 0 < m := by omega
  refine (Finite.injective_iff_bijective).1 ?_
  intro i j hij
  have hv := congrArg Fin.val hij
  have hres : diagF1Res M d i = diagF1Res M d j := by
    have hi' := diagF1_val_mod_d hd hd_odd hdM hw_d hMpos hm_pos i
    have hj' := diagF1_val_mod_d hd hd_odd hdM hw_d hMpos hm_pos j
    rw [hv] at hi'; exact hi'.symm.trans hj'
  have hz : ((diagF1Coeff M d i * (w : ℤ) : ℤ) : ZMod M) =
      ((diagF1Coeff M d j * (w : ℤ) : ℤ) : ZMod M) := by
    have hi' := diagF1_eq_coeff_res (d := d) (w := w) hMpos i
    have hj' := diagF1_eq_coeff_res (d := d) (w := w) hMpos j
    rw [hv, hres] at hi'
    have := hi'.symm.trans hj'
    push_cast at this ⊢; linear_combination this
  have hcoeff : diagF1Coeff M d i % (m : ℤ) = diagF1Coeff M d j % (m : ℤ) :=
    diagF1_mul_w_eq (by omega) hM hm_pos hw_d hw_cop _ _ hz
  -- Show that (diagF1Res, diagF1Coeff % m) determines i uniquely via an explicit parameter t ∈ [0, m):
  -- For even r = diagF1Res: t = (r - coeff) % m; for odd r: t = (coeff - (r + 1)) % m.
  have hparam : ∀ x : Fin M,
      let r := diagF1Res M d x
      let c := diagF1Coeff M d x
      (r = 0 → x.1 = ((-c) % (m : ℤ)).toNat) ∧
      (∀ q : ℕ, 1 ≤ q → q < s → r = 2 * q →
        (let t := (((2 * q : ℤ) - c) % (m : ℤ)).toNat
         if t = 0 then x.1 = (2 * s - q + 1) * m
         else x.1 = q * m + t)) ∧
      (r = 2 * s →
        (let t := (((2 * s : ℤ) - c) % (m : ℤ)).toNat
         if t = 0 then x.1 = (s + 1) * m else x.1 = s * m + t)) ∧
      (∀ q : ℕ, q < s → r = 2 * q + 1 →
        (let t := ((c - (2 * q + 2 : ℤ)) % (m : ℤ)).toNat
         if t < m - 1 then x.1 = (2 * s - q) * m + 1 + t
         else x.1 = (q + 1) * m)) := by
    intro x
    have hx := x.2
    have hmod_nat : ∀ a : ℕ, a < m → ((a : ℤ) % (m : ℤ)).toNat = a := fun a ha => by
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    have hM2 : M = (s + 1) * m + s * m := by rw [hM, hs_eq]; ring
    have hm_def : M / d = m := rfl
    have hs_def : (d - 1) / 2 = s := rfl
    have hres_def : diagF1Res M d x = _ := rfl
    by_cases c1 : x.1 < m
    · have hr : diagF1Res M d x = 0 := by
        dsimp only [diagF1Res]; rw [hm_def, hs_def, ite_eq_left c1]
      have hc : diagF1Coeff M d x = -(x.1 : ℤ) := by
        dsimp only [diagF1Coeff]; rw [hm_def, hs_def, ite_eq_left c1]
      dsimp only; rw [hr, hc]
      refine ⟨fun _ => by rw [neg_neg, hmod_nat x.1 c1],
        fun q hq1 _ he => by omega, fun he => by omega, fun q _ he => by omega⟩
    by_cases c2 : x.1 < (s + 1) * m
    · set q0 := x.1 / m - 1
      set t0 := x.1 % m
      have hq_div : 1 ≤ x.1 / m := (Nat.le_div_iff_mul_le hm_pos).2 (by change 1 * m ≤ x.1; omega)
      have hq_lt : x.1 / m < s + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at c2)
      have hq1 : x.1 / m = q0 + 1 := by omega
      have ht_lt : t0 < m := Nat.mod_lt x.1 hm_pos
      have hx_eq : x.1 = (q0 + 1) * m + t0 := by
        have hdm : m * (x.1 / m) + t0 = x.1 := Nat.div_add_mod x.1 m
        rw [hq1, mul_comm] at hdm; exact hdm.symm
      by_cases c3 : t0 = 0
      · have hr : diagF1Res M d x = 2 * q0 + 1 := by
          dsimp only [diagF1Res]; rw [hm_def, hs_def, ite_eq_right c1, ite_eq_left c2]
          change (if t0 = 0 then 2 * q0 + 1 else 2 * q0 + 2) = 2 * q0 + 1
          rw [ite_eq_left c3]
        have hc : diagF1Coeff M d x = (2 * q0 + 1 : ℤ) := by
          dsimp only [diagF1Coeff]; rw [hm_def, hs_def, ite_eq_right c1, ite_eq_left c2]
          change (if t0 = 0 then (2 * q0 + 1 : ℤ) else (2 * q0 + 2 : ℤ) - (t0 : ℤ)) = (2 * q0 + 1 : ℤ)
          rw [ite_eq_left c3]
        dsimp only; rw [hr, hc]
        refine ⟨fun he => by omega, fun q _ _ he => by omega, fun he => by omega, fun q _ he => ?_⟩
        have hqq : q = q0 := by omega
        subst hqq
        have ht : (((2 * q0 + 1 : ℤ) - (2 * q0 + 2 : ℤ)) % (m : ℤ)).toNat = m - 1 := by
          rw [show (2 * q0 + 1 : ℤ) - (2 * q0 + 2 : ℤ) = ((m - 1 : ℕ) : ℤ) + (m : ℤ) * (-1) by omega,
            Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; omega
        rw [ht, ite_eq_right (by omega : ¬ m - 1 < m - 1)]; omega
      · have ht_pos : 1 ≤ t0 := Nat.pos_of_ne_zero c3
        have hr : diagF1Res M d x = 2 * q0 + 2 := by
          dsimp only [diagF1Res]; rw [hm_def, hs_def, ite_eq_right c1, ite_eq_left c2]
          change (if t0 = 0 then 2 * q0 + 1 else 2 * q0 + 2) = 2 * q0 + 2
          rw [ite_eq_right c3]
        have hc : diagF1Coeff M d x = (2 * q0 + 2 : ℤ) - (t0 : ℤ) := by
          dsimp only [diagF1Coeff]; rw [hm_def, hs_def, ite_eq_right c1, ite_eq_left c2]
          change (if t0 = 0 then (2 * q0 + 1 : ℤ) else (2 * q0 + 2 : ℤ) - (t0 : ℤ)) =
            (2 * q0 + 2 : ℤ) - (t0 : ℤ)
          rw [ite_eq_right c3]
        dsimp only; rw [hr, hc]
        by_cases hqs : q0 + 1 < s
        · refine ⟨fun he => by omega, fun q _ _ he => ?_, fun he => by omega, fun q _ he => by omega⟩
          have hqq : q = q0 + 1 := by omega
          subst hqq
          have ht : ((2 * ((q0 + 1 : ℕ) : ℤ) - ((2 * q0 + 2 : ℤ) - (t0 : ℤ))) % (m : ℤ)).toNat = t0 := by
            rw [show 2 * ((q0 + 1 : ℕ) : ℤ) - ((2 * q0 + 2 : ℤ) - (t0 : ℤ)) = (t0 : ℤ) by push_cast; ring,
              hmod_nat t0 ht_lt]
          rw [ht, ite_eq_right (by omega : ¬ t0 = 0)]; exact hx_eq
        · have hq0e : q0 = s - 1 := by omega
          refine ⟨fun he => by omega, fun q _ _ he => by omega, fun he => ?_, fun q _ he => by omega⟩
          have ht : (((2 * s : ℤ) - ((2 * q0 + 2 : ℤ) - (t0 : ℤ))) % (m : ℤ)).toNat = t0 := by
            rw [show (2 * s : ℤ) - ((2 * q0 + 2 : ℤ) - (t0 : ℤ)) = (t0 : ℤ) by omega,
              hmod_nat t0 ht_lt]
          have hq0s : q0 + 1 = s := by omega
          rw [ht, ite_eq_right (by omega : ¬ t0 = 0), hx_eq, hq0s]
    by_cases c4 : x.1 = (s + 1) * m
    · have hr : diagF1Res M d x = 2 * s := by
        dsimp only [diagF1Res]; rw [hm_def, hs_def, ite_eq_right c1, ite_eq_right c2, ite_eq_left c4]
      have hc : diagF1Coeff M d x = (2 * s : ℤ) := by
        dsimp only [diagF1Coeff]; rw [hm_def, hs_def, ite_eq_right c1, ite_eq_right c2, ite_eq_left c4]
      dsimp only; rw [hr, hc]
      refine ⟨fun he => by omega, fun q _ _ he => by omega, fun _ => ?_, fun q _ he => by omega⟩
      rw [sub_self, Int.zero_emod]; exact c4
    · set k := x.1 - ((s + 1) * m + 1)
      set p := k / m
      set t0 := k % m
      set q0 := s - 1 - p
      have hk_lt : k < s * m := by omega
      have hp_lt : p < s := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hk_lt)
      have ht_lt : t0 < m := Nat.mod_lt k hm_pos
      have hk_eq_dm : p * m + t0 = k := by
        have hdm : m * p + t0 = k := Nat.div_add_mod k m
        rwa [mul_comm] at hdm
      have hx_eq : x.1 = (s + 1) * m + 1 + (p * m + t0) := by omega
      by_cases c5 : t0 < m - 1
      · have hr : diagF1Res M d x = 2 * q0 + 1 := by
          dsimp only [diagF1Res]
          rw [hm_def, hs_def, ite_eq_right c1, ite_eq_right c2, ite_eq_right c4]
          change (if t0 < m - 1 then 2 * q0 + 1 else 2 * q0) = 2 * q0 + 1
          rw [ite_eq_left c5]
        have hc : diagF1Coeff M d x = (2 * q0 + 2 : ℤ) + (t0 : ℤ) := by
          dsimp only [diagF1Coeff]
          rw [hm_def, hs_def, ite_eq_right c1, ite_eq_right c2, ite_eq_right c4]
          change (if t0 < m - 1 then (2 * q0 + 2 : ℤ) + (t0 : ℤ) else (2 * q0 : ℤ)) =
            (2 * q0 + 2 : ℤ) + (t0 : ℤ)
          rw [ite_eq_left c5]
        dsimp only; rw [hr, hc]
        refine ⟨fun he => by omega, fun q _ _ he => by omega, fun he => by omega, fun q _ he => ?_⟩
        have hqq : q = q0 := by omega
        subst hqq
        have ht : ((((2 * q0 + 2 : ℤ) + (t0 : ℤ)) - (2 * q0 + 2 : ℤ)) % (m : ℤ)).toNat = t0 := by
          rw [show ((2 * q0 + 2 : ℤ) + (t0 : ℤ)) - (2 * q0 + 2 : ℤ) = (t0 : ℤ) by ring,
            hmod_nat t0 ht_lt]
        rw [ht, ite_eq_left c5, hx_eq]
        have hsp : s + 1 + p = 2 * s - q0 := by omega
        calc (s + 1) * m + 1 + (p * m + t0)
            = (s + 1 + p) * m + 1 + t0 := by ring
          _ = (2 * s - q0) * m + 1 + t0 := by rw [hsp]
      · have ht_eq : t0 = m - 1 := by omega
        have hq0_pos : 1 ≤ q0 := by
          by_contra h0
          have hp_eq : p = s - 1 := by omega
          have hlast : (s - 1) * m + (m - 1) + 1 = s * m := by
            have hs1 : (s - 1) + 1 = s := by omega
            calc (s - 1) * m + (m - 1) + 1
                = (s - 1) * m + m := by omega
              _ = ((s - 1) + 1) * m := by rw [add_mul, one_mul]
              _ = s * m := by rw [hs1]
          rw [hp_eq, ht_eq] at hk_eq_dm
          omega
        have hr : diagF1Res M d x = 2 * q0 := by
          dsimp only [diagF1Res]
          rw [hm_def, hs_def, ite_eq_right c1, ite_eq_right c2, ite_eq_right c4]
          change (if t0 < m - 1 then 2 * q0 + 1 else 2 * q0) = 2 * q0
          rw [ite_eq_right c5]
        have hc : diagF1Coeff M d x = (2 * q0 : ℤ) := by
          dsimp only [diagF1Coeff]
          rw [hm_def, hs_def, ite_eq_right c1, ite_eq_right c2, ite_eq_right c4]
          change (if t0 < m - 1 then (2 * q0 + 2 : ℤ) + (t0 : ℤ) else (2 * q0 : ℤ)) = (2 * q0 : ℤ)
          rw [ite_eq_right c5]
        have hs_pos : 1 ≤ s := by omega
        have hq0_lt : q0 < s := Nat.lt_of_le_of_lt (Nat.sub_le (s - 1) p) (by omega)
        dsimp only; rw [hr, hc]
        refine ⟨fun he => by omega, fun q _ _ he => ?_, fun he => by omega, fun q _ he => by omega⟩
        have hqq : q = q0 := by omega
        subst hqq
        have ht : (((2 * q0 : ℤ) - (2 * q0 : ℤ)) % (m : ℤ)).toNat = 0 := by
          rw [sub_self, Int.zero_emod]; rfl
        rw [ht, ite_eq_left rfl, hx_eq, ht_eq]
        have hsp : s + 1 + p + 1 = 2 * s - q0 + 1 := by omega
        calc (s + 1) * m + 1 + (p * m + (m - 1))
            = (s + 1) * m + p * m + m := by omega
          _ = (s + 1 + p + 1) * m := by ring
          _ = (2 * s - q0 + 1) * m := by rw [hsp]
  apply Fin.ext
  have hpi := hparam i
  have hpj := hparam j
  have hri : diagF1Res M d i < d := diagF1Res_lt hd hd_odd hM hm_pos i
  by_cases hr0 : diagF1Res M d i = 0
  · rw [hpi.1 hr0, hpj.1 (hres ▸ hr0)]
    rw [show (-diagF1Coeff M d i) % (m : ℤ) = (-diagF1Coeff M d j) % (m : ℤ) by
      rw [Int.neg_emod, Int.neg_emod, hcoeff]; simp only [Int.dvd_iff_emod_eq_zero, hcoeff]]
  · by_cases hrs : diagF1Res M d i = 2 * s
    · have hpi' := hpi.2.2.1 hrs
      have hpj' := hpj.2.2.1 (hres ▸ hrs)
      have htm : (((2 * s : ℤ) - diagF1Coeff M d i) % (m : ℤ)).toNat =
          (((2 * s : ℤ) - diagF1Coeff M d j) % (m : ℤ)).toNat := by
        congr 1; rw [Int.sub_emod, hcoeff, ← Int.sub_emod]
      dsimp only at hpi' hpj'
      rw [htm] at hpi'
      split_ifs at hpi' hpj' <;> omega
    · by_cases hre : diagF1Res M d i % 2 = 0
      · set q := diagF1Res M d i / 2
        have hq_eq : diagF1Res M d i = 2 * q := by omega
        have hpi' := hpi.2.1 q (by omega) (by omega) hq_eq
        have hpj' := hpj.2.1 q (by omega) (by omega) (hres ▸ hq_eq)
        have htm : (((2 * q : ℤ) - diagF1Coeff M d i) % (m : ℤ)).toNat =
            (((2 * q : ℤ) - diagF1Coeff M d j) % (m : ℤ)).toNat := by
          congr 1; rw [Int.sub_emod, hcoeff, ← Int.sub_emod]
        dsimp only at hpi' hpj'
        rw [htm] at hpi'
        split_ifs at hpi' hpj' <;> omega
      · set q := diagF1Res M d i / 2
        have hq_eq : diagF1Res M d i = 2 * q + 1 := by omega
        have hpi' := hpi.2.2.2 q (by omega) hq_eq
        have hpj' := hpj.2.2.2 q (by omega) (hres ▸ hq_eq)
        have htm : ((diagF1Coeff M d i - (2 * q + 2 : ℤ)) % (m : ℤ)).toNat =
            ((diagF1Coeff M d j - (2 * q + 2 : ℤ)) % (m : ℤ)).toNat := by
          congr 1; rw [Int.sub_emod, hcoeff, ← Int.sub_emod]
        dsimp only at hpi' hpj'
        rw [htm] at hpi'
        split_ifs at hpi' hpj' <;> omega

private lemma diagF1_adj_step {M d w : ℕ} (hd : 3 ≤ d) (hd_odd : Odd d) (hdM : d ∣ M)
    (hw_d : d ∣ w) (hw_cop : Nat.gcd (w / d) (M / d) = 1) (hMpos : 0 < M)
    (hw_lt : (d - 1) * (w + 1) < M) (hw_ge : 3 ≤ w)
    (a b : Fin M) (h : (SimpleGraph.cycleGraph M).Adj a b) :
    let u := diagF1 M d w hMpos a
    let v := diagF1 M d w hMpos b
    ((v.1 = (u.1 + 1) % M ∧ inSq1 d w u.1) ∨
     (v.1 = (u.1 + w) % M ∧ ¬ inSqw d w u.1) ∨
     (u.1 = (v.1 + 1) % M ∧ inSq1 d w v.1) ∨
     (u.1 = (v.1 + w) % M ∧ ¬ inSqw d w v.1)) := by
  haveI : NeZero M := ⟨by omega⟩
  set m := M / d with hm_def_raw
  set s := (d - 1) / 2 with hs_def_raw
  have hM : M = d * m := (Nat.mul_div_cancel' hdM).symm
  have hs_eq : d = 2 * s + 1 := by obtain ⟨k, hk⟩ := hd_odd; omega
  have hm_ge : 2 ≤ m := by
    have h1 : (d - 1) * (w + 1) < d * m := hM ▸ hw_lt
    have h2 : (d - 1) * 4 ≤ (d - 1) * (w + 1) := Nat.mul_le_mul_left (d - 1) (by omega)
    by_contra hlt
    have h3 : d * m ≤ d * 1 := Nat.mul_le_mul_left d (by omega)
    omega
  have hm_pos : 0 < m := by omega
  have hM3 : 3 ≤ M := by nlinarith
  have hmw : ((m * w : ℕ) : ZMod M) = 0 := by
    obtain ⟨u, hu⟩ := hw_d
    exact (ZMod.natCast_eq_zero_iff (m * w) M).2 ⟨u, by rw [hM, hu]; ring⟩
  have hval_add : ∀ (z₁ z₂ : ZMod M) (t : ℕ), z₁ = z₂ + (t : ZMod M) →
      z₁.val = (z₂.val + t) % M := fun z₁ z₂ t hz => by
    rw [hz, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have hstep := (cycleGraph_adj_nat_g hM3 a b).1 h
  -- Exclusion lemma for `inSqw`: if `diagF1 i` is in `sq_w`, then `(coeff i - res i) % m = 0`
  -- (with `res i < d - 1`) or `(coeff i - (res i - 1)) % m = 0` (with `1 ≤ res i`).
  have hnot_sqw : ∀ (i : Fin M),
      ((diagF1Res M d i < d - 1 → (diagF1Coeff M d i - (diagF1Res M d i : ℤ)) % (m : ℤ) ≠ 0) ∧
       (1 ≤ diagF1Res M d i → (diagF1Coeff M d i - ((diagF1Res M d i : ℤ) - 1)) % (m : ℤ) ≠ 0)) →
      ¬ inSqw d w (diagF1 M d w hMpos i).1 := by
    intro i ⟨hc1, hc2⟩ ⟨j, hj, hje⟩
    have hres_eq := diagF1_val_mod_d hd hd_odd hdM hw_d hMpos hm_pos i
    have hi_z := diagF1_eq_coeff_res (d := d) (w := w) hMpos i
    rcases hje with heq | heq
    · have hmod : (j * (w + 1)) % d = j := by
        obtain ⟨u, hu⟩ := hw_d
        rw [show j * (w + 1) = j + d * (j * u) by rw [hu]; ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hrj : diagF1Res M d i = j := by rw [← hres_eq, heq, hmod]
      have hz : ((diagF1Coeff M d i * (w : ℤ) : ℤ) : ZMod M) = (((j : ℤ) * (w : ℤ) : ℤ) : ZMod M) := by
        have hcast : ((diagF1 M d w hMpos i).1 : ZMod M) = ((j * (w + 1) : ℕ) : ZMod M) :=
          congrArg (Nat.cast : ℕ → ZMod M) heq
        rw [hi_z, hrj] at hcast
        push_cast at hcast ⊢; linear_combination hcast
      have hcm := diagF1_mul_w_eq (by omega) hM hm_pos hw_d hw_cop _ _ hz
      have hzero : (diagF1Coeff M d i - (j : ℤ)) % (m : ℤ) = 0 := by
        rw [Int.sub_emod, hcm, ← Int.sub_emod, sub_self, Int.zero_emod]
      exact hc1 (by omega) (by rwa [hrj])
    · have hmod : (j * (w + 1) + 1) % d = j + 1 := by
        obtain ⟨u, hu⟩ := hw_d
        rw [show j * (w + 1) + 1 = (j + 1) + d * (j * u) by rw [hu]; ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hrj : diagF1Res M d i = j + 1 := by rw [← hres_eq, heq, hmod]
      have hz : ((diagF1Coeff M d i * (w : ℤ) : ℤ) : ZMod M) = (((j : ℤ) * (w : ℤ) : ℤ) : ZMod M) := by
        have hcast : ((diagF1 M d w hMpos i).1 : ZMod M) = ((j * (w + 1) + 1 : ℕ) : ZMod M) :=
          congrArg (Nat.cast : ℕ → ZMod M) heq
        rw [hi_z, hrj] at hcast
        push_cast at hcast ⊢; linear_combination hcast
      have hcm := diagF1_mul_w_eq (by omega) hM hm_pos hw_d hw_cop _ _ hz
      have hzero : (diagF1Coeff M d i - (j : ℤ)) % (m : ℤ) = 0 := by
        rw [Int.sub_emod, hcm, ← Int.sub_emod, sub_self, Int.zero_emod]
      exact hc2 (by omega) (by rw [hrj]; push_cast; simpa using hzero)
  have hval_sq1 : ∀ j : ℕ, j < d - 1 →
      ((j * (w + 1) : ℕ) : ZMod M).val = j * (w + 1) ∧
      ((j * (w + 1) + w : ℕ) : ZMod M).val = j * (w + 1) + w := fun j hj => by
    have hbd : (j + 1) * (w + 1) ≤ (d - 1) * (w + 1) := Nat.mul_le_mul_right (w + 1) (by omega)
    rw [add_mul, one_mul] at hbd
    exact ⟨by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)],
           by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]⟩
  have hstep1 : ∀ (i j : Fin M) (x : ℕ), x + 1 < M → inSq1 d w x →
      (diagF1 M d w hMpos i).1 = x → (diagF1 M d w hMpos j).1 = x + 1 →
      (diagF1 M d w hMpos j).1 = ((diagF1 M d w hMpos i).1 + 1) % M ∧
        inSq1 d w (diagF1 M d w hMpos i).1 := fun _ _ x hlt hx hi hj => by
    rw [hi, hj, Nat.mod_eq_of_lt hlt]; exact ⟨rfl, hx⟩
  have hstep_w : ∀ (i j : Fin M),
      diagF1Res M d j = diagF1Res M d i →
      ((diagF1Coeff M d j : ZMod M) * (w : ZMod M) = ((diagF1Coeff M d i : ZMod M) + 1) * (w : ZMod M)) →
      ¬ inSqw d w (diagF1 M d w hMpos i).1 →
      (diagF1 M d w hMpos j).1 = ((diagF1 M d w hMpos i).1 + w) % M ∧
        ¬ inSqw d w (diagF1 M d w hMpos i).1 := fun i j hr hc hns => by
    refine ⟨?_, hns⟩
    have hz : ((diagF1 M d w hMpos j).1 : ZMod M) = ((diagF1 M d w hMpos i).1 : ZMod M) + (w : ZMod M) := by
      rw [diagF1_eq_coeff_res (d := d) (w := w) hMpos j,
          diagF1_eq_coeff_res (d := d) (w := w) hMpos i, hr]
      push_cast; linear_combination hc
    have := hval_add _ _ w hz
    rwa [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (diagF1 M d w hMpos j).2,
      Nat.mod_eq_of_lt (diagF1 M d w hMpos i).2] at this
  have hdir : ∀ i j : Fin M, j.1 = (i.1 + 1) % M →
      let u := diagF1 M d w hMpos i
      let v := diagF1 M d w hMpos j
      ((v.1 = (u.1 + 1) % M ∧ inSq1 d w u.1) ∨
       (v.1 = (u.1 + w) % M ∧ ¬ inSqw d w u.1) ∨
       (u.1 = (v.1 + 1) % M ∧ inSq1 d w v.1) ∨
       (u.1 = (v.1 + w) % M ∧ ¬ inSqw d w v.1)) := by
    intro i j hij
    have hi := i.2; have hj := j.2
    have hM2 : M = (s + 1) * m + s * m := by rw [hM, hs_eq]; ring
    have hm_def : M / d = m := rfl
    have hs_def : (d - 1) / 2 = s := rfl
    have hne_mod : ∀ t : ℤ, 1 ≤ t → t < (m : ℤ) → t % (m : ℤ) ≠ 0 := fun t h1 h2 => by
      rw [Int.emod_eq_of_lt (by omega) h2]; omega
    have hne_mod_neg : ∀ t : ℤ, 1 ≤ t → t < (m : ℤ) → (-t) % (m : ℤ) ≠ 0 := fun t h1 h2 => by
      rw [show (-t) = ((m : ℤ) - t) + (m : ℤ) * (-1) by ring,
        Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; omega
    have hval_of_z : ∀ (x : Fin M) (n : ℕ), n < M →
        ((diagF1Coeff M d x * (w : ℤ) + (diagF1Res M d x : ℤ) : ℤ) : ZMod M) = (n : ZMod M) →
        (diagF1 M d w hMpos x).1 = n := fun x n hn hz => by
      have := congrArg ZMod.val ((diagF1_eq_coeff_res (d := d) (w := w) hMpos x).trans hz)
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (diagF1 M d w hMpos x).2,
        Nat.mod_eq_of_lt hn] at this
    by_cases hwrap : i.1 + 1 < M
    · have hji : j.1 = i.1 + 1 := by rw [hij, Nat.mod_eq_of_lt hwrap]
      by_cases c1 : i.1 < m
      · have hri : diagF1Res M d i = 0 := by dsimp [diagF1Res]; rw [hm_def, hs_def, ite_eq_left c1]
        have hci : diagF1Coeff M d i = -(i.1 : ℤ) := by dsimp [diagF1Coeff]; rw [hm_def, hs_def, ite_eq_left c1]
        by_cases c1j : i.1 + 1 < m
        · -- Both in block 0: j -> i is +w step
          right; right; right
          have hrj : diagF1Res M d j = 0 := by
            dsimp [diagF1Res]; rw [hm_def, hs_def, ite_eq_left (by omega : j.1 < m)]
          have hcj : diagF1Coeff M d j = -(j.1 : ℤ) := by
            dsimp [diagF1Coeff]; rw [hm_def, hs_def, ite_eq_left (by omega : j.1 < m)]
          refine hstep_w j i (hri.trans hrj.symm) (by rw [hci, hcj, hji]; push_cast; ring) ?_
          refine hnot_sqw j ⟨fun _ => ?_, fun h1 => by omega⟩
          rw [hrj, hcj]; push_cast; rw [sub_zero]; exact hne_mod_neg (j.1 : ℤ) (by omega) (by omega)
        · -- i = m - 1 (value w), j = m (value w + 1): +1 step, w in inSq1
          left
          have hime : i.1 = m - 1 := by omega
          have hjme : j.1 = m := by omega
          have hrj : diagF1Res M d j = 1 := by
            dsimp [diagF1Res]; rw [hm_def, hs_def, ite_eq_right (by omega : ¬ j.1 < m),
              ite_eq_left (by nlinarith : j.1 < (s + 1) * m)]
            have hq : j.1 / m = 1 := by rw [hjme, Nat.div_self hm_pos]
            have ht : j.1 % m = 0 := by rw [hjme, Nat.mod_self]
            simp [hq, ht]
          have hcj : diagF1Coeff M d j = 1 := by
            dsimp [diagF1Coeff]; rw [hm_def, hs_def, ite_eq_right (by omega : ¬ j.1 < m),
              ite_eq_left (by nlinarith : j.1 < (s + 1) * m)]
            have hq : j.1 / m = 1 := by rw [hjme, Nat.div_self hm_pos]
            have ht : j.1 % m = 0 := by rw [hjme, Nat.mod_self]
            simp [hq, ht]
          have hbd : w + 1 < M := by
            have : 1 * (w + 1) ≤ (d - 1) * (w + 1) := Nat.mul_le_mul_right _ (by omega); omega
          refine hstep1 i j w hbd ⟨0, by omega, Or.inr (by omega)⟩ ?_ ?_
          · refine hval_of_z i w (by omega) ?_
            rw [hri, hci, hime]; push_cast
            have hm1 : ((m - 1 : ℕ) : ZMod M) + 1 = (m : ZMod M) := by
              rw [Nat.cast_sub (by omega : 1 ≤ m)]; ring
            have hmw' : (m : ZMod M) * (w : ZMod M) = 0 := by rwa [Nat.cast_mul] at hmw
            have hci' : (-((m - 1 : ℕ) : ZMod M)) * (w : ZMod M) = (w : ZMod M) := by
              rw [Nat.cast_sub (by omega : 1 ≤ m)]; linear_combination -hmw'
            simpa using hci'
          · refine hval_of_z j (w + 1) hbd ?_
            rw [hrj, hcj]; push_cast; ring
      by_cases c2 : i.1 < (s + 1) * m
      · set q0 := i.1 / m - 1
        set t0 := i.1 % m
        have hq_div : 1 ≤ i.1 / m := (Nat.le_div_iff_mul_le hm_pos).2 (by change 1 * m ≤ i.1; omega)
        have hq_lt : i.1 / m < s + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at c2)
        have hq1 : i.1 / m = q0 + 1 := by omega
        have ht_lt : t0 < m := Nat.mod_lt i.1 hm_pos
        have hi_eq : i.1 = (q0 + 1) * m + t0 := by
          have hdm : m * (i.1 / m) + t0 = i.1 := Nat.div_add_mod i.1 m
          rw [hq1, mul_comm] at hdm; exact hdm.symm
        by_cases c3 : t0 = 0
        · -- Singleton at i = (q0+1)*m: value (2q0+1)*(w+1), j = i+1: value (2q0+1)*(w+1)+1
          left
          have hri : diagF1Res M d i = 2 * q0 + 1 := by
            dsimp [diagF1Res]; rw [hm_def, hs_def, ite_eq_right c1, ite_eq_left c2]
            change (if t0 = 0 then 2 * q0 + 1 else 2 * q0 + 2) = 2 * q0 + 1; rw [ite_eq_left c3]
          have hci : diagF1Coeff M d i = (2 * q0 + 1 : ℤ) := by
            dsimp [diagF1Coeff]; rw [hm_def, hs_def, ite_eq_right c1, ite_eq_left c2]
            change (if t0 = 0 then (2 * q0 + 1 : ℤ) else (2 * q0 + 2 : ℤ) - (t0 : ℤ)) = (2 * q0 + 1 : ℤ)
            rw [ite_eq_left c3]
          have hj_lt : j.1 < (s + 1) * m := by
            have h1 : (q0 + 1) * m + 1 < (q0 + 2) * m := by
              rw [show (q0 + 2) * m = (q0 + 1) * m + m by ring]; omega
            have h2 : (q0 + 2) * m ≤ (s + 1) * m := Nat.mul_le_mul_right m (by omega)
            rw [hji, hi_eq, c3, add_zero]; omega
          have hj_div : j.1 / m = q0 + 1 := by
            rw [hji, hi_eq, c3, add_zero, mul_comm (q0 + 1) m, Nat.mul_add_div hm_pos,
              Nat.div_eq_of_lt (by omega : 1 < m), add_zero]
          have hj_mod : j.1 % m = 1 := by
            rw [hji, hi_eq, c3, add_zero, mul_comm (q0 + 1) m, Nat.mul_add_mod,
              Nat.mod_eq_of_lt (by omega : 1 < m)]
          have hrj : diagF1Res M d j = 2 * q0 + 2 := by
            dsimp [diagF1Res]; rw [hm_def, hs_def, ite_eq_right (by omega : ¬ j.1 < m), ite_eq_left hj_lt]
            simp [hm_def, hj_div, hj_mod]
          have hcj : diagF1Coeff M d j = (2 * q0 + 1 : ℤ) := by
            dsimp [diagF1Coeff]
            rw [hm_def, hs_def, ite_eq_right (by omega : ¬ j.1 < m), ite_eq_left hj_lt,
              ite_eq_right (by omega : ¬ j.1 % m = 0), hj_div,
              ← Int.natCast_ediv, ← Int.natCast_emod, hj_mod]
            push_cast; ring
          have hbd : (2 * q0 + 1) * (w + 1) + 1 < M := by
            have : (2 * q0 + 2) * (w + 1) ≤ (d - 1) * (w + 1) :=
              Nat.mul_le_mul_right (w + 1) (by omega)
            rw [show (2 * q0 + 2) * (w + 1) = (2 * q0 + 1) * (w + 1) + (w + 1) by ring] at this
            omega
          refine hstep1 i j ((2 * q0 + 1) * (w + 1)) hbd ⟨2 * q0 + 1, by omega, Or.inl rfl⟩ ?_ ?_
          · refine hval_of_z i _ (by omega) ?_; rw [hri, hci]; push_cast; ring
          · refine hval_of_z j _ hbd ?_; rw [hrj, hcj]; push_cast; ring
        · -- 1 ≤ t0 < m: r = 2q0 + 2, c = 2q0 + 2 - t0
          have ht_pos : 1 ≤ t0 := Nat.pos_of_ne_zero c3
          have hri : diagF1Res M d i = 2 * q0 + 2 := by
            dsimp [diagF1Res]; rw [hm_def, hs_def, ite_eq_right c1, ite_eq_left c2]
            change (if t0 = 0 then 2 * q0 + 1 else 2 * q0 + 2) = 2 * q0 + 2; rw [ite_eq_right c3]
          have hci : diagF1Coeff M d i = (2 * q0 + 2 : ℤ) - (t0 : ℤ) := by
            dsimp [diagF1Coeff]; rw [hm_def, hs_def, ite_eq_right c1, ite_eq_left c2]
            change (if t0 = 0 then (2 * q0 + 1 : ℤ) else (2 * q0 + 2 : ℤ) - (t0 : ℤ)) =
              (2 * q0 + 2 : ℤ) - (t0 : ℤ)
            rw [ite_eq_right c3]
          by_cases ct : t0 + 1 < m
          · -- Next j is in the same block: j -> i is +w step
            right; right; right
            have hj_lt : j.1 < (s + 1) * m := by
              have h1 : (q0 + 1) * m + (t0 + 1) < (q0 + 2) * m := by
                rw [show (q0 + 2) * m = (q0 + 1) * m + m by ring]; omega
              have h2 : (q0 + 2) * m ≤ (s + 1) * m := Nat.mul_le_mul_right m (by omega)
              rw [hji, hi_eq]; omega
            have hj_div : j.1 / m = q0 + 1 := by
              rw [hji, hi_eq, show (q0 + 1) * m + t0 + 1 = m * (q0 + 1) + (t0 + 1) by ring,
                Nat.mul_add_div hm_pos, Nat.div_eq_of_lt ct, add_zero]
            have hj_mod : j.1 % m = t0 + 1 := by
              rw [hji, hi_eq, show (q0 + 1) * m + t0 + 1 = m * (q0 + 1) + (t0 + 1) by ring,
                Nat.mul_add_mod, Nat.mod_eq_of_lt ct]
            have hrj : diagF1Res M d j = 2 * q0 + 2 := by
              dsimp [diagF1Res]; rw [hm_def, hs_def, ite_eq_right (by omega : ¬ j.1 < m), ite_eq_left hj_lt]
              simp [hm_def, hs_def, hj_div, hj_mod]
            have hcj : diagF1Coeff M d j = (2 * q0 + 2 : ℤ) - ((t0 + 1 : ℕ) : ℤ) := by
              dsimp [diagF1Coeff]
              rw [hm_def, hs_def, ite_eq_right (by omega : ¬ j.1 < m), ite_eq_left hj_lt,
                ite_eq_right (by omega : ¬ j.1 % m = 0), hj_div,
                ← Int.natCast_ediv, ← Int.natCast_emod, hj_mod]
              push_cast; ring
            refine hstep_w j i (hri.trans hrj.symm) (by rw [hci, hcj]; push_cast; ring) ?_
            refine hnot_sqw j ⟨fun _ => ?_, fun _ => ?_⟩
            · rw [hrj, hcj, show (2 * q0 + 2 : ℤ) - ((t0 + 1 : ℕ) : ℤ) - ((2 * q0 + 2 : ℕ) : ℤ) =
                -((t0 + 1 : ℕ) : ℤ) by push_cast; ring]
              exact hne_mod_neg ((t0 + 1 : ℕ) : ℤ) (by omega) (by omega)
            · rw [hrj, hcj, show (2 * q0 + 2 : ℤ) - ((t0 + 1 : ℕ) : ℤ) - (((2 * q0 + 2 : ℕ) : ℤ) - 1) =
                -(t0 : ℤ) by push_cast; ring]
              exact hne_mod_neg (t0 : ℤ) (by omega) (by omega)
          · -- t0 = m - 1: j = (q0 + 2) * m
            have ht_eq : t0 = m - 1 := by omega
            have hj_eq : j.1 = (q0 + 2) * m := by
              rw [hji, hi_eq, ht_eq, show (q0 + 2) * m = (q0 + 1) * m + m by ring]; omega
            by_cases hqs : q0 + 1 < s
            · -- Transition to singleton j = (q0 + 2) * m: +1 step from (2q0+2)*(w+1)+w
              left
              have hj_lt : j.1 < (s + 1) * m := by
                have := Nat.mul_le_mul_right m (show q0 + 2 ≤ s by omega)
                rw [add_mul, one_mul]; omega
              have hj_div : j.1 / m = q0 + 2 := by rw [hj_eq, Nat.mul_div_cancel _ hm_pos]
              have hj_mod : j.1 % m = 0 := by rw [hj_eq, Nat.mul_mod_left]
              have hrj : diagF1Res M d j = 2 * q0 + 3 := by
                dsimp [diagF1Res]; rw [hm_def, hs_def, ite_eq_right (by omega : ¬ j.1 < m), ite_eq_left hj_lt]
                simp [hj_div, hj_mod]; ring
              have hcj : diagF1Coeff M d j = (2 * q0 + 3 : ℤ) := by
                dsimp [diagF1Coeff]; rw [hm_def, hs_def, ite_eq_right (by omega : ¬ j.1 < m), ite_eq_left hj_lt]
                simp [hj_div, hj_mod]; ring
              have hbd : (2 * q0 + 2) * (w + 1) + w + 1 < M := by
                have : (2 * q0 + 3) * (w + 1) ≤ (d - 1) * (w + 1) :=
                  Nat.mul_le_mul_right (w + 1) (by omega)
                rw [show (2 * q0 + 3) * (w + 1) = (2 * q0 + 2) * (w + 1) + (w + 1) by ring] at this
                omega
              refine hstep1 i j ((2 * q0 + 2) * (w + 1) + w) hbd
                ⟨2 * q0 + 2, by omega, Or.inr rfl⟩ ?_ ?_
              · refine hval_of_z i _ (by omega) ?_
                rw [hri, hci, ht_eq]; push_cast
                have hm1 : ((m - 1 : ℕ) : ZMod M) = (m : ZMod M) - 1 := by
                  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
                have hmw' : (m : ZMod M) * (w : ZMod M) = 0 := by rwa [Nat.cast_mul] at hmw
                rw [hm1]; linear_combination -hmw'
              · refine hval_of_z j _ hbd ?_
                rw [hrj, hcj]; push_cast; ring
            · -- q0 = s - 1, j = (s + 1) * m: j -> i is +w step!
              right; right; right
              have hq0s : q0 + 1 = s := by omega
              have hjeq_s : j.1 = (s + 1) * m := by rw [hj_eq, show q0 + 2 = s + 1 by omega]
              have hrj : diagF1Res M d j = 2 * s := by
                dsimp [diagF1Res]; rw [hm_def, hs_def, ite_eq_right (by omega : ¬ j.1 < m),
                  ite_eq_right (by omega : ¬ j.1 < (s + 1) * m), ite_eq_left hjeq_s]
              have hcj : diagF1Coeff M d j = (2 * s : ℤ) := by
                dsimp [diagF1Coeff]; rw [hm_def, hs_def, ite_eq_right (by omega : ¬ j.1 < m),
                  ite_eq_right (by omega : ¬ j.1 < (s + 1) * m), ite_eq_left hjeq_s]
                push_cast; rfl
              refine hstep_w j i (by rw [hri, hrj]; omega) ?_ ?_
              · rw [hci, hcj, ht_eq]; push_cast
                have hm1 : ((m - 1 : ℕ) : ZMod M) = (m : ZMod M) - 1 := by
                  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
                have hs1 : (2 * (q0 : ZMod M) + 2) = 2 * (s : ZMod M) := by
                  have : ((2 * q0 + 2 : ℕ) : ZMod M) = ((2 * s : ℕ) : ZMod M) := by
                    congr 1; omega
                  push_cast at this; exact this
                have hmw' : (m : ZMod M) * (w : ZMod M) = 0 := by rwa [Nat.cast_mul] at hmw
                rw [hm1]; linear_combination -hmw' + hs1 * (w : ZMod M)
              · refine hnot_sqw j ⟨fun hlt => by omega, fun _ => ?_⟩
                rw [hrj, hcj, show (2 * s : ℤ) - (((2 * s : ℕ) : ℤ) - 1) = 1 by push_cast; ring]
                exact hne_mod 1 (by omega) (by omega)
      by_cases c4 : i.1 = (s + 1) * m
      · -- i = (s+1)*m (value 2s*(w+1)), j = (s+1)*m+1 (value 2s*(w+1)-1): j -> i is +1 step, j in sq_1
        right; right; left
        have hri : diagF1Res M d i = 2 * s := by
          dsimp [diagF1Res]; rw [hm_def, hs_def, ite_eq_right c1, ite_eq_right c2, ite_eq_left c4]
        have hci : diagF1Coeff M d i = (2 * s : ℤ) := by
          dsimp [diagF1Coeff]; rw [hm_def, hs_def, ite_eq_right c1, ite_eq_right c2, ite_eq_left c4]
          push_cast; rfl
        have hkj : j.1 - ((s + 1) * m + 1) = 0 := by omega
        have hrj : diagF1Res M d j = 2 * s - 1 := by
          dsimp [diagF1Res]; rw [hm_def, hs_def, ite_eq_right (by omega : ¬ j.1 < m),
            ite_eq_right (by omega : ¬ j.1 < (s + 1) * m), ite_eq_right (by omega : ¬ j.1 = (s + 1) * m)]
          change (if (j.1 - ((s + 1) * m + 1)) % m < m - 1 then _ else _) = _
          simp only [hkj, Nat.zero_div, Nat.zero_mod, show 0 < m - 1 by omega, ↓reduceIte]; omega
        have hcj : diagF1Coeff M d j = (2 * s : ℤ) := by
          dsimp [diagF1Coeff]; rw [hm_def, hs_def, ite_eq_right (by omega : ¬ j.1 < m),
            ite_eq_right (by omega : ¬ j.1 < (s + 1) * m), ite_eq_right (by omega : ¬ j.1 = (s + 1) * m)]
          simp only [hkj, Nat.zero_div, Nat.zero_mod, show 0 < m - 1 by omega, ↓reduceIte]
          have : 2 * (s - 1 - 0) + 2 = 2 * s := by omega
          exact_mod_cast this
        have hbd : 2 * s * (w + 1) < M := by
          have : 2 * s = d - 1 := by omega
          rwa [this]
        have hval_j : (diagF1 M d w hMpos j).1 = (2 * s - 1) * (w + 1) + w := by
          refine hval_of_z j _ (by
            have : (2 * s - 1) * (w + 1) + w + 1 = 2 * s * (w + 1) := by
              have hs1 : (2 * s - 1) + 1 = 2 * s := by omega
              calc (2 * s - 1) * (w + 1) + w + 1
                  = ((2 * s - 1) + 1) * (w + 1) := by ring
                _ = 2 * s * (w + 1) := by rw [hs1]
            omega) ?_
          rw [hrj, hcj]
          have hs1 : (2 * s - 1 : ℕ) + 1 = 2 * s := by omega
          push_cast
          have h1z : ((2 * s - 1 : ℕ) : ZMod M) = 2 * (s : ZMod M) - 1 := by
            have := congrArg (Nat.cast : ℕ → ZMod M) hs1; push_cast at this; linear_combination this
          rw [h1z]; ring
        have hval_i : (diagF1 M d w hMpos i).1 = 2 * s * (w + 1) := by
          refine hval_of_z i _ hbd ?_; rw [hri, hci]; push_cast; ring
        have hsucc : (2 * s - 1) * (w + 1) + w + 1 = 2 * s * (w + 1) := by
          have hs1 : (2 * s - 1) + 1 = 2 * s := by omega
          calc (2 * s - 1) * (w + 1) + w + 1
              = ((2 * s - 1) + 1) * (w + 1) := by ring
            _ = 2 * s * (w + 1) := by rw [hs1]
        refine hstep1 j i ((2 * s - 1) * (w + 1) + w) (by omega)
          ⟨2 * s - 1, by omega, Or.inr rfl⟩ hval_j (by rw [hval_i, hsucc])
      · -- Backward half: i > (s + 1) * m
        set k := i.1 - ((s + 1) * m + 1)
        set p := k / m
        set t0 := k % m
        set q0 := s - 1 - p
        have hk_lt : k < s * m := by omega
        have hp_lt : p < s := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hk_lt)
        have ht_lt : t0 < m := Nat.mod_lt k hm_pos
        have hk_eq_dm : p * m + t0 = k := by
          have hdm : m * p + t0 = k := Nat.div_add_mod k m
          rwa [mul_comm] at hdm
        have hkj_eq : j.1 - ((s + 1) * m + 1) = k + 1 := by omega
        by_cases c5 : t0 < m - 1
        · have hri : diagF1Res M d i = 2 * q0 + 1 := by
            dsimp [diagF1Res]; rw [hm_def, hs_def, ite_eq_right c1, ite_eq_right c2, ite_eq_right c4]
            change (if t0 < m - 1 then 2 * q0 + 1 else 2 * q0) = 2 * q0 + 1; rw [ite_eq_left c5]
          have hci : diagF1Coeff M d i = (2 * q0 + 2 : ℤ) + (t0 : ℤ) := by
            dsimp [diagF1Coeff]; rw [hm_def, hs_def, ite_eq_right c1, ite_eq_right c2, ite_eq_right c4]
            change (if t0 < m - 1 then (2 * q0 + 2 : ℤ) + (t0 : ℤ) else (2 * q0 : ℤ)) =
              (2 * q0 + 2 : ℤ) + (t0 : ℤ)
            rw [ite_eq_left c5]
          have hj_div : (k + 1) / m = p := by
            rw [show k + 1 = m * p + (t0 + 1) by rw [← hk_eq_dm]; ring, Nat.mul_add_div hm_pos,
              Nat.div_eq_of_lt (by omega : t0 + 1 < m), add_zero]
          have hj_mod : (k + 1) % m = t0 + 1 := by
            rw [show k + 1 = m * p + (t0 + 1) by rw [← hk_eq_dm]; ring, Nat.mul_add_mod,
              Nat.mod_eq_of_lt (by omega : t0 + 1 < m)]
          by_cases c5j : t0 + 1 < m - 1
          · -- Both in the same odd block: i -> j is +w step
            right; left
            have hrj : diagF1Res M d j = 2 * q0 + 1 := by
              dsimp [diagF1Res]; rw [hm_def, hs_def, ite_eq_right (by omega : ¬ j.1 < m),
                ite_eq_right (by omega : ¬ j.1 < (s + 1) * m), ite_eq_right (by omega : ¬ j.1 = (s + 1) * m)]
              change (if (j.1 - ((s + 1) * m + 1)) % m < m - 1 then _ else _) = _
              rw [hkj_eq, hj_div, hj_mod, ite_eq_left c5j]
            have hcj : diagF1Coeff M d j = (2 * q0 + 2 : ℤ) + ((t0 + 1 : ℕ) : ℤ) := by
              dsimp [diagF1Coeff]
              have h1 : (k + 1) / (M / d) = p := hj_div
              have h2 : (k + 1) % (M / d) = t0 + 1 := hj_mod
              rw [hm_def, hs_def, ite_eq_right (by omega : ¬ j.1 < m),
                ite_eq_right (by omega : ¬ j.1 < (s + 1) * m), ite_eq_right (by omega : ¬ j.1 = (s + 1) * m),
                hkj_eq, h1, h2, ite_eq_left c5j, ← Int.natCast_ediv, ← Int.natCast_emod, h2]
              push_cast; ring
            refine hstep_w i j (hrj.trans hri.symm) (by rw [hci, hcj]; push_cast; ring) ?_
            refine hnot_sqw i ⟨fun _ => ?_, fun _ => ?_⟩
            · rw [hri, hci, show (2 * q0 + 2 : ℤ) + (t0 : ℤ) - ((2 * q0 + 1 : ℕ) : ℤ) =
                ((t0 + 1 : ℕ) : ℤ) by push_cast; ring]
              exact hne_mod ((t0 + 1 : ℕ) : ℤ) (by omega) (by omega)
            · rw [hri, hci, show (2 * q0 + 2 : ℤ) + (t0 : ℤ) - (((2 * q0 + 1 : ℕ) : ℤ) - 1) =
                ((t0 + 2 : ℕ) : ℤ) by push_cast; ring]
              exact hne_mod ((t0 + 2 : ℕ) : ℤ) (by omega) (by omega)
          · -- t0 = m - 2: transition to j (either singleton 2q0*(w+1) or wrap)
            have ht_eq : t0 = m - 2 := by omega
            have hq0_pos : 1 ≤ q0 := by
              by_contra h0
              have hp_eq : p = s - 1 := by omega
              have hlast : (s - 1) * m + (m - 1) + 1 = s * m := by
                have hs1 : (s - 1) + 1 = s := by omega
                calc (s - 1) * m + (m - 1) + 1 = (s - 1) * m + m := by omega
                  _ = ((s - 1) + 1) * m := by rw [add_mul, one_mul]
                  _ = s * m := by rw [hs1]
              rw [hp_eq, ht_eq] at hk_eq_dm
              omega
            right; right; left
            have hrj : diagF1Res M d j = 2 * q0 := by
              dsimp [diagF1Res]; rw [hm_def, hs_def, ite_eq_right (by omega : ¬ j.1 < m),
                ite_eq_right (by omega : ¬ j.1 < (s + 1) * m), ite_eq_right (by omega : ¬ j.1 = (s + 1) * m)]
              change (if (j.1 - ((s + 1) * m + 1)) % m < m - 1 then _ else _) = _
              rw [hkj_eq, hj_div, hj_mod, ite_eq_right c5j]
            have hcj : diagF1Coeff M d j = (2 * q0 : ℤ) := by
              dsimp [diagF1Coeff]; rw [hm_def, hs_def, ite_eq_right (by omega : ¬ j.1 < m),
                ite_eq_right (by omega : ¬ j.1 < (s + 1) * m), ite_eq_right (by omega : ¬ j.1 = (s + 1) * m)]
              change (if (j.1 - ((s + 1) * m + 1)) % m < m - 1 then _ else _) = _
              rw [hkj_eq, hj_div, hj_mod, ite_eq_right c5j]
            have hbd : 2 * q0 * (w + 1) + 1 < M := by
              have hq_lt' : 2 * q0 + 1 ≤ d - 1 := by
                have hq0_lt : q0 < s := Nat.lt_of_le_of_lt (Nat.sub_le (s - 1) p) (by omega)
                omega
              have h1 : (2 * q0 + 1) * (w + 1) ≤ (d - 1) * (w + 1) :=
                Nat.mul_le_mul_right (w + 1) hq_lt'
              rw [add_mul, one_mul] at h1; omega
            have hval_j : (diagF1 M d w hMpos j).1 = 2 * q0 * (w + 1) := by
              refine hval_of_z j _ (by omega) ?_; rw [hrj, hcj]; push_cast; ring
            have hval_i : (diagF1 M d w hMpos i).1 = 2 * q0 * (w + 1) + 1 := by
              refine hval_of_z i _ hbd ?_
              rw [hri, hci, ht_eq]; push_cast
              have hm2 : ((m - 2 : ℕ) : ZMod M) = (m : ZMod M) - 2 := by
                rw [Nat.cast_sub (by omega : 2 ≤ m)]; rfl
              have hmw' : (m : ZMod M) * (w : ZMod M) = 0 := by rwa [Nat.cast_mul] at hmw
              rw [hm2]; linear_combination hmw'
            refine hstep1 j i (2 * q0 * (w + 1)) hbd
              ⟨2 * q0, by
                have hq0_lt : q0 < s := Nat.lt_of_le_of_lt (Nat.sub_le (s - 1) p) (by omega)
                omega, Or.inl rfl⟩ hval_j hval_i
        · -- t0 = m - 1: singleton i at 2q0*(w+1), j is start of next odd block at (2q0-1)*(w+1)
          have ht_eq : t0 = m - 1 := by omega
          have hq0_pos : 1 ≤ q0 := by
            by_contra h0
            have hp_eq : p = s - 1 := by omega
            have hlast : (s - 1) * m + (m - 1) + 1 = s * m := by
              have hs1 : (s - 1) + 1 = s := by omega
              calc (s - 1) * m + (m - 1) + 1 = (s - 1) * m + m := by omega
                _ = ((s - 1) + 1) * m := by rw [add_mul, one_mul]
                _ = s * m := by rw [hs1]
            rw [hp_eq, ht_eq] at hk_eq_dm
            omega
          have hj_div : (k + 1) / m = p + 1 := by
            have hk1 : k + 1 = m * (p + 1) := by
              have h1 : p * m + (m - 1) + 1 = (p + 1) * m := by rw [add_mul, one_mul]; omega
              calc k + 1 = (p * m + (m - 1)) + 1 := by rw [← hk_eq_dm, ht_eq]
                _ = (p + 1) * m := h1
                _ = m * (p + 1) := mul_comm _ _
            rw [hk1, Nat.mul_div_cancel_left _ hm_pos]
          have hj_mod : (k + 1) % m = 0 := by
            have hk1 : k + 1 = m * (p + 1) := by
              have h1 : p * m + (m - 1) + 1 = (p + 1) * m := by rw [add_mul, one_mul]; omega
              calc k + 1 = (p * m + (m - 1)) + 1 := by rw [← hk_eq_dm, ht_eq]
                _ = (p + 1) * m := h1
                _ = m * (p + 1) := mul_comm _ _
            rw [hk1, Nat.mul_mod_right]
          right; right; left
          have hri : diagF1Res M d i = 2 * q0 := by
            dsimp [diagF1Res]; rw [hm_def, hs_def, ite_eq_right c1, ite_eq_right c2, ite_eq_right c4]
            change (if t0 < m - 1 then 2 * q0 + 1 else 2 * q0) = 2 * q0; rw [ite_eq_right c5]
          have hci : diagF1Coeff M d i = (2 * q0 : ℤ) := by
            dsimp [diagF1Coeff]; rw [hm_def, hs_def, ite_eq_right c1, ite_eq_right c2, ite_eq_right c4]
            change (if t0 < m - 1 then (2 * q0 + 2 : ℤ) + (t0 : ℤ) else (2 * q0 : ℤ)) = (2 * q0 : ℤ)
            rw [ite_eq_right c5]
          have hrj : diagF1Res M d j = 2 * (q0 - 1) + 1 := by
            dsimp [diagF1Res]; rw [hm_def, hs_def, ite_eq_right (by omega : ¬ j.1 < m),
              ite_eq_right (by omega : ¬ j.1 < (s + 1) * m), ite_eq_right (by omega : ¬ j.1 = (s + 1) * m)]
            change (if (j.1 - ((s + 1) * m + 1)) % m < m - 1 then _ else _) = _
            rw [hkj_eq, hj_div, hj_mod, ite_eq_left (by omega : 0 < m - 1)]; omega
          have hcj : diagF1Coeff M d j = (2 * q0 : ℤ) := by
            dsimp [diagF1Coeff]
            have h1 : (k + 1) / (M / d) = p + 1 := hj_div
            have h2 : (k + 1) % (M / d) = 0 := hj_mod
            rw [hm_def, hs_def, ite_eq_right (by omega : ¬ j.1 < m),
              ite_eq_right (by omega : ¬ j.1 < (s + 1) * m), ite_eq_right (by omega : ¬ j.1 = (s + 1) * m),
              hkj_eq, h1, h2, ite_eq_left (by omega : 0 < m - 1),
              ← Int.natCast_ediv, ← Int.natCast_emod, h2]
            have : 2 * (s - 1 - (p + 1)) + 2 = 2 * q0 := by omega
            have := congrArg (Nat.cast : ℕ → ℤ) this
            push_cast at this ⊢; linarith
          have hq0_lt : q0 < s := Nat.lt_of_le_of_lt (Nat.sub_le (s - 1) p) (by omega)
          have hbd : 2 * q0 * (w + 1) < M := by
            have : 2 * q0 ≤ d - 1 := by omega
            have := Nat.mul_le_mul_right (w + 1) this; omega
          have hval_j : (diagF1 M d w hMpos j).1 = (2 * q0 - 1) * (w + 1) + w := by
            have hsucc : (2 * q0 - 1) * (w + 1) + w + 1 = 2 * q0 * (w + 1) := by
              have hs1 : (2 * q0 - 1) + 1 = 2 * q0 := by omega
              calc (2 * q0 - 1) * (w + 1) + w + 1 = ((2 * q0 - 1) + 1) * (w + 1) := by ring
                _ = 2 * q0 * (w + 1) := by rw [hs1]
            refine hval_of_z j _ (by omega) ?_
            rw [hrj, hcj]; push_cast
            have hs1 : (2 * q0 - 1 : ℕ) + 1 = 2 * q0 := by omega
            have h1z : ((2 * q0 - 1 : ℕ) : ZMod M) = 2 * (q0 : ZMod M) - 1 := by
              have := congrArg (Nat.cast : ℕ → ZMod M) hs1; push_cast at this; linear_combination this
            have h2z : ((q0 - 1 : ℕ) : ZMod M) = (q0 : ZMod M) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ q0), Nat.cast_one]
            rw [h2z, h1z]; ring
          have hval_i : (diagF1 M d w hMpos i).1 = 2 * q0 * (w + 1) := by
            refine hval_of_z i _ hbd ?_; rw [hri, hci]; push_cast; ring
          have hsucc : (2 * q0 - 1) * (w + 1) + w + 1 = 2 * q0 * (w + 1) := by
            have hs1 : (2 * q0 - 1) + 1 = 2 * q0 := by omega
            calc (2 * q0 - 1) * (w + 1) + w + 1 = ((2 * q0 - 1) + 1) * (w + 1) := by ring
              _ = 2 * q0 * (w + 1) := by rw [hs1]
          refine hstep1 j i ((2 * q0 - 1) * (w + 1) + w) (by omega)
            ⟨2 * q0 - 1, by omega, Or.inr rfl⟩ hval_j (by rw [hval_i, hsucc])
    · -- Wraparound: i = M - 1 (value 1), j = 0 (value 0): j -> i is +1 step, 0 in sq_1
      right; right; left
      have hiM : i.1 = M - 1 := by omega
      have hj0 : j.1 = 0 := by rw [hij, hiM, show M - 1 + 1 = M by omega, Nat.mod_self]
      have hrj : diagF1Res M d j = 0 := by
        dsimp [diagF1Res]; rw [hm_def, hs_def, ite_eq_left (by omega : j.1 < m)]
      have hcj : diagF1Coeff M d j = 0 := by
        dsimp [diagF1Coeff]; rw [hm_def, hs_def, ite_eq_left (by omega : j.1 < m), hj0]; simp
      have hk_last : i.1 - ((s + 1) * m + 1) = (s - 1) * m + (m - 2) := by
        have hlast : (s - 1) * m + (m - 2) + 2 = s * m := by
          have hs1 : (s - 1) + 1 = s := by omega
          calc (s - 1) * m + (m - 2) + 2 = (s - 1) * m + m := by omega
            _ = ((s - 1) + 1) * m := by rw [add_mul, one_mul]
            _ = s * m := by rw [hs1]
        omega
      have hdiv_last : ((s - 1) * m + (m - 2)) / m = s - 1 := by
        rw [mul_comm (s - 1) m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt (by omega : m - 2 < m), add_zero]
      have hmod_last : ((s - 1) * m + (m - 2)) % m = m - 2 := by
        rw [mul_comm (s - 1) m, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : m - 2 < m)]
      have hs_pos : 1 ≤ s := by omega
      have hsm_ge : 2 ≤ s * m := calc
        2 = 1 * 2 := by norm_num
        _ ≤ s * m := Nat.mul_le_mul hs_pos hm_ge
      have hnot_i2 : ¬ i.1 < (s + 1) * m := by omega
      have hnot_i1 : ¬ i.1 < m := by
        have : m ≤ (s + 1) * m := Nat.le_mul_of_pos_left m (by omega)
        omega
      have hnot_i3 : ¬ i.1 = (s + 1) * m := by omega
      have hri : diagF1Res M d i = 1 := by
        dsimp [diagF1Res]
        have h1 : ((s - 1) * m + (m - 2)) / (M / d) = s - 1 := hdiv_last
        have h2 : ((s - 1) * m + (m - 2)) % (M / d) = m - 2 := hmod_last
        rw [hm_def, hs_def, ite_eq_right hnot_i1, ite_eq_right hnot_i2,
          ite_eq_right hnot_i3, hk_last, h1, h2, ite_eq_left (by omega : m - 2 < m - 1)]
        have : s - 1 - (s - 1) = 0 := Nat.sub_self _
        rw [this]
      have hci : diagF1Coeff M d i = (m : ℤ) := by
        dsimp [diagF1Coeff]
        have h1 : ((s - 1) * m + (m - 2)) / (M / d) = s - 1 := hdiv_last
        have h2 : ((s - 1) * m + (m - 2)) % (M / d) = m - 2 := hmod_last
        rw [hm_def, hs_def, ite_eq_right hnot_i1, ite_eq_right hnot_i2,
          ite_eq_right hnot_i3, hk_last, h1, h2, ite_eq_left (by omega : m - 2 < m - 1),
          ← Int.natCast_ediv, ← Int.natCast_emod, h2]
        have : s - 1 - (s - 1) = 0 := Nat.sub_self _
        rw [this]; omega
      have hval_j : (diagF1 M d w hMpos j).1 = 0 := by
        refine hval_of_z j 0 hMpos ?_; rw [hrj, hcj]; simp
      have hval_i : (diagF1 M d w hMpos i).1 = 1 := by
        refine hval_of_z i 1 (by omega) ?_
        rw [hri, hci]; push_cast
        have hmw' : (m : ZMod M) * (w : ZMod M) = 0 := by rwa [Nat.cast_mul] at hmw
        linear_combination hmw'
      refine hstep1 j i 0 (by omega) ⟨0, by omega, by simp⟩ hval_j hval_i
  rcases hstep with h1 | h1
  · exact hdir a b h1
  · rcases hdir b a h1 with h' | h' | h' | h'
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr h'))
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')

/-- **Eight neighbours, `z` of order 4, `u` generates `⟨y⟩`, `v = ±w • u` with odd `gcd(w, g) ≥ 3`**:
if `(d - 1) * (w + 1) < 2 * g` where `d = Nat.gcd w g`, the graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_two_tours_ord4_gcd [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (zero : 0 ∉ S) (_neg : ∀ x ∈ S, -x ∈ S) {y z u v : A}
    (_hy : y ∈ S) (_hz : z ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (two : (AddSubgroup.zmultiples y).index = 2) (out : z ∉ AddSubgroup.zmultiples y)
    (odd : Odd (AddSubgroup.zmultiples z).index) (five : 5 ≤ (AddSubgroup.zmultiples z).index)
    (ord4 : addOrderOf z = 4)
    (hgenu : AddSubgroup.zmultiples u = AddSubgroup.zmultiples y)
    {w : ℕ} (hw_ge : 3 ≤ w) (hw_lt : w + 1 < (AddSubgroup.zmultiples z).index)
    (hw_odd : Odd w) (hd_ge : 3 ≤ Nat.gcd w (AddSubgroup.zmultiples z).index)
    (hw_fit : (Nat.gcd w (AddSubgroup.zmultiples z).index - 1) * (w + 1) <
      2 * (AddSubgroup.zmultiples z).index)
    (hv_eq : v = (w : ℤ) • u ∨ v = -((w : ℤ) • u))
    (hS : S = {y, -y, z, -z, u, -u, v, -v}) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  classical
  haveI : Fintype A := Fintype.ofFinite A
  set g := (AddSubgroup.zmultiples z).index with hg
  set M := addOrderOf y with hM
  set E := AddSubgroup.zmultiples y with hE
  set d := Nat.gcd w g with hd_def
  have hM_eq : M = 2 * g := by
    have h1 : Fintype.card A = E.index * Nat.card E := by
      rw [← Nat.card_eq_fintype_card]; exact (AddSubgroup.index_mul_card E).symm
    have h2 : Fintype.card A = g * addOrderOf z := by
      rw [← Nat.card_eq_fintype_card, hg]
      have := (AddSubgroup.index_mul_card (AddSubgroup.zmultiples z)).symm
      rwa [Nat.card_zmultiples] at this
    rw [two, Nat.card_zmultiples] at h1
    rw [ord4] at h2
    omega
  have hd_g : d ∣ g := Nat.gcd_dvd_right w g
  have hd_w : d ∣ w := Nat.gcd_dvd_left w g
  have hd_M : d ∣ M := hM_eq ▸ dvd_mul_of_dvd_right hd_g 2
  have hd_odd : Odd d := by
    by_contra h
    have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by have := Nat.not_odd_iff.1 h; omega)
    have h2g : 2 ∣ g := h2d.trans hd_g
    have := Nat.odd_iff.1 odd; omega
  have hfit_M : (d - 1) * (w + 1) < M := by omega
  have hM_pos : 0 < M := by omega
  have hM3_ge : 3 ≤ M := by omega
  haveI : NeZero M := ⟨by omega⟩
  have hm_ge : 2 ≤ M / d := by
    have hM_mul : M = d * (M / d) := (Nat.mul_div_cancel' hd_M).symm
    have h1 : (d - 1) * (w + 1) < d * (M / d) := hM_mul ▸ hfit_M
    have h2 : (d - 1) * 4 ≤ (d - 1) * (w + 1) := Nat.mul_le_mul_left (d - 1) (by omega)
    by_contra hlt
    have h3 : d * (M / d) ≤ d * 1 := Nat.mul_le_mul_left d (by omega)
    omega
  have hw_cop : Nat.gcd (w / d) (M / d) = 1 := by
    have hg_cop : Nat.Coprime (w / d) (g / d) := by
      have := Nat.coprime_div_gcd_div_gcd (m := w) (n := g) (by omega : 0 < Nat.gcd w g)
      simpa [← hd_def] using this
    have h2_cop : Nat.Coprime (w / d) 2 := by
      have hwd_odd : Odd (w / d) := by
        by_contra he
        have h2wd : 2 ∣ w / d := Nat.dvd_of_mod_eq_zero (by have := Nat.not_odd_iff.1 he; omega)
        have h2w : 2 ∣ w := by rw [← Nat.mul_div_cancel' hd_w]; exact dvd_mul_of_dvd_right h2wd d
        obtain ⟨k, hk⟩ := h2w
        have := Nat.odd_iff.1 hw_odd; omega
      rw [Nat.Coprime]
      have h2 := Nat.gcd_dvd_right (w / d) 2
      have hwd := Nat.gcd_dvd_left (w / d) 2
      have hle : Nat.gcd (w / d) 2 ≤ 2 := Nat.le_of_dvd (by norm_num) h2
      have hpos : 0 < Nat.gcd (w / d) 2 := Nat.pos_of_ne_zero (fun h0 => by
        rw [h0] at h2; omega)
      have : Nat.gcd (w / d) 2 = 1 ∨ Nat.gcd (w / d) 2 = 2 := by omega
      rcases this with h | h
      · exact h
      · rw [h] at hwd; obtain ⟨k, hk⟩ := hwd; have := Nat.odd_iff.1 hwd_odd; omega
    have hMd : M / d = 2 * (g / d) := by
      rw [hM_eq, Nat.mul_div_assoc 2 hd_g]
    rw [hMd]
    exact h2_cop.mul_right hg_cop
  -- Orient `u' ∈ {u, -u}` so `u' = nu • y` with `0 < nu < g`.
  have hu_mem : u ∈ E := hgenu ▸ AddSubgroup.mem_zmultiples u
  obtain ⟨nu0, hnu0⟩ := AddSubgroup.mem_zmultiples_iff.1 hu_mem
  have hy_dvd : ∀ n : ℤ, n • y = 0 ↔ (M : ℤ) ∣ n := fun n => addOrderOf_dvd_iff_zsmul_eq_zero.symm
  obtain ⟨u', nu, hu'_eq, hnu_eq, hnu_gt0, hnu_lt_g⟩ :
      ∃ (u' : A) (nu : ℤ), (u' = u ∨ u' = -u) ∧ u' = nu • y ∧ 0 < nu ∧ nu < (g : ℤ) := by
    let r : ℤ := nu0 % (M : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg nu0 (by omega)
    have hrM : r < (M : ℤ) := Int.emod_lt_of_pos nu0 (by omega)
    have hru : r • y = u := by
      have hdiff : (r - nu0) • y = 0 := (hy_dvd _).2 ⟨-(nu0 / M), by
        have := Int.mul_ediv_add_emod nu0 M; dsimp only [r]; linarith⟩
      rw [sub_smul, sub_eq_zero] at hdiff
      exact hdiff.trans hnu0
    have hr_ne0 : r ≠ 0 := fun h0 => by
      rw [h0, zero_smul] at hru; exact zero (hru ▸ hu)
    have hr_neg : r ≠ (g : ℤ) := fun hg0 => by
      have h2u : (2 : ℤ) • u = 0 := by
        rw [← hru, hg0, ← mul_smul]; exact (hy_dvd _).2 ⟨1, by omega⟩
      have hE2 : Nat.card E ≤ 2 := by
        rw [← hgenu, Nat.card_zmultiples]
        exact Nat.le_of_dvd (by norm_num) (by exact_mod_cast addOrderOf_dvd_iff_zsmul_eq_zero.2 h2u)
      have hM_card : Nat.card E = M := by rw [hE, Nat.card_zmultiples]
      omega
    by_cases hlt : r < (g : ℤ)
    · exact ⟨u, r, Or.inl rfl, hru.symm, by omega, hlt⟩
    · refine ⟨-u, (M : ℤ) - r, Or.inr rfl, ?_, by omega, by omega⟩
      rw [sub_smul, (hy_dvd M).2 ⟨1, by omega⟩, zero_sub, hru]
  have hgenu' : AddSubgroup.zmultiples u' = E := by
    rcases hu'_eq with rfl | rfl
    · exact hgenu
    · rw [AddSubgroup.zmultiples_neg, hgenu]
  have hv_eq' : v = (w : ℤ) • u' ∨ v = -((w : ℤ) • u') := by
    rcases hu'_eq with rfl | rfl
    · exact hv_eq
    · rcases hv_eq with h | h
      · right; rw [h, smul_neg, neg_neg]
      · left; rw [h, smul_neg]
  have hu'_ord : addOrderOf u' = M := by
    have := Nat.card_zmultiples u'
    rw [hgenu', hE, Nat.card_zmultiples] at this; exact this.symm
  have hu'_dvd : ∀ n : ℤ, n • u' = 0 ↔ (M : ℤ) ∣ n := fun n => by
    rw [← hu'_ord]; exact addOrderOf_dvd_iff_zsmul_eq_zero.symm
  have hphi_bij : Function.Bijective (fun i : Fin M => (⟨(i.1 : ℤ) • u',
      hgenu' ▸ AddSubgroup.mem_zmultiples_iff.2 ⟨(i.1 : ℤ), rfl⟩⟩ : E)) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
    · intro i j hij
      have h1 : (i.1 : ℤ) • u' = (j.1 : ℤ) • u' := congrArg Subtype.val hij
      have hd : (M : ℤ) ∣ (i.1 : ℤ) - (j.1 : ℤ) :=
        (hu'_dvd _).1 (by rw [sub_smul, h1, sub_self])
      have hi2 := i.2; have hj2 := j.2
      obtain ⟨k, hk⟩ := hd
      have hk0 : k = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      exact Fin.ext (by rw [hk0, mul_zero] at hk; omega)
    · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hE, Nat.card_zmultiples]
  let phi : Fin M ≃ E := Equiv.ofBijective _ hphi_bij
  let e0 : Fin M ≃ E := (Equiv.ofBijective (diagF0 M d w hfit_M) (diagF0_bij hfit_M)).trans phi
  let e1 : Fin M ≃ E := (Equiv.ofBijective (diagF1 M d w hM_pos)
    (diagF1_bij hd_ge hd_odd hd_M hd_w hw_cop hM_pos hm_ge)).trans phi
  let G0 : SimpleGraph E := SimpleGraph.map e0.toEmbedding (SimpleGraph.cycleGraph M)
  let G1 : SimpleGraph E := SimpleGraph.map e1.toEmbedding (SimpleGraph.cycleGraph M)
  let D : Fin 2 → SimpleGraph E := ![G1, G0]
  have hmap_deg : ∀ (e : Fin M ≃ E) (x : E),
      ((SimpleGraph.map e.toEmbedding (SimpleGraph.cycleGraph M)).neighborSet x).encard = 2 := by
    intro e x
    have hset : (SimpleGraph.map e.toEmbedding (SimpleGraph.cycleGraph M)).neighborSet x =
        e '' (SimpleGraph.cycleGraph M).neighborSet (e.symm x) := by
      ext z
      simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
      constructor
      · intro h
        obtain ⟨a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 h
        exact ⟨b, by simpa using hab, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        exact (SimpleGraph.map_adj _ _ _ _).2 ⟨e.symm x, b, hb, e.apply_symm_apply x, rfl⟩
    rw [hset, e.injective.encard_image, cycleGraph_deg_two_g hM3_ge]
  have hmap_conn : ∀ (e : Fin M ≃ E),
      (SimpleGraph.map e.toEmbedding (SimpleGraph.cycleGraph M)).Connected := fun e => by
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
    simpa using hmap ((cycleGraph_connected_g hM3_ge).preconnected (e.symm x) (e.symm y))
  have hdeg : ∀ (r : Fin 2) (x : E), ((D r).neighborSet x).encard = 2 := fun r x => by
    fin_cases r
    · exact hmap_deg e1 x
    · exact hmap_deg e0 x
  have hconn : ∀ r : Fin 2, (D r).Connected := fun r => by
    fin_cases r
    · exact hmap_conn e1
    · exact hmap_conn e0
  have hG0_adj : ∀ a b : Fin M, G0.Adj (phi a) (phi b) →
      (b.1 = (a.1 + 1) % M ∧ ¬ inSq1 d w a.1) ∨
      (b.1 = (a.1 + w) % M ∧ inSqw d w a.1) ∨
      (a.1 = (b.1 + 1) % M ∧ ¬ inSq1 d w b.1) ∨
      (a.1 = (b.1 + w) % M ∧ inSqw d w b.1) := by
    intro a b hab
    obtain ⟨i, j, hij, hi, hj⟩ := (SimpleGraph.map_adj _ _ _ _).1 hab
    have hia : diagF0 M d w hfit_M i = a := phi.injective hi
    have hjb : diagF0 M d w hfit_M j = b := phi.injective hj
    have hd' := diagF0_adj_step hfit_M hd_ge hw_ge i j hij
    rwa [hia, hjb] at hd'
  have hG1_adj : ∀ a b : Fin M, G1.Adj (phi a) (phi b) →
      (b.1 = (a.1 + 1) % M ∧ inSq1 d w a.1) ∨
      (b.1 = (a.1 + w) % M ∧ ¬ inSqw d w a.1) ∨
      (a.1 = (b.1 + 1) % M ∧ inSq1 d w b.1) ∨
      (a.1 = (b.1 + w) % M ∧ ¬ inSqw d w b.1) := by
    intro a b hab
    obtain ⟨i, j, hij, hi, hj⟩ := (SimpleGraph.map_adj _ _ _ _).1 hab
    have hia : diagF1 M d w hM_pos i = a := phi.injective hi
    have hjb : diagF1 M d w hM_pos j = b := phi.injective hj
    have hd' := diagF1_adj_step hd_ge hd_odd hd_M hd_w hw_cop hM_pos hfit_M hw_ge i j hij
    rwa [hia, hjb] at hd'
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
      intro p q _ _ h1 h2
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
    rw [SimpleGraph.disjoint_left]
    intro x y h1 h0
    obtain ⟨a, rfl⟩ := phi.surjective x
    obtain ⟨b, rfl⟩ := phi.surjective y
    have ha := a.2; have hb := b.2
    rcases hG1_adj a b h1 with ⟨h1b, h1c⟩ | ⟨h1b, h1c⟩ | ⟨h1a, h1c⟩ | ⟨h1a, h1c⟩ <;>
    rcases hG0_adj a b h0 with ⟨h0b, h0c⟩ | ⟨h0b, h0c⟩ | ⟨h0a, h0c⟩ | ⟨h0a, h0c⟩
    · exact h0c h1c
    · exact hmod_1w b.1 a.1 hb ha h1b h0b
    · have := hmod_inj b.1 a.1 1 hb ha (by omega) h1b h0a; omega
    · exact hmod_1w_opp b.1 a.1 hb ha h1b h0a
    · exact hmod_1w b.1 a.1 hb ha h0b h1b
    · exact h1c h0c
    · exact hmod_1w_opp a.1 b.1 ha hb h0a h1b
    · have := hmod_inj b.1 a.1 w hb ha (by omega) h1b h0a; omega
    · have := hmod_inj a.1 b.1 1 ha hb (by omega) h1a h0b; omega
    · exact hmod_1w_opp a.1 b.1 ha hb h1a h0b
    · exact h0c h1c
    · exact hmod_1w a.1 b.1 ha hb h1a h0a
    · exact hmod_1w_opp b.1 a.1 hb ha h0b h1a
    · have := hmod_inj a.1 b.1 w ha hb (by omega) h1a h0b; omega
    · exact hmod_1w a.1 b.1 ha hb h0a h1a
    · exact h1c h0c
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
      (((c : ℤ) - (d : ℤ) : ℤ) : ZMod M) = (s : ZMod M) := fun c d s hc => by
    have : ((c : ℕ) : ZMod M) = ((d + s : ℕ) : ZMod M) := by
      rw [hc, ZMod.natCast_mod]
    push_cast at this ⊢; linear_combination this
  have hstep_D_to_S : ∀ (r : Fin 2) (i j : Fin M), (D r).Adj (phi i) (phi j) →
      (phi j : A) - (phi i : A) = u' ∨ (phi j : A) - (phi i : A) = -u' ∨
      (phi j : A) - (phi i : A) = v ∨ (phi j : A) - (phi i : A) = -v := by
    intro r i j hr
    have hdiff : (phi j : A) - (phi i : A) = ((j.1 : ℤ) - (i.1 : ℤ)) • u' := by
      change (j.1 : ℤ) • u' - (i.1 : ℤ) • u' = ((j.1 : ℤ) - (i.1 : ℤ)) • u'
      exact (sub_smul _ _ _).symm
    have hcases : j.1 = (i.1 + 1) % M ∨ j.1 = (i.1 + w) % M ∨
        i.1 = (j.1 + 1) % M ∨ i.1 = (j.1 + w) % M := by
      fin_cases r
      · rcases hG1_adj i j hr with h | h | h | h
        · exact Or.inl h.1
        · exact Or.inr (Or.inl h.1)
        · exact Or.inr (Or.inr (Or.inl h.1))
        · exact Or.inr (Or.inr (Or.inr h.1))
      · rcases hG0_adj i j hr with h | h | h | h
        · exact Or.inl h.1
        · exact Or.inr (Or.inl h.1)
        · exact Or.inr (Or.inr (Or.inl h.1))
        · exact Or.inr (Or.inr (Or.inr h.1))
    rcases hcases with h | h | h | h
    · left; rw [hdiff]; exact h1_diff _ (by simpa using hmod_step j.1 i.1 1 h)
    · right; right; rw [hdiff]; exact hv_diff _ (Or.inl (hmod_step j.1 i.1 w h))
    · right; left; rw [hdiff, show ((j.1 : ℤ) - (i.1 : ℤ)) = -((i.1 : ℤ) - (j.1 : ℤ)) by ring,
        neg_smul, h1_diff _ (by simpa using hmod_step i.1 j.1 1 h)]
    · right; right; rw [hdiff]
      exact hv_diff _ (Or.inr (by
        have := hmod_step i.1 j.1 w h; push_cast at this ⊢; linear_combination -this))
  have hneq_y : u' ≠ y ∧ u' ≠ -y ∧ v ≠ y ∧ v ≠ -y := by
    have h6 : ∀ (x1 x2 x3 x4 x5 x6 : A), S = {x1, x2, x3, x4, x5, x6} → False := fun x1 x2 x3 x4 x5 x6 he => by
      have := hcard_le6 x1 x2 x3 x4 x5 x6; rw [← he, eight] at this; omega
    have hS' : S = {y, -y, z, -z, u', -u', v, -v} := by
      rcases hu'_eq with rfl | rfl
      · exact hS
      · rw [hS]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton, neg_neg]
        constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro he
    · exact h6 y (-y) z (-z) v (-v) (by
        rw [hS', he]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))
    · exact h6 y (-y) z (-z) v (-v) (by
        rw [hS', he, neg_neg]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))
    · exact h6 y (-y) z (-z) u' (-u') (by
        rw [hS', he]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))
    · exact h6 y (-y) z (-z) u' (-u') (by
        rw [hS', he, neg_neg]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))
  have hstep : ∀ (r : Fin 2) (x x' : E), (D r).Adj x x' → (x' : A) - x ≠ y := by
    intro r x x' hr he
    obtain ⟨i, rfl⟩ := phi.surjective x
    obtain ⟨j, rfl⟩ := phi.surjective x'
    rcases hstep_D_to_S r i j hr with h | h | h | h <;> rw [he] at h
    · exact hneq_y.1 h.symm
    · exact hneq_y.2.1 (by exact (neg_eq_iff_eq_neg.1 h.symm))
    · exact hneq_y.2.2.1 h.symm
    · exact hneq_y.2.2.2 (by exact (neg_eq_iff_eq_neg.1 h.symm))
  have hpair : ∃ (a a₂ p p₂ : E) (α α₂ π π₂ : ℤ),
      (D 0).Adj a a₂ ∧ (D 1).Adj p p₂ ∧ (a : A) = α • y ∧
      (a₂ : A) = α₂ • y ∧ (p : A) = π • y ∧ (p₂ : A) = π₂ • y ∧
      ¬ (g : ℤ) ∣ α₂ - α ∧ (g : ℤ) ∣ π - α ∧ ¬ (M : ℤ) ∣ π - α ∧ ¬ (M : ℤ) ∣ π₂ - α ∧
      ((π₂ - π) % g = 0 ∨ ((α₂ - α) % g + (π₂ - π) % g) % 2 = 1) ∧
      (∀ n : ℤ, 0 ≤ n → n ≤ g - 2 → ¬ (M : ℤ) ∣ α + 1 + n - α₂) ∧
      (∀ n : ℤ, 0 ≤ n → n ≤ g - 2 → ¬ (M : ℤ) ∣ α + 1 + n - π₂) := by
    have hnu_odd : Odd nu := by
      rw [Int.odd_iff]
      by_contra h
      have h2nu : (2 : ℤ) ∣ nu := ⟨nu / 2, by omega⟩
      obtain ⟨k, hk⟩ := h2nu
      have hu_lt : (g : ℤ) • u' = 0 := by
        rw [hnu_eq, ← mul_smul, hk, show (g : ℤ) * (2 * k) = (M : ℤ) * k by
          have : (M : ℤ) = 2 * (g : ℤ) := by exact_mod_cast hM_eq
          rw [this]; ring]
        exact (hy_dvd _).2 ⟨k, rfl⟩
      have := Int.le_of_dvd (by omega : 0 < (g : ℤ)) ((hu'_dvd (g : ℤ)).1 hu_lt)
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
      · rw [cycleGraph_adj_nat_g hM3_ge]; left
        rw [show M - 1 + 1 = M by omega, Nat.mod_self]
      · apply congrArg phi; apply Fin.ext
        change (diagF1 M d w hM_pos ⟨M - 1, by omega⟩).1 = 1
        set s := (d - 1) / 2
        set m := M / d
        have hs_eq : d = 2 * s + 1 := by obtain ⟨k, hk⟩ := hd_odd; omega
        have hM_mul : M = d * m := (Nat.mul_div_cancel' hd_M).symm
        have hM2 : M = (s + 1) * m + s * m := by rw [hM_mul, hs_eq]; ring
        have hmw : ((m * w : ℕ) : ZMod M) = 0 := by
          obtain ⟨u, hu⟩ := hd_w
          exact (ZMod.natCast_eq_zero_iff (m * w) M).2 ⟨u, by rw [hM_mul, hu]; ring⟩
        have hk_last : (M - 1) - ((s + 1) * m + 1) = (s - 1) * m + (m - 2) := by
          have hlast : (s - 1) * m + (m - 2) + 2 = s * m := by
            have hs1 : (s - 1) + 1 = s := by omega
            calc (s - 1) * m + (m - 2) + 2 = (s - 1) * m + m := by omega
              _ = ((s - 1) + 1) * m := by rw [add_mul, one_mul]
              _ = s * m := by rw [hs1]
          omega
        have hm_pos : 0 < m := by omega
        have hdiv_last : ((s - 1) * m + (m - 2)) / m = s - 1 := by
          rw [mul_comm (s - 1) m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt (by omega : m - 2 < m), add_zero]
        have hmod_last : ((s - 1) * m + (m - 2)) % m = m - 2 := by
          rw [mul_comm (s - 1) m, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : m - 2 < m)]
        have hz : ((diagF1 M d w hM_pos ⟨M - 1, by omega⟩).1 : ZMod M) = (1 : ZMod M) := by
          rw [diagF1_eq_coeff_res (d := d) (w := w) hM_pos]
          have hs_pos : 1 ≤ s := by omega
          have hsm_ge : 2 ≤ s * m := calc
            2 = 1 * 2 := by norm_num
            _ ≤ s * m := Nat.mul_le_mul hs_pos hm_ge
          have hnot2 : ¬ M - 1 < (s + 1) * m := by omega
          have hnot1 : ¬ M - 1 < m := by
            have : m ≤ (s + 1) * m := Nat.le_mul_of_pos_left m (by omega)
            omega
          have hnot3 : ¬ M - 1 = (s + 1) * m := by omega
          have hri : diagF1Res M d ⟨M - 1, by omega⟩ = 1 := by
            dsimp [diagF1Res]
            have hm_def : M / d = m := rfl
            have hs_def : (d - 1) / 2 = s := rfl
            have h1 : ((s - 1) * m + (m - 2)) / (M / d) = s - 1 := hdiv_last
            have h2 : ((s - 1) * m + (m - 2)) % (M / d) = m - 2 := hmod_last
            rw [hm_def, hs_def, ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hnot3,
              hk_last, h1, h2, ite_eq_left (by omega : m - 2 < m - 1)]
            have : s - 1 - (s - 1) = 0 := Nat.sub_self _
            rw [this]
          have hci : diagF1Coeff M d ⟨M - 1, by omega⟩ = (m : ℤ) := by
            dsimp [diagF1Coeff]
            have hm_def : M / d = m := rfl
            have hs_def : (d - 1) / 2 = s := rfl
            have h1 : ((s - 1) * m + (m - 2)) / (M / d) = s - 1 := hdiv_last
            have h2 : ((s - 1) * m + (m - 2)) % (M / d) = m - 2 := hmod_last
            rw [hm_def, hs_def, ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hnot3,
              hk_last, h1, h2, ite_eq_left (by omega : m - 2 < m - 1),
              ← Int.natCast_ediv, ← Int.natCast_emod, h2]
            have : s - 1 - (s - 1) = 0 := Nat.sub_self _
            rw [this]; omega
          rw [hri, hci]; push_cast
          have hmw' : (m : ZMod M) * (w : ZMod M) = 0 := by rwa [Nat.cast_mul] at hmw
          linear_combination hmw'
        have := congrArg ZMod.val hz
        rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (diagF1 M d w hM_pos _).2,
          ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < M)] at this
      · apply congrArg phi; apply Fin.ext
        change (diagF1 M d w hM_pos ⟨0, hM_pos⟩).1 = 0
        rw [diagF1_val]
        simp [show 0 < M / d by omega]
    have hnot_sq1_g1 : ¬ inSq1 d w (g + 1) := by
      rintro ⟨j, hj, heq | heq⟩
      · have hg_d := hd_g; have hw_d := hd_w
        have hmod : (j * (w + 1)) % d = j := by
          obtain ⟨u, hu⟩ := hw_d
          rw [show j * (w + 1) = j + d * (j * u) by rw [hu]; ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have hmod_g : (g + 1) % d = 1 := by
          obtain ⟨t, ht⟩ := hg_d
          rw [show g + 1 = 1 + d * t by rw [ht]; ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have hj1 : j = 1 := by rw [← hmod, ← heq, hmod_g]
        rw [hj1, one_mul] at heq; omega
      · have hg_odd := Nat.odd_iff.1 odd
        have hw_o := Nat.odd_iff.1 hw_odd
        have : j * (w + 1) % 2 = 0 := by
          obtain ⟨t, ht⟩ := hw_odd
          rw [show w + 1 = 2 * (t + 1) by omega,
            show j * (2 * (t + 1)) = 2 * (j * (t + 1)) by ring]; omega
        omega
    have hgg_G0 : G0.Adj (phi ⟨g + 1, by omega⟩) (phi ⟨g + 2, by omega⟩) := by
      refine (SimpleGraph.map_adj _ _ _ _).2 ⟨diagF0 M d w hfit_M ⟨g + 1, by omega⟩,
        diagF0 M d w hfit_M ⟨g + 2, by omega⟩, ?_,
        congrArg phi (diagF0_invol hfit_M ⟨g + 1, by omega⟩),
        congrArg phi (diagF0_invol hfit_M ⟨g + 2, by omega⟩)⟩
      rw [cycleGraph_adj_nat_g hM3_ge]
      have hval0 : ∀ i : Fin M, (diagF0 M d w hfit_M i).1 =
          if i.1 < (d - 1) * (w + 1) then
            if i.1 % (w + 1) = 0 then i.1
            else (i.1 / (w + 1)) * (w + 1) + (w + 1 - i.1 % (w + 1))
          else i.1 := fun i => by dsimp only [diagF0]; split_ifs <;> rfl
      rw [hval0, hval0]
      by_cases hlt1 : g + 1 < (d - 1) * (w + 1)
      · set q := (g + 1) / (w + 1)
        set r := (g + 1) % (w + 1)
        have hq : q < d - 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hlt1)
        have hr_lt : r < w + 1 := Nat.mod_lt (g + 1) (by omega)
        have hg_eq : g + 1 = q * (w + 1) + r := by
          have := Nat.div_add_mod (g + 1) (w + 1); rw [mul_comm] at this; exact this.symm
        have hr_ne0 : r ≠ 0 := fun h0 => hnot_sq1_g1 ⟨q, hq, Or.inl (by omega)⟩
        have hr_new : r ≠ w := fun h0 => hnot_sq1_g1 ⟨q, hq, Or.inr (by omega)⟩
        have hlt2 : g + 2 < (d - 1) * (w + 1) := by
          have h1 : (q + 1) * (w + 1) ≤ (d - 1) * (w + 1) :=
            Nat.mul_le_mul_right (w + 1) (by omega)
          rw [add_mul, one_mul] at h1; omega
        have hg2_div : (g + 2) / (w + 1) = q := by
          rw [show g + 2 = (w + 1) * q + (r + 1) by linarith,
            Nat.mul_add_div (by omega : 0 < w + 1),
            Nat.div_eq_of_lt (by omega : r + 1 < w + 1), add_zero]
        have hg2_mod : (g + 2) % (w + 1) = r + 1 := by
          rw [show g + 2 = (w + 1) * q + (r + 1) by linarith,
            Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r + 1 < w + 1)]
        right
        rw [ite_eq_left hlt1, ite_eq_right hr_ne0, ite_eq_left hlt2,
          ite_eq_right (by omega : ¬ (g + 2) % (w + 1) = 0), hg2_div, hg2_mod]
        have h1 : q * (w + 1) + (w + 1 - (r + 1)) + 1 < M := by
          have : (q + 1) * (w + 1) ≤ (d - 1) * (w + 1) :=
            Nat.mul_le_mul_right (w + 1) (by omega)
          rw [add_mul, one_mul] at this; omega
        rw [Nat.mod_eq_of_lt h1]; omega
      · left
        rw [ite_eq_right hlt1, ite_eq_right (by omega : ¬ g + 2 < (d - 1) * (w + 1))]
        rw [Nat.mod_eq_of_lt (by omega : g + 1 + 1 < M)]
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
          exact iff_of_false h out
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
