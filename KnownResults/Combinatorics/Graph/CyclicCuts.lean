module

public import KnownResults.Combinatorics.Graph.CubicHaarPaths
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.ModEq

/-!
# Counting the cuts that give one cycle: a recurrence

`cutCount m a` is the number of `j < m` for which the permutation `cutShift m a j` (turn `0, …, j` by
one step, then add `a`) is a single cycle.

* `CyclicCut.isCycleOn_iff`: the description used here, on natural numbers: every point reaches `0`.
* `CyclicCut.IsCut.reflect`: `j` is a cut for `a` exactly when `m - 1 - j` is one for `m - 1 - a`.
* **`CyclicCut.cutCount_add_le`**: `cutCount m a` is at least
  `cutCount (m - a) (a % (m - a)) + cutCount (a + 1) ((m - 1 - a) % (a + 1))`, less one when `m + 1`
  and `a + 1` are coprime.
* `CyclicCut.IsCut.parity`: all cuts of `m` and `a` have the same parity.
* **`CyclicCut.hasManyCuts_of_cutCount`**: more than `m / 4` cuts (`(m + 2) / 4` for odd `m`) for one of
  three successive shifts give `HasManyCuts`.

**Source.** J. Chen, J. Ou, Y.-L. Qin, B. Xia and K. Yuan, "Hamilton cycles in generalized dihedral
Cayley graphs and digraphs", preprint, [arXiv:1810.13311](https://arxiv.org/abs/1810.13311) (v3),
Lemma 3.3, pp. 6–7, where the recurrence is an equality; the inequality is what a lower bound on the
count needs. The parity of the cuts is used there for odd `m` (Lemma 3.8, pp. 13–14), here for any `m`.
-/

@[expose] public section

/-- The points `j` and `j + 1` for which `cutShift m a j` is one cycle. -/
def cutEnds (m : ℕ) [NeZero m] (a : ℕ) : Set (Fin m) :=
  {x | ∃ j, (cutShift m a j).IsCycleOn Set.univ ∧ (x = j ∨ x = j + 1)}

/-- For `m ≥ 3`, one of three successive shifts has more than half of `Fin m` in `cutEnds`. -/
def HasManyCuts : Prop := ∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ a, ∃ k < 3, m < 2 * (cutEnds m (a + k)).ncard

namespace CyclicCut

variable {m a j x : ℕ}

/-- `cutShift m a j` on natural numbers. -/
def step (m a j x : ℕ) : ℕ := ((if x < j then x + 1 else if x = j then 0 else x) + a) % m

/-- Every point reaches `0`. -/
def IsCut (m a j : ℕ) : Prop := j < m ∧ ∀ x < m, ∃ k, (step m a j)^[k] x = 0

theorem coe_cutShift [NeZero m] (a : ℕ) (j x : Fin m) :
    (cutShift m a j x : ℕ) = step m a j x := by
  have h : ((Fin.cycleRange j x : Fin m) : ℕ) =
      if x.val < j.val then x.val + 1 else if x.val = j.val then 0 else x.val := by
    split_ifs with h1 h2
    · exact Fin.coe_cycleRange_of_lt h1
    · rw [Fin.cycleRange_of_eq (Fin.ext h2)]; simp
    · rw [Fin.cycleRange_of_gt (Fin.lt_def.2 (by omega))]
  rw [cutShift, Equiv.trans_apply, Equiv.coe_addRight, Fin.val_add, h, Fin.val_ofNat,
    Nat.add_mod_mod, step]

theorem coe_iterate [NeZero m] (a : ℕ) (j x : Fin m) (k : ℕ) :
    (((cutShift m a j) ^ k) x : ℕ) = (step m a j)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, coe_cutShift, ih, Function.iterate_succ_apply']

theorem isCycleOn_iff [NeZero m] (a : ℕ) (j : Fin m) :
    (cutShift m a j).IsCycleOn Set.univ ↔ IsCut m a j := by
  constructor
  · refine fun h => ⟨j.2, fun x hx => ?_⟩
    obtain ⟨k, hk⟩ := h.exists_pow_eq' Set.finite_univ (Set.mem_univ ⟨x, hx⟩) (Set.mem_univ 0)
    exact ⟨k, by simpa [coe_iterate] using congrArg Fin.val hk⟩
  · refine fun h => ⟨Set.bijOn_univ.2 (Equiv.bijective _), fun x _ y _ => ?_⟩
    have key : ∀ z : Fin m, (cutShift m a j).SameCycle z 0 := fun z => by
      obtain ⟨k, hk⟩ := h.2 z z.2
      exact ⟨k, Fin.ext (by rw [zpow_natCast, coe_iterate, hk]; simp)⟩
    exact (key x).trans (key y).symm

/-- A cut takes every point to every point. -/
theorem IsCut.exists_iterate_eq (h : IsCut m a j) {x y : ℕ} (hx : x < m) (hy : y < m) :
    ∃ k, (step m a j)^[k] x = y := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨k, hk⟩ := ((isCycleOn_iff a ⟨j, h.1⟩).2 h).exists_pow_eq' Set.finite_univ
    (Set.mem_univ ⟨x, hx⟩) (Set.mem_univ ⟨y, hy⟩)
  exact ⟨k, by simpa [coe_iterate] using congrArg Fin.val hk⟩

theorem step_lt (hm : 0 < m) : step m a j x < m := Nat.mod_lt _ hm

theorem step_reflect (ha : a < m) (hj : j < m) (hx : x < m) :
    step m (m - 1 - a) (m - 1 - j) (m - 1 - x) = m - 1 - step m a j x := by
  have key : ∀ y < m, (y + a) % m = if y + a < m then y + a else y + a - m := by
    intro y hy
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have key' : ∀ y < m, (y + (m - 1 - a)) % m =
      if y + (m - 1 - a) < m then y + (m - 1 - a) else y + (m - 1 - a) - m := by
    intro y hy
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold step
  rw [key _ (by split_ifs <;> omega), key' _ (by split_ifs <;> omega)]
  split_ifs <;> omega

/-- **Lemma 3.3(c), p. 6.** -/
theorem IsCut.reflect (h : IsCut m a j) (ha : a < m) : IsCut m (m - 1 - a) (m - 1 - j) := by
  have hj := h.1
  refine ⟨by omega, fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := h.exists_iterate_eq (x := m - 1 - x) (y := m - 1) (by omega) (by omega)
  have it : ∀ k, ∀ y < m, (step m (m - 1 - a) (m - 1 - j))^[k] (m - 1 - y) =
      m - 1 - (step m a j)^[k] y := by
    intro k
    induction k with
    | zero => intro y _; rfl
    | succ k ih =>
      intro y hy
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step_reflect ha hj hy,
        ih _ (step_lt (by omega))]
  refine ⟨k, ?_⟩
  have := it k (m - 1 - x) (by omega)
  rwa [hk, Nat.sub_self, show m - 1 - (m - 1 - x) = x by omega] at this

/-- Points above `j` come down by `m - a` at each step, until they are below `m - a`. -/
theorem exists_iterate_eq_mod (ha : a < m) (hj : j < m - a) :
    ∀ x < m, ∃ k, (step m a j)^[k] x = x % (m - a) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    by_cases h : x < m - a
    · exact ⟨0, (Nat.mod_eq_of_lt h).symm⟩
    · obtain ⟨k, hk⟩ := ih (x - (m - a)) (by omega) (by omega)
      refine ⟨k + 1, ?_⟩
      have : step m a j x = x - (m - a) := by
        unfold step
        rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega
      rw [Function.iterate_succ_apply, this, hk]
      exact (Nat.mod_eq_sub_mod (by omega)).symm

/-- **Cuts of the first return to `0, …, m - a - 1`**: display (10), p. 7, one inclusion. -/
theorem IsCut.of_return (h : IsCut (m - a) (a % (m - a)) j) (ha : a < m) : IsCut m a j := by
  have hj := h.1
  -- one step below follows from some steps above
  have one : ∀ x < m - a, ∃ k, (step m a j)^[k] x = step (m - a) (a % (m - a)) j x := by
    intro x hx
    obtain ⟨k, hk⟩ := exists_iterate_eq_mod ha hj (step m a j x) (step_lt (by omega))
    refine ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply, hk]
    unfold step
    set c := if x < j then x + 1 else if x = j then 0 else x with hc
    have hc' : c < m - a := by rw [hc]; split_ifs <;> omega
    rw [Nat.mod_eq_of_lt (by omega : c + a < m), Nat.add_mod_mod]
  have many : ∀ k, ∀ x < m - a,
      ∃ i, (step m a j)^[i] x = (step (m - a) (a % (m - a)) j)^[k] x := by
    intro k
    induction k with
    | zero => exact fun x _ => ⟨0, rfl⟩
    | succ k ih =>
      intro x hx
      obtain ⟨i, hi⟩ := one x hx
      obtain ⟨i', hi'⟩ := ih _ (step_lt (m := m - a) (a := a % (m - a)) (j := j) (x := x) (by omega))
      exact ⟨i' + i, by rw [Function.iterate_add_apply, hi, hi', Function.iterate_succ_apply]⟩
  refine ⟨by omega, fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := exists_iterate_eq_mod ha hj x hx
  obtain ⟨k', hk'⟩ := h.2 _ (Nat.mod_lt x (by omega : 0 < m - a))
  obtain ⟨i, hi⟩ := many k' _ (Nat.mod_lt x (by omega : 0 < m - a))
  exact ⟨i + k, by rw [Function.iterate_add_apply, hk, hi, hk']⟩

/-- When the last point is a cut, `a + 1` is prime to `m`. -/
theorem IsCut.coprime (h : IsCut m a (m - 1)) : m.Coprime (a + 1) := by
  have hm := h.1
  have it : ∀ k, ∀ x < m, (step m a (m - 1))^[k] x ≡ x + k * (a + 1) [MOD m] := by
    intro k
    induction k with
    | zero => intro x _; simp [Nat.ModEq.refl]
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply]
      refine (ih _ (step_lt (by omega))).trans ?_
      have : step m a (m - 1) x ≡ x + (a + 1) [MOD m] := by
        refine (Nat.mod_modEq _ _).trans ?_
        split_ifs with h1 h2
        · exact congrArg (· % m) (by ring)
        · have : x + (a + 1) = 0 + a + m := by omega
          rw [this]; exact (Nat.add_modEq_right).symm
        · omega
      exact (this.add_right _).trans (congrArg (· % m) (by ring))
  rcases Nat.lt_or_ge 1 m with h1 | h1
  · obtain ⟨k, hk⟩ := h.2 1 h1
    have := it k 1 h1
    rw [hk] at this
    have d : m ∣ 1 + k * (a + 1) := (Nat.modEq_zero_iff_dvd).1 this.symm
    exact Nat.dvd_one.1 ((Nat.dvd_add_left ((Nat.gcd_dvd_right m (a + 1)).mul_left k)).1
      ((Nat.gcd_dvd_left m (a + 1)).trans d))
  · rw [show m = 1 by omega]; exact Nat.coprime_one_left _

/-- The cuts, and their number (`Z(m, a)` and `z(m, a)` in the source, p. 5). -/
def cuts (m a : ℕ) : Set ℕ := {j | IsCut m a j}

theorem finite_cuts (m a : ℕ) : (cuts m a).Finite := (Set.finite_Iio m).subset fun _ h => h.1

noncomputable def cutCount (m a : ℕ) : ℕ := (cuts m a).ncard

/-- **Lemma 3.3(b), p. 6**, one inequality. -/
theorem cutCount_le_reflect (ha : a < m) : cutCount m a ≤ cutCount m (m - 1 - a) := by
  refine Set.ncard_le_ncard_of_injOn (fun j => m - 1 - j) (fun j hj => IsCut.reflect hj ha) ?_
    (finite_cuts _ _)
  intro i hi j hj h
  have hi := hi.1
  have hj := hj.1
  simp only at h
  omega

theorem cutCount_reflect (ha : a < m) : cutCount m (m - 1 - a) = cutCount m a := by
  refine le_antisymm ?_ (cutCount_le_reflect ha)
  have := cutCount_le_reflect (m := m) (a := m - 1 - a) (by omega)
  rwa [show m - 1 - (m - 1 - a) = a by omega] at this

/-- Lemma 3.3(a), p. 6, one inequality. -/
theorem one_le_cutCount_zero (hm : 0 < m) : 1 ≤ cutCount m 0 := by
  refine (Set.ncard_pos (finite_cuts _ _)).2 ⟨m - 1, by omega, fun x hx => ⟨m - x, ?_⟩⟩
  have it : ∀ k, x + k < m → (step m 0 (m - 1))^[k] x = x + k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (by omega), step, ite_eq_left (by omega), add_zero,
        Nat.mod_eq_of_lt (by omega)]
      rfl
  rw [show m - x = (m - 1 - x) + 1 by omega, Function.iterate_succ_apply', it _ (by omega), step,
    ite_eq_right (by omega), ite_eq_left (by omega)]
  simp

/-- **Lemma 3.3(d), display (8), p. 6**, as a lower bound. -/
theorem cutCount_add_le (ha : a < m) :
    cutCount (m - a) (a % (m - a)) + cutCount (a + 1) ((m - 1 - a) % (a + 1)) ≤
      cutCount m a + if (m + 1).Coprime (a + 1) then 1 else 0 := by
  set P := cuts (m - a) (a % (m - a)) with hP
  set Q := (fun j => m - 1 - j) '' cuts (a + 1) ((m - 1 - a) % (a + 1)) with hQ
  have hPs : P ⊆ cuts m a := fun j hj => IsCut.of_return hj ha
  have hQs : Q ⊆ cuts m a := by
    rintro _ ⟨j, hj, rfl⟩
    have h1 : IsCut m (m - 1 - a) j := by
      refine IsCut.of_return ?_ (by omega)
      rw [show m - (m - 1 - a) = a + 1 by omega]
      exact hj
    have := h1.reflect (by omega)
    rwa [show m - 1 - (m - 1 - a) = a by omega] at this
  have hQc : Q.ncard = cutCount (a + 1) ((m - 1 - a) % (a + 1)) := by
    refine Set.InjOn.ncard_image fun i hi j hj (h : m - 1 - i = m - 1 - j) => ?_
    have hi := hi.1
    have hj := hj.1
    omega
  have hPQ : P ∩ Q ⊆ {m - a - 1} := by
    rintro _ ⟨h1, j, hj, rfl⟩
    have h1 : m - 1 - j < m - a := h1.1
    have hj := hj.1
    simp only [Set.mem_singleton_iff]
    omega
  have hcard : (P ∩ Q).ncard ≤ if (m + 1).Coprime (a + 1) then 1 else 0 := by
    split_ifs with hc
    · exact (Set.ncard_le_ncard hPQ).trans (Set.ncard_singleton _).le
    · rw [Nat.le_zero, Set.ncard_eq_zero ((finite_cuts _ _).inter_of_left _)]
      refine Set.eq_empty_iff_forall_notMem.2 fun x hx => hc ?_
      have hx1 : IsCut (m - a) (a % (m - a)) x := hx.1
      rw [hPQ hx] at hx1
      have h2 := hx1.coprime
      have h3 : (m - a).Coprime (a + 1) := by
        have e : a % (m - a) + 1 ≡ a + 1 [MOD m - a] := (Nat.mod_modEq _ _).add_right 1
        rw [Nat.Coprime, Nat.gcd_comm] at h2 ⊢
        rw [← e.gcd_eq]; exact h2
      rw [show m + 1 = (m - a) + (a + 1) by omega]
      exact (Nat.coprime_add_self_left).2 h3
  have := Set.ncard_union_add_ncard_inter P Q (finite_cuts _ _) ((finite_cuts _ _).image _)
  have hle := Set.ncard_le_ncard (Set.union_subset hPs hQs) (finite_cuts _ _)
  rw [← hQc]
  change P.ncard + Q.ncard ≤ (cuts m a).ncard + _
  omega

/-! ### From cuts to the ends `j` and `j + 1` -/

/-- All cuts of `m` and `a` have the same parity: that of `(m - 1) * (a + 1)`. -/
theorem IsCut.parity (h : IsCut m a j) : (Even j ↔ Even ((m - 1) * (a + 1))) := by
  have : NeZero m := ⟨by have := h.1; omega⟩
  have hc := (isCycleOn_iff a ⟨j, h.1⟩).2 h
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := h.1; omega⟩
  have hadd : ∀ b : ℕ, Equiv.addRight (Fin.ofNat (n + 1) b) = finRotate (n + 1) ^ b := by
    intro b
    induction b with
    | zero => ext x; simp
    | succ b ih =>
      rw [pow_succ', ← ih]
      ext x
      simp only [Equiv.coe_addRight, Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add,
        Fin.val_ofNat, Nat.add_mod_mod, Fin.val_one', add_assoc]
      exact (((Nat.mod_modEq b (n + 1)).add_right 1).add_left x.val).symm
  have hs : Equiv.Perm.sign (cutShift (n + 1) a ⟨j, h.1⟩) = (-1) ^ (j + n * a) := by
    rw [cutShift, hadd, Equiv.Perm.sign_trans, Fin.sign_cycleRange, map_pow, sign_finRotate,
      ← pow_mul, Nat.add_sub_cancel, ← pow_add, add_comm]
  have hs' : Equiv.Perm.sign (cutShift (n + 1) a ⟨j, h.1⟩) = (-1) ^ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have e : cutShift (0 + 1) a ⟨j, h.1⟩ = 1 := Equiv.ext fun x => Subsingleton.elim (α := Fin 1) _ _
      rw [e]; simp
    · have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
      have hcyc : (cutShift (n + 1) a ⟨j, h.1⟩).IsCycle := by
        refine (Equiv.Perm.isCycle_iff_exists_isCycleOn).2 ⟨Set.univ, Set.nontrivial_univ, hc, ?_⟩
        simp
      have hsupp : (cutShift (n + 1) a ⟨j, h.1⟩).supportFinset = Finset.univ :=
        Finset.eq_univ_iff_forall.2 fun x => Equiv.Perm.mem_supportFinset_iff.2
          (hc.apply_ne Set.nontrivial_univ (Set.mem_univ x))
      rw [hcyc.sign, hsupp, Finset.card_univ, Fintype.card_fin, pow_succ]
      simp
  have hp : Even (j + n * a) ↔ Even n := by
    have := hs.symm.trans hs'
    rcases Nat.even_or_odd (j + n * a) with h1 | h1 <;> rcases Nat.even_or_odd n with h2 | h2
    · exact iff_of_true h1 h2
    · rw [h1.neg_one_pow, h2.neg_one_pow] at this; exact absurd this (by decide)
    · rw [h1.neg_one_pow, h2.neg_one_pow] at this; exact absurd this (by decide)
    · exact iff_of_false (Nat.not_even_iff_odd.2 h1) (Nat.not_even_iff_odd.2 h2)
  rw [Nat.add_sub_cancel]
  simp only [Nat.even_add, Nat.even_mul, Nat.even_add_one] at hp ⊢
  tauto

theorem isCut_mod_iff : IsCut m (a % m) j ↔ IsCut m a j := by
  have : step m (a % m) j = step m a j := funext fun x => by unfold step; rw [Nat.add_mod_mod]
  rw [IsCut, IsCut, this]

theorem two_mul_cutCount_le [NeZero m] (a : ℕ) :
    2 * cutCount m a ≤ (cutEnds m a).ncard + m % 2 := by
  set Z : Set (Fin m) := {j | IsCut m a j} with hZ
  have hval : Fin.val '' Z = cuts m a := by
    ext j
    exact ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun h => ⟨⟨j, h.1⟩, h, rfl⟩⟩
  have hZc : Z.ncard = cutCount m a := by
    rw [cutCount, ← hval, Set.ncard_image_of_injective _ Fin.val_injective]
  have hends : cutEnds m a = Z ∪ (· + 1) '' Z := by
    ext x
    simp only [cutEnds, isCycleOn_iff, hZ, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, hj, rfl | rfl⟩
      · exact .inl hj
      · exact .inr ⟨j, hj, rfl⟩
    · rintro (h | ⟨j, hj, rfl⟩)
      · exact ⟨x, h, .inl rfl⟩
      · exact ⟨j, hj, .inr rfl⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  -- a cut and its successor have opposite parities, unless the successor is `0`
  have hwrap : ∀ y ∈ Z, y + 1 ∈ Z → y.val = m - 1 ∧ m % 2 = 1 := by
    intro y hy hy1
    have p := (IsCut.parity hy).trans (IsCut.parity hy1).symm
    have hv : (y + 1).val = (y.val + 1) % m := by
      rw [Fin.val_add, show ((1 : Fin m) : ℕ) = 1 % m from Fin.val_ofNat .., Nat.add_mod_mod]
    rw [hv, Nat.even_iff, Nat.even_iff] at p
    have := y.2
    rcases Nat.lt_or_ge (y.val + 1) m with h | h
    · rw [Nat.mod_eq_of_lt h] at p; omega
    · have e : y.val + 1 = m := by omega
      rw [e, Nat.mod_self] at p; omega
  have hinter : (Z ∩ (· + 1) '' Z).ncard ≤ m % 2 := by
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · rw [h, Nat.le_zero, Set.ncard_eq_zero (Set.toFinite _)]
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro _ ⟨h1, y, hy, rfl⟩
      have := (hwrap y hy h1).2
      omega
    · rw [h]
      refine (Set.ncard_le_one (Set.toFinite _)).2 ?_
      rintro _ ⟨h1, y, hy, rfl⟩ _ ⟨h2, z, hz, rfl⟩
      rw [Fin.ext ((hwrap y hy h1).1.trans (hwrap z hz h2).1.symm)]
  have := Set.ncard_union_add_ncard_inter Z ((· + 1) '' Z) (Set.toFinite _) (Set.toFinite _)
  rw [← hends, Set.ncard_image_of_injective _ (add_left_injective 1), hZc] at this
  omega

/-- **`HasManyCuts` from a bound on the count**, stated for shifts below `m`. -/
theorem hasManyCuts_of_cutCount
    (H : ∀ m, 3 ≤ m → ∀ a, ∃ k < 3, m + 2 * (m % 2) < 4 * cutCount m ((a + k) % m)) :
    HasManyCuts := by
  intro m _ hm a
  obtain ⟨k, hk, h⟩ := H m hm a
  refine ⟨k, hk, ?_⟩
  have e : cutCount m ((a + k) % m) = cutCount m (a + k) :=
    congrArg Set.ncard (Set.ext fun _ => isCut_mod_iff)
  have := two_mul_cutCount_le (m := m) (a + k)
  omega

end CyclicCut
