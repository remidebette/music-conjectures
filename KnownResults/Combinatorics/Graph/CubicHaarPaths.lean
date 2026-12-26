module

public import KnownResults.Combinatorics.Graph.HaarPaths
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Fin.Basic

/-!
# Hamilton paths of cubic Haar graphs from cyclic permutations

`cutShift m a j` is the permutation of `Fin m` that first turns `0, 1, …, j` by one step
(`Fin.cycleRange`), then adds `a`. When it is a single cycle, it gives Hamilton paths of a cubic
Haar graph that use the edge of the offset `u` at every other step.

* **`HaarPath.mem_ends_of_isCycleOn`**: with `δ = s - t` of order `m`, `v = u - s` returning to the
  multiples of `δ` after `h` steps at `h • v = α • δ`, and `k < h`, if `cutShift m (α + k) j` is one
  cycle then `s + j • δ`, `u + j • δ` and `u + (j + 1) • δ` are ends of Hamilton paths from `0`.

**Source.** J. Chen, J. Ou, Y.-L. Qin, B. Xia and K. Yuan, "Hamilton cycles in generalized dihedral
Cayley graphs and digraphs", preprint, [arXiv:1810.13311](https://arxiv.org/abs/1810.13311) (v3),
Lemma 3.7, pp. 11–13. The path is written here by a formula for its `i`-th vertex, where they
follow a map and exclude its cycles.
-/

@[expose] public section

/-- The permutation `τ_j λ_a` of the source (p. 5): turn `0, 1, …, j` by one step, then add `a`. -/
def cutShift (m : ℕ) [NeZero m] (a : ℕ) (j : Fin m) : Equiv.Perm (Fin m) :=
  (Fin.cycleRange j).trans (Equiv.addRight (Fin.ofNat m a))

namespace HaarPath

variable {A : Type*} [AddCommGroup A] {S : Set A} {δ v s t u : A} {m h α k : ℕ} [NeZero m]

omit [NeZero m] in
private theorem smul_add_val (hδ : addOrderOf δ = m) (x y : Fin m) :
    (x + y).val • δ = x.val • δ + y.val • δ := by
  have := mod_addOrderOf_nsmul δ (x.val + y.val)
  rwa [hδ, ← Fin.val_add, add_smul] at this

private theorem smul_ofNat_val (hδ : addOrderOf δ = m) (a : ℕ) :
    (Fin.ofNat m a).val • δ = a • δ := by
  have := mod_addOrderOf_nsmul δ a
  rwa [hδ] at this

omit [NeZero m] in
private theorem smul_val_injective (hδ : addOrderOf δ = m) {x y : Fin m}
    (hxy : x.val • δ = y.val • δ) : x = y :=
  Fin.ext (nsmul_injOn_Iio_addOrderOf (by simp [hδ]) (by simp [hδ]) hxy)

/-- **Lemma 3.7, pp. 11–13 of the preprint.** -/
theorem exists_of_isCycleOn {C : AddSubgroup A} [Finite C] (hs : s ∈ S) (ht : t ∈ S) (hu : u ∈ S)
    (hst : s - t = δ) (hus : u - s = v) (hδ : addOrderOf δ = m) (hh : 0 < h)
    (hmin : ∀ i, 0 < i → i < h → i • v ∉ AddSubgroup.zmultiples δ) (hα : h • v = α • δ)
    (hδC : δ ∈ C) (hvC : v ∈ C) (hcard : Nat.card C = m * h) (hk : k < h) {j : Fin m}
    (hj : (cutShift m (α + k) j).IsCycleOn Set.univ) :
    ∃ l, HaarPath S C {z | z - (s + j.val • δ) ∈ C} 0 (s + j.val • δ) l ∧
      ∀ x ∈ C, (x, x + u) ∈ l := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  set σ := cutShift m (α + k) j with hσ
  have hσu : σ.IsCycleOn ((Finset.univ : Finset (Fin m)) : Set (Fin m)) := by simpa using hj
  -- `σ`, as points of the group
  have hστ : ∀ x, (σ x).val • δ = (Fin.cycleRange j x).val • δ + (α + k) • δ := fun x => by
    rw [hσ, cutShift, Equiv.trans_apply, Equiv.coe_addRight, smul_add_val hδ, smul_ofNat_val hδ]
  let L : ℕ → Fin m := fun i => (σ ^ (i + 1)) j
  have hLs : ∀ i, L (i + 1) = σ (L i) := fun i => by
    simp only [L, pow_succ' σ (i + 1), Equiv.Perm.mul_apply]
  have hLm : L (m - 1) = j := by
    have := hσu.pow_card_apply (Finset.mem_univ j)
    rw [Finset.card_univ, Fintype.card_fin] at this
    simp only [L, Nat.sub_add_cancel hm, this]
  have hLinj : ∀ i < m, ∀ i' < m, L i = L i' → i = i' := fun i hi i' hi' he => by
    have := (hσu.pow_apply_eq_pow_apply (Finset.mem_univ j)).1 he
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' 1 this) hi hi'
  let y : ℕ → A := fun r =>
    (L (r / h)).val • δ - (α + k) • δ + (r % h) • v + (min (r % h) k) • δ
  have hL0 : (L 0).val • δ = (α + k) • δ := by
    have : L 0 = σ j := by simp [L]
    rw [this, hστ, Fin.cycleRange_self]; simp
  have hNpos : 0 < m * h := Nat.mul_pos hm hh
  have hdiv : ∀ i ≤ m * h - 1, i / h < m := fun i hi =>
    (Nat.div_lt_iff_lt_mul hh).2 (by omega)
  have hlast : y (m * h - 1) + u = s + j.val • δ := by
    have e : m * h - 1 = h * (m - 1) + (h - 1) := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring_nf; omega
    have e1 : (m * h - 1) / h = m - 1 := by
      rw [e, Nat.mul_add_div hh, Nat.div_eq_of_lt (by omega), add_zero]
    have e2 : (m * h - 1) % h = h - 1 := by
      rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hv : (h - 1) • v = α • δ - v := by
      rw [← hα, eq_sub_iff_add_eq, ← succ_nsmul, Nat.sub_add_cancel hh]
    simp only [y, e1, e2, hLm, hv, Nat.min_eq_right (by omega : k ≤ h - 1), add_smul]
    rw [← hus]; abel
  rw [← hlast]
  refine exists_of_seq hu y ?_ (by omega) (fun i _ => ?_) (fun i hi i' hi' he => ?_) fun i hi => ?_
  · simp [y, hL0]
  · exact C.add_mem (C.add_mem (C.sub_mem (C.nsmul_mem hδC _) (C.nsmul_mem hδC _))
      (C.nsmul_mem hvC _)) (C.nsmul_mem hδC _)
  · -- the column is determined, then the row
    have hcol : ∀ i i' : ℕ, y i = y i' → i % h ≤ i' % h → i % h = i' % h := by
      intro i i' he hle
      by_contra hne
      refine hmin (i' % h - i % h) (by omega) ((Nat.sub_le _ _).trans_lt (Nat.mod_lt _ hh)) ?_
      obtain ⟨d, hd⟩ : ∃ d, i' % h = i % h + d := ⟨_, (Nat.add_sub_cancel' hle).symm⟩
      have hz := AddSubgroup.mem_zmultiples δ
      have : d • v = (L (i / h)).val • δ - (L (i' / h)).val • δ + (min (i % h) k) • δ
          - (min (i' % h) k) • δ := by
        have he' := he
        simp only [y] at he'
        rw [hd, add_smul (i % h) d v, ← hd] at he'
        have h0 := sub_eq_zero.2 he'
        rw [← sub_eq_zero, ← neg_eq_zero, ← h0]
        abel
      rw [hd, Nat.add_sub_cancel_left, this]
      exact AddSubgroup.sub_mem _ (AddSubgroup.add_mem _ (AddSubgroup.sub_mem _
        (AddSubgroup.nsmul_mem _ hz _) (AddSubgroup.nsmul_mem _ hz _))
        (AddSubgroup.nsmul_mem _ hz _)) (AddSubgroup.nsmul_mem _ hz _)
    have hc : i % h = i' % h :=
      (le_total (i % h) (i' % h)).elim (hcol i i' he) fun hle => (hcol i' i he.symm hle).symm
    simp only [y, hc, add_left_inj, sub_left_inj] at he
    have hq := hLinj _ (hdiv i hi) _ (hdiv i' hi') (smul_val_injective hδ he)
    rw [← Nat.div_add_mod i h, ← Nat.div_add_mod i' h, hq, hc]
  · rcases Nat.lt_or_ge (i % h + 1) h with hc | hc
    · -- inside a row
      have e1 : (i + 1) / h = i / h := by
        rw [Nat.succ_div, ite_eq_right, add_zero]
        intro hd
        have := Nat.mod_eq_zero_of_dvd hd
        rw [Nat.add_mod, Nat.mod_eq_of_lt (a := i % h + 1 % h)] at this
        · rcases Nat.lt_or_ge 1 h with h1 | h1
          · rw [Nat.mod_eq_of_lt h1] at this; omega
          · omega
        · rw [Nat.mod_eq_of_lt (by omega : 1 < h)]; exact hc
      have e2 : (i + 1) % h = i % h + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < h), Nat.mod_eq_of_lt hc]
      rcases Nat.lt_or_ge (i % h) k with hck | hck
      · have : y i + u - y (i + 1) = t := by
          simp only [y, e1, e2, Nat.min_eq_left hck.le, Nat.min_eq_left (Nat.succ_le_of_lt hck),
            add_smul (i % h) 1, one_smul]
          rw [← hus, ← hst]; abel
        rwa [this]
      · have : y i + u - y (i + 1) = s := by
          simp only [y, e1, e2, Nat.min_eq_right hck, Nat.min_eq_right (hck.trans (Nat.le_succ _)),
            add_smul (i % h) 1, one_smul]
          rw [← hus]; abel
        rwa [this]
    · -- from one row to the next
      have hcm : i % h = h - 1 := by have := Nat.mod_lt i hh; omega
      have hi1 : i + 1 = h * (i / h + 1) := by
        have := Nat.div_add_mod i h; rw [Nat.mul_succ]; omega
      have e1 : (i + 1) / h = i / h + 1 := by rw [hi1, Nat.mul_div_cancel_left _ hh]
      have e2 : (i + 1) % h = 0 := by rw [hi1, Nat.mul_mod_right]
      have hv : (h - 1) • v = α • δ - v := by
        rw [← hα, eq_sub_iff_add_eq, ← succ_nsmul, Nat.sub_add_cancel hh]
      have hrow : i / h + 1 < m := by
        have : h * (i / h + 1) < h * m := by rw [← hi1, Nat.mul_comm h m]; omega
        exact Nat.lt_of_mul_lt_mul_left this
      have hne : L (i / h) ≠ j := fun he => by
        have := hLinj (i / h) (by omega) (m - 1) (by omega) (he.trans hLm.symm)
        omega
      have hy : y i + u - y (i + 1) =
          (L (i / h)).val • δ - (Fin.cycleRange j (L (i / h))).val • δ + s := by
        simp only [y, e1, e2, hcm, hLs, hστ, hv, Nat.min_eq_right (by omega : k ≤ h - 1),
          Nat.zero_min, zero_smul, add_smul]
        rw [← hus]; abel
      rw [hy]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [Fin.coe_cycleRange_of_lt hlt, add_smul, one_smul]
        have : (L (i / h)).val • δ - ((L (i / h)).val • δ + δ) + s = t := by rw [← hst]; abel
        rwa [this]
      · rw [Fin.cycleRange_of_gt hgt, sub_self, zero_add]; exact hs

/-- The three ends of Lemma 3.7. -/
theorem mem_ends_of_isCycleOn {C : AddSubgroup A} [Finite C] (hs : s ∈ S) (ht : t ∈ S) (hu : u ∈ S)
    (hst : s - t = δ) (hus : u - s = v) (hδ : addOrderOf δ = m) (hh : 0 < h)
    (hmin : ∀ i, 0 < i → i < h → i • v ∉ AddSubgroup.zmultiples δ) (hα : h • v = α • δ)
    (hδC : δ ∈ C) (hvC : v ∈ C) (hcard : Nat.card C = m * h) (hk : k < h) {j : Fin m}
    (hj : (cutShift m (α + k) j).IsCycleOn Set.univ) :
    s + j.val • δ ∈ ends S C ∧ u + j.val • δ ∈ ends S C ∧ u + (j.val + 1) • δ ∈ ends S C := by
  obtain ⟨l, hl, hall⟩ := exists_of_isCycleOn hs ht hu hst hus hδ hh hmin hα hδC hvC hcard hk hj
  have key : ∀ i : ℕ, s + j.val • δ - i • δ ∈ S → u + i • δ ∈ ends S C := fun i hi => by
    obtain ⟨l', hl'⟩ := hl.rotate (hall _ (C.nsmul_mem hδC i)) hi
    refine ⟨l', ?_⟩
    rw [add_comm u]
    convert hl' using 1
    ext z
    have : i • δ + u - (s + j.val • δ) ∈ C := by
      rw [show i • δ + u - (s + j.val • δ) = v + i • δ - j.val • δ by rw [← hus]; abel]
      exact C.sub_mem (C.add_mem hvC (C.nsmul_mem hδC _)) (C.nsmul_mem hδC _)
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← C.add_mem_cancel_right this]
    simp
  refine ⟨⟨l, hl⟩, key _ (by simpa using hs), key _ ?_⟩
  rw [add_smul, one_smul, ← hst]
  simpa [sub_add_eq_sub_sub] using ht

end HaarPath
