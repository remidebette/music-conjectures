module

public import MusicConjectures.Paths.ClassWalks
public import MusicConjectures.Paths.TwoHalves

/-!
# The lift of a closed walk with one more step

A closed walk modulo a subgroup `K` is moved by `t` after one round (`ClassWalks.lean`). `y`
is a step in `K`.

* `ClassWalks.Walk.exists_tour`: if the multiples of `y` are one half of `K` and `t` is
  in the other half, the lift is one bundle of tours modulo `y`, through twice as many
  classes.
* **`ClassWalks.Walk.exists_parts`**: the lift and the step `y` fall into parts, one for each class
  of `K` modulo `y` and `t`, each a copy of a group with two steps.
* `ClassWalks.Walk.exists_halves`: two halves, if `t` is a multiple of `y`.
-/

@[expose] public section

namespace ClassWalks

open SimpleGraph LiftedTours

variable {A : Type*} [AddCommGroup A] {K : AddSubgroup A} {s t : A} {d m : ℕ} {q : ℤ → A}

namespace Walk

variable (W : Walk K d q t)
include W

/-- **The lift is one bundle of tours modulo `s`** when the multiples of `s` are one half of `K` and
the walk ends in the other half. -/
theorem exists_tour (hs : ∀ k ∈ K, k ∈ AddSubgroup.zmultiples s ∨
      k - t ∈ AddSubgroup.zmultiples s) (sK : s ∈ K) (ht : t ∉ AddSubgroup.zmultiples s)
    (order : ∀ y : ℤ, y • s = 0 ↔ (m : ℤ) ∣ y) (hd : 3 ≤ d) :
    ∃ g, Tour s m (d * 2) q g ∧ graph s q = lift K q := by
  have two : t + t ∈ AddSubgroup.zmultiples s := (hs _ (K.add_mem W.mem W.mem)).elim id fun h =>
    absurd (by simpa using h) ht
  obtain ⟨g, hg⟩ := AddSubgroup.mem_zmultiples_iff.1 two
  have le : AddSubgroup.zmultiples s ≤ K := by rwa [AddSubgroup.zmultiples_le]
  have T : Tour s m (d * 2) q g := by
    refine tour_of_classes order (fun i => ?_) (fun x => ?_) fun i j h => ?_
    · have := W.shift_mul 2 i
      rw [hg, ← two_zsmul, ← this]; congr 1; push_cast; ring
    · obtain ⟨i, k, hk, rfl⟩ := W.exists_place x
      rcases hs k hk with h | h
      · exact ⟨i, by simpa using h⟩
      · exact ⟨i + d, by rw [W.shift]; convert h using 1; abel⟩
    · obtain ⟨n, hn⟩ := W.inj (le h)
      obtain rfl : i = j + n * d := by linarith
      rw [W.shift_mul, add_sub_cancel_left] at h
      obtain ⟨l, rfl | rfl⟩ := Int.even_or_odd' n
      · exact ⟨l, by push_cast; ring⟩
      · refine absurd ?_ ht
        rw [add_smul, one_smul, mul_comm, mul_smul, two_zsmul] at h
        exact (AddSubgroup.add_mem_cancel_left _ (AddSubgroup.zsmul_mem _ two l)).1 h
  refine ⟨g, T, ?_⟩
  ext x x'
  obtain ⟨i, y, rfl⟩ := T.surj x
  rw [graph_adj T (by omega)]
  exact (W.lift_adj hd (le (AddSubgroup.zsmul_mem_zmultiples s y))).symm

omit W in
/-- The places `(i, k)` that are the place `(0, 0)`, when `k` counts the steps `y`. -/
def periodOf (d : ℕ) (t y : A) : AddSubgroup (ℤ × ℤ) where
  carrier := {z | ∃ n : ℤ, z.1 = n * d ∧ n • t + z.2 • y = 0}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ ⟨n, h1, h2⟩ ⟨n', h3, h4⟩
    refine ⟨n + n', by simp only [Prod.fst_add] at *; rw [h1, h3]; ring, ?_⟩
    simp only [Prod.mk_add_mk] at *
    rw [← add_zero (0 : A), ← h2]; nth_rw 2 [h2]; rw [← h4]; module
  neg_mem' := by
    rintro ⟨i, k⟩ ⟨n, h1, h2⟩
    refine ⟨-n, by simp only [Prod.neg_mk] at *; rw [h1]; ring, ?_⟩
    simp only [Prod.neg_mk] at *
    rw [← neg_zero, ← h2]; module

/-- **The parts of a walk.** `K` falls into `n + 1` classes modulo the subgroup of `y` and of the
end `t` of the walk, those of the first multiples of `h`. The lift and the step `y` fall into
`n + 1` parts, each a copy of a group with two steps, one along the walk and one that is `y`. Each
part is the one before moved by `h`. If `t` is a multiple of `y`, the walk is, in a part, a bundle of
tours modulo the step `y`. -/
theorem exists_parts (hd : 3 ≤ d) {y h : A} {n : ℕ} (yK : y ∈ K) (hK : h ∈ K)
    (cover : ∀ k ∈ K, ∃ i : Fin (n + 1), k - (i : ℕ) • h ∈ AddSubgroup.closure {y, t})
    (out : ∀ i j : Fin (n + 1), (i : ℕ) • h - (j : ℕ) • h ∈ AddSubgroup.closure {y, t} → i = j)
    (y3 : 3 ≤ addOrderOf y) :
    ∃ (B : Type) (_ : AddCommGroup B) (u v : B) (φ : B × Fin (n + 1) ≃ A), ColourSwitch.Steps u v ∧
      AddSubgroup.closure {u, v} = ⊤ ∧ (∀ k : ℕ, k • v ≠ u) ∧
      (∀ γ : ℤ, t = γ • y → LiftedTours.Tour v (addOrderOf y) d (fun i => i • u) γ) ∧
      (∀ b (i : Fin n), φ (b, i.succ) = φ (b, i.castSucc) + h) ∧
      (∀ b i, φ (b + v, i) = φ (b, i) + y) ∧
      TwoHalves.double φ (circulantGraph {u, v}) = lift K q ⊔ circulantGraph {y} := by
  have zK : ∀ k : ℤ, k • y ∈ K := fun k => K.zsmul_mem yK k
  let hh : Fin (n + 1) → A := fun β => (β : ℕ) • h
  have hhK : ∀ β, hh β ∈ K := fun β => K.nsmul_mem hK _
  let pl : ℤ → ℤ → Fin (n + 1) → A := fun i k β => q i + (k • y + hh β)
  have plK : ∀ (k : ℤ) β, k • y + hh β ∈ K := fun k β => K.add_mem (zK k) (hhK β)
  -- when two places are the same
  have same : ∀ {i k i' k' : ℤ} {β β'}, pl i k β = pl i' k' β' ↔
      β = β' ∧ ∃ n : ℤ, i' - i = n * d ∧ n • t + (k' - k) • y = 0 := by
    intro i k i' k' β β'
    constructor
    · intro e
      obtain ⟨n, hn⟩ := W.inj (i := i') (j := i) (by
        rw [sub_eq_sub_iff_add_eq_add.2 (e.symm.trans (add_comm _ _))]
        exact K.sub_mem (plK k β) (plK k' β'))
      obtain rfl : i' = i + n * d := by linarith
      simp only [pl] at e
      rw [W.shift_mul, add_assoc, add_left_cancel_iff] at e
      have e3 : β = β' := by
        refine out _ _ ?_
        have : (β : ℕ) • h - (β' : ℕ) • h = n • t + (k' - k) • y := by
          rw [sub_smul (M := A), sub_eq_iff_eq_add]
          have := congrArg (· - k • y) e
          simp only [add_sub_cancel_left] at this
          change (β : ℕ) • h = _
          exact this.trans (by simp only [hh]; abel)
        rw [this]
        exact add_mem (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) n)
          (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)
      subst e3
      refine ⟨rfl, n, by ring, ?_⟩
      rw [← add_assoc, add_right_cancel_iff] at e
      rw [sub_smul, ← add_sub_assoc, ← e, sub_self]
    · rintro ⟨rfl, n, h1, h2⟩
      obtain rfl : i' = i + n * d := by linarith
      simp only [pl]
      rw [W.shift_mul, add_assoc, ← add_assoc (n • t), add_left_cancel_iff, add_right_cancel_iff]
      rw [sub_smul, ← add_sub_assoc, sub_eq_zero] at h2
      exact h2.symm
  let B := (ℤ × ℤ) ⧸ periodOf d t y
  have mem : ∀ (z z' : ℤ × ℤ) β, -z + z' ∈ periodOf d t y ↔ pl z.1 z.2 β = pl z'.1 z'.2 β :=
    fun z z' β => by
      rw [same]
      simp only [true_and]
      change (∃ n : ℤ, -z.1 + z'.1 = n * d ∧ n • t + (-z.2 + z'.2) • y = 0) ↔ _
      simp only [neg_add_eq_sub]
  let g : B × Fin (n + 1) → A := fun b => Quotient.lift (fun z : ℤ × ℤ => pl z.1 z.2 b.2)
    (fun z z' e => (mem z z' _).1 (QuotientAddGroup.leftRel_apply.1 e)) b.1
  have g0 : ∀ (i k : ℤ) β, g (QuotientAddGroup.mk (i, k), β) = pl i k β := fun _ _ _ => rfl
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨⟨i, k⟩, β⟩ ⟨⟨i', k'⟩, β'⟩ e
      change pl i k β = pl i' k' β' at e
      obtain rfl := (same.1 e).1
      exact Prod.ext (Quotient.sound (QuotientAddGroup.leftRel_apply.2 ((mem (i, k) (i', k') β).2
        e))) rfl
    · intro x
      obtain ⟨i, k, hk, rfl⟩ := W.exists_place x
      obtain ⟨β, hβ⟩ := cover k hk
      obtain ⟨l, j, hl⟩ := AddSubgroup.mem_closure_pair.1 hβ
      refine ⟨(QuotientAddGroup.mk (i + j * d, l), β), ?_⟩
      rw [g0]
      simp only [pl, hh]
      rw [W.shift_mul, add_assoc, ← add_assoc (j • t), add_comm (j • t), hl, sub_add_cancel]
  let φ : B × Fin (n + 1) ≃ A := Equiv.ofBijective g hg
  let u : B := QuotientAddGroup.mk (1, 0)
  let v : B := QuotientAddGroup.mk (0, 1)
  have m0 : ∀ (i k : ℤ) β, φ (QuotientAddGroup.mk (i, k), β) = pl i k β := fun _ _ _ => rfl
  have mv : ∀ (i k j l : ℤ) β, φ (QuotientAddGroup.mk (i, k) + QuotientAddGroup.mk (j, l), β) =
      pl (i + j) (k + l) β := fun _ _ _ _ _ => rfl
  have zero : ∀ {i k : ℤ}, (QuotientAddGroup.mk (i, k) : B) = 0 →
      ∃ n : ℤ, i = n * d ∧ n • t + k • y = 0 := fun e => (QuotientAddGroup.eq_zero_iff _).1 e
  have ne : ∀ {i k : ℤ}, i ≠ 0 → -2 ≤ i → i ≤ 2 → (QuotientAddGroup.mk (i, k) : B) ≠ 0 := by
    intro i k h1 h2 h3 e
    obtain ⟨n, h4, -⟩ := zero e
    have : (d : ℤ) ∣ i := ⟨n, by rw [h4]; ring⟩
    rcases lt_or_gt_of_ne h1 with h' | h'
    · have := Int.le_of_dvd (by omega) ((Int.dvd_neg).2 this); omega
    · have := Int.le_of_dvd h' this; omega
  have y0 : y ≠ 0 := fun h => by rw [h] at y3; simp at y3
  have st : ColourSwitch.Steps u v := by
    refine ⟨ne (i := 2) (k := 0) (by omega) (by omega) (by omega), fun e => ?_,
      fun e => ne (i := 1) (k := -1) (by omega) (by omega) (by omega)
        ((show (QuotientAddGroup.mk (1, -1) : B) = u - v from rfl).trans (sub_eq_zero.2 e)),
      ne (i := 1) (k := 1) (by omega) (by omega) (by omega)⟩
    obtain ⟨n, h1, h2⟩ := zero (i := 0) (k := 2) e
    obtain rfl : n = 0 := by
      rcases mul_eq_zero.1 h1.symm with h | h
      · exact h
      · omega
    have h' : (2 : ℕ) • y = 0 := by rw [← natCast_zsmul]; simpa using h2
    have := Nat.le_of_dvd two_pos (addOrderOf_dvd_of_nsmul_eq_zero h')
    omega
  have sum : ∀ i k : ℤ, (QuotientAddGroup.mk (i, k) : B) = i • u + k • v := fun i k => by
    change _ = QuotientAddGroup.mk (i • ((1, 0) : ℤ × ℤ) + k • ((0, 1) : ℤ × ℤ))
    congr 1; simp
  have gen : AddSubgroup.closure {u, v} = ⊤ := by
    refine (AddSubgroup.eq_top_iff' _).2 ?_
    rintro ⟨i, y⟩
    change (QuotientAddGroup.mk (i, y) : B) ∈ _
    rw [sum]
    exact add_mem (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)
  have zero' : ∀ {i k : ℤ}, i • u + k • v = 0 ↔ ∃ n : ℤ, i = n * d ∧ n • t + k • y = 0 :=
    fun {i k} => by rw [← sum]; exact QuotientAddGroup.eq_zero_iff _
  have T : ∀ γ : ℤ, t = γ • y → LiftedTours.Tour v (addOrderOf y) d (fun i => i • u) γ := by
    intro γ hγ
    refine LiftedTours.tour_step (fun k => ?_) ?_ ?_ fun i hi => ?_
    · rw [addOrderOf_dvd_iff_zsmul_eq_zero,
        show k • v = (0 : ℤ) • u + k • v by rw [zero_smul, zero_add], zero']
      constructor
      · rintro ⟨n, h1, h2⟩
        obtain rfl : n = 0 := by
          rcases mul_eq_zero.1 h1.symm with h | h
          · exact h
          · omega
        simpa using h2
      · exact fun h => ⟨0, by simp, by simpa using h⟩
    · rw [← sub_eq_zero, sub_eq_add_neg, ← neg_smul, zero']
      exact ⟨1, by simp, by rw [hγ]; module⟩
    · rintro ⟨i, k⟩
      refine ⟨i, k, ?_⟩
      change k • v = QuotientAddGroup.mk (i, k) - i • u
      rw [sum]; abel
    · obtain ⟨k, hk⟩ := hi
      simp only at hk
      obtain ⟨n, h1, -⟩ := (zero' (i := i) (k := -k)).1 (by rw [neg_smul, hk, add_neg_cancel])
      exact ⟨n, by rw [h1]; ring⟩
  refine ⟨B, inferInstance, u, v, φ, st, gen, fun k e => ?_, T, ?_, ?_, ?_⟩
  · have h1 : (QuotientAddGroup.mk (1, -(k : ℤ)) : B) = u - k • v := by
      change _ = QuotientAddGroup.mk ((1, 0) - k • ((0, 1) : ℤ × ℤ))
      congr 1; simp
    exact ne (i := 1) (k := -k) (by omega) (by omega) (by omega) (by rw [h1, e, sub_self])
  · rintro ⟨i, k⟩ j
    change pl i k j.succ = pl i k j.castSucc + h
    simp [pl, hh, add_smul, add_assoc]
  · rintro ⟨i, k⟩ β
    change φ (QuotientAddGroup.mk (i, k) + QuotientAddGroup.mk (0, 1), β) = pl i k β + y
    rw [mv]; simp only [pl, add_zero]; module
  · ext x x'
    obtain ⟨⟨⟨i, k⟩, β⟩, rfl⟩ := φ.surjective x
    obtain ⟨⟨b', β'⟩, rfl⟩ := φ.surjective x'
    change (TwoHalves.double φ _).Adj (φ (QuotientAddGroup.mk (i, k), β)) _ ↔
      (_ ⊔ _ : SimpleGraph A).Adj (φ (QuotientAddGroup.mk (i, k), β)) _
    have k1 : q (i + 1) + (k • y + hh β) = φ (QuotientAddGroup.mk (i, k) + u, β) := by
      rw [mv]; simp [pl]
    have k2 : q (i - 1) + (k • y + hh β) = φ (QuotientAddGroup.mk (i, k) + -u, β) := by
      change _ = φ (_ + QuotientAddGroup.mk (-1, -0), β); rw [mv]; simp [pl, sub_eq_add_neg]
    have k3 : q i + (k • y + hh β) + y = φ (QuotientAddGroup.mk (i, k) + v, β) := by
      rw [mv]; simp only [pl, add_zero]; module
    have k4 : q i + (k • y + hh β) - y = φ (QuotientAddGroup.mk (i, k) + -v, β) := by
      change _ = φ (_ + QuotientAddGroup.mk (-0, -1), β); rw [mv]; simp only [pl]; simp; module
    rw [TwoHalves.double_adj, sup_adj, m0]
    simp only [pl]
    rw [W.lift_adj hd (plK k β), step_adj y0, k1, k2, k3, k4]
    simp only [φ.injective.eq_iff, Prod.mk.injEq, circulantGraph_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    have u0 : u ≠ 0 := st.left_ne
    have v0 : v ≠ 0 := st.symm.left_ne
    generalize (QuotientAddGroup.mk (i, k) : B) = b₀
    have r1 : ∀ t : B, b₀ - b' = t ↔ b' = b₀ + -t := fun t =>
      ⟨fun h => by rw [← h]; abel, fun h => by rw [h]; abel⟩
    have r2 : ∀ t : B, b' - b₀ = t ↔ b' = b₀ + t := fun t =>
      ⟨fun h => by rw [← h]; abel, fun h => by rw [h]; abel⟩
    rw [r1, r1, r2, r2]
    constructor
    · rintro ⟨rfl, -, h⟩; tauto
    · intro h
      refine ⟨by tauto, ?_, by tauto⟩
      rintro rfl
      rcases h with (⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩ | ⟨h, -⟩
      exacts [u0 (left_eq_add.1 h), u0 (neg_eq_zero.1 (left_eq_add.1 h)), v0 (left_eq_add.1 h),
        v0 (neg_eq_zero.1 (left_eq_add.1 h))]

/-- **The two halves of a walk**: `K` is the multiples of `y` and the same moved by `h`, and the
walk ends in the multiples of `y`. The second half is the first moved by `h`. -/
theorem exists_halves (hd : 3 ≤ d) {y h : A} (yK : y ∈ K) (hK : h ∈ K)
    (cover : ∀ k ∈ K, k ∈ AddSubgroup.zmultiples y ∨ k - h ∈ AddSubgroup.zmultiples y)
    (out : h ∉ AddSubgroup.zmultiples y) {γ : ℤ} (hγ : t = γ • y)
    (y3 : 3 ≤ addOrderOf y) :
    ∃ (B : Type) (_ : AddCommGroup B) (u v : B) (φ : B × Bool ≃ A), ColourSwitch.Steps u v ∧
      AddSubgroup.closure {u, v} = ⊤ ∧ (∀ k : ℕ, k • v ≠ u) ∧
      LiftedTours.Tour v (addOrderOf y) d (fun i => i • u) γ ∧
      (∀ b, φ (b, true) = φ (b, false) + h) ∧ (∀ b i, φ (b + v, i) = φ (b, i) + y) ∧
      TwoHalves.double φ (circulantGraph {u, v}) = lift K q ⊔ circulantGraph {y} := by
  have cl : AddSubgroup.closure {y, t} = AddSubgroup.zmultiples y := by
    refine le_antisymm ((AddSubgroup.closure_le _).2 ?_)
      (AddSubgroup.zmultiples_le.2 (AddSubgroup.subset_closure (by simp)))
    rintro x (rfl | rfl)
    exacts [AddSubgroup.mem_zmultiples _, hγ ▸ AddSubgroup.zsmul_mem_zmultiples _ _]
  obtain ⟨B, i, u, v, φ, st, gen, hu, T, up, next, e⟩ := W.exists_parts hd (n := 1) yK hK
    (fun k hk => by
      rw [cl]
      exact (cover k hk).elim (fun h => ⟨0, by simpa using h⟩) fun h => ⟨1, by simpa using h⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ => rfl, fun e =>
      absurd (by simpa [cl] using e) out⟩, Fin.forall_fin_two.2 ⟨fun e =>
      absurd (by simpa [cl] using e) out, fun _ => rfl⟩⟩) y3
  refine ⟨B, i, u, v, ((Equiv.refl B).prodCongr finTwoEquiv.symm).trans φ, st, gen, hu, T γ hγ,
    fun b => up b 0, fun b _ => next b _, ?_⟩
  rw [← e]
  ext x x'
  simp [TwoHalves.double]

end Walk

end ClassWalks
