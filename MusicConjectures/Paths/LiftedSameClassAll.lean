module

public import MusicConjectures.Paths.LiftedSameClassEven
public import MusicConjectures.Paths.LiftedStraight

/-!
# Two steps in the same class modulo the third: every even index from 6 on

Three steps `s`, `r`, `t`, where `r - t` is a multiple of `s`, and `s` of even index `d ≥ 6`. The
tours `0, r, 2 r, …` and `0, t, 2 t, …` make three Hamilton cycles when their shifts are odd
(`LiftedSameClass.lean`), and when the shifts and `r - t` are even multiples of `s`
(`LiftedSameClassEven.lean`). One kind is left: even shifts, and `r - t` an odd multiple.

* `isHamiltonDecomposableInto_of_same_class_mixed`: then the two tours exchange their steps in one
  gap, all along `s`. The first takes `r` everywhere but `t` from the last class to the class 0, and
  the second takes the others. They still go through the classes in the same order, and both shifts
  are now odd, so the theorem on odd shifts applies.
* **`isHamiltonDecomposableInto_of_same_class_modulo`** puts the three together: no parity is left
  in the hypotheses. **`..._of_opposite_class_modulo`**: the same if `r + t` is a multiple of `s`.

The preprint of Q. Peng and P. Wu (December 2026, zenodo.25071137), unconfirmed, claims these cases.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph

universe v

variable {A : Type v} [AddCommGroup A] {s r t : A} {m d : ℕ} {c l : ℤ}

open Classical in
/-- The step `r`, but `t` from the last class to the class 0. -/
noncomputable def mixed (s r t x : A) : A :=
  if x + r ∈ AddSubgroup.zmultiples s then x + t else x + r

/-- The places of the tour that takes `r` everywhere but `r + l s` from the last class on. -/
def mixedPlace (s r : A) (d : ℕ) (l i : ℤ) : A := i • r + (i / d * l) • s

/-- A multiple of `s` more changes nothing modulo `s`. -/
theorem add_smul_mem (x : A) (y : ℤ) :
    x + y • s ∈ AddSubgroup.zmultiples s ↔ x ∈ AddSubgroup.zmultiples s :=
  add_mem_cancel_right (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples s) y)

/-- Places moved by multiples of `s` make a tour too. -/
theorem Tour.share (T : Tour s m d (fun i => i • r) c) {u : ℤ → ℤ} {w : ℤ}
    (hu : ∀ i, u (i + d) = u i + w) : Tour s m d (fun i => i • r + u i • s) (c + w) := by
  have back : ∀ i, i • r - (i • r + u i • s) ∈ AddSubgroup.zmultiples s := fun i =>
    ⟨-u i, by simp only; module⟩
  refine tour_of_classes T.order (fun i => ?_) (fun x => ?_) fun i i' h => ?_
  · have h := T.shift i
    rw [h, hu]; module
  · obtain ⟨i, y, rfl⟩ := T.surj x
    refine ⟨i, ?_⟩
    rw [pt, add_sub_right_comm]
    exact add_mem (back i) ⟨y, rfl⟩
  · obtain ⟨y, hy⟩ : i • r - i' • r ∈ AddSubgroup.zmultiples s := by
      have := add_mem (sub_mem (back i) (back i')) h
      convert this using 1; abel
    refine T.inj (y := 0) (y' := y) ?_
    simp only at hy
    simp only [pt, hy]; module

theorem Tour.mixed (T : Tour s m d (fun i => i • r) c) (hd : 0 < d) (l : ℤ) :
    Tour s m d (mixedPlace s r d l) (c + l) :=
  T.share fun i => by
    rw [show i + (d : ℤ) = i + 1 * d by ring,
      Int.add_mul_ediv_right _ _ (by omega : (d : ℤ) ≠ 0)]
    ring

theorem Tour.mixed_next (T : Tour s m d (fun i => i • r) c) (hd : 0 < d) (ht : t = r + l • s)
    (i : ℤ) : mixedPlace s r d l (i + 1) = LiftedTours.mixed s r t (mixedPlace s r d l i) := by
  have d0 : (d : ℤ) ≠ 0 := by omega
  have key : mixedPlace s r d l i + r ∈ AddSubgroup.zmultiples s ↔ (d : ℤ) ∣ i + 1 := by
    rw [show mixedPlace s r d l i + r = (i + 1) • r + (i / d * l) • s by
      simp only [mixedPlace]; module, add_smul_mem]
    constructor
    · rintro ⟨y, hy⟩
      have := T.inj (i := i + 1) (y := 0) (i' := 0) (y' := y) (by
        simp only at hy
        simp only [pt, hy]; module)
      simpa using this
    · rintro ⟨n, hn⟩
      have := T.shift_int n 0
      simp only [zero_add, zero_smul] at this
      exact ⟨n * c, by simp only; rw [hn, mul_comm (d : ℤ)]; exact this.symm⟩
  unfold LiftedTours.mixed
  split_ifs with h
  · obtain ⟨n, hn⟩ := key.1 h
    have h1 : (i + 1) / d = n := by rw [hn, Int.mul_ediv_cancel_left _ d0]
    have h2 : i / d = n - 1 := by
      rw [show i = (d - 1) + (n - 1) * d by linarith, Int.add_mul_ediv_right _ _ d0,
        Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
    rw [mixedPlace, mixedPlace, h1, h2, ht]
    module
  · have h1 : (i + 1) / d = i / d := by
      have h2 := Int.emod_add_mul_ediv i d
      have h3 := Int.emod_nonneg i d0
      have h4 := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega)
      have h5 : i % d + 1 ≠ d := fun h5 => h (key.2 ⟨i / d + 1, by linarith⟩)
      rw [show i + 1 = (i % d + 1) + i / d * d by linarith, Int.add_mul_ediv_right _ _ d0,
        Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
    rw [mixedPlace, mixedPlace, h1]
    module

theorem mixed_add {s r t : A} (x : A) (y : ℤ) :
    mixed s r t (x + y • s) = mixed s r t x + y • s := by
  have h : x + y • s + r ∈ AddSubgroup.zmultiples s ↔ x + r ∈ AddSubgroup.zmultiples s := by
    rw [add_right_comm x, add_smul_mem]
  unfold mixed
  simp only [h]
  split_ifs <;> abel

/-- **Two tours that share the steps**: from each place one takes `r` and the other `t`. -/
theorem shared_steps {f g : A → A} (r2 : r + r ≠ 0) (t2 : t + t ≠ 0) (h1 : r ≠ t) (h2 : r + t ≠ 0)
    (each : ∀ x, f x = x + r ∧ g x = x + t ∨ f x = x + t ∧ g x = x + r) {G₁ G₂ : SimpleGraph A}
    (a₁ : ∀ x w, G₁.Adj x w ↔ w = f x ∨ x = f w) (a₂ : ∀ x w, G₂.Adj x w ↔ w = g x ∨ x = g w) :
    Disjoint G₁ G₂ ∧ G₁ ⊔ G₂ ⊔ circulantGraph {s} = circulantGraph {s, r, t} := by
  have none : ∀ {x u w : A}, u + w ≠ 0 → x ≠ x + u + w := fun h h' =>
    h (by rwa [add_assoc, left_eq_add] at h')
  have t1 : t + r ≠ 0 := by rwa [add_comm]
  have apart : ∀ x, f x ≠ g x ∧ x ≠ g (f x) ∧
      x ≠ f (g x) := fun x => by
    rcases each x with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
    · refine ⟨fun h => h1 (add_left_cancel h), ?_, ?_⟩
      · rcases each (x + r) with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
        exacts [none h2, none r2]
      · rcases each (x + t) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
        exacts [none t1, none t2]
    · refine ⟨fun h => h1 (add_left_cancel h).symm, ?_, ?_⟩
      · rcases each (x + t) with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
        exacts [none t2, none t1]
      · rcases each (x + r) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
        exacts [none r2, none h2]
  constructor
  · rw [disjoint_left]
    intro x w h h'
    rw [a₁] at h
    rw [a₂] at h'
    rcases h with rfl | rfl <;> rcases h' with h' | h'
    exacts [(apart x).1 h', (apart x).2.1 h', (apart w).2.1 h', (apart w).1 h']
  · have e : ∀ x w, (w = f x ∨ w = g x) ↔ (w = x + r ∨ w = x + t) :=
      fun x w => by rcases each x with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]; exact or_comm
    have r0 : r ≠ 0 := fun h => r2 (by rw [h, add_zero])
    have t0 : t ≠ 0 := fun h => t2 (by rw [h, add_zero])
    rw [circulantGraph_split]
    congr 1
    ext x w
    have e' : (circulantGraph {r, t}).Adj x w ↔
        (circulantGraph {r}).Adj x w ∨ (circulantGraph {t}).Adj x w := by
      simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [e', step_adj r0, step_adj t0, eq_sub_iff_add_eq, eq_sub_iff_add_eq, eq_comm (b := x),
      eq_comm (b := x), sup_adj, a₁, a₂, or_or_or_comm, e, e, or_or_or_comm]

/-- **Two steps in the same class modulo the third, tours that share the steps**: `s` has even order
and even index `d ≥ 6`, `d r` is an even multiple of `s`, and `r - t` an odd one. -/
theorem isHamiltonDecomposableInto_of_same_class_mixed [Finite A]
    (gen : AddSubgroup.closure {s, r, t} = ⊤)
    (hd : (AddSubgroup.zmultiples s).index % 2 = 0) (d6 : 6 ≤ (AddSubgroup.zmultiples s).index)
    (hm : addOrderOf s % 2 = 0) (m3 : 3 ≤ addOrderOf s) (r2 : r + r ≠ 0) (t2 : t + t ≠ 0)
    (h1 : r ≠ t) (h2 : r + t ≠ 0) {z c : ℤ} (hz : z • s = r - t) (oz : z % 2 = 1)
    (hc : (AddSubgroup.zmultiples s).index • r = c • s) (ec : c % 2 = 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  obtain ⟨c₁, c', T, T', -, -⟩ := exists_same_class_tours gen (by omega) r2 t2 h1 h2 ⟨z, hz⟩
  have eT := T.shift 0
  have eT' := T'.shift 0
  simp only [zero_add, zero_smul, natCast_zsmul] at eT eT'
  have h2m : (2 : ℤ) ∣ addOrderOf s := by exact_mod_cast Nat.dvd_of_mod_eq_zero hm
  have two : ∀ {x y : ℤ}, x • s = y • s → (2 : ℤ) ∣ x - y := fun {x y} h =>
    h2m.trans ((T.order _).1 (by rw [sub_smul, h, sub_self]))
  have e1 : c₁ % 2 = 0 := by have := two (eT.symm.trans hc); omega
  have e2 : c' % 2 = 0 := by
    have h3 := two ((smul_of_same_class hz eT').symm.trans hc)
    have h5 : (((AddSubgroup.zmultiples s).index : ℤ) * z) % 2 = 0 := by
      rw [Int.mul_emod, show ((AddSubgroup.zmultiples s).index : ℤ) % 2 = 0 by omega]; simp
    omega
  have ht : t = r + (-z) • s := by rw [neg_smul, hz]; abel
  have hr : r = t + z • s := by rw [hz]; abel
  -- the class is the same for `r` and for `t`
  have last : ∀ x, x + t ∈ AddSubgroup.zmultiples s ↔ x + r ∈ AddSubgroup.zmultiples s :=
      fun x => by
    rw [hr, ← add_assoc, add_smul_mem]
  have T₁ := T.mixed (by omega) (-z)
  have T₂ := T'.mixed (by omega) z
  have G₁ := graph_adj_iff T₁ (by omega) (f := mixed s r t) mixed_add (T.mixed_next (by omega) ht)
  have G₂ := graph_adj_iff T₂ (by omega) (f := mixed s t r) mixed_add (T'.mixed_next (by omega) hr)
  -- at each place the two tours take the two steps
  have each : ∀ x, mixed s r t x = x + r ∧ mixed s t r x = x + t ∨
      mixed s r t x = x + t ∧ mixed s t r x = x + r := fun x => by
    unfold mixed
    by_cases h : x + r ∈ AddSubgroup.zmultiples s
    · exact Or.inr ⟨by rw [ite_eq_left h], by rw [ite_eq_left ((last x).2 h)]⟩
    · exact Or.inl ⟨by rw [ite_eq_right h], by rw [ite_eq_right fun h' => h ((last x).1 h')]⟩
  obtain ⟨D, hG⟩ := shared_steps (s := s) r2 t2 h1 h2 each G₁ G₂
  refine isHamiltonDecomposableInto_of_same_order T₁ T₂ hd d6 m3 (gcd_odd (Or.inr (by omega)))
    (gcd_odd (Or.inr (by omega))) D
    (η := fun i => i * -z + (i / (AddSubgroup.zmultiples s).index * (2 * z))) (fun i => ?_) hG
  simp only [mixedPlace, pt]
  rw [ht]
  module

/-- **Two steps in the same class modulo the third**, in any finite commutative group: `s` has order
3 or more and even index 6 or more, `r - t` is a multiple of `s`, and `±s`, `±r`, `±t` are six
different elements that generate the group. -/
theorem isHamiltonDecomposableInto_of_same_class_modulo [Finite A]
    (gen : AddSubgroup.closure {s, r, t} = ⊤)
    (hd : (AddSubgroup.zmultiples s).index % 2 = 0) (d6 : 6 ≤ (AddSubgroup.zmultiples s).index)
    (m3 : 3 ≤ addOrderOf s) (r2 : r + r ≠ 0) (t2 : t + t ≠ 0) (h1 : r ≠ t) (h2 : r + t ≠ 0)
    (same : r - t ∈ AddSubgroup.zmultiples s) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  by_cases par : addOrderOf s % 2 = 0 →
      ∀ c : ℤ, (AddSubgroup.zmultiples s).index • r = c • s → c % 2 = 1
  · exact isHamiltonDecomposableInto_of_same_class_group gen hd d6 m3 r2 t2 h1 h2 same par
  push Not at par
  obtain ⟨hm, c, hc, ec⟩ := par
  obtain ⟨z, hz⟩ := same
  rcases Int.emod_two_eq_zero_or_one z with ez | oz
  · exact isHamiltonDecomposableInto_of_same_class_even gen hd (by omega) hm (by omega) r2 t2 h1 h2
      hz ez hc (by omega)
  · exact isHamiltonDecomposableInto_of_same_class_mixed gen hd d6 hm m3 r2 t2 h1 h2 hz oz hc
      (by omega)

/-- The same when `r + t` is a multiple of `s`. -/
theorem isHamiltonDecomposableInto_of_opposite_class_modulo [Finite A]
    (gen : AddSubgroup.closure {s, r, t} = ⊤)
    (hd : (AddSubgroup.zmultiples s).index % 2 = 0) (d6 : 6 ≤ (AddSubgroup.zmultiples s).index)
    (m3 : 3 ≤ addOrderOf s) (r2 : r + r ≠ 0) (t2 : t + t ≠ 0) (h1 : r ≠ t) (h2 : r + t ≠ 0)
    (same : r + t ∈ AddSubgroup.zmultiples s) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  rw [circulantGraph_neg_right]
  refine isHamiltonDecomposableInto_of_same_class_modulo
    ((closure_neg_right s r t).trans gen) hd d6 m3 r2
    (fun h => t2 (by rw [← neg_eq_zero, neg_add, h])) (fun h => h2 (by rw [h]; abel))
    (fun h => h1 (by rwa [← sub_eq_add_neg, sub_eq_zero] at h)) (by rwa [sub_neg_eq_add])

end LiftedTours
