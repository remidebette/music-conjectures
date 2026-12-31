module

public import Mathlib.RingTheory.Coprime.Lemmas
public import KnownResultsPaperLib.Combinatorics.Graph.HamiltonUnion
public import MusicConjectures.Paths.LiftedOdd
public import MusicConjectures.Paths.ShiftParity

/-!
# Eight neighbours: two steps in one class

Four steps `s`, `y`, `r`, `t` of a finite commutative group, where `y` is a multiple of `s`. The
steps `r` and `t` make two Hamilton cycles of the classes modulo `s`, and each of the two lifts to a
bundle of tours (`LiftedOdd.lean`). One bundle takes the step `s`, the other the step `y`. A bundle
and a step between its tours are a graph with four neighbours, which splits into two Hamilton cycles
(`LiftedTours.exists_two`). So nothing depends on the size of the group.

* **`EightSteps.isHamiltonDecomposableInto_of_same_multiples`**: `y` has the same multiples as `s`.
  It is enough that neither `2 r` nor `2 t` is among them, and that their index `d` is 3 or more. On
  102 notes, the steps 30, 42, 17 and 20 are such a set: the multiples of 30 and those of 42 are the
  multiples of 6.
* **`EightSteps.isHamiltonDecomposableInto_of_pow_two_multiples`**: the multiples of `y` are one
  half of those of `s`, or a quarter, or one part in a larger power of 2. The classes modulo `y` are
  so many times as many, and a bundle that takes `y` has to go through all of them: its shift has to
  be odd (`Tour.exists_step`). With `d • r = a • s` and `d • t = b • s`, the two shifts have the sum
  `a + b` modulo 2 (`ShiftParity.lean`), so one of them is odd when `a + b` is; and both are odd
  when `d`, `a` and `b` are. On 108 notes, the steps 45, 18, 8 and 39 are such a set, with 45 as `s`
  and 18 as `y`. So are the steps 8, 32, 5 and 6 on 160 notes, where 32 has a quarter of the
  multiples of 8.

When `a + b` is even and one of `d`, `a`, `b` is even too, the two shifts may both be even. This is
in `HalfSteps.lean` for one half and an index of 9 or more, and in `StepInside.lean` for any part
and an index large enough.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph

variable {A : Type*} [AddCommGroup A] {s : A} {m d : ℕ} {c c' : ℤ} {p q : ℤ → A}

/-- The places on the multiples of a step in the class of `s`. -/
theorem pt_zsmul_step (w i y : ℤ) : pt (w • s) p i y = pt s p i (y * w) := by
  simp only [pt, mul_smul]

/-- **A bundle seen from a step `w • s`**, whose multiples are `u` times fewer: when the shift has
no common divisor with `u`, the edges are those of one bundle, with `u` times fewer tours, each `u`
times longer. -/
theorem Tour.exists_step (T : Tour s m d p c) {w : ℤ} {u m' : ℕ} (hm : m = u * m') (u0 : 0 < u)
    (hu : Int.gcd w m = u) (cop : Int.gcd c u = 1) :
    ∃ c', Tour (w • s) m' (d * u) p c' ∧ graph (w • s) p = graph s p := by
  have b := Int.gcd_eq_gcd_ab w m
  rw [hu] at b
  set x := Int.gcdA w m
  set z := Int.gcdB w m
  have b' := Int.gcd_eq_gcd_ab c u
  rw [cop] at b'
  set n := Int.gcdA c u
  set t := Int.gcdB c u
  push_cast at b'
  obtain ⟨w', hw⟩ : (u : ℤ) ∣ w := by rw [← hu]; exact Int.gcd_dvd_left _ _
  have u1 : (u : ℤ) ≠ 0 := by exact_mod_cast u0.ne'
  have hm' : (m : ℤ) = u * m' := by rw [hm]; push_cast; ring
  have co : IsCoprime (m' : ℤ) w' := ⟨z, x, by
    refine mul_left_cancel₀ u1 ?_
    rw [hm', hw] at b; linear_combination -b⟩
  -- each place is on the finer grid
  have move : ∀ i y : ℤ, ∃ k y' : ℤ, ∀ j : ℤ,
      pt s p (i + j) y = pt (w • s) p (i + j + k * d) y' := by
    intro i y
    refine ⟨y * n, y * t * x, fun j => ?_⟩
    rw [pt_zsmul_step, T.pt_shift, T.pt_eq]
    refine ⟨y * t * z, ?_⟩
    linear_combination y * b' + y * t * b
  refine ⟨c * x, ⟨fun y => ?_, fun i => ?_, fun a => ?_, fun {i y i' y'} h => ?_⟩, ?_⟩
  · rw [← mul_smul, T.order, hm', hw, show y * (u * w') = u * (y * w') by ring,
      mul_dvd_mul_iff_left u1]
    exact ⟨fun h => co.dvd_of_dvd_mul_right h, fun h => h.mul_right _⟩
  · rw [show i + ((d * u : ℕ) : ℤ) = i + u * d by push_cast; ring, T.shift_int, ← mul_smul,
      add_right_inj, ← sub_eq_zero, ← sub_smul, T.order]
    exact ⟨c * z, by linear_combination c * b⟩
  · obtain ⟨i, y, rfl⟩ := T.surj a
    obtain ⟨k, y', h⟩ := move i y
    exact ⟨_, _, by simpa using h 0⟩
  · rw [pt_zsmul_step, pt_zsmul_step] at h
    obtain ⟨k, hk⟩ := T.inj h
    obtain rfl : i = i' + k * d := by linarith
    rw [T.pt_shift, T.pt_eq] at h
    have h1 : (u : ℤ) ∣ k * c := by
      have h2 : (u : ℤ) ∣ y * w + k * c - y' * w := (Dvd.intro _ hm'.symm).trans h
      rw [hw] at h2
      have h3 : k * c = y * (u * w') + k * c - y' * (u * w') - u * (y * w' - y' * w') := by ring
      rw [h3]; exact dvd_sub h2 (dvd_mul_right _ _)
    have h2 : (u : ℤ) ∣ k := (Int.isCoprime_iff_gcd_eq_one.2 cop).symm.dvd_of_dvd_mul_right h1
    rw [show i' + k * d - i' = d * k by ring]; push_cast
    exact mul_dvd_mul_left _ h2
  · unfold graph
    congr 1
    funext a a'
    refine propext ⟨fun ⟨i, y, h1, h2⟩ => ⟨i, y * w, by rw [h1, pt_zsmul_step],
      by rw [h2, pt_zsmul_step]⟩, fun ⟨i, y, h1, h2⟩ => ?_⟩
    obtain ⟨k, y', h⟩ := move i y
    refine ⟨i + k * d, y', ?_, ?_⟩
    · rw [h1]; simpa using h 0
    · rw [h2, h 1]; congr 1; ring

/-- Two steps in one class have no edge in common with a bundle. -/
theorem disjoint_zsmul_step (T : Tour s m d p c) (hd : 3 ≤ d) (w : ℤ) :
    Disjoint (graph s p) (circulantGraph {w • s}) := by
  rw [disjoint_left]
  intro x x' h h'
  obtain ⟨i, y, rfl⟩ := T.surj x
  rw [graph_adj T hd] at h
  rw [circulantGraph_adj] at h'
  obtain ⟨y', hy⟩ : ∃ y', x' = pt s p i y' := by
    rcases h'.2 with h' | h' <;> rw [Set.mem_singleton_iff] at h'
    · exact ⟨y - w, by rw [← sub_eq_iff_eq_add'.2 (sub_eq_iff_eq_add.1 h')]; simp only [pt]; module⟩
    · exact ⟨y + w, by rw [sub_eq_iff_eq_add.1 h']; simp only [pt]; module⟩
  rcases h with h | h
  · exact T.pt_ne hd i y y' (k := 1) (by omega) (by omega) (by omega) (h.symm.trans hy)
  · exact T.pt_ne hd i y y' (k := -1) (by omega) (by omega) (by omega) (h.symm.trans hy)

/-- **Two bundles and two steps of one class.** Each bundle takes one of the steps. The bundle that
takes `w • s` has a shift without common divisor with `u`. -/
theorem isHamiltonDecomposableInto_of_twins [Finite A] (T : Tour s m d p c) (T' : Tour s m d q c')
    (hd : 3 ≤ d) {w : ℤ} {u m' : ℕ} (hm : m = u * m') (u0 : 0 < u) (hu : Int.gcd w m = u)
    (cop : Int.gcd c u = 1) (h3 : 3 ≤ m') (n1 : w • s ≠ s) (n2 : w • s ≠ -s)
    (D : Disjoint (graph s p) (graph s q)) : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (graph s p ⊔ circulantGraph {w • s} ⊔ (graph s q ⊔ circulantGraph {s})) 4 := by
  have m3 : 3 ≤ m := by rw [hm]; exact h3.trans (Nat.le_mul_of_pos_left _ u0)
  obtain ⟨c₁, T₁, e⟩ := T.exists_step hm u0 hu cop
  have h1 := exists_two T₁ (hd.trans (Nat.le_mul_of_pos_right _ u0)) h3
  rw [e] at h1
  have one := disjoint_zsmul_step T hd 1
  rw [one_smul] at one
  refine h1.sup (exists_two T' hd m3) (disjoint_sup_left.2 ⟨disjoint_sup_right.2 ⟨D, one⟩,
    disjoint_sup_right.2 ⟨(disjoint_zsmul_step T' hd w).symm, ?_⟩⟩)
  rw [disjoint_left]
  intro x x' h h'
  rw [step_adj (T₁.step_ne h3)] at h
  rw [step_adj (T.step_ne m3)] at h'
  rcases h with rfl | rfl <;> rcases h' with h' | h'
  · exact n1 (add_left_cancel h')
  · rw [sub_eq_add_neg] at h'; exact n2 (add_left_cancel h')
  · rw [sub_eq_add_neg] at h'; exact n2 (neg_eq_iff_eq_neg.1 (add_left_cancel h'))
  · exact n1 (sub_right_injective h')

/-- For an odd index and an even order of `s`: the label `k` modulo 2 of `x`, where `d • x = k • s`.
-/
theorem exists_hom (order : ∀ y : ℤ, y • s = 0 ↔ (m : ℤ) ∣ y) (hm : m % 2 = 0) (odd : d % 2 = 1)
    (ex : ∀ x : A, ∃ k : ℤ, (d : ℤ) • x = k • s) :
    ∃ φ : A →+ ZMod 2, φ s = 1 ∧ ∀ x (k : ℤ), (d : ℤ) • x = k • s → φ x = k := by
  choose k hk using ex
  have same : ∀ a b : ℤ, a • s = b • s → (a : ZMod 2) = b := fun a b h => by
    rw [← sub_eq_zero, ← sub_smul, order] at h
    rw [← sub_eq_zero, ← Int.cast_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2
      ((show (2 : ℤ) ∣ m by exact_mod_cast Nat.dvd_of_mod_eq_zero hm).trans h)
  refine ⟨AddMonoidHom.mk' (fun x => (k x : ZMod 2)) fun x y => ?_, ?_, fun x k' h => ?_⟩
  · rw [← Int.cast_add]
    exact same _ _ (by rw [← hk, smul_add, hk, hk, add_smul])
  · have h := same (k s) d (hk s).symm
    have h2 : ((d : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) :=
      (ZMod.intCast_eq_intCast_iff' _ _ 2).2 (by omega)
    simpa using h.trans h2
  · exact same _ _ ((hk x).symm.trans h)

/-! ### Two steps in one class -/

variable {r t y : A}

/-- A multiple `y` of `s` whose order is `u` times smaller. -/
theorem exists_gcd [Finite A] {u : ℕ} (hy : y ∈ AddSubgroup.zmultiples s)
    (h : addOrderOf s = u * addOrderOf y) : ∃ w : ℤ, y = w • s ∧ Int.gcd w (addOrderOf s) = u := by
  obtain ⟨n, rfl⟩ := mem_multiples_iff_mem_zmultiples.2 hy
  refine ⟨n, (natCast_zsmul _ _).symm, ?_⟩
  simp only at h
  have h1 := addOrderOf_nsmul s (n := n)
  have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_left (addOrderOf s) n)
  rw [← h1] at h2
  have h3 := addOrderOf_pos (n • s)
  rw [Int.gcd_natCast_natCast, Nat.gcd_comm]
  refine Nat.eq_of_mul_eq_mul_left h3 ?_
  rw [h2]; conv_lhs => rw [h]
  exact mul_comm _ _

/-- The two bundles and the two steps are the graph of the four steps. -/
theorem circulantGraph_twins (hG : graph s p ⊔ graph s q = circulantGraph {r, t}) :
    graph s p ⊔ circulantGraph {y} ⊔ (graph s q ⊔ circulantGraph {s}) =
      circulantGraph {s, y, r, t} := by
  rw [sup_sup_sup_comm, hG]
  ext x x'
  simp only [sup_adj, circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- **Two steps with the same multiples.** Four steps `s`, `y`, `r`, `t` that generate the group:
`y` has the same multiples as `s`, and neither `2 r` nor `2 t` is among them. -/
theorem isHamiltonDecomposableInto_of_same_multiples [Finite A]
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (h3 : 3 ≤ (AddSubgroup.zmultiples s).index)
    (hr : r + r ∉ AddSubgroup.zmultiples s) (ht : t + t ∉ AddSubgroup.zmultiples s) (h1 : r ≠ t)
    (h2 : r + t ≠ 0) (hy : y ∈ AddSubgroup.zmultiples s) (same : addOrderOf s = addOrderOf y)
    (y3 : 3 ≤ addOrderOf y) (n1 : y ≠ s) (n2 : y ≠ -s) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, y, r, t}) 4 := by
  obtain ⟨p, c, q, c', T, T', D, hG⟩ := exists_tours gen h3 hr ht h1 h2
  obtain ⟨w, rfl, hw⟩ := exists_gcd (u := 1) hy (by rw [one_mul, same])
  rw [← circulantGraph_twins hG]
  exact isHamiltonDecomposableInto_of_twins T T' h3 (by rw [one_mul, same]) one_pos hw
    (by simp) y3 n1 n2 D

/-- **A step with half the multiples of another, or a quarter, an eighth...** Four steps `s`, `y`,
`r`, `t`: the multiples of `y` are a subgroup of those of `s`, whose index there is a power of 2, 2
or more. The multiples of `s` have index `d`; `d • r = a • s` and `d • t = b • s`, where `a + b` is
odd, or `d`, `a` and `b` are odd. -/
theorem isHamiltonDecomposableInto_of_pow_two_multiples [Finite A]
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (h3 : 3 ≤ (AddSubgroup.zmultiples s).index)
    (hr : r + r ∉ AddSubgroup.zmultiples s) (ht : t + t ∉ AddSubgroup.zmultiples s) (h1 : r ≠ t)
    (h2 : r + t ≠ 0) (hy : y ∈ AddSubgroup.zmultiples s) {k : ℕ}
    (k1 : 1 ≤ k) (part : addOrderOf s = 2 ^ k * addOrderOf y) (y3 : 3 ≤ addOrderOf y)
    {a b : ℤ} (ha : (AddSubgroup.zmultiples s).index • r = a • s)
    (hb : (AddSubgroup.zmultiples s).index • t = b • s)
    (odd : Odd (a + b) ∨ Odd (AddSubgroup.zmultiples s).index ∧ Odd a ∧ Odd b) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, y, r, t}) 4 := by
  obtain ⟨p, c, q, c', T, T', D, hG⟩ := exists_tours gen h3 hr ht h1 h2
  obtain ⟨w, rfl, hw⟩ := exists_gcd hy part
  have big : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right two_pos k1
  have less : 2 * addOrderOf (w • s) ≤ addOrderOf s := by
    rw [part]; exact Nat.mul_le_mul_right _ big
  have n1 : w • s ≠ s := fun h => by rw [h] at less y3; omega
  have n2 : w • s ≠ -s := fun h => by rw [h, addOrderOf_neg] at less y3; omega
  have hm : addOrderOf s % 2 = 0 := Nat.mod_eq_zero_of_dvd (part ▸
    (dvd_pow_self 2 (show k ≠ 0 by omega)).mul_right _)
  have r2 : r + r ≠ 0 := fun h => hr (h ▸ zero_mem _)
  have t2 : t + t ≠ 0 := fun h => ht (h ▸ zero_mem _)
  rw [← natCast_zsmul] at ha hb
  have one : c % 2 = 1 ∨ c' % 2 = 1 := by
    rcases odd with h | ⟨hd, ha', hb'⟩
    · have := shift_add_of_zsmul T T' h3 hm ha hb r2 t2 h1 h2 D hG
      rw [Int.odd_iff] at h
      omega
    · obtain ⟨φ, hs, hφ⟩ := exists_hom T.order hm (Nat.odd_iff.1 hd) fun x => by
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
          (AddSubgroup.nsmul_index_mem (AddSubgroup.zmultiples s) x)
        exact ⟨k, by rw [natCast_zsmul]; exact hk.symm⟩
      have e : ∀ {k : ℤ}, Odd k → (k : ZMod 2) = 1 := fun {k} hk => by
        rw [← Int.cast_one, ZMod.intCast_eq_intCast_iff']
        exact Int.odd_iff.1 hk
      exact Or.inl (shift_odd T (Nat.odd_iff.1 hd) h3 φ hs ((hφ _ _ ha).trans (e ha'))
        ((hφ _ _ hb).trans (e hb')) (hG ▸ le_sup_left))
  have cop : ∀ {c : ℤ}, c % 2 = 1 → Int.gcd c (2 ^ k : ℕ) = 1 := fun {c} h => by
    exact (Nat.coprime_two_right.2 (Int.natAbs_odd.2 (Int.odd_iff.2 h))).pow_right k
  rcases one with h | h
  · rw [← circulantGraph_twins hG]
    exact isHamiltonDecomposableInto_of_twins T T' h3 part (by omega) hw (cop h) y3 n1 n2 D
  · rw [← circulantGraph_twins (by rw [sup_comm, hG])]
    exact isHamiltonDecomposableInto_of_twins T' T h3 part (by omega) hw (cop h) y3 n1 n2 D.symm

end LiftedTours

namespace EightSteps

open SimpleGraph

variable {A : Type*} [AddCommGroup A] {s y r t : A}

/-- The eight elements are the four steps and their opposites. -/
theorem coe_eq_of_four [DecidableEq A] {S : Finset A} (eight : S.card = 8)
    (neg : ∀ x ∈ S, -x ∈ S) (hs : s ∈ S) (hy : y ∈ S) (hr : r ∈ S) (ht : t ∈ S)
    (hy' : y ∈ AddSubgroup.zmultiples s) (s2 : s + s ≠ 0) (y2 : y + y ≠ 0) (n1 : y ≠ s)
    (n2 : y ≠ -s) (r2 : r + r ∉ AddSubgroup.zmultiples s) (t2 : t + t ∉ AddSubgroup.zmultiples s)
    (h1 : r ≠ t) (h2 : r + t ≠ 0) :
    (S : Set A) = {s, -s, y, -y, r, -r, t, -t} := by
  have own : ∀ {x : A}, x + x ≠ 0 → x ≠ -x := fun h h' => h (eq_neg_iff_add_eq_zero.1 h')
  have out : ∀ {x : A}, x + x ∉ AddSubgroup.zmultiples s → x ∉ AddSubgroup.zmultiples s :=
    fun h h' => h (add_mem h' h')
  have s1 := AddSubgroup.mem_zmultiples s
  have ne : ∀ {x z : A}, x ∉ AddSubgroup.zmultiples s → z ∈ AddSubgroup.zmultiples s → z ≠ x :=
    fun h h' e => h (e ▸ h')
  have nr : -r ∉ AddSubgroup.zmultiples s := fun h => out r2 (neg_mem_iff.1 h)
  have nt : -t ∉ AddSubgroup.zmultiples s := fun h => out t2 (neg_mem_iff.1 h)
  have z0 : ∀ {x : A}, x + x ∉ AddSubgroup.zmultiples s → x + x ≠ 0 :=
    fun h h' => h (h' ▸ zero_mem _)
  have h2' : r ≠ -t := fun h => h2 (eq_neg_iff_add_eq_zero.1 h)
  have sub : ({s, -s, y, -y, r, -r, t, -t} : Finset A) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hs, neg _ hs, hy, neg _ hy, hr, neg _ hr, ht, neg _ ht]
  have card : ({s, -s, y, -y, r, -r, t, -t} : Finset A).card = 8 := by
    repeat rw [Finset.card_insert_of_notMem]
    · rfl
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    · exact own (z0 t2)
    · exact ⟨fun h => h2' (by rw [← h, neg_neg]), fun h => h1 (neg_injective h)⟩
    · exact ⟨own (z0 r2), h1, h2'⟩
    · exact ⟨ne (out r2) (neg_mem hy'), ne nr (neg_mem hy'), ne (out t2) (neg_mem hy'),
        ne nt (neg_mem hy')⟩
    · exact ⟨own y2, ne (out r2) hy', ne nr hy', ne (out t2) hy', ne nt hy'⟩
    · exact ⟨n2.symm, fun h => n1 (neg_injective h).symm, ne (out r2) (neg_mem s1),
        ne nr (neg_mem s1), ne (out t2) (neg_mem s1), ne nt (neg_mem s1)⟩
    · exact ⟨own s2, n1.symm, fun h => n2 (by rw [h, neg_neg]), ne (out r2) s1, ne nr s1,
        ne (out t2) s1, ne nt s1⟩
  rw [← Finset.eq_of_subset_of_card_le sub (by rw [eight, card])]
  simp

/-- The steps `s`, `r`, `t` generate the group, and the graph is that of the four steps. -/
theorem four_steps [DecidableEq A] {S : Finset A} (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) (hs : s ∈ S) (hy : y ∈ S) (hr : r ∈ S) (ht : t ∈ S)
    (hy' : y ∈ AddSubgroup.zmultiples s) (y3 : 3 ≤ addOrderOf y) (le : addOrderOf y ≤ addOrderOf s)
    (n1 : y ≠ s) (n2 : y ≠ -s) (r2 : r + r ∉ AddSubgroup.zmultiples s)
    (t2 : t + t ∉ AddSubgroup.zmultiples s) (h1 : r ≠ t) (h2 : r + t ≠ 0) :
    AddSubgroup.closure {s, r, t} = ⊤ ∧
      circulantGraph (S : Set A) = circulantGraph {s, y, r, t} := by
  have two : ∀ {x : A}, 3 ≤ addOrderOf x → x + x ≠ 0 := fun {x} h h' => by
    have := addOrderOf_le_of_nsmul_eq_zero (x := x) two_pos (by rw [two_nsmul, h'])
    omega
  have e := coe_eq_of_four eight neg hs hy hr ht hy' (two (y3.trans le)) (two y3) n1 n2 r2 t2 h1 h2
  rw [e] at gen ⊢
  refine ⟨top_unique (gen ▸ (AddSubgroup.closure_le _).2 ?_), ?_⟩
  · have hs' := AddSubgroup.subset_closure (k := {s, r, t}) (Set.mem_insert s _)
    have hr' := AddSubgroup.subset_closure (k := {s, r, t}) (Or.inr (Or.inl rfl) : r ∈ _)
    have ht' := AddSubgroup.subset_closure (k := {s, r, t}) (Or.inr (Or.inr rfl) : t ∈ _)
    have hy'' := (AddSubgroup.zmultiples_le_of_mem hs') hy'
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hs', neg_mem hs', hy'', neg_mem hy'', hr', neg_mem hr', ht', neg_mem ht']
  · ext x x'
    simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff, ← neg_sub x x',
      neg_eq_iff_eq_neg, neg_neg]
    tauto

/-- **Eight neighbours, two steps with the same multiples.** Nothing is asked of the two other steps
`r` and `t`, but that neither `2 r` nor `2 t` is among these multiples, whose index is 3 or more.
The graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_same_multiples [Finite A] [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) (gen : AddSubgroup.closure (S : Set A) = ⊤)
    (hs : s ∈ S) (hy : y ∈ S) (hr : r ∈ S) (ht : t ∈ S)
    (same : AddSubgroup.zmultiples y = AddSubgroup.zmultiples s) (y3 : 3 ≤ addOrderOf y)
    (n1 : y ≠ s) (n2 : y ≠ -s) (h3 : 3 ≤ (AddSubgroup.zmultiples s).index)
    (r2 : r + r ∉ AddSubgroup.zmultiples s) (t2 : t + t ∉ AddSubgroup.zmultiples s) (h1 : r ≠ t)
    (h2 : r + t ≠ 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  have hy' : y ∈ AddSubgroup.zmultiples s := same ▸ AddSubgroup.mem_zmultiples y
  have e : addOrderOf s = addOrderOf y := by rw [← Nat.card_zmultiples, ← same, Nat.card_zmultiples]
  obtain ⟨g, h⟩ := four_steps eight neg gen hs hy hr ht hy' y3 e.ge n1 n2 r2 t2 h1 h2
  rw [h]
  exact LiftedTours.isHamiltonDecomposableInto_of_same_multiples g h3 r2 t2 h1 h2 hy' e y3 n1 n2

/-- **Eight neighbours, a step with half the multiples of another, or a quarter, an eighth...** The
multiples of `y` are a part of those of `s`, `2 ^ k` times fewer, with `k ≥ 1`. Those of `s` have an
index `d ≥ 3`. Neither `2 r` nor `2 t` is among them, and `d • r = a • s` and `d • t = b • s`, where
`a + b` is odd, or `d`, `a` and `b` are odd. The graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_pow_two_multiples [Finite A] [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) (gen : AddSubgroup.closure (S : Set A) = ⊤)
    (hs : s ∈ S) (hy : y ∈ S) (hr : r ∈ S) (ht : t ∈ S)
    (hy' : y ∈ AddSubgroup.zmultiples s) {k : ℕ} (k1 : 1 ≤ k)
    (part : addOrderOf s = 2 ^ k * addOrderOf y) (y3 : 3 ≤ addOrderOf y)
    (h3 : 3 ≤ (AddSubgroup.zmultiples s).index)
    (r2 : r + r ∉ AddSubgroup.zmultiples s) (t2 : t + t ∉ AddSubgroup.zmultiples s) (h1 : r ≠ t)
    (h2 : r + t ≠ 0) {a b : ℤ} (ha : (AddSubgroup.zmultiples s).index • r = a • s)
    (hb : (AddSubgroup.zmultiples s).index • t = b • s)
    (odd : Odd (a + b) ∨ Odd (AddSubgroup.zmultiples s).index ∧ Odd a ∧ Odd b) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  have less : 2 * addOrderOf y ≤ addOrderOf s := by
    rw [part]
    exact Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right two_pos k1)
  have n1 : y ≠ s := fun h => by rw [h] at less y3; omega
  have n2 : y ≠ -s := fun h => by rw [h, addOrderOf_neg] at less y3; omega
  obtain ⟨g, h⟩ := four_steps eight neg gen hs hy hr ht hy' y3 (by omega) n1 n2 r2 t2 h1 h2
  rw [h]
  exact LiftedTours.isHamiltonDecomposableInto_of_pow_two_multiples g h3 r2 t2 h1 h2 hy' k1 part y3
    ha hb odd

end EightSteps
