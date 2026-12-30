module

public import MusicConjectures.Paths.QuietSquares
public import MusicConjectures.Paths.TwinSteps
public import MusicConjectures.Paths.TwoHalves

/-!
# Eight neighbours: a step with half the multiples of another

Four steps `s`, `y`, `r`, `t` of a finite commutative group, where the multiples of `y` are one half
of those of `s`. The steps `r` and `t` make two Hamilton cycles of the classes modulo `s`, which
lift to two bundles of tours. If the shift of one bundle is odd, that bundle takes the step `y` and
the other one takes `s` (`TwinSteps.lean`). Here both shifts may be even.

* `LiftedTours.exists_cycles`: one bundle and `s`, after the exchanges of `QuietSquares.lean`, are a
  Hamilton cycle and a cycle `K` through all places with two quiet classes.
* `LiftedTours.Tour.exists_parts`, `LiftedTours.Tour.exists_halves`: the other bundle and `y` fall
  into two halves (in general into several parts), one moved by `s` from the other. Each is a copy
  of a group with two steps.
* `K` joins the halves (`TwoHalves.lean`).
* **`EightSteps.isHamiltonDecomposableInto_of_half`**: four Hamilton cycles, whatever the shifts,
  when the index of the multiples of `s` is 9 or more and the order of `y` is 5 or more. On 108
  notes, the steps 9, 12, 16 and 18 are such a set, with 9 as `s` and 18 as `y`.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers Strands

variable {A : Type*} [AddCommGroup A] {s : A} {m d : ℕ} {c c' : ℤ} {p q : ℤ → A}

/-! ### A bundle with an even shift, seen from every second multiple of `s` -/

/-- The places `(i, k)` that are the place `(0, 0)`, when `k` counts the steps `w • s`. -/
def periodStep (T : Tour s m d p c) (w : ℤ) : AddSubgroup (ℤ × ℤ) :=
  (period T).comap ((AddMonoidHom.id ℤ).prodMap (AddMonoidHom.mulRight w))

/-- **The parts of a bundle**: `n + 1` divides `w`, `m` and the shift, and is a combination of them.
The bundle falls into `n + 1` parts, each a copy of a group with two steps, one along the bundle and
one that is `w • s`. Each part is the one before moved by `s`. -/
theorem Tour.exists_parts [Finite A] (T : Tour s m d p c) (hd : 3 ≤ d) {w : ℤ} {n : ℕ}
    (gw : ((n + 1 : ℕ) : ℤ) ∣ w) (gm : ((n + 1 : ℕ) : ℤ) ∣ m) (gc : ((n + 1 : ℕ) : ℤ) ∣ c)
    {x z e : ℤ} (b : ((n + 1 : ℕ) : ℤ) = x * w + z * m + e * c) (y3 : 3 ≤ addOrderOf (w • s)) :
    ∃ (B : Type) (_ : AddCommGroup B) (u v : B) (φ : B × Fin (n + 1) ≃ A), ColourSwitch.Steps u v ∧
      AddSubgroup.closure {u, v} = ⊤ ∧ (∀ k : ℕ, k • v ≠ u) ∧
      (∀ b (i : Fin n), φ (b, i.succ) = φ (b, i.castSucc) + s) ∧
      (∀ b i, φ (b + v, i) = φ (b, i) + w • s) ∧
      TwoHalves.double φ (circulantGraph {u, v}) = graph s p ⊔ circulantGraph {w • s} := by
  -- the remainder of a height
  have par : ∀ {i y i' y'}, pt s p i y = pt s p i' y' → ((n + 1 : ℕ) : ℤ) ∣ y - y' := by
    intro i y i' y' h
    obtain ⟨k, hk⟩ := T.inj h
    obtain rfl : i = i' + k * d := by linarith
    rw [T.pt_shift, T.pt_eq] at h
    have := dvd_sub (gm.trans h) (gc.mul_left k)
    rwa [show y + k * c - y' - k * c = y - y' by ring] at this
  let B := (ℤ × ℤ) ⧸ periodStep T w
  have mem : ∀ y y' : ℤ × ℤ, -y + y' ∈ periodStep T w ↔
      pt s p y.1 (y.2 * w) = pt s p y'.1 (y'.2 * w) := fun y y' => by
    rw [periodStep, AddSubgroup.mem_comap, map_add, map_neg]
    exact (pt_eq_iff T _ _).symm
  let f : B → A := Quotient.lift (fun y : ℤ × ℤ => pt s p y.1 (y.2 * w)) fun y y' h =>
    (mem y y').1 (QuotientAddGroup.leftRel_apply.1 h)
  have hf : Function.Injective f := by
    rintro ⟨y⟩ ⟨y'⟩ h
    exact Quotient.sound (QuotientAddGroup.leftRel_apply.2 ((mem y y').2 h))
  have fmk : ∀ i k : ℤ, f (QuotientAddGroup.mk (i, k)) = pt s p i (k * w) := fun _ _ => rfl
  let g : B × Fin (n + 1) → A := fun y => f y.1 + ((y.2 : ℕ) : ℤ) • s
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨⟨i, k⟩, β⟩ ⟨⟨i', k'⟩, β'⟩ h
      change f (QuotientAddGroup.mk (i, k)) + _ = f (QuotientAddGroup.mk (i', k')) + _ at h
      have h0 := h
      simp only [fmk, pt, add_assoc, ← add_smul] at h
      have h1 := dvd_sub (par h) (gw.mul_left (k - k'))
      rw [show k * w + ((β : ℕ) : ℤ) - (k' * w + ((β' : ℕ) : ℤ)) - (k - k') * w =
        ((β : ℕ) : ℤ) - ((β' : ℕ) : ℤ) by ring] at h1
      have h2 : β = β' := by
        have b1 := β.2
        have b2 := β'.2
        have := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; omega)
        exact Fin.ext (by omega)
      subst h2
      exact Prod.ext (hf (add_right_cancel h0)) rfl
    · intro y
      obtain ⟨i, y, rfl⟩ := T.surj y
      have n0 : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by positivity
      have e1 := Int.emod_nonneg y n0.ne'
      have e2 := Int.emod_lt_of_pos y n0
      have e3 := Int.mul_ediv_add_emod y ((n + 1 : ℕ) : ℤ)
      set l := y / ((n + 1 : ℕ) : ℤ)
      refine ⟨(QuotientAddGroup.mk (i + l * e * d, l * x), ⟨(y % ((n + 1 : ℕ) : ℤ)).toNat,
        by omega⟩), ?_⟩
      simp only [g]
      rw [fmk, T.pt_shift, Int.toNat_of_nonneg e1]
      have : ∀ a b' : ℤ, pt s p i a + b' • s = pt s p i (a + b') := fun a b' => by
        simp only [pt, add_smul, add_assoc]
      rw [this, T.pt_eq]
      exact ⟨-(l * z), by linear_combination e3 - l * b⟩
  let φ : B × Fin (n + 1) ≃ A := Equiv.ofBijective g hg
  let u : B := QuotientAddGroup.mk (1, 0)
  let v : B := QuotientAddGroup.mk (0, 1)
  have hφ : ∀ y, φ y = g y := fun _ => rfl
  have f0 : f 0 = pt s p 0 0 := (fmk 0 0).trans (by simp)
  have ne : ∀ {i k : ℤ}, pt s p i (k * w) ≠ pt s p 0 0 → (QuotientAddGroup.mk (i, k) : B) ≠ 0 :=
    fun h h' => h (by rw [← fmk, h', f0])
  have c1 : ∀ {i y : ℤ}, i ≠ 0 → -2 ≤ i → i ≤ 2 → pt s p i y ≠ pt s p 0 0 := fun h1 h2 h3 => by
    simpa using T.pt_ne hd 0 _ 0 h1 h2 h3
  have st : ColourSwitch.Steps u v := by
    refine ⟨ne (i := 2) (k := 0) (c1 (by omega) (by omega) (by omega)),
      ne (i := 0) (k := 2) fun h => ?_,
      fun h => ne (i := 1) (k := -1) (c1 (by omega) (by omega) (by omega))
        ((show (QuotientAddGroup.mk (1, -1) : B) = u - v from rfl).trans (sub_eq_zero.2 h)),
      ne (i := 1) (k := 1) (c1 (by omega) (by omega) (by omega))⟩
    simp only [pt, zero_smul, add_zero] at h
    have h' : (2 : ℕ) • (w • s) = 0 := by
      rw [← natCast_zsmul, smul_smul]; exact add_eq_left.1 h
    have := Nat.le_of_dvd two_pos (addOrderOf_dvd_of_nsmul_eq_zero h')
    omega
  have gen : AddSubgroup.closure {u, v} = ⊤ := by
    refine (AddSubgroup.eq_top_iff' _).2 ?_
    rintro ⟨i, y⟩
    have e : (QuotientAddGroup.mk (i, y) : B) = i • u + y • v := by
      change _ = QuotientAddGroup.mk (i • ((1, 0) : ℤ × ℤ) + y • ((0, 1) : ℤ × ℤ))
      congr 1; simp
    change (QuotientAddGroup.mk (i, y) : B) ∈ _
    rw [e]
    exact add_mem (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)
  have mv : ∀ (i k j l : ℤ) β, φ (QuotientAddGroup.mk (i, k) + QuotientAddGroup.mk (j, l), β) =
      pt s p (i + j) (k * w + l * w + ((β : ℕ) : ℤ)) := fun i k j l β => by
    change pt s p (i + j) ((k + l) * w) + _ = _
    simp only [pt, add_smul, add_mul, add_assoc]
  have m0 : ∀ (i k : ℤ) β, φ (QuotientAddGroup.mk (i, k), β) =
      pt s p i (k * w + ((β : ℕ) : ℤ)) := fun i k β => by
    have := mv i k 0 0 β
    rw [show (QuotientAddGroup.mk (0, 0) : B) = 0 from rfl, add_zero] at this
    simpa using this
  refine ⟨B, inferInstance, u, v, φ, st, gen, fun k h => ?_, ?_, ?_, ?_⟩
  · have h1 : (QuotientAddGroup.mk (1, -(k : ℤ)) : B) = u - k • v := by
      change _ = QuotientAddGroup.mk ((1, 0) - k • ((0, 1) : ℤ × ℤ))
      congr 1; simp
    exact ne (i := 1) (k := -k) (c1 (by omega) (by omega) (by omega)) (by rw [h1, h, sub_self])
  · intro y i; simp [hφ, g, add_smul, add_assoc]
  · rintro ⟨i, k⟩ β
    change φ (QuotientAddGroup.mk (i, k) + QuotientAddGroup.mk (0, 1), β) =
      φ (QuotientAddGroup.mk (i, k), β) + _
    rw [mv, m0]; simp only [pt, add_zero]; module
  · have ws : w • s ≠ 0 := fun h => by rw [h] at y3; simp at y3
    ext y y'
    obtain ⟨⟨⟨i, k⟩, β⟩, rfl⟩ := φ.surjective y
    obtain ⟨⟨b', β'⟩, rfl⟩ := φ.surjective y'
    change (TwoHalves.double φ _).Adj (φ (QuotientAddGroup.mk (i, k), β)) _ ↔
      (_ ⊔ _ : SimpleGraph A).Adj (φ (QuotientAddGroup.mk (i, k), β)) _
    have k1 : pt s p (i + 1) (k * w + ((β : ℕ) : ℤ)) =
        φ (QuotientAddGroup.mk (i, k) + u, β) := by rw [mv]; simp
    have k2 : pt s p (i - 1) (k * w + ((β : ℕ) : ℤ)) =
        φ (QuotientAddGroup.mk (i, k) + -u, β) := by
      change _ = φ (_ + QuotientAddGroup.mk (-1, -0), β); rw [mv]; simp [sub_eq_add_neg]
    have k3 : pt s p i (k * w + ((β : ℕ) : ℤ)) + w • s =
        φ (QuotientAddGroup.mk (i, k) + v, β) := by rw [mv]; simp only [pt, add_zero]; module
    have k4 : pt s p i (k * w + ((β : ℕ) : ℤ)) - w • s =
        φ (QuotientAddGroup.mk (i, k) + -v, β) := by
      change _ = φ (_ + QuotientAddGroup.mk (-0, -1), β); rw [mv]; simp only [pt]; simp; module
    rw [TwoHalves.double_adj, sup_adj, m0, graph_adj T hd, step_adj ws, k1, k2, k3, k4]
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

/-- **The two halves**: a bundle whose shift is even falls into two halves, each a copy of a group
with two steps, one along the bundle and one that is `w • s`. -/
theorem Tour.exists_halves [Finite A] (T : Tour s m d p c) (hd : 3 ≤ d) (hm : 5 ≤ m) {w : ℤ}
    (hw : Int.gcd w m = 2) (hc : c % 2 = 0) :
    ∃ (B : Type) (_ : AddCommGroup B) (u v : B) (φ : B × Bool ≃ A), ColourSwitch.Steps u v ∧
      AddSubgroup.closure {u, v} = ⊤ ∧ (∀ k : ℕ, k • v ≠ u) ∧
      (∀ b, φ (b, true) = φ (b, false) + s) ∧ (∀ b, φ (b + v, false) = φ (b, false) + w • s) ∧
      TwoHalves.double φ (circulantGraph {u, v}) = graph s p ⊔ circulantGraph {w • s} := by
  have b := Int.gcd_eq_gcd_ab w m
  rw [hw] at b
  have gw := Int.gcd_dvd_left w m
  have gm := Int.gcd_dvd_right w m
  rw [hw] at gw gm
  have y3 : 3 ≤ addOrderOf (w • s) := by
    by_contra hh
    have h0 := addOrderOf_pos (w • s)
    have h2 : (2 : ℤ) • (w • s) = 0 := by
      rcases (by omega : addOrderOf (w • s) = 1 ∨ addOrderOf (w • s) = 2) with h | h
      · rw [AddMonoid.addOrderOf_eq_one_iff.1 h, smul_zero]
      · have := addOrderOf_nsmul_eq_zero (w • s)
        rw [h, ← natCast_zsmul] at this; exact this
    rw [smul_smul] at h2
    obtain ⟨l, hl⟩ := (T.order _).1 h2
    have h4 : (m : ℤ) ∣ 4 := ⟨l * Int.gcdA w m + 2 * Int.gcdB w m, by
      push_cast at b; linear_combination 2 * b + Int.gcdA w m * hl⟩
    have := Int.le_of_dvd (by omega) h4
    omega
  obtain ⟨B, i, u, v, φ, st, gen, hu, up, next, h⟩ := T.exists_parts hd (n := 1) (w := w) gw gm
    (Int.dvd_of_emod_eq_zero hc) (x := Int.gcdA w m) (z := Int.gcdB w m) (e := 0)
    (by push_cast at b ⊢; linear_combination b) y3
  refine ⟨B, i, u, v, ((Equiv.refl B).prodCongr finTwoEquiv.symm).trans φ, st, gen, hu,
    fun b => up b 0, fun b => next b _, ?_⟩
  rw [← h]
  ext y y'
  simp [TwoHalves.double]

/-! ### One tour of a bundle and one of the step -/

/-- **One bundle and the step `s`** after an exchange along squares that starts at the places of
`B`: a Hamilton cycle `Z` and a cycle `K` through all places, which keeps the edges of `s` that are
in no square. -/
theorem exists_cycles [Finite A] [DecidableEq A] (T : Tour s m d p c) (hd : 3 ≤ d) (hm : 3 ≤ m)
    {ν : Equiv.Perm A} (hν : Along s p ν) {B : Finset A} (free : Free s B)
    (ns : NoShared (fun _ => ν) ![B, ∅, ∅]) (one : One ν (sw s B))
    (all : StepOne s (fun _ => ν) ![B, ∅, ∅]) :
    ∃ Z K : SimpleGraph A, Z ⊔ K = graph s p ⊔ circulantGraph {s} ∧ Disjoint Z K ∧
      PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph Z Z ∧
      (∀ x, (K.neighborSet x).encard = 2) ∧ K.Connected ∧
      ∀ x, x ∉ B → ν.symm x ∉ B → K.Adj x (x + s) := by
  have s0 := T.step_ne hm
  let S : ℤ → ℤ → Prop := fun i y => pt s p i y ∈ B
  have H : Cut s p S :=
    { sat := fun {i y i' y'} e h => by simp only [S] at h ⊢; rwa [← e]
      up := fun i y h1 h2 => by
        simp only [S] at h1 h2
        rw [← pt_add] at h2
        exact free _ h1 h2
      side := fun i y h1 h2 => by
        simp only [S] at h1 h2
        rw [← hν] at h2
        exact (ns 0 0 _ h2 _ h1).2.1 rfl }
  have dis := disjoint_step T hd hm
  have cZ := hν.connected_of_one T hd hm H one
  have eZ : ∀ x, ((graph s p \ rungs s p S ⊔ posts s p S).neighborSet x).encard = 2 := fun x =>
    (encard_exchange dis rungs_le (posts_le T hm) x (H.encard_eq T hd hm x)).trans
      (encard_graph T hd x)
  have eK : ∀ x, ((circulantGraph {s} \ posts s p S ⊔ rungs s p S).neighborSet x).encard = 2 :=
    fun x => (encard_exchange dis.symm (posts_le T hm) rungs_le x
      (H.encard_eq T hd hm x).symm).trans (encard_step T hm x)
  have twice : ∀ x : A, x + s + s ≠ x := fun x h => by
    have := (T.order 2).1 (by rw [add_assoc] at h; rw [two_smul]; simpa using h)
    have := Int.le_of_dvd (by omega) this
    omega
  have keep : ∀ x, x ∉ B → ν.symm x ∉ B →
      (circulantGraph {s} \ posts s p S ⊔ rungs s p S).Adj x (x + s) := by
    intro x h1 h2
    refine Or.inl ⟨(step_adj s0).2 (Or.inl rfl), ?_⟩
    obtain ⟨i, y, rfl⟩ := T.surj x
    rw [hν.symm] at h2
    rw [posts_adj T hm H]
    rintro (⟨h | h, -⟩ | ⟨-, h⟩)
    · exact h1 h
    · exact h2 h
    · rw [← pt_sub] at h
      exact twice _ (by rw [h, sub_add_cancel])
  have rung : ∀ x ∈ B, (rungs s p S).Adj x (ν x) ∧ (rungs s p S).Adj (x + s) (ν x + s) := by
    intro x hx
    obtain ⟨i, y, rfl⟩ := T.surj x
    rw [hν, pt_add, pt_add]
    exact ⟨(rungs_adj T hd H).2 (Or.inl ⟨Or.inl hx, rfl⟩),
      (rungs_adj T hd H).2 (Or.inl ⟨Or.inr (by simpa using hx), rfl⟩)⟩
  refine ⟨_, _, ?_, disjoint_exchange dis rungs_le (posts_le T hm),
    PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
      ⟨inferInstance, cZ.nonempty, ⟨le_rfl, eZ⟩, cZ⟩, eK, ?_, keep⟩
  · exact sup_exchange rungs_le (posts_le T hm)
  · classical
    refine (connected_iff _).2 ⟨fun v w => ?_, ⟨0⟩⟩
    set K := circulantGraph {s} \ posts s p S ⊔ rungs s p S
    have eq : ∀ {a b : A}, K.Adj a b → decide (K.Reachable v a) = decide (K.Reachable v b) :=
      fun h => decide_eq_decide.2 ⟨fun h' => h'.trans h.reachable,
        fun h' => h'.trans h.symm.reachable⟩
    have := all (fun a => decide (K.Reachable v a)) (forall_fin_three.2
      ⟨fun a ha => ⟨eq (Or.inr (rung a ha).1), eq (Or.inr (rung a ha).2)⟩,
        fun a ha => by simp at ha, fun a ha => by simp at ha⟩)
      (fun a ha => (eq (keep a (ha 0).1 (ha 0).2)).symm) v w
    exact (decide_eq_decide.1 this).1 (Reachable.refl v)

/-- **Two bundles with even shifts, the step `s` and a step `w • s` with half its multiples.** The
number of classes is 9 or more, the order of `w • s` is 5 or more. The first bundle and `s` make a
Hamilton cycle and a cycle with two quiet classes; the second bundle falls into two halves. -/
theorem isHamiltonDecomposableInto_of_even_twins [Finite A] (T : Tour s m d p c)
    (T' : Tour s m d q c') (hN : Nat.card (A ⧸ AddSubgroup.zmultiples s) = d) (hd : 9 ≤ d) {w : ℤ}
    (hw : Int.gcd w m = 2) (h5 : 5 ≤ addOrderOf (w • s)) (e : c % 2 = 0) (e' : c' % 2 = 0)
    (n1 : w • s ≠ s) (n2 : w • s ≠ -s) (D : Disjoint (graph s p) (graph s q)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (graph s p ⊔ circulantGraph {s} ⊔ (graph s q ⊔ circulantGraph {w • s})) 4 := by
  classical
  let _ : Fintype (A ⧸ AddSubgroup.zmultiples s) := Fintype.ofFinite _
  have order : addOrderOf s = m := by
    refine Nat.dvd_antisymm (addOrderOf_dvd_iff_nsmul_eq_zero.2 ?_) ?_
    · rw [← natCast_zsmul]; exact (T.order _).2 (dvd_refl _)
    · have := (T.order (addOrderOf s)).1 (by rw [natCast_zsmul, addOrderOf_nsmul_eq_zero])
      exact_mod_cast this
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ℕ, w • s = w₀ • s := by
    obtain ⟨n, hn⟩ := mem_multiples_iff_mem_zmultiples.2
      (AddSubgroup.zsmul_mem_zmultiples s w)
    exact ⟨n, hn.symm⟩
  have m5 : 5 ≤ m := order ▸ h5.trans (Nat.le_of_dvd (addOrderOf_pos s) (by
    rw [hw₀]
    exact addOrderOf_dvd_of_nsmul_eq_zero (by
      rw [nsmul_left_comm, addOrderOf_nsmul_eq_zero, smul_zero])))
  obtain ⟨ν, μ, L, hν, H, hμ, move, round, nz, -⟩ :=
    exists_ways (by omega) (by omega) fun _ : Fin 3 => T
  have : NeZero (Int.gcd c m) := nz 0
  have m2 : 2 ∣ m := by rw [← hw]; exact_mod_cast Int.gcd_dvd_right w (m : ℤ)
  have g2 : 2 ∣ Int.gcd c m := Int.dvd_gcd (Int.dvd_of_emod_eq_zero e) (by exact_mod_cast m2)
  have gm : Int.gcd c m ≤ m := Nat.le_of_dvd (by omega) (by
    exact_mod_cast Int.gcd_dvd_right c (m : ℤ))
  obtain ⟨B, a, a', cl, free, one, ns, all, q1, q2⟩ := exists_quiet (H 0) (by omega)
    (order ▸ gm) (even_iff_two_dvd.2 g2) (hμ 0) (round 0) (move 0) (by
      rw [← Nat.card_eq_fintype_card, hN]; exact hd)
  obtain ⟨Z, K, ZK, dZK, hZ, eK, cK, keep⟩ :=
    exists_cycles T (by omega) (by omega) (hν 0) free ns one all
  obtain ⟨B', _, u, v, φ, st, gen, hu, up, next, hφ⟩ := T'.exists_halves (by omega) m5 hw e'
  -- the two pairs have no common edge
  have step1 := disjoint_zsmul_step T' (by omega) 1
  rw [one_smul] at step1
  have y0 : w • s ≠ 0 := fun h => by rw [h] at h5; simp at h5
  have dis : Disjoint (graph s p ⊔ circulantGraph {s}) (graph s q ⊔ circulantGraph {w • s}) := by
    refine disjoint_sup_left.2 ⟨disjoint_sup_right.2 ⟨D, disjoint_zsmul_step T (by omega) w⟩,
      disjoint_sup_right.2 ⟨step1.symm, ?_⟩⟩
    rw [disjoint_left]
    intro x x' h' h
    rw [step_adj y0] at h
    rw [step_adj (T.step_ne (by omega))] at h'
    rcases h with rfl | rfl <;> rcases h' with h' | h'
    · exact n1 (add_left_cancel h')
    · rw [sub_eq_add_neg] at h'; exact n2 (add_left_cancel h')
    · rw [sub_eq_add_neg] at h'; exact n2 (neg_eq_iff_eq_neg.1 (add_left_cancel h'))
    · exact n1 (sub_right_injective h')
  rw [← ZK, ← hφ] at dis ⊢
  have dK := (disjoint_sup_left.1 dis).2
  have dZ := (disjoint_sup_left.1 dis).1
  have cls' : ∀ (b : A) (i : ℕ), cls s (b + i • s) = cls s b := cls_height
  have three := TwoHalves.isHamiltonDecomposableInto_of_halves st gen hu up next hw₀ h5
    (fun h => by
      have := (T.order 2).1 (by rw [two_smul]; exact h)
      have := Int.le_of_dvd (by omega) this
      omega) eK cK dK.symm (a := ![a, a'])
    (fun i j h => cl (by rw [← cls' a i, ← cls' a' j]; exact congrArg _ h))
    (Fin.forall_fin_two.2 ⟨fun i h1 h2 => (fun h => keep _ h.1 h.2) (q1 _ (cls' _ _) h1 h2),
      fun i h1 h2 => (fun h => keep _ h.1 h.2) (q2 _ (cls' _ _) h1 h2)⟩)
  have := (PaperLib.SimpleGraph.IsHamiltonDecomposableInto.one hZ).sup three
    (disjoint_sup_right.2 ⟨dZ, dZK⟩)
  rw [sup_assoc, sup_comm K]
  exact this

/-- **A step with half the multiples of another**, whose index is 9 or more. Four steps `s`, `y`,
`r`, `t` that generate the group: the multiples of `y`, of order 5 or more, are one half of those of
`s`, and neither `2 r` nor `2 t` is a multiple of `s`. -/
theorem isHamiltonDecomposableInto_of_half [Finite A] {r t y : A}
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (h9 : 9 ≤ (AddSubgroup.zmultiples s).index)
    (hr : r + r ∉ AddSubgroup.zmultiples s) (ht : t + t ∉ AddSubgroup.zmultiples s) (h1 : r ≠ t)
    (h2 : r + t ≠ 0) (hy : y ∈ AddSubgroup.zmultiples s) (half : addOrderOf s = 2 * addOrderOf y)
    (y5 : 5 ≤ addOrderOf y) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, y, r, t}) 4 := by
  obtain ⟨p, c, q, c', T, T', D, hG⟩ := exists_tours gen (by omega) hr ht h1 h2
  obtain ⟨w, rfl, hw⟩ := exists_gcd hy half
  have n1 : w • s ≠ s := fun h => by rw [h] at half y5; omega
  have n2 : w • s ≠ -s := fun h => by rw [h, addOrderOf_neg] at half y5; omega
  have cop : ∀ {c : ℤ}, ¬ c % 2 = 0 → Int.gcd c (2 : ℕ) = 1 := fun {c} h => by
    exact Nat.coprime_two_right.2 (Int.natAbs_odd.2 (Int.odd_iff.2 (by omega)))
  by_cases e : c % 2 = 0
  · by_cases e' : c' % 2 = 0
    · have := isHamiltonDecomposableInto_of_even_twins T T' rfl h9 hw y5 e e' n1 n2 D
      rwa [sup_sup_sup_comm, sup_comm (circulantGraph {s}), ← sup_sup_sup_comm,
        circulantGraph_twins hG] at this
    · rw [← circulantGraph_twins (by rw [sup_comm, hG])]
      exact isHamiltonDecomposableInto_of_twins T' T (by omega) half two_pos hw (cop e') (by omega)
        n1 n2 D.symm
  · rw [← circulantGraph_twins hG]
    exact isHamiltonDecomposableInto_of_twins T T' (by omega) half two_pos hw (cop e) (by omega)
      n1 n2 D

end LiftedTours

namespace EightSteps

open SimpleGraph

variable {A : Type*} [AddCommGroup A] {s y r t : A}

/-- **Eight neighbours, a step with half the multiples of another.** The multiples of `y` are one
half of those of `s`. Their order is 5 or more, and the index of the multiples of `s` is 9 or more.
Neither `2 r` nor `2 t` is among the multiples of `s`. The graph splits into four Hamilton cycles.
-/
theorem isHamiltonDecomposableInto_of_half [Finite A] [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) (gen : AddSubgroup.closure (S : Set A) = ⊤)
    (hs : s ∈ S) (hy : y ∈ S) (hr : r ∈ S) (ht : t ∈ S)
    (hy' : y ∈ AddSubgroup.zmultiples s) (half : addOrderOf s = 2 * addOrderOf y)
    (y5 : 5 ≤ addOrderOf y) (h9 : 9 ≤ (AddSubgroup.zmultiples s).index)
    (r2 : r + r ∉ AddSubgroup.zmultiples s) (t2 : t + t ∉ AddSubgroup.zmultiples s) (h1 : r ≠ t)
    (h2 : r + t ≠ 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  have n1 : y ≠ s := fun h => by rw [h] at half y5; omega
  have n2 : y ≠ -s := fun h => by rw [h, addOrderOf_neg] at half y5; omega
  obtain ⟨g, h⟩ := four_steps eight neg gen hs hy hr ht hy' (by omega) (by omega) n1 n2 r2 t2 h1 h2
  rw [h]
  exact LiftedTours.isHamiltonDecomposableInto_of_half g h9 r2 t2 h1 h2 hy' half y5

end EightSteps
