module

public import MusicConjectures.Paths.SixNeighboursAll
public import MusicConjectures.Paths.TriplePlans

/-!
# A step of order 3 and six steps in different classes

* **`LiftedTours.isHamiltonDecomposableInto_of_order_three`**: `s` is an element of order 3 of a
  finite commutative group. Six elements, with the opposite of each, are in six different classes
  modulo the multiples of `s`, none in the class of 0; with `s` they generate the group. The graph
  splits into four Hamilton cycles.

Modulo the multiples of `s` there are seven classes or more, and the six steps split their graph
into three Hamilton cycles (`SixNeighboursAll.lean`). Each lifts to one tour or to three. The edges
of `s` make closed tours of three places. Exchanges on squares join them (`TripleTours.lean`).

* If two of the cycles lift to one tour, all exchanges are with the third
  (`isHamiltonDecomposableInto_of_path`).
* If one does, a class leaves the path (`isHamiltonDecomposableInto_of_one`).
* If none does, two classes in a row on the first cycle leave it, one for each of the two other
  cycles (`isHamiltonDecomposableInto_of_two`). This needs that the two pairs of neighbours are
  different. If they were the same at every place, whichever class goes to whichever cycle, one
  class would have three neighbours in one cycle.

The heights are chosen one after the other: of three, at most two are taken (`exists_free`,
`exists_free_ne`).
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers

variable {A : Type*} [AddCommGroup A] {s : A} {d : ℕ} {c : ℤ} {p q : ℤ → A}

/-! ### Heights that are free -/

/-- Of three heights in a column, one avoids two given places. -/
theorem Tour.exists_ne_two (T : Tour s 3 d p c) (u : ℤ) (f g : A) :
    ∃ k, pt s p u k ≠ f ∧ pt s p u k ≠ g := by
  by_contra h
  push Not at h
  have a1 : pt s p u 0 ≠ pt s p u 1 := fun e => by have := T.pt_eq.1 e; omega
  have a2 : pt s p u 0 ≠ pt s p u 2 := fun e => by have := T.pt_eq.1 e; omega
  have a3 : pt s p u 1 ≠ pt s p u 2 := fun e => by have := T.pt_eq.1 e; omega
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  grind

/-- The number of a class along a bundle. -/
theorem Tour.eq_of_cls (T : Tour s 3 d p c) {i j : ℤ} (hi : 0 ≤ i) (hi' : i < d) (hj : 0 ≤ j)
    (hj' : j < d) (h : cls s (p i) = cls s (p j)) : i = j := by
  obtain ⟨y, hy⟩ := cls_eq.1 h
  obtain ⟨m, hm⟩ := T.inj (i := j) (y := 0) (i' := i) (y' := y) (by simp [pt, hy])
  have : m = 0 := by
    by_contra q
    rcases lt_or_gt_of_ne q with q | q <;> nlinarith
  subst this; omega

theorem Tour.exists_cls (T : Tour s 3 d p c) (hd : 3 ≤ d) (g : A) :
    ∃ i : ℤ, 0 ≤ i ∧ i < d ∧ cls s g = cls s (p i) := by
  obtain ⟨i, y, rfl⟩ := T.surj g
  refine ⟨i % d, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega), ?_⟩
  rw [T.pt_round']
  exact (cls_eq.2 ⟨_, rfl⟩).symm

section free

variable {W : ℤ → Prop} {h : ℤ → ℤ} (T : Tour s 3 d p c) (ran : ∀ i, W i → 0 ≤ i ∧ i + 1 < d)
  {c' : ℤ} (T' : Tour s 3 d q c') {u v : ℤ} (hv : 0 ≤ v) (hv' : v < d)
  (huv : cls s (q u) = cls s (p v))
include T ran hv hv' huv

theorem TakenBy.at {k : ℤ} (H : TakenBy s p W h (pt s q u k)) :
    (W v ∧ pt s q u k = pt s p v (h v)) ∨ W (v - 1) ∧ pt s q u k = pt s p v (h (v - 1)) := by
  have e1 : cls s (pt s q u k) = cls s (p v) := (cls_eq.2 ⟨k, rfl⟩).symm.trans huv
  obtain ⟨i, hi, e | e⟩ := H
  · have := ran i hi
    obtain rfl := T.eq_of_cls (i := i) this.1 (by omega) hv hv'
      ((cls_eq.2 ⟨_, rfl⟩).trans ((congrArg (cls s) e).symm.trans e1))
    exact Or.inl ⟨hi, e⟩
  · have := ran i hi
    obtain rfl := T.eq_of_cls (i := i + 1) (by omega) this.2 hv hv'
      ((cls_eq.2 ⟨_, rfl⟩).trans ((congrArg (cls s) e).symm.trans e1))
    rw [add_sub_cancel_right]
    exact Or.inr ⟨hi, e⟩

include T'

theorem exists_free : ∃ k, ¬ TakenBy s p W h (pt s q u k) := by
  obtain ⟨k, h1, h2⟩ := T'.exists_ne_two u (pt s p v (h v)) (pt s p v (h (v - 1)))
  exact ⟨k, fun H => (H.at T ran hv hv' huv).elim (fun e => h1 e.2) fun e => h2 e.2⟩

/-- If the first bundle has one square at most at a place, one more edge can be avoided. -/
theorem exists_free_ne (one : ¬ W v ∨ ¬ W (v - 1)) (g : A) :
    ∃ k, ¬ TakenBy s p W h (pt s q u k) ∧ pt s q u k ≠ g := by
  rcases one with one | one
  · obtain ⟨k, h1, h2⟩ := T'.exists_ne_two u (pt s p v (h (v - 1))) g
    exact ⟨k, fun H => (H.at T ran hv hv' huv).elim (fun e => one e.1) fun e => h1 e.2, h2⟩
  · obtain ⟨k, h1, h2⟩ := T'.exists_ne_two u (pt s p v (h v)) g
    exact ⟨k, fun H => (H.at T ran hv hv' huv).elim (fun e => h1 e.2) fun e => one e.1, h2⟩

end free

/-! ### Three bundles in good position -/

section position

variable [Finite A] {G : SimpleGraph A} {p : Fin 3 → ℤ → A} {c : Fin 3 → ℤ}
  (T : ∀ r, Tour s 3 d (p r) (c r))
  (dis : ∀ r r', r ≠ r' → Disjoint (graph s (p r)) (graph s (p r')))
  (hG : ∀ v w, G.Adj v w ↔ (∃ r, (graph s (p r)).Adj v w) ∨ (circulantGraph {s}).Adj v w)
include T dis hG

/-- Two bundles are one tour each. -/
theorem isHamiltonDecomposableInto_of_path (hd : 3 ≤ d) (h1 : ¬ (3 : ℤ) ∣ c 1)
    (h2 : ¬ (3 : ℤ) ∣ c 2) : PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 4 := by
  have plan := triplePlan_path (n := d)
  obtain ⟨h, hh⟩ := exists_proper (n := d) (c 0) (fun i hi => by have := plan.ran i hi; omega)
    (i₀ := 0) (j₀ := 1) (by omega) (by omega) (by omega)
  exact plan.isHamiltonDecomposableInto hd T dis hG hh False.elim False.elim (fun _ => h1)
    (fun _ => h2) False.elim (k := 0) (k' := 0) (l := 0) (l' := 0) False.elim False.elim False.elim
    False.elim False.elim

/-- One bundle is one tour, and another one is three. -/
theorem isHamiltonDecomposableInto_of_one (hd : 7 ≤ d) (h1 : (3 : ℤ) ∣ c 1) (h2 : ¬ (3 : ℤ) ∣ c 2)
    {x z : ℤ} (hx : 1 ≤ x) (hxz : x < z) (hz : z < d) (e0 : cls s (p 1 0) = cls s (p 0 0))
    (e1 : cls s (p 1 1) = cls s (p 0 x)) (e2 : cls s (p 1 (d - 1)) = cls s (p 0 z)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 4 := by
  have plan := triplePlan_one hx hxz hz
  obtain ⟨i₀, j₀, a1, a2, a3⟩ : ∃ i j : ℤ, (1 ≤ i ∧ i + 1 < d ∧ i ≠ x) ∧
      (1 ≤ j ∧ j + 1 < d ∧ j ≠ x) ∧ i ≠ j := by
    by_cases x1 : x = 1
    · exact ⟨2, 3, by omega, by omega, by omega⟩
    by_cases x2 : x = 2
    · exact ⟨1, 3, by omega, by omega, by omega⟩
    · exact ⟨1, 2, by omega, by omega, by omega⟩
  obtain ⟨h, hh⟩ := exists_proper (n := d) (c 0) (fun i hi => by have := plan.ran i hi; omega)
    a1 a2 a3
  obtain ⟨k', b1⟩ := exists_free (h := h) (T 0) plan.ran (T 1) (by omega) hz e2
  obtain ⟨k, b2, b3⟩ := exists_free_ne (h := h) (T 0) plan.ran (T 1) (by omega) (by omega) e1
    (Or.inl (by omega)) (pt s (p 1) 1 k')
  exact plan.isHamiltonDecomposableInto (by omega) T dis hG hh
    (fun _ => ⟨h1, fun i hi => by omega, by omega, by omega, by omega, e0, e1, e2⟩) False.elim
    (fun h => (h trivial).elim) (fun _ => h2) (fun _ => False.elim) (k := k) (k' := k') (l := 0)
    (l' := 0) (fun _ h => b3 ((T 1).pt_eq.2 (by exact_mod_cast h))) False.elim (fun _ => ⟨b2, b1⟩)
    False.elim fun _ => False.elim

/-- All bundles are three tours each. -/
theorem isHamiltonDecomposableInto_of_two (hd : 7 ≤ d) (h1 : (3 : ℤ) ∣ c 1) (h2 : (3 : ℤ) ∣ c 2)
    {a b x z x' z' : ℤ} (hab : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0)
    (hx : 2 ≤ x) (hxz : x < z) (hz : z < d) (hxz' : x' < z') (hz' : z' < d)
    (hxx : x < x' ∨ x = x' ∧ z < z')
    (e0 : cls s (p 1 0) = cls s (p 0 a)) (e1 : cls s (p 1 1) = cls s (p 0 x))
    (e2 : cls s (p 1 (d - 1)) = cls s (p 0 z)) (f0 : cls s (p 2 0) = cls s (p 0 b))
    (f1 : cls s (p 2 1) = cls s (p 0 x')) (f2 : cls s (p 2 (d - 1)) = cls s (p 0 z')) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 4 := by
  have two : ∀ e e' : ℤ, ∃ i j : ℤ, (2 ≤ i ∧ i + 1 < d ∧ i ≠ e ∧ i ≠ e') ∧
      (2 ≤ j ∧ j + 1 < d ∧ j ≠ e ∧ j ≠ e') ∧ i ≠ j := fun e e' => by
    by_contra h
    push Not at h
    have q1 := h 2 3
    have q2 := h 2 4
    have q3 := h 2 5
    have q4 := h 3 4
    have q5 := h 3 5
    have q6 := h 4 5
    omega
  -- places in different classes
  have far : ∀ {i j v w k l : ℤ}, 0 ≤ v → v < d → 0 ≤ w → w < d → v ≠ w →
      cls s (p 1 i) = cls s (p 0 v) → cls s (p 2 j) = cls s (p 0 w) →
      pt s (p 1) i k ≠ pt s (p 2) j l := fun {i j v w k l} a1 a2 a3 a4 a5 a6 a7 h => by
    refine a5 ((T 0).eq_of_cls a1 a2 a3 a4 ?_)
    rw [← a6, ← a7]
    exact (cls_eq.2 ⟨k, rfl⟩).trans ((congrArg (cls s) h).trans (cls_eq.2 ⟨l, rfl⟩).symm)
  have end1 : ∀ {W R lab} {h : ℤ → ℤ}, TriplePlan d True True a x z b x' z' W R lab →
      Proper (c 0) W h → (∀ i, W i → 2 ≤ i) → ∀ {k k' l l' : ℤ},
      ¬ TakenBy s (p 0) W h (pt s (p 1) 1 k) → ¬ TakenBy s (p 0) W h (pt s (p 1) (d - 1) k') →
      ¬ TakenBy s (p 0) W h (pt s (p 2) 1 l) → ¬ TakenBy s (p 0) W h (pt s (p 2) (d - 1) l') →
      ¬ (3 : ℤ) ∣ k - k' → ¬ (3 : ℤ) ∣ l - l' →
      (x = x' → pt s (p 1) 1 k ≠ pt s (p 2) 1 l) →
      (z = x' → pt s (p 1) (d - 1) k' ≠ pt s (p 2) 1 l) →
      (z = z' → pt s (p 1) (d - 1) k' ≠ pt s (p 2) (d - 1) l') →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 4 := by
    intro W R lab h plan hh low k k' l l' b1 b2 b3 b4 b5 b6 b7 b8 b9
    refine plan.isHamiltonDecomposableInto (by omega) T dis hG hh
      (fun _ => ⟨h1, fun i hi => by have := low i hi; omega, by omega, by omega, by omega, e0, e1,
        e2⟩)
      (fun _ => ⟨h2, fun i hi => by have := low i hi; omega, by omega, by omega, by omega, f0, f1,
        f2⟩)
      (fun h => (h trivial).elim) (fun h => (h trivial).elim) (fun _ _ => by omega) (fun _ => b5)
      (fun _ => b6) (fun _ => ⟨b1, b2⟩) (fun _ => ⟨b3, b4⟩) fun _ _ => ⟨?_, ?_, ?_, ?_⟩
    · by_cases e : x = x'
      exacts [b7 e, far (by omega) (by omega) (by omega) (by omega) e e1 f1]
    · exact far (by omega) (by omega) (by omega) (by omega) (by omega) e1 f2
    · by_cases e : z = x'
      exacts [b8 e, far (by omega) (by omega) (by omega) (by omega) e e2 f1]
    · by_cases e : z = z'
      exacts [b9 e, far (by omega) (by omega) (by omega) (by omega) e e2 f2]
  have ne : ∀ (r : Fin 3) {i k k' : ℤ}, pt s (p r) i k ≠ pt s (p r) i k' → ¬ (3 : ℤ) ∣ k - k' :=
    fun r i k k' hk h => hk ((T r).pt_eq.2 (by exact_mod_cast h))
  have ne' : ∀ (r : Fin 3) {i k k' : ℤ}, pt s (p r) i k ≠ pt s (p r) i k' → ¬ (3 : ℤ) ∣ k' - k :=
    fun r i k k' hk h => ne r hk.symm h
  rcases hxx with hxx | ⟨rfl, hzz⟩
  · by_cases ez : z = z'
    · -- the common place `z = z'`
      subst ez
      have plan := triplePlan_two (e := z - 1) hab hx hxz hz hxx hxz' hz (by omega) (by omega)
        (by omega)
      obtain ⟨i₀, j₀, a1, a2, a3⟩ := two x (z - 1)
      obtain ⟨h, hh⟩ := exists_proper (n := d) (c 0)
        (fun i hi => by have := plan.ran i hi; omega) a1 a2 a3
      obtain ⟨l, b3⟩ := exists_free (h := h) (T 0) plan.ran (T 2) (by omega) (by omega) f1
      obtain ⟨l', b4, b6⟩ := exists_free_ne (h := h) (T 0) plan.ran (T 2) (by omega) (by omega) f2
        (Or.inr (by omega)) (pt s (p 2) (d - 1) l)
      obtain ⟨k', b2, b9⟩ := exists_free_ne (h := h) (T 0) plan.ran (T 1) (by omega) (by omega) e2
        (Or.inr (by omega)) (pt s (p 2) (d - 1) l')
      obtain ⟨k, b1, b5⟩ := exists_free_ne (h := h) (T 0) plan.ran (T 1) (by omega) (by omega) e1
        (Or.inl (by omega)) (pt s (p 1) 1 k')
      exact end1 plan hh (fun i hi => hi.1) b1 b2 b3 b4 (ne 1 b5) (ne' 2 b6) (by omega) (by omega)
        fun _ => b9
    · have plan := triplePlan_two (e := x') hab hx hxz hz hxx hxz' hz' le_rfl hxz' (Or.inl rfl)
      obtain ⟨i₀, j₀, a1, a2, a3⟩ := two x x'
      obtain ⟨h, hh⟩ := exists_proper (n := d) (c 0)
        (fun i hi => by have := plan.ran i hi; omega) a1 a2 a3
      obtain ⟨l', b4⟩ := exists_free (h := h) (T 0) plan.ran (T 2) (by omega) (by omega) f2
      obtain ⟨l, b3, b6⟩ := exists_free_ne (h := h) (T 0) plan.ran (T 2) (by omega) (by omega) f1
        (Or.inl (by omega)) (pt s (p 2) 1 l')
      -- a height at `z`, which may be `x'`
      obtain ⟨k', b2, b8⟩ : ∃ k', ¬ TakenBy s (p 0) _ h (pt s (p 1) (d - 1) k') ∧
          (z = x' → pt s (p 1) (d - 1) k' ≠ pt s (p 2) 1 l) := by
        by_cases e : z = x'
        · obtain ⟨k', b2, b8⟩ := exists_free_ne (h := h) (T 0) plan.ran (T 1) (by omega) (by omega)
            e2 (Or.inl (by omega)) (pt s (p 2) 1 l)
          exact ⟨k', b2, fun _ => b8⟩
        · obtain ⟨k', b2⟩ := exists_free (h := h) (T 0) plan.ran (T 1) (by omega) (by omega) e2
          exact ⟨k', b2, fun h => absurd h e⟩
      obtain ⟨k, b1, b5⟩ := exists_free_ne (h := h) (T 0) plan.ran (T 1) (by omega) (by omega) e1
        (Or.inl (by omega)) (pt s (p 1) 1 k')
      exact end1 plan hh (fun i hi => hi.1) b1 b2 b3 b4 (ne 1 b5) (ne 2 b6) (by omega) b8
        fun h => absurd h ez
  · -- the common place `x = x'`
    have plan := triplePlan_two' hab hx hxz hzz hz'
    obtain ⟨i₀, j₀, a1, a2, a3⟩ := two x (z' - 1)
    obtain ⟨h, hh⟩ := exists_proper (n := d) (c 0)
      (fun i hi => by have := plan.ran i hi; omega) a1 a2 a3
    obtain ⟨k', b2⟩ := exists_free (h := h) (T 0) plan.ran (T 1) (by omega) (by omega) e2
    obtain ⟨k, b1, b5⟩ := exists_free_ne (h := h) (T 0) plan.ran (T 1) (by omega) (by omega) e1
      (Or.inl (by omega)) (pt s (p 1) 1 k')
    obtain ⟨l, b3, b7⟩ := exists_free_ne (h := h) (T 0) plan.ran (T 2) (by omega) (by omega) f1
      (Or.inl (by omega)) (pt s (p 1) 1 k)
    obtain ⟨l', b4, b6⟩ := exists_free_ne (h := h) (T 0) plan.ran (T 2) (by omega) (by omega) f2
      (Or.inr (by omega)) (pt s (p 2) (d - 1) l)
    exact end1 plan hh (fun i hi => hi.1) b1 b2 b3 b4 (ne 1 b5) (ne' 2 b6) (fun _ => b7.symm)
      (by omega) (by omega)

end position

/-! ### Every three bundles can be put in good position -/

/-- The two neighbours of a class in a bundle. -/
def near (s : A) (p : ℤ → A) (w : A ⧸ AddSubgroup.zmultiples s) :
    Set (A ⧸ AddSubgroup.zmultiples s) :=
  {w' | ∃ j, cls s (p j) = w ∧ (w' = cls s (p (j + 1)) ∨ w' = cls s (p (j - 1)))}

theorem Tour.near_eq (T : Tour s 3 d p c) (j : ℤ) :
    near s p (cls s (p j)) = {cls s (p (j + 1)), cls s (p (j - 1))} := by
  have key : ∀ i, cls s (p i) = cls s (p j) → ∀ k, cls s (p (i + k)) = cls s (p (j + k)) := by
    intro i h k
    obtain ⟨y, hy⟩ := cls_eq.1 h
    have := T.pt_move (i := j) (y := 0) (i' := i) (y' := y) (by simp [pt, hy]) k
    exact ((cls_eq.2 ⟨0, rfl⟩).trans ((congrArg (cls s) this).trans
      (cls_eq.2 ⟨y, rfl⟩).symm)).symm
  ext w
  simp only [near, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, h1, h2⟩
    have a := key i h1 1
    have b := key i h1 (-1)
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] at b
    rwa [a, b] at h2
  · exact fun h => ⟨j, rfl, h⟩

theorem near_symm {w w' : A ⧸ AddSubgroup.zmultiples s} (h : w' ∈ near s p w) :
    w ∈ near s p w' := by
  obtain ⟨j, rfl, rfl | rfl⟩ := h
  · exact ⟨j + 1, rfl, Or.inr (by rw [add_sub_cancel_right])⟩
  · exact ⟨j - 1, rfl, Or.inl (by rw [sub_add_cancel])⟩

/-- A bundle can be written so that it starts at a given class, and the class after it has a smaller
number than the class before it. -/
theorem Tour.exists_start {c' : ℤ} (T : Tour s 3 d p c) (T' : Tour s 3 d q c') (hd : 3 ≤ d)
    (v : ℤ) : ∃ q' c'', ∃ x z : ℤ, Tour s 3 d q' c'' ∧ graph s q' = graph s q ∧
      ((3 : ℤ) ∣ c'' ↔ (3 : ℤ) ∣ c') ∧ 0 ≤ x ∧ x < z ∧ z < d ∧ cls s (q' 0) = cls s (p v) ∧
      cls s (q' 1) = cls s (p x) ∧ cls s (q' (d - 1)) = cls s (p z) ∧
      near s q (cls s (p v)) = {cls s (p x), cls s (p z)} := by
  obtain ⟨j, -, -, hj⟩ := T'.exists_cls hd (p v)
  obtain ⟨x, x0, xd, hx⟩ := T.exists_cls hd (q (j + 1))
  obtain ⟨z, z0, zd, hz⟩ := T.exists_cls hd (q (j - 1))
  have hn : near s q (cls s (p v)) = {cls s (p x), cls s (p z)} := by
    rw [hj, T'.near_eq, hx, hz]
  have per : ∀ i, cls s (q (i + d)) = cls s (q i) := fun i => by
    rw [T'.shift]; exact (cls_eq.2 ⟨_, rfl⟩).symm
  have hxz : x ≠ z := fun h => by
    subst h
    obtain ⟨y, hy⟩ := cls_eq.1 (hz.trans hx.symm)
    have := T'.pt_ne hd (j - 1) 0 y (k := 2) (by omega) (by omega) (by omega)
    rw [show j - 1 + 2 = j + 1 by ring] at this
    exact this (by simp [pt, hy])
  rcases lt_or_gt_of_ne hxz with h | h
  · refine ⟨_, _, x, z, T'.move j, graph_move j, Iff.rfl, x0, h, zd, ?_, ?_, ?_, hn⟩
    · rw [hj, zero_add]
    · rw [← hx, add_comm]
    · rw [← hz, ← per (j - 1)]; congr 2; ring
  · refine ⟨_, _, z, x, (T'.move j).flip, (graph_flip (p := fun i => q (i + j))).trans
      (graph_move j), dvd_neg, z0, h, xd, ?_, ?_, ?_, by rw [hn, Set.pair_comm]⟩
    · rw [hj, neg_zero, zero_add]
    · rw [← hz]; congr 2; ring
    · rw [← hx, ← per (-(d - 1) + j)]; congr 2; ring

/-- **Three bundles over seven classes or more, with a step of order 3**: four Hamilton cycles. No
two bundles join the same classes. -/
theorem isHamiltonDecomposableInto_of_three_bundles [Finite A] {G : SimpleGraph A}
    {p : Fin 3 → ℤ → A} {c : Fin 3 → ℤ} (T : ∀ r, Tour s 3 d (p r) (c r))
    (dis : ∀ r r', r ≠ r' → Disjoint (graph s (p r)) (graph s (p r')))
    (apart : ∀ r r', r ≠ r' → ∀ w, Disjoint (near s (p r) w) (near s (p r') w))
    (hG : ∀ v w, G.Adj v w ↔ (∃ r, (graph s (p r)).Adj v w) ∨ (circulantGraph {s}).Adj v w)
    (hd : 7 ≤ d) : PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 4 := by
  -- the bundles in another order, each written in another way
  have use : ∀ (σ : Equiv.Perm (Fin 3)) (p' : Fin 3 → ℤ → A),
      (∀ r, graph s (p' r) = graph s (p (σ r))) →
      (∀ r r', r ≠ r' → Disjoint (graph s (p' r)) (graph s (p' r'))) ∧
      ∀ v w, G.Adj v w ↔ (∃ r, (graph s (p' r)).Adj v w) ∨ (circulantGraph {s}).Adj v w :=
    fun σ p' h => ⟨fun r r' hr => by rw [h, h]; exact dis _ _ fun e => hr (σ.injective e),
      fun v w => by rw [hG, σ.surjective.exists]; simp only [h]⟩
  -- one of the two other bundles goes from the class `v` to classes beyond 0 and 1
  by_cases zero : ∀ r, (3 : ℤ) ∣ c r
  · -- a place where the two pairs of neighbours are different
    obtain ⟨i, σ, σ0, hi⟩ : ∃ (i : ℤ) (σ : Equiv.Perm (Fin 3)), σ 0 = 0 ∧
        near s (p (σ 1)) (cls s (p 0 i)) ≠ near s (p (σ 2)) (cls s (p 0 (i + 1))) := by
      by_contra h
      push Not at h
      have h1 := fun i => h i 1 rfl
      have h2 := fun i => h i (Equiv.swap 1 2) (by decide)
      simp only [Equiv.Perm.coe_one, id_eq] at h1
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at h2
      have h3 : ∀ i, near s (p 1) (cls s (p 0 i)) = near s (p 1) (cls s (p 0 (i + 1 + 1))) :=
        fun i => (h1 i).trans (h2 (i + 1))
      obtain ⟨j, -, -, hj⟩ := (T 1).exists_cls (by omega) (p 0 0)
      have m0 : cls s (p 1 (j + 1)) ∈ near s (p 1) (cls s (p 0 0)) := ⟨j, hj.symm, Or.inl rfl⟩
      have m2 := h3 0 ▸ m0
      have m4 := h3 _ ▸ m2
      have n0 := near_symm m0
      have n2 := near_symm m2
      have n4 := near_symm m4
      rw [(T 1).near_eq] at n0 n2 n4
      have eq := fun {i j : ℤ} (a1 : 0 ≤ i) (a2 : i < d) (a3 : 0 ≤ j) (a4 : j < d) =>
        (T 0).eq_of_cls a1 a2 a3 a4
      have e1 : cls s (p 0 0) ≠ cls s (p 0 (0 + 1 + 1)) := fun h => by
        have := eq (by omega) (by omega) (by omega) (by omega) h; omega
      have e2 : cls s (p 0 0) ≠ cls s (p 0 (0 + 1 + 1 + 1 + 1)) := fun h => by
        have := eq (by omega) (by omega) (by omega) (by omega) h; omega
      have e3 : cls s (p 0 (0 + 1 + 1)) ≠ cls s (p 0 (0 + 1 + 1 + 1 + 1)) := fun h => by
        have := eq (by omega) (by omega) (by omega) (by omega) h; omega
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at n0 n2 n4
      rcases n0 with n0 | n0 <;> rcases n2 with n2 | n2 <;> rcases n4 with n4 | n4 <;>
        first
          | exact e1 (n0.trans n2.symm)
          | exact e2 (n0.trans n4.symm)
          | exact e3 (n2.trans n4.symm)
    have T0 := (T 0).move i
    have n10 : σ 1 ≠ 0 := fun h => by rw [← σ0] at h; exact absurd (σ.injective h) (by decide)
    have n20 : σ 2 ≠ 0 := fun h => by rw [← σ0] at h; exact absurd (σ.injective h) (by decide)
    obtain ⟨q, cq, x, z, Tq, gq, dq, x0, xz, zd, q0, q1, q2, nq⟩ :=
      T0.exists_start (T (σ 1)) (by omega) 0
    obtain ⟨q', cq', x', z', Tq', gq', dq', x0', xz', zd', q0', q1', q2', nq'⟩ :=
      T0.exists_start (T (σ 2)) (by omega) 1
    -- neighbours are not the class itself, nor its neighbours in the first bundle
    have big : ∀ {r} {v x : ℤ}, r ≠ 0 → (v = 0 ∨ v = 1) → 0 ≤ x → x < d →
        cls s (p 0 (x + i)) ∈ near s (p r) (cls s (p 0 (v + i))) → 2 ≤ x := by
      intro r v x hr hv hx hx' hm
      have no : cls s (p 0 (x + i)) ∉ near s (p 0) (cls s (p 0 (v + i))) := fun h =>
        Set.disjoint_left.1 (apart r 0 hr _) hm h
      rw [(T 0).near_eq] at no
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at no
      have self : x ≠ v := by
        rintro rfl
        obtain ⟨j, -, -, hj⟩ := (T r).exists_cls (by omega) (p 0 (x + i))
        rw [hj, (T r).near_eq] at hm
        have a : ∀ {k : ℤ}, k ≠ 0 → -2 ≤ k → k ≤ 2 → cls s (p r j) ≠ cls s (p r (j + k)) :=
          fun {k} h1 h2 h3 h => by
            obtain ⟨y, hy⟩ := cls_eq.1 h
            exact (T r).pt_ne (by omega) j 0 y h1 h2 h3 (by simp [pt, hy])
        rcases hm with h | h
        · exact a one_ne_zero (by omega) (by omega) h
        · exact a (k := -1) (by omega) (by omega) (by omega) h
      by_contra h
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : v = 0 ∧ x = 1 ∨ v = 1 ∧ x = 0 := by omega
      · exact no.1 (by congr 2; ring)
      · exact no.2 (by congr 2; ring)
    have x2 : 2 ≤ x := big n10 (Or.inl rfl) x0 (by omega) (by rw [nq]; exact Or.inl rfl)
    have x2' : 2 ≤ x' := big n20 (Or.inr rfl) x0' (by omega) (by rw [nq']; exact Or.inl rfl)
    have hne : ¬ (x = x' ∧ z = z') := by
      rintro ⟨rfl, rfl⟩
      refine hi ?_
      rw [zero_add] at nq
      rw [nq, add_comm i 1, nq']
    rcases (by omega : (x < x' ∨ x = x' ∧ z < z') ∨ x' < x ∨ x' = x ∧ z' < z) with h | h
    · obtain ⟨u1, u2⟩ := use σ ![fun j => p 0 (j + i), q, q'] fun r => by
        fin_cases r
        exacts [(graph_move i).trans (by rw [← σ0]; rfl), gq, gq']
      refine isHamiltonDecomposableInto_of_two (c := ![c 0, cq, cq']) (fun r => ?_) u1 u2 hd
        (dq.2 (zero _)) (dq'.2 (zero _)) (Or.inl ⟨rfl, rfl⟩) x2 xz zd xz' zd' h q0 q1 q2 q0' q1' q2'
      fin_cases r
      exacts [T0, Tq, Tq']
    · obtain ⟨u1, u2⟩ := use (σ * Equiv.swap 1 2) ![fun j => p 0 (j + i), q', q] fun r => by
        fin_cases r
        exacts [(graph_move i).trans (by rw [← σ0]; rfl), gq', gq]
      refine isHamiltonDecomposableInto_of_two (c := ![c 0, cq', cq]) (fun r => ?_) u1 u2 hd
        (dq'.2 (zero _)) (dq.2 (zero _)) (Or.inr ⟨rfl, rfl⟩) x2' xz' zd' xz zd h q0' q1' q2' q0 q1
        q2
      fin_cases r
      exacts [T0, Tq', Tq]
  · obtain ⟨r₂, h2⟩ := not_forall.1 zero
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 3), σ 2 = r₂ := ⟨Equiv.swap 2 r₂, by simp⟩
    subst hσ
    -- if another bundle is one tour too, the third one is the path
    by_cases h1 : (3 : ℤ) ∣ c (σ 1)
    · by_cases h0 : (3 : ℤ) ∣ c (σ 0)
      · obtain ⟨q, cq, x, z, Tq, gq, dq, x0, xz, zd, q0, q1, q2, nq⟩ :=
          (T (σ 0)).exists_start (T (σ 1)) (by omega) 0
        obtain ⟨u1, u2⟩ := use σ ![p (σ 0), q, p (σ 2)] fun r => by
          fin_cases r
          exacts [rfl, gq, rfl]
        have x1 : x ≠ 0 := by
          rintro rfl
          have : cls s (p (σ 0) 0) ∈ near s (p (σ 1)) (cls s (p (σ 0) 0)) := by
            rw [nq]; exact Or.inl rfl
          rw [← q0] at q1
          obtain ⟨y, hy⟩ := cls_eq.1 q1
          exact Tq.pt_ne (by omega) 0 y 0 one_ne_zero (by omega) (by omega) (by simp [pt, hy])
        refine isHamiltonDecomposableInto_of_one (c := ![c (σ 0), cq, c (σ 2)]) (fun r => ?_) u1 u2
          hd (dq.2 h1) h2 (by omega) xz zd q0 q1 q2
        fin_cases r
        exacts [T _, Tq, T _]
      · obtain ⟨u1, u2⟩ := use (σ * Equiv.swap 0 1)
          (fun r => p ((σ * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) r))
          fun _ => rfl
        exact isHamiltonDecomposableInto_of_path (fun r => T _) u1 u2 (by omega)
          (by simpa using h0) (by simpa [Equiv.swap_apply_of_ne_of_ne] using h2)
    · obtain ⟨u1, u2⟩ := use σ (fun r => p (σ r)) fun _ => rfl
      exact isHamiltonDecomposableInto_of_path (fun r => T _) u1 u2 (by omega) h1 h2

/-! ### Six steps in different classes -/

/-- **A step of order 3, and six steps in six different classes modulo it**, none of them the class
of 0. The graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_order_three [Finite A] {L : Finset A} (six : L.card = 6)
    (neg : ∀ x ∈ L, -x ∈ L) (three : addOrderOf s = 3)
    (zero : ∀ x ∈ L, x ∉ AddSubgroup.zmultiples s)
    (sep : ∀ x ∈ L, ∀ y ∈ L, x - y ∈ AddSubgroup.zmultiples s → x = y)
    (gen : AddSubgroup.closure (insert s (L : Set A)) = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert s (L : Set A))) 4 := by
  classical
  have order : ∀ y : ℤ, y • s = 0 ↔ ((3 : ℕ) : ℤ) ∣ y := fun y => by
    rw [← three]; exact addOrderOf_dvd_iff_zsmul_eq_zero.symm
  have c0 : ∀ {x : A}, cls s x = 0 ↔ x ∈ AddSubgroup.zmultiples s := fun {x} =>
    QuotientAddGroup.eq_zero_iff x
  have zero' : ∀ x ∈ (L : Set A), cls s x ≠ 0 := fun x hx h => zero x hx (c0.1 h)
  have sep' : ∀ {x y : A}, x ∈ (L : Set A) → y ∈ (L : Set A) → cls s x = cls s y → x = y :=
    fun {x y} hx hy h => sep x hx y hy (c0.1 (sub_eq_zero.2 h))
  -- the six classes
  let L' := L.image (cls s)
  have coe : (L' : Set (A ⧸ AddSubgroup.zmultiples s)) = cls s '' (L : Set A) := Finset.coe_image
  have six' : L'.card = 6 := by
    rw [Finset.card_image_of_injOn fun x hx y hy h => sep' hx hy h, six]
  have n0 : 0 ∉ L' := fun h => by
    obtain ⟨x, hx, h⟩ := Finset.mem_image.1 h
    exact zero' x hx h
  have neg' : ∀ x ∈ L', -x ∈ L' := fun x h => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
    exact Finset.mem_image.2 ⟨-u, neg u hu, rfl⟩
  have gen' : AddSubgroup.closure (L' : Set (A ⧸ AddSubgroup.zmultiples s)) = ⊤ := by
    have h := congrArg (AddSubgroup.map (QuotientAddGroup.mk' (AddSubgroup.zmultiples s))) gen
    rw [AddMonoidHom.map_closure, AddSubgroup.map_top_of_surjective _
      (QuotientAddGroup.mk'_surjective _), Set.image_insert_eq] at h
    have h4 : (QuotientAddGroup.mk' (AddSubgroup.zmultiples s)) s = 0 :=
      c0.2 (AddSubgroup.mem_zmultiples s)
    rw [h4, AddSubgroup.closure_insert_zero] at h
    rw [coe]; exact h
  have hd : 7 ≤ Nat.card (A ⧸ AddSubgroup.zmultiples s) := by
    have := Fintype.ofFinite (A ⧸ AddSubgroup.zmultiples s)
    rw [Nat.card_eq_fintype_card]
    have := Finset.card_lt_univ_of_notMem n0
    omega
  obtain ⟨C, hC⟩ := PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.1
    (AlspachSix.isHamiltonDecomposableInto six' n0 neg' gen')
  obtain ⟨h1, h2, h3⟩ := PaperLib.SimpleGraph.isHamiltonDecomposition_iff.1 hC
  rw [coe] at h1 h3
  choose p c T hT using fun r =>
    exists_tour_of_sep order (by omega) rfl neg sep' zero' (h1 r)
  have apart : ∀ r r', r ≠ r' → ∀ {v w}, (C r).Adj v w → ¬ (C r').Adj v w :=
    fun r r' hr v w => disjoint_left.1 (h2 hr) v w
  have nr : ∀ r w w', w' ∈ near s (p r) w → (C r).Adj w w' := by
    rintro r _ _ ⟨j, rfl, h⟩
    have e : ∀ i, pt s (p r) i 0 = p r i := fun i => by simp [pt]
    have a : ∀ i, (C r).Adj (cls s (p r i)) (cls s (p r (i + 1))) := fun i => by
      have := ((hT r _ _).1 ((graph_adj (T r) (by omega) (i := i) (y := 0)).2 (Or.inl rfl))).2
      rwa [e, e] at this
    rcases h with rfl | rfl
    · exact a j
    · have := a (j - 1)
      rw [sub_add_cancel] at this
      exact this.symm
  refine isHamiltonDecomposableInto_of_three_bundles T (fun r r' hr => ?_) (fun r r' hr w => ?_)
    (fun v w => ?_) hd
  · rw [disjoint_left]
    exact fun v w a b => apart r r' hr ((hT r v w).1 a).2 ((hT r' v w).1 b).2
  · exact Set.disjoint_left.2 fun w' a b => apart r r' hr (nr r _ _ a) (nr r' _ _ b)
  · simp only [hT, exists_and_left]
    have k : (circulantGraph (L : Set A)).Adj v w → ∃ r, (C r).Adj (cls s v) (cls s w) :=
      fun h => by
        rw [← iSup_adj, h3, circulantGraph_adj]
        rw [circulantGraph_adj] at h
        have h4 := h.2.imp (fun h => (⟨_, h, rfl⟩ : cls s v - cls s w ∈ cls s '' (L : Set A)))
          fun h => (⟨_, h, rfl⟩ : cls s w - cls s v ∈ cls s '' (L : Set A))
        refine ⟨fun h5 => ?_, h4⟩
        rw [h5, sub_self, or_self] at h4
        obtain ⟨u, hu, h4⟩ := h4
        exact zero' u hu h4
    constructor
    · intro h
      rw [circulantGraph_adj] at h
      by_cases h5 : (circulantGraph (L : Set A)).Adj v w
      · exact Or.inl ⟨h5, k h5⟩
      · refine Or.inr ?_
        rw [circulantGraph_adj] at h5 ⊢
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
        tauto
    · simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto

end LiftedTours
