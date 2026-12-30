module

public import Mathlib.GroupTheory.Coxeter.Inversion

/-!
# A sum over a finite Coxeter group, one length at a time

`CoxeterSystem.countSum` computes the sum of a weight over the elements of a finite Coxeter group,
where the weight of `s_j w` is `Q j` times that of `w` if `s_j w` is longer. An element `w` is
represented by the vector of the heights of the images of the simple roots by `w⁻¹`: the signs of
its coordinates tell which `s_j w` are longer. The elements of length `k + 1` are listed from those
of length `k`, each one once: `u` comes from `s_j u` for the first `j` that makes `u` shorter.

With `Q j = q`, the sum is that of the `q ^ ℓ(w)`: `CoxeterSystem.sum_eq_of_countSum`. It is
evaluated by the kernel, so that the orders of the groups with a Tits system can be computed.
-/

@[expose] public section

namespace CoxeterSystem

variable {r : ℕ} (A : Fin r → Fin r → ℤ) (Q : Fin r → ℕ)

/-- The vector of `s_j w` from the vector `c` of `w`. -/
def countStep (c : List ℤ) (j : Fin r) : List ℤ :=
  List.ofFn fun i : Fin r => c.getD i 0 - A i j * c.getD j 0

/-- The vectors of the `s_j w` such that `s_j` is the first reflection that makes `s_j w`
shorter. -/
def countNext (c : List ℤ × ℕ) : List (List ℤ × ℕ) :=
  (List.finRange r).filterMap fun j : Fin r =>
    if 0 < c.1.getD j 0 ∧ ∀ i : Fin r, i < j → 0 < (countStep A c.1 j).getD i 0 then
      some (countStep A c.1 j, Q j * c.2) else none

/-- The sum of the weights, layer after layer; the first number bounds the number of layers. -/
def countSum : ℕ → List (List ℤ × ℕ) → ℕ → Option ℕ
  | 0, _, _ => none
  | _ + 1, [], n => some n
  | m + 1, c :: l, n => countSum m ((c :: l).flatMap (countNext A Q)) (n + ((c :: l).map (·.2)).sum)

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (e : Fin r ≃ B)

theorem exists_isLeftDescent_of_ne_one {w : W} (hw : w ≠ 1) :
    ∃ i, cs.length (cs.simple i * w) < cs.length w := by
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hw
  exact ⟨i, hi⟩

/-- **The sum of a weight over a finite Coxeter group.** To each element `w` belongs a vector `v w`,
whose coordinate `j` is positive if `s_j w` is longer than `w`, and `v (s_j w)` is known from `v w`.
The weight `g` of `s_j w` is `Q j` times that of `w` if `s_j w` is longer. -/
theorem sum_eq_of_countSum [Fintype W] {v : W → Fin r → ℤ} (h1 : ∀ i, v 1 i = 1)
    (hv : ∀ w j i, v (cs.simple (e j) * w) i = v w i - A i j * v w j)
    (hl : ∀ w j, 0 < v w j ↔ cs.length w < cs.length (cs.simple (e j) * w))
    {g : W → ℕ} (hg : ∀ w j, cs.length w < cs.length (cs.simple (e j) * w) →
      g (cs.simple (e j) * w) = Q j * g w) {m n : ℕ}
    (h : countSum A Q m [(List.replicate r 1, 1)] 0 = some n) : ∑ w, g w = n * g 1 := by
  classical
  -- the elements of length `k`
  let next : W → List W := fun w => (List.finRange r).filterMap fun j =>
    if 0 < v w j ∧ ∀ i : Fin r, i < j → 0 < v (cs.simple (e j) * w) i then
      some (cs.simple (e j) * w) else none
  let layer : ℕ → List W := fun k => Nat.rec [1] (fun _ l => l.flatMap next) k
  have hlayer (k : ℕ) : layer (k + 1) = (layer k).flatMap next := rfl
  have hnext : ∀ w u, u ∈ next w ↔ ∃ j, (cs.length w < cs.length u ∧
      ∀ i, i < j → cs.length u < cs.length (cs.simple (e i) * u)) ∧ cs.simple (e j) * w = u := by
    intro w u
    simp only [next, List.mem_filterMap, List.mem_finRange, true_and, Option.ite_none_right_eq_some,
      Option.some.injEq, hl]
    refine exists_congr fun j => ⟨?_, ?_⟩ <;> rintro ⟨⟨h1, h2⟩, rfl⟩ <;> exact ⟨⟨h1, h2⟩, rfl⟩
  have hshort : ∀ {w u : W} {j}, cs.length w < cs.length u → cs.simple (e j) * w = u →
      cs.length (cs.simple (e j) * u) < cs.length u := by
    rintro w _ j h rfl
    rwa [cs.simple_mul_simple_cancel_left]
  -- the reflection is determined
  have hfirst : ∀ {u : W} {j k : Fin r}, cs.length (cs.simple (e j) * u) < cs.length u →
      (∀ i, i < k → cs.length u < cs.length (cs.simple (e i) * u)) → k ≤ j := by
    intro u j k h1 h2
    by_contra h
    exact absurd (h2 j (not_le.1 h)) h1.not_gt
  have hmem : ∀ k u, u ∈ layer k ↔ cs.length u = k := by
    intro k
    induction k with
    | zero => intro u; rw [cs.length_eq_zero_iff]; exact List.mem_singleton
    | succ k ih =>
      intro u
      rw [hlayer, List.mem_flatMap]
      constructor
      · rintro ⟨w, hw, hu⟩
        obtain ⟨j, ⟨h1, -⟩, rfl⟩ := (hnext _ _).1 hu
        have := (ih w).1 hw
        have := cs.length_simple_mul w (e j)
        omega
      · intro hu
        have hex : ∃ j : Fin r, cs.length (cs.simple (e j) * u) < cs.length u := by
          obtain ⟨i, hi⟩ := cs.exists_isLeftDescent_of_ne_one (w := u) (by
            rintro rfl; rw [cs.length_one] at hu; omega)
          exact ⟨e.symm i, by rwa [e.apply_symm_apply]⟩
        have h1 := Fin.find_spec hex
        set j := Fin.find _ hex
        have := cs.length_simple_mul u (e j)
        refine ⟨cs.simple (e j) * u, (ih _).2 (by omega), (hnext _ _).2
          ⟨j, ⟨h1, fun i hi => ?_⟩, cs.simple_mul_simple_cancel_left _⟩⟩
        have h2 := Fin.find_min hex hi
        have := cs.length_simple_mul u (e i)
        omega
  have hnodup : ∀ k, (layer k).Nodup := by
    intro k
    induction k with
    | zero => exact List.nodup_singleton _
    | succ k ih =>
      rw [hlayer, List.nodup_flatMap]
      refine ⟨fun w _ => ?_, ih.imp ?_⟩
      · refine (List.nodup_finRange r).filterMap ?_
        intro i j u hi hj
        simp only [Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at hi hj
        obtain ⟨⟨hi1, hi2⟩, hi3⟩ := hi
        obtain ⟨⟨hj1, hj2⟩, hj3⟩ := hj
        rw [hl, hi3] at hi1
        rw [hl, hj3] at hj1
        simp only [hl, hi3] at hi2
        simp only [hl, hj3] at hj2
        exact le_antisymm (hfirst (hshort hj1 hj3) hi2) (hfirst (hshort hi1 hi3) hj2)
      · intro w w' hne u hu hu'
        obtain ⟨j, ⟨h1, h2⟩, h3⟩ := (hnext _ _).1 hu
        obtain ⟨j', ⟨h1', h2'⟩, h3'⟩ := (hnext _ _).1 hu'
        obtain rfl : j = j' := le_antisymm (hfirst (hshort h1' h3') h2) (hfirst (hshort h1 h3) h2')
        exact hne (mul_left_cancel (h3.trans h3'.symm))
  -- the vectors of a layer
  let code : W → List ℤ × ℕ → Prop := fun w c => c.1 = List.ofFn (v w) ∧ g w = c.2 * g 1
  have hget : ∀ w (i : Fin r), (List.ofFn (v w)).getD i 0 = v w i := fun w i => by simp
  have hstep : ∀ w j, countStep A (List.ofFn (v w)) j = List.ofFn (v (cs.simple (e j) * w)) := by
    intro w j
    refine congrArg List.ofFn (funext fun i => ?_)
    rw [hget, hget, hv]
  have hcode : ∀ {l : List W} {l' : List (List ℤ × ℕ)}, List.Forall₂ code l l' →
      List.Forall₂ code (l.flatMap next) (l'.flatMap (countNext A Q)) := by
    intro l l' h
    refine List.rel_flatMap h ?_
    rintro w ⟨c, a⟩ ⟨rfl, ha⟩
    refine List.rel_filterMap (R := Eq) ?_ (List.forall₂_refl _)
    rintro j _ rfl
    dsimp only
    simp only [hget, hstep]
    split_ifs with h
    · refine .some ⟨rfl, ?_⟩
      rw [hg _ _ ((hl _ _).1 h.1), ha, mul_assoc]
    · exact .none
  have hsum : ∀ {l : List W} {l' : List (List ℤ × ℕ)}, List.Forall₂ code l l' →
      (l.map g).sum = (l'.map (·.2)).sum * g 1 := by
    intro l l' h
    induction h with
    | nil => simp
    | cons h _ ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih,
        h.2, add_mul]
  -- the sum over the elements of length less than `k`
  have key : ∀ m k l n₀, List.Forall₂ code (layer k) l → countSum A Q m l n₀ = some n →
      ∑ w with cs.length w < k, g w = n₀ * g 1 → ∑ w, g w = n * g 1 := by
    intro m
    induction m with
    | zero => intro k l n₀ _ h; simp [countSum] at h
    | succ m ih =>
      intro k l n₀ hl' h hs
      have hk : ∑ w with cs.length w = k, g w = (l.map (·.2)).sum * g 1 := by
        rw [← hsum hl', ← List.sum_toFinset _ (hnodup k)]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext u
        simp [hmem]
      cases l with
      | nil =>
        rw [countSum, Option.some.injEq] at h
        subst h
        rw [← hs]
        have h0 : layer k = [] := List.forall₂_nil_right_iff.1 hl'
        have hge : ∀ i, layer (k + i) = [] := by
          intro i
          induction i with
          | zero => exact h0
          | succ i ih => rw [← add_assoc, hlayer, ih]; rfl
        refine (Finset.sum_congr (Finset.filter_true_of_mem fun w _ => ?_) fun _ _ => rfl).symm
        by_contra hw
        have h1 := (hmem (k + (cs.length w - k)) w).2 (by omega)
        rw [hge] at h1
        exact List.not_mem_nil h1
      | cons c l =>
        rw [countSum] at h
        refine ih (k + 1) _ _ (hcode hl') h ?_
        rw [add_mul, ← hs, ← hk, ← Finset.sum_union]
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          omega
        · refine Finset.disjoint_filter.2 fun u _ h1 h2 => ?_
          omega
  refine key m 0 _ 0 (.cons ⟨?_, (one_mul _).symm⟩ .nil) h (by simp)
  rw [show v 1 = fun _ => 1 from funext h1, List.ofFn_const]

end CoxeterSystem

/-- The sum of the `3 ^ ℓ(w)` over the symmetric group of degree 3, `(1 + 3) (1 + 3 + 9)`. -/
example : CoxeterSystem.countSum (r := 2) (fun i j => if i = j then 2 else -1) (fun _ => 3) 9
  [([1, 1], 1)] 0 = some 52 := by decide +kernel
