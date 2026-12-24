module

public import MusicConjectures.Paths.LiftedWhole

/-!
# Three whole tours kept by one translation

Three steps `u 0`, `u 1`, `u 2` of a finite commutative group, all in the same class modulo an
element `g`, and this class generates the others. The classes are then a ring of `d` places, and
each gap of the ring is crossed three times. Give the three steps of each gap to three tours, one to
each: every tour goes once round the ring and comes back `c i` times `g` higher. If the three
numbers `c i` are prime to the order of `g`, the tours are three Hamilton cycles.

* **`LiftedTours.isHamiltonDecomposableInto_of_three_tours`**: `g` has index `d ≥ 3`. `π j i` is the
  step that the tour `i` takes in the gap `j`. `g` does not need to be a step.
* `isHamiltonDecomposableInto_of_three_steps`: the same for steps `s`, `r`, `t`.

The preprint of Q. Peng and P. Wu (December 2026, zenodo.25071137), unconfirmed, claims these cases.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers

universe v

variable {A : Type v} [AddCommGroup A] {g : A}

/-- **Three whole tours kept by one translation.** -/
theorem isHamiltonDecomposableInto_of_three_tours [Finite A] {u : Fin 3 → A} {d : ℕ}
    (hd : (AddSubgroup.zmultiples g).index = d) (d3 : 3 ≤ d)
    (gen : AddSubgroup.closure {g, u 0} = ⊤) (same : ∀ i, u i - u 0 ∈ AddSubgroup.zmultiples g)
    (inj : Function.Injective u) (opp : ∀ i k, u i + u k ≠ 0) (π : ℕ → Equiv.Perm (Fin 3))
    {c : Fin 3 → ℤ} (hc : ∀ i, ∑ j ∈ Finset.range d, u (π j i) = c i • g)
    (co : ∀ i, Int.gcd (c i) (addOrderOf g) = 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (Set.range u)) 3 := by
  classical
  have c0 : ∀ {x : A}, cls g x = 0 ↔ x ∈ AddSubgroup.zmultiples g := fun {x} =>
    QuotientAddGroup.eq_zero_iff x
  obtain ⟨E, hE⟩ : ∃ E, cls g (u 0) = E := ⟨_, rfl⟩
  have cu : ∀ i, cls g (u i) = E := fun i => by
    obtain ⟨z, hz⟩ := same i
    rw [← hE]
    exact (cls_eq.2 ⟨z, by simp only at hz; rw [hz]; abel⟩).symm
  have top : AddSubgroup.zmultiples E = ⊤ := by
    have h3 := congrArg (AddSubgroup.map (QuotientAddGroup.mk' (AddSubgroup.zmultiples g))) gen
    rw [AddMonoidHom.map_closure, AddSubgroup.map_top_of_surjective _
      (QuotientAddGroup.mk'_surjective _), Set.image_pair] at h3
    have h4 : (QuotientAddGroup.mk' (AddSubgroup.zmultiples g)) g = 0 :=
      (QuotientAddGroup.eq_zero_iff g).2 (AddSubgroup.mem_zmultiples g)
    rw [h4, AddSubgroup.closure_insert_zero, ← AddSubgroup.zmultiples_eq_closure] at h3
    rw [← hE]; exact h3
  have ord : addOrderOf E = d := by
    rw [← Nat.card_zmultiples, top, AddSubgroup.card_top, ← hd]; rfl
  have small' : ∀ n < d, ∀ n' < d, n • E = n' • E → n = n' := fun n h n' h' e =>
    (nsmul_eq_nsmul_iff_modEq.1 e).eq_of_lt_of_lt (by omega) (by omega)
  have surj : ∀ X : A ⧸ AddSubgroup.zmultiples g, ∃ n < d, X = n • E := by
    intro X
    have hX : X ∈ AddSubgroup.zmultiples E := by rw [top]; trivial
    obtain ⟨n, hn, h⟩ := (mem_zmultiples_iff_mem_range_addOrderOf (x := E)).1 hX |> fun h => by
      simpa [ord] using h
    exact ⟨n, hn, h.symm⟩
  choose col hcol using surj
  have colE : ∀ n < d, col (n • E) = n := fun n hn =>
    (small' _ hn _ (hcol (n • E)).1 (hcol (n • E)).2).symm
  let σ : Fin 3 → A ⧸ AddSubgroup.zmultiples g → A := fun i X => u (π (col X) i)
  let P : Fin 3 → ℕ → A := fun i n => ∑ j ∈ Finset.range n, u (π j i)
  have cP : ∀ i n, cls g (P i n) = n • E := by
    intro i n
    induction n with
    | zero => simp only [P, Finset.range_zero, Finset.sum_empty, zero_smul]; rfl
    | succ n ih =>
      have : P i (n + 1) = P i n + u (π n i) := Finset.sum_range_succ _ _
      rw [this, succ_nsmul, ← ih, ← cu (π n i)]; rfl
  have tour : ∀ i, ∃ p, Tour g (addOrderOf g) d p (c i) ∧
      ∀ x w, (graph g p).Adj x w ↔ w = x + σ i (cls g x) ∨ x = w + σ i (cls g w) := fun i =>
    exists_tour_of_steps (P := P i) d3 (Finset.sum_range_zero _)
      (fun n hn => by
        simp only [σ, cP, colE n hn]
        exact Finset.sum_range_succ _ _) (hc i)
      (fun x => by
        obtain ⟨h1, h2⟩ := hcol (cls g x)
        exact ⟨_, h1, by rw [cP]; exact h2⟩)
      fun n hn n' hn' h => small' n hn n' hn' (by simpa only [cP] using h)
  choose p T G using tour
  have D : ∀ i k, i ≠ k → Disjoint (graph g (p i)) (graph g (p k)) := by
    intro i k hik
    rw [disjoint_left]
    intro x w h h'
    rw [G] at h h'
    have once : ∀ x, x + σ i (cls g x) ≠ x + σ k (cls g x) := fun x h =>
      hik ((π _).injective (inj (add_left_cancel h)))
    have back : ∀ i k x w, w = x + σ i (cls g x) → x ≠ w + σ k (cls g w) := fun i k x w h h' =>
      opp _ _ (by rwa [h, add_assoc, left_eq_add] at h')
    rcases h with h | h <;> rcases h' with h' | h'
    exacts [once x (h.symm.trans h'), back _ _ _ _ h h', back _ _ _ _ h' h,
      once w (h.symm.trans h')]
  have u0 : ∀ i, u i ≠ 0 := fun i h => opp i i (by rw [h, add_zero])
  refine isHamiltonDecomposableInto_three (encard_graph (T 0) d3) (encard_graph (T 1) d3)
    (encard_graph (T 2) d3) (D 0 1 (by decide)) (D 0 2 (by decide)) (D 1 2 (by decide))
    (fun x w => ?_) (connected_graph (T 0) d3 (co 0)) (connected_graph (T 1) d3 (co 1))
    (connected_graph (T 2) d3 (co 2))
  have adj : (circulantGraph (Set.range u)).Adj x w ↔ ∃ i, w = x + u i ∨ x = w + u i := by
    rw [circulantGraph_adj]
    constructor
    · rintro ⟨-, ⟨i, h⟩ | ⟨i, h⟩⟩
      exacts [⟨i, Or.inr (by rw [h]; abel)⟩, ⟨i, Or.inl (by rw [h]; abel)⟩]
    · rintro ⟨i, rfl | rfl⟩
      exacts [⟨fun h => u0 i (by rwa [left_eq_add] at h), Or.inr ⟨i, by abel⟩⟩,
        ⟨fun h => u0 i (by rwa [add_eq_left] at h), Or.inl ⟨i, by abel⟩⟩]
  have all : (∃ i, (graph g (p i)).Adj x w) ↔ ∃ i, w = x + u i ∨ x = w + u i := by
    simp only [G]
    constructor
    · rintro ⟨i, h | h⟩
      exacts [⟨_, Or.inl h⟩, ⟨_, Or.inr h⟩]
    · rintro ⟨i, h | h⟩
      · exact ⟨(π (col (cls g x))).symm i, Or.inl (by simpa only [σ, Equiv.apply_symm_apply])⟩
      · exact ⟨(π (col (cls g w))).symm i, Or.inr (by simpa only [σ, Equiv.apply_symm_apply])⟩
  rw [adj, ← all, Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_one]
  rfl

/-- **Three whole tours**, for steps `s`, `r`, `t`. -/
theorem isHamiltonDecomposableInto_of_three_steps [Finite A] {s r t : A} {d : ℕ}
    (hd : (AddSubgroup.zmultiples g).index = d) (d3 : 3 ≤ d)
    (gen : AddSubgroup.closure {g, s} = ⊤) (hr : r - s ∈ AddSubgroup.zmultiples g)
    (ht : t - s ∈ AddSubgroup.zmultiples g) (s2 : s + s ≠ 0) (r2 : r + r ≠ 0) (t2 : t + t ≠ 0)
    (sr : s ≠ r) (st : s ≠ t) (rt : r ≠ t) (sr' : s + r ≠ 0) (st' : s + t ≠ 0) (rt' : r + t ≠ 0)
    (π : ℕ → Equiv.Perm (Fin 3)) {c : Fin 3 → ℤ}
    (hc : ∀ i, ∑ j ∈ Finset.range d, ![s, r, t] (π j i) = c i • g)
    (co : ∀ i, Int.gcd (c i) (addOrderOf g) = 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have e : ({s, r, t} : Set A) = Set.range ![s, r, t] := by
    ext x
    simp [eq_comm]
    tauto
  rw [e]
  refine isHamiltonDecomposableInto_of_three_tours hd d3 gen (fun i => ?_) (fun i k h => ?_)
    (fun i k => ?_) π hc co
  · fin_cases i
    exacts [by simp, hr, ht]
  · fin_cases i <;> fin_cases k <;> first | rfl | (simp at h; tauto)
  · fin_cases i <;> fin_cases k
    exacts [s2, sr', st', by rwa [add_comm] at sr', r2, rt', by rwa [add_comm] at st',
      by rwa [add_comm] at rt', t2]

end LiftedTours
