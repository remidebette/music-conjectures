module

public import MusicConjectures.Paths.BackbiteCrossing
public import MusicConjectures.Paths.BackbiteFewestRungs

/-!
# A run of a closed row grows

Let a closed Hamiltonian path (`IsHamPath G l` and `EndsJoined G l`) contain a contiguous piece
`u :: S` and let `t` be a neighbour of `u` not in `u :: S`. Then opening the closed path once and
making at most one backbite links it to a Hamiltonian path containing `t :: u :: S` as a contiguous
piece (`exists_linked_extend_run`).

Specialized to a rail-and-rung graph `Rails d N h G D f` (`Rails.exists_linked_extend_run`): if a
closed row contains `k` consecutive rails of one line (`k ≤ N - 2`), then it is linked to a row
containing those `k` rails together with one more rail at either chosen end of the run.

The lemma and its four-line proof are from `notes/problems/arxiv-2610.05068.md` ("A run of a closed
row grows"); the question is A. Kazazi's, arXiv:2610.05068.
-/

@[expose] public section

namespace Backbite

open List SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **Extending a contiguous piece of a closed row**: if a closed Hamiltonian path contains
`u :: S` and `t ∉ u :: S` is adjacent to `u`, then opening it once and making at most one backbite
links it to a Hamiltonian path containing `t :: u :: S`. -/
theorem exists_linked_extend_run {l : List V} (hl : IsHamPath G l) (hclosed : EndsJoined G l)
    {u t : V} {S : List V} (hsub : u :: S <:+: l) (ht : t ∉ u :: S) (hadj : G.Adj u t) :
    ∃ l', Linked G l l' ∧ IsHamPath G l' ∧ t :: u :: S <:+: l' := by
  obtain ⟨P, Q, rfl⟩ := hsub
  obtain ⟨x, y, hx, hy, hxy⟩ := hclosed
  -- Rotate so `u :: S` sits at the front: `l₁ = u :: S ++ (Q ++ P)`.
  have hrot : Linked G (P ++ (u :: S) ++ Q) ((u :: S) ++ (Q ++ P)) := by
    have h := linked_rot (U := P) (W := (u :: S) ++ Q)
      (by simpa [append_assoc] using hl) (by simpa [append_assoc] using hx)
      (by simpa [append_assoc] using hy) hxy
    simpa [append_assoc] using h
  set l₁ : List V := (u :: S) ++ (Q ++ P)
  have hl₁ : IsHamPath G l₁ := hrot.isHamPath hl
  have ht_mem : t ∈ Q ++ P := by
    have hmem := hl₁.2.1 t
    rw [mem_append] at hmem
    exact hmem.resolve_left ht
  obtain ⟨A, B, hW⟩ := append_of_mem ht_mem
  have hl₁_eq : l₁ = (u :: S) ++ A ++ t :: B := by
    simp only [l₁, hW, append_assoc]
  -- Case 1: `t` is the last vertex of `l₁`, so the closing edge is `t – u`.
  by_cases hB : B = []
  · subst hB
    have hlast : ((u :: S ++ A) ++ [t]).getLast? = some t := by
      rw [List.getLast?_append_of_ne_nil _ (cons_ne_nil _ _)]; rfl
    have hhead : ((u :: S ++ A) ++ [t]).head? = some u := by simp
    have hl₁' : IsHamPath G ((u :: S ++ A) ++ [t]) := by simpa [hl₁_eq] using hl₁
    have hrot₂ : Linked G ((u :: S ++ A) ++ [t]) ([t] ++ (u :: S ++ A)) :=
      linked_rot hl₁' hhead hlast hadj
    have hlink : Linked G (P ++ (u :: S) ++ Q) (t :: u :: (S ++ A)) := by
      refine hrot.trans ?_
      rw [hl₁_eq]
      simpa using hrot₂
    exact ⟨t :: u :: (S ++ A), hlink, hlink.isHamPath hl, ⟨[], A, by simp⟩⟩
  -- Case 2: `S = []` and `A = []`, so `l₁ = u :: t :: B`; reverse it to get `t :: u`.
  by_cases hlen : ((u :: S) ++ A).length = 1
  · have hS0 : S = [] := by
      simp only [length_append, length_cons] at hlen; exact eq_nil_of_length_eq_zero (by omega)
    have hA0 : A = [] := by
      simp only [length_append, length_cons] at hlen; exact eq_nil_of_length_eq_zero (by omega)
    subst hS0 hA0
    have hl₁_rev : Linked G l₁ l₁.reverse := Linked.reverse l₁
    have hlink : Linked G (P ++ [u] ++ Q) l₁.reverse := hrot.trans hl₁_rev
    refine ⟨l₁.reverse, hlink, hlink.isHamPath hl, ?_⟩
    rw [hl₁_eq]
    exact ⟨B.reverse, [], by simp⟩
  -- Case 3: `j = ((u :: S) ++ A).length ≥ 2`; backbite at `j`, then reverse.
  · set j : ℕ := ((u :: S) ++ A).length
    have hj2 : 2 ≤ j := by
      have hpos : 1 ≤ j := by simp [j]; omega
      omega
    have hjlt : j < l₁.length := by rw [hl₁_eq]; simp [j]; omega
    have h0_eq : l₁[0]'(by omega) = u := by simp [l₁]
    have hj_eq : l₁[j]'hjlt = t := by
      rw [show l₁[j]'hjlt = ((u :: S ++ A) ++ t :: B)[j]'(by rw [← hl₁_eq]; exact hjlt) by
        congr 1]
      rw [getElem_append_right (by simp [j])]
      simp [j, show S.length + 1 + A.length - (S.length + A.length + 1) = 0 by omega]
    have htake : l₁.take j = (u :: S) ++ A := by
      rw [hl₁_eq]
      exact take_left' rfl
    have hdrop : l₁.drop j = t :: B := by
      rw [hl₁_eq]
      exact drop_left' rfl
    set l₂ : List V := (l₁.take j).reverse ++ l₁.drop j
    have hbb : BackbiteAt G l₁ l₂ := ⟨j, hj2, hjlt, by rwa [h0_eq, hj_eq], rfl⟩
    have hlink : Linked G (P ++ (u :: S) ++ Q) l₂.reverse :=
      hrot.trans ((Relation.ReflTransGen.single (.inl hbb)).trans (Linked.reverse l₂))
    refine ⟨l₂.reverse, hlink, hlink.isHamPath hl, ?_⟩
    refine ⟨B.reverse, A, ?_⟩
    simp only [l₂, htake, hdrop, reverse_append, reverse_reverse, reverse_cons, append_assoc,
      cons_append, nil_append]

/-- **A run of a closed row grows** (`Rails` version): if a closed Hamiltonian path on `d` rail
cycles of length `N` contains `k` consecutive rails (`k ≤ N - 2`) of line `i` starting at `a` with
direction `e ∈ {1, -1}`, then it is linked to a Hamiltonian path containing those `k` rails and
one more rail at the front end `a` (going to `a - e`). -/
theorem Rails.exists_linked_extend_run {d N : ℕ} {h : ℤ} {D : SimpleGraph V} {f : ℤ → ℤ → V}
    (R : Rails d N h G D f) {l : List V} (hl : IsHamPath G l) (hclosed : EndsJoined G l)
    {i a e : ℤ} (he : e = 1 ∨ e = -1) {k : ℕ} (hk : k ≤ N - 2)
    (hsub : ((range (k + 1)).map fun j : ℕ => f i (a + e * j)) <:+: l) :
    ∃ l', Linked G l l' ∧ IsHamPath G l' ∧
      ((range (k + 2)).map fun j : ℕ => f i ((a - e) + e * j)) <:+: l' := by
  have hS_eq : ((range (k + 1)).map fun j : ℕ => f i (a + e * j)) =
      f i a :: (range k).map fun j : ℕ => f i (a + e * (j + 1)) := by
    rw [range_succ_eq_map, map_cons, List.map_map]
    simp only [Nat.cast_zero, mul_zero, add_zero, Function.comp_def, Nat.cast_succ]
  have hnext_eq : ((range (k + 2)).map fun j : ℕ => f i ((a - e) + e * j)) =
      f i (a - e) :: f i a :: (range k).map fun j : ℕ => f i (a + e * (j + 1)) := by
    rw [range_succ_eq_map, map_cons, List.map_map]
    have hrest : ((range (k + 1)).map fun x : ℕ => f i (a - e + e * (↑(x + 1)))) =
        (range (k + 1)).map fun x : ℕ => f i (a + e * ↑x) := by
      congr 1; funext x; congr 1; push_cast; ring
    simp only [Nat.cast_zero, mul_zero, add_zero, Function.comp_def]
    rw [hrest, hS_eq]
  have hnot_mem : f i (a - e) ∉ f i a :: (range k).map fun j : ℕ => f i (a + e * (j + 1)) := by
    rw [← hS_eq, mem_map]
    rintro ⟨j, hj, heq⟩
    rw [mem_range] at hj
    have hdvd : (N : ℤ) ∣ (a + e * j) - (a - e) := R.eq.mp heq
    have hval : (a + e * j) - (a - e) = e * ((j : ℤ) + 1) := by ring
    rw [hval] at hdvd
    have hpos : (1 : ℤ) ≤ (j : ℤ) + 1 := by omega
    have hlt : (j : ℤ) + 1 < N := by
      have hN := R.three
      omega
    rcases he with rfl | rfl
    · simp only [one_mul] at hdvd
      exact absurd (Int.le_of_dvd (by omega) hdvd) (by omega)
    · rw [show (-1 : ℤ) * ((j : ℤ) + 1) = -((j : ℤ) + 1) by ring, dvd_neg] at hdvd
      exact absurd (Int.le_of_dvd (by omega) hdvd) (by omega)
  have hadj : G.Adj (f i a) (f i (a - e)) := by
    apply R.sub
    rw [R.rail]
    rcases he with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (by ring_nf)
  rw [hS_eq] at hsub
  rw [hnext_eq]
  exact Backbite.exists_linked_extend_run hl hclosed hsub hnot_mem hadj

/-- **Extending at the far end** of a run of `k ≤ N - 2` consecutive rails (`a + e * (k + 1)`). -/
theorem Rails.exists_linked_extend_run_right {d N : ℕ} {h : ℤ} {D : SimpleGraph V} {f : ℤ → ℤ → V}
    (R : Rails d N h G D f) {l : List V} (hl : IsHamPath G l) (hclosed : EndsJoined G l)
    {i a e : ℤ} (he : e = 1 ∨ e = -1) {k : ℕ} (hk : k ≤ N - 2)
    (hsub : ((range (k + 1)).map fun j : ℕ => f i (a + e * j)) <:+: l) :
    ∃ l', Linked G l l' ∧ IsHamPath G l' ∧
      ((range (k + 2)).map fun j : ℕ => f i (a + e * j)) <:+: l' := by
  have hrev_sub : (((range (k + 1)).map fun j : ℕ => f i (a + e * j)).reverse) <:+: l.reverse := by
    obtain ⟨P, Q, rfl⟩ := hsub
    exact ⟨Q.reverse, P.reverse, by simp [append_assoc]⟩
  have hrev_eq : ((range (k + 1)).map fun j : ℕ => f i (a + e * j)).reverse =
      (range (k + 1)).map fun j : ℕ => f i ((a + e * k) + (-e) * j) := by
    rw [← map_reverse]
    have hr : (range (k + 1)).reverse = (range (k + 1)).map (fun j => k - j) := by
      apply List.ext_getElem
      · simp
      · intro n hn1 hn2; simp at hn1 ⊢
    rw [hr, List.map_map]
    refine map_congr_left fun j hj => ?_
    rw [mem_range] at hj
    simp only [Function.comp_def]
    congr 1
    have hcast : ((k - j : ℕ) : ℤ) = (k : ℤ) - (j : ℤ) := Int.ofNat_sub (by omega)
    rw [hcast]; ring
  rw [hrev_eq] at hrev_sub
  have hclosed_rev : EndsJoined G l.reverse := by
    obtain ⟨x, y, hx, hy, hxy⟩ := hclosed
    exact ⟨y, x, by simpa [head?_reverse] using hy, by simpa [getLast?_reverse] using hx, hxy.symm⟩
  obtain ⟨l', hlink, hham, hsub'⟩ :=
    R.exists_linked_extend_run hl.reverse hclosed_rev (by rcases he with rfl | rfl <;> simp) hk hrev_sub
  refine ⟨l'.reverse, (Linked.reverse l).trans (hlink.trans (Linked.reverse l')), hham.reverse, ?_⟩
  have hrev_sub' : (((range (k + 2)).map fun j : ℕ => f i (((a + e * k) - (-e)) + (-e) * j)).reverse)
      <:+: l'.reverse := by
    obtain ⟨P, Q, hPQ⟩ := hsub'
    exact ⟨Q.reverse, P.reverse, by rw [← hPQ]; simp [append_assoc]⟩
  have hrev_eq' : ((range (k + 2)).map fun j : ℕ => f i (((a + e * k) - (-e)) + (-e) * j)).reverse =
      (range (k + 2)).map fun j : ℕ => f i (a + e * j) := by
    rw [← map_reverse]
    have hr : (range (k + 2)).reverse = (range (k + 2)).map (fun j => k + 1 - j) := by
      apply List.ext_getElem
      · simp
      · intro n hn1 hn2; simp at hn1 ⊢
    rw [hr, List.map_map]
    refine map_congr_left fun j hj => ?_
    rw [mem_range] at hj
    simp only [Function.comp_def]
    congr 1
    have hcast : ((k + 1 - j : ℕ) : ℤ) = (k : ℤ) + 1 - (j : ℤ) := by
      rw [Int.ofNat_sub (by omega)]; push_cast; ring
    rw [hcast]; ring
  rwa [hrev_eq'] at hrev_sub'

end Backbite
