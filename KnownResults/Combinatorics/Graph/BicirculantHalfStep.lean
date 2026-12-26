module

public import KnownResults.Combinatorics.Graph.Bicirculant

/-!
# Bicirculants with the step of half the circle

On an even number of notes, the step of half the circle joins each vertex to one other vertex only. If the
other steps do not connect the graph without it, they leave two copies of one graph, and this step joins each
vertex to its copy. A path that visits everything in one copy is enough: go along it, cross, come back along the
copy, and cross again.

* **`SimpleGraph.isHamiltonian_of_path_of_hom`**: the same for any graph with an injective map to itself that
  sends each vertex to a neighbour, and a path that together with its image visits each vertex once.
* `SimpleGraph.bicirculantShift`: the translations of a bicirculant.
* **`SimpleGraph.isHamiltonian_bicirculant_of_half`**: the case of a bicirculant with a step `h` on both sides,
  and a path in one of the two halves. (That `h` is half the circle is not needed as such: it follows from the
  halves.)

**Source.** S. Bonvicini, T. Pisanski and A. Žitnik, "On the Hamiltonian bicirculants", preprint,
[arXiv:2510.23420](https://arxiv.org/abs/2510.23420) (v1), Lemmas 2.8 and 2.9 (iii), p. 5, where the graph is
described as the product of one half with an edge.
-/

@[expose] public section

namespace SimpleGraph

/-- **A path and its image under a map that sends each vertex to a neighbour close up to a Hamilton cycle**, if
together they visit each vertex once. -/
theorem isHamiltonian_of_path_of_hom {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (σ : G →g G) (hσ : Function.Injective σ) (hadj : ∀ v, G.Adj v (σ v)) {a b : V} (p : G.Walk a b)
    (hp : p.IsPath) (hlen : p.length ≠ 0) (hdisj : ∀ w ∈ p.support, σ w ∉ p.support)
    (hcov : ∀ v, v ∈ p.support ∨ ∃ w ∈ p.support, σ w = v) : G.IsHamiltonian := by
  let q : G.Walk a (σ a) := p.append (.cons (hadj b) (p.map σ).reverse)
  have hsupp : q.support = p.support ++ (p.support.map σ).reverse := by
    simp [q, Walk.support_append]
  have hq : q.IsPath := by
    rw [Walk.isPath_def, hsupp, List.nodup_append]
    refine ⟨hp.support_nodup, List.nodup_reverse.2 (hp.support_nodup.map hσ), ?_⟩
    rintro v hv w hw rfl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hw)
    exact hdisj x hx hv
  have hham : q.IsHamiltonian := hq.isHamiltonian_iff.2 fun v => by
    rw [hsupp, List.mem_append, List.mem_reverse, List.mem_map]
    exact hcov v
  refine hham.isHamiltonian_of_adj (hadj a) ?_
  simp only [q, Walk.length_append, Walk.length_cons, Walk.length_reverse, Walk.length_map]
  omega

variable {n : ℕ}

/-- The translation of a bicirculant by `c`. -/
def bicirculantShift (R S T : Set (ZMod n)) (c : ZMod n) : bicirculant R S T →g bicirculant R S T where
  toFun := Sum.map (· + c) (· + c)
  map_rel' := by
    rintro (x | x) (y | y) h
    · exact ⟨fun e => h.1 (add_right_cancel e), by simpa using h.2⟩
    · change y + c - (x + c) ∈ S
      rwa [add_sub_add_right_eq_sub]
    · change x + c - (y + c) ∈ S
      rwa [add_sub_add_right_eq_sub]
    · exact ⟨fun e => h.1 (add_right_cancel e), by simpa using h.2⟩

theorem bicirculantShift_injective (R S T : Set (ZMod n)) (c : ZMod n) :
    Function.Injective (bicirculantShift R S T c) :=
  Function.Injective.sumMap (add_left_injective c) (add_left_injective c)

/-- **A bicirculant with the step of half the circle, and a path that visits everything in one half, is
Hamiltonian.** The half is given by a subgroup `K` without `h`, and a shift `s` for the second copy. -/
theorem isHamiltonian_bicirculant_of_half [NeZero n] {R S T : Set (ZMod n)} {h s : ZMod n}
    (hR : h ∈ R) (hT : h ∈ T) (K : AddSubgroup (ZMod n)) (hK : h ∉ K)
    (hcov : ∀ x, x ∈ K ∨ x - h ∈ K) {a b : ZMod n ⊕ ZMod n} (p : (bicirculant R S T).Walk a b)
    (hp : p.IsPath) (hinl : ∀ x, .inl x ∈ p.support ↔ x ∈ K)
    (hinr : ∀ y, .inr y ∈ p.support ↔ y - s ∈ K) : (bicirculant R S T).IsHamiltonian := by
  have h0 : h ≠ 0 := fun e => hK (e ▸ K.zero_mem)
  have hout : ∀ x, x ∈ K → x + h ∉ K := fun x hx hxh => hK (by simpa using K.sub_mem hxh hx)
  refine isHamiltonian_of_path_of_hom (bicirculantShift R S T h) (bicirculantShift_injective R S T h)
    ?_ p hp ?_ ?_ ?_
  · rintro (x | x)
    · exact ⟨fun e => h0 (by simpa using e.symm), .inl (by simpa [bicirculantShift] using hR)⟩
    · exact ⟨fun e => h0 (by simpa using e.symm), .inl (by simpa [bicirculantShift] using hT)⟩
  · intro hl
    have h1 := (hinl 0).2 K.zero_mem
    have h3 := (hinr s).2 (by simp)
    cases p with
    | nil =>
      rw [Walk.support_nil, List.mem_singleton] at h1 h3
      exact absurd (h1.trans h3.symm) (by simp)
    | cons _ _ => simp at hl
  · rintro (x | y) hw
    · exact fun hx => hout x ((hinl x).1 hw) ((hinl (x + h)).1 hx)
    · intro hy
      refine hout (y - s) ((hinr y).1 hw) ?_
      have := (hinr (y + h)).1 hy
      rwa [add_sub_right_comm] at this
  · rintro (x | y)
    · refine (hcov x).imp (hinl x).2 fun hx => ⟨.inl (x - h), (hinl _).2 hx, ?_⟩
      simp [bicirculantShift]
    · refine (hcov (y - s)).imp (hinr y).2 fun hy => ⟨.inr (y - h), (hinr _).2 ?_, ?_⟩
      · rwa [sub_right_comm]
      · simp [bicirculantShift]

end SimpleGraph
