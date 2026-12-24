module

public import KnownResults.Combinatorics.Graph.BicirculantEvenRows
public import KnownResults.Combinatorics.Graph.BicirculantGridFill
public import KnownResults.Combinatorics.Graph.BicirculantHalfStep

/-!
# Bicirculants with at least two spokes at each vertex are Hamiltonian

**`SimpleGraph.isHamiltonian_bicirculant_of_nontrivial`**: a connected bicirculant whose two copies
have the same number of steps, and with at least two spokes at each vertex, has a Hamilton cycle.

The spokes alone join the graph into components, and each of them has a Hamilton cycle. If there are more than one,
a step of each copy joins some of them, in a row or in a grid, in a cycle with two edges inside each copy; all the
other steps are then added one by one. When the only step is half the circle, on both sides, two paths are
joined instead.

The number of steps has to be the same: on four notes, spokes `0` and `2`, no step in the first copy and the steps
`1` and `3` in the second one give a connected graph with no Hamilton cycle.

**Source.** S. Bonvicini, T. Pisanski and A. Žitnik, "On the Hamiltonian bicirculants", preprint,
[arXiv:2510.23420](https://arxiv.org/abs/2510.23420) (v1), and "On the hamiltonicity problem of bicirculants:
a reduction to cyclic Haar graphs", preprint, [arXiv:2604.21607](https://arxiv.org/abs/2604.21607) (v1), which reduce
the question to the cyclic Haar graphs. The cases of this proof are in the modules it imports.
-/

@[expose] public section

namespace SimpleGraph

open scoped Pointwise

variable {n : ℕ} {R S T : Set (ZMod n)} {s : ZMod n}

private theorem diffSpan_neg (S : Set (ZMod n)) : HaarPath.diffSpan (-S) = HaarPath.diffSpan S := by
  have key : ∀ S : Set (ZMod n), HaarPath.diffSpan (-S) ≤ HaarPath.diffSpan S := fun S => by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have := HaarPath.sub_mem_diffSpan (S := S) (Set.mem_neg.1 hy) (Set.mem_neg.1 hx)
    rwa [neg_sub_neg] at this
  refine le_antisymm (key S) ?_
  have := key (-S)
  rwa [neg_neg] at this

/-- In a connected bicirculant the differences of the spokes and the steps generate everything. -/
private theorem diffSpan_sup_eq_top (hs : s ∈ S) (hconn : (bicirculant R S T).Connected) :
    HaarPath.diffSpan S ⊔ AddSubgroup.closure (R ∪ T) = ⊤ := by
  set L := HaarPath.diffSpan S ⊔ AddSubgroup.closure (R ∪ T) with hL
  have hR : ∀ x ∈ R ∪ T, x ∈ L := fun x hx => AddSubgroup.mem_sup_right (AddSubgroup.subset_closure hx)
  have hS : ∀ x ∈ S, x - s ∈ L := fun x hx => AddSubgroup.mem_sup_left (HaarPath.sub_mem_diffSpan hx hs)
  let f : ZMod n ⊕ ZMod n → ZMod n := Sum.elim id fun y => y - s
  have hadj : ∀ u v, (bicirculant R S T).Adj u v → f v - f u ∈ L := by
    rintro (x | x) (y | y) h
    · rcases h.2 with h | h
      · exact hR _ (.inl h)
      · rw [← neg_sub]; exact L.neg_mem (hR _ (.inl h))
    · have := hS _ (show y - x ∈ S from h)
      rwa [sub_right_comm] at this
    · have := L.neg_mem (hS _ (show x - y ∈ S from h))
      rwa [sub_right_comm, neg_sub] at this
    · rw [show f (.inr y) - f (.inr x) = y - x from sub_sub_sub_cancel_right _ _ _]
      rcases h.2 with h | h
      · exact hR _ (.inr h)
      · rw [← neg_sub]; exact L.neg_mem (hR _ (.inr h))
  have hwalk : ∀ u v, (bicirculant R S T).Walk u v → f v - f u ∈ L := by
    intro u v p
    induction p with
    | nil => simp
    | cons h _ ih =>
      have := L.add_mem ih (hadj _ _ h)
      rwa [sub_add_sub_cancel] at this
  refine top_unique fun x _ => ?_
  obtain ⟨p⟩ := hconn.preconnected (.inl 0) (.inl x)
  simpa [f] using hwalk _ _ p

/-- Two steps that are not zero and are their own opposites are equal: both are half the circle. -/
private theorem eq_of_eq_neg [NeZero n] {x y : ZMod n} (hx : x ≠ 0) (hy : y ≠ 0) (hx' : x = -x) (hy' : y = -y) :
    x = y := by
  have h1 := ((ZMod.neg_eq_self_iff x).1 hx'.symm).resolve_left hx
  have h2 := ((ZMod.neg_eq_self_iff y).1 hy'.symm).resolve_left hy
  exact ZMod.val_injective n (by omega)

/-- The case where half the circle is the only step, on both sides, and leaves the component of `0`. -/
private theorem isHamiltonian_of_half_only [NeZero n] {K : AddSubgroup (ZMod n)} {N : ℕ} {w : ℕ → ZMod n ⊕ ZMod n}
    (h : SpokeRing S K s N w) {c : ZMod n} (hR : c ∈ R) (hT : c ∈ T) (hc : c = -c) (hcK : c ∉ K)
    (hall : ∀ x ∈ R ∪ T, x = c) (hgen : K ⊔ AddSubgroup.closure (R ∪ T) = ⊤) : (bicirculant R S T).IsHamiltonian := by
  have h4 := h.four_le
  obtain ⟨E, p, hp, hX, -⟩ := h.arc R T 0 (Nat.zero_le (N - 1)) (by omega)
  have hsupp : ∀ v, v ∈ p.support ↔ v ∈ bicirculantCell K s 0 := fun v => by
    rw [hX, h.mem_cell_iff]
    constructor
    · rintro ⟨i, -, -, hi⟩; exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      have := Nat.mod_lt i (show 0 < N by omega)
      exact ⟨i % N, Nat.zero_le _, by omega, hi ▸ (h.ringAt_eq_iff).2 (Nat.mod_mod _ _)⟩
  refine isHamiltonian_bicirculant_of_half (s := s) hR hT K hcK (fun x => ?_) p hp (fun x => ?_) fun y => ?_
  · have hcl : AddSubgroup.closure (R ∪ T) ≤ AddSubgroup.zmultiples c := (AddSubgroup.closure_le _).2 fun x hx => by
      rw [hall x hx]; exact AddSubgroup.mem_zmultiples c
    have hx : x ∈ K ⊔ AddSubgroup.zmultiples c := (sup_le_sup_left hcl K) (hgen ▸ AddSubgroup.mem_top x)
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hx
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
    have h2 : c + c = 0 := by nth_rewrite 2 [hc]; exact add_neg_cancel c
    rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
    · left
      rwa [mul_comm, mul_smul, two_smul, h2, smul_zero, add_zero]
    · right
      rwa [add_smul, mul_comm, mul_smul, two_smul, h2, smul_zero, zero_add, one_smul, add_sub_cancel_right]
  · rw [hsupp]
    change x - 0 ∈ K ↔ _
    rw [sub_zero]
  · rw [hsupp]
    change y - s - 0 ∈ K ↔ _
    rw [sub_zero]

/-- **A connected bicirculant with at least two spokes at each vertex is Hamiltonian.** The two copies have the
same number of steps. -/
theorem isHamiltonian_bicirculant_of_nontrivial [NeZero n] (hR : ∀ x ∈ R, -x ∈ R) (hT : ∀ x ∈ T, -x ∈ T) (hR0 : 0 ∉ R)
    (hT0 : 0 ∉ T) (hcard : R.ncard = T.ncard) (hS : S.Nontrivial) (hconn : (bicirculant R S T).Connected) :
    (bicirculant R S T).IsHamiltonian := by
  obtain ⟨s, hs, t, ht, hst⟩ := hS
  have hgen := diffSpan_sup_eq_top hs hconn
  obtain ⟨N, w, h⟩ := exists_spokeRing hs ht hst
  obtain ⟨N', w', h'⟩ := exists_spokeRing (S := -S) (Set.neg_mem_neg.2 hs) (Set.neg_mem_neg.2 ht) (neg_injective.ne hst)
  rw [diffSpan_neg] at h'
  set K := HaarPath.diffSpan S with hK
  have hup : ∀ {L : AddSubgroup (ZMod n)}, K ≤ L → HasRichCycle R S T L s → (bicirculant R S T).IsHamiltonian :=
    fun h1 h2 => h2.isHamiltonian (top_unique (hgen ▸ sup_le_sup_right h1 _))
  have hswap : ∀ {L : AddSubgroup (ZMod n)}, HasRichCycle T (-S) R L (-s) → HasRichCycle R S T L s := fun h1 => by
    have := h1.swap
    rwa [neg_neg, neg_neg] at this
  by_cases hall : ∀ x ∈ R ∪ T, x ∈ K
  · -- the spokes connect everything
    have htop : K = ⊤ := by
      rwa [sup_eq_left.2 ((AddSubgroup.closure_le _).2 hall)] at hgen
    have hn : 2 ≤ n := by
      have := NeZero.ne n
      rcases Nat.lt_or_ge 1 n with h1 | h1
      · exact h1
      · obtain rfl : n = 1 := by omega
        exact absurd (Subsingleton.elim s t) hst
    exact isHamiltonian_bicirculant_of_connected hn R T (connected_cyclicHaar_of_closure hs htop)
  push Not at hall
  obtain ⟨c, hc, hcK⟩ := hall
  by_cases hinv : ∀ x ∈ R ∪ T, x = -x
  · -- the only step is half the circle
    have h0 : ∀ x ∈ R ∪ T, x ≠ 0 := by
      rintro x (hx | hx) rfl
      exacts [hR0 hx, hT0 hx]
    have heq : ∀ x ∈ R ∪ T, x = c := fun x hx => eq_of_eq_neg (h0 x hx) (h0 c hc) (hinv x hx) (hinv c hc)
    have hboth : c ∈ R ∧ c ∈ T := by
      rcases hc with hc | hc
      · obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := T) (by
          rw [← hcard]; exact Set.ncard_ne_zero_of_mem hc (Set.toFinite R))
        exact ⟨hc, heq x (.inr hx) ▸ hx⟩
      · obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := R) (by
          rw [hcard]; exact Set.ncard_ne_zero_of_mem hc (Set.toFinite T))
        exact ⟨heq x (.inl hx) ▸ hx, hc⟩
    exact isHamiltonian_of_half_only h hboth.1 hboth.2 (hinv c hc) hcK heq hgen
  · -- each copy has a step that is not its own opposite
    have key : ∀ {P Q : Set (ZMod n)}, (∀ x ∈ P, -x ∈ P) → 0 ∉ Q → P.ncard = Q.ncard → (∃ x ∈ P, x ≠ -x) →
        ∃ x ∈ Q, x ≠ -x := by
      rintro P Q hP hQ0 hPQ ⟨x, hx, hx'⟩
      have h1 : 1 < Q.ncard := by
        rw [← hPQ, Set.one_lt_ncard_iff (Set.toFinite P)]
        exact ⟨x, -x, hx, hP x hx, hx'⟩
      obtain ⟨y, z, hy, hz, hyz⟩ := (Set.one_lt_ncard_iff (Set.toFinite Q)).1 h1
      by_contra! h2
      exact hyz (eq_of_eq_neg (fun h3 => hQ0 (h3 ▸ hy)) (fun h3 => hQ0 (h3 ▸ hz)) (h2 y hy) (h2 z hz))
    push Not at hinv
    obtain ⟨d, hd, hd'⟩ := hinv
    obtain ⟨⟨a, ha, ha2⟩, b, hb, hb2⟩ : (∃ x ∈ R, x ≠ -x) ∧ ∃ x ∈ T, x ≠ -x := by
      rcases hd with hd | hd
      · exact ⟨⟨d, hd, hd'⟩, key hR hT0 hcard ⟨d, hd, hd'⟩⟩
      · exact ⟨key hT hR0 hcard.symm ⟨d, hd, hd'⟩, d, hd, hd'⟩
    by_cases haK : a ∈ K
    · by_cases hbK : b ∈ K
      · rcases hc with hc | hc
        · exact hup le_sup_left (h.hasRichCycle_of_chord hc hcK hb hbK hb2)
        · exact hup le_sup_left (hswap (h'.hasRichCycle_of_chord hc hcK ha haK ha2))
      · exact hup le_sup_left (hswap (h'.hasRichCycle_of_chord hb hbK ha haK ha2))
    · by_cases hbK : b ∈ K
      · exact hup le_sup_left (h.hasRichCycle_of_chord ha haK hb hbK hb2)
      by_cases h1 : b - a ∈ K
      · exact hup le_sup_left (h.hasRichCycle_of_next ha haK ha2 hb (hT b hb) h1)
      by_cases h2 : b + a ∈ K
      · refine hup le_sup_left (h.hasRichCycle_of_next ha haK ha2 (hT b hb) (by rwa [neg_neg]) ?_)
        rw [← neg_add']; exact K.neg_mem h2
      · exact hup (le_sup_left.trans le_sup_left)
          (h.hasRichCycle_of_grid h' ha (hR a ha) hb (hT b hb) haK hbK h1 h2)

end SimpleGraph
