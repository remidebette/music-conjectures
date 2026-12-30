module

public import MusicConjectures.Paths.CrossedPairs

/-!
# Eight neighbours: two pairs of steps, none in the subgroup of the other pair

`S` is a set of eight elements that generates a finite commutative group, with the opposite of each
element. Four of them, `a`, `b`, `c`, `d`, give the others by taking opposites. The steps `a` and
`b` generate a subgroup `H`, and `c` and `d` a subgroup `K`. Here `a` and `b` are not in `K`, and
`c` and `d` are not in `H`. So neither of these pairs generates the group.

**`EightSteps.isHamiltonDecomposableInto_of_crossed_large`**: if each of the four steps makes at
most `t` tours, and the group has more than `36 t² (t + 1)` elements, the graph splits into four
Hamilton cycles.

**`EightSteps.isHamiltonDecomposableInto_of_crossed`**: the same with the room that is used. Let `h`
and `k` be the numbers of classes of `H` and of `K`, with `h ≤ k`, and let `N` be three times the
larger number of tours of `a` and `b`, three times the larger number of tours of `c` and `d`, and
`6 k`. Then `H` and `K` have more than `3 N` elements in common, and `K` has more than
`3 (m + 1) N`, where `m` is the order of `a`, or of `b`, modulo `K`.

The steps 10, 12, 15 and 45 are such a set on every multiple of 180 from 70 560 notes on, with 10
and 12 as one pair: no two of these steps generate the group.

This is part of the case of eight neighbours of a question of B. Alspach (Research problem 59,
*Discrete Math.* 50 (1984) p. 115, doi:10.1016/0012-365X(84)90041-4); `EightNeighbours.lean` says
what else is claimed. The method is that of `CrossedPairs.lean`.
-/

@[expose] public section

namespace EightSteps

open SimpleGraph PaperLib.SimpleGraph ColourSwitch HostLayers

variable {A : Type*} [AddCommGroup A] [Finite A]

omit [Finite A] in
/-- The two pairs generate the group together. -/
theorem sup_eq_top [DecidableEq A] {S : Finset A} (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {a b c d : A} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hd : d ∈ S) (ab : Steps a b) (cd : Steps c d) (ac : Steps a c) (ad : Steps a d)
    (bc : Steps b c) (bd : Steps b d) :
    AddSubgroup.closure {a, b} ⊔ AddSubgroup.closure {c, d} = ⊤ := by
  rw [eq_top_iff, ← gen, AddSubgroup.closure_le]
  intro x hx
  have m := (EdgeColours.mem_iff_of_eight eight neg ha hb hc hd ab cd ac ad bc bd x).1 hx
  have h1 : ∀ u ∈ ({a, b} : Set A), u ∈ AddSubgroup.closure {a, b} ⊔ AddSubgroup.closure {c, d} :=
    fun u hu => AddSubgroup.mem_sup_left (AddSubgroup.subset_closure hu)
  have h2 : ∀ u ∈ ({c, d} : Set A), u ∈ AddSubgroup.closure {a, b} ⊔ AddSubgroup.closure {c, d} :=
    fun u hu => AddSubgroup.mem_sup_right (AddSubgroup.subset_closure hu)
  have k1 := h1 a (by simp)
  have k2 := h1 b (by simp)
  have k3 := h2 c (by simp)
  have k4 := h2 d (by simp)
  have n : ∀ {u}, u ∈ AddSubgroup.closure {a, b} ⊔ AddSubgroup.closure {c, d} →
      -u ∈ AddSubgroup.closure {a, b} ⊔ AddSubgroup.closure {c, d} := fun h => neg_mem h
  rcases m with (rfl | rfl | rfl | rfl) | (h | h | h | h)
  all_goals first
    | assumption
    | (rw [SetLike.mem_coe, ← neg_neg x, h]; exact n (by assumption))

/-- **Eight neighbours, two crossed pairs, and room.** -/
theorem isHamiltonDecomposableInto_of_crossed [DecidableEq A] {S : Finset A} (eight : S.card = 8)
    (neg : ∀ x ∈ S, -x ∈ S) (gen : AddSubgroup.closure (S : Set A) = ⊤) {a b c d : A} (ha : a ∈ S)
    (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (ab : Steps a b) (cd : Steps c d) (ac : Steps a c)
    (ad : Steps a d) (bc : Steps b c) (bd : Steps b d) {H K : AddSubgroup A}
    (hH : H = AddSubgroup.closure {a, b}) (hK : K = AddSubgroup.closure {c, d}) (aK : a ∉ K)
    (bK : b ∉ K) (cH : c ∉ H) (dH : d ∉ H) (le : H.index ≤ K.index) {N : ℕ}
    (hN : 3 * (max (AddSubgroup.zmultiples a).index (AddSubgroup.zmultiples b).index +
      max (AddSubgroup.zmultiples c).index (AddSubgroup.zmultiples d).index) + 6 * K.index ≤ N)
    (room : 3 * N < Nat.card (H ⊓ K : AddSubgroup A))
    (room' : ∀ u, u = a ∨ u = b → 3 * (addOrderOf (u : A ⧸ K) + 1) * N < Nat.card K) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  rw [EdgeColours.circulantGraph_eq eight neg ha hb hc hd ab cd ac ad bc bd]
  exact HostLayers.isHamiltonDecomposableInto_of_crossed ab cd ac ad bc bd hH hK
    (hH ▸ hK ▸ sup_eq_top eight neg gen ha hb hc hd ab cd ac ad bc bd) aK bK cH dH le hN room room'

/-- **Large groups for the numbers of tours.** Each of the four steps makes at most `t` tours, and
the group has more than `36 t² (t + 1)` elements. -/
theorem isHamiltonDecomposableInto_of_crossed_large [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) (gen : AddSubgroup.closure (S : Set A) = ⊤)
    {a b c d : A} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (ab : Steps a b)
    (cd : Steps c d) (ac : Steps a c) (ad : Steps a d) (bc : Steps b c) (bd : Steps b d)
    (aK : a ∉ AddSubgroup.closure {c, d}) (bK : b ∉ AddSubgroup.closure {c, d})
    (cH : c ∉ AddSubgroup.closure {a, b}) (dH : d ∉ AddSubgroup.closure {a, b}) {t : ℕ}
    (tours : ∀ u ∈ ({a, b, c, d} : Finset A), (AddSubgroup.zmultiples u).index ≤ t)
    (large : 36 * t ^ 2 * (t + 1) < Nat.card A) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  wlog le : (AddSubgroup.closure {a, b}).index ≤ (AddSubgroup.closure {c, d}).index
      generalizing a b c d
  · refine this hc hd ha hb cd ab ac.symm bc.symm ad.symm bd.symm cH dH aK bK (fun u hu => ?_)
      (Nat.le_of_not_le le)
    exact tours u (by simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto)
  have ta := tours a (by simp)
  have tb := tours b (by simp)
  have tc := tours c (by simp)
  have td := tours d (by simp)
  refine isHamiltonDecomposableInto_of_crossed eight neg gen ha hb hc hd ab cd ac ad bc bd rfl rfl
    aK bK cH dH le (N := 12 * t) ?_ ?_ ?_
  all_goals
    set H := AddSubgroup.closure {a, b} with hH
    set K := AddSubgroup.closure {c, d} with hK
    have kt : K.index ≤ t := (Nat.le_of_dvd (Nat.pos_of_ne_zero
      AddSubgroup.index_ne_zero_of_finite) (AddSubgroup.index_dvd_of_le
        (AddSubgroup.zmultiples_le.2 (AddSubgroup.subset_closure (by simp))))).trans tc
  · omega
  · by_contra h
    have h1 := (H ⊓ K).card_mul_index
    have h2 : (H ⊓ K).index ≤ t * t :=
      AddSubgroup.index_inf_le.trans (Nat.mul_le_mul (le.trans kt) kt)
    have h3 := Nat.mul_le_mul (not_lt.1 h) h2
    rw [h1] at h3
    nlinarith
  · intro u _
    by_contra h
    have h1 := K.card_mul_index
    have h2 : addOrderOf (u : A ⧸ K) ≤ t :=
      (Nat.le_of_dvd Nat.card_pos (addOrderOf_dvd_natCard _)).trans kt
    have h3 := Nat.mul_le_mul (not_lt.1 h) kt
    rw [h1] at h3
    have h4 : 3 * (addOrderOf (u : A ⧸ K) + 1) * (12 * t) * t ≤ 3 * (t + 1) * (12 * t) * t := by
      gcongr
    have : 3 * (t + 1) * (12 * t) * t = 36 * t ^ 2 * (t + 1) := by ring
    omega

end EightSteps
