module

public import MusicConjectures.Paths.CrossedPairs

/-!
# Eight neighbours: two pairs of steps, none in the subgroup of the other pair

`S` is a set of eight elements that generates a finite commutative group, with the opposite of each
element. Four of them, `a`, `b`, `c`, `d`, give the others by taking opposites. The steps `a` and
`b` generate a subgroup `H`, and `c` and `d` a subgroup `K`. Here `a` and `b` are not in `K`, and
`c` and `d` are not in `H`. So neither of these pairs generates the group.

**`EightSteps.isHamiltonDecomposableInto_of_crossed_large`**: let each of the four steps make at
most `t` tours, and let `H` and `K` have at most `m` classes each. If the group has more than
`4 m (3 m t + 4 t + 6 m² + 8 m)` elements, the graph splits into four Hamilton cycles.

**`EightSteps.isHamiltonDecomposableInto_of_crossed`**: the same with the room that is used. Let `h`
and `k` be the numbers of classes of `H` and of `K`, with `h ≤ k`. Let `a` and `b` make at most `p`
tours in each class of `H`, and `c` and `d` at most `r` in each class of `K`. Then `H` and `K` have
more than `4 p + 4 r + 16 k` elements in common, and `K` has more than
`3 (o + 1) (2 p h + 4 k) + 16 r + 32 k`, where `o` is the order of `a`, or of `b`, modulo `K`.

The steps 10, 12, 15 and 45 are such a set on every multiple of 180 from 30 780 notes on, with 10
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
    (bK : b ∉ K) (cH : c ∉ H) (dH : d ∉ H) (le : H.index ≤ K.index) {p r : ℕ}
    (hp : max (AddSubgroup.zmultiples a).index (AddSubgroup.zmultiples b).index ≤ p * H.index)
    (hr : max (AddSubgroup.zmultiples c).index (AddSubgroup.zmultiples d).index ≤ r * K.index)
    (room : 4 * p + 4 * r + 16 * K.index < Nat.card (H ⊓ K : AddSubgroup A))
    (room' : ∀ u, u = a ∨ u = b → 3 * (addOrderOf (u : A ⧸ K) + 1) * (2 * p * H.index +
      4 * K.index) + 16 * r + 32 * K.index < Nat.card K) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  rw [EdgeColours.circulantGraph_eq eight neg ha hb hc hd ab cd ac ad bc bd]
  exact HostLayers.isHamiltonDecomposableInto_of_crossed ab cd ac ad bc bd hH hK
    (hH ▸ hK ▸ sup_eq_top eight neg gen ha hb hc hd ab cd ac ad bc bd) aK bK cH dH
    le hp hr room room'

omit [Finite A] in
theorem index_le_mul [Finite A] {a b : A} : ∃ p, max (AddSubgroup.zmultiples a).index
    (AddSubgroup.zmultiples b).index = p * (AddSubgroup.closure {a, b}).index := by
  have h : ∀ u ∈ ({a, b} : Set A), (AddSubgroup.closure {a, b}).index ∣
      (AddSubgroup.zmultiples u).index := fun u hu =>
    AddSubgroup.index_dvd_of_le (AddSubgroup.zmultiples_le.2 (AddSubgroup.subset_closure hu))
  have : (AddSubgroup.closure {a, b}).index ∣ max (AddSubgroup.zmultiples a).index
      (AddSubgroup.zmultiples b).index := by
    rcases max_choice (AddSubgroup.zmultiples a).index (AddSubgroup.zmultiples b).index with e | e
    · rw [e]; exact h a (by simp)
    · rw [e]; exact h b (by simp)
  obtain ⟨p, hp⟩ := this
  exact ⟨p, by rw [hp, mul_comm]⟩

/-- **Large groups for the numbers of tours and of classes.** Each of the four steps makes at most
`t` tours, and each pair reaches at least one element in `m`. The group has more than
`4 m (3 m t + 4 t + 6 m² + 8 m)` elements. -/
theorem isHamiltonDecomposableInto_of_crossed_large [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) (gen : AddSubgroup.closure (S : Set A) = ⊤)
    {a b c d : A} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (ab : Steps a b)
    (cd : Steps c d) (ac : Steps a c) (ad : Steps a d) (bc : Steps b c) (bd : Steps b d)
    (aK : a ∉ AddSubgroup.closure {c, d}) (bK : b ∉ AddSubgroup.closure {c, d})
    (cH : c ∉ AddSubgroup.closure {a, b}) (dH : d ∉ AddSubgroup.closure {a, b}) {t m : ℕ}
    (tours : ∀ u ∈ ({a, b, c, d} : Finset A), (AddSubgroup.zmultiples u).index ≤ t)
    (hm : (AddSubgroup.closure {a, b}).index ≤ m) (km : (AddSubgroup.closure {c, d}).index ≤ m)
    (large : 4 * m * (3 * m * t + 4 * t + 6 * m ^ 2 + 8 * m) < Nat.card A) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  wlog le : (AddSubgroup.closure {a, b}).index ≤ (AddSubgroup.closure {c, d}).index
      generalizing a b c d
  · refine this hc hd ha hb cd ab ac.symm bc.symm ad.symm bd.symm cH dH aK bK (fun u hu => ?_)
      km hm (Nat.le_of_not_le le)
    exact tours u (by simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto)
  obtain ⟨p, hp⟩ := index_le_mul (a := a) (b := b)
  obtain ⟨r, hr⟩ := index_le_mul (a := c) (b := d)
  have pt : p * (AddSubgroup.closure {a, b}).index ≤ t :=
    hp ▸ max_le (tours a (by simp)) (tours b (by simp))
  have rt : r * (AddSubgroup.closure {c, d}).index ≤ t :=
    hr ▸ max_le (tours c (by simp)) (tours d (by simp))
  refine isHamiltonDecomposableInto_of_crossed eight neg gen ha hb hc hd ab cd ac ad bc bd rfl rfl
    aK bK cH dH le hp.le hr.le ?_ ?_
  all_goals
    set H := AddSubgroup.closure {a, b} with hH
    set K := AddSubgroup.closure {c, d} with hK
    have k0 : 0 < K.index := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
    have e : 4 * m * (3 * m * t + 4 * t + 6 * m ^ 2 + 8 * m) =
      12 * (m * m * t) + 16 * (m * t) + 24 * (m * m * m) + 32 * (m * m) := by ring
    have mt : t ≤ m * t := Nat.le_mul_of_pos_left _ (k0.trans_le km)
  · by_contra h
    have h1 := (H ⊓ K).card_mul_index
    have h2 : (H ⊓ K).index ≤ H.index * K.index := AddSubgroup.index_inf_le
    have h3 := Nat.mul_le_mul (not_lt.1 h) h2
    rw [h1] at h3
    have e1 : (4 * p + 4 * r + 16 * K.index) * (H.index * K.index) =
      4 * (K.index * (p * H.index)) + 4 * (H.index * (r * K.index)) +
        16 * (H.index * K.index * K.index) := by ring
    have i1 := Nat.mul_le_mul km pt
    have i2 := Nat.mul_le_mul hm rt
    have i3 := Nat.mul_le_mul (Nat.mul_le_mul hm km) km
    omega
  · intro u _
    by_contra h
    have h1 := K.card_mul_index
    have h2 : addOrderOf (u : A ⧸ K) + 1 ≤ 2 * m := by
      have := (Nat.le_of_dvd Nat.card_pos (addOrderOf_dvd_natCard (u : A ⧸ K))).trans km
      omega
    have h3 := Nat.mul_le_mul_right K.index (not_lt.1 h)
    rw [h1] at h3
    have e1 : (3 * (addOrderOf (u : A ⧸ K) + 1) * (2 * p * H.index + 4 * K.index) + 16 * r +
      32 * K.index) * K.index = 6 * ((addOrderOf (u : A ⧸ K) + 1) * K.index * (p * H.index)) +
        12 * ((addOrderOf (u : A ⧸ K) + 1) * K.index * K.index) + 16 * (r * K.index) +
          32 * (K.index * K.index) := by ring
    have i1 := Nat.mul_le_mul (Nat.mul_le_mul h2 km) pt
    have i2 := Nat.mul_le_mul (Nat.mul_le_mul h2 km) km
    have i3 := Nat.mul_le_mul km km
    have e2 : 2 * m * m * t = 2 * (m * m * t) := by ring
    have e3 : 2 * m * m * m = 2 * (m * m * m) := by ring
    omega

end EightSteps
