module

public import MusicConjectures.Paths.KeptSteps
public import MusicConjectures.Paths.AnyLayers
public import MusicConjectures.Paths.OneEvenStep

/-!
# Two steps that go through half of a layer

A step `r` generates alone a layer `H`, and two other steps `b` and `c` generate only a subgroup `K`
of index 2 in it. In `FillingStep.lean`, `b` and `c` had to generate the layer too, so that they
split it into two Hamilton cycles. Here `H` is itself made of two layers, the classes of `K`, and
`r` leads from one to the other. `b` and `c` split each of them into two cycles, and one exchange
with the steps `r` joins the two copies of each. Then the climbing cycle has all the steps `r` but
four.

**Where to exchange** (`LayerStages.exists_nested`). The climbing cycle meets `K` in the order of
the multiples of `s = r + r`. Each exchange is a chord of this circle, an edge of one of the two
cycles of `K`, and the climbing cycle stays in one piece if the two chords do not cross. There are
always two chords that start next to each other and do not cross. If not, each cycle would lead,
from each place, at most as far as the other one does from the next place. Round the circle these
are equalities, and an edge seen from its other end shows that both cycles lead equally far, so they
have an edge in common.

As the chords start next to each other, the four steps that are missing spoil fewer starts of a long
row of steps `r`: `6 n` places are enough for a step with `n` tours.

* `exists_kept`: the layer, as `KeptSteps.lean` needs it.
* **`isHamiltonDecomposableInto_of_half_layers_group`**: in any finite commutative group, a step `a`
  with an odd number `n ≥ 3` of tours, a step `r` that generates alone a subgroup `H` of index 2 or
  more, and two steps of `H` that generate a subgroup of index 2 in it and are not multiples of `a`.
  If `H` has `6 n` elements or more, and `3 n + 26` or more unless its index is 2, the graph splits
  into four Hamilton cycles. Example: the steps 9, 2, 4 and 8 on 108 notes, with `n = 9`, and 2 as
  `r`.

The joined layers are those of M. Dean, *On Hamilton cycle decomposition of 6-regular circulant
graphs*, Graphs Combin. 22 (2006) 331–340, Lemma 3.1 pp. 336–339, in the form of `Layers.lean`. The
proof does not rest on any preprint.
-/

@[expose] public section

namespace LayerStages
open SimpleGraph Strands Layers TourDirection ColourSwitch

universe u

section chords
variable {K : Type u} [AddCommGroup K] {s : K}

/-- Every place is reached by a number of steps `s` smaller than the number of places, and only by
one. -/
theorem exists_count [Finite K] (top : AddSubgroup.zmultiples s = ⊤) :
    (∀ y : K, ∃ i < Nat.card K, y = i • s) ∧
      ∀ i < Nat.card K, ∀ j < Nat.card K, i • s = j • s → i = j := by
  have o : addOrderOf s = Nat.card K := addOrderOf_eq_card_of_zmultiples_eq_top top
  constructor
  · intro y
    have : y ∈ AddSubgroup.zmultiples s := top ▸ AddSubgroup.mem_top y
    rw [← mem_multiples_iff_mem_zmultiples, AddSubmonoid.mem_multiples_iff] at this
    obtain ⟨i, rfl⟩ := this
    exact ⟨i % addOrderOf s, o ▸ Nat.mod_lt _ (addOrderOf_pos s), (mod_addOrderOf_nsmul s i).symm⟩
  · intro i hi j hj h
    exact nsmul_injOn_Iio_addOrderOf (Set.mem_Iio.2 (o ▸ hi)) (Set.mem_Iio.2 (o ▸ hj)) h

/-- **Two chords side by side.** Two graphs with two edges at each place and no common edge, on the
multiples of `s`: an edge of one starts next to an edge of the other, and does not cross it. -/
theorem exists_nested [Finite K] {D : Bool → SimpleGraph K}
    (two : ∀ ρ v, ((D ρ).neighborSet v).encard = 2) (dis : Disjoint (D false) (D true))
    (top : AddSubgroup.zmultiples s = ⊤) :
    ∃ ρ x e d, 1 < e ∧ e < d ∧ d < Nat.card K ∧ (D ρ).Adj x (x + d • s) ∧
      (D !ρ).Adj (x + s) (x + e • s) := by
  have := Fintype.ofFinite K
  obtain ⟨sur, inj⟩ := exists_count top
  set N := Nat.card K
  have hN : N • s = 0 := by
    have o : addOrderOf s = N := addOrderOf_eq_card_of_zmultiples_eq_top top
    rw [← o, addOrderOf_nsmul_eq_zero]
  -- the two neighbours of each place
  have pair : ∀ ρ t, ∃ m M, 0 < m ∧ m < M ∧ M < N ∧
      ∀ w, (D ρ).Adj t w ↔ w = t + m • s ∨ w = t + M • s := by
    intro ρ t
    obtain ⟨u, v, uv, h⟩ := Set.encard_eq_two.1 (two ρ t)
    have h' : ∀ w, (D ρ).Adj t w ↔ w = u ∨ w = v := fun w => by
      rw [← mem_neighborSet, h]; simp
    obtain ⟨i, hi, ei⟩ := sur (u - t)
    obtain ⟨j, hj, ej⟩ := sur (v - t)
    have eu : u = t + i • s := by rw [← ei]; abel
    have ev : v = t + j • s := by rw [← ej]; abel
    have i0 : i ≠ 0 := by
      rintro rfl
      exact ((h' u).2 (Or.inl rfl)).ne (by rw [eu]; simp)
    have j0 : j ≠ 0 := by
      rintro rfl
      exact ((h' v).2 (Or.inr rfl)).ne (by rw [ev]; simp)
    have ij : i ≠ j := by rintro rfl; exact uv (eu.trans ev.symm)
    rcases Nat.lt_or_gt_of_ne ij with h1 | h1
    · exact ⟨i, j, by omega, h1, hj, fun w => by rw [h', eu, ev]⟩
    · exact ⟨j, i, by omega, h1, hi, fun w => by rw [h', eu, ev, or_comm]⟩
  choose m M m0 mM MN adj using pair
  by_contra no
  push Not at no
  have le : ∀ ρ x, M ρ x ≤ m (!ρ) (x + s) + 1 := fun ρ x => by
    by_contra h
    exact no ρ x (m (!ρ) (x + s) + 1) (M ρ x) (by have := m0 (!ρ) (x + s); omega) (by omega)
      (MN _ _) ((adj _ _ _).2 (Or.inr rfl)) ((adj _ _ _).2 (Or.inl (by rw [succ_nsmul]; abel)))
  -- round the circle, all these are equalities
  let f : K → ℕ := fun x => M false x + M true x
  have lf : ∀ x ∈ Finset.univ, f x ≤ f (x + s) := fun x _ => by
    have h1 := le false x
    have h2 := le true x
    have h3 := mM true (x + s)
    have h4 := mM false (x + s)
    simp only [Bool.not_false, Bool.not_true, f] at *
    omega
  have ef : ∀ x, f x = f (x + s) := fun x =>
    (Finset.sum_eq_sum_iff_of_le lf).1 (Equiv.sum_comp (Equiv.addRight s) f).symm x
      (Finset.mem_univ x)
  have eM : ∀ ρ x, M ρ x = M (!ρ) (x + s) ∧ m (!ρ) (x + s) + 1 = M (!ρ) (x + s) := fun ρ x => by
    have h0 := ef x
    have h1 := le false x
    have h2 := le true x
    have h3 := mM true (x + s)
    have h4 := mM false (x + s)
    simp only [Bool.not_false, Bool.not_true, f] at *
    cases ρ <;> simp only [Bool.not_false, Bool.not_true] <;> omega
  have em : ∀ ρ y, m ρ y + 1 = M ρ y := fun ρ y => by
    have := (eM (!ρ) (y - s)).2
    rwa [Bool.not_not, sub_add_cancel] at this
  have cf : ∀ x, f x = f 0 := fun x => by
    obtain ⟨i, -, rfl⟩ := sur x
    induction i with
    | zero => simp
    | succ i ih => rw [succ_nsmul, ← ef, ih]
  have ds : ∀ ρ v w, (D ρ).Adj v w → ¬ (D !ρ).Adj v w := fun ρ v w h h' => by
    cases ρ
    · exact disjoint_left.1 dis v w h h'
    · exact disjoint_left.1 dis v w h' h
  have apart : ∀ ρ t, M ρ t ≠ M (!ρ) t ∧ M ρ t ≠ M (!ρ) t + 1 := fun ρ t => by
    constructor <;> intro h
    · exact ds ρ t (t + M ρ t • s) ((adj _ _ _).2 (Or.inr rfl)) ((adj _ _ _).2 (Or.inr (by rw [h])))
    · refine ds ρ t (t + m ρ t • s) ((adj _ _ _).2 (Or.inl rfl)) ((adj _ _ _).2 (Or.inr ?_))
      rw [show m ρ t = M (!ρ) t by have := em ρ t; omega]
  -- an edge seen from its other end
  have back : ∀ ρ t i, 0 < i → i < N → (D ρ).Adj t (t + i • s) →
      N - i = m ρ (t + i • s) ∨ N - i = M ρ (t + i • s) := fun ρ t i i0 iN h => by
    have key : ∀ j < N, t = t + i • s + j • s → N - i = j := fun j hj e => by
      have h1 : (N - i) • s = j • s := by
        have h2 : (N - i) • s + i • s = 0 := by rw [← add_nsmul, Nat.sub_add_cancel iN.le, hN]
        have h3 : i • s + j • s = 0 := by
          rw [add_assoc] at e; exact (left_eq_add.1 e)
        exact (eq_neg_of_add_eq_zero_left h2).trans (eq_neg_of_add_eq_zero_right h3).symm
      exact inj _ (by omega) _ hj h1
    have := (adj ρ (t + i • s) t).1 h.symm
    exact this.imp (key _ ((mM _ _).trans (MN _ _))) (key _ (MN _ _))
  have val : ∀ ρ t, f 0 + 2 * M ρ t = 2 * N + 2 := fun ρ t => by
    have h0 := m0 ρ t
    have h1 := em ρ t
    have h2 := MN ρ t
    have e : t + M ρ t • s = t + m ρ t • s + s := by rw [← h1, succ_nsmul, add_assoc]
    have b1 := back ρ t (M ρ t) (by omega) h2 ((adj _ _ _).2 (Or.inr rfl))
    have b2 := back ρ t (m ρ t) h0 (by omega) ((adj _ _ _).2 (Or.inl rfl))
    have e1 := (eM (!ρ) (t + m ρ t • s)).1
    have e2 := (eM ρ (t + m ρ t • s)).1
    rw [Bool.not_not] at e1
    rw [e] at b1
    have m1 := em ρ (t + m ρ t • s + s)
    have m2 := em ρ (t + m ρ t • s)
    have a1 := apart ρ (t + m ρ t • s)
    have hf := cf (t + m ρ t • s)
    have hf' : f (t + m ρ t • s) = M ρ (t + m ρ t • s) + M (!ρ) (t + m ρ t • s) := by
      cases ρ <;> simp [f, add_comm]
    omega
  have h1 := val false 0
  have h2 := val true 0
  exact (apart false 0).1 (by simp only [Bool.not_false]; omega)

/-- With one gap, two chords side by side leave the climbing steps in one cycle. -/
theorem joined_nested [Finite K] {α : Type u} {F : ℕ → K → α} {p₁ q₁ p₂ q₂ : ℕ → K}
    (J : Joined F 2 s p₁ q₁ p₂ q₂) (top : AddSubgroup.zmultiples s = ⊤) {x : K} {e d : ℕ}
    (e1 : 1 < e) (ed : e < d) (dN : d < Nat.card K) (h1 : p₁ 0 = x) (h2 : q₁ 0 = x + d • s)
    (h3 : p₂ 0 = x + s) (h4 : q₂ 0 = x + e • s) : ∃ M, ∀ i < 2, ∀ t, F i t = M := by
  obtain ⟨sur, inj⟩ := exists_count top
  set N := Nat.card K
  have hN : N • s = 0 := by
    have o : addOrderOf s = N := addOrderOf_eq_card_of_zmultiples_eq_top top
    rw [← o, addOrderOf_nsmul_eq_zero]
  let Z : Set K := {x + 0 • s, x + 1 • s, x + e • s, x + d • s}
  have J' : Joined F 2 s (fun _ => x) (fun _ => x + d • s) (fun _ => x + s) fun _ => x + e • s := by
    refine ⟨fun g hg t a b c d => ?_, fun g hg => ?_, fun g hg => ?_, fun g hg => ?_,
      fun g hg => ?_, J.wrap⟩ <;> obtain rfl : g = 0 := by omega
    · exact J.vert 0 hg t (h1 ▸ a) (h2 ▸ b) (h3 ▸ c) (h4 ▸ d)
    · have := J.one 0 hg; rwa [h1, h2] at this
    · have := J.one' 0 hg; rwa [h1, h2] at this
    · have := J.two 0 hg; rwa [h3, h4] at this
    · have := J.two' 0 hg; rwa [h3, h4] at this
  have hZ : ∀ _ : ℕ, x ∈ Z ∧ x + d • s ∈ Z ∧ x + s ∈ Z ∧ x + e • s ∈ Z := fun _ => by
    simp [Z]
  have arc : ∀ i j, i < j → j ≤ N → (∀ k, i < k → k < j → k ≠ 0 ∧ k ≠ 1 ∧ k ≠ e ∧ k ≠ d) →
      F 1 (x + i • s) = F 0 (x + j • s) := fun i j ij jN h => by
    have := J'.arc hZ (by omega) (x + i • s) (j - i - 1) fun k k0 k1 hk => by
      have h5 := h (i + k) (by omega) (by omega)
      rw [add_assoc, ← add_nsmul] at hk
      simp only [Z, Set.mem_insert_iff, Set.mem_singleton_iff, add_right_inj] at hk
      rcases hk with hk | hk | hk | hk
      · exact h5.1 (inj _ (by omega) _ (by omega) hk)
      · exact h5.2.1 (inj _ (by omega) _ (by omega) hk)
      · exact h5.2.2.1 (inj _ (by omega) _ (by omega) hk)
      · exact h5.2.2.2 (inj _ (by omega) _ (by omega) hk)
    rw [this, add_assoc, ← add_nsmul, show i + (j - i - 1 + 1) = j by omega]
  have a1 := arc 0 1 (by omega) (by omega) fun k _ _ => by omega
  have a2 := arc 1 e (by omega) (by omega) fun k _ _ => by omega
  have a3 := arc e d (by omega) (by omega) fun k _ _ => by omega
  have a4 := arc d N (by omega) (by omega) fun k _ _ => by omega
  have o1 := J'.one 0 (by omega)
  have o2 := J'.one' 0 (by omega)
  have o3 := J'.two 0 (by omega)
  have o4 := J'.two' 0 (by omega)
  simp only [zero_nsmul, one_nsmul, add_zero, zero_add, hN] at a1 a2 a3 a4 o1 o2 o3 o4
  refine ⟨F 0 x, J'.all_of hZ (by omega) (o := x) (by simp [Z]) (fun t => ?_) ?_⟩
  · obtain ⟨i, -, hi⟩ := sur (t - x)
    exact ⟨i, by rw [← hi]; abel⟩
  · intro z hz i hi
    have : i = 0 ∨ i = 1 := by omega
    simp only [Z, Set.mem_insert_iff, Set.mem_singleton_iff, zero_nsmul, one_nsmul, add_zero] at hz
    rcases this with rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl <;> grind

end chords

section layer

/-- A graph seen through a bijection keeps its degrees and stays connected. -/
theorem comap_symm_two {S T : Type u} (E : S ≃ T) {L : SimpleGraph S}
    (h : ∀ v, (L.neighborSet v).encard = 2) (v : T) :
    ((L.comap E.symm).neighborSet v).encard = 2 := by
  have : (L.comap E.symm).neighborSet v = E '' L.neighborSet (E.symm v) := by
    ext w
    simp only [mem_neighborSet, comap_adj, Set.mem_image]
    exact ⟨fun h => ⟨_, h, by simp⟩, by rintro ⟨u, h, rfl⟩; simpa using h⟩
  rw [this, E.injective.encard_image, h]

/-- Two edges with four different ends, away from given ones. -/
theorem exists_other_edges {K : Type u} [Finite K] {D D' : SimpleGraph K}
    (deg : ∀ v, (D.neighborSet v).encard = 2) (deg' : ∀ v, (D'.neighborSet v).encard = 2)
    (size : 9 ≤ Nat.card K) {x y x' y' : K} (n1 : x ≠ x') (n3 : y ≠ x') :
    ∃ v w u z, D.Adj v w ∧ D'.Adj u z ∧ v ≠ x ∧ v ≠ y ∧ u ≠ x' ∧ u ≠ y' ∧ u ≠ v ∧ u ≠ w ∧
      z ≠ v ∧ z ≠ w := by
  classical
  obtain ⟨w, hw⟩ := Set.encard_pos.1 (show 0 < (D.neighborSet x').encard by rw [deg]; norm_num)
  let Q : Set K := ({x', y', w} : Finset K) ∪ (D'.neighborSet x' ∪ D'.neighborSet w)
  have hQ : Q.encard ≤ 8 := by
    have h1 : (D'.neighborSet x' ∪ D'.neighborSet w).encard ≤ 4 :=
      (Set.encard_union_le _ _).trans (by rw [deg', deg']; norm_num)
    have h2 : ((({x', y', w} : Finset K) : Set K)).encard ≤ 4 := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast Finset.card_le_three.trans (by norm_num)
    exact (Set.encard_union_le _ _).trans ((add_le_add h2 h1).trans (by norm_num))
  obtain ⟨u, hu⟩ : ∃ u, u ∉ Q := by
    by_contra no
    push Not at no
    have h1 : Q = Set.univ := Set.eq_univ_of_forall no
    rw [h1, Set.encard_univ, ENat.card_eq_coe_natCard] at hQ
    have : Nat.card K ≤ 8 := by exact_mod_cast hQ
    omega
  obtain ⟨z, hz⟩ := Set.encard_pos.1 (show 0 < (D'.neighborSet u).encard by rw [deg']; norm_num)
  simp only [Q, Set.mem_union, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, mem_neighborSet, not_or] at hu
  refine ⟨x', w, u, z, hw, hz, n1.symm, n3.symm, hu.1.1, hu.1.2.1, hu.1.1, hu.1.2.2, ?_, ?_⟩
  · rintro rfl; exact hu.2.1 hz.symm
  · rintro rfl; exact hu.2.2 hz.symm

/-- The two classes of a subgroup of index 2, as two layers. -/
theorem adj_two_layers {T : Type u} [AddCommGroup T] [DecidableEq T] {r b c : T}
    {K : AddSubgroup T} (rK : r ∉ K) (bK : b ∈ K) (cK : c ∈ K) {rr : r + r ∈ K}
    (st' : Steps (⟨b, bK⟩ : K) ⟨c, cK⟩) {f : Fin 2 × K → T} (inj : Function.Injective f)
    (f0 : ∀ t : K, f (0, t) = t) (f1 : ∀ t : K, f (1, t) = r + t) (v w : Fin 2 × K) :
    (flat (circulantGraph {(⟨b, bK⟩ : K), ⟨c, cK⟩}) 2 ⊔
      steep (Equiv.addRight (⟨r + r, rr⟩ : K)) 2).Adj v w ↔
        f v ≠ f w ∧ f w - f v ∈ signed r b c := by
  set b' : K := ⟨b, bK⟩
  set c' : K := ⟨c, cK⟩
  set s : K := ⟨r + r, rr⟩
  have z0 : (0 : K) ∉ ({b', c'} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h => st'.left (by rw [← h, add_zero]), fun h => st'.right (by rw [← h, add_zero])⟩
  -- on one layer
  have same : ∀ t u : K, (t ≠ u ∧ ((u : T) - t) ∈ signed r b c) ↔
      (circulantGraph {b', c'}).Adj t u := fun t u => by
    have h0 : (u : T) - t ∈ K := K.sub_mem u.2 t.2
    have h1 : (u : T) - t ≠ r := fun h => rK (h ▸ h0)
    have h2 : (u : T) - t ≠ -r := fun h => rK (by rw [← neg_neg r, ← h]; exact K.neg_mem h0)
    have h3 : ∀ {y : T}, (t : T) - u = y ↔ (u : T) - t = -y := fun {y} => by
      rw [← neg_sub, neg_inj.symm, neg_neg]
    have h4 : (circulantGraph {b', c'}).Adj t u → t ≠ u := fun h => h.ne
    rw [circulantGraph_adj' z0] at h4 ⊢
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, b', c', Subtype.ext_iff,
      AddSubgroup.coe_sub, h3, signed, Finset.mem_insert, Finset.mem_singleton, h1, h2,
      false_or] at h4 ⊢
    tauto
  -- between the two layers
  have cross : ∀ t u : K, r + (u : T) - t ∈ signed r b c ↔ t = u ∨ t = u + s := fun t u => by
    have h0 : r + (u : T) - t ∉ K := fun h => rK (by
      have := K.add_mem h (K.sub_mem t.2 u.2)
      rwa [show r + (u : T) - t + (t - u) = r by abel] at this)
    have h1 : ∀ y ∈ K, r + (u : T) - t ≠ y ∧ r + (u : T) - t ≠ -y := fun y hy =>
      ⟨fun h => h0 (h ▸ hy), fun h => h0 (h ▸ K.neg_mem hy)⟩
    have h2 : r + (u : T) - t = r ↔ t = u := by
      rw [sub_eq_iff_eq_add, add_right_inj, Subtype.ext_iff, eq_comm]
    have h3 : r + (u : T) - t = -r ↔ t = u + s := by
      rw [sub_eq_iff_eq_add, Subtype.ext_iff, AddSubgroup.coe_add, eq_neg_add_iff_add_eq,
        eq_comm]
      simp only [s]
      rw [show r + (r + (u : T)) = u + (r + r) by abel]
    simp only [signed, Finset.mem_insert, Finset.mem_singleton, h2, h3, h1 b bK, h1 c cK,
      or_false]
  have flip : ∀ y : T, y ∈ signed r b c ↔ -y ∈ signed r b c := fun y => by
    simp only [signed, Finset.mem_insert, Finset.mem_singleton, neg_eq_iff_eq_neg, neg_neg]
    tauto
  obtain ⟨i, t⟩ := v
  obtain ⟨j, u⟩ := w
  have hi : i = 0 ∨ i = 1 := by omega
  have hj : j = 0 ∨ j = 1 := by omega
  rw [inj.ne_iff, sup_adj, steep, fromRel_adj]
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · rw [f0, f0]
    have h := same t u
    generalize circulantGraph {b', c'} = G at h ⊢
    simpa [flat, Up] using h.symm
  · rw [f0, f1, cross]
    simp [flat, Up, eq_comm]
  · rw [f0, f1, flip, neg_sub, cross]
    simp only [flat, Up, Equiv.coe_addRight]
    simp [eq_comm, or_comm]
  · rw [f1, f1, add_sub_add_left_eq_sub]
    have h := same t u
    generalize circulantGraph {b', c'} = G at h ⊢
    simpa [flat, Up] using h.symm

/-- **A layer whose first cycle keeps a step.** `r` goes alone through the group `T`, and `b` and
`c` generate a subgroup of index 2. The three steps split into three cycles, and the first has all
steps `r` but four; two of these are next to each other. -/
theorem exists_kept {T : Type u} [AddCommGroup T] [Finite T] [DecidableEq T] {r b c : T}
    (top : AddSubgroup.zmultiples r = ⊤) (two : (AddSubgroup.closure {b, c}).index = 2)
    (st : Steps b c) (size : 18 ≤ Nat.card T) :
    ∃ C x y y', Kept C r b c {x, x + (r + r), y, y'} := by
  set K := AddSubgroup.closure {b, c} with hK
  have bK : b ∈ K := AddSubgroup.subset_closure (by simp)
  have cK : c ∈ K := AddSubgroup.subset_closure (by simp)
  have rK : r ∉ K := fun h => by
    have : K = ⊤ := top_le_iff.1 (by rw [← top, AddSubgroup.zmultiples_le]; exact h)
    rw [this, AddSubgroup.index_top] at two; omega
  have add2 : ∀ {x y : T}, x + y ∈ K ↔ (x ∈ K ↔ y ∈ K) := AddSubgroup.add_mem_iff_of_index_two two
  have rr : r + r ∈ K := add2.2 Iff.rfl
  let b' : K := ⟨b, bK⟩
  let c' : K := ⟨c, cK⟩
  let s : K := ⟨r + r, rr⟩
  have st' : Steps b' c' := ⟨fun h => st.left (congrArg Subtype.val h),
    fun h => st.right (congrArg Subtype.val h), fun h => st.ne (congrArg Subtype.val h),
    fun h => st.ne_neg (congrArg Subtype.val h)⟩
  have gen : AddSubgroup.closure {b', c'} = ⊤ := by
    have h := AddSubgroup.closure_closure_coe_preimage (k := ({b, c} : Set T))
    convert h using 2
    ext t
    simp [b', c', Subtype.ext_iff]
  have tops : AddSubgroup.zmultiples s = ⊤ := by
    refine eq_top_iff.2 fun t _ => ?_
    obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 (top.ge (AddSubgroup.mem_top (t : T)))
    rcases Int.even_or_odd' j with ⟨i, rfl | rfl⟩
    · refine AddSubgroup.mem_zmultiples_iff.2 ⟨i, Subtype.ext ?_⟩
      rw [← hj, mul_comm, mul_zsmul, two_zsmul]; rfl
    · refine absurd ?_ rK
      have h1 : i • (r + r) + r = t := by
        rw [← hj, add_zsmul, one_zsmul, mul_comm, mul_zsmul, two_zsmul]
      have h2 : i • (r + r) + r ∈ K := h1 ▸ t.2
      exact (add2.1 h2).1 (K.zsmul_mem rr i)
  have cK9 : 9 ≤ Nat.card K := by
    have := K.card_mul_index
    rw [two] at this; omega
  have s0 : s ≠ 0 := fun h => by
    have h1 := tops
    rw [h, AddSubgroup.zmultiples_zero_eq_bot] at h1
    have h2 : Nat.card (⊥ : AddSubgroup K) = Nat.card (⊤ : AddSubgroup K) := by rw [h1]
    rw [AddSubgroup.card_bot, AddSubgroup.card_top] at h2
    omega
  obtain ⟨sur, inj⟩ := exists_count tops
  obtain ⟨D, hD, dis, sup⟩ := exists_two_cycles st' gen
  have ham := fun ρ =>
    PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1 (hD ρ)
  have deg : ∀ ρ v, ((D ρ).neighborSet v).encard = 2 := fun ρ => (ham ρ).2.2.1.2
  obtain ⟨ρ, x, e, d, e1, ed, dN, a1, a2⟩ := exists_nested deg dis tops
  have dis' : Disjoint (D ρ) (D !ρ) := by cases ρ; exacts [dis, dis.symm]
  have sup' : D ρ ⊔ D (!ρ) = circulantGraph {b', c'} := by
    cases ρ
    · exact sup
    · rw [← sup]; exact sup_comm _ _
  have ne : ∀ i < Nat.card K, ∀ j < Nat.card K, i ≠ j → x + i • s ≠ x + j • s :=
    fun i hi j hj h h' => h (inj i hi j hj (add_left_cancel h'))
  have n1 : x ≠ x + s := by simpa using ne 0 (by omega) 1 (by omega) (by omega)
  have n2 : x ≠ x + e • s := by simpa using ne 0 (by omega) e (by omega) (by omega)
  have n3 : x + d • s ≠ x + s := by simpa using ne d (by omega) 1 (by omega) (by omega)
  have n4 : x + d • s ≠ x + e • s := ne d (by omega) e (by omega) (by omega)
  obtain ⟨v, w, u, z, vw, uz, vx, vd, ux, ue, uv, uw, zv, zw⟩ :=
    exists_other_edges (D := D ρ) (D' := D !ρ) (deg _) (deg _) cK9 n1 n3
  have altA : ∀ {G : SimpleGraph K} {p q p' q' : K}, G.Adj p q → G.Adj p' q' →
      ∀ g, G.Adj (alt p p' g) (alt q q' g) := fun h h' g => by
    unfold alt; split_ifs <;> assumption
  have altN : ∀ {p q p' q' : K}, p' ≠ p → p' ≠ q → ∀ g, s(alt p p' g, alt q q' g) ≠
      s(alt p p' (g + 1), alt q q' (g + 1)) := fun {p q p' q'} h h' g => by
    have key : s(p, q) ≠ s(p', q') := fun e => by
      rcases Sym2.eq_iff.1 e with ⟨h1, -⟩ | ⟨-, h1⟩
      exacts [h h1.symm, h' h1.symm]
    unfold alt
    rcases Nat.mod_two_eq_zero_or_one g with h1 | h1
    · simpa [h1, Nat.add_mod] using key
    · simpa [h1, Nat.add_mod] using key.symm
  let p₁ := alt x v
  let q₁ := alt (x + d • s) w
  let p₂ := alt (x + s) u
  let q₂ := alt (x + e • s) z
  have b₁ : ∀ g, (D ρ).Adj (p₁ g) (q₁ g) := altA a1 vw
  have b₂ : ∀ g, (D !ρ).Adj (p₂ g) (q₂ g) := altA a2 uz
  have h₁ : ∀ g, p₁ g ≠ q₁ g := fun g => (b₁ g).ne
  have h₂ : ∀ g, p₂ g ≠ q₂ g := fun g => (b₂ g).ne
  obtain ⟨⟨e₁, e₂, e₃⟩, ⟨D12, D13, D23⟩, U⟩ := colours (x := 2) (s := s) (h₁ := h₁) (h₂ := h₂)
    (hD ρ) (hD !ρ) dis' le_rfl (Or.inl s0) b₁ b₂ (altN vx vd) (altN ux ue) (fun g => by
      simp only [p₁, q₁, p₂, q₂, alt]
      split_ifs
      · exact ⟨n1, n2, n3, n4⟩
      · exact ⟨uv.symm, zv.symm, uw.symm, zw.symm⟩)
  have c₁ := connected_joined (hpq := h₁) (hD ρ) le_rfl b₁
  have c₂ := connected_joined (hpq := h₂) (hD !ρ) le_rfl b₂
  have c₃ : (steep' s 2 h₁ h₂).Connected := steep'_connected le_rfl (Or.inl s0) fun F J =>
    joined_nested J tops e1 ed dN rfl rfl rfl rfl
  -- the two layers, seen in the group
  let f : Fin 2 × K → T := fun v => v.1.val • r + v.2
  have hf : Function.Bijective f := by
    refine (Nat.bijective_iff_surjective_and_card f).2 ⟨fun y => ?_, ?_⟩
    · by_cases h : y ∈ K
      · exact ⟨(0, ⟨y, h⟩), by simp [f]⟩
      · have : y - r ∈ K := by
          by_contra h'
          have := @add2 (y - r) r
          rw [sub_add_cancel] at this
          tauto
        exact ⟨(1, ⟨y - r, this⟩), by simp [f]⟩
    · rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin, ← K.index_mul_card, two]
  let E := Equiv.ofBijective f hf
  have f0 : ∀ t : K, f (0, t) = t := fun t => by simp [f]
  have f1 : ∀ t : K, f (1, t) = r + t := fun t => by simp [f]
  have up0 : ∀ t : K, f (0, t) + r = f (1, t) := fun t => by rw [f0, f1, add_comm]
  have up1 : ∀ t : K, f (1, t) + r = f (0, t + s) := fun t => by
    rw [f0, f1, AddSubgroup.coe_add]; simp only [s]; abel
  let L : Fin 3 → SimpleGraph (Fin 2 × K) := ![steep' s 2 h₁ h₂,
    flat (D ρ) 2 \ given p₁ q₁ h₁ 2 ⊔ taken p₁ q₁ 2, flat (D !ρ) 2 \ given p₂ q₂ h₂ 2 ⊔
      taken p₂ q₂ 2]
  have r0 : r ≠ 0 := fun h => rK (h ▸ K.zero_mem)
  have hL : ∀ v w, (∃ i, (L i).Adj v w) ↔ f v ≠ f w ∧ f w - f v ∈ signed r b c := fun v w => by
    rw [← adj_two_layers (rr := rr) rK bK cK st' hf.injective f0 f1 v w, ← sup', ← U]
    simp only [Fin.exists_fin_succ, L]
    simp
    tauto
  refine ⟨fun i => (L i).comap E.symm, x, ((x + e • s : K) : T), ((x + d • s : K) : T), ?_, ?_, ?_,
    ?_, ?_⟩
  · refine fun i => comap_symm_two E ?_
    fin_cases i
    exacts [e₃, e₁, e₂]
  · intro i
    refine (SimpleGraph.Iso.comap E.symm (L i)).connected_iff.2 ?_
    fin_cases i
    exacts [c₃, c₁, c₂]
  · intro i j ij
    have : Disjoint (L i) (L j) := by
      fin_cases i <;> fin_cases j
      exacts [absurd rfl ij, D13.symm, D23.symm, D13, absurd rfl ij, D12, D23, D12.symm,
        absurd rfl ij]
    rw [disjoint_left] at this ⊢
    exact fun v w => this _ _
  · intro v w
    obtain ⟨v, rfl⟩ := E.surjective v
    obtain ⟨w, rfl⟩ := E.surjective w
    simp only [comap_adj, Equiv.symm_apply_apply]
    exact hL v w
  · intro v hv
    obtain ⟨⟨i, t⟩, rfl⟩ := hf.surjective v
    have back : ∀ v, E.symm (f v) = v := fun v => E.symm_apply_apply v
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · rw [up0, comap_adj, back, back]
      simp only [f0, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      refine steep'_vert (g := 0) le_rfl (by omega) ?_ ?_ ?_ ?_
      · rintro rfl; exact hv.1 rfl
      · rintro rfl; exact hv.2.2.2 rfl
      · rintro rfl; exact hv.2.1 rfl
      · rintro rfl; exact hv.2.2.1 rfl
    · rw [up1, comap_adj, back, back]
      exact steep'_wrap le_rfl (Or.inl s0) t

end layer

section group

/-- The classes of the multiples of `s`, numbered by the steps `r`, when these reach them all. -/
theorem exists_labels_zmod {T : Type u} [AddCommGroup T] [Finite T] {r s : T}
    (reach : ∀ t, ∃ j : ℤ, t - j • r ∈ AddSubgroup.zmultiples s) {n : ℕ}
    (index : (AddSubgroup.zmultiples s).index = n) :
    ∃ φ : T →+ ZMod n, φ r = 1 ∧ ∀ t, φ t = 0 ↔ t ∈ AddSubgroup.zmultiples s := by
  have n0 : n ≠ 0 := index ▸ AddSubgroup.index_ne_zero_of_finite
  have : NeZero n := ⟨n0⟩
  let π := QuotientAddGroup.mk' (AddSubgroup.zmultiples s)
  have hn : n • π r = 0 := by
    rw [← map_nsmul, ← index]
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.nsmul_index_mem _ r)
  let ψ : ZMod n →+ T ⧸ AddSubgroup.zmultiples s :=
    ZMod.lift n ⟨zmultiplesHom _ (π r), by simpa using hn⟩
  have ψ1 : ψ 1 = π r := by
    have := ZMod.lift_coe n ⟨zmultiplesHom _ (π r), by simpa using hn⟩ 1
    simpa [ψ] using this
  have bij : Function.Bijective ψ := by
    refine (Nat.bijective_iff_surjective_and_card ψ).2 ⟨fun y => ?_, ?_⟩
    · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
      obtain ⟨j, hj⟩ := reach t
      refine ⟨j • 1, ?_⟩
      rw [map_zsmul, ψ1, ← map_zsmul, eq_comm, ← sub_eq_zero, ← map_sub]
      exact (QuotientAddGroup.eq_zero_iff _).2 hj
    · rw [Nat.card_zmod, ← index]; rfl
  let e := AddEquiv.ofBijective ψ bij
  refine ⟨e.symm.toAddMonoidHom.comp π, ?_, fun t => ?_⟩
  · exact (AddEquiv.symm_apply_eq e).2 ψ1.symm
  · change e.symm (π t) = 0 ↔ _
    rw [map_eq_zero_iff e.symm e.symm.injective]
    exact QuotientAddGroup.eq_zero_iff t

/-- Four places to avoid, two of them two steps `r` apart: with `6 n` places there is a start from
which `n - 2` steps `r`, and the same row shifted by `s`, avoid them. -/
theorem exists_start_near {T : Type u} [AddCommGroup T] [Finite T] [DecidableEq T] {x y y' : T}
    (r s : T) {n : ℕ} (n3 : 3 ≤ n) (size : 6 * n ≤ Nat.card T) :
    ∃ t₀, ∀ i < n - 2, t₀ + i • r ∉ ({x, x + (r + r), y, y'} : Finset T) ∧
      t₀ + s + i • r ∉ ({x, x + (r + r), y, y'} : Finset T) := by
  have := Fintype.ofFinite T
  by_contra no
  push Not at no
  let g : T → ℕ → Finset T := fun z m =>
    (Finset.range m).image (fun i => z - i • r) ∪ (Finset.range m).image fun i => z - s - i • r
  have cg : ∀ z m, (g z m).card ≤ m + m := fun z m =>
    (Finset.card_union_le _ _).trans (add_le_add (Finset.card_image_le.trans (by simp))
      (Finset.card_image_le.trans (by simp)))
  have sub : (Finset.univ : Finset T) ⊆ g (x + (r + r)) n ∪ (g y (n - 2) ∪ g y' (n - 2)) := by
    intro t _
    obtain ⟨i, hi, h⟩ := no t
    have key : ∀ {z : T} {m j}, j < m → t + j • r = z ∨ t + s + j • r = z → t ∈ g z m := by
      rintro z m j hj (rfl | rfl)
      · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, by simpa using hj, by abel⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, by simpa using hj, by abel⟩)
    have h' : ∃ z ∈ ({x, x + (r + r), y, y'} : Finset T), t + i • r = z ∨
        t + s + i • r = z := by
      by_cases h1 : t + i • r ∈ ({x, x + (r + r), y, y'} : Finset T)
      · exact ⟨_, h1, Or.inl rfl⟩
      · exact ⟨_, h h1, Or.inr rfl⟩
    obtain ⟨z, hz, e⟩ := h'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine Finset.mem_union_left _ (key (j := i + 2) (by omega) ?_)
      rw [add_nsmul, two_nsmul, ← add_assoc, ← add_assoc (t + s)]
      exact e.imp (fun h => by rw [h]) fun h => by rw [h]
    · exact Finset.mem_union_left _ (key (by omega) e)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (key hi e))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (key hi e))
  have h1 := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (add_le_add (cg _ _) ((Finset.card_union_le _ _).trans (add_le_add (cg _ _) (cg _ _)))))
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
  omega

/-- **A layer that keeps the step `r` gives the whole graph.** A step `a` with an odd number `n` of
tours, 3 or more; `r`, `b` and `c` generate a subgroup `H` of index 2 or more, `b` and `c` are not
multiples of `a`, and three cycles on `H` keep all steps `r` but at most four
(`KeptSteps.lean`). `s` is the first multiple of `a` in `H`. The steps `r` reach all classes modulo
`s`, and a long row of them, with the same row shifted by `s`, misses no step. The graph of the
four steps splits into four Hamilton cycles if `H` has `6 n` elements or more, and `3 n + 26` or
more if its index is not 2. -/
theorem isHamiltonDecomposableInto_of_kept_group {A : Type u} [AddCommGroup A] [Finite A] {a : A}
    {H : AddSubgroup A} [DecidableEq H] {r b c s : H}
    (hH : AddSubgroup.closure {(r : A), (b : A), (c : A)} = H)
    (hg : AddSubgroup.closure (insert a {(r : A), (b : A), (c : A)}) = ⊤) (two : 2 ≤ H.index)
    (sr : Steps r b) (sc : Steps r c) (st : Steps b c)
    (n3 : 3 ≤ (AddSubgroup.zmultiples a).index) (odd : Odd (AddSubgroup.zmultiples a).index)
    (hb : (b : A) ∉ AddSubgroup.zmultiples a) (hc : (c : A) ∉ AddSubgroup.zmultiples a)
    (size : 6 * (AddSubgroup.zmultiples a).index ≤ Nat.card H)
    (size' : H.index = 2 ∨ 3 * (AddSubgroup.zmultiples a).index + 26 ≤ Nat.card H)
    (hs : (s : A) = H.index • a) {C : Fin 3 → SimpleGraph H} {X : Finset H}
    (K : Kept C r b c X) (X4 : X.card ≤ 4)
    (reach : ∀ t, ∃ j : ℤ, t - j • r ∈ AddSubgroup.zmultiples s)
    (start : ∃ t₀, ∀ i < (AddSubgroup.zmultiples a).index - 2,
      t₀ + i • r ∉ X ∧ t₀ + s + i • r ∉ X) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph (insert a {(r : A), (b : A), (c : A)})) 4 := by
  classical
  have := Fintype.ofFinite H
  have sa : (s : A) ∈ AddSubgroup.zmultiples a :=
    hs ▸ nsmul_mem (AddSubgroup.mem_zmultiples a) _
  have index : (AddSubgroup.zmultiples s).index = (AddSubgroup.zmultiples a).index := by
    refine index_zmultiples_index_nsmul ?_ s hs
    rw [eq_top_iff, ← hg, AddSubgroup.closure_le, Set.insert_subset_iff]
    refine ⟨AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples a), fun t ht =>
      AddSubgroup.mem_sup_right ?_⟩
    rcases ht with rfl | rfl | rfl <;> exact SetLike.coe_mem _
  set n := (AddSubgroup.zmultiples a).index with hn
  obtain ⟨φ, φr, ker⟩ := exists_labels_zmod reach index
  have : NeZero n := ⟨by omega⟩
  -- each tour meets the layer as often
  have fib : ∀ P, (Finset.univ.filter fun t => φ t = P).card =
      Nat.card (AddSubgroup.zmultiples s) := fun P => by
    rw [← Set.ncard_coe_finset]
    refine Nat.card_congr ((Equiv.subRight (P.val • r)).subtypeEquiv fun t => ?_)
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Equiv.subRight_apply, ← ker, map_sub, map_nsmul, φr, nsmul_eq_mul, ZMod.natCast_val,
      ZMod.cast_id', id_eq, mul_one, sub_eq_zero]
  have card : Nat.card (AddSubgroup.zmultiples s) * n = Nat.card H := by
    rw [← index]; exact (AddSubgroup.zmultiples s).card_mul_index
  have o6 : 6 ≤ Nat.card (AddSubgroup.zmultiples s) :=
    Nat.le_of_mul_le_mul_right (size.trans card.ge) (by omega)
  obtain ⟨t₀, free⟩ := start
  have lab : ∀ {y : H}, (y : A) ∉ AddSubgroup.zmultiples a → φ y ≠ 0 := fun {y} hy h => hy (by
    obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 ((ker y).1 h)
    rw [← hj, AddSubgroup.coe_zsmul]
    exact zsmul_mem sa j)
  obtain ⟨k, hk⟩ : ∃ k, H.index = k + 2 := ⟨H.index - 2, by omega⟩
  have neg : ∀ {x y : H}, Steps x y → x ≠ -y := fun h e => h.ne_neg (by rw [e, neg_add_cancel])
  have main := K.isHamiltonDecomposableInto (k := k) (s := s) φr (lab hb) (lab hc) ker n3 odd fib o6
    (by omega) sr.ne (neg sr) sc.ne (neg sc) st.ne (neg st)
    (size'.imp (fun h => by omega) fun h => by rwa [← Nat.card_eq_fintype_card]) free
  have r0 : (0 : A) ∉ ({(r : A), (b : A), (c : A)} : Set A) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or, eq_comm (a := (0 : A)),
      ZeroMemClass.coe_eq_zero]
    exact ⟨sr.left_ne, st.left_ne, st.symm.left_ne⟩
  obtain ⟨ψ⟩ := exists_iso_of_subgroup_set r0 hH hg two s hs
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1 ?_
  have sup : ⨆ ρ, C ρ =
      circulantGraph {t : H | (t : A) ∈ ({(r : A), (b : A), (c : A)} : Set A)} := by
    ext v w
    rw [iSup_adj, K.adj, circulantGraph_adj]
    simp only [signed, Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff, ne_eq,
      AddSubgroup.coe_neg, AddSubgroup.coe_sub]
    have e : ∀ y : A, (w : A) - v = -y ↔ (v : A) - w = y := fun y => by
      rw [← neg_sub, neg_inj]
    simp only [e]
    tauto
  rw [← sup, hk]
  exact main

/-- **Two steps out of a step that fills the layers.** A step `a` with an odd number `n` of tours, 3
or more; a step `r` that generates alone a subgroup `H` of index 2 or more; and two steps `b` and
`c` of `H` that generate a subgroup of index 2 in `H`, and are not multiples of `a`. The graph of
the four splits into four Hamilton cycles if `H` has `6 n` elements or more, and `3 n + 26` or more
if its index is not 2. -/
theorem isHamiltonDecomposableInto_of_half_layers_group {A : Type u} [AddCommGroup A] [Finite A]
    {a r b c : A} {H : AddSubgroup A} (hr : AddSubgroup.zmultiples r = H)
    (hH : AddSubgroup.closure {r, b, c} = H)
    (half : (AddSubgroup.closure {b, c}).index = 2 * H.index) (st : Steps b c)
    (hg : AddSubgroup.closure (insert a {r, b, c}) = ⊤) (two : 2 ≤ H.index)
    (n3 : 3 ≤ (AddSubgroup.zmultiples a).index) (odd : Odd (AddSubgroup.zmultiples a).index)
    (hb : b ∉ AddSubgroup.zmultiples a) (hc : c ∉ AddSubgroup.zmultiples a)
    (size : 6 * (AddSubgroup.zmultiples a).index ≤ Nat.card H)
    (size' : H.index = 2 ∨ 3 * (AddSubgroup.zmultiples a).index + 26 ≤ Nat.card H) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a {r, b, c})) 4 := by
  classical
  have := Fintype.ofFinite H
  have LH : ∀ {t}, t ∈ ({r, b, c} : Set A) → t ∈ H := fun h => hH ▸ AddSubgroup.subset_closure h
  let r' : H := ⟨r, LH (by simp)⟩
  let b' : H := ⟨b, LH (by simp)⟩
  let c' : H := ⟨c, LH (by simp)⟩
  let s : H := ⟨H.index • a, H.nsmul_index_mem a⟩
  have top : AddSubgroup.zmultiples r' = ⊤ := by
    refine eq_top_iff.2 fun t _ => ?_
    obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 (hr.ge t.2)
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨j, Subtype.ext hj⟩
  have KH : AddSubgroup.closure {b, c} ≤ H := by
    rw [AddSubgroup.closure_le]
    exact fun t ht => LH (Set.mem_insert_of_mem _ ht)
  have two' : (AddSubgroup.closure {b', c'}).index = 2 := by
    have h1 : AddSubgroup.closure {b', c'} = (AddSubgroup.closure {b, c}).addSubgroupOf H := by
      refine AddSubgroup.map_injective H.subtype_injective ?_
      rw [AddMonoidHom.map_closure, AddSubgroup.addSubgroupOf_map_subtype, inf_eq_left.2 KH]
      simp [b', c']
    have h2 := AddSubgroup.relIndex_mul_index KH
    rw [half] at h2
    rw [h1]
    exact Nat.eq_of_mul_eq_mul_right (by omega) h2
  have st' : Steps b' c' := ⟨fun h => st.left (congrArg Subtype.val h),
    fun h => st.right (congrArg Subtype.val h), fun h => st.ne (congrArg Subtype.val h),
    fun h => st.ne_neg (congrArg Subtype.val h)⟩
  obtain ⟨C, x, y, y', K⟩ := exists_kept top two' st' (by omega)
  set n := (AddSubgroup.zmultiples a).index with hn
  have start := exists_start_near (x := x) (y := y) (y' := y') r' s n3 size
  -- the subgroup of `b` and `c` does not contain `r`
  have rK : r ∉ AddSubgroup.closure {b, c} := fun h => by
    have : AddSubgroup.closure {b, c} = H := le_antisymm KH (by
      rw [← hr, AddSubgroup.zmultiples_le]; exact h)
    rw [this] at half; omega
  have bK : b ∈ AddSubgroup.closure {b, c} := AddSubgroup.subset_closure (by simp)
  have cK : c ∈ AddSubgroup.closure {b, c} := AddSubgroup.subset_closure (by simp)
  have r2 : r' + r' ≠ 0 := fun h => by
    have h1 := addOrderOf_dvd_of_nsmul_eq_zero (x := r') (n := 2) (by rwa [two_nsmul])
    rw [addOrderOf_eq_card_of_zmultiples_eq_top top] at h1
    have := Nat.le_of_dvd two_pos h1
    omega
  have no : ∀ {y : H}, (y : A) ∈ AddSubgroup.closure {b, c} → y + y ≠ 0 → Steps r' y :=
    fun {y} hy y2 => ⟨r2, y2, fun h => rK (by
      rw [show r = y from congrArg Subtype.val h]; exact hy), fun h => rK (by
      rw [show r = -y from congrArg Subtype.val (eq_neg_of_add_eq_zero_left h)]
      exact neg_mem hy)⟩
  exact isHamiltonDecomposableInto_of_kept_group (r := r') (b := b') (c := c') (s := s) hH hg two
    (no bK st'.left) (no cK st'.right) st'
    n3 odd hb hc size size' rfl K Finset.card_le_four
    (fun t => by
      obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 (top.ge (AddSubgroup.mem_top t))
      exact ⟨j, by rw [hj, sub_self]; exact zero_mem _⟩) start

end group
end LayerStages
