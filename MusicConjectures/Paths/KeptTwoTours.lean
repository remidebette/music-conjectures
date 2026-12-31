module

public import MusicConjectures.Paths.IndexTwoGroups
public import MusicConjectures.Paths.KeptLayer

/-!
# A step that makes two tours of each layer

`b` and `c` generate a layer `H`, and a third step `r` of `H` makes two tours of it. `b` and `c`
split the layer into two Hamilton cycles, and one exchange on a square joins the two tours of `r`
(`IndexTwo.lean`, `IndexTwoGroups.lean`). Then the cycle that climbs has all the steps `r` but two,
and `KeptLayer.lean` goes on from there.

* `exists_kept_two_tours`: the layer, as `KeptSteps.lean` needs it.
* **`isHamiltonDecomposableInto_of_two_tours_group`**: in any finite commutative group, a step `a`
  with an odd number `n ≥ 3` of tours, two steps `b` and `c` that generate a subgroup `H` of index 2
  or more, neither of them alone, and are not multiples of `a`, and a step `r` that generates half
  of `H`. If `H` has `6 n` elements or more, and `3 n + 26` or more unless its index is 2, the graph
  splits into four Hamilton cycles. Example: the steps 9, 4, 6 and 20 on 108 notes, with `n = 9`
  and 4 as `r`.

The exchange that joins the two tours of `r` is of the kind used by E. E. Westlund, *Hamilton
decompositions of certain 6-regular Cayley graphs on Abelian groups with a cyclic subgroup of index
two*, Discrete Math. 312 (2012) 3228–3235, Remark 2.4 p. 3229 and Definition 2.13 p. 3232. The proof
does not rest on any preprint.
-/

@[expose] public section

namespace LayerStages
open SimpleGraph ColourSwitch WindowTours

universe u

/-- Three connected graphs of degree two that share out the edges, in the words of
`KeptSteps.lean`. -/
theorem kept_of_three {T : Type u} [AddCommGroup T] [DecidableEq T] {r b c : T}
    {K₁ K₂ K₃ : SimpleGraph T} {X : Finset T} (e₁ : ∀ v, (K₁.neighborSet v).encard = 2)
    (e₂ : ∀ v, (K₂.neighborSet v).encard = 2) (e₃ : ∀ v, (K₃.neighborSet v).encard = 2)
    (d₁₂ : Disjoint K₁ K₂) (d₁₃ : Disjoint K₁ K₃) (d₂₃ : Disjoint K₂ K₃)
    (U : ∀ x y, (K₁.Adj x y ∨ K₂.Adj x y ∨ K₃.Adj x y) ↔ (circulantGraph {r, b, c}).Adj x y)
    (c₁ : K₁.Connected) (c₂ : K₂.Connected) (c₃ : K₃.Connected)
    (keep : ∀ v ∉ X, K₃.Adj v (v + r)) : Kept ![K₃, K₁, K₂] r b c X := by
  refine ⟨?_, ?_, ?_, fun x y => ?_, keep⟩
  · intro ρ
    fin_cases ρ
    exacts [e₃, e₁, e₂]
  · intro ρ
    fin_cases ρ
    exacts [c₃, c₁, c₂]
  · intro ρ ρ' hρ
    fin_cases ρ <;> fin_cases ρ'
    exacts [absurd rfl hρ, d₁₃.symm, d₂₃.symm, d₁₃, absurd rfl hρ, d₁₂, d₂₃, d₁₂.symm,
      absurd rfl hρ]
  · have e : (∃ ρ, ((![K₃, K₁, K₂] : Fin 3 → SimpleGraph T) ρ).Adj x y) ↔
        (K₁.Adj x y ∨ K₂.Adj x y ∨ K₃.Adj x y) := by
      constructor
      · rintro ⟨ρ, h⟩
        fin_cases ρ
        exacts [Or.inr (Or.inr h), Or.inl h, Or.inr (Or.inl h)]
      · rintro (h | h | h)
        exacts [⟨1, h⟩, ⟨2, h⟩, ⟨0, h⟩]
    have n : ∀ z : T, y - x = -z ↔ x - y = z := fun z => by rw [← neg_sub, neg_inj]
    rw [e, U, circulantGraph_adj]
    refine and_congr_right fun _ => ?_
    simp only [signed, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, n]
    generalize x - y = p, y - x = q
    tauto

/-- **One layer.** `b` and `c` generate the group, neither of them alone, and `r` makes two tours.
Three cycles share out the edges, and the first has all the steps `r` but two. -/
theorem exists_kept_two_tours {T : Type u} [AddCommGroup T] [Finite T] [DecidableEq T] {r b c : T}
    (h : SixSteps r b c) (top : AddSubgroup.closure {b, c} = ⊤)
    (hr : (AddSubgroup.zmultiples r).index = 2) (b1 : (AddSubgroup.zmultiples b).index ≠ 1)
    (c1 : (AddSubgroup.zmultiples c).index ≠ 1)
    (h22 : ¬ ((AddSubgroup.zmultiples b).index = 2 ∧ (AddSubgroup.zmultiples c).index = 2))
    (size : Nat.card T ≠ 12) : ∃ C u v, Kept C r b c {u, v} := by
  obtain ⟨φ, hφ⟩ := IndexTwo.exists_hom_of_index_two hr
  have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  -- one of the two steps leads from one tour of `r` to the other
  have cross : IndexTwo.HasCross b c r φ := by
    rcases two (φ b) with pb | pb
    · rcases two (φ c) with pc | pc
      · have le : AddSubgroup.closure {b, c} ≤ AddSubgroup.zmultiples r := by
          rw [AddSubgroup.closure_le]
          rintro x (rfl | rfl)
          exacts [(hφ _).1 pb, (hφ _).1 pc]
        rw [top, top_le_iff] at le
        rw [le, AddSubgroup.index_top] at hr
        omega
      · exact (IndexTwo.exists_cross ⟨h.a2, h.c2, h.b2, h.ac, h.ab, h.bc.symm, h.ac', h.ab', by
          rw [add_comm]; exact h.bc'⟩ (by rwa [Set.pair_comm]) hφ (fun h => h22 h.symm) c1
          (fun _ => size) pc).symm
    · exact IndexTwo.exists_cross h top hφ h22 b1 (fun _ => size) pb
  obtain ⟨K₁, K₂, K₃, u, v, ⟨e₁, e₂, e₃⟩, ⟨d₁₂, d₁₃, d₂₃⟩, U, ⟨c₁, c₂, c₃⟩, keep⟩ :=
    cross.exists_tours ((hφ r).2 (AddSubgroup.mem_zmultiples r)) (fun x => (hφ x).1) h.a2 h.ab h.ac
      h.ab' h.ac'
  refine ⟨_, u, v, kept_of_three e₁ e₂ e₃ d₁₂ d₁₃ d₂₃ U c₁ c₂ c₃ fun x hx => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  exact keep x hx.1 hx.2

/-- A few places to avoid: a start from which `m` steps `r`, and the same row shifted by `s`,
avoid them. -/
theorem exists_start {T : Type u} [AddCommGroup T] [Finite T] [DecidableEq T] (r s : T)
    (X : Finset T) {m : ℕ} (size : X.card * (m + m) < Nat.card T) :
    ∃ t₀, ∀ i < m, t₀ + i • r ∉ X ∧ t₀ + s + i • r ∉ X := by
  have := Fintype.ofFinite T
  by_contra no
  push Not at no
  let g : T → Finset T := fun z =>
    (Finset.range m).image (fun i => z - i • r) ∪ (Finset.range m).image fun i => z - s - i • r
  have cg : ∀ z ∈ X, (g z).card ≤ m + m := fun z _ =>
    (Finset.card_union_le _ _).trans (add_le_add (Finset.card_image_le.trans (by simp))
      (Finset.card_image_le.trans (by simp)))
  have sub : (Finset.univ : Finset T) ⊆ X.biUnion g := by
    intro t _
    obtain ⟨i, hi, h⟩ := no t
    by_cases h1 : t + i • r ∈ X
    · exact Finset.mem_biUnion.2 ⟨_, h1, Finset.mem_union_left _
        (Finset.mem_image.2 ⟨i, by simpa using hi, by abel⟩)⟩
    · exact Finset.mem_biUnion.2 ⟨_, h h1, Finset.mem_union_right _
        (Finset.mem_image.2 ⟨i, by simpa using hi, by abel⟩)⟩
  have h1 := (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul _ _ _ cg)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
  omega

/-- **A step that makes two tours of each layer.** A step `a` with an odd number `n` of tours, 3 or
more; two steps `b` and `c` that generate a subgroup `H` of index 2 or more, neither of them alone,
and are not multiples of `a`; and a step `r` that generates half of `H`. The graph of the four
splits into four Hamilton cycles if `H` has `6 n` elements or more, and `3 n + 26` or more if its
index is not 2. The case where `b` alone and `c` alone generate half of `H` too is left out. -/
theorem isHamiltonDecomposableInto_of_two_tours_group {A : Type u} [AddCommGroup A] [Finite A]
    {a r b c : A} {H : AddSubgroup A} (hr : (AddSubgroup.zmultiples r).index = 2 * H.index)
    (rH : r ∈ H) (hH : AddSubgroup.closure {b, c} = H) (h : SixSteps r b c)
    (hg : AddSubgroup.closure (insert a {r, b, c}) = ⊤) (two : 2 ≤ H.index)
    (n3 : 3 ≤ (AddSubgroup.zmultiples a).index) (odd : Odd (AddSubgroup.zmultiples a).index)
    (hb : b ∉ AddSubgroup.zmultiples a) (hc : c ∉ AddSubgroup.zmultiples a)
    (b1 : (AddSubgroup.zmultiples b).index ≠ H.index)
    (c1 : (AddSubgroup.zmultiples c).index ≠ H.index)
    (h22 : ¬ ((AddSubgroup.zmultiples b).index = 2 * H.index ∧
      (AddSubgroup.zmultiples c).index = 2 * H.index))
    (size : 6 * (AddSubgroup.zmultiples a).index ≤ Nat.card H)
    (size' : H.index = 2 ∨ 3 * (AddSubgroup.zmultiples a).index + 26 ≤ Nat.card H) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a {r, b, c})) 4 := by
  classical
  have LH : ∀ {t}, t ∈ ({b, c} : Set A) → t ∈ H := fun h => hH ▸ AddSubgroup.subset_closure h
  let r' : H := ⟨r, rH⟩
  let b' : H := ⟨b, LH (by simp)⟩
  let c' : H := ⟨c, LH (by simp)⟩
  let s : H := ⟨H.index • a, H.nsmul_index_mem a⟩
  have H0 : 0 < H.index := by omega
  -- the numbers of tours inside the layer
  have inside : ∀ y : H, (AddSubgroup.zmultiples y).index * H.index =
      (AddSubgroup.zmultiples (y : A)).index := fun y => by
    have le : AddSubgroup.zmultiples (y : A) ≤ H := by
      rw [AddSubgroup.zmultiples_le]; exact y.2
    have h1 : AddSubgroup.zmultiples y = (AddSubgroup.zmultiples (y : A)).addSubgroupOf H := by
      refine AddSubgroup.map_injective H.subtype_injective ?_
      rw [AddMonoidHom.map_zmultiples, AddSubgroup.addSubgroupOf_map_subtype, inf_eq_left.2 le]
      rfl
    rw [h1]
    exact AddSubgroup.relIndex_mul_index le
  have ir : (AddSubgroup.zmultiples r').index = 2 :=
    Nat.eq_of_mul_eq_mul_right H0 ((inside r').trans hr)
  have top : AddSubgroup.closure {b', c'} = ⊤ := by
    refine AddSubgroup.map_injective H.subtype_injective ?_
    rw [AddMonoidHom.map_closure, ← AddMonoidHom.range_eq_map, AddSubgroup.range_subtype]
    refine Eq.trans ?_ hH
    simp [b', c']
  have six : SixSteps r' b' c' := by
    have ne : ∀ {x y : H}, (x : A) + y ≠ 0 → x + y ≠ 0 := fun h h' => h (congrArg Subtype.val h')
    have ne' : ∀ {x y : H}, (x : A) ≠ y → x ≠ y := fun h h' => h (congrArg Subtype.val h')
    exact ⟨ne h.a2, ne h.b2, ne h.c2, ne' h.ab, ne' h.ac, ne' h.bc, ne h.ab', ne h.ac', ne h.bc'⟩
  obtain ⟨C, u, v, K⟩ := exists_kept_two_tours six top ir
    (fun e => b1 (by rw [← inside b', e, one_mul]))
    (fun e => c1 (by rw [← inside c', e, one_mul]))
    (fun e => h22 ⟨by rw [← inside b', e.1], by rw [← inside c', e.2]⟩) (by omega)
  have hH' : AddSubgroup.closure {r, b, c} = H := by
    refine le_antisymm ?_ (hH ▸ AddSubgroup.closure_mono (Set.subset_insert _ _))
    rw [AddSubgroup.closure_le, Set.insert_subset_iff]
    exact ⟨rH, fun t ht => LH ht⟩
  have two' : ({u, v} : Finset H).card ≤ 2 := Finset.card_le_two
  refine isHamiltonDecomposableInto_of_kept_group (r := r') (b := b') (c := c') (s := s) hH' hg two
    ⟨six.a2, six.b2, six.ab, six.ab'⟩ ⟨six.a2, six.c2, six.ac, six.ac'⟩
    ⟨six.b2, six.c2, six.bc, six.bc'⟩ n3 odd hb hc size size' rfl K (by omega) (fun t => ?_)
    (exists_start r' s _ ((Nat.mul_le_mul_right _ two').trans_lt (by omega)))
  -- the steps `r` reach all classes modulo `s`, since the number of these is odd
  have is : (AddSubgroup.zmultiples s).index = (AddSubgroup.zmultiples a).index := by
    refine index_zmultiples_index_nsmul ?_ s rfl
    rw [eq_top_iff, ← hg, AddSubgroup.closure_le, Set.insert_subset_iff]
    exact ⟨AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples a), fun t ht =>
      AddSubgroup.mem_sup_right (hH' ▸ AddSubgroup.subset_closure ht)⟩
  have all : AddSubgroup.zmultiples r' ⊔ AddSubgroup.zmultiples s = ⊤ := by
    refine AddSubgroup.index_eq_one.1 (Nat.eq_one_of_dvd_coprimes (a := 2)
      (b := (AddSubgroup.zmultiples s).index) ?_ ?_ ?_)
    · rw [is]; exact Nat.coprime_two_left.2 odd
    · exact ir ▸ AddSubgroup.index_dvd_of_le le_sup_left
    · exact AddSubgroup.index_dvd_of_le le_sup_right
  obtain ⟨x, hx, y, hy, rfl⟩ := AddSubgroup.mem_sup.1 (all.ge (AddSubgroup.mem_top t))
  obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
  exact ⟨j, by simpa using hy⟩

end LayerStages
