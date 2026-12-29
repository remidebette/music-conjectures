module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import MusicConjectures.Paths.IndexTwoEven
public import MusicConjectures.Paths.EvenNoteClock

/-!
# A step of index two in any finite commutative group

* `LayerStages.isHamiltonDecomposableInto_of_isAddCyclic`: six neighbours in any finite cyclic
  group, from the theorem on note clocks (`EvenNoteClock.lean`).
* **`IndexTwo.isHamiltonDecomposableInto_of_index_two`**: `±s`, `±a`, `±b` are six different
  elements of a finite commutative group, the multiples of `s` have index 2, and `a` and `b`
  generate the group. Then the graph of the three steps splits into three Hamilton cycles, unless
  the multiples of `a` and those of `b` have index 2 as well.

The second is the Main result p. 3229 of E. E. Westlund, *Hamilton decompositions of certain
6-regular Cayley graphs on Abelian groups with a cyclic subgroup of index two*, Discrete Math. 312
(2012) 3228–3235, but for the case left out; the proof is ours (`IndexTwo.lean`,
`IndexTwoColumns.lean`, `IndexTwoRows.lean`, `IndexTwoEven.lean`). In a cyclic group the
first theorem is used.
-/

@[expose] public section

open SimpleGraph ColourSwitch WindowTours

variable {A : Type*} [AddCommGroup A] [Finite A] {a b s : A}

/-- **Six neighbours in a finite cyclic group.** -/
theorem LayerStages.isHamiltonDecomposableInto_of_isAddCyclic [IsAddCyclic A] (h : SixSteps s a b)
    (hg : AddSubgroup.closure {s, a, b} = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, a, b}) 3 := by
  have : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
  let e : A ≃+ ZMod (Nat.card A) := (zmodAddCyclicAddEquiv ‹_›).symm
  have ne0 : ∀ {x y : A}, x + y ≠ 0 → e x + e y ≠ 0 := fun h h' =>
    h (e.injective (by rw [map_add, h', map_zero]))
  have six : SixSteps (e s) (e a) (e b) := ⟨ne0 h.a2, ne0 h.b2, ne0 h.c2, e.injective.ne h.ab,
    e.injective.ne h.ac, e.injective.ne h.bc, ne0 h.ab', ne0 h.ac', ne0 h.bc'⟩
  have gen : AddSubgroup.closure {e s, e a, e b} = ⊤ := by
    have := congrArg (AddSubgroup.map e.toAddMonoidHom) hg
    rw [AddMonoidHom.map_closure, AddSubgroup.map_top_of_surjective _ e.surjective] at this
    simpa [Set.image_insert_eq] using this
  let i : circulantGraph {s, a, b} ≃g circulantGraph {e s, e a, e b} := ⟨e.toEquiv, by
    intro x y
    simp only [circulantGraph_adj, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ← map_sub,
      Set.mem_insert_iff, Set.mem_singleton_iff, e.injective.eq_iff]⟩
  exact (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff i).2
    (isHamiltonDecomposableInto_of_sixSteps six gen)

namespace IndexTwo

omit [Finite A] in
/-- A homomorphism to `ZMod 2` that is 0 on `a` and 1 on `b`: `a` makes an even number of tours. -/
theorem even_index {ρ : A →+ ZMod 2} (ha : ρ a = 0) (hb : ρ b = 1) :
    Even (AddSubgroup.zmultiples a).index := by
  have le : AddSubgroup.zmultiples a ≤ ρ.ker := by
    rw [AddSubgroup.zmultiples_le]; exact ha
  have sur : Function.Surjective ρ := by
    have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    intro z
    rcases two z with rfl | rfl
    exacts [⟨0, map_zero ρ⟩, ⟨b, hb⟩]
  have : ρ.ker.index = 2 := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 sur, AddSubgroup.card_top, Nat.card_zmod]
  exact even_iff_two_dvd.2 (this ▸ AddSubgroup.index_dvd_of_le le)

omit [Finite A] in
/-- A subgroup of index 2 is the kernel of a homomorphism to `ZMod 2`. -/
theorem exists_hom_of_index_two {K : AddSubgroup A} (h : K.index = 2) :
    ∃ φ : A →+ ZMod 2, ∀ x, φ x = 0 ↔ x ∈ K := by
  classical
  refine ⟨AddMonoidHom.mk' (fun x => if x ∈ K then 0 else 1) fun x y => ?_, fun x => ?_⟩
  · have := AddSubgroup.add_mem_iff_of_index_two h (a := x) (b := y)
    by_cases h1 : x ∈ K <;> by_cases h2 : y ∈ K <;> simp [this, h1, h2]
    decide
  · simp

/-- Twelve elements, a step of index 2 and one of index 3: the group is cyclic. -/
theorem isAddCyclic_of_twelve (hA : Nat.card A = 12) (hs : (AddSubgroup.zmultiples s).index = 2)
    (ha : (AddSubgroup.zmultiples a).index = 3) : IsAddCyclic A := by
  have h1 := AddSubgroup.card_mul_index (AddSubgroup.zmultiples s)
  have h2 := AddSubgroup.card_mul_index (AddSubgroup.zmultiples a)
  rw [hs, hA, Nat.card_zmultiples] at h1
  rw [ha, hA, Nat.card_zmultiples] at h2
  have o1 : addOrderOf (2 • s) = 3 := by
    rw [addOrderOf_nsmul, show addOrderOf s = 6 by omega]; norm_num
  have o2 : addOrderOf a = 4 := by omega
  refine isAddCyclic_of_addOrderOf_eq_card (a + 2 • s) ?_
  rw [(AddCommute.all a (2 • s)).addOrderOf_add_eq_mul_addOrderOf_of_coprime
    (by rw [o1, o2]; decide), o1, o2, hA]

/-- The exchange exists when the group is not cyclic; `a` is not a multiple of `s`. -/
theorem exists_cross {φ : A →+ ZMod 2} (h : SixSteps s a b)
    (hab : AddSubgroup.closure {a, b} = ⊤) (hs : ∀ x, φ x = 0 ↔ x ∈ AddSubgroup.zmultiples s)
    (h22 : ¬ ((AddSubgroup.zmultiples a).index = 2 ∧ (AddSubgroup.zmultiples b).index = 2))
    (hc : ¬ IsAddCyclic A) (pa : φ a = 1) :
    HasCross a b s φ := by
  have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have o2 : (1 : ZMod 2) + 1 = 0 := by decide
  have st : Steps a b := ⟨h.b2, h.c2, h.bc, h.bc'⟩
  have φs : φ s = 0 := (hs s).2 (AddSubgroup.mem_zmultiples s)
  -- if `a` makes an even number of tours, so does `b`, and the other way round
  have both : ∀ {a b : A}, AddSubgroup.closure {a, b} = ⊤ → Steps a b → φ a = 1 → φ b = 1 →
      Even (AddSubgroup.zmultiples a).index → Even (AddSubgroup.zmultiples b).index := by
    intro a b hab st pa pb ea
    obtain ⟨L, H, c, G, hI⟩ := exists_grid_index st hab
    rw [hI] at ea
    obtain ⟨κ, ka, kb⟩ := exists_parity G (Nat.even_iff.1 ea)
    exact even_index (ρ := φ + κ) (b := a) (by rw [AddMonoidHom.add_apply, pb, kb, o2])
      (by rw [AddMonoidHom.add_apply, pa, ka, add_zero])
  have hba : AddSubgroup.closure {b, a} = ⊤ := by rwa [Set.pair_comm]
  rcases Nat.even_or_odd (AddSubgroup.zmultiples a).index with ea | oa
  · have eb : Even (AddSubgroup.zmultiples b).index := by
      rcases two (φ b) with pb | pb
      exacts [even_index pb pa, both hab st pa pb ea]
    refine hasCross_of_even st hab pa φs (fun x => (hs x).1) h.ac h.ac' ea eb ?_
    have n1 : (AddSubgroup.zmultiples a).index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
    have n2 : (AddSubgroup.zmultiples b).index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
    rw [Nat.even_iff] at ea eb
    omega
  · have a1 : (AddSubgroup.zmultiples a).index ≠ 1 := fun h1 => hc
      ⟨a, fun x => show x ∈ AddSubgroup.zmultiples a by
        rw [AddSubgroup.index_eq_one.1 h1]; exact AddSubgroup.mem_top x⟩
    rcases two (φ b) with pb | pb
    · refine hasCross_of_one st hab pa pb φs (fun x => (hs x).1) oa a1 fun h12 => hc ?_
      have i2 : (AddSubgroup.zmultiples s).index = 2 := by
        have k : φ.ker = AddSubgroup.zmultiples s := by
          ext x; rw [AddMonoidHom.mem_ker]; exact hs x
        have sur : Function.Surjective φ := fun z => by
          rcases two z with rfl | rfl
          exacts [⟨0, map_zero φ⟩, ⟨a, pa⟩]
        rw [← k, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 sur, AddSubgroup.card_top,
          Nat.card_zmod]
      have d : (AddSubgroup.zmultiples a).index ∣ 12 := h12 ▸ AddSubgroup.index_dvd_card _
      have le := Nat.le_of_dvd (by norm_num) d
      refine isAddCyclic_of_twelve h12 i2 (a := a) ?_
      generalize (AddSubgroup.zmultiples a).index = i at *
      obtain ⟨j, rfl⟩ := oa
      have : j ≤ 5 := by omega
      interval_cases j <;> omega
    · refine hasCross_of_both st hab oa ?_ pa pb s
      by_contra hb
      exact Nat.not_even_iff_odd.2 oa (both hba st.symm pb pa (Nat.not_odd_iff_even.1 hb))

/-- **A step of index two.** Six different elements `±s`, `±a`, `±b` of a finite commutative group;
`s` alone makes two tours, `a` and `b` generate the group. Then there are three Hamilton cycles,
unless `a` alone and `b` alone make two tours each. -/
theorem isHamiltonDecomposableInto_of_index_two (h : SixSteps s a b)
    (hab : AddSubgroup.closure {a, b} = ⊤) (hs : (AddSubgroup.zmultiples s).index = 2)
    (h22 : ¬ ((AddSubgroup.zmultiples a).index = 2 ∧ (AddSubgroup.zmultiples b).index = 2)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, a, b}) 3 := by
  by_cases hc : IsAddCyclic A
  · exact LayerStages.isHamiltonDecomposableInto_of_isAddCyclic h
      (top_le_iff.1 (hab ▸ AddSubgroup.closure_mono (Set.subset_insert _ _)))
  have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  obtain ⟨φ, hφ⟩ := exists_hom_of_index_two hs
  have fin : ∀ {a b : A}, HasCross a b s φ → SixSteps s a b →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, a, b}) 3 := fun hx h =>
    hx.isHamiltonDecomposableInto ((hφ s).2 (AddSubgroup.mem_zmultiples s)) (fun x => (hφ x).1)
      h.a2 h.ab h.ac h.ab' h.ac'
  have h' : SixSteps s b a := ⟨h.a2, h.c2, h.b2, h.ac, h.ab, h.bc.symm, h.ac', h.ab', by
    rw [add_comm]; exact h.bc'⟩
  rcases two (φ a) with pa | pa
  · rcases two (φ b) with pb | pb
    · -- `a` and `b` cannot both be multiples of `s`
      have le : AddSubgroup.closure {a, b} ≤ AddSubgroup.zmultiples s := by
        rw [AddSubgroup.closure_le]
        rintro x (rfl | rfl)
        exacts [(hφ _).1 pa, (hφ _).1 pb]
      rw [hab, top_le_iff] at le
      rw [le, AddSubgroup.index_top] at hs
      omega
    · rw [Set.pair_comm]
      exact fin (exists_cross h' (by rwa [Set.pair_comm]) hφ (fun h => h22 h.symm) hc pb) h'
  · exact fin (exists_cross h hab hφ h22 hc pa) h

end IndexTwo
