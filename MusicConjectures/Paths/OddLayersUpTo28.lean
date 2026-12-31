module

public import MusicConjectures.Paths.EightNeighboursSmallLayers
public import MusicConjectures.Paths.ThreeLayersUpTo28
public import MusicConjectures.Paths.OddLayersPair2x6
public import MusicConjectures.Paths.OddLayersPair2x8
public import MusicConjectures.Paths.OddLayersPair2x10
public import MusicConjectures.Paths.OddLayersPair2x12
public import MusicConjectures.Paths.OddLayersPair2x14
public import MusicConjectures.Paths.OddLayersPair2x2x4
public import MusicConjectures.Paths.OddLayersPair2x2x6
public import MusicConjectures.Paths.OddLayersPair3x6
public import MusicConjectures.Paths.OddLayersPair4x4

/-!
# Eight neighbours, layers of 28 places or fewer: no case left out for parity

`ThreeLayersUpTo28.lean` settles the layers of 28 places or fewer that are not cyclic, but for one
case: an odd number of layers, and a subgroup of index 2 that holds the last step and none of the
six others. The certificates of `OddLayersGroup.lean` settle that case, for the nine groups of 28
elements or fewer that are not cyclic, have a subgroup of index 2 and six elements or more that are
not their own opposite (`OddLayersPair2x6.lean` and the eight other files).

* `LayerStages.exists_addEquiv_prod_zmod`: a finite commutative group with fewer than 32 elements is
  cyclic or a product of two, three or four note clocks, in the order of their sizes.
* `LayerStages.settlesOddLayer_or_isAddCyclic`: with 28 elements or fewer it is cyclic, or the
  certificates settle the case that parity left out.
* **`EightSteps.isHamiltonDecomposableInto_of_small_layers`**: eight neighbours, where six of them
  generate a subgroup `H` of 28 elements or fewer and of index `m ≥ 2`; none of the six is its own
  opposite. If the multiples of the last step `y` have an index of at most `3 m - 2`, there are four
  Hamilton cycles.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Layers

/-- **A finite commutative group with fewer than 32 elements** is cyclic or a product of two, three
or four note clocks, in the order of their sizes. -/
theorem exists_addEquiv_prod_zmod {T : Type*} [AddCommGroup T] [Finite T]
    (h : Nat.card T < 32) : IsAddCyclic T ∨
      (∃ a b, 2 ≤ a ∧ a ≤ b ∧ a * b = Nat.card T ∧ Nonempty (T ≃+ ZMod a × ZMod b)) ∨
      (∃ a b c, 2 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ a * (b * c) = Nat.card T ∧
        Nonempty (T ≃+ ZMod a × ZMod b × ZMod c)) ∨
      ∃ a b c d, 2 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * (b * (c * d)) = Nat.card T ∧
        Nonempty (T ≃+ ZMod a × ZMod b × ZMod c × ZMod d) := by
  classical
  obtain ⟨ι, hι, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' T
  -- a product of note clocks, in the order of their sizes
  obtain ⟨k, hk⟩ : ∃ k, k = Fintype.card ι := ⟨_, rfl⟩
  let σ₀ : ι ≃ Fin k := Fintype.equivFinOfCardEq hk.symm
  let σ : ι ≃ Fin k := σ₀.trans (Tuple.sort (n ∘ σ₀.symm)).symm
  let m : Fin k → ℕ := fun j => n (σ.symm j)
  have mono : Monotone m := Tuple.monotone_sort (n ∘ σ₀.symm)
  let e₂ : ((i : ι) → ZMod (n i)) ≃+ ((j : Fin k) → ZMod (m j)) :=
    { toEquiv := Equiv.piCongrLeft' (fun i => ZMod (n i)) σ
      map_add' := fun _ _ => rfl }
  let f : T ≃+ ((j : Fin k) → ZMod (m j)) :=
    (e.trans (DirectSum.linearEquivFunOnFintype ℕ ι fun i => ZMod (n i)).toAddEquiv).trans e₂
  have two : ∀ j, 2 ≤ m j := fun j => hn _
  have eq : Nat.card T = ∏ j, m j := by
    rw [Nat.card_congr f.toEquiv, Nat.card_pi]
    simp only [Nat.card_zmod]
  clear_value f
  clear e₂
  clear_value m
  have k4 : k ≤ 4 := by
    have h1 : 2 ^ k ≤ ∏ j, m j := by
      simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin k => 2) (g := m)
        fun j _ => two j
    by_contra lt
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 5 ≤ k by omega)
    omega
  -- a map to a product of the same size that loses nothing is one to one and onto
  have iso : ∀ {U : Type} [AddCommGroup U] [Finite U] (g : ((j : Fin k) → ZMod (m j)) →+ U),
      Function.Injective g → Nat.card U = ∏ j, m j → Nonempty (T ≃+ U) := by
    intro U _ _ g inj hU
    exact ⟨f.trans (AddEquiv.ofBijective g
      (inj.bijective_of_nat_card_le (by rw [hU, Nat.card_pi]; simp only [Nat.card_zmod, le_refl])))⟩
  have pos : ∀ j, NeZero (m j) := fun j => ⟨by have := two j; omega⟩
  obtain rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  · have : Subsingleton T := f.toEquiv.subsingleton
    exact Or.inl inferInstance
  · obtain ⟨g⟩ := iso (Pi.evalAddMonoidHom _ 0) (fun u v h => by
      funext j
      rw [Subsingleton.elim j 0]
      exact h) (by simp)
    exact Or.inl (isAddCyclic_of_surjective g.symm g.symm.surjective)
  · rw [Fin.prod_univ_two] at eq
    refine Or.inr (Or.inl ⟨m 0, m 1, two 0, mono (by decide), eq.symm,
      iso ((Pi.evalAddMonoidHom _ 0).prod (Pi.evalAddMonoidHom _ 1)) (fun u v h => ?_)
        (by simp [Fin.prod_univ_two])⟩)
    funext j
    have h := Prod.ext_iff.1 h
    fin_cases j
    exacts [h.1, h.2]
  · rw [Fin.prod_univ_three, mul_assoc] at eq
    refine Or.inr (Or.inr (Or.inl ⟨m 0, m 1, m 2, two 0, mono (by decide), mono (by decide),
      eq.symm, iso ((Pi.evalAddMonoidHom _ 0).prod
        ((Pi.evalAddMonoidHom _ 1).prod (Pi.evalAddMonoidHom _ 2))) (fun u v h => ?_)
        (by simp [Fin.prod_univ_three, mul_assoc])⟩))
    funext j
    have h := Prod.ext_iff.1 h
    have h' := Prod.ext_iff.1 h.2
    fin_cases j
    exacts [h.1, h'.1, h'.2]
  · rw [Fin.prod_univ_four, mul_assoc, mul_assoc] at eq
    refine Or.inr (Or.inr (Or.inr ⟨m 0, m 1, m 2, m 3, two 0, mono (by decide), mono (by decide),
      mono (by decide), eq.symm, iso ((Pi.evalAddMonoidHom _ 0).prod
        ((Pi.evalAddMonoidHom _ 1).prod ((Pi.evalAddMonoidHom _ 2).prod
          (Pi.evalAddMonoidHom _ 3)))) (fun u v h => ?_)
        (by simp [Fin.prod_univ_four, mul_assoc])⟩))
    funext j
    have h := Prod.ext_iff.1 h
    have h' := Prod.ext_iff.1 h.2
    have h'' := Prod.ext_iff.1 h'.2
    fin_cases j
    exacts [h.1, h'.1, h''.1, h''.2]

/-- The certificates settle the case that parity left out, or the group is cyclic. -/
def SettledOdd (T : Type*) [AddCommGroup T] : Prop := SettlesOddLayer T ∨ IsAddCyclic T

theorem SettledOdd.of_addEquiv {T T' : Type*} [AddCommGroup T] [AddCommGroup T'] (f : T ≃+ T')
    (h : SettledOdd T') : SettledOdd T := by
  rcases h with h | h
  · exact Or.inl (h.of_addEquiv f)
  · exact Or.inr (isAddCyclic_of_surjective f.symm f.symm.surjective)

theorem settledOdd_two {a b : ℕ} (h2 : 2 ≤ a) (hab : a ≤ b) (le : a * b ≤ 28) :
    SettledOdd (ZMod a × ZMod b) := by
  have h5 : a ≤ 5 := by
    by_contra h
    have := Nat.mul_le_mul (show 6 ≤ a by omega) (show 6 ≤ b by omega)
    omega
  have h14 : b ≤ 14 := by
    have := Nat.mul_le_mul_right b h2
    omega
  interval_cases a <;> interval_cases b <;> first
    | exact absurd le (by decide)
    | exact Or.inr (isAddCyclic_of_surjective
        (ZMod.chineseRemainder (by decide : Nat.Coprime _ _)).toAddEquiv
        (ZMod.chineseRemainder (by decide : Nat.Coprime _ _)).surjective)
    | exact Or.inl settlesOddLayer_2_6
    | exact Or.inl settlesOddLayer_2_8
    | exact Or.inl settlesOddLayer_2_10
    | exact Or.inl settlesOddLayer_2_12
    | exact Or.inl settlesOddLayer_2_14
    | exact Or.inl settlesOddLayer_3_6
    | exact Or.inl settlesOddLayer_4_4
    | exact Or.inl (settlesOddLayer_of_few (by decide))
    | exact Or.inl (settlesOddLayer_of_odd_card
        (by simp only [Nat.card_prod, Nat.card_zmod]; decide))
    | exact Or.inl (settlesOddLayer_2_12.of_addEquiv
        ((AddEquiv.prodCongr (AddEquiv.refl (ZMod 4))
          (ZMod.chineseRemainder (show Nat.Coprime 2 3 by decide)).toAddEquiv).trans
        ((AddEquiv.prodAssoc (M := ZMod 4) (N := ZMod 2) (P := ZMod 3)).symm.trans
        ((AddEquiv.prodCongr AddEquiv.prodComm (AddEquiv.refl (ZMod 3))).trans
        ((AddEquiv.prodAssoc (M := ZMod 2) (N := ZMod 4) (P := ZMod 3)).trans
        (AddEquiv.prodCongr (AddEquiv.refl (ZMod 2))
          (ZMod.chineseRemainder (show Nat.Coprime 4 3 by decide)).symm.toAddEquiv))))))

theorem settledOdd_three {a b c : ℕ} (h2 : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (le : a * (b * c) ≤ 28) : SettledOdd (ZMod a × ZMod b × ZMod c) := by
  have h1 := Nat.mul_le_mul_right (b * c) h2
  have h3 := Nat.mul_le_mul hab (Nat.mul_le_mul_left b (hab.trans hbc))
  have hb : b ≤ 3 := by
    by_contra h
    have := Nat.mul_le_mul (show 4 ≤ b by omega) (show 4 ≤ c by omega)
    omega
  have hc : c ≤ 7 := by
    have := Nat.mul_le_mul_right c (h2.trans hab)
    omega
  have ha : a ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> first
    | exact absurd le (by decide)
    | exact Or.inl settlesOddLayer_2_2_4
    | exact Or.inl settlesOddLayer_2_2_6
    | exact Or.inl (settlesOddLayer_of_few (by decide))
    | exact Or.inl (settlesOddLayer_of_odd_card
        (by simp only [Nat.card_prod, Nat.card_zmod]; decide))
    | exact Or.inl (settlesOddLayer_2_6.of_addEquiv (AddEquiv.prodCongr (AddEquiv.refl _)
        (ZMod.chineseRemainder (show Nat.Coprime 2 3 by decide)).symm.toAddEquiv))
    | exact Or.inl (settlesOddLayer_2_10.of_addEquiv (AddEquiv.prodCongr (AddEquiv.refl _)
        (ZMod.chineseRemainder (show Nat.Coprime 2 5 by decide)).symm.toAddEquiv))
    | exact Or.inl (settlesOddLayer_2_14.of_addEquiv (AddEquiv.prodCongr (AddEquiv.refl _)
        (ZMod.chineseRemainder (show Nat.Coprime 2 7 by decide)).symm.toAddEquiv))
    | exact Or.inl (settlesOddLayer_2_12.of_addEquiv (AddEquiv.prodCongr (AddEquiv.refl _)
        (ZMod.chineseRemainder (show Nat.Coprime 3 4 by decide)).symm.toAddEquiv))
    | exact Or.inl (settlesOddLayer_3_6.of_addEquiv ((AddEquiv.prodAssoc (M := ZMod 2)
        (N := ZMod 3) (P := ZMod 3)).symm.trans (AddEquiv.prodComm.trans
          (AddEquiv.prodCongr (AddEquiv.refl _)
            (ZMod.chineseRemainder (show Nat.Coprime 2 3 by decide)).symm.toAddEquiv))))

theorem settledOdd_four {a b c d : ℕ} (h2 : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (le : a * (b * (c * d)) ≤ 28) : SettledOdd (ZMod a × ZMod b × ZMod c × ZMod d) := by
  have hb := h2.trans hab
  have hc := hb.trans hbc
  have hd := hc.trans hcd
  have h1 : 2 * (2 * (2 * d)) ≤ a * (b * (c * d)) :=
    Nat.mul_le_mul h2 (Nat.mul_le_mul hb (Nat.mul_le_mul_right d hc))
  have h3 : 2 * (2 * (c * 2)) ≤ a * (b * (c * d)) :=
    Nat.mul_le_mul h2 (Nat.mul_le_mul hb (Nat.mul_le_mul_left c hd))
  have h4 : 2 * (b * (2 * 2)) ≤ a * (b * (c * d)) :=
    Nat.mul_le_mul h2 (Nat.mul_le_mul_left b (Nat.mul_le_mul hc hd))
  have h5 : a * (2 * (2 * 2)) ≤ a * (b * (c * d)) :=
    Nat.mul_le_mul_left a (Nat.mul_le_mul hb (Nat.mul_le_mul hc hd))
  have ha' : a ≤ 3 := by omega
  have hb' : b ≤ 3 := by omega
  have hc' : c ≤ 3 := by omega
  have hd' : d ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> first
    | exact absurd le (by decide)
    | exact Or.inl (settlesOddLayer_of_few (by decide))
    | exact Or.inl (settlesOddLayer_2_2_6.of_addEquiv (AddEquiv.prodCongr (AddEquiv.refl _)
        (AddEquiv.prodCongr (AddEquiv.refl _)
          (ZMod.chineseRemainder (show Nat.Coprime 2 3 by decide)).symm.toAddEquiv)))

/-- **A finite commutative group with 28 elements or fewer is cyclic, or the certificates settle
the case that parity left out.** -/
theorem settlesOddLayer_or_isAddCyclic {T : Type*} [AddCommGroup T] [Finite T]
    (h : Nat.card T ≤ 28) : SettlesOddLayer T ∨ IsAddCyclic T := by
  rcases exists_addEquiv_prod_zmod (T := T) (by omega) with cyc | ⟨a, b, h2, hab, e, ⟨f⟩⟩ |
    ⟨a, b, c, h2, hab, hbc, e, ⟨f⟩⟩ | ⟨a, b, c, d, h2, hab, hbc, hcd, e, ⟨f⟩⟩
  · exact Or.inr cyc
  · exact (settledOdd_two h2 hab (e ▸ h)).of_addEquiv f
  · exact (settledOdd_three h2 hab hbc (e ▸ h)).of_addEquiv f
  · exact (settledOdd_four h2 hab hbc hcd (e ▸ h)).of_addEquiv f

/-- **Eight neighbours, small layers that are not cyclic**, in any finite commutative group: no
case is left out for parity. -/
theorem isHamiltonDecomposableInto_of_small_layers_not_cyclic {A : Type*} [AddCommGroup A]
    [Finite A] {a : A} {L : Finset A} (six : L.card = 6) (own : ∀ x ∈ L, x + x ≠ 0)
    (neg : ∀ x ∈ L, -x ∈ L) {H : AddSubgroup A} (hH : AddSubgroup.closure (L : Set A) = H)
    (hg : AddSubgroup.closure (insert a (L : Set A)) = ⊤) (hN : Nat.card H ≤ 28)
    (nc : ¬ IsAddCyclic H) (top : H.index ≠ 1)
    (few : (AddSubgroup.zmultiples a).index ≤ 3 * H.index - 2) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a (L : Set A))) 4 := by
  by_cases par : Odd H.index → ∀ K : AddSubgroup A, K.index = 2 → a ∈ K → ∃ t ∈ L, t ∈ K
  · exact isHamiltonDecomposableInto_of_layers_not_cyclic six own neg hH hg hN nc top few par
  rw [Classical.not_imp] at par
  obtain ⟨ox, par⟩ := par
  obtain ⟨K, par⟩ := not_forall.1 par
  rw [Classical.not_imp] at par
  obtain ⟨K2, par⟩ := par
  rw [Classical.not_imp] at par
  obtain ⟨aK, par⟩ := par
  have out : ∀ t ∈ L, t ∉ K := fun t ht hK => par ⟨t, ht, hK⟩
  have memH : ∀ x ∈ L, x ∈ H := fun x hx => hH ▸ AddSubgroup.subset_closure hx
  have odd := (settlesOddLayer_or_isAddCyclic hN).resolve_right nc
  refine isHamiltonDecomposableInto_of_six_in_layers six own neg hH hg top
    fun s L' hs hL' index six' neg' own' gen' => odd s L' H.index (K.addSubgroupOf H) six' neg'
      own' gen' ?_ ox (by rw [index]; exact few) ?_ ?_ ?_
  · have := Nat.odd_iff.1 ox
    omega
  · have d : K.relIndex H ∣ 2 := K2 ▸ AddSubgroup.relIndex_dvd_index_of_normal K H
    rcases (Nat.dvd_prime Nat.prime_two).1 d with e | e
    · obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < L.card)
      exact absurd (AddSubgroup.relIndex_eq_one.1 e (memH t ht)) (out t ht)
    · exact e
  · exact AddSubgroup.mem_addSubgroupOf.2 (hs ▸ K.nsmul_mem aK _)
  · exact fun t ht hK => out _ ((hL' t).1 ht) (AddSubgroup.mem_addSubgroupOf.1 hK)

end LayerStages

namespace EightSteps

open SimpleGraph PaperLib.SimpleGraph

variable {A : Type*} [AddCommGroup A] [Finite A]

/-- **Eight neighbours, the six other steps generate a subgroup of 28 elements or fewer**, of index
`m ≥ 2`; none of the six is its own opposite. If the multiples of `y` have an index of at most
`3 m - 2`, the graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_small_layers [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y : A} (hy : y ∈ S) (ne : y ≠ -y)
    (own : ∀ x ∈ S \ {y, -y}, x + x ≠ 0)
    (size : Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)) ≤ 28)
    (top : AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A) ≠ ⊤)
    (few : (AddSubgroup.zmultiples y).index ≤
      3 * (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index - 2) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  by_cases cyclic : IsAddCyclic (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A))
  · exact isHamiltonDecomposableInto_of_few_notes eight zero neg gen hy ne cyclic size top few
  obtain ⟨six, -, negL, -⟩ := rest eight zero neg hy ne
  rw [circulantGraph_sdiff_pair zero hy (neg y hy)]
  exact LayerStages.isHamiltonDecomposableInto_of_small_layers_not_cyclic six own negL rfl
    (closure_insert_rest gen y) size cyclic (mt AddSubgroup.index_eq_one.1 top) few

end EightSteps
