module

public import MusicConjectures.Paths.EightNeighbours
public import MusicConjectures.Paths.ThreeLayersSmall
public import MusicConjectures.Paths.ThreeLayersPair2x10
public import MusicConjectures.Paths.ThreeLayersPair2x12
public import MusicConjectures.Paths.ThreeLayersPair2x14
public import MusicConjectures.Paths.ThreeLayersPair2x2x6
public import MusicConjectures.Paths.ThreeLayersPair3x3x3
public import MusicConjectures.Paths.ThreeLayersPair3x9
public import MusicConjectures.Paths.ThreeLayersPair5x5

/-!
# Eight neighbours, layers of 28 places or fewer that are not cyclic

`ThreeLayersSmall.lean` settles the layers of 18 places or fewer, in any finite commutative group,
by certificates that the kernel checks. The same certificates are written here for the seven groups
of 19 to 28 elements that are not cyclic: the products of note clocks of sizes 2 and 10, 2 and 12,
2, 2 and 6, 5 and 5, 3 and 9, 3, 3 and 3, 2 and 14 (`ThreeLayersPair2x10.lean` and the six other
files, from the same search).

* `LayerStages.settlesLayer_or_isAddCyclic`: a finite commutative group with 28 elements or fewer is
  cyclic, or the certificates settle it.
* **`EightSteps.isHamiltonDecomposableInto_of_small_not_cyclic`**: eight neighbours, where six of
  them generate a subgroup `H` that is not cyclic, with 28 elements or fewer, of index `m ≥ 2`; none
  of the six is its own opposite. The multiples of the last step `y` have an index of at most
  `3 m - 2`. Then there are four Hamilton cycles, unless parity stands in the way: `m` odd, and a
  subgroup of index 2 that holds `y` and none of the six.

For a cyclic `H` this is `EightSteps.isHamiltonDecomposableInto_of_few_notes`
(`EightNeighboursSmallLayers.lean`).
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Layers

/-- The certificates settle the group, or it is cyclic. -/
def Settled (T : Type*) [AddCommGroup T] : Prop := SettlesLayer T ∨ IsAddCyclic T

theorem Settled.of_addEquiv {T T' : Type*} [AddCommGroup T] [AddCommGroup T'] (f : T ≃+ T')
    (h : Settled T') : Settled T := by
  rcases h with h | h
  · exact Or.inl (h.of_addEquiv f)
  · exact Or.inr (isAddCyclic_of_surjective f.symm f.symm.surjective)

/-- Two note clocks whose sizes have no common divisor are one. -/
theorem settled_coprime {a b : ℕ} (h : Nat.Coprime a b) : Settled (ZMod a × ZMod b) :=
  Or.inr (isAddCyclic_of_surjective (ZMod.chineseRemainder h).toAddEquiv
    (ZMod.chineseRemainder h).surjective)

theorem settled_two {a b : ℕ} (h2 : 2 ≤ a) (hab : a ≤ b) (ge : 19 ≤ a * b) (le : a * b ≤ 28) :
    Settled (ZMod a × ZMod b) := by
  have h5 : a ≤ 5 := by
    by_contra h
    have := Nat.mul_le_mul (show 6 ≤ a by omega) (show 6 ≤ b by omega)
    omega
  have h14 : b ≤ 14 := by
    have := Nat.mul_le_mul_right b h2
    omega
  interval_cases a <;> interval_cases b <;> first
    | exact absurd le (by decide)
    | exact absurd ge (by decide)
    | exact settled_coprime (by decide)
    | exact Or.inl settlesLayer_2_10
    | exact Or.inl settlesLayer_2_12
    | exact Or.inl settlesLayer_2_14
    | exact Or.inl settlesLayer_3_9
    | exact Or.inl settlesLayer_5_5
    | exact Or.inl (settlesLayer_2_12.of_addEquiv
        ((AddEquiv.prodCongr (AddEquiv.refl (ZMod 4))
          (ZMod.chineseRemainder (show Nat.Coprime 2 3 by decide)).toAddEquiv).trans
        ((AddEquiv.prodAssoc (M := ZMod 4) (N := ZMod 2) (P := ZMod 3)).symm.trans
        ((AddEquiv.prodCongr AddEquiv.prodComm (AddEquiv.refl (ZMod 3))).trans
        ((AddEquiv.prodAssoc (M := ZMod 2) (N := ZMod 4) (P := ZMod 3)).trans
        (AddEquiv.prodCongr (AddEquiv.refl (ZMod 2))
          (ZMod.chineseRemainder (show Nat.Coprime 4 3 by decide)).symm.toAddEquiv))))))

theorem settled_three {a b c : ℕ} (h2 : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (ge : 19 ≤ a * (b * c)) (le : a * (b * c) ≤ 28) : Settled (ZMod a × ZMod b × ZMod c) := by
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
    | exact absurd ge (by decide)
    | exact Or.inl settlesLayer_2_2_6
    | exact Or.inl settlesLayer_3_3_3
    | exact Or.inl (settlesLayer_2_10.of_addEquiv (AddEquiv.prodCongr (AddEquiv.refl _)
        (ZMod.chineseRemainder (show Nat.Coprime 2 5 by decide)).symm.toAddEquiv))
    | exact Or.inl (settlesLayer_2_14.of_addEquiv (AddEquiv.prodCongr (AddEquiv.refl _)
        (ZMod.chineseRemainder (show Nat.Coprime 2 7 by decide)).symm.toAddEquiv))
    | exact Or.inl (settlesLayer_2_12.of_addEquiv (AddEquiv.prodCongr (AddEquiv.refl _)
        (ZMod.chineseRemainder (show Nat.Coprime 3 4 by decide)).symm.toAddEquiv))

theorem settled_four {a b c d : ℕ} (h2 : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (ge : 19 ≤ a * (b * (c * d))) (le : a * (b * (c * d)) ≤ 28) :
    Settled (ZMod a × ZMod b × ZMod c × ZMod d) := by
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
    | exact absurd ge (by decide)
    | exact Or.inl (settlesLayer_2_2_6.of_addEquiv (AddEquiv.prodCongr (AddEquiv.refl _)
        (AddEquiv.prodCongr (AddEquiv.refl _)
          (ZMod.chineseRemainder (show Nat.Coprime 2 3 by decide)).symm.toAddEquiv)))

/-- **A finite commutative group with 28 elements or fewer is cyclic, or the certificates settle
it.** -/
theorem settlesLayer_or_isAddCyclic {T : Type*} [AddCommGroup T] [Finite T]
    (h : Nat.card T ≤ 28) : SettlesLayer T ∨ IsAddCyclic T := by
  classical
  rcases Nat.lt_or_ge (Nat.card T) 19 with small | large
  · exact Or.inl (settlesLayer_of_card_le (by omega))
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
  rw [eq] at h large
  change Settled T
  refine Settled.of_addEquiv f ?_
  clear f e₂ eq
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
      Function.Injective g → Nat.card U = ∏ j, m j → Settled U →
        Settled ((j : Fin k) → ZMod (m j)) := by
    intro U _ _ g inj hU done
    exact done.of_addEquiv (AddEquiv.ofBijective g
      (inj.bijective_of_nat_card_le (by rw [hU, Nat.card_pi]; simp only [Nat.card_zmod, le_refl])))
  have pos : ∀ j, NeZero (m j) := fun j => ⟨by have := two j; omega⟩
  obtain rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  · simp at large
  · refine iso (Pi.evalAddMonoidHom _ 0) (fun u v h => ?_) (by simp) (Or.inr inferInstance)
    funext j
    rw [Subsingleton.elim j 0]
    exact h
  · rw [Fin.prod_univ_two] at h large
    refine iso ((Pi.evalAddMonoidHom _ 0).prod (Pi.evalAddMonoidHom _ 1)) (fun u v h => ?_)
      (by simp [Fin.prod_univ_two]) (settled_two (two 0) (mono (by decide)) large h)
    funext j
    have h := Prod.ext_iff.1 h
    fin_cases j
    exacts [h.1, h.2]
  · rw [Fin.prod_univ_three, mul_assoc] at h large
    refine iso ((Pi.evalAddMonoidHom _ 0).prod
      ((Pi.evalAddMonoidHom _ 1).prod (Pi.evalAddMonoidHom _ 2))) (fun u v h => ?_)
      (by simp [Fin.prod_univ_three, mul_assoc])
      (settled_three (two 0) (mono (by decide)) (mono (by decide)) large h)
    funext j
    have h := Prod.ext_iff.1 h
    have h' := Prod.ext_iff.1 h.2
    fin_cases j
    exacts [h.1, h'.1, h'.2]
  · rw [Fin.prod_univ_four, mul_assoc, mul_assoc] at h large
    refine iso ((Pi.evalAddMonoidHom _ 0).prod ((Pi.evalAddMonoidHom _ 1).prod
      ((Pi.evalAddMonoidHom _ 2).prod (Pi.evalAddMonoidHom _ 3)))) (fun u v h => ?_)
      (by simp [Fin.prod_univ_four, mul_assoc])
      (settled_four (two 0) (mono (by decide)) (mono (by decide)) (mono (by decide)) large h)
    funext j
    have h := Prod.ext_iff.1 h
    have h' := Prod.ext_iff.1 h.2
    have h'' := Prod.ext_iff.1 h'.2
    fin_cases j
    exacts [h.1, h'.1, h''.1, h''.2]

/-- **Eight neighbours, small layers that are not cyclic**, in any finite commutative group. -/
theorem isHamiltonDecomposableInto_of_layers_not_cyclic {A : Type*} [AddCommGroup A] [Finite A]
    {a : A} {L : Finset A} (six : L.card = 6) (own : ∀ x ∈ L, x + x ≠ 0) (neg : ∀ x ∈ L, -x ∈ L)
    {H : AddSubgroup A} (hH : AddSubgroup.closure (L : Set A) = H)
    (hg : AddSubgroup.closure (insert a (L : Set A)) = ⊤) (hN : Nat.card H ≤ 28)
    (nc : ¬ IsAddCyclic H) (top : H.index ≠ 1)
    (few : (AddSubgroup.zmultiples a).index ≤ 3 * H.index - 2)
    (par : Odd H.index → ∀ K : AddSubgroup A, K.index = 2 → a ∈ K → ∃ t ∈ L, t ∈ K) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a (L : Set A))) 4 :=
  isHamiltonDecomposableInto_of_settlesShift six own neg hH hg
    (fun s _ => (settlesLayer_or_isAddCyclic hN).resolve_right nc s) top few par

end LayerStages

namespace EightSteps

open SimpleGraph PaperLib.SimpleGraph

variable {A : Type*} [AddCommGroup A] [Finite A]

/-- **Eight neighbours, the six other steps generate a subgroup of 28 elements or fewer that is not
cyclic**, of index `m ≥ 2`; none of the six is its own opposite. The multiples of `y` have an index
of at most `3 m - 2`. If `m` is odd, a subgroup of index 2 that holds `y` holds one of the six too.
The graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_small_not_cyclic [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y : A} (hy : y ∈ S) (ne : y ≠ -y)
    (own : ∀ x ∈ S \ {y, -y}, x + x ≠ 0)
    (size : Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)) ≤ 28)
    (nc : ¬ IsAddCyclic (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)))
    (top : AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A) ≠ ⊤)
    (few : (AddSubgroup.zmultiples y).index ≤
      3 * (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index - 2)
    (par : Odd (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index →
      ∀ K : AddSubgroup A, K.index = 2 → y ∈ K → ∃ t ∈ S \ {y, -y}, t ∈ K) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  obtain ⟨six, -, negL, -⟩ := rest eight zero neg hy ne
  rw [circulantGraph_sdiff_pair zero hy (neg y hy)]
  exact LayerStages.isHamiltonDecomposableInto_of_layers_not_cyclic six own negL rfl
    (closure_insert_rest gen y) size nc (mt AddSubgroup.index_eq_one.1 top) few par

end EightSteps
