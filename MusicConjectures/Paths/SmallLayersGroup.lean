module

public import MusicConjectures.Paths.SmallLayers
public import MusicConjectures.Paths.SmallLayersEven
public import MusicConjectures.Paths.SmallLayersPair

/-!
# Six neighbours, small cyclic layers in any finite commutative group

`SmallLayers.lean` settles layers of 5 to 16 places by certificates that the kernel checks, for the
steps of a note clock. The certificates speak of the layer only, so they serve whenever the layer is
cyclic, whatever the group.

**`LayerStages.isHamiltonDecomposableInto_of_small_layers`**: `a` and `e` generate a finite
commutative group, and `e` has order `N`, from 5 to 16. The steps are `a`, `p e` and `q e`. The
multiples of `e` are one layer of `x ≥ 3`, and `x a = r e`. The steps `a` alone make `gcd r N`
tours, from 2 to `2 x - 1`. Then there are three Hamilton cycles, unless parity stands in the way:
`N` even, `p` and `q` odd, `r` and `x` even.

**`LayerStages.isHamiltonDecomposableInto_of_small_layers_even`**: that last case, unless `x a = 0`.

**`LayerStages.isHamiltonDecomposableInto_of_pair_layers`**: layers that are not cyclic, with 8, 12,
16 or 20 places, unless `2 x a = 0`.

When the steps `a` make one tour, `a` generates the group (`DeanSix.lean`). The preprint of Q. Peng
and P. Wu (December 2026, zenodo.25071137), unconfirmed, claims these cases.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph ColourSwitch

/-- **Six neighbours, small cyclic layers**, in any finite commutative group. -/
theorem isHamiltonDecomposableInto_of_small_layers {A : Type*} [AddCommGroup A] [Finite A]
    {a e : A} {N p q x r : ℕ} (he : addOrderOf e = N) (hA : Nat.card A = x * N)
    (gen : AddSubgroup.closure {a, e} = ⊤) (ha : x • a = r • e) (hx : 3 ≤ x) (hN : N ≤ 16)
    (hp : 0 < p) (hpq : p < q) (hq : 2 * q < N) (hg : Nat.gcd (Nat.gcd p q) N = 1)
    (h2 : 2 ≤ Nat.gcd r N) (h : Nat.gcd r N ≤ 2 * x - 1)
    (par : ¬ (Even N ∧ Odd p ∧ Odd q ∧ Even r ∧ Even x)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, p • e, q • e}) 3 := by
  have a0 : a ≠ 0 := by
    rintro rfl
    have h1 : AddSubgroup.zmultiples e = ⊤ := by
      rw [← gen, AddSubgroup.closure_insert_zero, AddSubgroup.zmultiples_eq_closure]
    have h3 : Nat.card A = N := by
      rw [← he, ← Nat.card_zmultiples, h1, AddSubgroup.card_top]
    rw [h3] at hA
    nlinarith
  obtain ⟨ψ⟩ := exists_iso_of_order he hA gen ha hp hpq hq (by omega) a0
  exact (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1
    (settles_le (by omega) hN p q r x hx hp hpq hq hg h2 h par)

/-- The certificates of `SmallLayersEven.lean` together. -/
theorem settlesEven_le {N : ℕ} (h : 8 ≤ N) (h' : N ≤ 16) (h2 : Even N) : SettlesEven N := by
  rw [Nat.even_iff] at h2
  interval_cases N <;> try omega
  exacts [settlesEven_8, settlesEven_10, settlesEven_12, settlesEven_14, settlesEven_16]

/-- **Six neighbours, an even number of small cyclic layers**, in any finite commutative group,
where parity asks for one exchange more: `N` from 8 to 16 even, `p` and `q` odd, `r` even. -/
theorem isHamiltonDecomposableInto_of_small_layers_even {A : Type*} [AddCommGroup A] [Finite A]
    {a e : A} {N p q x r : ℕ} (he : addOrderOf e = N) (hA : Nat.card A = x * N)
    (gen : AddSubgroup.closure {a, e} = ⊤) (ha : x • a = r • e) (hx : 3 ≤ x) (hN : N ≤ 16)
    (hp : 0 < p) (hpq : p < q) (hq : 2 * q < N) (hg : Nat.gcd (Nat.gcd p q) N = 1)
    (h : Nat.gcd r N ≤ 2 * x - 1) (hN2 : Even N) (hx2 : Even x) (op : Odd p) (oq : Odd q)
    (er : Even r) (nr : ¬ N ∣ r) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, p • e, q • e}) 3 := by
  have a0 : a ≠ 0 := by
    rintro rfl
    have h1 : AddSubgroup.zmultiples e = ⊤ := by
      rw [← gen, AddSubgroup.closure_insert_zero, AddSubgroup.zmultiples_eq_closure]
    have h3 : Nat.card A = N := by
      rw [← he, ← Nat.card_zmultiples, h1, AddSubgroup.card_top]
    rw [h3] at hA
    nlinarith
  obtain ⟨ψ⟩ := exists_iso_of_order he hA gen ha hp hpq hq (by omega) a0
  exact (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1
    (settlesEven_le (by rw [Nat.odd_iff] at op oq; rw [Nat.even_iff] at hN2; omega) hN hN2
      p q r x hx hx2 hp hpq hq hg op oq er nr h)

/-- **Six neighbours, small layers that are not cyclic.** `a`, `b`, `c` generate a finite
commutative group. `b` and `c` reach a subgroup `H` with `x ≥ 3` classes, that is a product
`ZMod k × ZMod M` for one of five choices of `k` and `M`. If `x a` is not its own opposite, there
are three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_pair_layers {A : Type*} [AddCommGroup A] [Finite A]
    {a b c : A} {H : AddSubgroup A} (st : Steps b c) (hH : AddSubgroup.closure {b, c} = H)
    (hg : AddSubgroup.closure {a, b, c} = ⊤) (hx : 3 ≤ H.index) {k M : ℕ}
    (hkM : (k, M) ∈ [(2, 4), (2, 6), (2, 8), (4, 4), (2, 10)]) (φ : H ≃+ ZMod k × ZMod M)
    (ha : H.index • a + H.index • a ≠ 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
  obtain ⟨b', c', s, -, -, es, st', cl, -, ⟨ψ⟩⟩ := exists_layers st hH hg (by omega)
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1 ?_
  obtain ⟨χ⟩ := exists_iso_addEquiv (x := H.index) φ (p := b') (q := c') (s := s) (Or.inl rfl)
    (Or.inl rfl) rfl
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff χ).2 ?_
  have ne : ∀ {u v : H}, u + v ≠ 0 → φ u + φ v ≠ 0 := fun h h' => h (by
    rw [← map_add] at h'; exact (map_eq_zero_iff φ φ.injective).1 h')
  have settles : SettlesPair k M := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hkM
    rcases hkM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [settlesPair_2_4, settlesPair_2_6, settlesPair_2_8, settlesPair_4_4, settlesPair_2_10]
  refine settles _ _ _ _ hx ⟨ne st'.left, ne st'.right, fun h => st'.ne (φ.injective h),
    ne st'.ne_neg⟩ ?_ (ne fun h => ha ?_)
  · have h := congrArg (AddSubgroup.map φ.toAddMonoidHom) cl
    rw [AddMonoidHom.map_closure, Set.image_pair,
      AddSubgroup.map_top_of_surjective _ φ.surjective] at h
    exact h
  · have h := congrArg Subtype.val h
    simpa [es] using h

end LayerStages
