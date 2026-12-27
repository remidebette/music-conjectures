module

public import MusicConjectures.Chords.BCIPSL

/-!
# The groups of Lie type from one published theorem (interim)

What is left of the conjecture, after `BCIPSL.lean`, is the statement `SimplePrimeOnce T n` for the
simple groups `T` of Lie type other than `PSL(d, q)`. Here it is replaced, but for six groups, by
one published theorem, stated as a hypothesis (`MaximumOrderBound`): four times the order of an
automorphism of `T` is less than the index of each proper subgroup of `T`.

*Proof* (`simplePrimeOnce_of_orderOf_lt_index`). Let `G` be 2-transitive on `n` points, with a full
cycle `c` and `T` as normal subgroup with trivial centraliser. Then `T` is transitive, so `n` is the
index of the stabiliser of a point in `T`, and `c` acts on `T` as an automorphism of order `n`.

This file is interim: the hypothesis is to be replaced by proofs, family by family, as for
`PSL(d, q)`. The proof of the theorem uses the classification of finite simple groups, the known
least indices of the proper subgroups, and computer calculations for small groups.

S. Guest, J. Morris, C. E. Praeger and P. Spiga, *On the maximum orders of elements of finite almost
simple groups and primitive permutation groups*, Trans. Amer. Math. Soc. 367 (2015), 7665–7694,
Theorem 1.2 and Table 1.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open TauCeti

/-- If the order of each automorphism of `T` is less than the index of each proper subgroup, then no
2-transitive group with `T` as normal subgroup with trivial centraliser has a full cycle. -/
theorem simplePrimeOnce_of_orderOf_lt_index {T : Type} [Group T] {n : ℕ} (hn : 1 < n)
    (h : ∀ (φ : MulAut T) (H : Subgroup T), H ≠ ⊤ → orderOf φ < H.index) : SimplePrimeOnce T n := by
  intro X _ _ G S h2 ⟨c, hc, hcyc⟩ hS hcent ⟨e⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact .inl fun g _ => Subsingleton.elim 1 g ▸ one_mem G
  exfalso
  have hcard : Nat.card X = n := hcyc.card_eq
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  have : MulAction.IsPreprimitive G X := MulAction.isPreprimitive_of_is_two_pretransitive h2
  have hne : (⟨c, hc⟩ : G) ≠ 1 := fun h0 => by
    have h1 : c = 1 := congrArg Subtype.val h0
    have := Nat.dvd_one.1 ((hcyc.free (Classical.arbitrary X) 1).1 (by rw [h1]; rfl))
    omega
  have hS0 : S ≠ ⊥ := fun h0 => hne (Subgroup.mem_bot.1 (hcent ▸
    Subgroup.mem_centralizer_iff.2 fun g hg => by
      rw [h0] at hg
      rw [Subgroup.mem_bot.1 hg, one_mul, mul_one]))
  have : MulAction.IsPretransitive S X :=
    MulAction.IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot S hS0
  obtain ⟨φ, hφ, -⟩ := exists_hom_mulAut S hcent e
  let x : X := Classical.arbitrary X
  have hord : orderOf (φ ⟨c, hc⟩) = n := by
    rw [orderOf_injective φ hφ, ← Subgroup.orderOf_coe]
    exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hcyc.pow_eq_one)
      ((hcyc.free x _).1 (by rw [pow_orderOf_eq_one]; rfl))
  have hidx : ((MulAction.stabilizer S x).map e.toMonoidHom).index = n := by
    rw [← hcard, ← MulAction.index_stabilizer_of_transitive (G := S) x]
    exact Subgroup.index_map_equiv _ e
  have h1 := h (φ ⟨c, hc⟩) ((MulAction.stabilizer S x).map e.toMonoidHom) fun h0 => by
    rw [h0, Subgroup.index_top] at hidx
    omega
  omega

/-- The groups of Lie type, other than `PSL(d, q)`, that are exceptions in the theorem of S. Guest,
J. Morris, C. E. Praeger and P. Spiga: `PSU(3, 3)`, `PSU(3, 5)`, `PSU(4, 2)` (which is
`PSp(4, 3)`), `PSU(4, 3)`, `PSp(6, 2)` and `PSp(8, 2)`, in the names of Tau Ceti's list. -/
def IsMaximumOrderException : LieTypeIndex → Prop
  | .twistedA r q => (r = 2 ∧ (q.card = 3 ∨ q.card = 5)) ∨ (r = 3 ∧ (q.card = 2 ∨ q.card = 3))
  | .B r q => (r = 3 ∨ r = 4) ∧ q.card = 2
  | _ => False

/-- **The theorem of S. Guest, J. Morris, C. E. Praeger and P. Spiga** (a hypothesis), for the
simple groups of Lie type other than `PSL(d, q)` and the six exceptions: four times the order of an
automorphism is less than the index of each proper subgroup. -/
def MaximumOrderBound : Prop :=
  ∀ i : ValidLieTypeIndex, (∀ r q, i.1 ≠ .A r q) → ¬ IsMaximumOrderException i.1 →
    ∀ (φ : MulAut i.Group) (H : Subgroup i.Group), H ≠ ⊤ → 4 * orderOf φ < H.index

/-- **The whole conjecture from the classification of finite simple groups, the orders of the
sporadic groups, the bound of A. Maróti, the theorem of S. Guest, J. Morris, C. E. Praeger and
P. Spiga, and the statement on six groups.** -/
theorem bciNoteClockConjecture_of_maximumOrderBound (hC : ClassificationStatement.{0})
    (hO : SporadicOrders) (hB : TwoTransitiveOrderBound) (hM : MaximumOrderBound)
    (hE : ∀ n, AlmostSquarefree n → ¬ n.Prime → 4 < n → ∀ i : ValidLieTypeIndex,
      IsMaximumOrderException i.1 → SimplePrimeOnce i.Group n) : BCINoteClockConjecture :=
  bciNoteClockConjecture_of_lie_ne_A hC hO hB fun n hn hp h4 i hi => by
    by_cases hx : IsMaximumOrderException i.1
    · exact hE n hn hp h4 i hx
    exact simplePrimeOnce_of_orderOf_lt_index (by omega) fun φ H hH => by
      have := hM i hi hx φ H hH
      omega

end OrbitCover.Squarefree
