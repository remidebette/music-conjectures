module

public import KnownResultsPaperLib.Algebra.SchurRing.CyclicDenseOrbit
public import KnownResultsPaperLib.Algebra.SchurRing.CyclicNonDense
public import KnownResultsPaperLib.Algebra.SchurRing.CyclicTrivialSplit
public import PaperLib.Algebra.SchurRing.Traditional

/-!
# Classification of Schur rings over finite cyclic groups

**Every Schur ring over a finite cyclic group in characteristic 0 is trivial, an orbit ring, a
tensor product, or a wedge product** (`Algebra.SchurRing.isTraditional_of_isCyclic`).

The proof splits into three cases:
1. If the ring is dense (every subgroup is an `A`-subgroup), it is an orbit ring or a wedge product
   (`isOrbit_or_isWedgeProduct_of_isDense`).
2. If the ring is not dense and every nontrivial `A`-subgroup contains an `A`-subgroup of prime
   order, it is a wedge product (`isWedgeProduct_of_not_isDense`).
3. Otherwise, a minimal nontrivial `A`-subgroup `H` inside a counterexample has composite order and
   the restriction of `A` to `H` is primitive, hence trivial
   (`isTrivial_of_primitive_of_not_prime`); then `A` is trivial on `H`, so it is trivial, a tensor
   product, or a wedge product (`IsTrivialOn.isTrivial_or_isTensorProduct_or_isWedgeProduct`).

**Sources.** K. H. Leung and S. H. Man, "On Schur rings over cyclic groups, II", J. Algebra 183
(1996) 273–285, Theorem 3.7, pp. 284–285, and "On Schur rings over cyclic groups", Israel J. Math.
106 (1998) 251–267. The Lean rests on PaperLib's Schur rings (`PaperLib/Algebra/SchurRing/`,
release v4.36.0; PaperLib is AI-written and agent-reviewed).
-/

@[expose] public section

namespace Algebra.SchurRing

variable {F G : Type*} [Field F] [CommGroup G]

/-- Restricting `A` to a minimal nontrivial `A`-subgroup gives a primitive Schur ring. -/
theorem isPrimitive_restrict_of_minimal {A : SchurRing F G} {H : Subgroup G}
    (hH : A.IsASubgroup H) (hmin : ∀ J : Subgroup G, J ≤ H → A.IsASubgroup J → J = ⊥ ∨ J = H) :
    (A.restrict hH).IsPrimitive := by
  intro L hL
  have hLH : A.IsASubgroup (L.map H.subtype) := by
    intro g hg x hx
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hg
    change x ∈ (A.basicSet (y : G) : Set G) at hx
    rw [← A.restrict_basicSet hH y] at hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
    exact Subgroup.mem_map.mpr ⟨z, hL y hy hz, rfl⟩
  rcases hmin (L.map H.subtype) (Subgroup.map_subtype_le L) hLH with hbot | htop
  · left
    refine (Subgroup.eq_bot_iff_forall L).mpr fun y hy => ?_
    have hy1 : (y : G) ∈ (⊥ : Subgroup G) := hbot ▸ Subgroup.mem_map.mpr ⟨y, hy, rfl⟩
    exact Subtype.ext (Subgroup.mem_bot.mp hy1)
  · right
    rw [_root_.eq_top_iff]
    intro y _
    have hy1 : (y : G) ∈ L.map H.subtype := by rw [htop]; exact y.2
    obtain ⟨z, hz, hzy⟩ := Subgroup.mem_map.mp hy1
    exact Subtype.ext hzy ▸ hz

/-- If the restriction of `A` to an `A`-subgroup `H` is trivial, then `A` is trivial on `H`. -/
theorem isTrivialOn_of_isTrivial_restrict {A : SchurRing F G} {H : Subgroup G}
    (hH : A.IsASubgroup H) (htriv : (A.restrict hH).IsTrivial) : A.IsTrivialOn H := by
  refine ⟨hH, fun h hh hh1 h' hh' hh'1 => ?_⟩
  have h0 := ((isTrivial_iff (A.restrict hH)).mp htriv).2 ⟨h, hh⟩
    (fun heq => hh1 (congrArg Subtype.val heq)) ⟨h', hh'⟩
  have hmem : (⟨h', hh'⟩ : H) ∈ (A.restrict hH).basicSet ⟨h, hh⟩ :=
    h0.mpr (fun heq => hh'1 (congrArg Subtype.val heq))
  rw [← A.restrict_basicSet hH ⟨h, hh⟩]
  exact Finset.mem_map.mpr ⟨⟨h', hh'⟩, hmem, rfl⟩

/-- **Classification of Schur rings over finite cyclic groups** (Leung and Man): every Schur ring
over a finite cyclic group in characteristic 0 is trivial, an orbit ring, a tensor product, or a
wedge product. -/
theorem isTraditional_of_isCyclic [CharZero F] [Finite G] [IsCyclic G] (A : SchurRing F G) :
    A.IsTraditional := by
  by_cases hdense : A.IsDense
  · rcases isOrbit_or_isWedgeProduct_of_isDense hdense with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  by_cases hprime : ∀ H : Subgroup G, A.IsASubgroup H → H ≠ ⊥ →
      ∃ Q : Subgroup G, Q ≤ H ∧ A.IsASubgroup Q ∧ (Nat.card Q).Prime
  · exact Or.inr (Or.inr (Or.inr (isWedgeProduct_of_not_isDense hdense hprime)))
  push Not at hprime
  obtain ⟨K, hKA, hK1, hKno⟩ := hprime
  obtain ⟨H, ⟨hHK, hHA, hH1⟩, hmin⟩ := Set.Finite.exists_minimalFor
    (fun H : Subgroup G => Nat.card H)
    {H : Subgroup G | H ≤ K ∧ A.IsASubgroup H ∧ H ≠ ⊥} (Set.toFinite _) ⟨K, le_rfl, hKA, hK1⟩
  have hH_min : ∀ J : Subgroup G, J ≤ H → A.IsASubgroup J → J = ⊥ ∨ J = H := by
    intro J hJH hJA
    by_cases hJ1 : J = ⊥
    · exact Or.inl hJ1
    · right
      have hcard := hmin ⟨hJH.trans hHK, hJA, hJ1⟩ (Subgroup.card_le_of_le hJH)
      exact Subgroup.eq_of_le_of_card_ge hJH hcard
  have hH_not_prime : ¬ (Nat.card H).Prime := fun hp => hKno H hHK hHA hp
  have hH_ne_one : Nat.card H ≠ 1 := fun h1 => hH1 (Subgroup.card_eq_one.mp h1)
  have hprim : (A.restrict hHA).IsPrimitive := isPrimitive_restrict_of_minimal hHA hH_min
  have htriv : (A.restrict hHA).IsTrivial :=
    (A.restrict hHA).isTrivial_of_primitive_of_not_prime hprim hH_not_prime hH_ne_one
  have hres : A.IsTrivial ∨ A.IsTensorProduct ∨ A.IsWedgeProduct :=
    (isTrivialOn_of_isTrivial_restrict hHA htriv).isTrivial_or_isTensorProduct_or_isWedgeProduct
      hH1 hH_not_prime
  rcases hres with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

end Algebra.SchurRing
