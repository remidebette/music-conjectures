module

public import MusicConjectures.Paths.SymmetricChords
public import MusicConjectures.Paths.SymmetricTetrads
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Chords of a prime number of notes: from normal transpositions to one affine map

Two steps towards the conjecture of `SymmetricChords.lean`, for chords `S` of a prime number `p` of
notes on `n` notes. The rest of the argument rests on published classifications and is written in
`notes/problems/symmetric-chords.md`; it is not formalised.

* `IsAffineHomogeneous.isAffineOrbit` : if affine maps that keep the chord carry any of its notes to
  any other, then one affine map goes round all its notes. This is where `p` prime is used (Cauchy's
  theorem); on 12 notes it fails for the four-note chord `{0, 3, 4, 7}`.
* `NormalizesTranspositions.carries` : a symmetry of the graph that turns transpositions into
  transpositions, and fixes a transposition of the chord, is an affine map that keeps the chord.
* `isAffineOrbit_of_normalizes` : so if such symmetries carry one note of the chord to every other,
  the chord has the affine reason of the conjecture.
-/

@[expose] public section

namespace SymmetricChords

open SimpleGraph SimpleGraph.CyclicHaar

variable {n : ℕ}

/-- The permutations of the notes of `S` made by affine maps. -/
def affinePerms (S : Set (ZMod n)) : Subgroup (Equiv.Perm S) where
  carrier := {σ | ∃ (r : (ZMod n)ˣ) (t : ZMod n), ∀ x : S, (σ x : ZMod n) = r * x + t}
  one_mem' := ⟨1, 0, fun x => by simp⟩
  mul_mem' := by
    rintro σ τ ⟨r, t, h⟩ ⟨r', t', h'⟩
    exact ⟨r * r', r * t' + t, fun x => by
      rw [Equiv.Perm.mul_apply, h, h']; push_cast; ring⟩
  inv_mem' := by
    rintro σ ⟨r, t, h⟩
    refine ⟨r⁻¹, -((r⁻¹ : (ZMod n)ˣ) * t), fun x => ?_⟩
    have := h (σ⁻¹ x)
    rw [show σ (σ⁻¹ x) = x from Equiv.apply_symm_apply σ x] at this
    rw [this]
    linear_combination -((σ⁻¹ x : S) : ZMod n) * r.inv_mul

/-- **For a prime number of notes**, when affine maps carry any note of the chord to any other, one
affine map goes round them all. -/
theorem IsAffineHomogeneous.isAffineOrbit [NeZero n] {S : Set (ZMod n)}
    (hp : S.ncard.Prime) (h : IsAffineHomogeneous S) : IsAffineOrbit S := by
  classical
  have : Fintype S := Fintype.ofFinite S
  have hcard : Fintype.card S = S.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hne : S.Nonempty := Set.nonempty_of_ncard_ne_zero hp.ne_zero
  obtain ⟨a, ha⟩ := hne
  -- the group is transitive, so its order is a multiple of the number of notes
  have htrans : MulAction.orbit (affinePerms S) (⟨a, ha⟩ : S) = Set.univ := by
    refine Set.eq_univ_of_forall fun ⟨b, hb⟩ => ?_
    obtain ⟨r, t, hab, hS⟩ := h a ha b hb
    have hinj : Function.Injective fun x : S => (⟨r * x + t, (hS x).mp x.2⟩ : S) := fun x y hxy =>
      Subtype.ext (r.isUnit.mul_left_cancel (add_right_cancel (congrArg Subtype.val hxy)))
    exact ⟨⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), r, t, fun x => rfl⟩,
      Subtype.ext hab⟩
  have hdvd : Fintype.card S ∣ Fintype.card (affinePerms S) := by
    have e := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (affinePerms S) (⟨a, ha⟩ : S)
    rw [← e, ← Nat.card_eq_fintype_card (α := MulAction.orbit _ _), htrans, Nat.card_univ,
      Nat.card_eq_fintype_card]
    exact Dvd.intro _ rfl
  have hp' : (Fintype.card S).Prime := hcard ▸ hp
  have : Fact (Fintype.card S).Prime := ⟨hp'⟩
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card (Fintype.card S) hdvd
  obtain ⟨r, t, hrt⟩ := σ.2
  have hord : orderOf (σ : Equiv.Perm S) = Fintype.card S := by rw [Subgroup.orderOf_coe, hσ]
  have hcyc := Equiv.Perm.isCycle_of_prime_order'' hp' hord
  have hsupp : (σ : Equiv.Perm S).supportFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [← hcyc.orderOf, hord])
  have hmove : ∀ x : S, (σ : Equiv.Perm S) x ≠ x := fun x =>
    Equiv.Perm.mem_supportFinset_iff.mp (hsupp ▸ Finset.mem_univ x)
  have iter : ∀ i : ℕ, (fun x => (r : ZMod n) * x + t)^[i] a =
      (((σ : Equiv.Perm S) ^ i) ⟨a, ha⟩ : S) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih, pow_succ', Equiv.Perm.mul_apply, hrt]
  refine ⟨r, t, a, Set.Subset.antisymm (fun b hb => ?_) ?_⟩
  · obtain ⟨i, hi⟩ := hcyc.exists_pow_eq (hmove ⟨a, ha⟩) (hmove ⟨b, hb⟩)
    exact ⟨i, (iter i).trans (congrArg Subtype.val hi)⟩
  · rintro _ ⟨i, rfl⟩
    exact (iter i).symm.subst (motive := (· ∈ S)) (Subtype.property _)

/-- A symmetry that turns the transposition by one step into a transposition. -/
def NormalizesTranspositions {S : Set (ZMod n)} (φ : cyclicHaar S ≃g cyclicHaar S) : Prop :=
  ∃ u : ZMod n, ∀ v, φ (Sum.map (· + 1) (· + 1) v) = Sum.map (· + u) (· + u) (φ v)

/-- Such a symmetry, when it fixes the chord on `0`, is an affine map that keeps the chord. -/
theorem NormalizesTranspositions.carries [NeZero n] {S : Set (ZMod n)}
    {φ : cyclicHaar S ≃g cyclicHaar S} (h : NormalizesTranspositions φ) {a b : ZMod n}
    (h0 : φ (.inl 0) = .inl 0) (hab : φ (.inr a) = .inr b) : Carries S a b := by
  obtain ⟨u, hu⟩ := h
  have left : ∀ i : ℕ, φ (.inl (i : ZMod n)) = .inl (u * i) := by
    intro i
    induction i with
    | zero => simpa using h0
    | succ i ih =>
      have := hu (.inl (i : ZMod n))
      rw [ih] at this
      simpa [mul_add] using this
  have right : ∀ i : ℕ, φ (.inr (a + i)) = .inr (b + u * i) := by
    intro i
    induction i with
    | zero => simpa using hab
    | succ i ih =>
      have := hu (.inr (a + i))
      rw [ih] at this
      simpa [mul_add, add_assoc] using this
  have left' : ∀ x : ZMod n, φ (.inl x) = .inl (u * x) := fun x => by
    simpa using left x.val
  have right' : ∀ y : ZMod n, φ (.inr y) = .inr (u * y + (b - u * a)) := fun y => by
    have := right (y - a).val
    rw [ZMod.natCast_zmod_val, add_sub_cancel] at this
    rw [this]; congr 1; ring
  -- `u` is invertible, since the symmetry is a bijection
  have hinj : Function.Injective fun x : ZMod n => u * x := fun x y hxy =>
    Sum.inl_injective (φ.injective (by rw [left', left']; exact congrArg Sum.inl hxy))
  obtain ⟨w, hw⟩ := (Finite.injective_iff_surjective.mp hinj) 1
  refine ⟨Units.mkOfMulEqOne u w hw, b - u * a, by simp, fun x => ?_⟩
  have e := φ.map_rel_iff (a := .inl 0) (b := .inr x)
  rw [left', right'] at e
  simpa [cyclicHaar] using e.symm

/-- **The affine reason of the conjecture** holds as soon as symmetries that turn transpositions
into transpositions, and fix the chord on `0`, carry one of its notes to each of the others. -/
theorem isAffineOrbit_of_normalizes [NeZero n] {S : Set (ZMod n)} (hp : S.ncard.Prime) (a : ZMod n)
    (h : ∀ s ∈ S, ∃ φ : cyclicHaar S ≃g cyclicHaar S,
      φ (.inl 0) = .inl 0 ∧ φ (.inr a) = .inr s ∧ NormalizesTranspositions φ) : IsAffineOrbit S :=
  (isAffineHomogeneous_of_base fun s hs => by
    obtain ⟨φ, h0, h1, h2⟩ := h s hs
    exact h2.carries h0 h1).isAffineOrbit hp

end SymmetricChords
