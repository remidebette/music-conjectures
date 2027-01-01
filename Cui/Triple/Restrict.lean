module

public import Cui.Triple.ProjectCommon

/-!
# Restriction from a multiple of the modulus

The spectral partner A is sent into the subgroup of multiples of k. A fixed
spectrum B is lifted using its least nonnegative representatives. The shared
complement upstairs pulls back along the subgroup embedding.
-/

@[expose] public section

namespace TriplePriority

open ZMod Finset AddChar

variable {M N k : ℕ} [NeZero M] [NeZero N]

/-- Lift a residue by its least nonnegative representative. -/
def residueRep (N : ℕ) (x : ZMod M) : ZMod N := (x.val : ZMod N)

omit [NeZero N] in
theorem cast_residueRep (hMN : M ∣ N) (x : ZMod M) :
    ZMod.castHom hMN (ZMod M) (residueRep N x) = x := by
  rw [residueRep, map_natCast, ZMod.natCast_zmod_val]

omit [NeZero N] in
theorem residueRep_injective (hMN : M ∣ N) :
    Function.Injective (residueRep N : ZMod M → ZMod N) :=
  Function.LeftInverse.injective (cast_residueRep hMN)

theorem stdAddChar_multiple (hN : N = k * M) (x : ZMod M) :
    stdAddChar ((k : ZMod N) * residueRep N x) = stdAddChar x := by
  have hMN : M ∣ N := by rw [hN]; exact dvd_mul_left _ _
  rw [← stdAddChar_quotient hN hMN, cast_residueRep]

/-- Multiplication by the index is an additive embedding, even if the
index and the smaller modulus have a common factor. -/
def multipleEmbedding (hN : N = k * M) : ZMod M →+ ZMod N where
  toFun x := (k : ZMod N) * residueRep N x
  map_zero' := by simp [residueRep]
  map_add' x y := by
    apply ZMod.injective_stdAddChar
    rw [stdAddChar_multiple hN, map_add_eq_mul, map_add_eq_mul,
      stdAddChar_multiple hN, stdAddChar_multiple hN]

theorem multipleEmbedding_injective (hN : N = k * M) :
    Function.Injective (multipleEmbedding hN) := by
  intro x y h
  apply ZMod.injective_stdAddChar
  rw [← stdAddChar_multiple hN x, ← stdAddChar_multiple hN y]
  exact congrArg stdAddChar h

theorem multipleEmbedding_pairing (hN : N = k * M) (x u v : ZMod M) :
    stdAddChar (multipleEmbedding hN x * (residueRep N u - residueRep N v)) =
      stdAddChar (x * (u - v)) := by
  have hMN : M ∣ N := by rw [hN]; exact dvd_mul_left _ _
  change stdAddChar ((k : ZMod N) * residueRep N x * (residueRep N u - residueRep N v)) = _
  rw [mul_assoc, ← stdAddChar_quotient hN hMN, map_mul, map_sub,
    cast_residueRep, cast_residueRep, cast_residueRep]

theorem spectralPair_of_multiple (hN : N = k * M) {A B : Finset (ZMod M)}
    (hs : SpectralPair A B) :
    SpectralPair (A.image (multipleEmbedding hN)) (B.image (residueRep N)) := by
  have hMN : M ∣ N := by rw [hN]; exact dvd_mul_left _ _
  have hi := multipleEmbedding_injective hN
  have hj := residueRep_injective hMN
  refine ⟨?_, ?_⟩
  · rw [card_image_of_injective _ hi, card_image_of_injective _ hj, hs.1]
  · intro u hu v hv hne
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
    rw [Finset.sum_image hi.injOn]
    simp only [multipleEmbedding_pairing]
    exact hs.2 _ ha _ hb (fun he => hne (congrArg (residueRep N) he))

/-- A common complement theorem at a multiple implies it for the original
modulus. Both the lifted spectrum and the pullback map are independent of A. -/
theorem common_of_multiple {m : ℕ} (hN : N = k * M) (hc : CommonAt N m) :
    CommonAt M m := by
  have hMN : M ∣ N := by rw [hN]; exact dvd_mul_left _ _
  intro B hB
  have hB' : (B.image (residueRep N)).card = m :=
    (card_image_of_injective _ (residueRep_injective hMN)).trans hB
  obtain ⟨T, hT⟩ := hc (B.image (residueRep N)) hB'
  refine ⟨multipleEmbedding hN ⁻¹' T, fun A hA hs => ?_⟩
  have hi := multipleEmbedding_injective hN
  have hA' : (A.image (multipleEmbedding hN)).card = m :=
    (card_image_of_injective _ hi).trans hA
  apply lift_tiles (multipleEmbedding hN) A T hi.injOn
  have ht := hT _ hA' (spectralPair_of_multiple hN hs)
  rw [coe_image] at ht
  exact ht

end TriplePriority
