module

public import Cui.Triple.PrimePower

/-!
# Projecting spectral pairs and pulling back a common complement

The character identity uses the full quotient index. The mask hypothesis
is a complex equality on the original set, at that multiple of each column
difference. Injectivity alone does not establish this hypothesis.
-/

@[expose] public section

namespace TriplePriority

open Finset ZMod

variable {N M : ℕ} [NeZero N] [NeZero M]

/-- Pullback of a quotient character multiplies the frequency by the index. -/
theorem stdAddChar_quotient {k : ℕ} (hN : N = k * M) (hMN : M ∣ N) (x : ZMod N) :
    stdAddChar (ZMod.castHom hMN (ZMod M) x) = stdAddChar ((k : ZMod N) * x) := by
  have hk : (k : ℂ) ≠ 0 := by
    have hk' : k ≠ 0 := fun he => NeZero.ne N (by rw [hN, he, zero_mul])
    exact_mod_cast hk'
  have he : (N : ℂ) = (k : ℂ) * M := by exact_mod_cast hN
  have h (a : ℕ) :
      stdAddChar (ZMod.castHom hMN (ZMod M) (a : ZMod N)) =
        stdAddChar ((k : ZMod N) * (a : ZMod N)) := by
    rw [map_natCast, ← Nat.cast_mul, stdAddChar_apply, stdAddChar_apply,
      toCircle_natCast, toCircle_natCast, Nat.cast_mul, he]
    congr 1
    rw [mul_left_comm _ (k : ℂ), mul_div_mul_left _ _ hk]
  simpa only [ZMod.natCast_zmod_val] using h x.val

/-- For an injective projection, the Fourier sum on the image equals the
Fourier sum at the pulled-back frequency. -/
theorem mask_quotient {k : ℕ} (hN : N = k * M) (hMN : M ∣ N) (A : Finset (ZMod N))
    (hi : Set.InjOn (ZMod.castHom hMN (ZMod M)) (A : Set (ZMod N))) (y : ZMod N) :
    mask (A.image (ZMod.castHom hMN (ZMod M))) (ZMod.castHom hMN (ZMod M) y) =
      mask A ((k : ZMod N) * y) := by
  unfold mask
  rw [Finset.sum_image hi]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← map_mul, stdAddChar_quotient hN hMN, mul_left_comm]

/-- A spectral pair remains a complex spectral pair under projection along a
prime-power kernel if all index-scaled differences are mask zeros. -/
theorem spectralPair_of_quotient_mask {p d : ℕ} {A B : Finset (ZMod N)}
    (hp : p.Prime) (hN : N = p^d * M) (hm : ¬ p ∣ A.card) (hs : SpectralPair A B)
    (hz : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → mask A ((↑(p^d : ℕ) : ZMod N) * (u-v)) = 0) :
    SpectralPair
      (A.image (ZMod.castHom (show M ∣ N by rw [hN]; exact dvd_mul_left _ _) (ZMod M)))
      (B.image (ZMod.castHom (show M ∣ N by rw [hN]; exact dvd_mul_left _ _) (ZMod M))) := by
  have hMN : M ∣ N := by rw [hN]; exact dvd_mul_left _ _
  let π := ZMod.castHom hMN (ZMod M)
  have hi : Set.InjOn π (A : Set (ZMod N)) := spectral_inj hp hN hm hs
  have hj : Set.InjOn π (B : Set (ZMod N)) :=
    spectral_inj hp hN (by rwa [← hs.1]) hs.symm
  change SpectralPair (A.image π) (B.image π)
  refine ⟨?_, ?_⟩
  · rw [card_image_of_injOn hi, card_image_of_injOn hj, hs.1]
  · intro u hu v hv hne
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
    change mask (A.image π) (π a - π b) = 0
    rw [← map_sub, mask_quotient hN hMN A hi]
    exact hz a ha b hb (fun h => hne (congrArg π h))

/-- The same quotient complement works for all partners of a fixed spectrum.
A spectrum with a noninjective projection has no partner. -/
theorem common_of_quotient_mask {p d m : ℕ}
    (hp : p.Prime) (hN : N = p^d * M) (hm : ¬ p ∣ m)
    (hz : ∀ A B : Finset (ZMod N), B.card = m → SpectralPair A B →
      ∀ u ∈ B, ∀ v ∈ B, u ≠ v → mask A ((↑(p^d : ℕ) : ZMod N) * (u-v)) = 0)
    (hc : CommonAt M m) : CommonAt N m := by
  intro B hB
  have hMN : M ∣ N := by rw [hN]; exact dvd_mul_left _ _
  let π := ZMod.castHom hMN (ZMod M)
  by_cases hπ : Set.InjOn π (B : Set (ZMod N))
  · have hB' : (B.image π).card = m := (card_image_of_injOn hπ).trans hB
    obtain ⟨T, hT⟩ := hc (B.image π) hB'
    refine ⟨π ⁻¹' T, fun A hA hs => ?_⟩
    have hm' : ¬ p ∣ A.card := by rwa [hA]
    have hi : Set.InjOn π (A : Set (ZMod N)) := spectral_inj hp hN hm' hs
    apply lift_tiles π.toAddMonoidHom A T hi
    have hA' : (A.image π).card = m := (card_image_of_injOn hi).trans hA
    have ht := hT (A.image π) hA' (spectralPair_of_quotient_mask hp hN hm' hs (hz A B hB hs))
    rw [coe_image] at ht
    exact ht
  · exact ⟨∅, fun A _ hs => (hπ (spectral_inj hp hN (by rwa [hB]) hs.symm)).elim⟩

end TriplePriority
