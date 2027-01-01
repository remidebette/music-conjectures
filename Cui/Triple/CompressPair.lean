module

public import Cui.Triple.Restrict

/-!
# Compress a square character array

The input is vanishing of actual complex masks on the lifted row differences.
This forces both maps to be injective. In particular, the column projection
is not assumed to preserve the spectrum.
-/

@[expose] public section

namespace TriplePriority
open Finset ZMod AddChar

/-- A proposed row map and a quotient map on columns yield a genuine
spectral pair if all lifted differences vanish on the original columns. -/
theorem compress_pair {N K p : ℕ} [NeZero N] [NeZero K]
    {A B : Finset (ZMod N)} (hN : N = p*K) (hsize : A.card = B.card)
    (f : ZMod N → ZMod K)
    (hz : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → mask B (multipleEmbedding hN (f x - f y)) = 0) :
    let π := ZMod.castHom (show K ∣ N by rw [hN]; exact dvd_mul_left _ _) (ZMod K)
    Set.InjOn f (A : Set (ZMod N)) ∧ Set.InjOn π (B : Set (ZMod N)) ∧
      SpectralPair (A.image f) (B.image π) := by
  have hd : K ∣ N := by rw [hN]; exact dvd_mul_left _ _
  let π := ZMod.castHom hd (ZMod K)
  let g := fun x => multipleEmbedding hN (f x)
  have hg : Set.InjOn g (A : Set (ZMod N)) := by
    intro x hx y hy he
    by_contra hne
    have hb : (B.card : ℂ) ≠ 0 := by
      exact_mod_cast (show 0 < B.card from hsize ▸ card_pos.mpr ⟨x,hx⟩).ne'
    have h := hz x hx y hy hne
    rw [map_sub, show multipleEmbedding hN (f x) = multipleEmbedding hN (f y) from he,
      sub_self] at h
    exact hb (by simpa [mask] using h)
  have hf : Set.InjOn f (A : Set (ZMod N)) :=
    fun _ hx _ hy he => hg hx hy (congrArg (multipleEmbedding hN) he)
  have hs : SpectralPair B (A.image g) := by
    refine ⟨by rw [card_image_of_injOn hg,hsize], ?_⟩
    intro x hx y hy hne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    have h := hz u hu v hv (fun he => hne (congrArg g he))
    rw [map_sub] at h
    exact h
  have hi : Set.InjOn π (B : Set (ZMod N)) := by
    intro x hx y hy he
    by_contra hne
    have h := hs.symm.2 _ hx _ hy hne
    have ho (z) (hz' : z ∈ A.image g) : stdAddChar (z * (x-y)) = 1 := by
      obtain ⟨w,_,rfl⟩ := mem_image.mp hz'
      change stdAddChar ((p : ZMod N) * residueRep N (f w) * (x-y)) = 1
      rw [mul_assoc, ← stdAddChar_quotient hN hd, map_mul, map_sub,
        show ZMod.castHom hd (ZMod K) x = ZMod.castHom hd (ZMod K) y from he,
        sub_self, mul_zero, map_zero_eq_one]
    rw [sum_congr rfl ho, sum_const, nsmul_eq_mul, mul_one, card_image_of_injOn hg, hsize] at h
    exact (show (B.card : ℂ) ≠ 0 by exact_mod_cast (card_pos.mpr ⟨x,hx⟩).ne') h
  refine ⟨hf,hi,SpectralPair.symm ?_⟩
  change SpectralPair (B.image π) (A.image f)
  refine ⟨by rw [card_image_of_injOn hi, card_image_of_injOn hf,hsize], ?_⟩
  intro x hx y hy hne
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  change mask (B.image π) (f u - f v) = 0
  have he := mask_quotient hN hd B hi (residueRep N (f u - f v))
  rw [cast_residueRep] at he
  exact he.trans (hz u hu v hv (fun h => hne (congrArg f h)))

end TriplePriority
