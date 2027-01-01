module

public import Cui.Triple.EndDigit
public import Cui.Triple.EndZero
public import Cui.Triple.CompressPair

/-! Removing an inactive end for a fixed spectrum. When the row first
digit is removed, the row map depends on the target, but the quotient
spectrum and the lifted translation set do not. -/

@[expose] public section

namespace TriplePriority
open Finset ZMod
variable {N K p d M m : ℕ} [NeZero N] [NeZero K] {A B : Finset (ZMod N)}

theorem endMap_mask (hs : SpectralPair A B) (hp : p.Prime)
    (he : N=p*K) (hz : EndZero A B p d) (δ : ZMod N → ZMod N)
    (hd : ∀ z, p ∣ (z-δ z).val)
    (hk : ∀ z, (↑(p^d) : ZMod N) * δ z = 0)
    (hv : ∀ z w, p ∣ (z-w).val → δ z = δ w) (x : ZMod N) :
    ∀ u ∈ A, ∀ v ∈ A, u ≠ v →
      mask B (multipleEmbedding he (endMap K p δ x u - endMap K p δ x v)) = 0 := by
  intro u hu v hv' hne
  rw [map_sub,endMap_spec he δ hd,endMap_spec he δ hd]
  have ha : u-x-δ (u-x) - (v-x-δ (v-x)) = u-v-(δ (u-x)-δ (v-x)) := by abel
  rw [ha]
  by_cases h : u.val % p = v.val % p
  · have hpn : p ∣ N := (dvd_mul_right p K).trans he.symm.dvd
    have hev := hv (u-x) (v-x) (by rw [sub_sub_sub_cancel_right,residue_dvd_iff hpn];exact h)
    rw [hev,sub_self,sub_zero]
    exact hs.symm.2 _ hu _ hv' hne
  let w := δ (u-x)-δ (v-x)
  have hw : (↑(p^d) : ZMod N) * w = 0 := by unfold w; rw [mul_sub,hk,hk,sub_self]
  have hz' (a : ℕ) (ha : a < p^d) : mask (prefixSet B (p^d) a) (u-v-w) = 0 := by
    apply prefix_unshift _ _ _ _ w hw
    rw [sub_add_cancel]
    exact hz u hu v hv' h a ha
  have hmem : ∀ z ∈ B, z.val % p^d ∈ range (p^d) :=
    fun z _ ↦ mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos d))
  unfold mask
  rw [← sum_fiberwise_of_maps_to (g := fun z : ZMod N ↦ z.val % p^d) hmem]
  exact sum_eq_zero (fun a h ↦ hz' a (mem_range.mp h))

/-- It suffices that one direction works uniformly over the family. -/
theorem common_end_transfer (hp : p.Prime) (he : N=p*K)
    (hN : N=p^d*M) (hM : ¬p ∣ M) (hB : B.card = m)
    (hside : (∀ A, SpectralPair A B → EndZero A B p d) ∨
      (∀ A, SpectralPair A B → EndZero B A p d))
    (hc : CommonAt K m) :
    ∃ T : Set (ZMod N), ∀ A : Finset (ZMod N),
      A.card = m → SpectralPair A B → Tiles (A : Set (ZMod N)) T := by
  by_cases h : ∃ W, SpectralPair W B
  swap
  · exact ⟨∅,fun A _ hs ↦ (h ⟨A,hs⟩).elim⟩
  obtain ⟨W,hW⟩ := h
  obtain ⟨δ,hd,hk,hv⟩ := exists_end_digit he hN (hp.coprime_iff_not_dvd.mpr hM)
  have hkN : K ∣ N := (dvd_mul_left K p).trans he.symm.dvd
  let π := castHom hkN (ZMod K)
  let F := endMap K p δ
  rcases hside with hside | hside
  · have hcomp (A : Finset (ZMod N)) (hs : SpectralPair A B) (x : ZMod N) :
        Set.InjOn (F x) (A : Set (ZMod N)) ∧ Set.InjOn π (B : Set (ZMod N)) ∧
        SpectralPair (A.image (F x)) (B.image π) :=
      compress_pair he hs.1 (F x) (endMap_mask hs hp he (hside A hs) δ hd hk hv x)
    have hπ := (hcomp W hW 0).2.1
    obtain ⟨T,hT⟩ := hc (B.image π) ((card_image_of_injOn hπ).trans hB)
    refine ⟨{t | ∃ b ∈ T, ∃ z, t = multipleEmbedding he b - δ z}, ?_⟩
    intro A hA hs
    apply tiles_of_endMap he δ hd hv T A
    intro x
    obtain ⟨hi,_,hpair⟩ := hcomp A hs x
    exact ⟨hi,hT _ ((card_image_of_injOn hi).trans hA) hpair⟩
  · have hcomp (A : Finset (ZMod N)) (hs : SpectralPair A B) :
        Set.InjOn (F 0) (B : Set (ZMod N)) ∧ Set.InjOn π (A : Set (ZMod N)) ∧
        SpectralPair (B.image (F 0)) (A.image π) :=
      compress_pair he hs.1.symm (F 0) (endMap_mask hs.symm hp he (hside A hs) δ hd hk hv 0)
    have hi := (hcomp W hW).1
    obtain ⟨T,hT⟩ := hc (B.image (F 0)) ((card_image_of_injOn hi).trans hB)
    refine ⟨π ⁻¹' T, ?_⟩
    intro A hA hs
    obtain ⟨_,hπ,hpair⟩ := hcomp A hs
    apply lift_tiles π.toAddMonoidHom A T hπ
    have ht := hT _ ((card_image_of_injOn hπ).trans hA) hpair.symm
    rw [coe_image] at ht
    exact ht

end TriplePriority
