module

public import Cui.Triple.OddMiddleFamily

/-!
# End compression preserving the other labels

After compression, rescale the image of the first side by a unit that
agrees with the removed prime modulo the cofactor. Both maps then preserve
every residue label carried by the cofactor. This also preserves the sparse
middle-prime obstruction on a different axis.
-/

@[expose] public section

namespace TriplePriority
open Finset ZMod

variable {N K l d M p q r b : ℕ} {A B : Finset (ZMod N)}

/-- Preserving a label preserves every divisor of that label. -/
theorem keep_residue {D : ℕ} {f : ZMod N → ZMod K}
    (hf : ∀ x, (f x).val % M = x.val % M) (hD : D ∣ M) (x : ZMod N) :
    (f x).val % D = x.val % D := by
  rw [← Nat.mod_mod_of_dvd (f x).val hD, hf, Nat.mod_mod_of_dvd _ hD]

theorem keep_prefix {D : ℕ} {f : ZMod N → ZMod K}
    (hf : ∀ x, (f x).val % M = x.val % M) (hD : D ∣ M)
    (A : Finset (ZMod N)) (z : ℕ) :
    prefixSet (A.image f) D z = (prefixSet A D z).image f := by
  unfold prefixSet
  rw [filter_image]
  simp only [keep_residue hf hD]

theorem keep_prefix_card {D : ℕ} {f : ZMod N → ZMod K}
    (hi : Set.InjOn f (A : Set (ZMod N))) (hf : ∀ x, (f x).val % M = x.val % M)
    (hD : D ∣ M) (z : ℕ) :
    (prefixSet (A.image f) D z).card = (prefixSet A D z).card := by
  rw [keep_prefix hf hD]
  exact card_image_of_injOn (hi.mono (filter_subset _ _))

/-- The sparse support count is taken on the exact labels in a low class. -/
theorem keep_prefix_labels {D E : ℕ} {f : ZMod N → ZMod K}
    (hf : ∀ x, (f x).val % M = x.val % M) (hD : D ∣ M) (hE : E ∣ M)
    (A : Finset (ZMod N)) (z : ℕ) :
    (prefixSet (A.image f) D z).image (fun x => x.val % E) =
      (prefixSet A D z).image (fun x => x.val % E) := by
  rw [keep_prefix hf hD, image_image]
  simp only [Function.comp_def, keep_residue hf hE]

variable [NeZero N]

/-- The unit correction does not change the lifted zero order. -/
theorem keep_labels [NeZero (l^(d-1)*M)] (hs : SpectralPair A B)
    (hl : l.Prime) (hN : N=l^d*M) (hM : ¬ l ∣ M) (hd : 0 < d)
    (hz : EndZero A B l d) :
    ∃ f g : ZMod N → ZMod (l^(d-1)*M),
      Set.InjOn f (A : Set (ZMod N)) ∧ Set.InjOn g (B : Set (ZMod N)) ∧
      (∀ x, (f x).val % M = x.val % M) ∧ (∀ x, (g x).val % M = x.val % M) ∧
      SpectralPair (A.image f) (B.image g) := by
  let K := l^(d-1)*M
  have he : N = l*K := by
    unfold K
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hd, ← hN]
  have hK : K ∣ N := (dvd_mul_left _ _).trans he.symm.dvd
  have hMK : M ∣ K := dvd_mul_left _ _
  have hMN := hMK.trans hK
  have hcop := hl.coprime_iff_not_dvd.mpr hM
  have hu : (l+M).Coprime N := by
    rw [hN, Nat.coprime_mul_iff_right]
    exact ⟨(show (l+M).Coprime l by rw [Nat.coprime_self_add_left]; exact hcop.symm).pow_right d,
      by rw [Nat.coprime_add_self_left]; exact hcop⟩
  obtain ⟨δ,hδ,hk,hv⟩ := exists_end_digit he hN hcop
  let F := endMap K l δ 0
  let f := fun x => (↑(l+M) : ZMod K) * F x
  let g := castHom hK (ZMod K)
  have hmask (x) (hx : x ∈ A) (y) (hy : y ∈ A) (hxy : x ≠ y) :
      mask B (multipleEmbedding he (f x - f y)) = 0 := by
    have hz' := endMap_mask hs hl he hz δ hδ hk hv 0 x hx y hy hxy
    unfold f
    rw [← mul_sub, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
    exact mask_eq_zero_of_order B hz' (shift_unit_order _ hu _)
  obtain ⟨hi,hj,hpair⟩ := compress_pair he hs.1 f hmask
  refine ⟨f,g,hi,hj,?_,?_,hpair⟩
  · intro x
    let π := castHom hMN (ZMod M)
    let σ := castHom hMK (ZMod M)
    have hvN (z : ZMod N) : (↑z.val : ZMod M) = π z := by
      rw [← map_natCast π,natCast_zmod_val]
    have hvK (z : ZMod K) : (↑z.val : ZMod M) = σ z := by
      rw [← map_natCast σ,natCast_zmod_val]
    have hdδ : π (δ x) = 0 := by
      rw [← hvN, natCast_eq_zero_iff]
      exact (step_mul_eq_zero_iff (hN.trans (mul_comm ..)) _).mp (hk x)
    have hF : multipleEmbedding he (F x) = x - δ x := by
      simpa only [F,sub_zero] using endMap_spec he δ hδ 0 x
    have hcast := congrArg π hF
    change π ((l : ZMod N) * ↑(F x).val) = π (x-δ x) at hcast
    rw [map_mul,map_natCast,map_natCast,hvK,map_sub,hdδ,sub_zero] at hcast
    rw [← ZMod.natCast_eq_natCast_iff', hvK, hvN]
    unfold f
    rw [map_mul,map_natCast,Nat.cast_add,ZMod.natCast_self,add_zero,hcast]
  · intro x
    unfold g
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.val_natCast]
    exact Nat.mod_mod_of_dvd _ hMK

/-- Transport the two full first supports, the full last parent, and all
counts of a sparse obstruction under label-preserving injections. -/
theorem BadMiddle.keep [NeZero K] (h : BadMiddle A B p q r b)
    (hq : q^b ∣ M) (hb : 2 ≤ b) {f g : ZMod N → ZMod K}
    (hi : Set.InjOn f (A : Set (ZMod N))) (hj : Set.InjOn g (B : Set (ZMod N)))
    (hf : ∀ x, (f x).val % M = x.val % M) (hg : ∀ x, (g x).val % M = x.val % M)
    (hs : SpectralPair (A.image f) (B.image g)) :
    BadMiddle (A.image f) (B.image g) p q r b := by
  have hq' : q ∣ M := (dvd_pow_self q (show b ≠ 0 by omega)).trans hq
  have hlast : q^(b-1+1) ∣ M := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ b)]
  refine ⟨hs, (card_image_of_injOn hi).trans h.size, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [keep_prefix_card hi hf hq']
    exact h.first_left i
  · intro i
    rw [keep_prefix_card hj hg hq']
    exact h.first_right i
  · obtain ⟨z,hz,hs'⟩ := h.last
    refine ⟨z,hz,fun i => ?_⟩
    rw [keep_prefix_card hi hf hlast]
    exact hs' i
  constructor
  · intro z
    rw [keep_prefix_card hi hf hq]
    exact h.sparse.leaf_dvd z
  · obtain ⟨i,u,hu,hup,hc,hb',hlt⟩ := h.sparse.small
    refine ⟨i,u,hu,hup,?_⟩
    rw [keep_prefix_card hi hf hq',keep_prefix_labels hf hq' hq]
    exact ⟨hc,hb',hlt⟩

/-- Either inactive end on a different prime axis yields a smaller
spectral pair with exactly the same middle-axis obstruction. -/
theorem compress_bad_middle [NeZero (l^(d-1)*M)]
    (h : BadMiddle A B p q r b) (hl : l.Prime)
    (hN : N=l^d*M) (hM : ¬ l ∣ M) (hd : 0 < d)
    (hq : q^b ∣ M) (hb : 2 ≤ b)
    (hz : EndZero A B l d ∨ EndZero B A l d) :
    ∃ A' B' : Finset (ZMod (l^(d-1)*M)), BadMiddle A' B' p q r b := by
  rcases hz with hz | hz
  · obtain ⟨f,g,hi,hj,hf,hg,hs⟩ := keep_labels h.pair hl hN hM hd hz
    exact ⟨_,_,h.keep hq hb hi hj hf hg hs⟩
  · obtain ⟨g,f,hj,hi,hg,hf,hs⟩ := keep_labels h.pair.symm hl hN hM hd hz
    exact ⟨_,_,h.keep hq hb hi hj hf hg hs.symm⟩

end TriplePriority
