module

public import Cui.Triple.Restrict
public import Mathlib.Tactic.Ring

/-! A common tiling set when all nonzero differences in the kernel
have one prescribed order. The order, not the partner, fixes the set. -/

@[expose] public section

namespace TriplePriority
open Finset ZMod
variable {N p M a t : ℕ} [NeZero N]

omit [NeZero N] in
theorem tiles_of_bijective_index {J : Type} (A : Finset (ZMod N)) (f : J → ZMod N)
    (hb : Function.Bijective (fun z : A × J ↦ z.1.val + f z.2)) :
    Tiles (A : Set (ZMod N)) (Set.range f) := by
  intro x
  obtain ⟨⟨a,i⟩,h⟩ := hb.2 x
  refine ⟨(a,f i), ⟨a.property,⟨i,rfl⟩,h⟩, ?_⟩
  rintro ⟨b,c⟩ ⟨ha,hc,hbc⟩
  change c ∈ Set.range f at hc
  obtain ⟨j,rfl⟩ := hc
  have he : ((⟨b,ha⟩ : A),j) = (a,i) := hb.1 (hbc.trans h.symm)
  exact congrArg (fun z : A × J ↦ (z.1.val,f z.2)) he

/-- The two free parts of the digit string are encoded separately.
Multiplication by p^t recovers the lower part injectively, and p^(t-1)
annihilates the upper part. -/
theorem tiles_axis (hp : p.Prime) (hN : N = p^a*M) (ht : 0<t) (hta : t ≤ a) :
    ∃ T : Set (ZMod N), ∀ A : Finset (ZMod N), A.card = p*M →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → M ∣ (x-y).val → addOrderOf (x-y) = p^t) →
      Tiles (A : Set (ZMod N)) T := by
  let L := p^(a-t)
  let H := p^(t-1)
  let _ : NeZero L := ⟨(pow_pos hp.pos (a-t)).ne'⟩
  let _ : NeZero H := ⟨(pow_pos hp.pos (t-1)).ne'⟩
  have hpow : p^a = p^t * L := by
    unfold L
    rw [← pow_add, Nat.add_sub_of_le hta]
  have hpu : p^t = H*p := by
    unfold H
    rw [← pow_succ, Nat.sub_add_cancel ht]
  have hL : N = (p^t*M)*L := by rw [hN,hpow];ring
  have hH : N = (M*L*p)*H := by rw [hN,hpow,hpu];ring
  have hM : M ∣ N := by rw [hN]; exact dvd_mul_left _ _
  let U := multipleEmbedding hH
  let f : ZMod L × ZMod H → ZMod N :=
    fun w ↦ (M : ZMod N) * residueRep N w.1 + U w.2
  have hu (j : ZMod H) : H • U j = 0 := by
    rw [← map_nsmul, nsmul_eq_mul, natCast_self, zero_mul, map_zero]
  have hf (w : ZMod L × ZMod H) : p^t • f w = multipleEmbedding hL w.1 := by
    unfold f
    rw [smul_add, show p^t • U w.2 = 0 from by
      rw [hpu, mul_comm, mul_smul, hu, smul_zero], add_zero, nsmul_eq_mul]
    change _ = (↑(p^t*M) : ZMod N) * residueRep N w.1
    rw [Nat.cast_mul, mul_assoc]
  let π := ZMod.castHom hM (ZMod M)
  have hπ (w : ZMod L × ZMod H) : π (f w) = 0 := by
    change π ((M : ZMod N)*residueRep N w.1 +
      (↑(M*L*p) : ZMod N)*residueRep N w.2) = 0
    simp only [map_add, map_mul, map_natCast, Nat.cast_mul, natCast_self, zero_mul, add_zero]
  refine ⟨Set.range f, ?_⟩
  intro A hA ho
  apply tiles_of_bijective_index A f
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨x,w⟩ ⟨y,w'⟩ h
    change x.val + f w = y.val + f w' at h
    have hsub : x.val - y.val = f w' - f w := sub_eq_sub_iff_add_eq_add.mpr
      (h.trans (add_comm ..))
    have hd : M ∣ (x.val - y.val).val := by
      rw [← ZMod.natCast_eq_zero_iff, ← map_natCast π, natCast_zmod_val, hsub,
        map_sub, hπ, hπ, sub_self]
    have hkill : p^t • (x.val-y.val) = 0 := by
      by_cases he : x.val = y.val
      · rw [he, sub_self, smul_zero]
      · exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
          (ho _ x.property _ y.property he hd).dvd
    rw [hsub, smul_sub, hf, hf, sub_eq_zero] at hkill
    have hw := multipleEmbedding_injective hL hkill
    have hsmall : H • (x.val-y.val) = 0 := by
      rw [hsub, smul_sub]
      simp only [f, smul_add, hu, add_zero, hw, sub_self]
    have he : x.val = y.val := by
      by_contra hne
      have hh := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hsmall
      rw [ho _ x.property _ y.property hne hd] at hh
      exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right hp.one_lt
        (show t-1<t by omega))) (Nat.le_of_dvd (pow_pos hp.pos (t-1)) hh)
    rw [he] at h
    have hi := add_left_cancel h
    simp only [f, hw, add_right_inj] at hi
    exact Prod.ext (Subtype.ext he) (Prod.ext hw.symm (multipleEmbedding_injective hH hi))
  · rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, hA]
    exact (show p*M*(L*H) = M*L*p*H by ring).trans hH.symm

end TriplePriority
