module

public import Cui.Triple.Restrict
public import Cui.Triple.ShiftTransfer
public import Mathlib.Tactic.Abel

/-! A fixed digit section at one end of a prime-power axis. Different
targets may induce different compressed row sets, but the complement is fixed. -/

@[expose] public section

namespace TriplePriority
open Finset ZMod
variable {N K p M D : ℕ} [NeZero N] [NeZero K]

theorem multipleEmbedding_lift (he : N=p*K) {z : ZMod N} (hz : p ∣ z.val) :
    multipleEmbedding he (↑(z.val / p) : ZMod K) = z := by
  have hp : 0 < p := Nat.pos_of_dvd_of_pos ((dvd_mul_right p K).trans he.symm.dvd) (NeZero.pos N)
  have hlt : z.val / p < K := (Nat.div_lt_iff_lt_mul hp).mpr
    ((ZMod.val_lt z).trans_eq (he.trans (Nat.mul_comm ..)))
  change (p : ZMod N) * ↑(↑(z.val / p) : ZMod K).val = z
  rw [ZMod.val_cast_of_lt hlt, ← Nat.cast_mul, Nat.mul_div_cancel' hz, natCast_zmod_val]

omit [NeZero K] in
/-- A section of reduction modulo p taking values killed by D. -/
theorem exists_end_digit (he : N=p*K) (hN : N=D*M) (hc : p.Coprime M) :
    ∃ δ : ZMod N → ZMod N,
      (∀ x, p ∣ (x - δ x).val) ∧
      (∀ x, (D : ZMod N) * δ x = 0) ∧
      ∀ x y, p ∣ (x-y).val → δ x = δ y := by
  have hp : p ∣ N := (dvd_mul_right p K).trans he.symm.dvd
  let _ : NeZero p := ⟨(Nat.pos_of_dvd_of_pos hp (NeZero.pos N)).ne'⟩
  let π := ZMod.castHom hp (ZMod p)
  obtain ⟨c,hc'⟩ := ((ZMod.isUnit_iff_coprime M p).mpr hc.symm).exists_right_inv
  let δ := fun x : ZMod N ↦ (M : ZMod N) * (↑(c * π x).val : ZMod N)
  have hδ (x : ZMod N) : π (δ x) = π x := by
    unfold δ
    rw [map_mul, map_natCast, map_natCast, natCast_zmod_val, ← mul_assoc, hc', one_mul]
  refine ⟨δ, ?_, ?_, ?_⟩
  · intro x
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast π, natCast_zmod_val, map_sub, hδ, sub_self]
  · intro x
    unfold δ
    rw [← mul_assoc, ← Nat.cast_mul, ← hN, ZMod.natCast_self, zero_mul]
  · intro x y h
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast π, natCast_zmod_val, map_sub, sub_eq_zero] at h
    unfold δ
    rw [h]

noncomputable def endMap (K p : ℕ) (δ : ZMod N → ZMod N) (x a : ZMod N) : ZMod K :=
  ↑(((a-x)-δ (a-x)).val / p)

theorem endMap_spec (he : N = p*K) (δ : ZMod N → ZMod N)
    (hd : ∀ z, p ∣ (z-δ z).val) (x a : ZMod N) :
    multipleEmbedding he (endMap K p δ x a) = a-x-δ (a-x) :=
  multipleEmbedding_lift he (hd _)

/-- For each target separately use the smaller tiling equation at zero.
The resulting complement upstairs is independent of the target. -/
theorem tiles_of_endMap (he : N=p*K) (δ : ZMod N → ZMod N)
    (hd : ∀ z, p ∣ (z-δ z).val)
    (hs : ∀ z w, p ∣ (z-w).val → δ z = δ w)
    (T : Set (ZMod K)) (A : Finset (ZMod N))
    (h : ∀ x, Set.InjOn (endMap K p δ x) (A : Set (ZMod N)) ∧
      Tiles (↑(A.image (endMap K p δ x)) : Set (ZMod K)) T) :
    Tiles (A : Set (ZMod N)) {t | ∃ b ∈ T, ∃ z, t = multipleEmbedding he b - δ z} := by
  intro x
  obtain ⟨hf,ht⟩ := h x
  rw [Finset.coe_image] at ht
  obtain ⟨⟨u,b⟩,⟨⟨a,ha,hu⟩,hb,heq⟩,huniq⟩ := ht 0
  change u+b = 0 at heq
  change endMap K p δ x a = u at hu
  have hsum : a + (multipleEmbedding he b - δ (a-x)) = x := by
    rw [← hu] at heq
    have h' := congrArg (multipleEmbedding he) heq
    rw [map_add,endMap_spec he δ hd,map_zero] at h'
    exact sub_eq_zero.mp (by rw [← h']; abel)
  refine ⟨(a, multipleEmbedding he b - δ (a-x)), ⟨ha, ⟨b,hb,a-x,rfl⟩, hsum⟩, ?_⟩
  rintro ⟨y,t⟩ ⟨hy,ht',hyt⟩
  change y + t = x at hyt
  change ∃ v ∈ T, ∃ z, t = multipleEmbedding he v - δ z at ht'
  obtain ⟨v,hv,z,rfl⟩ := ht'
  have hδ : δ (y-x) = δ z := by
    apply hs
    have hyz : (y-x)-z = (δ z-z)-multipleEmbedding he v := by rw [← hyt]; abel
    rw [hyz]
    have hp : p ∣ N := (dvd_mul_right p K).trans he.symm.dvd
    let π := castHom hp (ZMod p)
    have hz := hd z
    rw [← natCast_eq_zero_iff, ← map_natCast π, natCast_zmod_val, map_sub, sub_eq_zero] at hz
    have hv0 : π (multipleEmbedding he v) = 0 := by
      change π ((p : ZMod N) * residueRep N v) = 0
      rw [map_mul,map_natCast,natCast_self,zero_mul]
    rw [← natCast_eq_zero_iff, ← map_natCast π, natCast_zmod_val,
      map_sub, hv0, map_sub, hz, sub_self, sub_self]
  have h0 : endMap K p δ x y + v = 0 := by
    apply multipleEmbedding_injective he
    rw [map_add, endMap_spec he δ hd, hδ, map_zero, ← hyt]
    abel
  have hpair := huniq (endMap K p δ x y, v) ⟨⟨y,hy,rfl⟩,hv,h0⟩
  have hy' : y = a := hf hy ha ((congrArg Prod.fst hpair).trans hu.symm)
  subst y
  exact Prod.ext rfl (add_left_cancel (hyt.trans hsum.symm))

end TriplePriority
