module

public import Cui.Triple.ShiftTransfer

/-!
# Flattening redundant intermediate column digits

Fix the cofactor labels and the low a-s digits of every column. A
correction depending only on the first a-1 digits makes the intermediate
digits zero. The resulting columns remain orthogonal because the
correction is constant on each row class in the character pairing.
-/

@[expose] public section

namespace TriplePriority
open Finset ZMod

variable {N p a M s : ℕ} [NeZero N] {A B : Finset (ZMod N)}

private theorem flatten_map (hp : p.Prime) (hN : N=p^a*M) (hM : ¬ p ∣ M)
    (h1 : 1 ≤ s) :
    ∃ g : ZMod N → ZMod N,
      (∀ y, (g y).val % M = y.val % M) ∧
      (∀ y, (g y).val % p^(a-s) = y.val % p^(a-s)) ∧
      (∀ y, (g y).val % p^(a-1) = y.val % p^(a-s)) ∧
      ∀ y z, y.val % p^(a-1) = z.val % p^(a-1) → g y - g z = y-z := by
  let D := p^(a-1)
  let P := p^(a-s)
  let _ : NeZero D := ⟨(pow_pos hp.pos _).ne'⟩
  have hD : D ∣ N := (pow_dvd_pow p (Nat.sub_le a 1)).trans
    ((dvd_mul_right _ _).trans hN.symm.dvd)
  have hMN : M ∣ N := (dvd_mul_left _ _).trans hN.symm.dvd
  have hPD : P ∣ D := pow_dvd_pow p (by omega)
  let π := castHom hD (ZMod D)
  let τ := castHom hMN (ZMod M)
  obtain ⟨v,hv⟩ := ((ZMod.isUnit_iff_coprime M D).mpr
    ((hp.coprime_iff_not_dvd.mpr hM).symm.pow_right (a-1))).exists_right_inv
  let c (y : ZMod N) := v * (π y - (↑(y.val%P) : ZMod D))
  let g (y : ZMod N) := y - (M : ZMod N) * ↑(c y).val
  have hre (y : ZMod N) : (↑y.val : ZMod D) = π y := by
    rw [← map_natCast π, natCast_zmod_val]
  have hg (y : ZMod N) : (g y).val % D = y.val % P := by
    have hcast : π (g y) = (↑(y.val % P) : ZMod D) := by
      unfold g
      rw [map_sub,map_mul,map_natCast,map_natCast,natCast_zmod_val]
      unfold c
      rw [← mul_assoc,hv,one_mul,sub_sub_cancel]
    have hlt := (Nat.mod_lt y.val (show 0 < P from pow_pos hp.pos _)).trans_le
      (Nat.le_of_dvd (show 0 < D from pow_pos hp.pos _) hPD)
    have hh := (ZMod.natCast_eq_natCast_iff' _ _ D).mp ((hre (g y)).trans hcast)
    rwa [Nat.mod_eq_of_lt hlt] at hh
  refine ⟨g,?_,?_,hg,?_⟩
  · intro y
    have hcast : τ (g y) = τ y := by
      unfold g
      rw [map_sub,map_mul,map_natCast,natCast_self,zero_mul,sub_zero]
    apply (ZMod.natCast_eq_natCast_iff' _ _ M).mp
    rw [← map_natCast τ,← map_natCast τ,natCast_zmod_val,natCast_zmod_val,hcast]
  · intro y
    exact (Nat.mod_mod_of_dvd (g y).val hPD).symm.trans
      (by rw [hg,Nat.mod_mod])
  · intro y z he
    have hπ : π y = π z := by
      rw [← hre,← hre]
      exact (ZMod.natCast_eq_natCast_iff' _ _ D).mpr he
    have hP : y.val % P = z.val % P := by
      rw [← Nat.mod_mod_of_dvd y.val hPD, ← Nat.mod_mod_of_dvd z.val hPD]
      exact congrArg (· % P) he
    have hc : c y = c z := by unfold c; rw [hπ,hP]
    unfold g
    rw [hc, sub_sub_sub_cancel_right]

/-- A mask zero on a low class survives any shift of order dividing p^s
if that class is a single length-s prefix. -/
theorem prefix_shift_constant (h1 : 1 ≤ s)
    (hconst : ∀ x ∈ A, ∀ y ∈ A, x.val%p = y.val%p → x.val%p^s = y.val%p^s)
    (i : ℕ) (v w : ZMod N) (hw : (↑(p^s) : ZMod N)*w = 0)
    (hz : mask (prefixSet A p i) (v+w) = 0) :
    mask (prefixSet A p i) v = 0 := by
  by_cases hn : (prefixSet A p i).Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hn,mask]
  obtain ⟨x,hx⟩ := hn
  obtain ⟨hx,hi⟩ := mem_filter.mp hx
  have he : prefixSet A p i = prefixSet A (p^s) (x.val%p^s) := by
    ext y
    simp only [prefixSet,mem_filter]
    constructor
    · rintro ⟨hy,he⟩
      exact ⟨hy, hconst y hy x hx (he.trans hi.symm)⟩
    · rintro ⟨hy,he⟩
      have hd := dvd_pow_self p (show s ≠ 0 by omega)
      exact ⟨hy,by rw [← Nat.mod_mod_of_dvd y.val hd,he,Nat.mod_mod_of_dvd _ hd,hi]⟩
  rw [he] at hz ⊢
  exact prefix_unshift A _ _ _ _ hw hz

/-- Flattening is injective on the spectrum and preserves complex
orthogonality and all labels on the other axes. -/
theorem flatten_columns (hs : SpectralPair A B) (hp : p.Prime)
    (hN : N = p^a*M) (hM : ¬ p ∣ M) (ha : 2 ≤ a) (h1 : 1 ≤ s) (hlt : s < a)
    (hconst : ∀ x ∈ A, ∀ y ∈ A, x.val%p = y.val%p → x.val%p^s = y.val%p^s) :
    ∃ g : ZMod N → ZMod N, Set.InjOn g (B : Set (ZMod N)) ∧
      SpectralPair A (B.image g) ∧
      (∀ y, (g y).val % M = y.val % M) ∧
      (∀ y, (g y).val % p^(a-s) = y.val % p^(a-s)) ∧
      ∀ y z, (g y).val % p^(a-s) = (g z).val % p^(a-s) →
        (g y).val % p^(a-1) = (g z).val % p^(a-1) := by
  obtain ⟨g,hgM,hgP,hgD,hdiff⟩ := flatten_map (s := s) hp hN hM h1
  have hMN : M ∣ N := (dvd_mul_left _ _).trans hN.symm.dvd
  have hPN : p^(a-s) ∣ N := (pow_dvd_pow p (Nat.sub_le a s)).trans
    ((dvd_mul_right _ _).trans hN.symm.dvd)
  have hstep (y : ZMod N) : (↑(p^s) : ZMod N) * (y - g y) = 0 := by
    have hn : N = p^(a-s)*M * p^s := by
      rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hlt.le,hN]
    apply (step_mul_eq_zero_iff hn _).mpr
    exact ((hp.coprime_iff_not_dvd.mpr hM).pow_left _).mul_dvd_of_dvd_of_dvd
      ((residue_dvd_iff hPN y _).mpr (hgP y).symm) ((residue_dvd_iff hMN y _).mpr (hgM y).symm)
  have hd : p^(a-1) ∣ N := (pow_dvd_pow p (Nat.sub_le a 1)).trans
    ((dvd_mul_right _ _).trans hN.symm.dvd)
  have hcut : N = p^1 * (p^(a-1)*M) := by
    rw [← mul_assoc,← pow_add,show 1+(a-1)=a by omega,hN]
  have hor (y) (hy : y ∈ B) (z) (hz : z ∈ B) (hne : y ≠ z) : mask A (g y - g z) = 0 := by
    have hzero : mask A (y-z) = 0 := hs.2 _ hy _ hz hne
    by_cases h : y.val % p^(a-1) = z.val % p^(a-1)
    · rwa [hdiff y z h]
    have hn := (residue_dvd_iff hd y z).not.mpr h
    let w := (y - g y) - (z - g z)
    have hw : (↑(p^s) : ZMod N) * w = 0 := by
      unfold w
      rw [mul_sub,hstep,hstep,sub_self]
    have he : g y - g z + w = y-z := by unfold w; abel
    have hmem : ∀ x ∈ A, x.val % p ∈ range p :=
      fun x _ => mem_range.mpr (Nat.mod_lt _ hp.pos)
    unfold mask
    rw [← sum_fiberwise_of_maps_to (g := fun x : ZMod N => x.val % p) hmem]
    apply sum_eq_zero
    intro i hi
    apply prefix_shift_constant h1 hconst i (g y - g z) w hw
    rw [he]
    simpa only [pow_one] using mask_complementary hp hcut hM _ hzero hn i
      (by simpa only [pow_one] using mem_range.mp hi)
  have hinj : Set.InjOn g (B : Set (ZMod N)) := by
    intro y hy z hz he
    by_contra hne
    have hA : (A.card : ℂ) ≠ 0 := by
      exact_mod_cast (show 0 < A.card by rw [hs.1]; exact card_pos.mpr ⟨y,hy⟩).ne'
    exact hA (by simpa [he,mask] using hor y hy z hz hne)
  refine ⟨g,hinj,⟨by rw [card_image_of_injOn hinj,hs.1],?_⟩,hgM,hgP,?_⟩
  · intro u hu v hv hne
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact hor y hy z hz (fun he => hne (congrArg g he))
  · intro y z he
    rw [hgP,hgP] at he
    rw [hgD,hgD,he]

end TriplePriority
