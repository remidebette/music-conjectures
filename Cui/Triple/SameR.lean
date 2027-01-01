module

public import Cui.Triple.Saturated
public import Cui.Triple.EndDigit
public import Cui.Triple.Middle

/-! Fibre capacity from the uniqueness of a pure zero order. -/

@[expose] public section

namespace TriplePriority
open ZMod Finset
variable {N p q r a b M : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem p_torsion_card_bound (hp : p.Prime) (hd : p ∣ N)
    (F : Finset (ZMod N)) (hF : ∀ z ∈ F, p • z = 0) : F.card ≤ p := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have he : N = (N/p)*p := (Nat.div_mul_cancel hd).symm
  have hh (x : ZMod N) (hx : x ∈ F) : N/p ∣ x.val := by
    have h := hF x hx
    rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val x, ← Nat.cast_mul, natCast_eq_zero_iff] at h
    exact Nat.dvd_of_mul_dvd_mul_left hp.pos ((Nat.mul_div_cancel' hd).dvd.trans h)
  have hsub : F ⊆ univ.image (multipleEmbedding he) := by
    intro z hz
    exact mem_image.mpr ⟨_,mem_univ _, multipleEmbedding_lift he (hh z hz)⟩
  exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_univ, ZMod.card]))

theorem fibre_capacity_prime (hs : SpectralPair A B) (hp : p.Prime)
    (hN : N = p^b*M) (hsq : ¬ p^2 ∣ A.card) (F : Finset (ZMod N)) (hF : F ⊆ B)
    (hker : ∀ x ∈ F, ∀ y ∈ F, M ∣ (x-y).val) : F.card ≤ p := by
  by_contra! hlt
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (hp.one_lt.trans hlt)
  obtain ⟨i,hi,ho⟩ := kernel_order hp hN (sub_ne_zero.mpr hxy) (hker x hx y hy)
  have hz : mask A (x-y) = 0 := hs.2 _ (hF hx) _ (hF hy) hxy
  have horder (u) (hu : u ∈ F) (v) (hv : v ∈ F) (hne : u ≠ v) :
      addOrderOf (u-v) = p^(i+1) := by
    obtain ⟨j,_,hj⟩ := kernel_order hp hN (sub_ne_zero.mpr hne) (hker u hu v hv)
    have hz' : mask A (u-v) = 0 := hs.2 _ (hF hu) _ (hF hv) hne
    rw [hj,unique_pure_level_at hp hsq hj ho hz' hz]
  let f (u : ZMod N) := p^i • (u-x)
  have hinj : Set.InjOn f (F : Set (ZMod N)) := by
    intro u hu v hv he
    by_contra hn
    have hc : p^i • (u-v) = 0 := by
      rw [← sub_sub_sub_cancel_right u v x, smul_sub]
      exact sub_eq_zero.mpr he
    have hh := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hc
    rw [horder u hu v hv hn] at hh
    exact (Nat.lt_irrefl (p^i)) ((Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self i)).trans_le
      (Nat.le_of_dvd (pow_pos hp.pos _) hh))
  have hd : p ∣ N := (dvd_pow_self p (show b ≠ 0 by omega)).trans
    ((dvd_mul_right _ M).trans hN.symm.dvd)
  apply hlt.not_ge
  rw [← card_image_of_injOn hinj]
  apply p_torsion_card_bound hp hd
  intro z hz'
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz'
  unfold f
  by_cases he : u = x
  · simp [he]
  rw [← mul_smul, ← pow_succ', ← horder u hu x hx he, addOrderOf_nsmul_eq_zero]

theorem same_r_pair (hs : SpectralPair A B) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hm : A.card = p*q*r) (hN : N = q^a*(p^b*r))
    (_ha : 2 ≤ a) : ∃ u ∈ B, ∃ v ∈ B, u.val%r = v.val%r ∧ u.val%q^a ≠ v.val%q^a := by
  by_contra h
  have he : N = p^b*(q^a*r) := hN.trans (by ring)
  have hsq : ¬ p^2 ∣ A.card := by
    rw [hm, pow_two, mul_assoc p q r]
    intro hd
    have hcop := ((Nat.coprime_primes hp hq).mpr hpq.ne).mul_right
      ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne)
    exact (hp.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)
  have hM : q^a*r ∣ N := (dvd_mul_left _ _).trans he.symm.dvd
  have hcap (i : Fin r) : (prefixSet B r i.val).card ≤ p := by
    refine fibre_capacity_prime hs hp he hsq _ (filter_subset _ _) ?_
    intro x hx y hy
    obtain ⟨hx',hx''⟩ := mem_filter.mp hx
    obtain ⟨hy',hy''⟩ := mem_filter.mp hy
    have h1 : x.val % r = y.val % r := hx''.trans hy''.symm
    have h2 : x.val % q^a = y.val % q^a :=
      by_contra fun hne ↦ h ⟨x,hx',y,hy',h1,hne⟩
    exact (((Nat.coprime_primes hq hr).mpr hqr.ne).pow_left a).mul_dvd_of_dvd_of_dvd
      ((residue_dvd_iff ((dvd_mul_right _ r).trans hM) x y).mpr h2)
      ((residue_dvd_iff ((dvd_mul_left r _).trans hM) x y).mpr h1)
  have hb : (∑ i : Fin r, (prefixSet B r i.val).card) ≤ ∑ _i : Fin r, p :=
    sum_le_sum (fun i _ ↦ hcap i)
  rw [prefix_card_total B hr.pos, ← hs.1, hm, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm r] at hb
  exact (Nat.not_le_of_lt (show p*r < p*q*r by
    exact (Nat.mul_lt_mul_right hr.pos).mpr (by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos))) hb

end TriplePriority
