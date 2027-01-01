module

public import Cui.Triple.SaturatedTile
public import Cui.Triple.PrimePower
public import Cui.Triple.Filter
public import Cui.Triple.OrderShift

/-!
# Common tiling from one fixed branching digit on the odd projection

All orthogonality hypotheses concern the original complex spectral pair.
Injectivity and a common split level suffice for lifting the tiling.
-/

@[expose] public section

namespace TriplePriority

open ZMod Finset

variable {N M D c p a L s t : ℕ} [NeZero N]

theorem projected_residue (hM : M ∣ N) (hd : D ∣ M) (x : ZMod N) :
    (ZMod.castHom hM (ZMod M) x).val % D = x.val % D := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.val_natCast]
  exact Nat.mod_mod_of_dvd _ hd

/-- A fixed first difference in a cofactor fibre prescribes the exact
additive order of the difference in the projected group. -/
theorem projected_axis_order [NeZero (p^a*L)] (hp : p.Prime)
    (hπ : p^a*L ∣ N) (hL : ¬ p ∣ L) (hs : s < a)
    (u v : ZMod N) (he : u.val % L = v.val % L)
    (hshort : u.val % p^s = v.val % p^s)
    (hnext : u.val % p^(s+1) ≠ v.val % p^(s+1)) :
    let π := ZMod.castHom hπ (ZMod (p^a*L))
    addOrderOf (π u - π v) = p^(a-s) := by
  intro π
  let w := π u - π v
  have hd : p^(s+1) ∣ p^a*L := dvd_mul_of_dvd_left (pow_dvd_pow p hs) _
  have hd' : p^s ∣ p^a*L := dvd_mul_of_dvd_left (pow_dvd_pow p hs.le) _
  have h0 : L ∣ w.val := by
    rw [residue_dvd_iff (dvd_mul_left L (p^a)) (π u) (π v)]
    simpa only [π, projected_residue hπ (dvd_mul_left L (p^a))] using he
  have h1 : p^s ∣ w.val := by
    rw [residue_dvd_iff hd' (π u) (π v)]
    simpa only [π, projected_residue hπ hd'] using hshort
  have h2 : ¬ p^(s+1) ∣ w.val := by
    rw [residue_dvd_iff hd (π u) (π v)]
    simpa only [π, projected_residue hπ hd] using hnext
  have hf : p^(a-s)*p^s = p^a := by rw [← pow_add, Nat.sub_add_cancel hs.le]
  refine Nat.dvd_antisymm ?_ (pow_dvd_order_of_val hp
    (show p^(a-s)*p^s ∣ p^a*L by rw [hf]; exact dvd_mul_right _ _) w h2)
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
  change p^(a-s) • w = 0
  rw [nsmul_eq_mul]
  conv_lhs => rhs; rw [← ZMod.natCast_zmod_val w]
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  have hdiv := ((hp.coprime_iff_not_dvd.mpr hL).pow_left s).mul_dvd_of_dvd_of_dvd h1 h0
  have hfac : p^a*L = p^(a-s)*(p^s*L) := by rw [← mul_assoc,hf]
  exact hfac.dvd.trans (Nat.mul_dvd_mul_left _ hdiv)

/-- The witness is chosen before any partner A. Its projected component
depends only on the group parameters and the fixed split t. -/
theorem common_of_fixed_split {B : Finset (ZMod N)} (hp : p.Prime)
    (hN : N = 2^c*(p^a*L)) (hL : ¬ p ∣ L) (hodd : Odd (p^a*L))
    (hB : B.card = p*L) (ht : t < a)
    (hsplit : ∀ A : Finset (ZMod N), SpectralPair A B → ∀ x y : A, x ≠ y →
      x.val.val % L = y.val.val % L →
      x.val.val % p^(t+1) ≠ y.val.val % p^(t+1) ∧ x.val.val % p^t = y.val.val % p^t) :
    ∃ T : Set (ZMod N), ∀ A : Finset (ZMod N), A.card = p*L →
      SpectralPair A B → Tiles (A : Set (ZMod N)) T := by
  let _ : NeZero (p^a*L) := ⟨fun h => NeZero.ne N (by rw [hN,h,mul_zero])⟩
  have hπ : p^a*L ∣ N := (dvd_mul_left _ _).trans hN.symm.dvd
  let π := ZMod.castHom hπ (ZMod (p^a*L))
  have he : p*L ∣ p^a*L := Nat.mul_dvd_mul (dvd_pow_self p (show a ≠ 0 by omega)) (dvd_refl L)
  have hn : ¬ 2 ∣ B.card := by
    rw [hB]
    exact fun h => Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr (h.trans he))
  obtain ⟨T,hT⟩ := tiles_axis hp (show p^a*L = p^a*L from rfl)
    (show 0 < a-t by omega) (Nat.sub_le a t)
  refine ⟨π ⁻¹' T, fun A hA hs => ?_⟩
  have hi : Set.InjOn π (A : Set (ZMod N)) := spectral_inj Nat.prime_two hN (hs.1.symm ▸ hn) hs
  have ht' : Tiles (↑(A.image π) : Set (ZMod (p^a*L))) T := by
    apply hT (A.image π) ((card_image_of_injOn hi).trans hA)
    intro u hu v hv hne hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    have hxy : (⟨x,hx⟩ : A) ≠ ⟨y,hy⟩ :=
      fun h => hne (congrArg π (congrArg Subtype.val h))
    have hres : x.val % L = y.val % L := by
      have heq := (residue_dvd_iff (dvd_mul_left L (p^a)) (π x) (π y)).mp hd
      simpa only [π,projected_residue hπ (dvd_mul_left L (p^a))] using heq
    obtain ⟨hnext,hshort⟩ := hsplit A hs _ _ hxy hres
    exact projected_axis_order hp hπ hL ht x y hres hshort hnext
  rw [Finset.coe_image] at ht'
  exact lift_tiles π.toAddMonoidHom _ T hi ht'

end TriplePriority
