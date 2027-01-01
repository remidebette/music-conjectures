module

public import Cui.Triple.SignPolynomial
public import Cui.Triple.ProductIntegral
public import Cui.Triple.DetBudget
public import Cui.Triple.CrossRank
public import Cui.Triple.EndpointRange
public import Mathlib.Data.Fin.Rev

/-! Determinant budget for all cuts of an actual complex spectral pair.
This requires no choice of bases for the local Fourier pieces. -/

@[expose] public section

namespace TriplePriority
open Finset ZMod Matrix
variable {N p a s t M L c : ℕ} [NeZero N] [NeZero p] {A B : Finset (ZMod N)}

theorem actual_digit_system (hs : SpectralPair A B) (hp : p.Prime)
    (hN : N=p^(t+1)*(p^s*M)) (hM : ¬p ∣ M) :
    ∃ d : DigitSystem A p,
      (∀ x, (d.f x).val = digit p s x.val) ∧
      (∀ j, d.Q j = digitProj A B p t j.val) ∧
      (∀ j k, IsIntegral ℤ (d.θ j k)) := by
  obtain ⟨ω,hw,hphase⟩ := digit_phase hs hp hN hM
  let f := fun x : A ↦ (⟨digit p s x.val, Nat.mod_lt _ hp.pos⟩ : Fin p)
  let θ (i j : Fin p) := ω^(i.val*j.val)
  have hstar (i j : Fin p) : star (θ i j) = (θ i j)⁻¹ := by
    rw [Complex.star_def]
    exact (Complex.inv_eq_conj (by
      unfold θ
      rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hw.pow_eq_one hp.ne_zero,one_pow])).symm
  let d : DigitSystem A p := {
    f := f
    Q := fun j ↦ digitProj A B p t j.val
    θ := θ
    unit := fun i j ↦ by
      rw [hstar]
      exact inv_mul_cancel₀ (pow_ne_zero _ (hw.ne_zero hp.ne_zero))
    herm := fun j ↦ digitProj_star A B p t j.val
    mul := digitProj_mul hs p t
    total := digitProj_sum hs hp.pos t
    phase := fun x y h j ↦ by
      rw [hstar]
      exact hphase x y (fun he ↦ h (Fin.ext he)) j }
  exact ⟨d,fun _ ↦ rfl,fun _ ↦ rfl,fun j k ↦ (hw.isIntegral hp.pos).pow _⟩

theorem cross_rank_bound {K : Type*} [Field K] [CharP K 2] {w : K}
    (hs : SpectralPair A B) (hp : p.Prime) (ho : 2 < p)
    (hN : N = p^(t+1)*(p^s*M)) (hM : ¬p ∣ M)
    (hbin : N = 2^c*L) (hodd : Odd L) (hw : IsPrimitiveRoot w L)
    (d : DigitSystem A p) (hf : ∀ x, (d.f x).val = digit p s x.val)
    (hQ : ∀ j, d.Q j = digitProj A B p t j.val) :
    (reducedCross A B p s t w).rank ≤ (signFactor d * (signFactor d)ᴴ - 1).rank := by
  rw [offBlock_rank hp _ _ (signFactor_gram d)]
  refine (reducedCross_rank_le (p:=p) hbin hodd hw A B s t).trans
    (complexCross_rank_le hs hp hN hM d.f hf _ ?_)
  intro j
  rw [← hQ]
  exact offBlock_common_factor d ho j

theorem rank_budget {K : Type*} [Field K] [CharP K 2] {w : K}
    (hs : SpectralPair A B) (hp : p.Prime) (ho : 2 < p)
    (hN : N = p^a*M) (hM : ¬p ∣ M) (hm : 0 < A.card) (hpm : ¬p^2 ∣ A.card)
    (hbin : N = 2^c*L) (hodd : Odd L) (hw : IsPrimitiveRoot w L) :
    ∑ i : Fin a, (reducedCross A B p i.val (a-1-i.val) w).rank ≤ A.card := by
  have hfac (i : Fin a) : N = p^(i.val+1)*(p^(a-1-i.val)*M) := by
    rw [← mul_assoc, ← pow_add, show i.val+1+(a-1-i.val)=a by omega, hN]
  choose d hf hQ hi using fun i : Fin a ↦ actual_digit_system hs hp (hfac i) hM
  let G (i : Fin a) := signFactor (d i)
  let T (i : Fin a) := G i * (G i)ᴴ
  have hb : ∑ i : Fin a, (T i - 1).rank ≤ A.card :=
    det_rank_budget hp ho hm hpm (Fintype.card_coe A) (rawL A B) _ (rawL_gram hs)
      (sign_product_integral hs hp hN hM d hf hQ hi) G rfl
      (fun i ↦ signFactor_polynomial (d i) hp ho)
  apply le_trans _ hb
  rw [← Equiv.sum_comp (Fin.revPerm (n:=a)) (fun i : Fin a ↦
    (reducedCross A B p i.val (a-1-i.val) w).rank)]
  apply sum_le_sum
  intro i _
  have he : (Fin.revPerm i).val = a-1-i.val := by
    change a-(i.val+1) = a-1-i.val
    omega
  rw [he, show a-1-(a-1-i.val)=i.val by omega]
  exact cross_rank_bound hs hp ho (hfac i) hM hbin hodd hw (d i) (hf i) (hQ i)

end TriplePriority
