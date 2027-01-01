module

public import Cui.A11.Complement
public import Cui.Triple.ProjectedAxis
public import Cui.Triple.OddSemiprime

/-!
A repeated-axis variant of common_saturated. Only differences in a
cofactor fibre are needed, even when the cofactor is not square-free.
-/

@[expose] public section

namespace A11
open TriplePriority Finset
variable {p q a b k M N m : ℕ} [NeZero N]

/-- The exponent of p in the size and the depth of the ambient p-axis
are independent. The cofactor need not be prime. -/
theorem saturated_power (hp : p.Prime) (hM : ¬p ∣ M) (hn : N = p^a*M) :
    CommonAt N (p^k*M) := by
  subst N
  have hpos : 0 < M := Nat.pos_of_ne_zero fun he => hM (he ▸ dvd_zero _)
  have hpM := hp.coprime_iff_not_dvd.mpr hM
  have hd : p^a ∣ p^a*M := dvd_mul_right _ _
  apply common_two_codes hp.pos hpos (fun j => a-1-j) id
  intro B hB
  have hsize := pureLevels_dvd_card B hp
  rw [hB] at hsize
  have le := Nat.le_of_dvd (pow_pos hp.pos k)
    ((hpM.pow_left _).dvd_of_dvd_mul_right hsize)
  refine ⟨pureLevels B p,{0},by simpa using Nat.mul_le_mul_right M le,?_⟩
  intro A hs x y hxy
  by_cases e : x.val.val % M = y.val.val % M
  · left
    have ne : x.val.val % p^a ≠ y.val.val % p^a := by
      intro eq
      have h := (Nat.modEq_and_modEq_iff_modEq_mul (hpM.pow_left a)).mp
        (show Nat.ModEq (p^a) x.val.val y.val.val ∧ Nat.ModEq M x.val.val y.val.val from ⟨eq,e⟩)
      exact hxy (Subtype.ext (ZMod.val_injective _ (by
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt x.val),
          Nat.mod_eq_of_lt (ZMod.val_lt y.val)] using h)))
    classical
    have hex : ∃ i, i < a ∧ digit p i x.val ≠ digit p i y.val := by
      by_contra! h
      exact ne ((prefix_eq_iff_digits hp.pos _ _ _).mpr h)
    let i := Nat.find hex
    obtain ⟨hi,hne⟩ : i < a ∧ digit p i x.val ≠ digit p i y.val := Nat.find_spec hex
    have low : x.val.val % p^i = y.val.val % p^i := by
      apply (prefix_eq_iff_digits hp.pos _ _ _).mpr
      intro r hr
      by_contra h
      exact Nat.find_min hex hr ⟨hr.trans hi,h⟩
    have high : x.val.val % p^(i+1) ≠ y.val.val % p^(i+1) :=
      fun h => hne ((prefix_eq_iff_digits hp.pos _ _ _).mp h i (Nat.lt_succ_self _))
    have ho := projected_axis_order hp (dvd_refl (p^a*M)) hM hi x.val y.val e low high
    have he (u : ZMod (p^a*M)) : ZMod.castHom (dvd_refl (p^a*M)) (ZMod (p^a*M)) u = u := by
      conv_lhs => rw [← ZMod.natCast_zmod_val u, map_natCast, ZMod.natCast_zmod_val]
    dsimp only at ho
    rw [he,he] at ho
    have dj : p^(a-1-i+1) ∣ p^a*M := (pow_dvd_pow p (by omega : a-1-i+1 ≤ a)).trans hd
    have mem : a-1-i ∈ pureLevels B p := by
      apply (mem_pureLevels hp).mpr
      refine ⟨dj,mask_eq_zero_of_order B
        (u := x.val - y.val) (hs.symm.2 _ x.property _ y.property (fun h => hxy (Subtype.ext h))) ?_⟩
      rw [order_of_step dj,ho,show a-1-i+1 = a-i by omega]
    refine ⟨a-1-i,mem,?_⟩
    dsimp
    rw [show a-1-(a-1-i) = i by omega]
    exact ⟨(pow_dvd_pow p hi).trans hd,low,high⟩
  · right
    refine ⟨0,mem_singleton_self _,?_⟩
    simpa [Nat.mod_one] using And.intro (dvd_mul_left M (p^a)) e

/-- The missing-first-digit argument only uses the inequality
m < q for the other factor m. It does not need that factor to be prime. -/
theorem lower_large_axis (hq : q.Prime) (hsmall : m < q) (hM : ¬q ∣ M)
    (base : ∀ (D : ℕ) [NeZero D], D = q*M → CommonAt D (m*q))
    (hb : 0 < b) (hN : N = q^b*M) : CommonAt N (m*q) := by
  induction b generalizing N with
  | zero => omega
  | succ i ih =>
    by_cases hi : i = 0
    · apply base
      simpa [hi] using hN
    let K := q^i*M
    have he : N = q*K := by rw [hN,pow_succ',mul_assoc]
    let _ : NeZero K := ⟨fun h => NeZero.ne N (by rw [he,h,mul_zero])⟩
    have hc : CommonAt K (m*q) := ih (N := K) (Nat.pos_of_ne_zero hi) rfl
    intro B hB
    apply common_end_transfer hq he hN hM hB _ hc
    by_cases hf : FullFirst B q
    · left
      intro A hs
      have ha := (semiprime_missing_first hs hq hsmall hB hN hM (by omega)).resolve_right
        (not_not.mpr hf)
      exact endZero_of_sparse hs hq hN hM hb (.inl ha)
    exact .inr fun _ hs => endZero_of_sparse hs.symm hq hN hM hb (.inl hf)

end A11
