module

public import Cui.Triple.LocalGram
public import Mathlib.Basic.Complex.Basic

/-!
# Equal compressed children below unit trace

Each compression splits into a common scaled projection and an
idempotent of integer rank. At trace u/q with u < q the latter
idempotent must vanish.
-/

@[expose] public section

namespace TriplePriority
open Matrix

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem zero_of_idempotent_trace (T : Matrix X X ℂ)
    (hi : T*T = T) (hz : T.trace = 0) : T = 0 := by
  have he : IsIdempotentElem T.mulVecLin := by
    change T.mulVecLin * T.mulVecLin = T.mulVecLin
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, hi]
  have ht := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr he).trace
  rw [Matrix.trace_mulVecLin_eq,hz,eq_comm] at ht
  have hr : Module.finrank ℂ T.mulVecLin.range = 0 := by exact_mod_cast ht
  apply Matrix.toLin'.injective
  rw [map_zero]
  exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr)

/-- Equal trace strictly below one leaves only the common component.
The hypotheses are algebraic and do not require a chosen eigenbasis. -/
theorem equal_trace {q u : ℕ} (A : Fin q → Matrix X X ℂ) (hq : 2 < q)
    (hD : ∀ i j, A i - A i * A i = A j - A j * A j)
    (hpoly : ∀ i, (A i - (q : ℂ)⁻¹ • 1) * (A i - A i * A i) = 0)
    (hu : u < q) (htr : ∀ i, (A i).trace = (u : ℂ) / (q : ℂ)) :
    ∀ i j, A i = A j := by
  let i₀ : Fin q := ⟨0,by omega⟩
  let D := A i₀ - A i₀ * A i₀
  let c := (q : ℂ)⁻¹
  let C := (c-c*c)⁻¹ • D
  have hn : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have h1 : (q : ℂ) ≠ 1 := by exact_mod_cast (show q ≠ 1 by omega)
  have hc : c - c*c ≠ 0 := by
    rw [← mul_one_sub]
    exact mul_ne_zero (inv_ne_zero hn) (sub_ne_zero.mpr (Ne.symm (inv_ne_one.mpr h1)))
  have hsplit (i : Fin q) : C*C = C ∧
      (A i - c • C)*(A i - c • C) = A i - c • C := by
    refine LocalGram.split_compression (A i) D c hc (hD i₀ i) ?_
    rw [show D = A i - A i*A i from hD i₀ i]
    exact hpoly i
  obtain ⟨R,hR⟩ := LocalGram.trace_of_idempotent C (hsplit i₀).1
  have hsame (i : Fin q) : A i = c • C := by
    let T := A i - c • C
    have hid : T*T = T := (hsplit i).2
    obtain ⟨k,hk⟩ := LocalGram.trace_of_idempotent T hid
    have eq : (u : ℂ) = (q : ℂ)*k + R := by
      have ht : (A i).trace - c*(R : ℂ) = k := by
        rw [← hR, ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.trace_sub]
        exact hk
      have hh := sub_eq_iff_eq_add.mp ht
      rw [htr, show c = (q : ℂ)⁻¹ from rfl] at hh
      calc
        _ = (q : ℂ)*((u : ℂ)/q) := (mul_div_cancel₀ _ hn).symm
        _ = _ := by rw [hh,mul_add,mul_inv_cancel_left₀ hn]
    have hnat : u = q*k + R := by exact_mod_cast eq
    have hk0 : k = 0 := by
      by_contra h
      have hle := Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero h)
      omega
    rw [hk0,Nat.cast_zero] at hk
    exact sub_eq_zero.mp (zero_of_idempotent_trace T hid hk)
  exact fun i j => (hsame i).trans (hsame j).symm

end TriplePriority
