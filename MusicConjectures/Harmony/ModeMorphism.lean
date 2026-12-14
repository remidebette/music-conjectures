module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Mode morphisms between scales of different sizes do not compose

D. Flieder, *Mathematical principles of a generalized tonal practice*, arXiv:2609.22975,
Definition 2.2 (p. 10), takes as the morphism from a mode on `n` degrees to a mode on `m` degrees
the map of scale degrees `j ↦ a j` with `a = m / gcd n m`, and states that modes with these
morphisms form a category. The map is a group homomorphism (`modeHom`, `modeHom_add`) and is the
identity when `n = m` (`modeHom_self`), but two of them composed need not be a third:

* `modeHom_comp_ne` : from 2 degrees to 4 and back to 2 the composite sends everything to 0,
  while the morphism from 2 degrees to 2 is the identity.

So the definition gives a category only on modes of one size (where every morphism is an
identity of degrees), or with all group homomorphisms `ZMod n →+ ZMod m` allowed as morphisms.
-/

@[expose] public section

namespace ModeMorphism

variable (n m : ℕ) [NeZero n] [NeZero m]

/-- The multiplier `a = m / gcd n m` of the source's formula (5). -/
def coeff : ℕ := m / Nat.gcd n m

/-- The map of degrees `j ↦ a j` from `ZMod n` to `ZMod m`. -/
def modeFun (j : ZMod n) : ZMod m := ((coeff n m * j.val : ℕ) : ZMod m)

omit [NeZero m] in
theorem coeff_mul_eq_zero : ((coeff n m * n : ℕ) : ZMod m) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  obtain ⟨c, hc⟩ := Nat.gcd_dvd_left n m
  obtain ⟨d, hd⟩ := Nat.gcd_dvd_right n m
  have hg : 0 < Nat.gcd n m := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne n))
  have h1 : coeff n m = d := Nat.div_eq_of_eq_mul_right hg hd
  refine ⟨c, ?_⟩
  rw [h1]
  calc d * n = d * (Nat.gcd n m * c) := congrArg (d * ·) hc
    _ = (Nat.gcd n m * d) * c := by ring
    _ = m * c := congrArg (· * c) hd.symm

omit [NeZero m] in
/-- The map of degrees is additive. -/
theorem modeFun_add (x y : ZMod n) : modeFun n m (x + y) = modeFun n m x + modeFun n m y := by
  unfold modeFun
  rw [ZMod.val_add, ← Nat.cast_add, ← Nat.mul_add]
  have h := Nat.mod_add_div (x.val + y.val) n
  have : ((coeff n m * (x.val + y.val) : ℕ) : ZMod m) =
      ((coeff n m * ((x.val + y.val) % n) : ℕ) : ZMod m) +
        ((coeff n m * n : ℕ) : ZMod m) * (((x.val + y.val) / n : ℕ) : ZMod m) := by
    conv_lhs => rw [← h]
    push_cast; ring
  rw [this, coeff_mul_eq_zero]; simp

/-- The morphism of Definition 2.2 as a group homomorphism. -/
def modeHom : ZMod n →+ ZMod m where
  toFun := modeFun n m
  map_zero' := by simp [modeFun]
  map_add' := modeFun_add n m

/-- Between modes of the same size the morphism is the identity of degrees. -/
theorem modeHom_self (j : ZMod n) : modeHom n n j = j := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  change ((coeff n n * j.val : ℕ) : ZMod n) = j
  simp [coeff, Nat.div_self hn]

/-- The morphisms are not closed under composition: 2 degrees to 4 degrees to 2 degrees is the
zero map, and the morphism from 2 degrees to 2 degrees is the identity. -/
theorem modeHom_comp_ne : (modeHom 4 2).comp (modeHom 2 4) ≠ modeHom 2 2 := by
  intro h
  have := DFunLike.congr_fun h 1
  revert this
  decide

end ModeMorphism
