module

public import MusicConjectures.Paths.QuotientSheets1

/-!
# Six neighbours on `ZMod 4 × ZMod 4 × ZMod 4`

Any three steps that generate a group of 64 elements, where four times each element is 0, are a
basis. So one pattern settles them all: `sheet32` of `QuotientSheets1.lean`.

The preprint of Q. Peng and P. Wu (December 2026, zenodo.25071137), unconfirmed, claims this case.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph

universe v

/-- **Three steps that generate `ZMod 4 × ZMod 4 × ZMod 4`**, for any finite commutative group of 64
elements where `4 x = 0`: the graph splits into three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_four_cubed {A : Type v} [AddCommGroup A] {s r t : A}
    (h4 : ∀ x : A, 4 • x = 0) (hA : Nat.card A = 64)
    (hg : AddSubgroup.closure {s, r, t} = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have : Finite A := Nat.finite_of_card_ne_zero (by omega)
  have h4' : ∀ x : A, (zmultiplesHom A x) ((4 : ℕ) : ℤ) = 0 := fun x => by
    rw [zmultiplesHom_apply, natCast_zsmul, h4]
  let f : A → ZMod 4 →+ A := fun x => ZMod.lift 4 ⟨zmultiplesHom A x, h4' x⟩
  have f1 : ∀ x, f x 1 = x := fun x => by
    have := ZMod.lift_coe 4 ⟨zmultiplesHom A x, h4' x⟩ 1
    simpa using this
  let ψ : ZMod 4 × ZMod 4 × ZMod 4 →+ A := (f s).coprod ((f r).coprod (f t))
  have es : ψ (1, 0, 0) = s := by simp [ψ, f1]
  have er : ψ (0, 1, 0) = r := by simp [ψ, f1]
  have et : ψ (0, 0, 1) = t := by simp [ψ, f1]
  have surj : Function.Surjective ψ := by
    rw [← AddMonoidHom.range_eq_top, ← top_le_iff, ← hg, AddSubgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    exacts [⟨_, es⟩, ⟨_, er⟩, ⟨_, et⟩]
  have bij : Function.Bijective ψ := (Nat.bijective_iff_surjective_and_card ψ).2
    ⟨surj, by rw [hA]; simp⟩
  let e : ZMod 4 × ZMod 4 × ZMod 4 ≃+ A := AddEquiv.ofBijective ψ bij
  have back : ∀ {x y}, ψ x = y → e.symm y = x := fun h => e.symm_apply_eq.2 h.symm
  have ne : ∀ {x y : ZMod 4 × ZMod 4 × ZMod 4}, x ≠ y → ψ x ≠ ψ y := fun h h' => h (bij.1 h')
  have ne0 : ∀ {x y : ZMod 4 × ZMod 4 × ZMod 4}, x + y ≠ 0 → ψ x + ψ y ≠ 0 := fun h h' =>
    h (bij.1 (by rw [map_add, h', map_zero]))
  have d1 := ne0 (x := (1, 0, 0)) (y := (1, 0, 0)) (by decide)
  have d2 := ne0 (x := (0, 1, 0)) (y := (0, 1, 0)) (by decide)
  have d3 := ne0 (x := (0, 0, 1)) (y := (0, 0, 1)) (by decide)
  have d4 := ne (x := (1, 0, 0)) (y := (0, 1, 0)) (by decide)
  have d5 := ne (x := (1, 0, 0)) (y := (0, 0, 1)) (by decide)
  have d6 := ne (x := (0, 1, 0)) (y := (0, 0, 1)) (by decide)
  have d7 := ne0 (x := (1, 0, 0)) (y := (0, 1, 0)) (by decide)
  have d8 := ne0 (x := (1, 0, 0)) (y := (0, 0, 1)) (by decide)
  have d9 := ne0 (x := (0, 1, 0)) (y := (0, 0, 1)) (by decide)
  rw [es] at d1 d4 d5 d7 d8
  rw [er] at d2 d4 d6 d7 d9
  rw [et] at d3 d5 d6 d8 d9
  exact Sheet.Good.isHamiltonDecomposableInto_of_equiv Sheet.sheet32_good e.symm (back es) (back er)
    (back et) d1 d2 d3 d4 d5 d6 d7 d8 d9

end LiftedTours
