module

public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Algebra.Group.Action.TypeTags
public import MusicConjectures.Harmony.OrbitGroupoid

/-!
# Altering the notes of a scale, and why the degrees have to be kept

D. Flieder, *Mathematical principles of a generalized tonal practice*, arXiv:2609.22975, alters the
notes of a scale one by one (Definition 3.1, p. 15) and takes as morphisms between two scale types
the maps between their transpositions that a series of alterations gives (p. 33). He lets each such
map act on the modes by a shift of the degrees (formula 12, p. 19, used in §5.2.2, p. 38).

* `sharp_three_cMajor` : **the shift is not determined by the map.** Three sharp alterations in a
  row bring C major back to the same seven notes, so the map they give is the identity, but C has
  gone to D, D to E, and so on: the shift is 1, and that of the identity is 0.
* `existsUnique_alteration` : **repaired by keeping the degrees.** A mode is the note on each degree
  (`Mode`), changes of key and of degree act on modes, and between the orbits of two modes exactly
  one morphism takes the first to the second, when no note is repeated and the number of degrees is
  coprime to the number of notes. An alteration then extends in one way to every key and every
  degree.
-/

@[expose] public section

open Finset CategoryTheory OrbitTypes

namespace AlteredScales

variable {d N : ℕ}

/-- A mode with `d` degrees on `N` notes: the note on each degree, the tonic on degree `0`. -/
def Mode (d N : ℕ) := ZMod d → ZMod N

/-- `(p, q)` moves a mode up by `p` notes and starts it from its degree `q`. -/
instance : AddAction (ZMod N × ZMod d) (Mode d N) where
  vadd g σ := fun i => σ (i + g.2) + g.1
  zero_vadd σ := by funext i; change σ (i + 0) + 0 = σ i; simp
  add_vadd g h σ := by
    funext i
    change σ (i + (g.2 + h.2)) + (g.1 + h.1) = σ (i + g.2 + h.2) + h.1 + g.1
    rw [add_assoc i, add_assoc, add_comm h.1]

theorem vadd_apply (g : ZMod N × ZMod d) (σ : Mode d N) (i : ZMod d) :
    (g +ᵥ σ) i = σ (i + g.2) + g.1 := rfl

/-- The notes of a mode, without their degrees. -/
def Mode.notes [NeZero d] (σ : Mode d N) : Finset (ZMod N) := univ.image σ

/-- The mode `σ` with the note on each degree `i` moved by `δ i`. -/
def alter (σ : Mode d N) (δ : ZMod d → ZMod N) : Mode d N := fun i => σ i + δ i

/-- `δ` sharpens each note of `σ` by less than the step to the next one. -/
def IsSharp (σ : Mode d N) (δ : ZMod d → ZMod N) : Prop :=
  ∀ i, (δ i).val < (σ (i + 1) - σ i).val

instance [NeZero d] (σ : Mode d N) (δ : ZMod d → ZMod N) : Decidable (IsSharp σ δ) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- The C major scale from C. -/
def cMajor : Mode 7 12 := ![0, 2, 4, 5, 7, 9, 11]

/-- Sharpen the first and fourth notes: C and F go to C sharp and F sharp. -/
def sharpFirst : ZMod 7 → ZMod 12 := ![1, 0, 0, 1, 0, 0, 0]

/-- Then sharpen the five other notes: the scale is D flat major, from D flat. -/
def sharpSecond : ZMod 7 → ZMod 12 := ![0, 1, 1, 0, 1, 1, 1]

/-- Then sharpen all the notes but the third and the seventh. -/
def sharpThird : ZMod 7 → ZMod 12 := ![1, 1, 0, 1, 1, 1, 0]

/-- **Three sharp alterations in a row bring C major back to the same seven notes with every degree
moved up by one**: C goes to D, D to E, and so on, through D flat major. -/
theorem sharp_three_cMajor :
    IsSharp cMajor sharpFirst ∧ IsSharp (alter cMajor sharpFirst) sharpSecond ∧
      IsSharp (alter (alter cMajor sharpFirst) sharpSecond) sharpThird ∧
      alter (alter (alter cMajor sharpFirst) sharpSecond) sharpThird =
        ((0, 1) : ZMod 12 × ZMod 7) +ᵥ cMajor ∧
      (alter (alter (alter cMajor sharpFirst) sharpSecond) sharpThird).notes = cMajor.notes := by
  refine ⟨by decide, by decide, by decide, ?_, by decide⟩
  have key : ∀ i : ZMod 7, cMajor i + sharpFirst i + sharpSecond i + sharpThird i =
      cMajor (i + 1) + 0 := by decide
  exact funext key

/-- When the number of degrees is coprime to the number of notes, only the trivial change of key and
degree fixes a mode with no repeated note. -/
theorem eq_zero_of_vadd_eq (h : d.Coprime N) {σ : Mode d N} (hσ : Function.Injective σ)
    {g : ZMod N × ZMod d} (hg : g +ᵥ σ = σ) : g = 0 := by
  have step : ∀ k : ℕ, ∀ i, σ (i + k * g.2) + k * g.1 = σ i := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      have h₁ := congrFun hg (i + k * g.2)
      rw [vadd_apply] at h₁
      rw [← ih i, ← h₁]
      push_cast
      rw [show i + (k + 1 : ZMod d) * g.2 = i + k * g.2 + g.2 by ring]
      ring
  have h₂ : (d : ZMod N) * g.1 = 0 := by
    have := step d 0
    simpa using this
  have h₃ : g.1 = 0 := ((ZMod.isUnit_iff_coprime d N).mpr h).mul_right_eq_zero.mp h₂
  have h₄ : g.2 = 0 := by
    have := congrFun hg 0
    rw [vadd_apply, h₃, add_zero] at this
    simpa using hσ this
  exact Prod.ext h₃ h₄

/-- **Repaired: with the degrees kept, an alteration extends in exactly one way to every key and
every mode of its scale.** -/
theorem existsUnique_alteration (h : d.Coprime N) {σ τ : Mode d N} (hσ : Function.Injective σ)
    (hτ : Function.Injective τ) :
    ∃! f : OrbitType.of (Multiplicative (ZMod N × ZMod d)) σ ⟶ OrbitType.of _ τ,
      OrbitType.Hom.equiv f (OrbitType.pt _ σ) = OrbitType.pt _ τ :=
  existsUnique_hom (fun _ hg => eq_zero_of_vadd_eq h hσ hg) (fun _ hg => eq_zero_of_vadd_eq h hτ hg)

end AlteredScales
