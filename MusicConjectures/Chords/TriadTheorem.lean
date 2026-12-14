module

public import MusicConjectures.Chords.TriadOneThree

/-!
# The triad theorem: the two relations and the short vectors

Two triads with isomorphic nerves are affinely equivalent. This is a theorem of D. Wiedemann and
M. E. Zieve for every number of degrees ("Equivalence of sparse circulants: the bipartite Ádám
problem", arXiv:0706.1567, Theorem 1.1, p. 2), proved there with sums of roots of unity. It is
proved here by the geometry of the Tonnetz alone; this file holds what the families share, and
the theorem itself is `triadNerveConverse` in `TriadThird`.

A triad `{0, a, b}` winds the triangular lattice onto the indices (`lat`). Either no lattice
vector of squared length at most 9 goes to zero (general position, `TriadRigidity`), or one does,
and its squared length is 1, 3, 4, 7 or 9 (`short_cases`):

* 1 : two notes of the triad coincide, excluded;
* 3 : three equally spaced notes (`TriadEquallySpaced`);
* 4 : two notes half the note clock apart (`TriadHalf`);
* 7 : the shape `{0, c, 3c}` (`TriadOneThree`, and on any number of degrees `TriadHalf`);
* 9 : two notes a third of the note clock apart (`TriadThird`).

Here:

* `AffineEquiv.refl`, `AffineEquiv.symm`, `AffineEquiv.trans`, `NerveIso.symm`, `NerveIso.trans` :
  both relations are equivalence relations.
* `exists_affineEquiv_zero` : every triad is an affine image of one written `{0, a, b}`.
* `short_cases`, `shape_of_three` : the squared lengths, and the shape a vanishing vector of
  squared length 3 gives.
* `affineEquiv_of_nerveIso_progression` : the triad theorem for three equally spaced notes placed
  anywhere.
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n : ℕ}

/-! ### Two equivalence relations -/

theorem AffineEquiv.refl (A : Finset (ZMod n)) : AffineEquiv A A :=
  ⟨1, 1, 0, one_mul 1, by simp⟩

theorem AffineEquiv.symm {A B : Finset (ZMod n)} (h : AffineEquiv A B) : AffineEquiv B A := by
  obtain ⟨u, v, b, huv, rfl⟩ := h
  refine ⟨v, u, -(v * b), by rw [mul_comm]; exact huv, ?_⟩
  rw [image_image]
  have : ((fun x => v * x + -(v * b)) ∘ fun x => u * x + b) = id := by
    funext x
    simp only [Function.comp_apply, id]
    linear_combination x * huv
  rw [this, image_id]

theorem AffineEquiv.trans {A B C : Finset (ZMod n)} (h₁ : AffineEquiv A B)
    (h₂ : AffineEquiv B C) : AffineEquiv A C := by
  obtain ⟨u, v, b, huv, rfl⟩ := h₁
  obtain ⟨u', v', b', huv', rfl⟩ := h₂
  refine ⟨u' * u, v * v', u' * b + b', by linear_combination (u' * v') * huv + huv', ?_⟩
  rw [image_image]
  refine image_congr fun x _ => ?_
  simp only [Function.comp_apply]
  ring

theorem NerveIso.symm {A B : Finset (ZMod n)} (h : NerveIso A B) : NerveIso B A := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.symm, fun s => ?_⟩
  have hmap : (s.map e.symm.toEmbedding).map e.toEmbedding = s := by ext z; simp
  rw [h (s.map e.symm.toEmbedding), hmap]

theorem NerveIso.trans {A B C : Finset (ZMod n)} (h₁ : NerveIso A B) (h₂ : NerveIso B C) :
    NerveIso A C := by
  obtain ⟨e₁, h₁⟩ := h₁
  obtain ⟨e₂, h₂⟩ := h₂
  refine ⟨e₁.trans e₂, fun s => ?_⟩
  rw [h₁ s, h₂ (s.map e₁.toEmbedding), map_map]
  rfl

/-- A triad can be moved so that one of its notes is `0`. -/
theorem exists_affineEquiv_zero {A : Finset (ZMod n)} (hA : A.card = 3) :
    ∃ a b : ZMod n, AffineEquiv A {0, a, b} ∧ ({0, a, b} : Finset (ZMod n)).card = 3 := by
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := card_eq_three.mp hA
  refine ⟨q - p, r - p, ⟨1, 1, -p, one_mul 1, ?_⟩, card_eq_three.mpr ⟨0, q - p, r - p,
    (sub_ne_zero.mpr hpq.symm).symm, (sub_ne_zero.mpr hpr.symm).symm,
    fun hh => hqr (sub_left_injective hh), rfl⟩⟩
  have e1 : 1 * p + -p = 0 := by ring
  have e2 : 1 * q + -p = q - p := by ring
  have e3 : 1 * r + -p = r - p := by ring
  rw [image_insert, image_insert, image_singleton, e1, e2, e3]

/-! ### The short vectors -/

/-- The lattice vectors of squared length 3. -/
def threeVectors : Finset (ℤ × ℤ) := {(1, 1), (2, -1), (-1, 2), (-1, -1), (-2, 1), (1, -2)}

/-- A lattice vector of squared length at most 9 is zero, a unit vector, of squared length 3,
twice a unit vector, of squared length 7, or three times a unit vector. -/
theorem short_cases : ∀ v ∈ shortVectors, v = 0 ∨ v ∈ hexUnits ∨ v ∈ threeVectors ∨
    (∃ u ∈ hexUnits, v = u + u) ∨ v ∈ sevenVectors ∨ ∃ u ∈ hexUnits, v = u + u + u := by
  decide +kernel

/-- The six directions of a triad are not zero. -/
theorem lat_ne_zero_of_card {a b : ZMod n} (hc : ({0, a, b} : Finset (ZMod n)).card = 3) :
    ∀ u ∈ hexUnits, lat a b u ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := ne_of_card_eq_three hc
  intro u hu h0
  simp only [hexUnits, mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [lat] at h0 <;> push_cast at h0
  · exact h1 (by linear_combination -h0)
  · exact h2 (by linear_combination -h0)
  · exact h3 (by linear_combination -h0)
  · exact h1 (by linear_combination h0)
  · exact h2 (by linear_combination h0)
  · exact h3 (by linear_combination h0)

/-- A triad with a lattice vector of squared length 3 wound onto zero is equally spaced. -/
theorem shape_of_three {a b : ZMod n} (hv : ∃ v ∈ threeVectors, lat a b v = 0) :
    ∃ t c : ZMod n, ({0, a, b} : Finset (ZMod n)) = {t, t + c, t + c + c} := by
  have R : a + b = 0 ∨ b = a + a ∨ a = b + b := by
    obtain ⟨v, hv, h0⟩ := hv
    simp only [threeVectors, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [lat] at h0 <;>
      push_cast at h0
    · exact Or.inl (by linear_combination h0)
    · exact Or.inr (Or.inl (by linear_combination -h0))
    · exact Or.inr (Or.inr (by linear_combination -h0))
    · exact Or.inl (by linear_combination -h0)
    · exact Or.inr (Or.inl (by linear_combination h0))
    · exact Or.inr (Or.inr (by linear_combination h0))
  rcases R with hs | hs | hs
  · refine ⟨b, a, ?_⟩
    have e1 : b + a = 0 := by rw [add_comm]; exact hs
    rw [e1, zero_add]
    ext z; simp only [mem_insert, mem_singleton]; tauto
  · exact ⟨0, a, by rw [zero_add, ← hs]⟩
  · refine ⟨0, b, ?_⟩
    rw [zero_add, ← hs]
    ext z; simp only [mem_insert, mem_singleton]; tauto

variable [NeZero n]

/-! ### The cases, for a triad moved anywhere -/

/-- The triad theorem for three equally spaced notes `{t, t + c, t + 2c}`. -/
theorem affineEquiv_of_nerveIso_progression {A : Finset (ZMod n)} {t c a' b' : ZMod n}
    (hA : A = {t, t + c, t + c + c}) (hAc : A.card = 3) (hN : NerveIso A {0, a', b'}) :
    AffineEquiv A {0, a', b'} := by
  obtain ⟨h1, h2, -⟩ := ne_of_card_eq_three (p := t) (q := t + c) (r := t + c + c) (hA ▸ hAc)
  have hc : c ≠ 0 := fun hh => h1 (by rw [hh, add_zero])
  have hc2 : c + c ≠ 0 := fun hh => h2 (by linear_combination -hh)
  have hT : AffineEquiv ({0, c, c + c} : Finset (ZMod n)) A := by
    refine ⟨1, 1, t, one_mul 1, ?_⟩
    have e1 : 1 * 0 + t = t := by ring
    have e2 : 1 * c + t = t + c := by ring
    have e3 : 1 * (c + c) + t = t + c + c := by ring
    rw [hA, image_insert, image_insert, image_singleton, e1, e2, e3]
  obtain ⟨e, h⟩ := hT.nerveIso.trans hN
  exact hT.symm.trans (affineEquiv_of_nerveIso_equallySpaced hc hc2 e h)

end OrbitCover
