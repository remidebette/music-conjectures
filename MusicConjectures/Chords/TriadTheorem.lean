module

public import MusicConjectures.Chords.TriadOneThree

/-!
# The triad theorem on a number of degrees prime to 6

Two triads with isomorphic nerves are affinely equivalent. This is a theorem of D. Wiedemann and
M. E. Zieve for every number of degrees ("Equivalence of sparse circulants: the bipartite Ádám
problem", arXiv:0706.1567, Theorem 1.1, p. 2), proved there with sums of roots of unity. Here it
is proved **when the number of degrees is prime to 6**, by the geometry of the Tonnetz alone.

A triad `{0, a, b}` winds the triangular lattice onto the indices (`lat`). Either no lattice
vector of squared length at most 9 goes to zero (general position, `TriadRigidity`), or one does,
and its squared length is 1, 3, 4, 7 or 9 (`short_cases`):

* 1 : two notes of the triad coincide, excluded;
* 3 : three equally spaced notes (`TriadEquallySpaced`);
* 4 : two notes half the note clock apart, impossible on an odd number of degrees;
* 7 : the shape `{0, c, 3c}` (`TriadOneThree`);
* 9 : two notes a third of the note clock apart, impossible when 3 does not divide the number of
  degrees.

So:

* `AffineEquiv.refl`, `AffineEquiv.symm`, `AffineEquiv.trans`, `NerveIso.symm`, `NerveIso.trans` :
  both relations are equivalence relations.
* `affineEquiv_of_nerveIso_triad_coprime_six`, `triadNerveConverse_of_coprime_six` : **the triad
  theorem on `n` degrees, `n` prime to 6.**

The family 4 is in `TriadHalf`, which extends the theorem to every number of degrees not
divisible by 3. The family 9 is in `TriadThird`, which proves the theorem on every number of
degrees, 12 included.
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

/-- A non-zero index killed by the prime `p` exists only when `p` divides the number of
degrees. -/
theorem dvd_of_torsion (p : ℕ) [Fact p.Prime] {x : ZMod n} (hx : (p : ZMod n) * x = 0)
    (hx0 : x ≠ 0) : p ∣ n := by
  have ho : addOrderOf x = p := addOrderOf_eq_prime (by rw [nsmul_eq_mul]; exact hx) hx0
  have := addOrderOf_dvd_card (x := x)
  rwa [ZMod.card, ho] at this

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

/-- The triad theorem for the shape `{t, t + c, t + 3c}`, on a number of degrees prime to 6. -/
theorem affineEquiv_of_nerveIso_oneThree_coprime (hn : n.Coprime 6) {A : Finset (ZMod n)}
    {t c a' b' : ZMod n} (hA : A = {t, t + c, t + c + c + c}) (hAc : A.card = 3)
    (hN : NerveIso A {0, a', b'}) : AffineEquiv A {0, a', b'} := by
  obtain ⟨h1, h2, -⟩ :=
    ne_of_card_eq_three (p := t) (q := t + c) (r := t + c + c + c) (hA ▸ hAc)
  have hc : c ≠ 0 := fun hh => h1 (by rw [hh, add_zero])
  have hc3 : c + c + c ≠ 0 := fun hh => h2 (by linear_combination -hh)
  have hT : AffineEquiv ({0, c, c + c + c} : Finset (ZMod n)) A := by
    refine ⟨1, 1, t, one_mul 1, ?_⟩
    have e1 : 1 * 0 + t = t := by ring
    have e2 : 1 * c + t = t + c := by ring
    have e3 : 1 * (c + c + c) + t = t + c + c + c := by ring
    rw [hA, image_insert, image_insert, image_singleton, e1, e2, e3]
  by_cases h5 : (5 : ZMod n) * c = 0
  · -- then the three notes are equally spaced, with step `3c`
    have e6 : c + c + c + (c + c + c) = c := by linear_combination h5
    have hset : ({0, c, c + c + c} : Finset (ZMod n)) =
        {0, c + c + c, c + c + c + (c + c + c)} := by
      rw [e6]; ext z; simp only [mem_insert, mem_singleton]; tauto
    rw [hset] at hT
    obtain ⟨e, h⟩ := hT.nerveIso.trans hN
    exact hT.symm.trans (affineEquiv_of_nerveIso_equallySpaced hc3 (by rw [e6]; exact hc) e h)
  · have u2 : IsUnit (2 : ZMod n) := by
      have := (ZMod.isUnit_iff_coprime 2 n).mpr (hn.coprime_dvd_right (by norm_num : 2 ∣ 6)).symm
      exact_mod_cast this
    have u3 : IsUnit (3 : ZMod n) := by
      have := (ZMod.isUnit_iff_coprime 3 n).mpr (hn.coprime_dvd_right (by norm_num : 3 ∣ 6)).symm
      exact_mod_cast this
    have hord : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → (k : ZMod n) * c ≠ 0 := by
      intro k hk1 hk6 hk
      interval_cases k <;> push_cast at hk
      · exact hc (by linear_combination hk)
      · exact hc (u2.mul_right_eq_zero.mp hk)
      · exact hc (u3.mul_right_eq_zero.mp hk)
      · exact hc (u2.mul_right_eq_zero.mp (u2.mul_right_eq_zero.mp (by linear_combination hk)))
      · exact h5 hk
      · exact hc (u3.mul_right_eq_zero.mp (u2.mul_right_eq_zero.mp (by linear_combination hk)))
    obtain ⟨e, h⟩ := hT.nerveIso.trans hN
    exact hT.symm.trans (affineEquiv_of_nerveIso_oneThree hord e h)

/-! ### The theorem -/

/-- **The triad theorem on a number of degrees prime to 6**, for triads written from `0`. -/
theorem affineEquiv_of_nerveIso_triad_coprime_six (hn : n.Coprime 6) {a b a' b' : ZMod n}
    (hc : ({0, a, b} : Finset (ZMod n)).card = 3)
    (hN : NerveIso ({0, a, b} : Finset (ZMod n)) {0, a', b'}) :
    AffineEquiv ({0, a, b} : Finset (ZMod n)) {0, a', b'} := by
  have c2 : Nat.Coprime 2 n := (hn.coprime_dvd_right (by norm_num : 2 ∣ 6)).symm
  have c3 : Nat.Coprime 3 n := (hn.coprime_dvd_right (by norm_num : 3 ∣ 6)).symm
  have h2n : ¬ 2 ∣ n := fun hh => by have := Nat.Coprime.eq_one_of_dvd c2 hh; omega
  have h3n : ¬ 3 ∣ n := fun hh => by have := Nat.Coprime.eq_one_of_dvd c3 hh; omega
  have hnz := lat_ne_zero_of_card hc
  by_cases hg : IsGenericTriad a b
  · obtain ⟨e, h⟩ := hN
    exact affineEquiv_of_nerveIso_generic hg e h
  unfold IsGenericTriad at hg
  push Not at hg
  obtain ⟨v, hv, h0, hv0⟩ := hg
  rcases short_cases v hv with hh | hh | hh | ⟨u, hu, rfl⟩ | hh | ⟨u, hu, rfl⟩
  · exact absurd hh hv0
  · exact absurd h0 (hnz v hh)
  · obtain ⟨t, c, hA⟩ := shape_of_three ⟨v, hh, h0⟩
    exact affineEquiv_of_nerveIso_progression hA hc hN
  · rw [lat_add] at h0
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact absurd (dvd_of_torsion 2 (x := lat a b u) (by push_cast; linear_combination h0)
      (hnz u hu)) h2n
  · obtain ⟨t, c, hA⟩ := shape_of_seven ⟨v, hh, h0⟩
    exact affineEquiv_of_nerveIso_oneThree_coprime hn hA hc hN
  · rw [lat_add, lat_add] at h0
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact absurd (dvd_of_torsion 3 (x := lat a b u) (by push_cast; linear_combination h0)
      (hnz u hu)) h3n

/-- **The triad theorem on a number of degrees prime to 6**: two triads with isomorphic nerves
are affinely equivalent. For 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, ... degrees. -/
theorem triadNerveConverse_of_coprime_six (hn : n.Coprime 6) : TriadNerveConverse n := by
  intro A B hA hB hN
  obtain ⟨a, b, hAa, hc⟩ := exists_affineEquiv_zero hA
  obtain ⟨a', b', hBb, -⟩ := exists_affineEquiv_zero hB
  have hN' : NerveIso ({0, a, b} : Finset (ZMod n)) {0, a', b'} :=
    (hAa.symm.nerveIso.trans hN).trans hBb.nerveIso
  exact (hAa.trans (affineEquiv_of_nerveIso_triad_coprime_six hn hc hN')).trans hBb.symm

/-- The triad theorem on the 19 and 31 degrees of the two meantone-like equal temperaments. -/
theorem triadNerveConverse_nineteen_thirtyOne : TriadNerveConverse 19 ∧ TriadNerveConverse 31 :=
  ⟨triadNerveConverse_of_coprime_six (by decide), triadNerveConverse_of_coprime_six (by decide)⟩

end OrbitCover
