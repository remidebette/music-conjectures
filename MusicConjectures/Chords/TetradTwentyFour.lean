module

public import MusicConjectures.Chords.TetradNerve

/-!
# Four-note chords in quarter tones

On 24 degrees, the note clock of quarter tones, half the note clock is 12 quarter tones, a tritone.
By `nerveIso_tetrad_iff` the nerve of the orbit cover confuses two chords of four notes, beyond
affine maps, only when one note has moved by a tritone. Here is the list: exactly four pairs, up to
affine maps (`nerveIso_twentyFour_iff`, `not_affineEquiv_confusedPairs`). It is a case of the theorem
of H. Koike and I. Kovács ("Isomorphic tetravalent cyclic Haar graphs", Ars Math. Contemp. 7 (2014),
215–235, arXiv:1212.3208, Theorem 1.1, p. 2), who state it for connected chords: the pair `(3, 9)`,
whose notes are all multiples of 3, is not one of theirs.
-/

@[expose] public section

open Finset

namespace OrbitCover

/-- The notes `b` and `c` of the four pairs `{0, 12, b, c}` and `{0, 12, b, c + 12}`. -/
def confusedPairs : List (ZMod 24 × ZMod 24) := [(1, 11), (1, 3), (1, 7), (3, 9)]

/-- An affine map sends the first chord to the second: a search over the units, which are their own
inverses on 24 degrees. -/
def affineSearch (A B : Finset (ZMod 24)) : Bool :=
  ([1, 5, 7, 11, 13, 17, 19, 23] : List (ZMod 24)).any fun u =>
    (List.finRange 24).any fun t : ZMod 24 => decide (A.image (fun x => u * x + t) = B)

theorem affineSearch_iff {A B : Finset (ZMod 24)} : affineSearch A B = true ↔ AffineEquiv A B := by
  have units : ∀ u ∈ ([1, 5, 7, 11, 13, 17, 19, 23] : List (ZMod 24)), u * u = 1 := by decide
  have mem : ∀ u v : ZMod 24, u * v = 1 →
      u ∈ ([1, 5, 7, 11, 13, 17, 19, 23] : List (ZMod 24)) := by decide
  constructor
  · intro h
    obtain ⟨u, hu, h⟩ := List.any_eq_true.mp h
    obtain ⟨t, -, h⟩ := List.any_eq_true.mp h
    exact ⟨u, u, t, units u hu, of_decide_eq_true h⟩
  · rintro ⟨u, v, t, huv, h⟩
    exact List.any_eq_true.mpr ⟨u, mem u v huv,
      List.any_eq_true.mpr ⟨t, List.mem_finRange t, decide_eq_true h⟩⟩

set_option maxRecDepth 100000 in
/-- Half twins on 24 degrees are affinely equivalent or one of the four pairs. -/
theorem twins_twentyFour : ∀ b c : ZMod 24,
    (∀ k : Fin 24, (k.val : ZMod 24) * (c - b) = 0 ↔ (k.val : ZMod 24) * (c - b + 12) = 0) →
    ({0, 12, b, c} : Finset (ZMod 24)).card = 4 →
    (affineSearch {0, 12, b, c} {0, 12, b, c + 12} || confusedPairs.any fun p =>
      (affineSearch {0, 12, b, c} {0, 12, p.1, p.2} &&
        affineSearch {0, 12, b, c + 12} {0, 12, p.1, p.2 + 12}) ||
      (affineSearch {0, 12, b, c} {0, 12, p.1, p.2 + 12} &&
        affineSearch {0, 12, b, c + 12} {0, 12, p.1, p.2})) = true := by
  decide +kernel

/-- The two chords of each pair are not affinely equivalent. -/
theorem not_affineEquiv_confusedPairs : ∀ p ∈ confusedPairs,
    ¬ AffineEquiv {0, 12, p.1, p.2} {0, 12, p.1, p.2 + 12} := by
  have : ∀ p ∈ confusedPairs,
      affineSearch {0, 12, p.1, p.2} {0, 12, p.1, p.2 + 12} = false := by decide +kernel
  intro p hp h
  rw [← affineSearch_iff, this p hp] at h
  exact Bool.false_ne_true h

/-- **The four-note chords that the nerve confuses in quarter tones**: four pairs, up to affine
maps. -/
theorem nerveIso_twentyFour_iff {A B : Finset (ZMod 24)} (hA : A.card = 4) (hB : B.card = 4) :
    NerveIso A B ↔ AffineEquiv A B ∨ ∃ p ∈ confusedPairs,
      (AffineEquiv A {0, 12, p.1, p.2} ∧ AffineEquiv B {0, 12, p.1, p.2 + 12}) ∨
      (AffineEquiv A {0, 12, p.1, p.2 + 12} ∧ AffineEquiv B {0, 12, p.1, p.2}) := by
  rw [nerveIso_tetrad_iff hA hB]
  constructor
  · rintro (h | ⟨h, b, c, hn, H, hA', hB'⟩)
    · exact .inl h
    obtain rfl : h = 12 := by omega
    rw [Nat.cast_ofNat] at H hA' hB'
    have hcard : ({0, 12, b, c} : Finset (ZMod 24)).card = 4 := by
      obtain ⟨u, v, t, huv, h⟩ := hA'
      rw [← h, card_image_of_injective _ fun x y hxy => ?_, hA]
      have hxy' : u * x + t = u * y + t := hxy
      linear_combination v * hxy' - (x - y) * huv
    have key := twins_twentyFour b c (fun k => H k.val) hcard
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, affineSearch_iff] at key
    rcases key with h | ⟨p, hp, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
    · exact .inl ((hA'.trans h).trans hB'.symm)
    · exact .inr ⟨p, hp, .inl ⟨hA'.trans h₁, hB'.trans h₂⟩⟩
    · exact .inr ⟨p, hp, .inr ⟨hA'.trans h₁, hB'.trans h₂⟩⟩
  · rintro (h | ⟨p, hp, h⟩)
    · exact .inl h
    have H : ∀ p ∈ confusedPairs, ∀ k : ZMod 24,
        k * (p.2 - p.1) = 0 ↔ k * (p.2 - p.1 + 12) = 0 := by decide +kernel
    have twins : HalfTwins ({0, 12, p.1, p.2} : Finset (ZMod 24)) {0, 12, p.1, p.2 + 12} :=
      ⟨12, p.1, p.2, rfl, fun k => H p hp k, AffineEquiv.refl _, AffineEquiv.refl _⟩
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact .inr ((twins.symm.of_affineEquiv h₂).symm.of_affineEquiv h₁)
    · exact .inr ((twins.of_affineEquiv h₂).symm.of_affineEquiv h₁)

end OrbitCover
