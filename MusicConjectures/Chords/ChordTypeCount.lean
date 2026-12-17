module

public import MusicConjectures.Chords.OrbitCoverLibrary
public import MusicConjectures.Harmony.ChordVocabulary
public import PaperLib.Combinatorics.Words.NecklacePeriod

/-!
# How many chord types: primitive covers and necklaces

A **chord type** of `k` notes on `n` degrees is a chord up to translation, that is an orbit cover.
When `k` and `n` are coprime (a **primitive** cover: D. Flieder, *A theory of scales and orbit
covers*, arXiv:2604.02373, Definition 3.2, p. 9), every cover has exactly `n` chords, so the
`n.choose k` chords fall into `n.choose k / n` types.

* `card_chordTypes_mul` : the number of chord types times `n` is `n.choose k`, for coprime `k`
  and `n`. For 3 notes on 7 degrees this is the 5 types of Flieder's Theorem 3.1 (p. 8),
  `card_chordTypes_seven`; 4 notes on 7 degrees also give 5.
* `card_aperiodic_necklaces_mul` : the same number is the count of aperiodic binary necklaces of
  `n` beads with `k` beads set, by the formula proved in PaperLib (`card_weight_isAperiodic_mul`,
  `PaperLib/Combinatorics/Words/NecklacePeriod.lean`; PaperLib is AI-written and agent-reviewed).
  A chord type is such a necklace (the beads set are its notes): the correspondence is
  `chordTypeEquiv` in `ChordTypeNecklace.lean`, for every `k`.

For every `k`, coprime to `n` or not, `KnownResults/Combinatorics/Enumerative/ChordNecklaces.lean`
counts the chords up to transposition by Burnside's lemma
(`ChordNecklaces.mul_transpositionClassCount`), for example 80 hexachords on 12 notes
(`ChordNecklaces.transpositionClassCount_twelve_six`), where some chords are periodic and a class
can have fewer than `n` chords.
-/

@[expose] public section

namespace OrbitCover

open Finset

variable {n : ℕ} [NeZero n]

/-- The chord types of `k` notes on `n` degrees: the orbit covers of the chords of `k` notes. -/
def chordTypes (n k : ℕ) [NeZero n] : Finset (Finset (Finset (ZMod n))) :=
  ((univ : Finset (ZMod n)).powersetCard k).image orbitCover

omit [NeZero n] in
theorem card_translate (i : ZMod n) (A : Finset (ZMod n)) : (translate i A).card = A.card :=
  card_image_of_injective _ (add_left_injective i)

/-- The chords with the same cover as `A` are the chords of the cover of `A`. -/
theorem orbitCover_eq_iff {A B : Finset (ZMod n)} :
    orbitCover B = orbitCover A ↔ B ∈ orbitCover A := by
  constructor
  · intro h
    rw [← h, mem_orbitCover]
    exact ⟨0, translate_zero B⟩
  · intro h
    obtain ⟨i, rfl⟩ := mem_orbitCover.mp h
    exact orbitCover_translate i A

/-- **Primitive covers.** For `k` coprime to `n`, the number of chord types of `k` notes times `n`
is the number of chords of `k` notes. -/
theorem card_chordTypes_mul {k : ℕ} (h : k.Coprime n) : (chordTypes n k).card * n = n.choose k := by
  have hfib : ∀ c ∈ chordTypes n k,
      (((univ : Finset (ZMod n)).powersetCard k).filter fun B => orbitCover B = c).card = n := by
    intro c hc
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hc
    have hAk : A.card = k := (mem_powersetCard.mp hA).2
    have : ((univ : Finset (ZMod n)).powersetCard k).filter (fun B => orbitCover B = orbitCover A)
        = orbitCover A := by
      ext B
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and, orbitCover_eq_iff]
      constructor
      · exact fun hB => hB.2
      · intro hB
        obtain ⟨i, rfl⟩ := mem_orbitCover.mp hB
        exact ⟨by rw [card_translate, hAk], hB⟩
    rw [this, card_orbitCover_of_coprime (by rwa [hAk])]
  have := card_eq_sum_card_image orbitCover ((univ : Finset (ZMod n)).powersetCard k)
  rw [card_powersetCard, card_univ, ZMod.card] at this
  unfold chordTypes at hfib ⊢
  rw [this, sum_congr rfl hfib, sum_const, smul_eq_mul]

/-- Five types of triads on 7 degrees (Flieder, Theorem 3.1), and five types of four-note
chords. -/
theorem card_chordTypes_seven : (chordTypes 7 3).card = 5 ∧ (chordTypes 7 4).card = 5 := by
  have h3 := card_chordTypes_mul (n := 7) (k := 3) (by decide)
  have h4 := card_chordTypes_mul (n := 7) (k := 4) (by decide)
  have e3 : Nat.choose 7 3 = 35 := by decide
  have e4 : Nat.choose 7 4 = 35 := by decide
  omega

/-- The aperiodic binary necklaces of `n` beads with `k` beads set, for `k` coprime to `n`: their
number times `n` is `n.choose k`, the same as the chord types. -/
theorem card_aperiodic_necklaces_mul {k : ℕ} (h : k.Coprime n) :
    n * Fintype.card {x : Necklace Bool n // x.weight = k ∧ x.IsAperiodic} = n.choose k := by
  have := Necklace.card_weight_isAperiodic_mul n k
  rw [show n.gcd k = 1 from h.symm] at this
  simp only [Nat.divisors_one, sum_singleton, Nat.div_one] at this
  rw [ArithmeticFunction.isMultiplicative_moebius.map_one, one_mul] at this
  exact_mod_cast this

end OrbitCover
