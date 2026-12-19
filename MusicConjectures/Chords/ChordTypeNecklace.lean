module

public import MusicConjectures.Chords.ChordTypeCount
public import KnownResults.Combinatorics.Enumerative.ChordNecklaces
public import PaperLib.Combinatorics.Words.NecklacePeriod

/-!
# Chord types are necklaces, and how many transpositions each one has

Put the `n` notes in a circle and mark the notes of a chord: up to rotation this is a binary
necklace. Here the correspondence is stated, and the chord types counted, for every `k`.

* `chordTypeEquiv` : the chord types of `k` notes on `n` degrees correspond one to one with the
  binary necklaces of `n` beads with `k` beads set.
* `card_orbitCover_eq_period` : the number of different transpositions of a chord is the period of
  its necklace.
* `card_chordTypes_eq_transpositionClassCount`, `mul_card_chordTypes` : the number of chord types,
  for every `k`, by the formula of `KnownResults/Combinatorics/Enumerative/ChordNecklaces.lean`;
  `card_chordTypes_seven`, five triads on 7 degrees (Flieder, Theorem 3.1, p. 10) and five
  four-note chords (computed here: Flieder states only the triads), is its case `n = 7`.
* `card_chordTypes_with_transpositions` : the number of chord types with exactly `n / d` different
  transpositions. There are none unless `d` divides `k`, and otherwise as many as there are types of
  `k / d` notes on `n / d` degrees with no symmetry, which Möbius inversion counts.
* `card_chordTypes_twelve_three`, `_four`, `_six` : on 12 notes, the chords of limited transposition
  (O. Messiaen's term). Among the 80 types of six notes, 75 have 12 transpositions, 3 have 6, one
  has 4 and one (the whole-tone scale) has 2.

**Sources.** The necklace counts are PaperLib's (`Necklace.card_weight_freq_eq`,
`Necklace.card_weight_isAperiodic_mul`, `Necklace.card_fiber_mk`,
`PaperLib/Combinatorics/Words/NecklacePeriod.lean`; AI-written and agent-reviewed). Rhythms and
scales as necklaces: G. T. Toussaint, *The Geometry of Musical Rhythm*, 2nd ed., CRC Press (2019),
doi:10.1201/9781351247771, ch. 14.
-/

@[expose] public section

namespace OrbitCover

open Finset

variable {n : ℕ} [NeZero n]

/-! ### A chord as a word of beads -/

/-- The beads `0, ..., n - 1` are the notes of `ZMod n`. -/
def beadEquiv (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := (i : ℕ)
  invFun x := ⟨x.val, x.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_cast_of_lt i.2)
  right_inv x := ZMod.natCast_zmod_val x

/-- A chord, read as a word of `n` beads where the beads set are its notes. -/
def wordEquiv (n : ℕ) [NeZero n] : Finset (ZMod n) ≃ (Fin n → Bool) where
  toFun A i := decide (beadEquiv n i ∈ A)
  invFun v := univ.filter fun x => v ((beadEquiv n).symm x) = true
  left_inv A := by ext x; simp
  right_inv v := by funext i; simp

theorem beadEquiv_shift (k : ℕ) (i : Fin n) :
    beadEquiv n (((TauCeti.cyclicShiftPerm n) ^ k) i) = beadEquiv n i + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    have step : ∀ j : Fin n, beadEquiv n (TauCeti.cyclicShiftPerm n j) = beadEquiv n j + 1 := by
      intro j
      change (((TauCeti.cyclicShiftPerm n j : Fin n) : ℕ) : ZMod n) = ((j : ℕ) : ZMod n) + 1
      rw [TauCeti.cyclicShiftPerm_apply_val, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
    rw [step, ih]; push_cast; ring

/-- Transposing the chord rotates the word. -/
theorem wordEquiv_translate (k : ℕ) (A : Finset (ZMod n)) :
    wordEquiv n (translate (k : ZMod n) A) = wordRotate n k (wordEquiv n A) := by
  funext i
  rw [wordRotate_apply]
  have h := beadEquiv_shift k ((((TauCeti.cyclicShiftPerm n) ^ k).symm) i)
  rw [Equiv.apply_symm_apply] at h
  simp only [wordEquiv, Equiv.coe_fn_mk, mem_translate, h, add_sub_cancel_right]

/-- The necklace of a chord. -/
def necklace (A : Finset (ZMod n)) : Necklace Bool n := Necklace.mk (wordEquiv n A)

/-- Two chords have the same necklace exactly when they have the same cover. -/
theorem necklace_eq_iff {A B : Finset (ZMod n)} :
    necklace A = necklace B ↔ orbitCover A = orbitCover B := by
  rw [eq_comm (a := orbitCover A), orbitCover_eq_iff, mem_orbitCover, necklace, necklace,
    Necklace.mk_eq_mk_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, (wordEquiv n).injective (by rw [wordEquiv_translate, hk])⟩
  · rintro ⟨i, hi⟩
    exact ⟨i.val, by rw [← wordEquiv_translate, ZMod.natCast_zmod_val, hi]⟩

theorem weight_necklace (A : Finset (ZMod n)) : (necklace A).weight = A.card := by
  rw [necklace, Necklace.weight_mk]
  refine card_bij (fun i _ => beadEquiv n i) ?_ (fun _ _ _ _ h => (beadEquiv n).injective h) ?_
  · intro i hi; simpa [wordEquiv] using hi
  · intro x hx; exact ⟨(beadEquiv n).symm x, by simpa [wordEquiv] using hx, by simp⟩

/-- **The number of different transpositions of a chord** is the period of its necklace. -/
theorem card_orbitCover_eq_period (A : Finset (ZMod n)) :
    (orbitCover A).card = (necklace A).period := by
  classical
  rw [← Necklace.card_fiber_mk (necklace A), ← Fintype.card_coe]
  refine Fintype.card_congr ((wordEquiv n).subtypeEquiv fun B => ?_)
  rw [← orbitCover_eq_iff, ← necklace_eq_iff, necklace]

/-- The chords of a type all have the same necklace, and every necklace of weight `k` is the
necklace of a type of `k` notes. -/
theorem mem_chordTypes {k : ℕ} {c : Finset (Finset (ZMod n))} :
    c ∈ chordTypes n k ↔ ∃ A : Finset (ZMod n), A.card = k ∧ orbitCover A = c := by
  simp [chordTypes, mem_powersetCard]

/-- **Chord types are necklaces.** The chord types of `k` notes on `n` degrees correspond one to one
with the binary necklaces of `n` beads with `k` beads set; a type with `m` chords has a necklace of
period `m`. -/
theorem exists_chordTypeEquiv (n k : ℕ) [NeZero n] :
    ∃ e : chordTypes n k ≃ {x : Necklace Bool n // x.weight = k},
      (∀ A : Finset (ZMod n), ∀ h : orbitCover A ∈ chordTypes n k,
        (e ⟨orbitCover A, h⟩).1 = necklace A) ∧ ∀ c, (e c).1.period = c.1.card := by
  classical
  have ex : ∀ c : chordTypes n k, ∃ A : Finset (ZMod n), A.card = k ∧ orbitCover A = c.1 :=
    fun c => mem_chordTypes.mp c.2
  choose r hr hrc using ex
  let f : chordTypes n k → {x : Necklace Bool n // x.weight = k} := fun c =>
    ⟨necklace (r c), by rw [weight_necklace, hr]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro c d h
      have := necklace_eq_iff.mp (congrArg Subtype.val h)
      exact Subtype.ext (by rw [← hrc c, ← hrc d, this])
    · rintro ⟨x, hx⟩
      induction x using Necklace.ind with
      | h v =>
        have hv : necklace ((wordEquiv n).symm v) = Necklace.mk v := by
          rw [necklace, Equiv.apply_symm_apply]
        have hk : ((wordEquiv n).symm v).card = k := by rw [← weight_necklace, hv, hx]
        refine ⟨⟨orbitCover ((wordEquiv n).symm v), mem_chordTypes.mpr ⟨_, hk, rfl⟩⟩, ?_⟩
        exact Subtype.ext ((necklace_eq_iff.mpr (hrc _)).trans hv)
  refine ⟨Equiv.ofBijective f hf, fun A h => necklace_eq_iff.mpr (hrc ⟨_, h⟩), fun c => ?_⟩
  exact (card_orbitCover_eq_period (r c)).symm.trans (congrArg card (hrc c))

/-- The correspondence of `exists_chordTypeEquiv`. -/
noncomputable def chordTypeEquiv (n k : ℕ) [NeZero n] :
    chordTypes n k ≃ {x : Necklace Bool n // x.weight = k} :=
  (exists_chordTypeEquiv n k).choose

theorem chordTypeEquiv_apply {k : ℕ} (A : Finset (ZMod n)) (h : orbitCover A ∈ chordTypes n k) :
    (chordTypeEquiv n k ⟨orbitCover A, h⟩).1 = necklace A :=
  (exists_chordTypeEquiv n k).choose_spec.1 A h

theorem period_chordTypeEquiv {k : ℕ} (c : chordTypes n k) :
    (chordTypeEquiv n k c).1.period = c.1.card :=
  (exists_chordTypeEquiv n k).choose_spec.2 c

/-! ### How many chord types -/

/-- The chord types are the classes of chords up to transposition. -/
theorem card_chordTypes_eq_transpositionClassCount (n k : ℕ) [NeZero n] :
    (chordTypes n k).card = ChordNecklaces.transpositionClassCount n k := by
  classical
  let cover : ChordNecklaces.ChordCard n k → chordTypes n k := fun s =>
    ⟨orbitCover s.1, mem_chordTypes.mpr ⟨s.1, s.2, rfl⟩⟩
  have rel : ∀ s t : ChordNecklaces.ChordCard n k,
      MulAction.orbitRel (Multiplicative (ZMod n)) _ s t ↔ cover s = cover t := by
    intro s t
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, Subtype.mk.injEq, orbitCover_eq_iff,
      mem_orbitCover]
    exact ⟨fun ⟨g, hg⟩ => ⟨g.toAdd, (translate_eq_vadd _ _).trans (congrArg Subtype.val hg)⟩,
      fun ⟨i, hi⟩ => ⟨Multiplicative.ofAdd i,
        Subtype.ext ((translate_eq_vadd _ _).symm.trans hi)⟩⟩
  rw [ChordNecklaces.transpositionClassCount, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (Equiv.ofBijective
    (Quotient.lift cover fun s t h => (rel s t).mp h) ⟨?_, ?_⟩)).symm
  · intro x y
    induction x using Quotient.ind
    induction y using Quotient.ind
    exact fun h => Quotient.sound ((rel _ _).mpr h)
  · rintro ⟨c, hc⟩
    obtain ⟨A, hA, rfl⟩ := mem_chordTypes.mp hc
    exact ⟨Quotient.mk _ ⟨A, hA⟩, rfl⟩

/-- **The number of chord types**, for every number of notes. -/
theorem mul_card_chordTypes (n k : ℕ) [NeZero n] :
    n * (chordTypes n k).card =
      ∑ d ∈ n.divisors, if d ∣ k then Nat.totient d * (n / d).choose (k / d) else 0 := by
  rw [card_chordTypes_eq_transpositionClassCount, ChordNecklaces.mul_transpositionClassCount]

/-- On 7 degrees there are five types of triad (**D. Flieder, *A theory of scales and orbit covers*,
arXiv:2604.02373, Theorem 3.1, p. 10**), and five types of four-note chord: Flieder states only the
triads; the four-note count is computed here from `mul_card_chordTypes` (it is also the triad count
again, by taking complements on 7 degrees). -/
theorem card_chordTypes_seven : (chordTypes 7 3).card = 5 ∧ (chordTypes 7 4).card = 5 := by
  have h3 := mul_card_chordTypes 7 3
  have h4 := mul_card_chordTypes 7 4
  rw [show (∑ d ∈ (7 : ℕ).divisors, if d ∣ 3 then Nat.totient d * (7 / d).choose (3 / d) else 0)
    = 7 * 5 by decide] at h3
  rw [show (∑ d ∈ (7 : ℕ).divisors, if d ∣ 4 then Nat.totient d * (7 / d).choose (4 / d) else 0)
    = 7 * 5 by decide] at h4
  omega

/-- The chord types with `n / d` transpositions are the necklaces of frequency `d`. -/
theorem card_filter_chordTypes (k : ℕ) {d : ℕ} (hd : d ∣ n) :
    ((chordTypes n k).filter fun c => c.card = n / d).card =
      Fintype.card {x : Necklace Bool n // x.weight = k ∧ x.freq = d} := by
  classical
  have hn := NeZero.pos n
  have key : ∀ x : Necklace Bool n, x.period = n / d ↔ x.freq = d := by
    intro x
    have h1 := x.period_mul_freq
    have h2 := Nat.div_mul_cancel hd
    have h3 := x.period_pos
    constructor
    · intro h
      rw [← h] at h2
      exact Nat.eq_of_mul_eq_mul_left h3 (h1.trans h2.symm)
    · intro h; rw [Necklace.period_def, h]
  rw [← Fintype.card_coe]
  refine Fintype.card_congr ?_
  refine (Equiv.subtypeEquivRight fun c => mem_filter).trans ?_
  refine (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ chordTypes n k)
    fun c => c.card = n / d).symm.trans ?_
  refine Equiv.trans ?_
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun x : Necklace Bool n => x.weight = k)
      fun x => x.freq = d)
  exact (chordTypeEquiv n k).subtypeEquiv fun c => by rw [← key, period_chordTypeEquiv]

/-- **The number of chord types with exactly `n / d` different transpositions.** It is zero unless
`d` divides the number of notes. -/
theorem card_chordTypes_with_transpositions (k : ℕ) {d : ℕ} (hd : d ∣ n) :
    (((n / d : ℕ) : ℤ) * ((chordTypes n k).filter fun c => c.card = n / d).card) =
      if d ∣ k then ∑ e ∈ ((n / d).gcd (k / d)).divisors,
        ArithmeticFunction.moebius e * (((n / d) / e).choose ((k / d) / e) : ℤ) else 0 := by
  rw [card_filter_chordTypes k hd, Necklace.card_weight_freq_eq hd]
  split_ifs with h
  · have : NeZero (n / d) := Necklace.neZero_div_of_dvd hd
    exact Necklace.card_weight_isAperiodic_mul (n / d) (k / d)
  · simp

/-! ### Twelve notes: limited transposition -/

private theorem count_eq {k m ans : ℕ} (d : ℕ) (hd : d ∣ n) (hm : m = n / d) (hk : d ∣ k)
    (h : ∑ e ∈ ((n / d).gcd (k / d)).divisors,
      ArithmeticFunction.moebius e * (((n / d) / e).choose ((k / d) / e) : ℤ) = (n / d : ℕ) * ans) :
    ((chordTypes n k).filter fun c => c.card = m).card = ans := by
  have h0 := card_chordTypes_with_transpositions k hd
  rw [ite_eq_left hk, h] at h0
  have hpos : ((n / d : ℕ) : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Necklace.neZero_div_of_dvd hd).ne
  rw [hm]
  exact_mod_cast mul_left_cancel₀ hpos h0

/-- Three notes out of 12: 18 types have 12 transpositions, and one, the augmented triad, has 4. -/
theorem card_chordTypes_twelve_three :
    ((chordTypes 12 3).filter fun c => c.card = 12).card = 18 ∧
      ((chordTypes 12 3).filter fun c => c.card = 4).card = 1 :=
  ⟨count_eq 1 (by decide) rfl (by decide) (by decide +kernel),
    count_eq 3 (by decide) rfl (by decide) (by decide +kernel)⟩

/-- Four notes out of 12: 40 types have 12 transpositions, two have 6 (among them the French sixth)
and one, the diminished seventh, has 3. -/
theorem card_chordTypes_twelve_four :
    ((chordTypes 12 4).filter fun c => c.card = 12).card = 40 ∧
      ((chordTypes 12 4).filter fun c => c.card = 6).card = 2 ∧
      ((chordTypes 12 4).filter fun c => c.card = 3).card = 1 :=
  ⟨count_eq 1 (by decide) rfl (by decide) (by decide +kernel),
    count_eq 2 (by decide) rfl (by decide) (by decide +kernel),
    count_eq 4 (by decide) rfl (by decide) (by decide +kernel)⟩

/-- Six notes out of 12: of the 80 types, 75 have 12 transpositions, three have 6, one has 4 and
one, the whole-tone scale, has 2. -/
theorem card_chordTypes_twelve_six :
    ((chordTypes 12 6).filter fun c => c.card = 12).card = 75 ∧
      ((chordTypes 12 6).filter fun c => c.card = 6).card = 3 ∧
      ((chordTypes 12 6).filter fun c => c.card = 4).card = 1 ∧
      ((chordTypes 12 6).filter fun c => c.card = 2).card = 1 :=
  ⟨count_eq 1 (by decide) rfl (by decide) (by decide +kernel),
    count_eq 2 (by decide) rfl (by decide) (by decide +kernel),
    count_eq 3 (by decide) rfl (by decide) (by decide +kernel),
    count_eq 6 (by decide) rfl (by decide) (by decide +kernel)⟩

end OrbitCover
