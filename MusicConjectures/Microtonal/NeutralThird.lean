module

public import MusicConjectures.Harmony.EndingsByOrder
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Half a fifth: the neutral third, and 24 notes as two chains of fifths

A **neutral third** lies halfway between the minor and the major third; two of them make a fifth.
On a note clock (`ZMod n`, n equal steps to the octave) with fifth `g`, a neutral third is an `h`
with `2 • h = g`. This file reads the chain of the fifth inside the chain of `h`:

* `iv_half`: a place `k` on the chain of `g` is the place `2k` on the chain of `h`;
* `addOrderOf_half`: the order of `h` is that of `g`, or twice it;
* `chain_half`: in the second case the chain of `g` is exactly the even places of the chain of
  `h`, and the odd places are a second chain of fifths, a neutral third away.

**On 24 notes** (quarter tones) the fifth is 14 steps and `h = 7` steps has order 24, twice the
order 12 of the fifth (`twentyFour_split`): the quarter-tone clock is two 12-note chains of fifths,
on the even and the odd steps. This is why everything read on the chain of the fifth on 24 notes
comes out as on 12 (`ClockByOrder.twentyFour`). The split is stated by Wyschnegradsky (*Manual of
Quarter-Tone Harmony*, trans. R. Kaplan, Underwolf 2017 (French original 1932), §10, pp. 4–5) and
by Hába (*Neue Harmonielehre*, 1927; English trans. S. M. Battan, PhD diss., Rochester 1980,
vol. 2, p. 241). On 31 notes the neutral third is 9 steps and has the same order as the fifth
(`neutral_clocks`): one chain holds both. On 12 and 19 notes the fifth has an odd number of steps
and there is no neutral third inside the octave.

**Quarter-tone voice leading** (`quarterTone_neighbours`): on 24 notes, the major, neutral and
minor triads that C major reaches with every voice moving at most a quarter tone. C neutral is
one of them, and C minor is one more such move from C neutral: the parallel move P of the
neo-Riemannian theory is split in two through the neutral triad (Wyschnegradsky, §22, p. 10 and
§40, p. 17, on moves by quarter tones between triads). The list itself is computed here.
-/

@[expose] public section

namespace ProgressionClock

variable {n : ℕ}

/-- **A place on the chain of `g` is twice that place on the chain of a half `h` of `g`.** -/
theorem iv_half (h g : ZMod n) (hg : 2 • h = g) (k : ℤ) : iv g k = iv h (2 * k) := by
  subst hg
  simp only [iv, two_nsmul]
  push_cast
  ring

/-- **The order of a half of `g` is the order of `g` or twice it.** -/
theorem addOrderOf_half (h g : ZMod n) (hg : 2 • h = g) :
    addOrderOf h = addOrderOf g ∨ addOrderOf h = 2 * addOrderOf g := by
  subst hg
  rw [addOrderOf_nsmul' h two_ne_zero]
  have hd : Nat.gcd (addOrderOf h) 2 ∣ 2 := Nat.gcd_dvd_right _ _
  rcases (Nat.dvd_prime Nat.prime_two).1 hd with h1 | h2
  · left; rw [h1, Nat.div_one]
  · right
    have : 2 ∣ addOrderOf h := h2 ▸ Nat.gcd_dvd_left _ _
    rw [h2]; omega

/-- **When the half has twice the order, the chain of `g` is the even places of the chain of
`h`.** -/
theorem chain_half (h g : ZMod n) (hg : 2 • h = g) (ho : addOrderOf h = 2 * addOrderOf g)
    (k : ℤ) : (∃ j : ℤ, iv g j = iv h k) ↔ Even k := by
  constructor
  · rintro ⟨j, hj⟩
    rw [iv_half h g hg, iv_eq_iv, ho] at hj
    have h2 : (2 : ℤ) ∣ 2 * j - k := (Dvd.intro _ (by push_cast; rfl) : (2 : ℤ) ∣ ((2 * addOrderOf g : ℕ) : ℤ)).trans hj
    rw [even_iff_two_dvd]
    omega
  · rintro ⟨j, rfl⟩
    exact ⟨j, by rw [iv_half h g hg]; ring_nf⟩

/-- **On 24 notes** the neutral third (7 steps) is half the fifth (14 steps), with order 24 against
12: the fifths are the even places of its chain. -/
theorem twentyFour_split :
    2 • (7 : ZMod 24) = 14 ∧ addOrderOf (7 : ZMod 24) = 2 * addOrderOf (14 : ZMod 24) ∧
      ∀ k : ℤ, (∃ j : ℤ, iv (14 : ZMod 24) j = iv 7 k) ↔ Even k := by
  have e : 2 • (7 : ZMod 24) = 14 := by decide
  have o : addOrderOf (7 : ZMod 24) = 2 * addOrderOf (14 : ZMod 24) := by
    have a := ZMod.addOrderOf_coe 7 (by norm_num : (24 : ℕ) ≠ 0)
    have b := ZMod.addOrderOf_coe 14 (by norm_num : (24 : ℕ) ≠ 0)
    simp only [Nat.cast_ofNat] at a b
    rw [a, b]; norm_num
  exact ⟨e, o, chain_half 7 14 e o⟩

/-- **The neutral third on the four clocks.** The fifth has an odd number of steps on 12 and 19
notes (no neutral third inside the octave) and an even number on 24 and 31; its half is 7 steps on
24 notes and 9 steps on 31, where it has the order of the fifth itself. -/
theorem neutral_clocks :
    (7 : ZMod 12).val % 2 = 1 ∧ (11 : ZMod 19).val % 2 = 1 ∧
      2 • (7 : ZMod 24) = 14 ∧ 2 • (9 : ZMod 31) = 18 ∧
      addOrderOf (9 : ZMod 31) = addOrderOf (18 : ZMod 31) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  have a := ZMod.addOrderOf_coe 9 (by norm_num : (31 : ℕ) ≠ 0)
  have b := ZMod.addOrderOf_coe 18 (by norm_num : (31 : ℕ) ≠ 0)
  simp only [Nat.cast_ofNat] at a b
  rw [a, b]; norm_num

/-! ## Quarter-tone voice leading -/

/-- A triad on 24 notes: root, third (`t` quarter tones: 8 major, 7 neutral, 6 minor), fifth
(14 quarter tones). -/
def qtTriad (r : ZMod 24) (t : ℕ) : List (ZMod 24) := [r, r + (t : ZMod 24), r + 14]

/-- Two notes at most a quarter tone apart. -/
def qtNear (a b : ZMod 24) : Bool := b - a = 0 ∨ b - a = 1 ∨ a - b = 1

/-- The six orders of three notes. -/
def perms3 : List (ZMod 24) → List (List (ZMod 24))
  | [a, b, c] => [[a, b, c], [a, c, b], [b, a, c], [b, c, a], [c, a, b], [c, b, a]]
  | l => [l]

/-- The major (8), neutral (7) and minor (6) triads, other than `c`, that `c` reaches with every
voice moving at most a quarter tone (root as a step of the clock, third in quarter tones). -/
def qtNeighbours (c : List (ZMod 24)) : List (ℕ × ℕ) :=
  (List.range 24).flatMap fun (x : ℕ) => [8, 7, 6].filterMap fun t =>
    let d := qtTriad ((x : ℕ) : ZMod 24) t
    if d ≠ c ∧ (perms3 c).any (fun p => (List.zip p d).all fun q => qtNear q.1 q.2) then
      some (x, t) else none

/-- **The quarter-tone neighbours of C major and C neutral.** C major reaches C neutral, the three
triads on the quarter tone above (root 1), the major triad a quarter tone below (root 23) and the
minor triad on root 9 (its third rises to the fifth's quarter tone, its root falls). C neutral
reaches C major and C minor (one voice each: the parallel move in two halves) and the triads a
quarter tone around. -/
theorem quarterTone_neighbours :
    qtNeighbours (qtTriad 0 8) = [(0, 7), (1, 8), (1, 7), (1, 6), (9, 6), (23, 8)] ∧
      qtNeighbours (qtTriad 0 7) = [(0, 8), (0, 6), (1, 7), (1, 6), (23, 8), (23, 7)] := by
  decide +kernel

end ProgressionClock
