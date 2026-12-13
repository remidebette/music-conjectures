module

public import MusicConjectures.Metre.Form

/-!
# Three readings of a loop: where it rests, which steps settle, where home is

Hearsight reads loops in two ways that this repository did not use until now, and this file
puts them beside the rules of `Progression.lean`.

**1. Where the loop rests (the loop shape, in the sense of 12tone).** Hearsight's
`MusicSpec/LoopShape.lean` follows the chord-loop model of the 12tone video channel: a root move
is *strong* when it is a half or whole step, a fourth or a fifth, *weak* otherwise (a third, the
tritone, no move); a chord entered by a strong move and left by a weak one is a *destination*,
and the loop *rests* on its destinations. 12tone is not a reference of music theory: "strong",
"weak", "destination" and "rests" are meant here only in that sense. The model needs no key and
sees only roots.

**2. Which steps settle (this repository).** A step settles when the earlier chord may wait for
the later one under the rules of `Progression.lean`: a directed relation, read in a key, with
chord qualities. `settles_strong` ties the two: **every step that settles, other than a
prolongation and the pop II → IV, is a strong root move in the sense of 12tone.** The converse
fails: C → G is strong and settles nothing (`strong_not_settles`). So the shape says where the
motion stops, and the rules say which way it pulls.

**3. Where home is (Hearsight's home rule).** Measured by Hearsight on the McGill Billboard
labels (805 stretches with an annotated tonic; private study, `notes/home_rule.md` in
hearsight-debette), the best ordered test is: the chord that opens the section, then the chord
that lasts longest, then the chord most often reached from its V or its IV. The same data says
that counting only dominant arrivals (as the strong cadences of `homeScore` do) is worse as a
cue alone: 56 % of homes found instead of 68 %, better between I and V, much worse between I
and IV; inside the ordered test the arrival cue changes about one point either way.
`orderedHome` is that test, with `homeScoreCore` last to pick the mode.

**Where the readings part.** On the absent-tonic loop F Dm Am G, the loop rests on F, opens on
F, and `homeScore` points to A minor (`absentTonic_readings`). On the double plagal B♭ F C C,
the ordered test hears B♭ (it opens the loop; Hearsight's rule names a chord, the mode here is
the one `homeScoreCore` prefers), the timed score of `Form.lean` hears C
Mixolydian, as Open Music Theory does (`doublePlagal_readings`): the position cue, the best on
real songs, is the one cue a loop written from another chord than its home gets wrong.

## Sources

* 12tone (video channel), the chord-loop model, as specified in Hearsight's
  `spec/lean/MusicSpec/LoopShape.lean` (`strong`, `role`), not a published theory.
* J. A. Burgoyne, J. Wild and I. Fujinaga, "An Expert Ground-Truth Set for Audio Chord
  Recognition and Music Analysis", ISMIR 2011, pp. 633–638 (the McGill Billboard labels).
* M. Gotham et al., *Open Music Theory*, version 2, "Modal schemas", pp. 629–631 (the double
  plagal heard in Mixolydian); "Fragile, absent, and emergent tonics", pp. 639–642.
-/

@[expose] public section

namespace Progression

/-- A root move from `a` to `b` is strong when it is a half or whole step, a fourth or a fifth.
Taken from Hearsight's `MusicSpec/LoopShape.lean` (`strong`), on `ZMod 12`. -/
def strong (a b : ZMod 12) : Bool := ([1, 2, 5, 7, 10, 11] : List (ZMod 12)).contains (b - a)

theorem ite_eq_some_cases {c : Prop} [Decidable c] {e₁ e₂ : Option Rule} {r : Rule}
    (h : (if c then e₁ else e₂) = some r) : (c ∧ e₁ = some r) ∨ (¬c ∧ e₂ = some r) := by
  by_cases hc : c
  · exact .inl ⟨hc, by simpa [hc] using h⟩
  · exact .inr ⟨hc, by simpa [hc] using h⟩

/-- Closes one branch of `settles_strong`. -/
local macro "close" : tactic => `(tactic| first
  | exact absurd rfl ‹_ ≠ Rule.prolongation›
  | exact absurd rfl ‹_ ≠ Rule.lydianTwoFour›
  | (obtain ⟨e, -⟩ := ‹_ = _ ∧ _›; rw [e]; decide)
  | (obtain ⟨e1, -, e2, -⟩ := ‹_ = _ ∧ _ ∧ _ = _ ∧ _›; subst e1 e2; subst ‹_ - _ = _›; decide)
  | (obtain ⟨e1, e2, -⟩ := ‹_ = _ ∧ _ = _ ∧ _›; subst e1 e2; subst ‹_ - _ = _›; decide))

/-- **Settling steps are strong root moves** (in the sense of 12tone), except a prolongation
(no move) and the pop II → IV (a minor third). -/
theorem settles_strong (pop : Bool) (k : Key) (y x : Chord) (r : Rule)
    (h : dep pop k y x = some r) (h0 : r ≠ .prolongation) (h1 : r ≠ .lydianTwoFour) :
    strong y.root x.root = true := by
  obtain ⟨t, m⟩ := k
  obtain ⟨ry, qy⟩ := y
  obtain ⟨rx, qx⟩ := x
  simp only [dep] at h
  have key : ∀ (a b : ZMod 12) (pop : Bool) (r : Rule),
      depRel pop m (a - b) a b qy qx = some r → r ≠ .prolongation → r ≠ .lydianTwoFour →
        ([1, 2, 5, 7, 10, 11] : List (ZMod 12)).contains (a - b) = true := by
    intro a b pop r h h0 h1
    unfold depRel at h
    generalize hd : a - b = d at h ⊢
    rcases ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
    · cases h; close
    rcases ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
    · cases h; close
    rcases ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
    · cases h; close
    rcases ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
    · cases h; close
    rcases ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
    · cases h; close
    rcases ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
    · cases h; close
    rcases ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
    · cases h; close
    rcases ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
    · cases h; close
    rcases ite_eq_some_cases h with ⟨-, h⟩ | ⟨-, h⟩
    swap
    · cases h
    rcases ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
    · cases h; close
    rcases ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
    · cases h; close
    rcases ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
    · cases h; close
    rcases ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
    · cases h; close
    rcases ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
    · cases h; close
    rcases ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
    · cases h; close
    rcases ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
    · cases h; close
    cases h
  have := key (ry - t) (rx - t) pop r (by simpa [sub_sub_sub_cancel_right] using h) h0 h1
  rw [sub_sub_sub_cancel_right] at this
  have hs : ∀ d : ZMod 12, ([1, 2, 5, 7, 10, 11] : List (ZMod 12)).contains d = true →
      ([1, 2, 5, 7, 10, 11] : List (ZMod 12)).contains (-d) = true := by decide
  simpa [strong, neg_sub] using hs _ this

/-- The converse fails: C → G is a strong move and C does not wait for G. -/
theorem strong_not_settles : strong C.root G.root = true ∧ dep true cMajor C G = none := by
  decide

/-- The chords of a loop on which it rests, in the sense of 12tone: entered by a strong move,
left by a weak one. -/
def restsOn (l : List Chord) : List Chord :=
  let n := l.length
  (List.range n).filterMap fun i =>
    let prev := l.getD ((i + n - 1) % n) C
    let c := l.getD i C
    let next := l.getD ((i + 1) % n) C
    if strong prev.root c.root ∧ !strong c.root next.root then some c else none

/-- Hearsight's home rule as an ordered test, on one loop with durations: first the tonic chord
that opens the loop, then the one that lasts longest, then the one most often reached from its V
or its IV (any chord a fourth above, or a major chord a fifth above), and last `homeScoreCore`
to choose the mode. Encoded as one integer, each cue far above the next. -/
def orderedScore (k : Key) (l : List (Chord × ℕ)) : ℤ :=
  let t := k.tonicChord
  let opens : ℤ := match l.head? with | some p => if p.1 = t then 1 else 0 | none => 0
  let lasts : ℤ := ((l.filter (·.1 = t)).map (·.2)).sum
  let arrivals : ℤ := ((cyclicPairs (l.map Prod.fst)).filter fun p =>
      p.2 = t ∧ (p.1.root - p.2.root = 5 ∨ (p.1.root - p.2.root = 7 ∧ p.1.q.family = .major))).length
  opens * 1000000000 + lasts * 1000000 + arrivals * 1000 + homeScoreCore k (l.map Prod.fst)

/-- The key the ordered test picks. -/
def orderedHome (l : List (Chord × ℕ)) : Option Key :=
  allKeys.foldl (fun best k => match best with
    | none => some k
    | some bk => if orderedScore bk l < orderedScore k l then some k else some bk) none

/-- The doo-wop loop C Am F G: all three readings agree on C. -/
theorem dooWop_readings :
    restsOn [C, Am, F, G] = [C] ∧ orderedHome [(C, 4), (Am, 4), (F, 4), (G, 4)] = some cMajor ∧
      timedHome 4 [(C, 4), (Am, 4), (F, 4), (G, 4)] = some cMajor := by
  decide

/-- The absent tonic F Dm Am G: it rests on F and opens on F (the ordered test then picks F
Lydian, the mode its G major fits), but the chords alone point to A minor. -/
theorem absentTonic_readings :
    restsOn [F, Dm, Am, G] = [F] ∧
      orderedHome [(F, 4), (Dm, 4), (Am, 4), (G, 4)] = some ⟨5, .lydian⟩ ∧
      impliedHome [F, Dm, Am, G] = some aMinor := by
  decide

/-- The double plagal B♭ F C C: the ordered test hears B♭ (Lydian), which opens it; the timed
score hears C Mixolydian. -/
theorem doublePlagal_readings :
    orderedHome [(Bb, 4), (F, 4), (C, 8)] = some ⟨10, .lydian⟩ ∧
      timedHome 4 [(Bb, 4), (F, 4), (C, 8)] = some cMixolydian := by
  decide

end Progression
