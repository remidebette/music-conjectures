module

public import MusicConjectures.Harmony.LerdahlMore

/-!
# Cross-check: Lerdahl's Fig. 10 again, through the distance with sevenths

A cross-check, off the default build (`lake build CrossChecks`): the distance with sevenths and
borrowed chords of `LerdahlMore.lean` (`dist7`) gives, on the diatonic triads from `I/I`, the
values of F. Lerdahl, "Tonal pitch space", *Music Perception* 5(3) (1988) 315–349, Fig. 10
(p. 325), which `LerdahlClock.lerdahlByOrder` proves with the triad distance on every note clock.
Checked on 12, 19, 31 and 53 notes.

Ours (no source): the statements and the checks.
-/

@[expose] public section

namespace LerdahlClock

variable {n : ℕ}

/-- The diatonic triads from `I/I` through `dist7`: Fig. 10's 0, 8, 7, 5, 5, 7, 8. -/
def fig10Holds (g : ZMod n) : Prop :=
  let C : Region := ⟨0, false⟩
  let I : Ch7 := ⟨0, .maj, none⟩
  ([⟨0, .maj, none⟩, ⟨2, .min, none⟩, ⟨4, .min, none⟩, ⟨-1, .maj, none⟩, ⟨1, .maj, none⟩,
      ⟨3, .min, none⟩, ⟨5, .dim, none⟩].map (dist7 g C I C)) =
    [some 0, some 8, some 7, some 5, some 5, some 7, some 8]

instance (g : ZMod n) : Decidable (fig10Holds g) := by unfold fig10Holds; infer_instance

theorem fig10_twelve : fig10Holds (7 : ZMod 12) := by decide +kernel

theorem fig10_nineteen : fig10Holds (11 : ZMod 19) := by decide +kernel

theorem fig10_thirtyOne : fig10Holds (18 : ZMod 31) := by decide +kernel

theorem fig10_fiftyThree : fig10Holds (31 : ZMod 53) := by decide +kernel

end LerdahlClock
