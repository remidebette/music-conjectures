module

public import MusicConjectures.Grammar.SyntaxDCFL

/-!
# The greedy pile parses the head-final grammar exactly

`Progression.lean` reads a progression with a pile: each chord settles the waiting chords on top
of the pile that may wait for it, then waits itself. It also states a grammar, `Derives`: a chord
derives itself, and a chord `y` that may wait for `h` can be put, with what it derives, in front
of what `h` derives (head-final: the head comes last). Two questions were left open: does the
pile close only on what the grammar derives from the tonic (`GreedySound`), and on all of it
(`GreedyComplete`)?

Both hold, and for any relation of waiting, not only the rules of the page (`Pile.greedy_sound`,
`Pile.greedy_complete`); so `Progression.greedySound` and `Progression.greedyComplete` hold for
every key, with or without the pop rules.

**Why.** *Sound*: the input read so far always splits into one stretch for each chord on the
pile, each stretch derived from its chord (`stretches`); settling a chord glues its stretch in
front of the new chord's. *Complete*: reading a stretch derived from `h`, starting from any pile,
ends with `h` on top of a pile that has lost at least what `h` alone would settle
(`foldl_of_derives`). Settling more never hurts: what is settled is gone for good.
-/

@[expose] public section

namespace Pile

variable {α : Type} (waits : α → α → Bool)

/-- Head-final derivations for a relation `waits`. -/
inductive Derives : α → List α → Prop
  | single (h : α) : Derives h [h]
  | prepare {y h : α} {u v : List α} :
      waits y h = true → Derives y u → Derives h v → Derives h (u ++ v)

/-- `settle` removes a prefix: what is left is a suffix. -/
theorem settle_suffix (x : α) (st : List α) : settle waits x st <:+ st := by
  induction st with
  | nil => exact List.suffix_refl _
  | cons s st ih =>
    simp only [settle]
    split
    · exact ih.trans (List.suffix_cons s st)
    · exact List.suffix_refl _

/-- Settling from a shorter pile leaves no more than settling from the whole one. -/
theorem settle_of_suffix (x : α) {t st : List α} (h : t <:+ st) :
    settle waits x t <:+ settle waits x st := by
  induction st generalizing t with
  | nil =>
    rw [List.suffix_nil.mp h]
  | cons s st ih =>
    rcases List.suffix_cons_iff.mp h with h | h
    · rw [h]
    · simp only [settle]
      split
      · exact ih h
      · exact (settle_suffix waits x t).trans (h.trans (List.suffix_cons s st))

/-- **Completeness, the key step.** Reading a stretch derived from `h` from any pile `st` ends
with `h` on top of a pile that has lost at least what `h` settles in `st`. -/
theorem foldl_of_derives {h : α} {w : List α} (d : Derives waits h w) (st : List α) :
    ∃ S, w.foldl (step waits) st = h :: S ∧ S <:+ settle waits h st := by
  induction d generalizing st with
  | single h => exact ⟨_, rfl, List.suffix_refl _⟩
  | @prepare y h u v hyh _ _ ihu ihv =>
    obtain ⟨S₁, e₁, s₁⟩ := ihu st
    obtain ⟨S₂, e₂, s₂⟩ := ihv (y :: S₁)
    refine ⟨S₂, by rw [List.foldl_append, e₁, e₂], ?_⟩
    have : settle waits h (y :: S₁) = settle waits h S₁ := by simp [settle, hyh]
    rw [this] at s₂
    exact s₂.trans (settle_of_suffix waits h (s₁.trans (settle_suffix waits y st)))

/-- **Completeness.** Whatever is derived from `t`, the pile reads down to `[t]`. -/
theorem greedy_complete {t : α} {prog : List α} (d : Derives waits t prog) :
    pileOf waits prog = [t] := by
  obtain ⟨S, e, s⟩ := foldl_of_derives waits d []
  simp only [settle, List.suffix_nil] at s
  simpa [pileOf, s] using e

/-- The stretches: the input read so far is the stretches of the chords on the pile, bottom
first, each derived from its chord. -/
inductive Stretches : List α → List α → Prop
  | nil : Stretches [] []
  | cons {s : α} {st u w : List α} :
      Stretches st w → Derives waits s u → Stretches (s :: st) (w ++ u)

/-- Settling by `x` glues the settled stretches in front of `x`'s. -/
theorem stretches_settle (x : α) {st w : List α} (hs : Stretches waits st w) {v : List α}
    (dv : Derives waits x v) :
    ∃ w' v', w ++ v = w' ++ v' ∧ Stretches waits (settle waits x st) w' ∧ Derives waits x v' := by
  induction hs generalizing v with
  | nil => exact ⟨[], v, rfl, Stretches.nil, dv⟩
  | @cons s st u w hst du ih =>
    simp only [settle]
    split
    · next hsx =>
      obtain ⟨w', v', e, h1, h2⟩ := ih (Derives.prepare hsx du dv)
      exact ⟨w', v', by rw [← e, List.append_assoc], h1, h2⟩
    · exact ⟨w ++ u, v, rfl, Stretches.cons hst du, dv⟩

theorem stretches_foldl (prog : List α) {st w : List α} (hs : Stretches waits st w) :
    Stretches waits (prog.foldl (step waits) st) (w ++ prog) := by
  induction prog generalizing st w with
  | nil => simpa using hs
  | cons x prog ih =>
    obtain ⟨w', v', e, h1, h2⟩ := stretches_settle waits x hs (Derives.single x)
    have := ih (Stretches.cons h1 h2)
    simp only [List.foldl_cons, step]
    rw [show w ++ x :: prog = w' ++ v' ++ prog by rw [← e]; simp]
    exact this

/-- **Soundness.** If the pile reads `prog` down to `[t]`, then `t` derives `prog`. -/
theorem greedy_sound {t : α} {prog : List α} (h : pileOf waits prog = [t]) :
    Derives waits t prog := by
  have := stretches_foldl waits prog Stretches.nil
  rw [List.nil_append] at this
  rw [pileOf] at h
  rw [h] at this
  rcases this with _ | ⟨hst, du⟩
  rename_i u w
  cases hst
  simpa using du

end Pile

namespace Progression

variable (pop : Bool) (k : Key)

theorem derives_iff (h : Chord) (prog : List Chord) :
    Derives pop k h prog ↔ Pile.Derives (waits pop k) h prog := by
  constructor
  · intro d
    induction d with
    | single h => exact Pile.Derives.single h
    | prepare hyh _ _ ih1 ih2 => exact Pile.Derives.prepare hyh ih1 ih2
  · intro d
    induction d with
    | single h => exact Derives.single h
    | prepare hyh _ _ ih1 ih2 => exact Derives.prepare hyh ih1 ih2

/-- **`GreedySound` holds**, in every key, with or without the pop rules. -/
theorem greedySound : GreedySound pop k := fun prog h => by
  rw [derives_iff]
  exact Pile.greedy_sound _ (by rw [← pileOf_eq]; exact h)

/-- **`GreedyComplete` holds**, in every key, with or without the pop rules. -/
theorem greedyComplete : GreedyComplete pop k := fun prog h => by
  rw [derives_iff] at h
  show pileOf pop k prog = _
  rw [pileOf_eq]
  exact Pile.greedy_complete _ h

end Progression
