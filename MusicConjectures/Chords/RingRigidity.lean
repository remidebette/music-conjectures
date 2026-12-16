module

public import MusicConjectures.Chords.PairCounts

/-!
# Rings of six, read with the counts of walks

`HexRigidity` asks that in every ring of six of the cover of a chord opposite steps use the same
note. `PairCounts` reads the numbers of walks between two notes. Here the two are put together.

A nerve isomorphism sends a ring of six through the notes `a`, `b`, `c` to a ring of six in which
opposite steps have the same numbers of closed walks, and opposite corners have the same numbers of
walks between their two notes. **It is enough that opposite steps use the same note in the rings
that satisfy this (`RingRigid A`): a chord with no period is then determined by the nerve of its
cover up to an affine map** (`affineEquiv_of_nerveIso_ringRigid`).

The size of the chord and the number of degrees are free. The hypothesis is weaker than
`HexRigid` (`HexRigid.ringRigid`).
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n : ℕ} [NeZero n]

/-- In every ring of six in the cover of `A` whose opposite steps and opposite corners have the
same numbers of walks, opposite steps use the same note. -/
def RingRigid (A : Finset (ZMod n)) : Prop :=
  ∀ s₁ ∈ A, ∀ s₂ ∈ A, ∀ s₃ ∈ A, ∀ s₄ ∈ A, ∀ s₅ ∈ A, ∀ s₆ ∈ A,
    s₁ ≠ s₂ → s₂ ≠ s₃ → s₃ ≠ s₄ → s₄ ≠ s₅ → s₅ ≠ s₆ → s₆ ≠ s₁ →
      s₁ + s₃ + s₅ = s₂ + s₄ + s₆ →
        (∀ m, noteCount A m s₁ = noteCount A m s₄) → (∀ m, noteCount A m s₂ = noteCount A m s₅) →
        (∀ m, noteCount A m s₃ = noteCount A m s₆) →
        (∀ m, walks A m 0 (s₁ - s₂) = walks A m 0 (s₄ - s₅)) →
        (∀ m, walks A m 0 (s₂ - s₃) = walks A m 0 (s₅ - s₆)) →
        (∀ m, walks A m 0 (s₃ - s₄) = walks A m 0 (s₆ - s₁)) → s₁ = s₄

/-- If opposite steps use the same note in all rings of six, they do in these. -/
theorem HexRigid.ringRigid {A : Finset (ZMod n)} (hA : HexRigid A) : RingRigid A :=
  fun s₁ h₁ s₂ h₂ s₃ h₃ s₄ h₄ s₅ h₅ s₆ h₆ n₁ n₂ n₃ n₄ n₅ n₆ hs _ _ _ _ _ _ =>
    hA s₁ h₁ s₂ h₂ s₃ h₃ s₄ h₄ s₅ h₅ s₆ h₆ n₁ n₂ n₃ n₄ n₅ n₆ hs

/-- The ring of six through the notes `a`, `b`, `c`: the note `c` has the same name in the chords
`x` and `x - a + b`. -/
theorem rename_ring {A B : Finset (ZMod n)} {e : Equiv.Perm (ZMod n)} {Y : ZMod n → ZMod n}
    (hY : ∀ x, (A.image (x - ·)).map e.toEmbedding = B.image (Y x - ·))
    (hinj : Function.Injective Y) (hB : RingRigid B) (x : ZMod n) {a b c : ZMod n}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Y (x - a + b) - e (x - a + b - c) = Y x - e (x - c) := by
  have m := fun y {a : ZMod n} (ha : a ∈ A) => rename_mem hY y ha
  have p₁ : x - a + b - b = x - a := by ring
  have p₂ : x - c + b - a = x - a + b - c := by ring
  have p₃ : x - c + b - b = x - c := by ring
  have n₁ : x ≠ x - a + b := fun h => hab (by linear_combination h)
  have n₂ : x - a + b ≠ x - c + b := fun h => hac (by linear_combination -h)
  have n₃ : x - c + b ≠ x := fun h => hbc (by linear_combination h)
  have nc := fun k y a => noteCount_rename (a := a) hY hinj k y
  have wc := fun k y a b => walks_rename_chord (a := a) (b := b) hY hinj k y
  have wd := fun k p a b => walks_rename_degree (a := a) (b := b) hY hinj k p
  refine hB _ (m (x - a + b) hc) _ (m (x - c + b) ha) _ (m (x - c + b) hb) _ (m x hc) _ (m x ha) _
    (m (x - a + b) hb) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [p₂]; exact fun h => n₂ (hinj (sub_left_injective h))
  · exact fun h => hab (rename_inj _ h)
  · rw [p₃]; exact fun h => n₃ (hinj (sub_left_injective h))
  · exact fun h => hac (rename_inj _ h).symm
  · rw [p₁]; exact fun h => n₁ (hinj (sub_left_injective h))
  · exact fun h => hbc (rename_inj _ h)
  · rw [p₁, p₂, p₃]; ring
  · exact fun k => by rw [nc, nc]
  · exact fun k => by rw [nc, nc]
  · exact fun k => by rw [nc, nc]
  · intro k
    have h := wd k (x - a + b - c) c a
    rw [show x - a + b - c + c = x - a + b by ring,
      show x - a + b - c + a = x - c + b by ring] at h
    rw [p₂, h, wc]
  · intro k
    have h := wd k (x - a) a b
    rw [sub_add_cancel] at h
    rw [p₁, h, wc]
  · intro k
    have h := wd k (x - c) b c
    rw [sub_add_cancel] at h
    rw [p₃, h, wc]

/-- **A chord with no period, in whose cover opposite steps use the same note in every ring of six
whose opposite steps and corners have the same numbers of walks, is determined by the nerve of its
cover up to an affine map.** The size of the chord and the number of degrees are free. -/
theorem affineEquiv_of_nerveIso_ringRigid {A B : Finset (ZMod n)} (hAB : A.card = B.card)
    (hA : RingRigid A) (hper : Function.Injective fun x : ZMod n => A.image (x - ·))
    (h : NerveIso A B) : AffineEquiv A B := by
  refine affineEquiv_of_forall_zero hAB hper h fun C h0 hCA hperC ⟨e, he⟩ => ?_
  choose Y hY using blocks_of_nerveIso hCA e he
  have hinj := rename_injective hperC hY
  have const : ∀ d ∈ AddSubgroup.closure (C : Set (ZMod n)), ∀ x, ∀ c ∈ C,
      Y (x + d) - e (x + d - c) = Y x - e (x - c) := by
    intro d hd
    induction hd using AddSubgroup.closure_induction with
    | mem a ha =>
      intro x c hc
      have := rename_step_of_hex hY hinj (fun x _ _ _ => rename_ring hY hinj hA x) x h0
        (mem_coe.mp ha) hc
      rwa [sub_zero] at this
    | zero => intro x c _; rw [add_zero]
    | add d d' _ _ ih ih' => intro x c hc; rw [← add_assoc, ih' _ c hc, ih x c hc]
    | neg d _ ih =>
      intro x c hc
      have := ih (x + -d) c hc
      rw [neg_add_cancel_right] at this
      exact this.symm
  refine affineEquiv_of_rename_const (Y := Y) he h0 fun x hx c hc => ?_
  have := const x hx 0 c hc
  rwa [zero_add] at this

/-- **A chord with no period, in whose cover opposite steps of every ring of six use the same
note, is determined by the nerve of its cover up to an affine map.** The size of the chord and the
number of degrees are free. -/
theorem affineEquiv_of_nerveIso_hexRigid {A B : Finset (ZMod n)} (hAB : A.card = B.card)
    (hA : HexRigid A) (hper : Function.Injective fun x : ZMod n => A.image (x - ·))
    (h : NerveIso A B) : AffineEquiv A B :=
  affineEquiv_of_nerveIso_ringRigid hAB hA.ringRigid hper h

end OrbitCover
