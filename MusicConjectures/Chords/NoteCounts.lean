module

public import MusicConjectures.Chords.HexRigidity

/-!
# Chords whose notes are told apart by counts of closed walks

In the cover of a chord `A`, go from a chord to another one that shares a degree with it, `m`
times, and come back to the first chord by a last step that uses a given note `a` of it. The
number of such walks (`noteCount A m a`) depends on the note `a` and on `m`, not on the chord one
starts from.

**If these numbers tell the notes of `A` apart, and `A` has no period, the nerve of the cover
determines `A` up to an affine map** (`affineEquiv_of_nerveIso_noteCount`). A nerve isomorphism
keeps the numbers, so it renames the notes of all the chords in the same way, and then it moves
by constant steps (`HexRigidity`).

The size of the chord and the number of degrees are free. Symmetric chords escape: when an affine
map of `A` onto itself exchanges two notes, these have the same numbers.
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n : ℕ} [NeZero n]

/-- The number of walks of `m` steps from the chord `x` to the chord `y` in the cover of `A`, a
step going through a degree shared by two chords. -/
def walks (A : Finset (ZMod n)) : ℕ → ZMod n → ZMod n → ℕ
  | 0, x, y => if x = y then 1 else 0
  | m + 1, x, y => ∑ z, walks A m x z * share A z y

/-- The number of walks of `m` steps from the chord `x` to a chord that has the degree `p`. -/
def countAt (A : Finset (ZMod n)) (m : ℕ) (x p : ZMod n) : ℕ :=
  ∑ z, if p ∈ A.image (z - ·) then walks A m x z else 0

/-- The number of closed walks through the note `a` of a chord, after `m` steps. -/
def noteCount (A : Finset (ZMod n)) (m : ℕ) (a : ZMod n) : ℕ := countAt A m 0 (0 - a)

/-- A relabelling of the chords that keeps the numbers of shared degrees keeps the numbers of
walks. -/
theorem walks_map {A B : Finset (ZMod n)} (Y : Equiv.Perm (ZMod n))
    (hs : ∀ x y, share A x y = share B (Y x) (Y y)) (m : ℕ) (x y : ZMod n) :
    walks A m x y = walks B m (Y x) (Y y) := by
  induction m generalizing y with
  | zero => simp [walks]
  | succ m ih =>
    rw [walks, walks, ← Equiv.sum_comp Y fun z => walks B m (Y x) z * share B z (Y y)]
    exact sum_congr rfl fun z _ => by rw [ih z, hs z y]

/-- A relabelling of the chords and of the degrees that keeps which degree is in which chord keeps
the numbers of walks to a degree. -/
theorem countAt_map {A B : Finset (ZMod n)} (Y e : Equiv.Perm (ZMod n))
    (hs : ∀ x y, share A x y = share B (Y x) (Y y))
    (hm : ∀ z p, p ∈ A.image (z - ·) ↔ e p ∈ B.image (Y z - ·)) (m : ℕ) (x p : ZMod n) :
    countAt A m x p = countAt B m (Y x) (e p) := by
  rw [countAt, countAt,
    ← Equiv.sum_comp Y fun z => if e p ∈ B.image (z - ·) then walks B m (Y x) z else 0]
  refine sum_congr rfl fun z _ => ?_
  rw [walks_map Y hs m x z]
  exact if_congr (hm z p) rfl rfl

/-- The number of walks to the note `a` of the chord they start from is the same for all
chords. -/
theorem countAt_sub (A : Finset (ZMod n)) (m : ℕ) (x a : ZMod n) :
    countAt A m x (x - a) = noteCount A m a := by
  have h := countAt_map (A := A) (B := A) (Equiv.addRight x) (Equiv.addRight x)
    (fun u v => (share_add A u v x).symm) (fun z p => ?_) m 0 (0 - a)
  · rw [noteCount, h]
    simp only [Equiv.coe_addRight]
    congr 1 <;> ring
  · simp only [Equiv.coe_addRight, mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by ring⟩
    · rintro ⟨t, ht, hte⟩; exact ⟨t, ht, by linear_combination hte⟩

/-- A nerve isomorphism gives each note a name with the same numbers of walks. -/
theorem noteCount_rename {A B : Finset (ZMod n)} {e : Equiv.Perm (ZMod n)} {Y : ZMod n → ZMod n}
    (hY : ∀ x, (A.image (x - ·)).map e.toEmbedding = B.image (Y x - ·))
    (hinj : Function.Injective Y) (m : ℕ) (x a : ZMod n) :
    noteCount B m (Y x - e (x - a)) = noteCount A m a := by
  let Yp : Equiv.Perm (ZMod n) := Equiv.ofBijective Y (Finite.injective_iff_bijective.mp hinj)
  have hs : ∀ x y, share A x y = share B (Yp x) (Yp y) := by
    intro x y
    change _ = (B.image (Y x - ·) ∩ B.image (Y y - ·)).card
    rw [← hY x, ← hY y, ← map_inter, card_map]
    rfl
  have hm : ∀ z p, p ∈ A.image (z - ·) ↔ e p ∈ B.image (Yp z - ·) := by
    intro z p
    change _ ↔ e p ∈ B.image (Y z - ·)
    rw [← hY z]
    exact (mem_map' e.toEmbedding).symm
  rw [← countAt_sub A m x a, countAt_map Yp e hs hm m x (x - a), ← countAt_sub B m (Y x)]
  congr 1
  ring

/-- **A chord with no period whose notes are told apart by counts of closed walks is determined by
the nerve of its cover up to an affine map.** The size of the chord and the number of degrees are
free. -/
theorem affineEquiv_of_nerveIso_noteCount {A B : Finset (ZMod n)} (hAB : A.card = B.card)
    (hA : ∀ a ∈ A, ∀ b ∈ A, (∀ m, noteCount A m a = noteCount A m b) → a = b)
    (hper : Function.Injective fun x : ZMod n => A.image (x - ·))
    (h : NerveIso A B) : AffineEquiv A B := by
  refine affineEquiv_of_forall_zero hAB hper h fun C h0 hCA hperC ⟨e, he⟩ => ?_
  choose Y hY using blocks_of_nerveIso hCA e he
  have hinj := rename_injective hperC hY
  refine affineEquiv_of_rename_const (Y := Y) he h0 fun x _ c hc => ?_
  refine hA _ (rename_mem hY x hc) _ (rename_mem hY 0 hc) fun m => ?_
  rw [noteCount_rename hY hinj, noteCount_rename hY hinj]

/-- The dominant seventh on 31 degrees, `{0, 10, 18, 26}`: walks of one step and of two steps tell
its four notes apart. -/
theorem noteCount_seventh_thirtyOne :
    (({0, 10, 18, 26} : Finset (ZMod 31)).image fun a =>
      (noteCount {0, 10, 18, 26} 1 a, noteCount {0, 10, 18, 26} 2 a)).card = 4 := by
  decide +kernel

/-- **On 31 degrees the dominant seventh is determined by the nerve of its cover**, up to an affine
map. -/
theorem affineEquiv_of_nerveIso_seventh_thirtyOne {B : Finset (ZMod 31)} (hB : B.card = 4)
    (h : NerveIso {0, 10, 18, 26} B) : AffineEquiv {0, 10, 18, 26} B := by
  have hcard : ({0, 10, 18, 26} : Finset (ZMod 31)).card = 4 := by decide
  refine affineEquiv_of_nerveIso_noteCount (by rw [hB, hcard]) (fun a ha b hb hab => ?_)
    (by decide +kernel) h
  have hinj := card_image_iff.mp (noteCount_seventh_thirtyOne.trans hcard.symm)
  exact hinj (mem_coe.mpr ha) (mem_coe.mpr hb) (Prod.ext (hab 1) (hab 2))

end OrbitCover
