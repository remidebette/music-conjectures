module

public import MusicConjectures.Chords.NoteCounts

/-!
# Chords determined by the counts of walks between two of their notes

In the cover of a chord `A`, count the walks of `m` steps between two degrees, a step going from a
degree to another one through a chord that has both. The number depends only on the interval
between the two degrees. A nerve isomorphism keeps it, so it renames the notes of a chord without
changing the numbers read between two notes.

**Suppose that the only way to permute the notes of `A` that keeps all these numbers and leaves a
note in place is to leave them all in place (`PairRigid A`). If `A` has no period, the nerve of its
cover determines it up to an affine map** (`affineEquiv_of_nerveIso_pairRigid`).

The proof. Take a degree and a chord that has it. The renaming read on the notes of the chord and
the renaming read on the chords around the degree agree on their common note, so they agree on all
notes. Going from degree to chord and from chord to degree, the renaming is the same everywhere.

This covers symmetric chords, such as the minor seventh on 31 degrees, as long as no symmetry
leaves a note in place, and the chords of `NoteCounts`. The size of the chord and the number of
degrees are free.
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n : ℕ} [NeZero n]

/-- A permutation of the notes of `A` that keeps the numbers of walks between two notes, and leaves
one note in place, leaves them all in place. -/
def PairRigid (A : Finset (ZMod n)) : Prop :=
  ∀ f : ZMod n → ZMod n, (∀ a ∈ A, f a ∈ A) → Set.InjOn f A →
    (∀ a ∈ A, ∀ b ∈ A, ∀ m, walks A m 0 (f a - f b) = walks A m 0 (a - b)) →
      (∃ c ∈ A, f c = c) → ∀ a ∈ A, f a = a

/-- The number of walks between two indices depends only on the interval between them. -/
theorem walks_eq_sub (A : Finset (ZMod n)) (m : ℕ) (x y : ZMod n) :
    walks A m x y = walks A m 0 (y - x) := by
  have h := walks_map (A := A) (B := A) (Equiv.addRight x) (fun u v => (share_add A u v x).symm)
    m 0 (y - x)
  simp only [Equiv.coe_addRight, zero_add, sub_add_cancel] at h
  exact h.symm

/-- As many chords of the cover have the two degrees `p` and `q` as there are degrees shared by the
chords `p` and `q`. -/
theorem share_eq_card_chords (A : Finset (ZMod n)) (p q : ZMod n) :
    share A p q = (univ.filter fun z => p ∈ A.image (z - ·) ∧ q ∈ A.image (z - ·)).card := by
  refine card_bij' (fun v _ => p + q - v) (fun z _ => p + q - z) ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨h₁, h₂⟩ := mem_inter.mp hv
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h₁
    obtain ⟨b, hb, hbe⟩ := mem_image.mp h₂
    refine mem_filter.mpr ⟨mem_univ _, mem_image.mpr ⟨b, hb, ?_⟩, mem_image.mpr ⟨a, ha, ?_⟩⟩
    · linear_combination hbe
    · ring
  · intro z hz
    obtain ⟨-, h₁, h₂⟩ := mem_filter.mp hz
    obtain ⟨a, ha, hae⟩ := mem_image.mp h₁
    obtain ⟨b, hb, hbe⟩ := mem_image.mp h₂
    refine mem_inter.mpr ⟨mem_image.mpr ⟨b, hb, ?_⟩, mem_image.mpr ⟨a, ha, ?_⟩⟩
    · linear_combination hbe
    · linear_combination hae
  · intro v _; ring
  · intro z _; ring

/-- The number of walks over an interval is the number of walks over the opposite interval. -/
theorem walks_neg (A : Finset (ZMod n)) (m : ℕ) (d : ZMod n) :
    walks A m 0 (-d) = walks A m 0 d := by
  have hneg : ∀ u v, share A u v = share A (Equiv.neg _ u) (Equiv.neg _ v) := by
    intro u v
    have := share_add A (-v) (-u) (u + v)
    simp only [Equiv.neg_apply]
    have hcomm : share A (-u) (-v) = share A (-v) (-u) := by unfold share; rw [inter_comm]
    rw [hcomm, ← this]
    congr 1 <;> ring
  have := walks_map (A := A) (B := A) (Equiv.neg _) hneg m 0 d
  simp only [Equiv.neg_apply, neg_zero] at this
  exact this.symm

section Rename

variable {A B : Finset (ZMod n)} {e : Equiv.Perm (ZMod n)} {Y : ZMod n → ZMod n}

/-- A nerve isomorphism keeps the numbers of walks between two notes of a chord. -/
theorem walks_rename_chord (hY : ∀ x, (A.image (x - ·)).map e.toEmbedding = B.image (Y x - ·))
    (hinj : Function.Injective Y) (m : ℕ) (x a b : ZMod n) :
    walks B m 0 ((Y x - e (x - a)) - (Y x - e (x - b))) = walks A m 0 (a - b) := by
  let Yp : Equiv.Perm (ZMod n) := Equiv.ofBijective Y (Finite.injective_iff_bijective.mp hinj)
  have hm : ∀ z p, p ∈ A.image (z - ·) ↔ e p ∈ B.image (Yp z - ·) := by
    intro z p
    change _ ↔ e p ∈ B.image (Y z - ·)
    rw [← hY z]
    exact (mem_map' e.toEmbedding).symm
  have hs : ∀ p q, share A p q = share B (e p) (e q) := by
    intro p q
    rw [share_eq_card_chords, share_eq_card_chords]
    refine card_bij' (fun z _ => Yp z) (fun z _ => Yp.symm z) ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨-, h₁, h₂⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_univ _, (hm z p).mp h₁, (hm z q).mp h₂⟩
    · intro z hz
      obtain ⟨-, h₁, h₂⟩ := mem_filter.mp hz
      refine mem_filter.mpr ⟨mem_univ _, (hm _ p).mpr ?_, (hm _ q).mpr ?_⟩
      · rw [Equiv.apply_symm_apply]; exact h₁
      · rw [Equiv.apply_symm_apply]; exact h₂
    · intro z _; simp
    · intro z _; simp
  have h := walks_map e hs m (x - b) (x - a)
  rw [walks_eq_sub A, walks_eq_sub B] at h
  have e₁ : x - a - (x - b) = -(a - b) := by ring
  have e₂ : e (x - a) - e (x - b) = -((Y x - e (x - a)) - (Y x - e (x - b))) := by ring
  rw [e₁, e₂, walks_neg, walks_neg] at h
  exact h.symm

/-- A nerve isomorphism keeps the numbers of walks between two chords around a degree. -/
theorem walks_rename_degree (hY : ∀ x, (A.image (x - ·)).map e.toEmbedding = B.image (Y x - ·))
    (hinj : Function.Injective Y) (m : ℕ) (p a b : ZMod n) :
    walks B m 0 ((Y (p + a) - e p) - (Y (p + b) - e p)) = walks A m 0 (a - b) := by
  let Yp : Equiv.Perm (ZMod n) := Equiv.ofBijective Y (Finite.injective_iff_bijective.mp hinj)
  have hs : ∀ x y, share A x y = share B (Yp x) (Yp y) := by
    intro x y
    change _ = (B.image (Y x - ·) ∩ B.image (Y y - ·)).card
    rw [← hY x, ← hY y, ← map_inter, card_map]
    rfl
  have h := walks_map Yp hs m (p + b) (p + a)
  rw [walks_eq_sub A, walks_eq_sub B] at h
  have e₁ : p + a - (p + b) = a - b := by ring
  have e₂ : (Y (p + a) - e p) - (Y (p + b) - e p) = Yp (p + a) - Yp (p + b) := by
    change _ = Y (p + a) - Y (p + b); ring
  rw [e₂, ← h, e₁]

/-- Around a degree of a chord the notes are renamed as in the chord. -/
theorem rename_degree (hY : ∀ x, (A.image (x - ·)).map e.toEmbedding = B.image (Y x - ·))
    (hinj : Function.Injective Y) (hB : PairRigid B) (x : ZMod n) {c d : ZMod n} (hc : c ∈ A)
    (hd : d ∈ A) : Y (x - c + d) - e (x - c) = Y x - e (x - d) := by
  choose! g hgA hg using fun (b : ZMod n) (hb : b ∈ B) => rename_surj hY x hb
  have hgr : ∀ a ∈ A, g (Y x - e (x - a)) = a := fun a ha =>
    rename_inj x (hg _ (rename_mem hY x ha))
  have key := hB (fun b => Y (x - c + g b) - e (x - c)) (fun b hb => ?_) ?_ ?_ ?_
    (Y x - e (x - d)) (rename_mem hY x hd)
  · simpa only [hgr d hd] using key
  · have := rename_mem hY (x - c + g b) (hgA b hb)
    rwa [add_sub_cancel_right] at this
  · intro b hb b' hb' h
    have h1 : g b = g b' := add_left_cancel (hinj (sub_left_injective h))
    rw [← hg b (mem_coe.mp hb), ← hg b' (mem_coe.mp hb'), h1]
  · intro b hb b' hb' m
    rw [walks_rename_degree hY hinj, ← walks_rename_chord hY hinj m x, hg b hb, hg b' hb']
  · refine ⟨Y x - e (x - c), rename_mem hY x hc, ?_⟩
    simp only [hgr c hc, sub_add_cancel]

end Rename

/-- **A chord with no period whose notes cannot be permuted, one of them staying in place, without
changing the numbers of walks between two notes, is determined by the nerve of its cover up to an
affine map.** The size of the chord and the number of degrees are free. -/
theorem affineEquiv_of_nerveIso_pairRigid {A B : Finset (ZMod n)} (hAB : A.card = B.card)
    (hA : PairRigid A) (hper : Function.Injective fun x : ZMod n => A.image (x - ·))
    (h : NerveIso A B) : AffineEquiv A B := by
  refine affineEquiv_of_forall_zero hAB hper h fun C h0 hCA hperC ⟨e, he⟩ => ?_
  choose Y hY using blocks_of_nerveIso hCA e he
  have hinj := rename_injective hperC hY
  have step : ∀ x, ∀ a ∈ C, ∀ c ∈ C,
      Y (x + a) - e (x + a - c) = Y x - e (x - c) := by
    intro x a ha c hc
    have h₁ := rename_degree hY hinj hA x h0 hc
    have h₂ := rename_degree hY hinj hA (x + a) ha hc
    rw [add_sub_cancel_right] at h₂
    rw [sub_zero] at h₁
    rw [← h₂, h₁]
  have const : ∀ d ∈ AddSubgroup.closure (C : Set (ZMod n)), ∀ x, ∀ c ∈ C,
      Y (x + d) - e (x + d - c) = Y x - e (x - c) := by
    intro d hd
    induction hd using AddSubgroup.closure_induction with
    | mem a ha => exact fun x c hc => step x a (mem_coe.mp ha) c hc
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

end OrbitCover
