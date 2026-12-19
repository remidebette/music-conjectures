module

public import MusicConjectures.Chords.NerveInvariants

/-!
# Colour refinement on the shared-note web

An invariant of the nerve of the orbit cover of a chord, computed by colour refinement, to tell
apart chords whose webs differ.

The web of a chord `A` on `n` notes is read here through its blocks (`blocks A`, the sets `x - A`):
the transpositions on one side, the blocks on the other, a transposition joined to the blocks that
hold it. A nerve isomorphism renames the transpositions so that blocks go to blocks
(`NerveIso.blocks_image`). Colour two transpositions `r` and `w` apart from the others, then
repeat: give each block a colour made from the colours of its transpositions, and each
transposition a new colour made from its own colour and the colours of its blocks
(`colour`). Renaming the transpositions along a nerve isomorphism renames the colours along
(`colour_map`). Summing over `w`, with `r = 0`, gives a number `webSig A k` that two chords with
isomorphic nerves share (`NerveIso.webSig_eq`).

The colours are hashed into numbers below a prime, so two different colours may get the same
number; this does not matter for the invariant, only for how well it tells chords apart, and a
computation (`BCITwelve`) checks that it does on 12 notes. This is the method of colour refinement
with two vertices individualised (the Weisfeiler–Leman method in its simplest form), applied to the
incidence structure of the blocks.

`colourList` computes the colours of one round once, as a list, so that the kernel can evaluate
them; `colourList_eq` says that it lists `colour`.
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n : ℕ}

/-- The prime `2 ^ 61 - 1`, the modulus of the colour hashes. -/
def colourMod : ℕ := 2305843009213693951

/-- The hash of one colour, before colours are added up. -/
def colourMix (c : ℕ) : ℕ := (c * c * c + 3 * c + 11) % colourMod

/-- The colour of the transposition `t` after `k` rounds, the transpositions `r` and `w` coloured
apart at the start, for the blocks `S`. -/
def colour (S : Finset (Finset (ZMod n))) (r w : ZMod n) : ℕ → ZMod n → ℕ
  | 0, t => if t = r then 1 else if t = w then 2 else 3
  | k + 1, t => (colour S r w k t * 1000003 + ∑ β ∈ S with t ∈ β,
      colourMix ((∑ u ∈ β, colourMix (colour S r w k u)) % colourMod)) % colourMod

/-- **Renaming along a bijection that carries blocks to blocks renames the colours.** -/
theorem colour_map {S S' : Finset (Finset (ZMod n))} (e : Equiv.Perm (ZMod n))
    (hS : S.image (fun s => s.map e.toEmbedding) = S') (r w : ZMod n) (k : ℕ) (t : ZMod n) :
    colour S' (e r) (e w) k (e t) = colour S r w k t := by
  induction k generalizing t with
  | zero => simp only [colour, e.injective.eq_iff]
  | succ k ih =>
    simp only [colour, ih]
    congr 2
    subst hS
    rw [filter_image, sum_image fun a _ b _ hab => map_injective _ hab]
    refine sum_congr ?_ fun β _ => ?_
    · ext β; simp
    · rw [sum_map]; simp only [Equiv.coe_toEmbedding, ih]

/-- The colours of all transpositions after `k` rounds, listed by value (`colourList_eq`). -/
def colourList (S : Finset (Finset (ZMod n))) (r w : ZMod n) : ℕ → List ℕ
  | 0 => (List.range n).map fun (i : ℕ) => if (i : ZMod n) = r then 1 else if (i : ZMod n) = w then 2 else 3
  | k + 1 =>
    let c := colourList S r w k
    (List.range n).map fun (i : ℕ) => (c.getD i 0 * 1000003 + ∑ β ∈ S with (i : ZMod n) ∈ β,
      colourMix ((∑ u ∈ β, colourMix (c.getD u.val 0)) % colourMod)) % colourMod

theorem colourList_eq [NeZero n] (S : Finset (Finset (ZMod n))) (r w : ZMod n) (k : ℕ) :
    colourList S r w k = (List.range n).map fun (i : ℕ) => colour S r w k (i : ZMod n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have get : ∀ i, i < n → (colourList S r w k).getD i 0 = colour S r w k (i : ZMod n) := by
      intro i hi
      rw [ih, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
      rfl
    simp only [colourList]
    refine List.map_congr_left fun i hi => ?_
    have hi : i < n := List.mem_range.mp hi
    rw [get i hi, colour]
    refine congrArg (· % colourMod) (congrArg (_ + ·) (sum_congr rfl fun β _ => ?_))
    rw [sum_congr rfl fun u _ => by rw [get _ (ZMod.val_lt u), ZMod.natCast_zmod_val]]

/-- A sum over `ZMod n` is a sum over the values `0, …, n - 1`. -/
theorem sum_zmod_eq_sum_range [NeZero n] (f : ZMod n → ℕ) :
    ∑ t, f t = ((List.range n).map fun (i : ℕ) => f (i : ZMod n)).sum := by
  have h1 : ((List.range n).map fun (i : ℕ) => f (i : ZMod n)).sum =
      ∑ i ∈ Finset.range n, f (i : ZMod n) := by
    rw [Finset.sum, Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe]
  rw [h1]
  symm
  refine Finset.sum_nbij (fun i => (i : ZMod n)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj hij
    have := congrArg ZMod.val hij
    simp only at this
    rwa [ZMod.val_natCast_of_lt (mem_range.mp (mem_coe.mp hi)),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_coe.mp hj))] at this
  · intro t _
    exact ⟨t.val, mem_coe.mpr (mem_range.mpr (ZMod.val_lt t)), ZMod.natCast_zmod_val t⟩

/-- The colours after `k` rounds, added up over all transpositions. -/
def colourSig [NeZero n] (S : Finset (Finset (ZMod n))) (r w : ZMod n) (k : ℕ) : ℕ :=
  ((colourList S r w k).map colourMix).sum % colourMod

theorem colourSig_eq [NeZero n] (S : Finset (Finset (ZMod n))) (r w : ZMod n) (k : ℕ) :
    colourSig S r w k = (∑ t, colourMix (colour S r w k t)) % colourMod := by
  rw [colourSig, colourList_eq, List.map_map, sum_zmod_eq_sum_range]
  rfl

theorem colourSig_map [NeZero n] {S S' : Finset (Finset (ZMod n))} (e : Equiv.Perm (ZMod n))
    (hS : S.image (fun s => s.map e.toEmbedding) = S') (r w : ZMod n) (k : ℕ) :
    colourSig S' (e r) (e w) k = colourSig S r w k := by
  rw [colourSig_eq, colourSig_eq, ← Equiv.sum_comp e]
  simp only [colour_map e hS]

/-- **The refinement signature of a chord**: the transposition `0` and one other transposition
`w` coloured apart, `k` rounds, added up over `w`. -/
def webSig [NeZero n] (A : Finset (ZMod n)) (k : ℕ) : ℕ :=
  ((List.range n).map fun (i : ℕ) => colourMix (colourSig (blocks A) 0 (i : ZMod n) k)).sum %
    colourMod

/-- Transposing carries the blocks of a chord onto themselves. -/
theorem blocks_image_add [NeZero n] (A : Finset (ZMod n)) (c : ZMod n) :
    (blocks A).image (fun s => s.map (Equiv.addRight c).toEmbedding) = blocks A := by
  have key : ∀ x, (A.image (x - ·)).map (Equiv.addRight c).toEmbedding = A.image ((x + c) - ·) := by
    intro x
    ext z
    simp only [mem_map, mem_image, Equiv.coe_toEmbedding, Equiv.coe_addRight]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, by ring⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, by ring⟩
  ext t
  simp only [blocks, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x + c, (key x).symm⟩
  · rintro ⟨y, rfl⟩; exact ⟨_, ⟨y - c, rfl⟩, by rw [key, sub_add_cancel]⟩

/-- **Two chords of one size with isomorphic nerves have the same refinement signature.** -/
theorem NerveIso.webSig_eq [NeZero n] {A B : Finset (ZMod n)} (hAB : A.card = B.card)
    (h : NerveIso A B) (k : ℕ) : webSig A k = webSig B k := by
  obtain ⟨e, he⟩ := h
  have hS := NerveIso.blocks_image hAB e he
  have hT := blocks_image_add B (-e 0)
  unfold webSig
  rw [← sum_zmod_eq_sum_range (fun w => colourMix (colourSig (blocks A) 0 w k)),
    ← sum_zmod_eq_sum_range (fun w => colourMix (colourSig (blocks B) 0 w k))]
  congr 1
  calc ∑ w, colourMix (colourSig (blocks A) 0 w k)
      = ∑ w, colourMix (colourSig (blocks B) (e 0) (e w) k) := by
        simp only [colourSig_map e hS]
    _ = ∑ w, colourMix (colourSig (blocks B) (e 0) w k) := Equiv.sum_comp e (fun w =>
        colourMix (colourSig (blocks B) (e 0) w k))
    _ = ∑ w, colourMix (colourSig (blocks B) 0 (w + -e 0) k) := by
        refine sum_congr rfl fun w _ => ?_
        have := colourSig_map (Equiv.addRight (-e 0)) hT (e 0) w k
        simp only [Equiv.coe_addRight, add_neg_cancel] at this
        rw [this]
    _ = ∑ w, colourMix (colourSig (blocks B) 0 w k) :=
        Equiv.sum_comp (Equiv.addRight (-e 0)) (fun w => colourMix (colourSig (blocks B) 0 w k))

/-- **Two chords of one size with isomorphic nerves have the same refinement from the
transposition `0`.** -/
theorem NerveIso.rootSig_eq [NeZero n] {A B : Finset (ZMod n)} (hAB : A.card = B.card)
    (h : NerveIso A B) (k : ℕ) : colourSig (blocks A) 0 0 k = colourSig (blocks B) 0 0 k := by
  obtain ⟨e, he⟩ := h
  have hS := NerveIso.blocks_image hAB e he
  have hT := blocks_image_add B (-e 0)
  calc colourSig (blocks A) 0 0 k = colourSig (blocks B) (e 0) (e 0) k :=
        (colourSig_map e hS 0 0 k).symm
    _ = colourSig (blocks B) (e 0 + -e 0) (e 0 + -e 0) k :=
        (colourSig_map (Equiv.addRight (-e 0)) hT (e 0) (e 0) k).symm
    _ = colourSig (blocks B) 0 0 k := by rw [add_neg_cancel]

end OrbitCover
