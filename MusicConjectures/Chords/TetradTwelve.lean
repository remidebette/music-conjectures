module

public import MusicConjectures.Chords.NerveInvariants
public import MusicConjectures.Chords.TriadTheorem

/-!
# Four-note chords on 12 notes are determined by the nerve of their cover

**On 12 notes, two chords of four notes whose orbit covers have isomorphic nerves are affinely
equivalent** (`tetradNerveConverse_twelve`): one is the image of the other under a map
`x ↦ u x + t` with `u` among 1, 5, 7, 11.

This is the case of 12 degrees of the theorem of H. Koike and I. Kovács ("Isomorphic tetravalent
cyclic Haar graphs", Ars Math. Contemp. 7 (2014), 215–235, arXiv:1212.3208, Theorem 1.1, p. 2):
for four notes the statement fails exactly when 8 divides the number of degrees. Their proof goes
through the automorphism groups of the graphs. The proof here is by invariants and a finite
check:

* `tetradReps` : 21 chords, one in each affine class (`tetrad_cover_zero`, `tetrad_cover`: every
  chord of four notes is an affine image of one of them).
* `tetradFeat` : the number of different chords in the cover and, for a chord with no period, the
  numbers of chords reached in two or three steps between chords sharing a given number of notes
  (`reach`); for a chord with a period, the number of triples of chords sharing two notes two by
  two. A nerve isomorphism keeps all of them (`NerveInvariants`).
* `tetradFeat_nodup` : the 21 chords have 21 different values.

In music: the 21 classes are the four-note chord types up to transposition and up to the
multiplications by 5, 7 and 11 (the last is inversion). What the nerve keeps of a chord is how
many notes it shares with each of its transpositions, without the names of the intervals; the
theorem says this is enough to recover the chord type.
-/

@[expose] public section

open Finset

namespace OrbitCover

/-- One chord of four notes in each affine class on 12 notes. -/
def tetradReps : List (Finset (ZMod 12)) :=
  [{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}, {0, 1, 2, 6}, {0, 1, 2, 7}, {0, 1, 3, 4},
   {0, 1, 3, 5}, {0, 1, 3, 6}, {0, 1, 3, 7}, {0, 1, 3, 9}, {0, 1, 3, 10}, {0, 1, 4, 5},
   {0, 1, 4, 7}, {0, 1, 4, 8}, {0, 1, 4, 9}, {0, 1, 5, 6}, {0, 2, 4, 6}, {0, 2, 4, 8},
   {0, 1, 6, 7}, {0, 2, 6, 8}, {0, 3, 6, 9}]

/-- What is read off the nerve of the cover of a chord on 12 notes. -/
def tetradFeat (A : Finset (ZMod 12)) : List ℕ :=
  (blocks A).card ::
    if (blocks A).card = 12 then
      [(reach A {2} 0 2).card, (reach A {0} 0 2).card, (reach A {3} 0 2).card,
        (reach A {0, 2} 0 2).card, (reach A {0} 0 3).card]
    else [tupleCount (blocks A) 3 (sharePattern fun i j => if i = j then 4 else 2)]

/-- A nerve isomorphism keeps what `tetradFeat` reads. -/
theorem NerveIso.tetradFeat_eq {A B : Finset (ZMod 12)} (hAB : A.card = B.card)
    (h : NerveIso A B) : tetradFeat A = tetradFeat B := by
  have hb := h.card_blocks_eq hAB
  unfold tetradFeat
  rw [← hb]
  by_cases h12 : (blocks A).card = 12
  · have hinj : Function.Injective fun x : ZMod 12 => A.image (x - ·) := by
      have hc : (univ.image fun x : ZMod 12 => A.image (x - ·)).card =
          (univ : Finset (ZMod 12)).card := by
        rw [card_univ, ZMod.card]; exact h12
      have := card_image_iff.mp hc
      exact fun x y hxy => this (mem_coe.mpr (mem_univ x)) (mem_coe.mpr (mem_univ y)) hxy
    simp only [h12, ite_true]
    rw [h.card_reach_eq hAB hinj, h.card_reach_eq hAB hinj,
      h.card_reach_eq hAB hinj, h.card_reach_eq hAB hinj, h.card_reach_eq hAB hinj]
  · simp only [h12, ite_false]
    rw [h.tupleCount_share_eq hAB]

/-- Every chord of four notes that contains `0` is an affine image of one of the 21. -/
theorem tetrad_cover_zero : ∀ a b c : ZMod 12, ({0, a, b, c} : Finset (ZMod 12)).card = 4 →
    ∃ u ∈ ({1, 5, 7, 11} : Finset (ZMod 12)), ∃ t : ZMod 12,
      ({0, a, b, c} : Finset (ZMod 12)).image (fun x => u * x + t) ∈ tetradReps := by
  decide +kernel

/-- Every chord of four notes on 12 notes is an affine image of one of the 21. -/
theorem tetrad_cover (A : Finset (ZMod 12)) (hA : A.card = 4) :
    ∃ u ∈ ({1, 5, 7, 11} : Finset (ZMod 12)), ∃ t : ZMod 12,
      A.image (fun x => u * x + t) ∈ tetradReps := by
  obtain ⟨p, hp⟩ := card_pos.mp (by rw [hA]; norm_num : 0 < A.card)
  have hinj : Function.Injective fun x : ZMod 12 => x - p := sub_left_injective
  have h0 : (0 : ZMod 12) ∈ A.image (· - p) := mem_image.mpr ⟨p, hp, sub_self p⟩
  have hc : ((A.image (· - p)).erase 0).card = 3 := by
    rw [card_erase_of_mem h0, card_image_of_injective _ hinj, hA]
  obtain ⟨a, b, c, -, -, -, habc⟩ := card_eq_three.mp hc
  have hA' : A.image (· - p) = {0, a, b, c} := by
    rw [← habc, insert_erase h0]
  obtain ⟨u, hu, t, hR⟩ := tetrad_cover_zero a b c (by
    rw [← hA', card_image_of_injective _ hinj, hA])
  refine ⟨u, hu, t - u * p, ?_⟩
  rw [← hA', image_image] at hR
  have : (fun x : ZMod 12 => u * x + (t - u * p)) = (fun x => u * x + t) ∘ fun x => x - p := by
    funext x; simp only [Function.comp]; ring
  rw [this]; exact hR

/-- The 21 chords are told apart by `tetradFeat`. -/
theorem tetradFeat_nodup : (tetradReps.map tetradFeat).Nodup := by
  decide +kernel

/-- **On 12 notes, two chords of four notes with isomorphic nerves are affinely equivalent.** -/
theorem tetradNerveConverse_twelve (A B : Finset (ZMod 12)) (hA : A.card = 4) (hB : B.card = 4)
    (h : NerveIso A B) : AffineEquiv A B := by
  obtain ⟨u, hu, t, hR⟩ := tetrad_cover A hA
  obtain ⟨u', hu', t', hS⟩ := tetrad_cover B hB
  have sq : ∀ w ∈ ({1, 5, 7, 11} : Finset (ZMod 12)), w * w = 1 := by decide
  have hAR : AffineEquiv A (A.image fun x => u * x + t) := ⟨u, u, t, sq u hu, rfl⟩
  have hBS : AffineEquiv B (B.image fun x => u' * x + t') := ⟨u', u', t', sq u' hu', rfl⟩
  have inj : ∀ w ∈ ({1, 5, 7, 11} : Finset (ZMod 12)), ∀ s : ZMod 12,
      Function.Injective fun x : ZMod 12 => w * x + s := by
    intro w hw s x y hxy
    have h1 : w * x = w * y := add_right_cancel hxy
    calc x = w * w * x := by rw [sq w hw, one_mul]
      _ = w * w * y := by rw [mul_assoc, h1, ← mul_assoc]
      _ = y := by rw [sq w hw, one_mul]
  have hN : NerveIso (A.image fun x => u * x + t) (B.image fun x => u' * x + t') :=
    (hAR.symm.nerveIso.trans h).trans hBS.nerveIso
  have hcard : (A.image fun x => u * x + t).card = (B.image fun x => u' * x + t').card := by
    rw [card_image_of_injective _ (inj u hu t), card_image_of_injective _ (inj u' hu' t'), hA, hB]
  have heq := List.inj_on_of_nodup_map tetradFeat_nodup hR hS (hN.tetradFeat_eq hcard)
  exact hAR.trans (heq ▸ hBS.symm)

end OrbitCover
