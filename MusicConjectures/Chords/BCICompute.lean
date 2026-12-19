module

public import MusicConjectures.Chords.BCINoteClocks
public import MusicConjectures.Chords.WebRefinement
public import Mathlib.Combinatorics.Colex
public import Mathlib.Data.List.Sort

/-!
# Proving a note clock BCI by a computation the kernel checks

A recipe for `IsBCI n` on a small note clock (`isBCI_of_tables`), used for 4, 6, 9, 10, 12, 14 and
15 notes (`BCISmall`, `BCITwelve`, `BCIFifteen`; the primes are all done at once in `BCIPrime`). For every size `k` up to `n / 2` it takes a list `L`
of chords, one in each affine class, and asks the kernel two things.

* **Every chord of `k` notes is an affine image of one in `L`** (`coverCheck`). A translation
  moves a note of the chord to `0`, so only the chords holding `0` are run through: the lists
  `0 :: l` with `l` a list of `k - 1` numbers from `1` to `n - 1` in increasing order. A chord is
  written as the number `mask` whose binary digits are its notes, the masks of `L` as the binary
  digits of one number (`maskSet`), and for each chord some map `x ↦ u x + t`, `u` from a given
  list of units, must carry it to a digit of that number (`affMaskL`).
* **No two chords of `L` have isomorphic nerves**: the invariant `chordSig`, two colour
  refinements of the web (`WebRefinement`), takes different values on them. The refinement from
  one marked transposition (three rounds) is not enough on 12 notes: it does not tell apart the
  pentachords `{0, 1, 3, 5, 6}` and `{0, 1, 2, 4, 7}` (Forte's 5-Z12 and 5-Z36, which share their
  interval content); the refinement from two marked transpositions, summed over the second, does.

Chords of more than `n / 2` notes are complements, and a chord and its complement are BCI together
(`NerveIso.compl`, `AffineEquiv.compl`; A. Sattari, M. Arezoomand and M. A. Iranmanesh, "On
BCI-groups and CI-groups", arXiv:2003.06624, 2020, Lemma 2, p. 6).

The lists are written by `node scripts/bci_families.js lean N`, which also reports whether
`chordSig` tells the classes apart (it does up to 15 notes; on 20, 21 and 22 it does not,
`notes/problems/bci-note-clocks.md`). The kernel checks take about 25 s for 12 notes and 2.5 min
for 15 (`BCIFifteen`, out of the default target); past 15 the number of chords to run through
(`2 ^ 18` on 20 notes) and of classes to sign (4332 on 20) put this route out of reach.
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n : ℕ}

/-- An affine image of a chord has as many notes. -/
theorem AffineEquiv.card_eq {A B : Finset (ZMod n)} (h : AffineEquiv A B) : A.card = B.card := by
  obtain ⟨u, v, b, huv, rfl⟩ := h
  refine (card_image_of_injective _ fun x y hxy => ?_).symm
  have h' : v * (u * x) = v * (u * y) := by rw [add_right_cancel hxy]
  rwa [← mul_assoc, ← mul_assoc, mul_comm v u, huv, one_mul, one_mul] at h'

variable [NeZero n]

/-- The number whose binary digits are the notes of a chord. -/
def mask (s : Finset (ZMod n)) : ℕ := ∑ x ∈ s, 2 ^ x.val

/-- The binary digits of `mask s` are the notes of `s`. -/
theorem testBit_mask (s : Finset (ZMod n)) (x : ZMod n) : (mask s).testBit x.val ↔ x ∈ s := by
  have h : mask s = ∑ i ∈ s.map ⟨ZMod.val, ZMod.val_injective n⟩, 2 ^ i := by
    rw [mask, sum_map]; rfl
  rw [h, ← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
  simp only [mem_map, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨y, hy, hxy⟩ => ZMod.val_injective n hxy ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

theorem mask_injective : Function.Injective (mask (n := n)) := fun s t h => by
  ext x; rw [← testBit_mask, ← testBit_mask, h]

/-- The number whose binary digits are the masks of the chords of a list. -/
def maskSet (L : List (Finset (ZMod n))) : ℕ := (L.map fun R => 2 ^ mask R).sum

theorem mem_of_testBit_maskSet {L : List (Finset (ZMod n))} (hL : L.Nodup)
    {m : ℕ} (h : (maskSet L).testBit m) : ∃ R ∈ L, mask R = m := by
  have hnd : (L.map mask).Nodup := hL.map mask_injective
  have hs : maskSet L = ∑ i ∈ (L.map mask).toFinset, 2 ^ i := by
    rw [List.sum_toFinset _ hnd, List.map_map]; rfl
  rw [hs, ← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow,
    List.mem_toFinset, List.mem_map] at h
  exact h

/-- The mask of the image of the chord with notes `l` under `x ↦ u x + t`. -/
def affMaskL (n u t : ℕ) (l : List ℕ) : ℕ := (l.map fun x => 2 ^ ((u * x + t) % n)).sum

/-- The check, run by the kernel, that every chord of `k` notes holding `0` is carried into the list
`L` by some `x ↦ u x + t`, `u` in `U`. -/
def coverCheck (n k : ℕ) (U : List ℕ) (L : List (Finset (ZMod n))) : Bool :=
  let S := maskSet L
  ((List.range' 1 (n - 1)).sublistsLen (k - 1)).all fun l =>
    U.any fun u => (List.range n).any fun t => S.testBit (affMaskL n u t (0 :: l))

/-- The mask of an affine image, read from the notes of a chord listed without `0`. -/
theorem affMaskL_eq {u : ℕ} (hu : IsUnit (u : ZMod n)) (t : ℕ) (A : Finset (ZMod n))
    (h0 : (0 : ZMod n) ∈ A) :
    affMaskL n u t (0 :: ((A.erase 0).image ZMod.val).sort) =
      mask (A.image fun x => (u : ZMod n) * x + (t : ZMod n)) := by
  have hinj : Function.Injective fun x : ZMod n => (u : ZMod n) * x + t := by
    intro x y h
    exact hu.mul_left_cancel (add_right_cancel h)
  set g : ZMod n → ℕ := fun x => 2 ^ ((u : ZMod n) * x + t).val with hg
  have hterm : ∀ i : ℕ, 2 ^ ((u * i + t) % n) = g (i : ZMod n) := by
    intro i
    simp only [hg]
    congr 1
    rw [← ZMod.val_natCast]
    push_cast; ring_nf
  have hl : (((A.erase 0).image ZMod.val).sort).Nodup := (sortedLT_sort _).nodup
  have key : ((((A.erase 0).image ZMod.val).sort).map fun i : ℕ => g (i : ZMod n)).sum =
      ∑ x ∈ A.erase 0, g x := by
    rw [← List.sum_toFinset _ hl, sort_toFinset, sum_image fun x _ y _ h => ZMod.val_injective n h]
    exact sum_congr rfl fun x _ => by rw [ZMod.natCast_zmod_val]
  rw [affMaskL, List.map_cons, List.sum_cons, hterm 0, Nat.cast_zero,
    List.map_congr_left fun i _ => hterm i, key, mask, sum_image fun x _ y _ h => hinj h,
    add_sum_erase A g h0]

theorem coverCheck.exists {k : ℕ} {U : List ℕ} {L : List (Finset (ZMod n))}
    (hU : ∀ u ∈ U, IsUnit (u : ZMod n)) (hL : coverCheck n k U L = true) (hnd : L.Nodup)
    (A : Finset (ZMod n)) (hA : A.card = k) (hk : 1 ≤ k) : ∃ R ∈ L, AffineEquiv A R := by
  obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < A.card)
  set A' := A.image fun x => 1 * x + -p with hA'
  have hAA' : AffineEquiv A A' := ⟨1, 1, -p, one_mul 1, rfl⟩
  have hinj : Function.Injective fun x : ZMod n => 1 * x + -p := fun x y h => by simpa using h
  have h0 : (0 : ZMod n) ∈ A' := mem_image.mpr ⟨p, hp, by ring⟩
  set sl := ((A'.erase 0).image ZMod.val).sort with hsl
  have hsub : sl ∈ (List.range' 1 (n - 1)).sublistsLen (k - 1) := by
    rw [List.mem_sublistsLen]
    refine ⟨List.sublist_of_subperm_of_sortedLE ?_ (sortedLT_sort _).sortedLE
      (List.sortedLE_range' 1 (n - 1) 1), ?_⟩
    · refine (sortedLT_sort _).nodup.subperm fun i hi => ?_
      rw [mem_sort, mem_image] at hi
      obtain ⟨x, hx, rfl⟩ := hi
      have hx0 : x ≠ 0 := (mem_erase.mp hx).1
      have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h => hx0 ((ZMod.val_eq_zero x).mp h)
      have hlt := ZMod.val_lt x
      rw [List.mem_range'_1]
      omega
    · rw [length_sort, card_image_of_injective _ (ZMod.val_injective n), card_erase_of_mem h0,
        card_image_of_injective _ hinj, hA]
  have hm := List.all_eq_true.mp hL sl hsub
  simp only [List.any_eq_true, List.mem_range] at hm
  obtain ⟨u, hu, t, -, hb⟩ := hm
  rw [hsl, affMaskL_eq (hU u hu) t A' h0] at hb
  obtain ⟨R, hR, hRm⟩ := mem_of_testBit_maskSet hnd hb
  obtain ⟨w, hw⟩ := hU u hu
  refine ⟨R, hR, hAA'.trans ⟨u, ↑w⁻¹, t, ?_, (mask_injective hRm).symm⟩⟩
  rw [← hw, Units.mul_inv]

/-- The invariant of the web used for the small note clocks: the refinement from the
transposition `0`, three rounds, and the refinement from `0` and a second transposition, two
rounds, summed over the second. -/
def chordSig (A : Finset (ZMod n)) : ℕ × ℕ := (colourSig (blocks A) 0 0 3, webSig A 2)

theorem NerveIso.chordSig_eq {A B : Finset (ZMod n)} (hAB : A.card = B.card) (h : NerveIso A B) :
    chordSig A = chordSig B := by
  rw [chordSig, chordSig, h.rootSig_eq hAB, h.webSig_eq hAB]

/-- **The recipe**: lists of chords for the sizes up to `n / 2` that cover every chord
(`coverCheck`) and that `chordSig` tells apart give `IsBCI n`. -/
theorem isBCI_of_tables {U : List ℕ} (hU : ∀ u ∈ U, IsUnit (u : ZMod n))
    (h : ∀ k, 1 ≤ k → 2 * k ≤ n →
      ∃ L : List (Finset (ZMod n)), coverCheck n k U L = true ∧ (L.map chordSig).Nodup) :
    IsBCI n := by
  intro A B hAB hN
  wlog hk : 2 * A.card ≤ n generalizing A B
  · have hc : 2 * Aᶜ.card ≤ n := by
      rw [card_compl, ZMod.card]; omega
    have := this Aᶜ Bᶜ (by rw [card_compl, card_compl, hAB]) (hN.compl hAB) hc
    simpa using this.compl
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · have hB0 : B.card = 0 := hAB ▸ h0
    rw [card_eq_zero.mp h0, card_eq_zero.mp hB0]
    exact AffineEquiv.refl _
  obtain ⟨L, hL, hnodup⟩ := h A.card hpos hk
  have hnd : L.Nodup := hnodup.of_map _
  obtain ⟨R, hR, hAR⟩ := coverCheck.exists hU hL hnd A rfl hpos
  obtain ⟨R', hR', hBR⟩ := coverCheck.exists hU hL hnd B hAB.symm hpos
  have hNR : NerveIso R R' := (hAR.symm.nerveIso.trans hN).trans hBR.nerveIso
  have hRR : R = R' := List.inj_on_of_nodup_map hnodup hR hR'
    (hNR.chordSig_eq (hAR.card_eq.symm.trans (hAB.trans hBR.card_eq)))
  subst hRR
  exact hAR.trans hBR.symm

end OrbitCover
