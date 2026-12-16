module

public import MusicConjectures.Chords.PrimeChords
public import MusicConjectures.Chords.WalkCodes

/-!
# Four-note chords on a number of notes that is not prime: a few classes are left

When the number of degrees is not prime, an interval need not be invertible, so a chord is brought
to some `{0, g, b, c}` with `g` in a short list (`exists_affineEquiv_normalForm`), and it can have a
period. The numbers of walks between two notes settle most chords; the others are images of a few
chords, which are compared two by two (`tetradNerveConverse_of_classes`).

A step towards the theorem of H. Koike and I. Kovács ("Isomorphic tetravalent cyclic Haar graphs",
Ars Math. Contemp. 7 (2014), 215–235, arXiv:1212.3208, Theorem 1.1, p. 2), by another proof.
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n : ℕ} [NeZero n]

/-- The nerve of the cover determines the chord `A` of four notes, up to an affine map. -/
def Settled (A : Finset (ZMod n)) : Prop :=
  ∀ B : Finset (ZMod n), B.card = 4 → NerveIso A B → AffineEquiv A B

omit [NeZero n] in
theorem Settled.of_affineEquiv {A A' : Finset (ZMod n)} (h : AffineEquiv A A') (h' : Settled A') :
    Settled A := fun B hB hN => h.trans (h' B hB (h.symm.nerveIso.trans hN))

omit [NeZero n] in
/-- A chord of four notes that no transposition leaves in place has no period. It is enough to
look at the transpositions `t` with `4 * t = 0`. -/
theorem injective_blocks_of_forall {A : Finset (ZMod n)} (hA : A.card = 4)
    (h : ∀ t : ZMod n, 4 * t = 0 → t ≠ 0 → A.image (t + ·) ≠ A) :
    Function.Injective fun x : ZMod n => A.image (x - ·) := by
  intro x y hxy
  have hsum : ∀ z : ZMod n, ∑ w ∈ A.image (z - ·), w = 4 * z - ∑ a ∈ A, a := by
    intro z
    rw [sum_image fun a _ b _ hab => sub_right_injective hab, sum_sub_distrib, sum_const, hA,
      nsmul_eq_mul]
    rfl
  have h' := congrArg (fun s : Finset (ZMod n) => ∑ w ∈ s, w) hxy
  simp only [hsum] at h'
  by_contra hne
  refine h (y - x) (by linear_combination -h') (sub_ne_zero.mpr (Ne.symm hne)) ?_
  have e := congrArg (fun s : Finset (ZMod n) => s.image (y - ·)) hxy
  simp only [image_image] at e
  have e₁ : (y - ·) ∘ (x - ·) = ((y - x) + · : ZMod n → ZMod n) := by
    funext a; simp only [Function.comp]; ring
  have e₂ : (y - ·) ∘ (y - ·) = (id : ZMod n → ZMod n) := by
    funext a; simp only [Function.comp, id]; ring
  rw [e₁, e₂, image_id] at e
  exact e

/-- Equal numbers of walks give equal digits. -/
theorem differ_eq_false (hn : 2 ≤ n) (X K : ℕ) (hX : 16 ^ K < X) {A : Finset (ZMod n)}
    (hA : A.card = 4) {d d' : ZMod n} (hd : ∀ m, walks A m 0 d = walks A m 0 d') :
    differ X (walkCodes A X K) d.val d'.val = false := by
  rw [differ, List.any_eq_false]
  intro x hx
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
  have hm' : m + 1 ≤ K := List.mem_range.mp hm
  have hX' : (A.card * A.card) ^ (m + 1) < X := by
    rw [hA]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hm') hX
  rw [← walks_eq_digit A X (m + 1) hn hX' d, ← walks_eq_digit A X (m + 1) hn hX' d', hd (m + 1)]
  simp

omit [NeZero n] in
/-- If a unit carries every interval, but zero and one other interval `o`, into the list `G`, every
chord of four notes is an affine image of some `{0, g, b, c}` with `g` in `G`. -/
theorem exists_affineEquiv_normalForm (G : List (ZMod n)) (o : ZMod n)
    (hG : ∀ d : ZMod n, d ≠ 0 → d ≠ o → ∃ u v : ZMod n, u * v = 1 ∧ u * d ∈ G)
    {A : Finset (ZMod n)} (hA : A.card = 4) :
    ∃ g ∈ G, ∃ b c : ZMod n, AffineEquiv A {0, g, b, c} ∧
      ({0, g, b, c} : Finset (ZMod n)).card = 4 := by
  -- a note `a`, and a note `q` whose interval from `a` is not `o`
  have main : ∀ a q r s : ZMod n, A = {a, q, r, s} → q ≠ a → q - a ≠ o →
      ∃ g ∈ G, ∃ b c : ZMod n, AffineEquiv A {0, g, b, c} ∧
        ({0, g, b, c} : Finset (ZMod n)).card = 4 := by
    intro a q r s hA' hqa ho
    obtain ⟨u, v, huv, hu⟩ := hG _ (sub_ne_zero.mpr hqa) ho
    have himg : A.image (fun x => u * x + -(u * a)) =
        {0, u * (q - a), u * r + -(u * a), u * s + -(u * a)} := by
      rw [hA']
      simp only [image_insert, image_singleton]
      rw [show u * a + -(u * a) = 0 by ring, show u * q + -(u * a) = u * (q - a) by ring]
    refine ⟨_, hu, _, _, ⟨u, v, _, huv, himg⟩, ?_⟩
    rw [← himg, card_image_of_injective, hA]
    intro x y hxy
    linear_combination v * hxy - (x - y) * huv
  obtain ⟨a, ha⟩ := card_pos.mp (by rw [hA]; norm_num : 0 < A.card)
  have h3 : (A.erase a).card = 3 := by rw [card_erase_of_mem ha, hA]
  obtain ⟨q, r, s, hqr, -, -, hE⟩ := card_eq_three.mp h3
  have hA' : A = {a, q, r, s} := by rw [← hE, insert_erase ha]
  have hq : q ≠ a := (mem_erase.mp (by rw [hE]; simp : q ∈ A.erase a)).1
  have hr : r ≠ a := (mem_erase.mp (by rw [hE]; simp : r ∈ A.erase a)).1
  by_cases ho : q - a = o
  · refine main a r q s (by rw [hA', Finset.insert_comm q r]) hr fun h => hqr ?_
    linear_combination ho - h
  · exact main a q r s hA' hq ho

/-- **The computation that settles four notes on any number of degrees.** The numbers of walks of at
most `K` steps determine all the chords `{0, g, b, c}` but the images of the chords of a list `L`,
and two chords of `L` with isomorphic nerves are affinely equivalent. -/
theorem tetradNerveConverse_of_classes (hn : 2 ≤ n) (X K : ℕ) (hX : 16 ^ K < X) (G : List (ZMod n))
    (o : ZMod n) (hG : ∀ d : ZMod n, d ≠ 0 → d ≠ o → ∃ u v : ZMod n, u * v = 1 ∧ u * d ∈ G)
    (L : List (Finset (ZMod n)))
    (h : ∀ g ∈ G, ∀ b c : ZMod n, ({0, g, b, c} : Finset (ZMod n)).card = 4 →
      (noSwap X (walkCodes {0, g, b, c} X K) 0 g b c = true ∧
        ∀ t : ZMod n, 4 * t = 0 → t ≠ 0 →
          ({0, g, b, c} : Finset (ZMod n)).image (t + ·) ≠ {0, g, b, c}) ∨
      ∃ T ∈ L, ∃ u v : ZMod n, u * v = 1 ∧
        ∃ t : ZMod n, ({0, g, b, c} : Finset (ZMod n)).image (fun x => u * x + t) = T)
    (hL : ∀ T ∈ L, ∀ T' ∈ L, NerveIso T T' → AffineEquiv T T') : TetradNerveConverse n := by
  have key : ∀ A : Finset (ZMod n), A.card = 4 → Settled A ∨ ∃ T ∈ L, AffineEquiv A T := by
    intro A hA
    obtain ⟨g, hg, b, c, hAD, hD⟩ := exists_affineEquiv_normalForm G o hG hA
    rcases h g hg b c hD with ⟨h₁, h₂⟩ | ⟨T, hT, u, v, huv, t, ht⟩
    · exact .inl (Settled.of_affineEquiv hAD fun B hB hN =>
        affineEquiv_of_nerveIso_pairRigid (hD.trans hB.symm)
          (pairRigid_of_noSwap hn X K hX hD h₁) (injective_blocks_of_forall hD h₂) hN)
    · exact .inr ⟨T, hT, hAD.trans ⟨u, v, t, huv, ht⟩⟩
  intro A B hA hB hAB
  rcases key A hA with hs | ⟨T, hT, hAT⟩
  · exact hs B hB hAB
  rcases key B hB with hs | ⟨T', hT', hBT⟩
  · exact (hs A hA hAB.symm).symm
  · exact (hAT.trans (hL T hT T' hT' ((hAT.symm.nerveIso.trans hAB).trans hBT.nerveIso))).trans
      hBT.symm

end OrbitCover
