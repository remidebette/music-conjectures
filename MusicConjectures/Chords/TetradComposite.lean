module

public import MusicConjectures.Chords.TetradSubgroup
public import MusicConjectures.Chords.TetradThird

/-!
# Four-note chords on 9, 25 and 27 notes

**On 9, 25 and 27 degrees, two chords of four notes whose orbit covers have isomorphic nerves are
affinely equivalent** (`tetradNerveConverse_nine`, `tetradNerveConverse_twentyFive`,
`tetradNerveConverse_twentySeven`). These are cases of the theorem of H. Koike and I. Kovács
("Isomorphic tetravalent cyclic Haar graphs", Ars Math. Contemp. 7 (2014), 215–235,
arXiv:1212.3208, Theorem 1.1, p. 2), by another proof.

The numbers of walks settle all the chords but a few. Those few contain all three thirds of the note
clock (`TetradThird`), live on a smaller note clock (`TetradSubgroup`), or pass the test on rings of
six (`RingRigidity`).
-/

@[expose] public section

open Finset

namespace OrbitCover

/-- **The computation that settles four notes on `n` degrees**, when every chord left over by the
numbers of walks is determined by the nerve of its cover. A chord is left over when a factor in `U`
carries it, from one of its notes, to a chord in `L`. -/
theorem tetradNerveConverse_of_settled {n : ℕ} [NeZero n] (hn : 2 ≤ n) (X K : ℕ)
    (hX : 16 ^ K < X) (G : List (ZMod n)) (o : ZMod n)
    (hG : ∀ d : ZMod n, d ≠ 0 → d ≠ o → ∃ u v : ZMod n, u * v = 1 ∧ u * d ∈ G)
    (U : List (ZMod n)) (hU : ∀ u ∈ U, ∃ v : ZMod n, u * v = 1) (L : List (Finset (ZMod n)))
    (h : ∀ g ∈ G, ∀ b c : ZMod n, ({0, g, b, c} : Finset (ZMod n)).card = 4 →
      (noSwap X (walkCodes {0, g, b, c} X K) 0 g b c = true ∧
        ∀ t : ZMod n, 4 * t = 0 → t ≠ 0 →
          ({0, g, b, c} : Finset (ZMod n)).image (t + ·) ≠ {0, g, b, c}) ∨
      ∃ T ∈ L, ∃ u ∈ U, ∃ a ∈ [0, g, b, c],
        ({0, g, b, c} : Finset (ZMod n)).image (fun x => u * x + -(u * a)) = T)
    (hL : ∀ T ∈ L, T.card = 4 ∧ Settled T) : TetradNerveConverse n := by
  refine tetradNerveConverse_of_classes hn X K hX G o hG L (fun g hg b c hA => ?_)
    fun T hT T' hT' hN => (hL T hT).2 T' (hL T' hT').1 hN
  refine (h g hg b c hA).imp_right ?_
  rintro ⟨T, hT, u, hu, a, -, hTa⟩
  obtain ⟨v, huv⟩ := hU u hu
  exact ⟨T, hT, u, v, huv, _, hTa⟩

/-- **On 9 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_nine : TetradNerveConverse 9 := by
  have hs : Settled ({0, ((3 : ℕ) : ZMod 9), 2 * ((3 : ℕ) : ZMod 9), 1} : Finset (ZMod 9)) :=
    settled_triangle (by norm_num) (by decide +kernel)
  refine tetradNerveConverse_of_settled (by norm_num) (2 ^ 17) 4 (by norm_num) [1, 3] 0
    (by decide +kernel) [1, 2, 4, 5, 7, 8]
    (by decide +kernel) [{0, ((3 : ℕ) : ZMod 9), 2 * ((3 : ℕ) : ZMod 9), 1}] (by decide +kernel) ?_
  intro T hT
  rw [List.mem_singleton] at hT
  subst hT
  exact ⟨by decide +kernel, hs⟩

/-- **On 25 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_twentyFive : TetradNerveConverse 25 := by
  have h₁ : Settled (({0, 1, 2, 3} : Finset (ZMod 5)).image (spread 25 5)) :=
    settled_spread (by norm_num) (by decide) (by decide) (by decide +kernel)
      fun B hB hN => tetradNerveConverse_prime Nat.prime_five _ B (by decide +kernel) hB hN
  have e : ({0, 1, 2, 3} : Finset (ZMod 5)).image (spread 25 5) = {0, 5, 10, 15} := by
    decide +kernel
  rw [e] at h₁
  have h₂ : Settled ({0, 1, 4, 22} : Finset (ZMod 25)) :=
    settled_of_ringCodes (by norm_num) (2 ^ 17) 4 (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  refine tetradNerveConverse_of_settled (by norm_num) (2 ^ 17) 4 (by norm_num) [1, 5] 0
    (by decide +kernel) [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24]
    (by decide +kernel) [{0, 5, 10, 15}, {0, 1, 4, 22}] (by decide +kernel) ?_
  intro T hT
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl
  · exact ⟨by decide +kernel, h₁⟩
  · exact ⟨by decide +kernel, h₂⟩

set_option maxHeartbeats 1600000 in
-- the kernel checks the numbers of walks of every chord
/-- **On 27 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_twentySeven : TetradNerveConverse 27 := by
  have hs : ∀ c : ZMod 27, 3 * c ≠ 0 →
      Settled ({0, ((9 : ℕ) : ZMod 27), 2 * ((9 : ℕ) : ZMod 27), c} : Finset (ZMod 27)) :=
    fun c hc => settled_triangle (by norm_num) hc
  refine tetradNerveConverse_of_settled (by norm_num) (2 ^ 17) 4 (by norm_num) [1, 3, 9] 0
    (by decide +kernel) [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26]
    (by decide +kernel) [{0, ((9 : ℕ) : ZMod 27), 2 * ((9 : ℕ) : ZMod 27), 1},
      {0, ((9 : ℕ) : ZMod 27), 2 * ((9 : ℕ) : ZMod 27), 3}] (by decide +kernel) ?_
  intro T hT
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl
  · exact ⟨by decide +kernel, hs 1 (by decide +kernel)⟩
  · exact ⟨by decide +kernel, hs 3 (by decide +kernel)⟩

end OrbitCover
