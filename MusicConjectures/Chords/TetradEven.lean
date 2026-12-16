module

public import MusicConjectures.Chords.TetradComposite
public import MusicConjectures.Chords.TetradHalf
public import MusicConjectures.Chords.TetradPeriodic
public import MusicConjectures.Chords.TetradUniform

/-!
# Four-note chords on 6, 18 and 26 notes

**On 6, 18 and 26 degrees, two chords of four notes whose orbit covers have isomorphic nerves are
affinely equivalent** (`tetradNerveConverse_six`, `tetradNerveConverse_eighteen`,
`tetradNerveConverse_twentySix`). These are cases of the theorem of H. Koike and I. Kovács
("Isomorphic tetravalent cyclic Haar graphs", Ars Math. Contemp. 7 (2014), 215–235,
arXiv:1212.3208, Theorem 1.1, p. 2), by another proof.

The numbers of walks settle all the chords but a few. Those few repeat when shifted
(`TetradPeriodic`), contain two notes half the note clock apart (`TetradHalf`) or all three thirds
(`TetradThird`), live on a smaller note clock (`TetradSubgroup`), or pass the test on rings of six
(`RingRigidity`).
-/

@[expose] public section

open Finset

namespace OrbitCover

/-- **On 6 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_six : TetradNerveConverse 6 := by
  have h₁ : Settled ({0, 1, 3, 4} : Finset (ZMod 6)) :=
    settled_of_period (by decide +kernel) fun h => absurd (@h 0 3 (by decide +kernel)) (by decide)
  have h₂ : Settled ({0, ((2 : ℕ) : ZMod 6), 2 * ((2 : ℕ) : ZMod 6), 1} : Finset (ZMod 6)) :=
    settled_triangle (by norm_num) (by decide +kernel)
  refine tetradNerveConverse_of_settled (by norm_num) (2 ^ 17) 4 (by norm_num) [1, 2] 3
    (by decide +kernel) [1, 5]
    (by decide +kernel) [{0, 1, 3, 4}, {0, ((2 : ℕ) : ZMod 6), 2 * ((2 : ℕ) : ZMod 6), 1}]
    (by decide +kernel) ?_
  intro T hT
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl
  · exact ⟨by decide +kernel, h₁⟩
  · exact ⟨by decide +kernel, h₂⟩

set_option maxHeartbeats 1600000 in
-- the kernel checks the numbers of walks of every chord
/-- **On 18 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_eighteen : TetradNerveConverse 18 := by
  have p₁ : Settled ({0, 1, 9, 10} : Finset (ZMod 18)) :=
    settled_of_period (by decide +kernel) fun h => absurd (@h 0 9 (by decide +kernel)) (by decide)
  have p₂ : Settled ({0, 3, 9, 12} : Finset (ZMod 18)) :=
    settled_of_period (by decide +kernel) fun h => absurd (@h 0 9 (by decide +kernel)) (by decide)
  have r₁ : Settled ({0, 1, 2, 10} : Finset (ZMod 18)) :=
    settled_of_ringCodes (by norm_num) (2 ^ 17) 4 (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have q₁ : Settled ({0, ((9 : ℕ) : ZMod 18), 17, 2} : Finset (ZMod 18)) := fun _ hB hN =>
    affineEquiv_of_nerveIso_tetrad_half (by norm_num) (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hB hN
  have q₂ : Settled ({0, ((9 : ℕ) : ZMod 18), 17, 5} : Finset (ZMod 18)) := fun _ hB hN =>
    affineEquiv_of_nerveIso_tetrad_half (by norm_num) (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hB hN
  have t : ∀ c : ZMod 18, 3 * c ≠ 0 →
      Settled ({0, ((6 : ℕ) : ZMod 18), 2 * ((6 : ℕ) : ZMod 18), c} : Finset (ZMod 18)) :=
    fun c hc => settled_triangle (by norm_num) hc
  refine tetradNerveConverse_of_settled (by norm_num) (2 ^ 17) 4 (by norm_num) [1, 2, 3, 6] 9
    (by decide +kernel) [1, 5, 7, 11, 13, 17]
    (by decide +kernel) [{0, 1, 9, 10}, {0, 3, 9, 12}, {0, 1, 2, 10},
      {0, ((9 : ℕ) : ZMod 18), 17, 2}, {0, ((9 : ℕ) : ZMod 18), 17, 5},
      {0, ((6 : ℕ) : ZMod 18), 2 * ((6 : ℕ) : ZMod 18), 1},
      {0, ((6 : ℕ) : ZMod 18), 2 * ((6 : ℕ) : ZMod 18), 2},
      {0, ((6 : ℕ) : ZMod 18), 2 * ((6 : ℕ) : ZMod 18), 3}] (by decide +kernel) ?_
  intro T hT
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, p₁⟩
  · exact ⟨by decide +kernel, p₂⟩
  · exact ⟨by decide +kernel, r₁⟩
  · exact ⟨by decide +kernel, q₁⟩
  · exact ⟨by decide +kernel, q₂⟩
  · exact ⟨by decide +kernel, t 1 (by decide +kernel)⟩
  · exact ⟨by decide +kernel, t 2 (by decide +kernel)⟩
  · exact ⟨by decide +kernel, t 3 (by decide +kernel)⟩

set_option maxHeartbeats 3200000 in
-- the kernel checks the numbers of walks of every chord
/-- **On 26 degrees the nerve determines every chord of four notes** up to an affine map. -/
theorem tetradNerveConverse_twentySix : TetradNerveConverse 26 := by
  have p : Settled ({0, 1, 13, 14} : Finset (ZMod 26)) :=
    settled_of_period (by decide +kernel) fun h => absurd (@h 0 13 (by decide +kernel)) (by decide)
  have s : Settled (({0, 1, 3, 9} : Finset (ZMod 13)).image (spread 26 2)) :=
    settled_spread (by norm_num) (by decide) (by decide) (by decide +kernel)
      fun B hB hN => tetradNerveConverse_thirteen _ B (by decide +kernel) hB hN
  have e : ({0, 1, 3, 9} : Finset (ZMod 13)).image (spread 26 2) = {0, 2, 6, 18} := by
    decide +kernel
  rw [e] at s
  have r1 : Settled ({0, 1, 2, 14} : Finset (ZMod 26)) :=
    settled_of_ringCodes (by norm_num) (2 ^ 25) 6 (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have r2 : Settled ({0, ((13 : ℕ) : ZMod 26), 1, 3} : Finset (ZMod 26)) := fun _ hB hN =>
    affineEquiv_of_nerveIso_tetrad_half (by norm_num) (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hB hN
  have r3 : Settled ({0, ((13 : ℕ) : ZMod 26), 25, 4} : Finset (ZMod 26)) := fun _ hB hN =>
    affineEquiv_of_nerveIso_tetrad_half (by norm_num) (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hB hN
  have r4 : Settled ({0, 1, 7, 20} : Finset (ZMod 26)) :=
    settled_of_ringCodes (by norm_num) (2 ^ 25) 6 (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have r5 : Settled ({0, 1, 3, 9} : Finset (ZMod 26)) :=
    settled_of_ringCodes (by norm_num) (2 ^ 17) 4 (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have r6 : Settled ({0, 1, 5, 6} : Finset (ZMod 26)) :=
    settled_of_ringCodes (by norm_num) (2 ^ 17) 4 (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have r7 : Settled ({0, 2, 6, 22} : Finset (ZMod 26)) :=
    settled_of_ringCodes (by norm_num) (2 ^ 17) 4 (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  refine tetradNerveConverse_of_settled (by norm_num) (2 ^ 17) 4 (by norm_num) [1, 2] 13
    (by decide +kernel) [1, 3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 25]
    (by decide +kernel) [{0, 1, 13, 14}, {0, 2, 6, 18}, {0, 1, 2, 14},
      {0, ((13 : ℕ) : ZMod 26), 1, 3}, {0, ((13 : ℕ) : ZMod 26), 25, 4}, {0, 1, 7, 20},
      {0, 1, 3, 9}, {0, 1, 5, 6}, {0, 2, 6, 22}] (by decide +kernel) ?_
  intro T hT
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, p⟩
  · exact ⟨by decide +kernel, s⟩
  · exact ⟨by decide +kernel, r1⟩
  · exact ⟨by decide +kernel, r2⟩
  · exact ⟨by decide +kernel, r3⟩
  · exact ⟨by decide +kernel, r4⟩
  · exact ⟨by decide +kernel, r5⟩
  · exact ⟨by decide +kernel, r6⟩
  · exact ⟨by decide +kernel, r7⟩

end OrbitCover
