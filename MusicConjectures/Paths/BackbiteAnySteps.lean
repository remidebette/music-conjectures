module

public import MusicConjectures.Paths.BackbiteFew
public import MusicConjectures.Paths.BackbiteKinds
public import MusicConjectures.Paths.BackbiteLadder
public import MusicConjectures.Paths.BackbiteOneFour
public import MusicConjectures.Paths.BackbiteOneThree
public import MusicConjectures.Paths.BackbiteRings.Notes15To22
public import MusicConjectures.Paths.BackbiteRings.Notes24A
public import MusicConjectures.Paths.BackbiteRings.Notes24B
public import MusicConjectures.Paths.BackbiteRings.Notes25
public import MusicConjectures.Paths.BackbiteRings.Notes26
public import MusicConjectures.Paths.BackbiteRings.Notes27
public import MusicConjectures.Paths.BackbiteRings.Notes28A
public import MusicConjectures.Paths.BackbiteRings.Notes28B
public import MusicConjectures.Paths.BackbiteRings.Notes29
public import MusicConjectures.Paths.BackbiteRings.Notes30A
public import MusicConjectures.Paths.BackbiteRings.Notes30B
public import MusicConjectures.Paths.BackbiteRings.Notes30C
public import MusicConjectures.Paths.BackbiteRings.Notes30D
public import MusicConjectures.Paths.BackbiteRings.Notes30E
public import MusicConjectures.Paths.BackbiteRings.Notes30F
public import MusicConjectures.Paths.BackbiteRings.Notes31
public import MusicConjectures.Paths.BackbiteRings.Notes32A
public import MusicConjectures.Paths.BackbiteRings.Notes32B
public import MusicConjectures.Paths.BackbiteRings.Notes32C
public import MusicConjectures.Paths.BackbiteRings.Notes33A
public import MusicConjectures.Paths.BackbiteRings.Notes33B
public import MusicConjectures.Paths.BackbiteRings.Notes33C
public import MusicConjectures.Paths.BackbiteRings.NotesOneTwo
public import MusicConjectures.Paths.BackbiteThirdsAll
public import MusicConjectures.Paths.BackbiteTwoThree

/-!
# Any two steps on at most 33 notes

**On a ring of at most 33 notes, whatever the two steps are, backbites link all rows**
(`backbiteLinked_two_steps`). A few pairs of steps stand for all of them (`BackbiteKinds`): those
with a proof for every number of notes (1 and 3, 1 and 4, 2 and 3, 3 and 4, a half octave), and,
on each number of notes, those of the books of `BackbiteRings` and of `BackbiteFew`. The steps 1 and
2 are Kazazi's Corollary 1.2 (p. 2); here they have books too.

The question is A. Kazazi's, *Connectivity of the reconfiguration graph of Hamiltonian paths*,
arXiv:2610.05068, p. 1; the proof is ours.
-/

@[expose] public section

namespace Backbite

open SimpleGraph Backbite.Kinds

namespace Kinds

/-- Pairs of steps with a proof for every number of notes from 3 on. -/
def common : List (ℕ × ℕ) := [(1, 0), (1, 1), (1, 3), (1, 4), (2, 3), (3, 4)]

theorem linked_common {n : ℕ} (hn : 3 ≤ n) :
    ∀ x ∈ common, BackbiteLinked (Tree.steps n x.1 x.2) := by
  simp only [common, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨linked_one_zero hn, linked_one_one hn,
    by simpa [Tree.steps] using backbiteLinked_one_three n,
    by simpa [Tree.steps] using backbiteLinked_one_four n,
    by simpa [Tree.steps] using backbiteLinked_two_three n,
    by simpa [Tree.steps] using backbiteLinked_three_four n⟩

/-- The step `a` and the half octave, on `2 m` notes. -/
theorem linked_half {n a m : ℕ} (hn : n = 2 * m) (ha : ¬n ∣ a + a) (hm : 1 ≤ m) :
    BackbiteLinked (Tree.steps n a m) := by
  subst hn
  refine backbiteLinked_zmod_half hm ?_
  rwa [← Nat.cast_add, Ne, ZMod.natCast_eq_zero_iff]

/-- The common pairs and those of `L` stand for all pairs of steps on `n` notes. -/
theorem linked_of_covers {n : ℕ} (L : List (ℕ × ℕ)) (hn : 3 ≤ n)
    (hc : covers n (common ++ L) = true) (hL : ∀ x ∈ L, BackbiteLinked (Tree.steps n x.1 x.2))
    (a b : ZMod n) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod n))) :=
  backbiteLinked_of_known hc (fun x hx => (List.mem_append.mp hx).elim (linked_common hn x) (hL x))
    (by omega) a b

theorem any3 (a b : ZMod 3) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 3))) := by
  refine linked_of_covers [] (by decide) (by decide +kernel) ?_ a b
  simp

theorem any4 (a b : ZMod 4) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 4))) := by
  refine linked_of_covers [(1, 2)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact linked_half rfl (by decide) (by decide)

theorem any5 (a b : ZMod 5) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 5))) := by
  refine linked_of_covers [(1, 2)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact Ring.linked5S1S2

theorem any6 (a b : ZMod 6) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 6))) := by
  refine linked_of_covers [(1, 2), (1, 3), (2, 3)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨Ring.linked6S1S2,
    linked_half rfl (by decide) (by decide),
    linked_half rfl (by decide) (by decide)⟩

theorem any7 (a b : ZMod 7) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 7))) := by
  refine linked_of_covers [(1, 2)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact Ring.linked7S1S2

theorem any8 (a b : ZMod 8) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 8))) := by
  refine linked_of_covers [(1, 2), (1, 4)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨Ring.linked8S1S2,
    linked_half rfl (by decide) (by decide)⟩

theorem any9 (a b : ZMod 9) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 9))) := by
  refine linked_of_covers [(1, 2)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact Ring.linked9S1S2

theorem any10 (a b : ZMod 10) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 10))) := by
  refine linked_of_covers [(1, 2), (1, 5), (2, 5)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨Ring.linked10S1S2,
    linked_half rfl (by decide) (by decide),
    linked_half rfl (by decide) (by decide)⟩

theorem any11 (a b : ZMod 11) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 11))) := by
  refine linked_of_covers [(1, 2)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact Ring.linked11S1S2

theorem any12 (a b : ZMod 12) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 12))) := by
  refine linked_of_covers [(1, 2), (1, 5), (1, 6)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨Ring.linked12S1S2,
    by simpa [Tree.steps] using backbiteLinked_semitones_fourths,
    linked_half rfl (by decide) (by decide)⟩

theorem any13 (a b : ZMod 13) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 13))) := by
  refine linked_of_covers [(1, 2)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact Ring.linked13S1S2

theorem any14 (a b : ZMod 14) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 14))) := by
  refine linked_of_covers [(1, 2), (1, 6), (1, 7), (2, 7)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨Ring.linked14S1S2,
    by simpa [Tree.steps] using backbiteLinked_one_six_fourteen,
    linked_half rfl (by decide) (by decide),
    linked_half rfl (by decide) (by decide)⟩

theorem any15 (a b : ZMod 15) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 15))) := by
  refine linked_of_covers [(1, 2), (3, 5), (1, 5)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨Ring.linked15S1S2,
    Ring.linked15S3S5,
    by simpa [Tree.steps] using backbiteLinked_one_five_fifteen⟩

theorem any16 (a b : ZMod 16) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 16))) := by
  refine linked_of_covers [(1, 2), (1, 7), (1, 8)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨Ring.linked16S1S2,
    by simpa [Tree.steps] using backbiteLinked_one_seven_sixteen,
    linked_half rfl (by decide) (by decide)⟩

theorem any17 (a b : ZMod 17) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 17))) := by
  refine linked_of_covers [(1, 2)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact Ring.linked17S1S2

theorem any18 (a b : ZMod 18) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 18))) := by
  refine linked_of_covers [(1, 2), (1, 5), (1, 6), (1, 8), (1, 9),
    (2, 9)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨Ring.linked18S1S2,
    Ring.linked18S1S5,
    by simpa [Tree.steps] using backbiteLinked_one_six_eighteen,
    by simpa [Tree.steps] using backbiteLinked_one_eight_eighteen,
    linked_half rfl (by decide) (by decide),
    linked_half rfl (by decide) (by decide)⟩

theorem any19 (a b : ZMod 19) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 19))) := by
  refine linked_of_covers [(1, 2)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact Ring.linked19S1S2

theorem any20 (a b : ZMod 20) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 20))) := by
  refine linked_of_covers [(1, 2), (1, 5), (1, 9), (5, 2), (5, 4),
    (1, 10)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨Ring.linked20S1S2,
    Ring.linked20S1S5,
    Ring.linked20S1S9,
    Ring.linked20S5S2,
    Ring.linked20S5S4,
    linked_half rfl (by decide) (by decide)⟩

theorem any21 (a b : ZMod 21) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 21))) := by
  refine linked_of_covers [(1, 2), (1, 7), (1, 8), (3, 7)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨Ring.linked21S1S2,
    Ring.linked21S1S7,
    Ring.linked21S1S8,
    Ring.linked21S3S7⟩

theorem any22 (a b : ZMod 22) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 22))) := by
  refine linked_of_covers [(1, 2), (1, 5), (1, 10), (1, 11),
    (2, 11)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨Ring.linked22S1S2,
    Ring.linked22S1S5,
    Ring.linked22S1S10,
    linked_half rfl (by decide) (by decide),
    linked_half rfl (by decide) (by decide)⟩

theorem any23 (a b : ZMod 23) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 23))) := by
  refine linked_of_covers [(1, 2)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact Ring.linked23S1S2

theorem any24 (a b : ZMod 24) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 24))) := by
  refine linked_of_covers [(1, 2), (1, 5), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (3, 8),
    (6, 1), (1, 12)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨Ring.linked24S1S2,
    Ring.linked24S1S5,
    Ring.linked24S1S7,
    Ring.linked24S1S8,
    Ring.linked24S1S9,
    Ring.linked24S1S10,
    Ring.linked24S1S11,
    Ring.linked24S3S8,
    Ring.linked24S6S1,
    linked_half rfl (by decide) (by decide)⟩

theorem any25 (a b : ZMod 25) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 25))) := by
  refine linked_of_covers [(1, 2), (1, 5), (5, 2)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨Ring.linked25S1S2,
    Ring.linked25S1S5,
    Ring.linked25S5S2⟩

theorem any26 (a b : ZMod 26) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 26))) := by
  refine linked_of_covers [(1, 2), (1, 5), (1, 11), (1, 12), (2, 9), (1, 13),
    (2, 13)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨Ring.linked26S1S2,
    Ring.linked26S1S5,
    Ring.linked26S1S11,
    Ring.linked26S1S12,
    Ring.linked26S2S9,
    linked_half rfl (by decide) (by decide),
    linked_half rfl (by decide) (by decide)⟩

theorem any27 (a b : ZMod 27) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 27))) := by
  refine linked_of_covers [(1, 2), (1, 5), (1, 9), (1, 10)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨Ring.linked27S1S2,
    Ring.linked27S1S5,
    Ring.linked27S1S9,
    Ring.linked27S1S10⟩

theorem any28 (a b : ZMod 28) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 28))) := by
  refine linked_of_covers [(1, 2), (1, 5), (1, 12), (1, 13), (2, 5), (7, 1), (7, 2), (7, 4),
    (1, 14)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨Ring.linked28S1S2,
    Ring.linked28S1S5,
    Ring.linked28S1S12,
    Ring.linked28S1S13,
    Ring.linked28S2S5,
    Ring.linked28S7S1,
    Ring.linked28S7S2,
    Ring.linked28S7S4,
    linked_half rfl (by decide) (by decide)⟩

theorem any29 (a b : ZMod 29) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 29))) := by
  refine linked_of_covers [(1, 2), (1, 5), (2, 5)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨Ring.linked29S1S2,
    Ring.linked29S1S5,
    Ring.linked29S2S5⟩

theorem any30 (a b : ZMod 30) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 30))) := by
  refine linked_of_covers [(1, 2), (1, 5), (1, 9), (1, 10), (1, 11), (1, 13), (1, 14), (2, 5),
    (2, 11), (3, 5), (3, 10), (6, 1), (6, 5), (6, 7), (1, 15), (2, 15)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨Ring.linked30S1S2,
    Ring.linked30S1S5,
    Ring.linked30S1S9,
    Ring.linked30S1S10,
    Ring.linked30S1S11,
    Ring.linked30S1S13,
    Ring.linked30S1S14,
    Ring.linked30S2S5,
    Ring.linked30S2S11,
    Ring.linked30S3S5,
    Ring.linked30S3S10,
    Ring.linked30S6S1,
    Ring.linked30S6S5,
    Ring.linked30S6S7,
    linked_half rfl (by decide) (by decide),
    linked_half rfl (by decide) (by decide)⟩

theorem any31 (a b : ZMod 31) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 31))) := by
  refine linked_of_covers [(1, 2), (1, 5), (2, 5)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨Ring.linked31S1S2,
    Ring.linked31S1S5,
    Ring.linked31S2S5⟩

theorem any32 (a b : ZMod 32) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 32))) := by
  refine linked_of_covers [(1, 2), (1, 5), (1, 14), (1, 15), (2, 5), (3, 5), (8, 1),
    (1, 16)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨Ring.linked32S1S2,
    Ring.linked32S1S5,
    Ring.linked32S1S14,
    Ring.linked32S1S15,
    Ring.linked32S2S5,
    Ring.linked32S3S5,
    Ring.linked32S8S1,
    linked_half rfl (by decide) (by decide)⟩

theorem any33 (a b : ZMod 33) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 33))) := by
  refine linked_of_covers [(1, 2), (1, 5), (1, 6), (1, 10), (1, 11), (1, 12), (2, 5),
    (3, 11)] (by decide) (by decide +kernel) ?_ a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨Ring.linked33S1S2,
    Ring.linked33S1S5,
    Ring.linked33S1S6,
    Ring.linked33S1S10,
    Ring.linked33S1S11,
    Ring.linked33S1S12,
    Ring.linked33S2S5,
    Ring.linked33S3S11⟩

theorem any1 (a b : ZMod 1) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 1))) := by
  refine backbiteLinked_of_known (L := [(0, 0)]) (by decide) ?_ (by decide) a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact backbiteLinked_of_ore _ (by decide)

theorem any2 (a b : ZMod 2) : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod 2))) := by
  refine backbiteLinked_of_known (L := [(1, 0), (1, 1)]) (by decide) ?_ (by decide) a b
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨backbiteLinked_of_ore _ (by decide), backbiteLinked_of_ore _ (by decide)⟩

end Kinds

open Kinds in
/-- **Any two steps on at most 33 notes**: backbites link all rows. (For `n = 0` the notes are the
integers, and there is no row.) -/
theorem backbiteLinked_two_steps {n : ℕ} (hn : n ≤ 33) (a b : ZMod n) :
    BackbiteLinked (circulantGraph ({a, b} : Set (ZMod n))) := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · exact fun l _ hl =>
      absurd (l.finite_toSet.subset fun v _ => hl.2.1 v) (Set.infinite_univ (α := ℤ))
  interval_cases n
  exacts [any1 a b, any2 a b, any3 a b, any4 a b, any5 a b, any6 a b, any7 a b, any8 a b, any9 a b,
    any10 a b, any11 a b, any12 a b, any13 a b, any14 a b, any15 a b, any16 a b, any17 a b,
    any18 a b, any19 a b, any20 a b, any21 a b, any22 a b, any23 a b, any24 a b, any25 a b,
    any26 a b, any27 a b, any28 a b, any29 a b, any30 a b, any31 a b, any32 a b, any33 a b]

end Backbite
