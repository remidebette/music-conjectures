module

public import MusicConjectures.Paths.ClockPatterns.Notes116To128
public import MusicConjectures.Paths.ClockPatterns.Notes129To144
public import MusicConjectures.Paths.ClockPatterns.Notes152To176
public import MusicConjectures.Paths.ClockPatterns.Notes16To24
public import MusicConjectures.Paths.ClockPatterns.Notes184To248
public import MusicConjectures.Paths.ClockPatterns.Notes25To36
public import MusicConjectures.Paths.ClockPatterns.Notes272To304
public import MusicConjectures.Paths.ClockPatterns.Notes352To368
public import MusicConjectures.Paths.ClockPatterns.Notes38To46
public import MusicConjectures.Paths.ClockPatterns.Notes416
public import MusicConjectures.Paths.ClockPatterns.Notes464
public import MusicConjectures.Paths.ClockPatterns.Notes48To52
public import MusicConjectures.Paths.ClockPatterns.Notes496
public import MusicConjectures.Paths.ClockPatterns.Notes4To6
public import MusicConjectures.Paths.ClockPatterns.Notes54To60
public import MusicConjectures.Paths.ClockPatterns.Notes592
public import MusicConjectures.Paths.ClockPatterns.Notes608To736
public import MusicConjectures.Paths.ClockPatterns.Notes62To72
public import MusicConjectures.Paths.ClockPatterns.Notes76To92
public import MusicConjectures.Paths.ClockPatterns.Notes8To15
public import MusicConjectures.Paths.ClockPatterns.Notes96To114
public import MusicConjectures.Paths.EightNeighboursClocks
public import MusicConjectures.Paths.LargeNoteClocks
public import MusicConjectures.Paths.MiddleTable.Notes101To623
public import MusicConjectures.Paths.MiddleTable.Notes1092To1259
public import MusicConjectures.Paths.MiddleTable.Notes1260To1403
public import MusicConjectures.Paths.MiddleTable.Notes1404To1440
public import MusicConjectures.Paths.MiddleTable.Notes624To881
public import MusicConjectures.Paths.MiddleTable.Notes882To1091

/-!
# Eight neighbours on every note clock

**`EightSteps.isHamiltonDecomposableInto_of_finite_cyclic`**: `S` is a set of eight elements that
generates a finite cyclic group, without 0 and with the opposite of each element. The graph that
joins `x` with the elements `x + s` splits into four Hamilton cycles: four closed tours that each
meet every element once, and that share out all edges. Nothing else is asked, neither of the steps
nor of the size.

There are three parts.

* *At most 100 elements*: a finite check of all choices of steps (`EightNeighboursClocks.lean`).
* *From 101 to 1 440* (`isHamiltonDecomposableInto_of_middle_note_clock`): the kernel goes through
  the numbers of classes of the four steps (`MiddleTable.lean`). For most of them a theorem applies
  whatever the steps are. For the 2 330 others the kernel goes through the steps, and finds for each
  choice four walks on fewer notes that become four Hamilton cycles (`ClockPatterns.lean`).
* *More than 1 440*: `LargeNoteClocks.lean`.

This is the case of eight neighbours, for cyclic groups, of a question of B. Alspach (Research
problem 59, *Discrete Math.* 50 (1984) p. 115, doi:10.1016/0012-365X(84)90041-4);
`EightNeighbours.lean` says what else is claimed. The other finite commutative groups are not
settled here.
-/

@[expose] public section

namespace EightSteps

open SimpleGraph PaperLib.SimpleGraph ClockPatterns

@[inherit_doc covered_append] local infixl:65 " ++' " => covered_append

/-- All choices in the list have been checked. -/
theorem covered_choices : ∀ q ∈ choices, CoveredCode q :=
  covered4_0 ++' covered4_1 ++' covered4_2 ++' covered6 ++' covered8 ++' covered9 ++' covered10 ++'
  covered12 ++' covered14 ++' covered15 ++' covered16_0 ++' covered16_1 ++' covered18 ++'
  covered20 ++' covered21 ++' covered22 ++' covered24 ++' covered25 ++' covered26 ++' covered27 ++'
  covered28 ++' covered30 ++' covered32 ++' covered33 ++' covered34 ++' covered35 ++' covered36 ++'
  covered38 ++' covered39 ++' covered40 ++' covered42 ++' covered44 ++' covered45 ++' covered46 ++'
  covered48_0 ++' covered48_1 ++' covered50 ++' covered51 ++' covered52 ++' covered54 ++'
  covered55 ++' covered56 ++' covered57_0 ++' covered57_1 ++' covered58 ++' covered60 ++'
  covered62 ++' covered64 ++' covered66 ++' covered68 ++' covered69 ++' covered70 ++' covered72 ++'
  covered76 ++' covered77 ++' covered78 ++' covered80 ++' covered84 ++' covered88 ++' covered90 ++'
  covered92 ++' covered96 ++' covered102 ++' covered104 ++' covered108 ++' covered110 ++'
  covered111 ++' covered112 ++' covered114 ++' covered116 ++' covered120 ++' covered123 ++'
  covered124 ++' covered126 ++' covered128 ++' covered129 ++' covered132 ++' covered136 ++'
  covered138 ++' covered140 ++' covered144 ++' covered152 ++' covered154 ++' covered156 ++'
  covered162 ++' covered174 ++' covered176 ++' covered184 ++' covered186 ++' covered204 ++'
  covered208 ++' covered228 ++' covered232 ++' covered248 ++' covered272 ++' covered304 ++'
  covered352 ++' covered368 ++' covered416 ++' covered464 ++' covered496 ++' covered592 ++'
  covered608 ++' covered736

namespace MiddleTable

open Four

/-- The row of the table for each number of notes. -/
theorem exists_row {n : ℕ} (hl : 101 ≤ n) (hn : n ≤ 1440) :
    ∃ R, row n R = true ∧ ∀ q ∈ R, CoveredCode q := by
  rcases Nat.lt_or_ge n 360 with h | h
  · exact row_of_rows rows101 covered_choices (by omega) h
  rcases Nat.lt_or_ge n 504 with h | h
  · exact row_of_rows rows360 covered_choices (by omega) h
  rcases Nat.lt_or_ge n 624 with h | h
  · exact row_of_rows rows504 covered_choices (by omega) h
  rcases Nat.lt_or_ge n 720 with h | h
  · exact row_of_rows rows624 covered_choices (by omega) h
  rcases Nat.lt_or_ge n 804 with h | h
  · exact row_of_rows rows720 covered_choices (by omega) h
  rcases Nat.lt_or_ge n 882 with h | h
  · exact row_of_rows rows804 covered_choices (by omega) h
  rcases Nat.lt_or_ge n 960 with h | h
  · exact row_of_rows rows882 covered_choices (by omega) h
  rcases Nat.lt_or_ge n 1026 with h | h
  · exact row_of_rows rows960 covered_choices (by omega) h
  rcases Nat.lt_or_ge n 1092 with h | h
  · exact row_of_rows rows1026 covered_choices (by omega) h
  rcases Nat.lt_or_ge n 1170 with h | h
  · exact row_of_rows rows1092 covered_choices (by omega) h
  rcases Nat.lt_or_ge n 1232 with h | h
  · exact row_of_rows rows1170 covered_choices (by omega) h
  rcases Nat.lt_or_ge n 1260 with h | h
  · exact row_of_rows rows1232 covered_choices (by omega) h
  rcases Nat.lt_or_ge n 1296 with h | h
  · exact row_of_rows rows1260 covered_choices (by omega) h
  rcases Nat.lt_or_ge n 1350 with h | h
  · exact row_of_rows rows1296 covered_choices (by omega) h
  rcases Nat.lt_or_ge n 1404 with h | h
  · exact row_of_rows rows1350 covered_choices (by omega) h
  exact row_of_rows rows1404 covered_choices h (by omega)

/-- Four steps in any order. -/
theorem goal {n : ℕ} [NeZero n] (hl : 101 ≤ n) (hn : n ≤ 1440) {S : Finset (ZMod n)}
    {a b c d : ZMod n} (h : Four S a b c d) : Goal S := by
  obtain ⟨R, t, hR⟩ := exists_row hl hn
  have key : ∀ {a b c d : ZMod n}, Four S a b c d → ix b ≤ ix a → ix c ≤ ix b → ix d ≤ ix c →
      Goal S := fun {a b c d} h h1 h2 h3 => by
    by_cases d1 : ix d = 1
    · exact h.last.of_one d1
    · exact of_row t hR hn h d1 h1 h2 h3
  -- the step with the most classes first, then the order of the three others
  have three : ∀ {a b c d : ZMod n}, Four S a b c d → ix b ≤ ix a → ix c ≤ ix a → ix d ≤ ix a →
      Goal S := fun {a b c d} h lb lc ld => by
    rcases Nat.le_total (ix b) (ix c) with bc | bc <;>
      rcases Nat.le_total (ix b) (ix d) with bd | bd <;>
        rcases Nat.le_total (ix c) (ix d) with cd | cd
    · exact key h.swap'.swap''.swap' ld cd bc
    · exact key h.swap'.swap'' lc cd bd
    · exact key h.swap' lc bc bd
    · exact key h.swap' lc bc bd
    · exact key h.swap''.swap' ld bd bc
    · exact key h.swap''.swap' ld bd bc
    · exact key h.swap'' lb bd cd
    · exact key h lb bc cd
  rcases (by omega : (ix b ≤ ix a ∧ ix c ≤ ix a ∧ ix d ≤ ix a) ∨
    (ix a ≤ ix b ∧ ix c ≤ ix b ∧ ix d ≤ ix b) ∨ (ix a ≤ ix c ∧ ix b ≤ ix c ∧ ix d ≤ ix c) ∨
    (ix a ≤ ix d ∧ ix b ≤ ix d ∧ ix c ≤ ix d)) with ⟨l, m, n⟩ | ⟨l, m, n⟩ | ⟨l, m, n⟩ | ⟨l, m, n⟩
  · exact three h l m n
  · exact three h.swap l m n
  · exact three h.swap'.swap l m n
  · exact three h.last l m n

end MiddleTable

/-- **Eight neighbours on a note clock of 101 to 1 440 notes.** -/
theorem isHamiltonDecomposableInto_of_middle_note_clock {n : ℕ} [NeZero n] (hl : 101 ≤ n)
    (hn : n ≤ 1440) {S : Finset (ZMod n)} (eight : S.card = 8) (zero : 0 ∉ S)
    (neg : ∀ x ∈ S, -x ∈ S) (gen : AddSubgroup.closure (S : Set (ZMod n)) = ⊤) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set (ZMod n))) 4 := by
  obtain ⟨v, hv, st⟩ := exists_four_of_eight eight neg
    (add_self_ne_zero_of_cyclic (by rw [eight]; decide) zero neg)
  exact MiddleTable.goal hl hn
    ⟨eight, neg, gen, hv 0, hv 1, hv 2, hv 3, st _ _ (by decide), st _ _ (by decide),
      st _ _ (by decide), st _ _ (by decide), st _ _ (by decide), st _ _ (by decide)⟩

/-- **Eight neighbours on every note clock.** Eight steps that generate a finite cyclic group,
without 0 and with the opposite of each step, split its graph into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_finite_cyclic {A : Type*} [AddCommGroup A] [Finite A]
    [IsAddCyclic A] {S : Finset A} (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  rcases Nat.lt_or_ge 1440 (Nat.card A) with large | hn
  · exact isHamiltonDecomposableInto_of_many_notes large eight zero neg gen
  rcases Nat.lt_or_ge 100 (Nat.card A) with hl | small
  · have : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
    exact isHamiltonDecomposableInto_of_zmod
      (fun _ h1 h2 h3 h4 => isHamiltonDecomposableInto_of_middle_note_clock hl hn h1 h2 h3 h4)
      eight zero neg gen
  · exact isHamiltonDecomposableInto_of_small_cyclic_group small eight zero neg gen

end EightSteps
