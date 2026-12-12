import MusicConjectures.RohrmeierParse
import MusicConjectures.GrammarCNF

/-!
# Deciding Rohrmeier's languages

The complete recogniser of `GrammarCNF.lean` (Chomsky normal form and the CYK table) applied to
Rohrmeier's 2020 grammar of jazz harmony and to his 2011 grammar, on any finite note clock: it says
of any chord sequence whether the grammar derives it in a key, and is proved right both ways
(`recognise2020_iff`, `recognise2011_iff`). Both grammars have no empty right side, and
`syms2020`, `syms2011` list all their symbols.

`scripts/RohrmeierParseDemo.lean` runs it on the chords of his figures, all accepted, and on
sequences that are not in the language.
-/

namespace RohrmeierParse

open GrammarTree ProgressionClock

variable {n : ℕ} [NeZero n]

theorem mem_allKeys (k : RohrmeierGrammar.Key n) : k ∈ allKeys n := by
  obtain ⟨t, m⟩ := k
  simp only [allKeys, List.mem_flatMap, List.mem_range]
  simp
  exact ⟨t.val, ZMod.val_lt t, by cases m <;> simp [ZMod.natCast_zmod_val]⟩

theorem mem_range_cast (r : ZMod n) : ∃ i < n, (i : ZMod n) = r :=
  ⟨r.val, ZMod.val_lt r, ZMod.natCast_zmod_val r⟩

theorem mem_syms2020 (X : RohrmeierGrammar.Sym n) : X ∈ syms2020 n := by
  cases X with
  | deg d k => simp [syms2020, mem_allKeys]
  | chrom r κ =>
    obtain ⟨i, hi, rfl⟩ := mem_range_cast r
    simp [syms2020]
    exact ⟨⟨i, hi, rfl⟩, by cases κ <;> simp [allKinds]⟩

theorem mem_syms2011 (X : Rohrmeier2011.Sym n) : X ∈ syms2011 n := by
  cases X with
  | piece k => simp [syms2011, mem_allKeys]
  | phrase k => simp [syms2011, mem_allKeys]
  | region R k => cases R <;> simp [syms2011, allRegions, mem_allKeys]
  | fn f k => cases f <;> simp [syms2011, allFns, mem_allKeys]
  | deg d k => simp [syms2011, mem_allKeys]
  | rep c =>
    obtain ⟨r, q⟩ := c
    obtain ⟨i, hi, rfl⟩ := mem_range_cast r
    simp [syms2011]
    first
      | exact ⟨⟨i, hi, rfl⟩, by cases q <;> simp [RohrmeierGrammar.allQualities]⟩
      | exact ⟨i, hi, by cases q <;> simp [RohrmeierGrammar.allQualities]⟩

variable (g : ZMod n)

omit [NeZero n] in
theorem nil_notMem_rhs2020 (X : RohrmeierGrammar.Sym n) : [] ∉ RohrmeierGrammar.rhs g X := by
  simp [RohrmeierGrammar.rhs]

omit [NeZero n] in
theorem nil_notMem_rhs2011 (X : Rohrmeier2011.Sym n) : [] ∉ Rohrmeier2011.rhs g X := by
  cases X with
  | fn f k => cases f <;> simp [Rohrmeier2011.rhs]
  | region R k => cases R <;> simp [Rohrmeier2011.rhs]
  | _ => simp [Rohrmeier2011.rhs]

/-- **Rohrmeier's 2020 language is decided**: the recogniser accepts a chord sequence exactly when
his grammar derives it in the key `k`. -/
theorem recognise2020_iff (k : RohrmeierGrammar.Key n) (w : List (Chord n)) :
    recognise (RohrmeierGrammar.rhs g) (syms2020 n) (.deg 0 k) w = true ↔
      w ∈ (RohrmeierGrammar.grammar g k).language :=
  recognise_iff mem_syms2020 (nil_notMem_rhs2020 g) _ w

/-- **Rohrmeier's 2011 language is decided**: the recogniser accepts a chord sequence exactly when
his 2011 grammar derives it as a piece in the key `k`. -/
theorem recognise2011_iff (k : RohrmeierGrammar.Key n) (w : List (Chord n)) :
    recognise (Rohrmeier2011.rhs g) (syms2011 n) (.piece k) w = true ↔
      w ∈ (Rohrmeier2011.grammar g k).language :=
  recognise_iff mem_syms2011 (nil_notMem_rhs2011 g) _ w

end RohrmeierParse
