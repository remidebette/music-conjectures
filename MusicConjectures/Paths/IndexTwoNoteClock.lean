module

public import MusicConjectures.Paths.IndexTwoRows
public import MusicConjectures.Paths.NoteClockSix
public import MusicConjectures.Paths.AllLayouts

/-!
# A step of index two, and six neighbours on any note clock but for one theorem

* `IndexTwo.isHamiltonDecomposableInto`: in a finite commutative group, the step `s` makes two tours
  alone, `a` and `b` generate the group, and each of `a` and `b` that is not a multiple of `s` makes
  an odd number of tours.
* `IndexTwo.isHamiltonDecomposableInto_natCast`: on a note clock, one step reaches every second note
  and the two others together reach every note. Nothing else is asked.
* **`LayerStages.isHamiltonDecomposableInto_of_not_index_four`**: any three steps on a note clock
  with six different neighbours that together reach every note, unless the notes that one step
  reaches have index `d ≥ 4` and twice each of the two others is not among them.

The first two are cases of a theorem of E. E. Westlund, Discrete Math. 312 (2012) 3228–3235, Main
result p. 3229, which asks nothing of the numbers of tours of `a` and `b`; the proof here is ours
(`IndexTwo.lean`). The case that the third leaves out is E. E. Westlund, Discrete Math. 331 (2014)
117–132, Theorem 3.4 (1) p. 119, for an even number of notes, and M. Dean, J. Combin. Des. 15 (2007)
91–97, for an odd number; they are cited, not proved here. `OddNoteClock.lean` proves the second.
-/

@[expose] public section

namespace IndexTwo

open SimpleGraph ColourSwitch LayerStages

universe u

variable {A : Type u} [AddCommGroup A] {a b s : A}

/-- **A step of index two.** The multiples of `s` are the kernel of `φ`; `a` and `b` generate the
group; each of them that `φ` sends to 1 makes an odd number of tours, and more than one. -/
theorem isHamiltonDecomposableInto [Finite A] {φ : A →+ ZMod 2} (st : Steps a b)
    (hab : AddSubgroup.closure {a, b} = ⊤) (hφ : φ a = 1 ∨ φ b = 1) (φs : φ s = 0)
    (hs : ∀ x, φ x = 0 → x ∈ AddSubgroup.zmultiples s) (hs2 : s + s ≠ 0)
    (h1 : s ≠ a) (h2 : s ≠ b) (h3 : s + a ≠ 0) (h4 : s + b ≠ 0)
    (oa : φ a = 1 → Odd (AddSubgroup.zmultiples a).index)
    (ob : φ b = 1 → Odd (AddSubgroup.zmultiples b).index)
    (o1 : (AddSubgroup.zmultiples a).index ≠ 1) (o2 : (AddSubgroup.zmultiples b).index ≠ 1)
    (h12 : Nat.card A ≠ 12) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, a, b}) 3 := by
  have two : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  refine HasCross.isHamiltonDecomposableInto (φ := φ) ?_ φs hs hs2 h1 h2 h3 h4
  rcases two (φ a) with ha | ha <;> rcases two (φ b) with hb | hb
  · rcases hφ with h | h <;> simp_all
  · exact (hasCross_of_one st.symm (by rwa [Set.pair_comm]) hb ha φs hs (ob hb) o2 h12).symm
  · exact hasCross_of_one st hab ha hb φs hs (oa ha) o1 h12
  · exact hasCross_of_both st hab (oa ha) (ob hb) ha hb s

/-- **A step of index two on a note clock.** Three different steps `s`, `r`, `t` below half of `n`;
`s` alone reaches every second note, `r` and `t` together reach every note. -/
theorem isHamiltonDecomposableInto_natCast {n s r t : ℕ} (hs : 0 < s) (hr : 0 < r) (ht : 0 < t)
    (hs' : 2 * s < n) (hr' : 2 * r < n) (ht' : 2 * t < n) (hsr : s ≠ r) (hst : s ≠ t) (hrt : r ≠ t)
    (h2 : Nat.gcd s n = 2) (h1 : Nat.gcd (Nat.gcd r t) n = 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {(s : ZMod n), (r : ZMod n), (t : ZMod n)}) 3 := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have st : ∀ {p q : ℕ}, 0 < p → 0 < q → 2 * p < n → 2 * q < n → p ≠ q →
      Steps (p : ZMod n) (q : ZMod n) := by
    intro p q h1 h2 h3 h4 h5
    rcases Nat.lt_or_gt_of_ne h5 with h | h
    exacts [steps_natCast h1 h h4, (steps_natCast h2 h h3).symm]
  have ssr := st hs hr hs' hr' hsr
  have sst := st hs ht hs' ht' hst
  have srt := st hr ht hr' ht' hrt
  by_cases one : Nat.gcd r n = 1 ∨ Nat.gcd t n = 1
  · exact isHamiltonDecomposableInto_of_coprime hs hr ht hs' hr' ht' hsr hst hrt (Or.inr one)
  push Not at one
  have hcl := closure_natCast hn h1
  by_cases h12 : n = 12
  · subst h12
    refine WindowTours.layouts_le_thirtySix (by norm_num) (by norm_num)
      ⟨ssr.left, srt.left, srt.right, ssr.ne, sst.ne, srt.ne, ssr.ne_neg, sst.ne_neg, srt.ne_neg⟩ ?_
    exact top_le_iff.1 (hcl ▸ AddSubgroup.closure_mono (Set.subset_insert _ _))
  have dn : 2 ∣ n := h2 ▸ Nat.gcd_dvd_right s n
  have ds : 2 ∣ s := h2 ▸ Nat.gcd_dvd_left s n
  let φ : ZMod n →+ ZMod 2 := (ZMod.castHom dn (ZMod 2)).toAddMonoidHom
  have φc : ∀ x : ℕ, φ (x : ZMod n) = (x : ZMod 2) := fun x => map_natCast (ZMod.castHom dn _) x
  have odd : ∀ x : ℕ, φ (x : ZMod n) = 1 → Odd (AddSubgroup.zmultiples (x : ZMod n)).index := by
    intro x hx
    rw [index_zmultiples_natCast hn]
    rw [φc, ZMod.natCast_eq_one_iff_odd] at hx
    exact hx.of_dvd_nat (Nat.gcd_dvd_left x n)
  have φs : φ (s : ZMod n) = 0 := by rw [φc]; exact (ZMod.natCast_eq_zero_iff s 2).2 ds
  refine isHamiltonDecomposableInto (φ := φ) srt hcl ?_ φs (fun x hx => ?_) ssr.left ssr.ne sst.ne
    ssr.ne_neg sst.ne_neg (odd r) (odd t) ?_ ?_ (by rwa [Nat.card_zmod])
  · -- `r` and `t` are not both even
    by_contra h
    push Not at h
    have ev : ∀ x : ℕ, φ (x : ZMod n) ≠ 1 → 2 ∣ x := fun x hx => by
      rw [φc, Ne, ZMod.natCast_eq_one_iff_odd, Nat.not_odd_iff_even] at hx
      exact hx.two_dvd
    have := Nat.dvd_gcd (Nat.dvd_gcd (ev r h.1) (ev t h.2)) dn
    rw [h1] at this
    omega
  · -- an even note is a multiple of `s`
    obtain ⟨v, rfl⟩ := ZMod.natCast_zmod_surjective x
    rw [φc, ZMod.natCast_eq_zero_iff] at hx
    obtain ⟨m, rfl⟩ := hx
    have bz := Nat.gcd_eq_gcd_ab s n
    rw [h2] at bz
    have e : (2 : ZMod n) = s * (Nat.gcdA s n : ZMod n) := by
      have := congrArg (Int.cast : ℤ → ZMod n) bz
      push_cast at this
      rwa [ZMod.natCast_self, zero_mul, add_zero] at this
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨Nat.gcdA s n * m, ?_⟩
    rw [zsmul_eq_mul]
    push_cast
    rw [e]; ring
  · rw [index_zmultiples_natCast hn]; exact one.1
  · rw [index_zmultiples_natCast hn]; exact one.2

end IndexTwo

namespace LayerStages

open SimpleGraph

/-- **Six neighbours on a note clock, but for one case.** Three steps `a`, `b`, `c` below half of
`n`, all different, that together reach every note. The note graph splits into three Hamilton cycles
if no step makes `d ≥ 4` tours with `d` dividing neither `2 r` nor `2 t`, for `r` and `t` the two
others (`h4`; else see Westlund 2014, Theorem 3.4, and Dean 2007). -/
theorem isHamiltonDecomposableInto_of_not_index_four {n a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (ha' : 2 * a < n) (hb' : 2 * b < n) (hc' : 2 * c < n) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hg : Nat.gcd (Nat.gcd a b) (Nat.gcd c n) = 1)
    (h4 : ∀ s r t, (s, r, t) ∈ [(a, b, c), (b, a, c), (c, a, b)] →
      ¬ (4 ≤ Nat.gcd s n ∧ ¬ Nat.gcd s n ∣ 2 * r ∧ ¬ Nat.gcd s n ∣ 2 * t)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {(a : ZMod n), (b : ZMod n), (c : ZMod n)}) 3 := by
  by_cases h1 : Nat.gcd a n = 2 ∧ Nat.gcd (Nat.gcd b c) n = 1
  · exact IndexTwo.isHamiltonDecomposableInto_natCast ha hb hc ha' hb' hc' hab hac hbc h1.1 h1.2
  by_cases h2 : Nat.gcd b n = 2 ∧ Nat.gcd (Nat.gcd a c) n = 1
  · rw [Set.insert_comm]
    exact IndexTwo.isHamiltonDecomposableInto_natCast hb ha hc hb' ha' hc' hab.symm hbc hac h2.1
      h2.2
  by_cases h3 : Nat.gcd c n = 2 ∧ Nat.gcd (Nat.gcd a b) n = 1
  · rw [Set.pair_comm (b : ZMod n), Set.insert_comm]
    exact IndexTwo.isHamiltonDecomposableInto_natCast hc ha hb hc' ha' hb' hac.symm hbc.symm hab
      h3.1 h3.2
  refine isHamiltonDecomposableInto_of_not_westlund ha hb hc ha' hb' hc' hab hac hbc hg ?_ h4
  intro s r t h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  exacts [h1, h2, h3]

end LayerStages
