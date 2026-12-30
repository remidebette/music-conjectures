module

public import MusicConjectures.Paths.Layouts1
public import MusicConjectures.Paths.Layouts2
public import MusicConjectures.Paths.Layouts3
public import MusicConjectures.Paths.Layouts4
public import MusicConjectures.Paths.Layouts5
public import MusicConjectures.Paths.Layouts6

/-!
# Every layout with six neighbours on up to 36 notes

**`layouts_le_thirtySix`**: on `N ≤ 36` notes, take any three steps `a`, `b`, `c` whose six
neighbours `±a`, `±b`, `±c` are different and that together reach every note. The note graph splits
into three closed tours that each play every note once (a Hamilton decomposition). `layouts_12` and
`layouts_24` are the cases of the 12-tone and the 24-tone keyboard.

When one step goes all round this is M. Dean's theorem (Graphs Combin. 22 (2006) 331–340, Main
Theorem p. 331; `DeanSix.lean`). For the others the kernel checks explicit tours, one layout for
each class under multiplication by a unit (`Layouts1.lean` to `Layouts6.lean`, generated).

D. Bryant and M. Dean, J. Combin. Theory Ser. B 114 (2015) 237–246, p. 2, report a computation for
graphs of up to 31 vertices. The preprint of Q. Peng and P. Wu (December 2026) claims every case
with six neighbours; it is not refereed and we know of no confirmation. Nothing here uses it.
-/

@[expose] public section

namespace WindowTours

/-- **Every connected layout with six neighbours on at most 36 notes** splits into three Hamilton
cycles. -/
theorem layouts_le_thirtySix {N : ℕ} (h0 : 0 < N) (hN : N ≤ 36) {a b c : ZMod N}
    (h : SixSteps a b c) (hg : AddSubgroup.closure {a, b, c} = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (SimpleGraph.circulantGraph {a, b, c}) 3 := by
  have : NeZero N := ⟨h0.ne'⟩
  -- six different neighbours and the note itself
  have h7 : 7 ≤ N := by
    obtain ⟨x, x0, x2, hx⟩ := small h.a2
    by_contra h'
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    clear hg hx
    interval_cases N <;> revert a b c <;> decide
  interval_cases N
  · exact layouts_7 h hg
  · exact layouts_8 h hg
  · exact layouts_9 h hg
  · exact layouts_10 h hg
  · exact layouts_11 h hg
  · exact layouts_12 h hg
  · exact layouts_13 h hg
  · exact layouts_14 h hg
  · exact layouts_15 h hg
  · exact layouts_16 h hg
  · exact layouts_17 h hg
  · exact layouts_18 h hg
  · exact layouts_19 h hg
  · exact layouts_20 h hg
  · exact layouts_21 h hg
  · exact layouts_22 h hg
  · exact layouts_23 h hg
  · exact layouts_24 h hg
  · exact layouts_25 h hg
  · exact layouts_26 h hg
  · exact layouts_27 h hg
  · exact layouts_28 h hg
  · exact layouts_29 h hg
  · exact layouts_30 h hg
  · exact layouts_31 h hg
  · exact layouts_32 h hg
  · exact layouts_33 h hg
  · exact layouts_34 h hg
  · exact layouts_35 h hg
  · exact layouts_36 h hg

end WindowTours
