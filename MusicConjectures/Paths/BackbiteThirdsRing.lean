module

public import MusicConjectures.Paths.BackbiteRing

/-!
# Steps 3 and 4 on a given number of notes

The rules of `BackbiteRing` for the steps 3 (the rails) and 4. The books are in
`BackbiteThirdsRing5To14` and the files after it.

The question is A. Kazazi's, *Connectivity of the reconfiguration graph of Hamiltonian paths*,
arXiv:2610.05068, p. 1; the proof is ours.
-/

@[expose] public section

namespace Backbite.Thirds

open SimpleGraph Backbite.Tree Backbite.Share

export Backbite.Ring (seenMod turnTo turnTo_line note_turnTo)

/-- The notes of a ring of `n`, the steps counted modulo `n`. -/
abbrev ringPar (n : ℕ) : Par := Ring.ringPar n 3 4

/-- Consecutive cases of the book for `n` notes pass, from the case `a` on. -/
noncomputable abbrev ringPasses (n : ℕ) (B : Lean.RArray ℕ) : List (List ℕ) → ℕ → Bool :=
  Ring.ringPasses n 3 4 B

variable {V : Type*} {G D : SimpleGraph V} [_root_.Ring V] {n : ℕ} {f : ℤ → V}

theorem ringWindow (hn : 5 ≤ n) (h : Line n 3 4 G D f) : Window (ringPar n) 4 f :=
  Line.window_mod (P := ringPar n) h rfl rfl (by change n - 1 + 1 = n; omega) (by omega)

theorem ringSmall : Small (ringPar n) 4 :=
  ⟨Nat.le_succ 3, Nat.le_refl 4, Nat.le_succ 3, Nat.le_refl 4, Nat.le_succ 3, Nat.le_succ 3,
    Nat.le_refl 0, Nat.zero_le _⟩

/-- **Steps 3 and 4 on `n` notes**: when a book passes, backbites link all rows. -/
theorem backbiteLinked_ring {B : Lean.RArray ℕ} {N i₃ i₄ t x ms : ℕ} (hn : 5 ≤ n)
    (ht : Nat.Coprime t n)
    (hB : ∀ i < N, ∃ ops, passes (ringPar n) (Ring.ringKit n 3 4 B) B i ops = true)
    (hc : Ring.RingCheck n 3 4 B N i₃ i₄ t x ms) : BackbiteLinked (Tree.steps n 3 4) :=
  Ring.backbiteLinked_ring (by omega) (by omega) (by omega) (by omega) ht hB hc

end Backbite.Thirds
