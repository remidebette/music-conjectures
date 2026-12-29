module

public import Mathlib.Data.ZMod.Units
public import MusicConjectures.Paths.BackbiteOre
public import MusicConjectures.Paths.BackbiteTree

/-!
# Two steps on a ring of `n` notes: from certificates to the theorem

The notes of `ZMod n`, joined by the steps `p` and `q`, are a `Backbite.Tree.Line` (`line`).
`BackbiteTree` then turns a certificate read modulo `n` (`low_mod`), or one read on the integers
when `n` is large (`low_int`), into `Low`: from a row that begins with a given step, backbites
lead to one with fewer joints. When both first steps are settled and `p = 1`, whose steps make one
ring, backbites link all rows (`backbiteLinked_one`).

The question is A. Kazazi's, *Connectivity of the reconfiguration graph of Hamiltonian paths*,
arXiv:2610.05068, p. 1; the proof is ours.
-/

@[expose] public section

namespace Backbite

open List SimpleGraph

/-- If backbites always lead from a row with joints to one with fewer, they link all rows. -/
theorem IsLoop.backbiteLinked_of_lower {V : Type*} {G D : SimpleGraph V} (hD : IsLoop D)
    (hDG : D ≤ G) (h : ∀ l, IsHamPath G l → Tree.Lower G D l) : BackbiteLinked G := by
  have key : ∀ l, IsHamPath G l → ∃ l', Linked G l l' ∧ IsHamPath D l' := by
    intro l hl
    induction hn : joints D l using Nat.strong_induction_on generalizing l with
    | _ n ih =>
      subst hn
      rcases Nat.eq_zero_or_pos (joints D l) with h0 | h0
      · exact ⟨l, .refl, hl.1, hl.2.1, joints_eq_zero.mp h0⟩
      obtain ⟨l', h1, h2⟩ := h l hl h0
      obtain ⟨m, h3, h4⟩ := ih _ h2 l' (h1.isHamPath hl) rfl
      exact ⟨m, h1.trans h3, h4⟩
  intro l m hl hm
  obtain ⟨l', h1, h2⟩ := key l hl
  obtain ⟨m', h3, h4⟩ := key m hm
  exact (h1.trans (hD.linked_of_isHamPath hDG h2 h4)).trans (h3.symm hm)

namespace Tree

variable {n p q : ℕ}

/-- The notes of `ZMod n`, joined by the steps `p` and `q`. -/
abbrev steps (n p q : ℕ) : SimpleGraph (ZMod n) := circulantGraph {(p : ZMod n), (q : ZMod n)}

/-- The notes of `ZMod n`, joined by the step `p`. -/
abbrev rails (n p : ℕ) : SimpleGraph (ZMod n) := circulantGraph {(p : ZMod n)}

theorem cast_ne_zero {k : ℕ} (h0 : 0 < k) (hn : k < n) : (k : ZMod n) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd h0 h) (by omega)

theorem adj_rails (hp : 0 < p) (hn : p < n) {v w : ZMod n} :
    (rails n p).Adj v w ↔ w = v + p ∨ w = v - p := by
  have h := cast_ne_zero hp hn
  simp only [circulantGraph, fromRel_adj, Set.mem_singleton_iff]
  rw [sub_eq_iff_eq_add', sub_eq_iff_eq_add', eq_comm (a := v), ← eq_sub_iff_add_eq]
  constructor
  · tauto
  · rintro (rfl | rfl) <;> simp [h, eq_sub_iff_add_eq]

theorem adj_steps (hp : 0 < p) (hpn : p < n) (hq : 0 < q) (hqn : q < n) {v w : ZMod n} :
    (steps n p q).Adj v w ↔ w = v + p ∨ w = v - p ∨ w = v + q ∨ w = v - q := by
  have h : (steps n p q).Adj v w ↔ (rails n p).Adj v w ∨ (rails n q).Adj v w := by
    simp only [circulantGraph, fromRel_adj, Set.mem_singleton_iff, Set.mem_insert_iff]
    tauto
  rw [h, adj_rails hp hpn, adj_rails hq hqn, or_assoc]

/-- The notes seen from `s`. -/
theorem line (hp : 0 < p) (hpn : p < n) (hq : 0 < q) (hqn : q < n) (s : ZMod n) :
    Line n p q (steps n p q) (rails n p) fun a => s + a := by
  refine ⟨fun {a w} => ?_, fun {a w} => ?_, fun {a b} => ?_, s, Or.inl fun _ => rfl⟩
  · rw [adj_steps hp hpn hq hqn]; push_cast; ring_nf
  · rw [adj_rails hp hpn]; push_cast; ring_nf
  · rw [add_right_inj, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- From every row that begins with a step of `k`, backbites lead to one with fewer joints, if it
has any. -/
def Low (n p q k : ℕ) : Prop :=
  ∀ f l, Line n p q (steps n p q) (rails n p) f → IsHamPath (steps n p q) l → Starts k f l →
    Lower (steps n p q) (rails n p) l

/-- The numbers of a certificate read modulo `n`: `e` brings its first note to `0`. -/
def Par.mod (n e p q k o : ℕ) (known : Bool) (m₁ m₂ : ℕ) : Par :=
  ⟨n, e, 0, n - 1, 0, p, q, k, o, known, m₁, m₂, 0⟩

/-- A certificate that passes modulo `n`. -/
theorem low_mod {e k o m₁ m₂ : ℕ} {known : Bool} {ops : List ℕ}
    (hrun : run (.mod n e p q k o known m₁ m₂) ops [root (.mod n e p q k o known m₁ m₂)] = true)
    (hn : p < n ∧ q < n ∧ k < n ∧ o < n ∧ m₁ < n ∧ m₂ < n) (hS : known = true → Low n p q o) :
    Low n p q k := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hn
  intro f l h hl hs
  refine of_run (P := .mod n e p q k o known m₁ m₂) (R := n)
    ⟨h1.le, h2.le, h3.le, h4.le, h5.le, h6.le, Nat.le_refl _, Nat.zero_le _⟩ goal_lower
    (fun f h => h.window_mod rfl rfl (Nat.sub_add_cancel (Nat.one_le_of_lt h1)) le_rfl)
    ⟨Nat.zero_le _, Nat.le_sub_one_of_lt (Nat.mod_lt _ (Nat.zero_lt_of_lt h1))⟩ hS
    (fun _ => ⟨nofun, nofun⟩) hrun h hl hs

/-- A certificate that passes on the integers, and `n` large. -/
theorem low_int {P : Par} {R : ℕ} {ops : List ℕ} (hrun : run P ops [root P] = true)
    (hR : Small P R) (hk : In P (up P P.k P.c)) (hM : P.hi + R < P.M) (hn : P.hi - P.lo + R < n)
    (ht : P.tb = 0) (hS : P.known = true → Low n P.p P.q P.o) : Low n P.p P.q P.k :=
  fun _ _ h hl hs => of_run hR goal_lower (fun _ h => h.window_int hM hn) hk hS
    (fun _ => ⟨fun h => by omega, fun h => by omega⟩) hrun h hl hs

/-- The steps of 1 make one ring. -/
theorem isLoop_rails_one (hn : 3 ≤ n) : IsLoop (rails n 1) := by
  have : NeZero n := ⟨by omega⟩
  have adj {v w : ZMod n} := adj_rails (n := n) (v := v) (w := w) one_pos (by omega)
  refine ⟨connected_iff_exists_forall_reachable _ |>.mpr ⟨0, fun v => ?_⟩, fun v => ?_⟩
  · rw [← ZMod.natCast_zmod_val v]
    induction v.val with
    | zero => simp
    | succ k ih => exact ih.trans (adj.mpr (Or.inl (by push_cast; rfl))).reachable
  · refine Set.ncard_eq_two.mpr ⟨v + (1 : ℕ), v - (1 : ℕ), fun h => ?_, by ext w; exact adj⟩
    have h2 : ((2 : ℕ) : ZMod n) = 0 := by push_cast at h ⊢; linear_combination h
    exact cast_ne_zero two_pos (by omega) h2

/-- **Steps 1 and `q`**: when the rows that begin with either step are settled, backbites link all
rows. -/
theorem backbiteLinked_one (hn : 3 ≤ n) (hq : 0 < q) (hqn : q < n) (h1 : Low n 1 q 1)
    (h2 : Low n 1 q q) : BackbiteLinked (steps n 1 q) := by
  have adj {v w : ZMod n} := adj_steps (v := v) (w := w) one_pos (by omega : 1 < n) hq hqn
  refine (isLoop_rails_one hn).backbiteLinked_of_lower (fun v w h => ?_) fun l hl => ?_
  · exact adj.mpr (((adj_rails one_pos (by omega)).mp h).elim Or.inl fun h => Or.inr (Or.inl h))
  rcases l with _ | ⟨s, _ | ⟨t, l⟩⟩
  · intro h; simp [joints] at h
  · intro h; simp [joints] at h
  have h := line one_pos (by omega : 1 < n) hq hqn s
  have h' := h.down 0
  rcases adj.mp (isChain_cons_cons.mp hl.2.2).1 with e | e | e | e
  · exact h1 _ _ h hl ⟨l, by simp [e]⟩
  · exact h1 _ _ h' hl ⟨l, by simp [e, sub_eq_add_neg]⟩
  · exact h2 _ _ h hl ⟨l, by simp [e]⟩
  · exact h2 _ _ h' hl ⟨l, by simp [e, sub_eq_add_neg]⟩

/-- **Multiplying the steps** by a unit of `ZMod n` changes nothing. -/
theorem backbiteLinked_mul {a b : ZMod n}
    (h : BackbiteLinked (circulantGraph ({a, b} : Set (ZMod n)))) (u : (ZMod n)ˣ) :
    BackbiteLinked (circulantGraph ({u.val * a, u.val * b} : Set (ZMod n))) := by
  refine h.iso ⟨Units.mulLeft u, fun {v w} => ?_⟩
  have e (v w k : ZMod n) : u * v - u * w = u * k ↔ v - w = k := by
    rw [← mul_sub, Units.mul_right_inj]
  simp only [circulantGraph, fromRel_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
    Units.mulLeft_apply, ne_eq, Units.mul_right_inj, e]

/-- No notes at all, or the integers: there is no row. -/
theorem backbiteLinked_zero : BackbiteLinked (steps 0 p q) := fun l _ hl =>
  absurd (l.finite_toSet.subset fun v _ => hl.2.1 v) (Set.infinite_univ (α := ℤ))

end Tree

end Backbite
