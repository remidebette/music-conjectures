module

public import MusicConjectures.Paths.FourWalks

/-!
# Four walks lifted from a quotient

A finite commutative group, four steps, and four closed walks on a quotient that each meet every
element once and share out the edges. Repeated, the moves of each walk make a walk in the group. It
comes back after it has met all elements, if the moves of one round add up to an element whose
multiples are all that the quotient sends to 0.

* `place`: the sum of the first moves.
* **`Walks.lift`**: the four walks of the quotient give four walks in the group, so four Hamilton
  cycles (`Walks.isHamiltonDecomposableInto`). In the quotient, steps may coincide or be their own
  opposites; a step may be any element there.

Example: on the note clock of 12 notes the steps 1, 2, 3 and 5 are, on 4 notes, 1, 2, 3 and 1.

Tours lifted from a quotient are used by C. Fan, D. R. Lick and J. Liu, "Pseudo-cartesian product
and Hamiltonian decompositions of Cayley graphs on abelian groups", *Discrete Math.* 158 (1996)
49-62, Section 3, pp. 55-61, and by J. Liu, "Hamiltonian decompositions of Cayley graphs on Abelian
groups", *Discrete Math.* 131 (1994) 163-171. There a step is 0 in the quotient; here all four
tours are lifted together, and the kernel can check the walks on the quotient.
-/

@[expose] public section

namespace FourWalks

universe v

variable {A : Type v} [AddCommGroup A] {u : Fin 4 → A} {N : ℕ}

/-- The sum of the first `n` moves. -/
def place (u : Fin 4 → A) (μ : ℕ → ℕ) (n : ℕ) : A := ∑ i ∈ Finset.range n, move u (μ i)

variable {B : Type*} [AddCommGroup B]

theorem map_move (φ : A →+ B) (d : ℕ) : φ (move u d) = move (fun r => φ (u r)) d := by
  unfold move; split_ifs <;> simp

/-- **Lifting.** `φ` goes from the group onto a quotient, and four walks there meet each element
once and use each edge once, where steps may coincide or be their own opposites. If the moves of
each walk add up, in the group, to an element whose multiples are all that `φ` sends to 0, then the
same moves, repeated, are four such walks in the group. -/
theorem Walks.lift [Finite A] {φ : A →+ B} {m : ℕ} {μ : Fin 4 → ℕ → ℕ} {Q : Fin 4 → ℕ → B}
    (w : Walks (fun r => φ (u r)) m μ Q) (card : Nat.card A = N)
    (order : ∀ c, addOrderOf (place u (μ c) m) * m = N)
    (gen : ∀ c x, φ x = 0 → x ∈ AddSubgroup.zmultiples (place u (μ c) m)) :
    Walks u N (fun c i => μ c (i % m)) fun c => place u fun i => μ c (i % m) := by
  classical
  have N0 : 0 < N := card ▸ Nat.card_pos
  have m0 : 0 < m := Nat.pos_of_ne_zero fun h => by have := order 0; rw [h] at this; omega
  have succ : ∀ (ν : ℕ → ℕ) i, place u ν (i + 1) = place u ν i + move u (ν i) :=
    fun ν i => Finset.sum_range_succ _ _
  set D := fun c => place u (μ c) m
  set P := fun c => place u fun i => μ c (i % m)
  have low : ∀ c, ∀ i ≤ m, P c i = place u (μ c) i := fun c i hi =>
    Finset.sum_congr rfl fun j hj => by
      beta_reduce; rw [Nat.mod_eq_of_lt ((Finset.mem_range.1 hj).trans_le hi)]
  have turn : ∀ c i, P c (i + m) = P c i + D c := fun c i => by
    induction i with
    | zero => rw [zero_add, low c m le_rfl]; simp [P, place, D]
    | succ i ih =>
      rw [show i + 1 + m = i + m + 1 by omega]
      simp only [P] at ih ⊢
      rw [succ, ih, succ, Nat.add_mod_right, add_right_comm]
  have turns : ∀ c i q, P c (i + q * m) = P c i + q • D c := fun c i q => by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← add_assoc, turn, ih, succ_nsmul, add_assoc]
  have down : ∀ c, ∀ i ≤ m, φ (P c i) = Q c i := fun c i => by
    induction i with
    | zero => intro _; rw [w.zero]; simp [P, place]
    | succ i ih =>
      intro hi
      rw [w.next, ← ih (by omega), ← map_move, ← map_add]
      simp only [P]
      rw [succ, Nat.mod_eq_of_lt (by omega)]
  -- an element over a place of the walk is met, some turns later
  have up : ∀ c i x, i ≤ m → φ x = Q c i → ∃ q, q * m + m ≤ N ∧ P c (i + q * m) = x := by
    intro c i x hi h
    have h1 : φ (x - P c i) = 0 := by rw [map_sub, down c i hi, h, sub_self]
    obtain ⟨q, hq, e⟩ := Finset.mem_image.1 (mem_zmultiples_iff_mem_range_addOrderOf.1 (gen c _ h1))
    have hq := Nat.mul_le_mul_right m (Nat.succ_le_of_lt (Finset.mem_range.1 hq))
    rw [order, Nat.succ_mul] at hq
    exact ⟨q, hq, by rw [turns, e, add_sub_cancel]⟩
  refine ⟨fun c i => w.lt _ _, fun c => rfl, fun c i => succ _ _, fun c => ?_,
    fun c x => ?_, fun r x => ?_⟩
  · have := turns c 0 (addOrderOf (D c))
    rw [zero_add, order, addOrderOf_nsmul_eq_zero, add_zero] at this
    exact this.trans (by simp [P, place])
  · obtain ⟨i, hi, h⟩ := w.meet c (φ x)
    obtain ⟨q, h1, h2⟩ := up c i x hi.le h.symm
    exact ⟨i + q * m, by omega, h2⟩
  · obtain ⟨c, i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := w.cover r (φ x)
    · obtain ⟨q, h3, h4⟩ := up c i x hi.le h2.symm
      refine ⟨c, i + q * m, by omega, Or.inl ⟨?_, h4⟩⟩
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi, h1]
    · obtain ⟨q, h3, h4⟩ := up c (i + 1) x hi h2.symm
      refine ⟨c, i + q * m, by omega, Or.inr ⟨?_, ?_⟩⟩
      · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi, h1]
      · rw [show i + q * m + 1 = i + 1 + q * m by omega]; exact h4
end FourWalks
