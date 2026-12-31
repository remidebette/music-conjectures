module

public import MusicConjectures.Paths.LiftedWalks

/-!
# Eight neighbours: four steps that are a doubled cube modulo twice one of them

A finite commutative group `A` and four steps `u 0`, ..., `u 3` that generate it. Twice each step is
a multiple of `2 (u 0)`, and the multiples of `2 (u 0)` have 16 classes. Modulo these multiples each
step is its own opposite, and the classes are the 16 corners of a cube of dimension 4, where a step
and its opposite are two edges between the same corners.

The cube of dimension 4 splits into two Hamilton cycles. Each is walked twice: where one walk takes
a step, the other takes its opposite. So the four walks share out the edges, and the moves of the
two walks on one cycle add up to opposite elements. The signs are chosen so that the sums are
`2 (u 0)` and `-(2 (u 0))`, and the four walks lift to four Hamilton cycles of the group
(`FourWalks.Walks.lift`).

* `cubeMoves`: the moves of the four walks, the step `r` as `r` and its opposite as `r + 4`.
* **`isHamiltonDecomposableInto_of_doubled_cube`**: the statement.

Examples: the product of a note clock of 4 notes, or of 10, and three of 2 notes, with any four
steps that generate it and are not their own opposites. On 34 notes in place of 4 or 10 the same
holds; on 30 notes it asks that some step is on the note clock neither a multiple of 3 nor of 5.
One pattern serves all these groups.

Tours lifted from a quotient are used by C. Fan, D. R. Lick and J. Liu, "Pseudo-cartesian product
and Hamiltonian decompositions of Cayley graphs on abelian groups", *Discrete Math.* 158 (1996)
49-62, Section 3, pp. 55-61.
-/

@[expose] public section

namespace FourWalks

open SimpleGraph PaperLib.SimpleGraph

/-- The moves of the four walks on the cube: the step `r` is `r`, its opposite is `r + 4`. The first
two walk one Hamilton cycle of the cube with opposite signs, the last two walk the other one. -/
def cubeMoves : Fin 4 → List ℕ :=
  ![[4, 5, 4, 6, 0, 5, 0, 7, 0, 6, 1, 2, 0, 2, 1, 3],
    [0, 1, 0, 2, 4, 1, 4, 3, 4, 2, 5, 6, 4, 6, 5, 7],
    [5, 7, 0, 7, 6, 7, 5, 3, 6, 3, 0, 2, 1, 3, 1, 2],
    [1, 3, 4, 3, 2, 3, 1, 7, 2, 7, 4, 6, 5, 7, 5, 6]]

/-- The move number `i` of the walk `c`. -/
def cubeMove (c : Fin 4) (i : ℕ) : ℕ := (cubeMoves c).getD i 0

/-- The corner where the walk `c` is after `i` moves, as a number whose binary digit `r` is the
coordinate `r`. -/
def cubePos (c : Fin 4) (i : ℕ) : ℕ :=
  ((cubeMoves c).take i).foldl (fun t m => t ^^^ 2 ^ (m % 4)) 0

theorem cubeMove_lt (c : Fin 4) (i : ℕ) : cubeMove c i < 8 := by
  have h : ∀ c : Fin 4, ∀ x ∈ cubeMoves c, x < 8 := by decide
  unfold cubeMove
  rw [List.getD_eq_getElem?_getD]
  rcases h' : (cubeMoves c)[i]? with _ | x
  · simp
  · exact h c x (List.mem_of_getElem? h')

theorem cubePos_succ : ∀ c : Fin 4, ∀ i < 16,
    cubePos c (i + 1) = cubePos c i ^^^ 2 ^ (cubeMove c i % 4) := by decide

theorem cubePos_back : ∀ c : Fin 4, cubePos c 16 = 0 := by decide

theorem cubePos_meet : ∀ c : Fin 4, ∀ t < 16, ∃ i < 16, cubePos c i = t := by decide

theorem cubePos_cover : ∀ r : Fin 4, ∀ t < 16, ∃ c : Fin 4, ∃ i < 16,
    cubeMove c i = r ∧ cubePos c i = t ∨ cubeMove c i = r + 4 ∧ cubePos c (i + 1) = t := by
  decide

variable {B : Type*} [AddCommGroup B]

/-- The corner `t` of the cube, in a group where the four steps `e` are their own opposites. -/
def corner (e : Fin 4 → B) (t : ℕ) : B := ∑ j : Fin 4, if t.testBit j then e j else 0

theorem corner_xor {e : Fin 4 → B} (h2 : ∀ r, e r + e r = 0) (t t' : ℕ) :
    corner e (t ^^^ t') = corner e t + corner e t' := by
  simp only [corner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.testBit_xor]
  cases t.testBit j <;> cases t'.testBit j <;> simp [h2]

theorem corner_zero (e : Fin 4 → B) : corner e 0 = 0 := by simp [corner]

theorem corner_pow (e : Fin 4 → B) (m : ℕ) : corner e (2 ^ (m % 4)) = e (Fin.ofNat 4 m) := by
  have h : ∀ j : Fin 4, (m % 4 = (j : ℕ)) = (Fin.ofNat 4 m = j) := fun j => by
    rw [Fin.ext_iff]; rfl
  simp only [corner, Nat.testBit_two_pow, decide_eq_true_eq, h]
  simp

theorem corner_mod (e : Fin 4 → B) (t : ℕ) : corner e (t % 16) = corner e t := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.testBit_mod_two_pow]
  simp

variable {A : Type*} [AddCommGroup A]

/-- **A doubled cube.** Four steps `u 0`, ..., `u 3` generate a finite commutative group. Twice each
step is a multiple of `2 (u 0)`, whose multiples have 16 classes. The graph of the four steps splits
into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_doubled_cube [Finite A] {u : Fin 4 → A}
    (gen : AddSubgroup.closure (Set.range u) = ⊤)
    (two : ∀ r, u r + u r ∈ AddSubgroup.zmultiples (u 0 + u 0))
    (card : Nat.card A = 16 * addOrderOf (u 0 + u 0)) (inj : Function.Injective u)
    (opp : ∀ i j, u i + u j ≠ 0) :
    IsHamiltonDecomposableInto (circulantGraph (Set.range u)) 4 := by
  set K := AddSubgroup.zmultiples (u 0 + u 0) with hK
  set φ := QuotientAddGroup.mk' K with hφ
  set e : Fin 4 → A ⧸ K := fun r => φ (u r) with he
  have h2 : ∀ r, e r + e r = 0 := fun r => by
    rw [he, ← map_add]; exact (QuotientAddGroup.eq_zero_iff _).2 (two r)
  have mv : ∀ m, move e m = e (Fin.ofNat 4 m) := fun m => by
    unfold move
    split_ifs
    · rfl
    · exact neg_eq_of_add_eq_zero_left (h2 _)
  have succ : ∀ (B' : Type _) [AddCommGroup B'] (v : Fin 4 → B') (ν : ℕ → ℕ) i,
      place v ν (i + 1) = place v ν i + move v (ν i) :=
    fun _ _ v ν i => Finset.sum_range_succ _ _
  have pl : ∀ c, ∀ i ≤ 16, place e (cubeMove c) i = corner e (cubePos c i) := by
    intro c i
    induction i with
    | zero => intro _; rw [show cubePos c 0 = 0 from rfl, corner_zero]; simp [place]
    | succ i ih =>
      intro hi
      rw [succ, ih (by omega), mv, cubePos_succ c i (by omega), corner_xor h2, corner_pow]
  have all : ∀ x : A ⧸ K, ∃ t < 16, x = corner e t := by
    intro x
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective K x
    have ha : a ∈ AddSubgroup.closure (Set.range u) := by rw [gen]; trivial
    suffices h : ∃ t, φ a = corner e t by
      obtain ⟨t, ht⟩ := h
      exact ⟨t % 16, Nat.mod_lt _ (by norm_num), by rw [corner_mod]; exact ht⟩
    induction ha using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨r, rfl⟩ := hx
      refine ⟨2 ^ ((r : ℕ) % 4), ?_⟩
      rw [corner_pow]
      congr 2
      exact Fin.ext (by have := r.2; simp only [Fin.ofNat]; omega)
    | zero => exact ⟨0, by rw [map_zero, corner_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨t, ht⟩ := hx
      obtain ⟨t', ht'⟩ := hy
      exact ⟨t ^^^ t', by rw [map_add, ht, ht', corner_xor h2]⟩
    | neg x _ hx =>
      obtain ⟨t, ht⟩ := hx
      refine ⟨t, ?_⟩
      rw [map_neg, ht]
      refine neg_eq_of_add_eq_zero_left ?_
      rw [← corner_xor h2, Nat.xor_self, corner_zero]
  have w : Walks (fun r => φ (u r)) 16 cubeMove fun c => place e (cubeMove c) :=
    { lt := cubeMove_lt
      zero := fun c => by simp [place]
      next := fun c i => succ _ _ _ _
      back := fun c => by rw [pl c 16 le_rfl, cubePos_back, corner_zero]
      meet := fun c x => by
        obtain ⟨t, ht, rfl⟩ := all x
        obtain ⟨i, hi, h⟩ := cubePos_meet c t ht
        exact ⟨i, hi, by rw [pl c i hi.le, h]⟩
      cover := fun r x => by
        obtain ⟨t, ht, rfl⟩ := all x
        obtain ⟨c, i, hi, ⟨h1, h⟩ | ⟨h1, h⟩⟩ := cubePos_cover r t ht
        · exact ⟨c, i, hi, Or.inl ⟨h1, by rw [pl c i hi.le, h]⟩⟩
        · exact ⟨c, i, hi, Or.inr ⟨h1, by rw [pl c (i + 1) hi, h]⟩⟩ }
  have D : ∀ c, place u (cubeMove c) 16 = u 0 + u 0 ∨ place u (cubeMove c) 16 = -(u 0 + u 0) := by
    intro c
    fin_cases c
    · left
      simp [place, Finset.sum_range_succ, cubeMove, cubeMoves, move, Fin.ofNat]
      abel
    · right
      simp [place, Finset.sum_range_succ, cubeMove, cubeMoves, move, Fin.ofNat]
      abel
    · left
      simp [place, Finset.sum_range_succ, cubeMove, cubeMoves, move, Fin.ofNat]
      abel
    · right
      simp [place, Finset.sum_range_succ, cubeMove, cubeMoves, move, Fin.ofNat]
      abel
  have o0 := addOrderOf_pos (u 0 + u 0)
  have order : ∀ c, addOrderOf (place u (cubeMove c) 16) * 16 = Nat.card A := fun c => by
    rcases D c with h | h <;> rw [h, card, mul_comm]
    rw [addOrderOf_neg]
  have gen' : ∀ c x, φ x = 0 → x ∈ AddSubgroup.zmultiples (place u (cubeMove c) 16) :=
    fun c x h => by
      have hx : x ∈ K := (QuotientAddGroup.eq_zero_iff x).1 h
      rcases D c with h | h <;> rw [h]
      · exact hx
      · rw [AddSubgroup.zmultiples_neg]; exact hx
  exact (w.lift rfl order gen').isHamiltonDecomposableInto rfl (by omega) inj opp

end FourWalks
