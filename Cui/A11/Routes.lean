module

public import Cui.A11.AutoFactors
public import Cui.A11.BinaryProjection
public import Cui.A11.Population
public import Cui.A11.Statement

/-!
Two construction problems suffice for the entire A11 statement.
Neither is asserted here. In particular no estimate about the size of a
legal cell, no common label set and no divisibility are inputs.
-/

@[expose] public section

namespace A11.Routes
open TriplePriority Finset Matrix Family
variable {N p q b a m i j : ℕ} [NeZero N]
  {A B U V : Finset (ZMod N)} {x y : ZMod N}

/-- Index sets use the original points. -/
def piece (A U : Finset (ZMod N)) : Finset A := U.subtype (· ∈ A)

/-- A nonempty rectangle with genuine phase trees through it on both sides. -/
structure Covered (A B U V : Finset (ZMod N)) : Prop where
  left : U ⊆ A
  right : V ⊆ B
  rows : U.Nonempty
  cols : V.Nonempty
  forward : Tree.Through (rawL A B) (piece A U) (piece B V)
  backward : Tree.Through (rawL A B)ᵀ (piece B V) (piece A U)

omit [NeZero N] in
theorem piece_card (sub : U ⊆ A) : (piece A U).card = U.card := by
  rw [piece,card_subtype,filter_true_of_mem sub]

omit [NeZero N] in
theorem piece_ne (sub : U ⊆ A) (ne : U.Nonempty) : (piece A U).Nonempty := by
  rw [← card_pos,piece_card sub]
  exact card_pos.mpr ne

/-- In the original complex setting, a through-tree supplies the
rank-one condition. Two directions give trace one and hence exact area. -/
theorem Covered.area (h : Covered A B U V) (hs : SpectralPair A B) :
    V.card * U.card = B.card := by
  have hu := piece_ne h.left h.rows
  have hv := piece_ne h.right h.cols
  obtain ⟨y,hy⟩ := hv
  obtain ⟨t,ht⟩ := h.forward y hy
  let K := rawL A B
  let R := (A.card : ℂ)⁻¹ • Kᴴ
  have m0 : (A.card : ℂ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr (h.rows.mono h.left)).ne'
  have kr : K * R = 1 := by
    unfold R
    rw [Matrix.mul_smul]
    unfold K
    rw [rawL_gram hs, inv_smul_smul₀ m0]
  have rk : R * K = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (show Fintype.card A = Fintype.card B by simpa using hs.1)).mp kr
  have units (u : A) (v : B) : K u v * star (K u v) = 1 := by
    have hroot : K u v ^ N = 1 := by
      change ZMod.stdAddChar (u.val*v.val) ^ N = 1
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
        AddChar.map_zero_eq_one]
    exact Lift.root_mul_star (NeZero.ne N) hroot
  have kn (u : A) (v : B) : K u v ≠ 0 := by
    intro hz
    have h' := units u v
    rw [hz,zero_mul] at h'
    exact zero_ne_one h'
  have tr := (Tree.commute_trace kn kr rk hu ⟨y,hy⟩ (t.factors ht) h.forward h.backward).2
  have one (u : A) (v : B) : (A.card : ℂ) * (K u v * R v u) = 1 := by
    simp only [R,Matrix.smul_apply,smul_eq_mul,Matrix.conjTranspose_apply]
    rw [mul_left_comm (K u v),units,mul_one,mul_inv_cancel₀ m0]
  have eq := Lift.trace_rectangle K R (A.card : ℂ) one
    (Lift.bit ℂ (piece A U)) (Lift.bit ℂ (piece B V))
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc K] at eq
  change (A.card : ℂ) * trace (Tree.cut ℂ (piece A U) *
    (K * Tree.cut ℂ (piece B V) * R)) = _ at eq
  rw [tr,mul_one,Lift.sum_bit,Lift.sum_bit,piece_card h.left,piece_card h.right] at eq
  rw [Nat.mul_comm,← hs.1]
  exact_mod_cast eq.symm

/-- At a split, require a tree through every child with the same row
piece. Single-child moves do not need any additional coverage. -/
def Siblings (A B U : Finset (ZMod N)) (y : ZMod N) (p q i j : ℕ) : Prop :=
  mark B y p q i j = 1 → ∀ k : Fin p, Covered A B U (children B y p q i j k.val)

theorem step (hp : p.Prime) (hy : y ∈ B) (hs : SpectralPair A B)
    (h : Covered A B U (cell B y p q (i+1) j)) (s : Siblings A B U y p q i j) :
    (cell B y p q i j).card = p ^ mark B y p q i j * (cell B y p q (i+1) j).card := by
  apply population hp hy
  intro active k
  exact Nat.eq_of_mul_eq_mul_right (card_pos.mpr h.rows)
    (((s active k).area hs).trans (h.area hs).symm)

structure Network (A B : Finset (ZMod N)) (x y : ZMod N) (p q b a : ℕ)
    (L R : ℕ → ℕ → Prop) : Prop where
  grid : Axes.Grid b a L R
  skip : Axes.NoSkip b a L R
  cover : ∀ i j, i ≤ b → j ≤ a → Axes.Legal L R i j →
    Covered A B (cell A x p q (b-i) (a-j)) (cell B y p q i j)
  horiz : ∀ i j, i < b → j ≤ a → Axes.Legal L R i j → Axes.Legal L R (i+1) j →
    Siblings A B (cell A x p q (b-(i+1)) (a-j)) y p q i j
  vert : ∀ i j, i ≤ b → j < a → Axes.Legal L R i j → Axes.Legal L R i (j+1) →
    Siblings A B (cell A x p q (b-i) (a-(j+1))) y q p j i

theorem Network.geometry {L R : ℕ → ℕ → Prop} (net : Network A B x y p q b a L R)
    (hp : p.Prime) (hq : q.Prime) (hy : y ∈ B) (hs : SpectralPair A B) :
    Geometry A B x y p q b a L R := by
  refine ⟨net.grid,net.skip,⟨?_,?_,?_⟩,fun i j hi hj e => (net.cover i j hi hj e).area hs⟩
  · intro i j hi hj e
    exact ⟨_,((net.cover i j hi hj e).area hs).symm⟩
  · intro i j hi hj e e'
    have h := net.cover i (j+1) hi hj e'
    rw [← swap_cell B y p q i (j+1)] at h
    rw [← swap_cell B y p q i j,← swap_cell B y p q i (j+1)]
    exact step hq hy hs h (net.vert i j hi hj e e')
  · intro i j hi hj e e'
    exact step hp hy hs (net.cover (i+1) j hi hj e') (net.horiz i j hi hj e e')

end A11.Routes
