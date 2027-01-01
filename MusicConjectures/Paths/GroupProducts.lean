module

public import MusicConjectures.Paths.GroupSquares
public import MusicConjectures.Paths.EightNeighboursClocks
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Order.Fin.Tuple

/-!
# A finite commutative group as a product of note clocks

The lists of `GroupSquares.lean` are written for products `ZMod a × ZMod b × ...`. This file takes
any finite commutative group to such a product, with factors whose sizes are powers of primes, in
the order of their sizes (the structure theorem, from Mathlib), and settles the products that are
cyclic by the finite check of the note clocks (`EightNeighboursClocks.lean`).

* `GroupSquares.OnePrime`: a number that is not a product of two coprime numbers above 1. Powers
  of primes are such numbers, and the property can be decided.
* `GroupSquares.exists_addEquiv_pi_zmod`: the product, with its factors in order.
* `GroupSquares.settlesEight_of_isAddCyclic`, `settlesEight_prod_of_coprime`: cyclic groups of at
  most 100 elements.
* `GroupSquares.piSucc`, `piOne`: a product over `Fin (k + 1)` as its first factor times the rest.
-/

@[expose] public section

namespace GroupSquares

open SimpleGraph PaperLib.SimpleGraph

/-- The number `n` is not a product of two coprime numbers above 1. -/
def OnePrime (n : ℕ) : Prop :=
  ∀ a < n + 1, ∀ b < n + 1, a * b = n → Nat.gcd a b = 1 → a = 1 ∨ b = 1

instance : DecidablePred OnePrime := fun n =>
  inferInstanceAs (Decidable (∀ a < n + 1, ∀ b < n + 1, a * b = n → Nat.gcd a b = 1 →
    a = 1 ∨ b = 1))

theorem onePrime_pow {p k : ℕ} (hp : p.Prime) : OnePrime (p ^ k) := by
  intro a _ b _ e g
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro _ e)
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro_left _ e)
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact Or.inl (pow_zero _)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact Or.inr (pow_zero _)
  have := Nat.dvd_gcd (dvd_pow_self p hi.ne') (dvd_pow_self p hj.ne')
  rw [g] at this
  exact absurd (Nat.dvd_one.1 this) hp.one_lt.ne'

/-- **A finite commutative group is a product of note clocks**, each of a size that is a power of
a prime, in the order of their sizes. -/
theorem exists_addEquiv_pi_zmod (T : Type*) [AddCommGroup T] [Finite T] :
    ∃ (k : ℕ) (m : Fin k → ℕ), Monotone m ∧ (∀ j, 2 ≤ m j ∧ OnePrime (m j)) ∧
      Nonempty (T ≃+ ((j : Fin k) → ZMod (m j))) := by
  classical
  obtain ⟨ι, hι, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite T
  -- the factors of one element are left out
  let n : {i : ι // e i ≠ 0} → ℕ := fun i => p i ^ e i
  let r : ((i : ι) → ZMod (p i ^ e i)) ≃+ ((i : {i : ι // e i ≠ 0}) → ZMod (n i)) :=
    { toFun := fun x i => x i
      invFun := fun y i => if h : e i ≠ 0 then y ⟨i, h⟩ else 0
      left_inv := fun x => by
        funext i
        by_cases h : e i ≠ 0
        · change (if h : e i ≠ 0 then x i else 0) = x i
          rw [dite_eq_left_of_eq_true (eq_true h)]
        · have : Subsingleton (ZMod (p i ^ e i)) := by
            rw [not_not.1 h, pow_zero]
            exact inferInstanceAs (Subsingleton (Fin 1))
          exact Subsingleton.elim _ _
      right_inv := fun y => by
        funext i
        change (if h : e i.1 ≠ 0 then y ⟨i.1, h⟩ else 0) = y i
        rw [dite_eq_left_of_eq_true (eq_true i.2)]
      map_add' := fun _ _ => rfl }
  obtain ⟨k, hk⟩ : ∃ k, k = Fintype.card {i : ι // e i ≠ 0} := ⟨_, rfl⟩
  let σ₀ : {i : ι // e i ≠ 0} ≃ Fin k := Fintype.equivFinOfCardEq hk.symm
  let σ : {i : ι // e i ≠ 0} ≃ Fin k := σ₀.trans (Tuple.sort (n ∘ σ₀.symm)).symm
  refine ⟨k, fun j => n (σ.symm j), Tuple.monotone_sort (n ∘ σ₀.symm), fun j =>
    ⟨(hp _).two_le.trans (Nat.le_self_pow (σ.symm j).2 _), onePrime_pow (hp _)⟩,
    ⟨((f.trans (DirectSum.linearEquivFunOnFintype ℕ ι fun i => ZMod (p i ^ e i)).toAddEquiv).trans
      r).trans
      { toEquiv := Equiv.piCongrLeft' (fun i => ZMod (n i)) σ
        map_add' := fun _ _ => rfl }⟩⟩

/-- A product over `Fin (k + 1)` is its first factor times the product of the others. -/
def piSucc {k : ℕ} (m : Fin (k + 1) → ℕ) :
    ((j : Fin (k + 1)) → ZMod (m j)) ≃+ ZMod (m 0) × ((j : Fin k) → ZMod (m j.succ)) where
  toFun x := (x 0, fun j => x j.succ)
  invFun y := Fin.cons (α := fun j => ZMod (m j)) y.1 y.2
  left_inv x := Fin.cons_self_tail x
  right_inv y := Prod.ext (Fin.cons_zero (α := fun j => ZMod (m j)) y.1 y.2)
    (funext fun j => Fin.cons_succ (α := fun j => ZMod (m j)) y.1 y.2 j)
  map_add' _ _ := rfl

/-- A product over `Fin 1` is its factor. -/
def piOne (m : Fin 1 → ℕ) : ((j : Fin 1) → ZMod (m j)) ≃+ ZMod (m 0) where
  toFun x := x 0
  invFun y j := Fin.cons (α := fun j => ZMod (m j)) y finZeroElim j
  left_inv x := by
    funext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl
  right_inv y := rfl
  map_add' _ _ := rfl

/-- **Eight neighbours in a cyclic group of at most 100 elements**, from the finite check of the
note clocks. -/
theorem settlesEight_of_isAddCyclic {T : Type*} [AddCommGroup T] [Finite T] [IsAddCyclic T]
    (big : Nat.card T ≤ 100) : SettlesEight T := fun _ eight neg own gen =>
  EightSteps.isHamiltonDecomposableInto_of_small_cyclic_group big eight
    (fun h => own 0 h (add_zero 0)) neg gen

theorem settlesEight_prod_of_coprime {a b : ℕ} [NeZero a] [NeZero b] (h : Nat.Coprime a b)
    (big : a * b ≤ 100) : SettlesEight (ZMod a × ZMod b) :=
  have : IsAddCyclic (ZMod a × ZMod b) :=
    AddGroup.isAddCyclic_prod_iff.2 ⟨inferInstance, inferInstance, by simpa using h⟩
  settlesEight_of_isAddCyclic (by simpa using big)

theorem settlesEight_prod_of_coprime₃ {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (h : Nat.Coprime a (b * c)) (h' : Nat.Coprime b c) (big : a * (b * c) ≤ 100) :
    SettlesEight (ZMod a × ZMod b × ZMod c) :=
  have : IsAddCyclic (ZMod b × ZMod c) :=
    AddGroup.isAddCyclic_prod_iff.2 ⟨inferInstance, inferInstance, by simpa using h'⟩
  have : IsAddCyclic (ZMod a × ZMod b × ZMod c) :=
    AddGroup.isAddCyclic_prod_iff.2 ⟨inferInstance, inferInstance, by simpa using h⟩
  settlesEight_of_isAddCyclic (by simpa using big)

end GroupSquares
