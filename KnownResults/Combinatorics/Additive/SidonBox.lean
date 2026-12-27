module

public import KnownResults.Combinatorics.Additive.BabaiSosSidon
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Bertrand
import TauCeti.Combinatorics.Additive.Sidon.Singer

/-!
# Sidon sets in a product of note clocks

A Sidon set of natural numbers below `L₁ ⋯ L_k`, written in the mixed radix `L₁, …, L_k`, gives a
Sidon set of the box `[0, L₁) × ⋯ × [0, L_k)`: equal sums of digit vectors are equal sums of
numbers. If `2 L_i - 1 ≤ m_i`, no sum of two digits wraps round the note clock of `m_i` notes, so
the box maps into `ZMod m₁ × ⋯ × ZMod m_k` keeping equal sums equal. With `L_i = ⌈m_i / 2⌉`, the
group of order `n = m₁ ⋯ m_k` gets a Sidon set `S` in the sense of Babai and Sós with
`⌈m₁ / 2⌉ ⋯ ⌈m_k / 2⌉ ≤ 4 |S| ^ 2`, so `n ≤ 2 ^ (k + 2) |S| ^ 2`.

* `Nat.exists_isSidon_subset_range`: for every `N ≥ 1`, a Sidon set `A` of natural numbers below `N`
  with `N ≤ 4 |A| ^ 2`, from Singer's sets and Bertrand's postulate;
* `Finset.exists_isBabaiSosSidon_pi_zmod`: the box in `(i : Fin k) → ZMod (m i)`;
* `Finset.exists_isBabaiSosSidon_of_addEquiv_pi_zmod`: a group that is a product of `k` cyclic
  groups has `S` with `n ≤ 2 ^ (k + 2) |S| ^ 2`;
* `Finset.exists_isBabaiSosSidon_sqrt_le_of_addEquiv_pi_zmod`: so one with at least `0.01 √n`
  elements when `k ≤ 11`.

## Sources

* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114, [doi:10.1016/S0195-6698(85)80001-9](https://doi.org/10.1016/S0195-6698(85)80001-9),
  Corollary 5.4 p. 107 for `(ℤ / m) ^ k`. The constant `4` and the mixed radix are written here.
* B. Green, *100 open problems*, problem 31, for the question with `0.01 √n` in every finite abelian
  group.

## Lean: what exists

* Tau Ceti has Singer's theorem, `TauCeti.exists_perfect_difference_set`
  (`TauCeti/Combinatorics/Additive/Sidon/Singer.lean`). Mathlib has the mixed radix as
  `finPiFinEquiv` (`Mathlib/Algebra/BigOperators/Fin.lean`).
-/

@[expose] public section

open Finset

namespace Nat

/-- **Sidon sets of natural numbers.** For every `N ≥ 1` there is a Sidon set `A` of natural
numbers below `N` with `N ≤ 4 |A| ^ 2`. -/
theorem exists_isSidon_subset_range (N : ℕ) (hN : 1 ≤ N) :
    ∃ A : Finset ℕ, A.IsSidon ∧ A ⊆ range N ∧ N ≤ 4 * #A ^ 2 := by
  rcases lt_or_ge N 5 with h5 | h5
  · exact ⟨{0}, by decide, by simp; omega, by simp; omega⟩
  rcases lt_or_ge N 17 with h17 | h17
  · exact ⟨{0, 1}, by decide, by intro x; simp; omega, by simp; omega⟩
  -- `Q` is the largest number with `Q ^ 2 + Q + 1 ≤ N`.
  let P : ℕ → Prop := fun Q => Q ^ 2 + Q + 1 ≤ N
  obtain ⟨Q, hQ2, hQ, hQ'⟩ : ∃ Q, 2 ≤ Q ∧ P Q ∧ ¬ P (Q + 1) := by
    refine ⟨Nat.findGreatest P N, Nat.le_findGreatest (by omega) (by simp only [P]; omega),
      Nat.findGreatest_spec (m := 2) (by omega) (by simp only [P]; omega), fun h => ?_⟩
    have hle : Nat.findGreatest P N + 1 ≤ N := by
      generalize Nat.findGreatest P N = k at h
      simp only [P] at h
      nlinarith
    exact absurd (Nat.le_findGreatest hle h) (by omega)
  simp only [P] at hQ hQ'
  obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (Q / 2) (by omega)
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨A, hAcard, hA, -⟩ := TauCeti.exists_perfect_difference_set (ZMod q)
  have hc : Nat.card (ZMod q) = q := Nat.card_zmod q
  have hval : Set.InjOn (ZMod.val : ZMod (Nat.card (ZMod q) ^ 2 + Nat.card (ZMod q) + 1) → ℕ) A :=
    fun x _ y _ h => ZMod.val_injective _ h
  refine ⟨A.image ZMod.val, ?_, ?_, ?_⟩
  · simp only [isSidon_iff, forall_mem_image]
    intro x hx y hy z hz w hw h
    have h' := congrArg (Nat.cast : ℕ → ZMod (Nat.card (ZMod q) ^ 2 + Nat.card (ZMod q) + 1)) h
    push_cast [ZMod.natCast_zmod_val] at h'
    rcases hA.eq_and_eq_or_eq_and_eq hx hy hz hw h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
  · intro x hx
    obtain ⟨y, -, rfl⟩ := mem_image.1 hx
    have := ZMod.val_lt y
    have hqQ : Nat.card (ZMod q) ^ 2 ≤ Q ^ 2 := by
      rw [hc]
      exact Nat.pow_le_pow_left (by omega) 2
    rw [mem_range]
    omega
  · rw [Finset.card_image_of_injOn hval, hAcard, hc]
    have : (Q + 3) ^ 2 ≤ (2 * (q + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith

end Nat

namespace Finset

/-- Two natural numbers below `m` that are equal on the note clock of `m` notes are equal. -/
theorem _root_.Nat.eq_of_natCast_zmod_eq {m u v : ℕ} (hu : u < m) (hv : v < m)
    (h : (u : ZMod m) = v) : u = v := by
  have := (ZMod.natCast_eq_natCast_iff' u v m).1 h
  rwa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at this

/-- **The box in a product of note clocks.** For moduli `m 0, …, m (k - 1)`, the group
`(i : Fin k) → ZMod (m i)` has a Sidon set `S` in the sense of Babai and Sós with
`⌈m 0 / 2⌉ ⋯ ⌈m (k - 1) / 2⌉ ≤ 4 |S| ^ 2`. -/
theorem exists_isBabaiSosSidon_pi_zmod {k : ℕ} (m : Fin k → ℕ) [∀ i, NeZero (m i)] :
    ∃ S : Finset ((i : Fin k) → ZMod (m i)), S.IsBabaiSosSidon ∧
      ∏ i, (m i + 1) / 2 ≤ 4 * #S ^ 2 := by
  classical
  set L : Fin k → ℕ := fun i => (m i + 1) / 2 with hL
  have hLpos (i : Fin k) : 0 < L i := by have := NeZero.pos (m i); simp only [hL]; omega
  have hWpos : 0 < ∏ i, L i := prod_pos fun i _ => hLpos i
  obtain ⟨A, hA, hAW, hcard⟩ := Nat.exists_isSidon_subset_range (∏ i, L i) hWpos
  -- The digits of `x` in the mixed radix `L`.
  let dig (x : ℕ) (i : Fin k) : ℕ :=
    if h : x < ∏ i, L i then (finPiFinEquiv.symm ⟨x, h⟩ : ∀ i, Fin (L i)) i else 0
  have hdig (x : ℕ) (i : Fin k) : dig x i < L i := by
    simp only [dig]
    split_ifs
    · exact Fin.is_lt _
    · exact hLpos i
  have hval {x : ℕ} (hx : x < ∏ i, L i) :
      x = ∑ i, dig x i * ∏ j, L (Fin.castLE i.is_lt.le j) := by
    have := finPiFinEquiv_apply (finPiFinEquiv.symm (⟨x, hx⟩ : Fin (∏ i, L i)))
    rw [Equiv.apply_symm_apply] at this
    simpa [dig, hx] using this
  let f : ℕ → (i : Fin k) → ZMod (m i) := fun x i => (dig x i : ZMod (m i))
  have hsum : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, f a + f b = f c + f d → a + b = c + d := by
    intro a ha b hb c hc d hd h
    have hi (i : Fin k) : dig a i + dig b i = dig c i + dig d i := by
      have h' := congrFun h i
      simp only [f, Pi.add_apply] at h'
      have h2 : 2 * L i ≤ m i + 1 := by simp only [hL]; omega
      have := hdig a i; have := hdig b i; have := hdig c i; have := hdig d i
      exact Nat.eq_of_natCast_zmod_eq (m := m i) (u := dig a i + dig b i)
        (v := dig c i + dig d i) (by omega) (by omega) (by push_cast; exact h')
    rw [hval (mem_range.1 (hAW ha)), hval (mem_range.1 (hAW hb)), hval (mem_range.1 (hAW hc)),
      hval (mem_range.1 (hAW hd)), ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← add_mul, ← add_mul, hi i]
  have hinj : Set.InjOn f A := fun a ha c hc h => by
    have := hsum a ha a ha c hc c hc (by rw [h])
    omega
  refine ⟨A.image f, hA.isBabaiSosSidon.image hsum, ?_⟩
  rw [card_image_of_injOn hinj]
  exact hcard

/-- **Products of `k` cyclic groups.** A finite abelian group of order `n` that is a product of `k`
cyclic groups has a Sidon set `S` in the sense of Babai and Sós with `n ≤ 2 ^ (k + 2) |S| ^ 2`. -/
theorem exists_isBabaiSosSidon_of_addEquiv_pi_zmod {G : Type*} [AddCommGroup G] [Finite G]
    {k : ℕ} (m : Fin k → ℕ) (e : G ≃+ ((i : Fin k) → ZMod (m i))) :
    ∃ S : Finset G, S.IsBabaiSosSidon ∧ Nat.card G ≤ 2 ^ (k + 2) * #S ^ 2 := by
  classical
  have hfin : Finite ((i : Fin k) → ZMod (m i)) := Finite.of_equiv G e.toEquiv
  have hm : ∀ i, NeZero (m i) := fun i => ⟨fun h => by
    have : Finite (ZMod (m i)) :=
      Finite.of_injective _ (Pi.single_injective (M := fun j => ZMod (m j)) i)
    rw [h] at this
    exact Infinite.not_finite (α := ℤ) this⟩
  obtain ⟨S, hS, hcard⟩ := exists_isBabaiSosSidon_pi_zmod m
  have he : Function.Injective e.symm := e.symm.injective
  refine ⟨S.image e.symm, hS.image_of_injective e.symm he, ?_⟩
  rw [card_image_of_injective _ he, Nat.card_congr e.toEquiv, Nat.card_pi]
  simp only [Nat.card_zmod]
  calc ∏ i, m i ≤ ∏ i : Fin k, 2 * ((m i + 1) / 2) := prod_le_prod fun i _ => by omega
    _ = 2 ^ k * ∏ i, (m i + 1) / 2 := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    _ ≤ 2 ^ k * (4 * #S ^ 2) := Nat.mul_le_mul_left _ hcard
    _ = 2 ^ (k + 2) * #S ^ 2 := by ring

/-- A finite abelian group that is a product of at most `11` cyclic groups has a Sidon set in the
sense of Babai and Sós with at least `0.01 √|G|` elements. -/
theorem exists_isBabaiSosSidon_sqrt_le_of_addEquiv_pi_zmod {G : Type*} [AddCommGroup G]
    [Finite G] {k : ℕ} (hk : k ≤ 11) (m : Fin k → ℕ) (e : G ≃+ ((i : Fin k) → ZMod (m i))) :
    ∃ S : Finset G, S.IsBabaiSosSidon ∧ 0.01 * √(Nat.card G : ℝ) ≤ #S := by
  obtain ⟨S, hS, h⟩ := exists_isBabaiSosSidon_of_addEquiv_pi_zmod m e
  refine ⟨S, hS, ?_⟩
  have h2 : 2 ^ (k + 2) ≤ 10000 :=
    (Nat.pow_le_pow_right (by norm_num) (by omega : k + 2 ≤ 13)).trans (by norm_num)
  have key : Nat.card G ≤ (100 * #S) ^ 2 := by nlinarith [Nat.mul_le_mul_right (#S ^ 2) h2]
  have : √(Nat.card G : ℝ) ≤ 100 * #S := Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast key⟩
  linarith

end Finset
