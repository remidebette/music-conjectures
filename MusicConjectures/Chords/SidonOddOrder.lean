module

public import KnownResults.Combinatorics.Additive.SidonBox
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring

/-!
# Sidon sets above the cube root in groups of order prime to 6

In a product of note clocks `ZMod m₁ × ⋯ × ZMod m_k`, the box of
`KnownResults/Combinatorics/Additive/SidonBox.lean` gives a Sidon set `S`, in the sense of Babai
and Sós, with `⌈m₁ / 2⌉ ⋯ ⌈m_k / 2⌉ ≤ 4 |S| ^ 2`. For an odd `m ≥ 5`, `⌈m / 2⌉ ^ 25 ≥ m ^ 17`, so
`n ^ 17 ≤ 4 ^ 25 |S| ^ 50` for the order `n`: at least `n ^ 0.34 / 2` elements, above the cube root
of `n`, whatever the number of factors.

* `Finset.exists_isBabaiSosSidon_pow_le_of_addEquiv_pi_zmod`: this bound for a product of cyclic
  groups of odd orders at least 5;
* `Finset.exists_isBabaiSosSidon_pow_le_of_not_dvd`: so for every finite abelian group whose order
  is divisible neither by 2 nor by 3.

This is the first case of theorem 2 of `notes/problems/green31-above-cube-root.md`. The factors
`ZMod 3`, which the box leaves below the cube root and the note treats with a pairing coordinate
(`MusicConjectures/Chords/SidonPairing.lean`), are not treated here.

## Sources

* `notes/problems/green31-above-cube-root.md`, theorem 2, case A.
* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114, Corollary 5.4 p. 107 (the box in `(ℤ / m) ^ k`).
-/

@[expose] public section

namespace Finset

/-- For an odd `m ≥ 5`, `m ^ 17 ≤ ⌈m / 2⌉ ^ 25`: the box keeps more than the cube root of each
factor. -/
private theorem pow_seventeen_le (m : ℕ) (h5 : 5 ≤ m) (hodd : m % 2 = 1) :
    m ^ 17 ≤ ((m + 1) / 2) ^ 25 := by
  rcases lt_or_ge m 9 with h9 | h9
  · interval_cases m
    all_goals first | omega | norm_num
  · have h1 : m ≤ 2 * ((m + 1) / 2) := by omega
    have h2 : (2 : ℕ) ^ 25 ≤ m ^ 8 := le_trans (by norm_num) (Nat.pow_le_pow_left h9 8)
    have h3 : m ^ 25 ≤ 2 ^ 25 * ((m + 1) / 2) ^ 25 := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left h1 25
    have h4 : 2 ^ 25 * m ^ 17 ≤ 2 ^ 25 * ((m + 1) / 2) ^ 25 :=
      calc 2 ^ 25 * m ^ 17 ≤ m ^ 8 * m ^ 17 := Nat.mul_le_mul_right _ h2
        _ = m ^ 25 := by ring
        _ ≤ 2 ^ 25 * ((m + 1) / 2) ^ 25 := h3
    exact Nat.le_of_mul_le_mul_left h4 (by norm_num)

/-- **Products of cyclic groups of odd orders at least 5.** Such a group of order `n` has a Sidon
set `S` in the sense of Babai and Sós with `n ^ 17 ≤ 4 ^ 25 * |S| ^ 50`, that is, with at least
`n ^ 0.34 / 2` elements, whatever the number of factors. -/
theorem exists_isBabaiSosSidon_pow_le_of_addEquiv_pi_zmod {G : Type*} [AddCommGroup G] {k : ℕ}
    (m : Fin k → ℕ) (hodd : ∀ i, Odd (m i)) (h5 : ∀ i, 5 ≤ m i)
    (e : G ≃+ ((i : Fin k) → ZMod (m i))) :
    ∃ S : Finset G, S.IsBabaiSosSidon ∧ Nat.card G ^ 17 ≤ 4 ^ 25 * #S ^ 50 := by
  classical
  have hm : ∀ i, NeZero (m i) := fun i => ⟨by have := h5 i; omega⟩
  obtain ⟨S, hS, hcard⟩ := exists_isBabaiSosSidon_pi_zmod m
  have he : Function.Injective e.symm := e.symm.injective
  refine ⟨S.image e.symm, hS.image_of_injective e.symm he, ?_⟩
  rw [card_image_of_injective _ he, Nat.card_congr e.toEquiv, Nat.card_pi]
  simp only [Nat.card_zmod]
  calc (∏ i, m i) ^ 17 = ∏ i, m i ^ 17 := (prod_pow _ _ _).symm
    _ ≤ ∏ i, ((m i + 1) / 2) ^ 25 :=
      prod_le_prod fun i _ => pow_seventeen_le (m i) (h5 i) (Nat.odd_iff.1 (hodd i))
    _ = (∏ i, (m i + 1) / 2) ^ 25 := prod_pow _ _ _
    _ ≤ (4 * #S ^ 2) ^ 25 := Nat.pow_le_pow_left hcard 25
    _ = 4 ^ 25 * #S ^ 50 := by ring

/-- **Order prime to 6.** A finite abelian group whose order `n` is divisible neither by 2 nor by
3 has a Sidon set `S` in the sense of Babai and Sós with `n ^ 17 ≤ 4 ^ 25 * |S| ^ 50`, that is,
with at least `n ^ 0.34 / 2` elements. -/
theorem exists_isBabaiSosSidon_pow_le_of_not_dvd {G : Type*} [AddCommGroup G] [Finite G]
    (h2 : ¬ 2 ∣ Nat.card G) (h3 : ¬ 3 ∣ Nat.card G) :
    ∃ S : Finset G, S.IsBabaiSosSidon ∧ Nat.card G ^ 17 ≤ 4 ^ 25 * #S ^ 50 := by
  classical
  obtain ⟨ι, hι, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  -- the direct sum as a product indexed by `Fin k`
  let σ := Fintype.equivFin ι
  let m : Fin (Fintype.card ι) → ℕ := fun j => n (σ.symm j)
  let e₁ := (DirectSum.linearEquivFunOnFintype ℕ ι fun i => ZMod (n i)).toAddEquiv
  let e₂ : ((i : ι) → ZMod (n i)) ≃+ ((j : Fin (Fintype.card ι)) → ZMod (m j)) :=
    { toEquiv := Equiv.piCongrLeft' (fun i => ZMod (n i)) σ
      map_add' := fun _ _ => rfl }
  let e' : G ≃+ ((j : Fin (Fintype.card ι)) → ZMod (m j)) := (e.trans e₁).trans e₂
  have hcard : Nat.card G = ∏ j, m j := by
    rw [Nat.card_congr e'.toEquiv, Nat.card_pi]
    simp only [Nat.card_zmod]
  have hdvd : ∀ j, m j ∣ Nat.card G := fun j => by
    rw [hcard]
    exact dvd_prod_of_mem m (mem_univ j)
  have h1 : ∀ j, 1 < m j := fun j => hn _
  have h2' : ∀ j, ¬ 2 ∣ m j := fun j h => h2 (h.trans (hdvd j))
  have h3' : ∀ j, ¬ 3 ∣ m j := fun j h => h3 (h.trans (hdvd j))
  refine exists_isBabaiSosSidon_pow_le_of_addEquiv_pi_zmod m (fun j => ?_) (fun j => ?_) e'
  · have := h1 j
    have := h2' j
    exact Nat.odd_iff.2 (by omega)
  · have := h1 j
    have := h2' j
    have := h3' j
    omega

end Finset
