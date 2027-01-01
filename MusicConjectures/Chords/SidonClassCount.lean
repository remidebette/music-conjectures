module

public import KnownResults.Combinatorics.Additive.BabaiSosSidon
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Ring

/-!
# Sidon sets of `(ℤ / 8) ^ k`: a count of differences, and the bound `3 · 2 ^ k - 2`

A set `S` of a commutative group is a Sidon set in the sense of Babai and Sós when `a + b = c + d`
with `a, b, c, d ∈ S` forces the two pairs to be equal up to order, or `a = b` and `c = d`
(`Finset.IsBabaiSosSidon`).

**Differences.** In such a set, two ordered pairs of different elements with the same difference
are equal, or reverse of each other; the second case needs a difference of order 2
(`Finset.IsBabaiSosSidon.eq_or_eq_swap_of_sub_eq_sub`). So if the differences of a family of
ordered pairs all lie in a set `D`, the family has at most
`#{d ∈ D | 2 d ≠ 0} + 2 #{d ∈ D | 2 d = 0}` pairs (`Finset.IsBabaiSosSidon.card_pairs_le`).

**Classes.** Cut the group into classes (a map `c`) so that two different elements of `S` in one
class differ by an element of `D`, and let `m_x` be the number of elements of `S` in the class
`x`. The count above bounds `∑ m_x (m_x - 1)`. When it is at most `q ^ 2 + q - 2`, there are `q`
classes and one of them holds `q` elements of `S`, the other classes have
`∑ m_x (m_x - 1) ≤ 2 q - 2`, hence at most `2 (q - 1)` elements, and `#S ≤ 3 q - 2`
(`Finset.IsBabaiSosSidon.card_le_of_full_class`).

**In `(ℤ / 8) ^ k`** (`Finset.IsBabaiSosSidon.card_le_three_mul_two_pow_sub_two`). The classes
modulo `2 G` are given by the parities of the coordinates; there are `q = 2 ^ k` of them, and
`2 G` has `q ^ 2 - q` elements of order 4 and `q - 1` of order 2. So a Sidon set with `2 ^ k`
elements in one class has at most `3 · 2 ^ k - 2` elements. The sets of
`SidonThreeOrbitsAll.lean` have this shape and this number of elements for `k ≥ 4`: they are the
largest Sidon sets with a full class.

**Pairs between classes, and the counting bound.** The same count applied to all ordered pairs
gives the counting bound, `#S (#S - 1) ≤ |G| - 1 + t` with `t` the number of elements of order 2
(`Finset.IsBabaiSosSidon.card_mul_card_sub_card_le_card_add`). Applied to the pairs that go from
a class `x` to the class `σ x`, it bounds `∑ x, m (σ x) * m x`
(`Finset.IsBabaiSosSidon.sum_card_mul_card_le`); in `(ℤ / 8) ^ k`, for the classes modulo `2 G`
and a shift by a pattern of parities that is not all even, the bound is `4 ^ k`
(`Finset.IsBabaiSosSidon.sum_card_mul_card_parity_le`). For the classes of any homomorphism
`φ` of a finite commutative group (the cosets of its kernel), the pairs between the classes `x`
and `x + γ` are counted by `Finset.IsBabaiSosSidon.sum_card_mul_card_fiber_le`, and the pairs
inside the classes by `Finset.IsBabaiSosSidon.sum_card_mul_card_sub_card_fiber_le`.

## Sources

* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114, Def. 1.1 p. 102 (the notion). The count of this file is elementary;
  `notes/problems/green31-above-cube-root.md` says where it stands.
-/

@[expose] public section

open Finset

namespace Finset

/-- A finite set of pairs in which any two elements are equal or reverse of each other has at
most two elements. -/
theorem card_le_two_of_forall_eq_or_eq_swap {α : Type*} {Q : Finset (α × α)}
    (h : ∀ p ∈ Q, ∀ p' ∈ Q, p' = p ∨ p' = p.swap) : #Q ≤ 2 := by
  classical
  rcases Q.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
  · simp
  · refine (Finset.card_le_card (t := {p0, p0.swap}) fun p hp => ?_).trans Finset.card_le_two
    rcases h p0 hp0 p hp with hpp | hpp
    · rw [hpp]
      exact Finset.mem_insert_self _ _
    · rw [hpp]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- `2 m ≤ 2 + m (m - 1)` for every natural number `m`, written without division. -/
theorem two_mul_le_two_add_mul_self_sub (m : ℕ) : 2 * m ≤ 2 + (m * m - m) := by
  obtain hm | hm := Nat.lt_or_ge m 2
  · obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · simp
    · simp
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h' : (2 + j) * (2 + j) = (j * j + 3 * j + 2) + (2 + j) := by ring
    rw [h', Nat.add_sub_cancel]
    linarith [Nat.zero_le (j * j)]

/-- The arithmetic of the bound: if `q` classes hold `m i` elements each, one of them holds `q`
and `∑ m i (m i - 1) ≤ q ^ 2 + q - 2`, then `∑ m i ≤ 3 q - 2`. -/
theorem sum_le_three_mul_sub_two_of_full {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
    (q : ℕ) (i₀ : ι) (hι : Fintype.card ι = q) (hfull : m i₀ = q)
    (hsum : ∑ i, (m i * m i - m i) ≤ q * q + q - 2) : ∑ i, m i ≤ 3 * q - 2 := by
  have hq : 1 ≤ q := by
    rw [← hι]
    exact Fintype.card_pos_iff.2 ⟨i₀⟩
  have hqq : q ≤ q * q := Nat.le_mul_self q
  have h1 : m i₀ + ∑ i ∈ Finset.univ.erase i₀, m i = ∑ i, m i :=
    Finset.add_sum_erase Finset.univ m (Finset.mem_univ i₀)
  have h2 : (m i₀ * m i₀ - m i₀) + ∑ i ∈ Finset.univ.erase i₀, (m i * m i - m i) =
      ∑ i, (m i * m i - m i) :=
    Finset.add_sum_erase Finset.univ (fun i => m i * m i - m i) (Finset.mem_univ i₀)
  have h3 : ∑ i ∈ Finset.univ.erase i₀, 2 * m i ≤
      ∑ i ∈ Finset.univ.erase i₀, (2 + (m i * m i - m i)) :=
    Finset.sum_le_sum fun i _ => two_mul_le_two_add_mul_self_sub (m i)
  have h4 : ∑ i ∈ Finset.univ.erase i₀, (2 + (m i * m i - m i)) =
      2 * (q - 1) + ∑ i ∈ Finset.univ.erase i₀, (m i * m i - m i) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, hι, smul_eq_mul, Nat.mul_comm (q - 1) 2]
  have h5 : ∑ i ∈ Finset.univ.erase i₀, 2 * m i = 2 * ∑ i ∈ Finset.univ.erase i₀, m i :=
    (Finset.mul_sum _ _ _).symm
  rw [h4, h5] at h3
  rw [hfull] at h1 h2
  have harith : ∀ X A B N T : ℕ, 1 ≤ q → q ≤ X → q + A = N → (X - q) + B = T →
      T ≤ X + q - 2 → 2 * A ≤ 2 * (q - 1) + B → N ≤ 3 * q - 2 := by
    intro X A B N T _ _ _ _ _ _
    omega
  exact harith _ _ _ _ _ hq hqq h1 h2 hsum h3

variable {G : Type*} [AddCommGroup G] {S : Finset G}

/-- In a Sidon set in the sense of Babai and Sós, two ordered pairs of different elements with
the same difference are equal or reverse of each other. -/
theorem IsBabaiSosSidon.eq_or_eq_swap_of_sub_eq_sub (hS : S.IsBabaiSosSidon) {a a' c c' : G}
    (ha : a ∈ S) (ha' : a' ∈ S) (hc : c ∈ S) (hc' : c' ∈ S) (hne : a ≠ a')
    (h : a - a' = c - c') : a = c ∧ a' = c' ∨ a = c' ∧ a' = c := by
  have h2 : a + c' = c + a' := sub_eq_sub_iff_add_eq_add.1 h
  rcases hS a ha c' hc' c hc a' ha' h2 with ⟨h1, h3⟩ | ⟨h1, _⟩ | ⟨h1, h3⟩
  · exact .inl ⟨h1, h3.symm⟩
  · exact absurd h1 hne
  · exact .inr ⟨h1, h3.symm⟩

/-- **The count of differences.** If `P` is a set of ordered pairs of different elements of a
Sidon set in the sense of Babai and Sós, with all differences in `D`, then `P` has at most
`#{d ∈ D | 2 d ≠ 0} + 2 #{d ∈ D | 2 d = 0}` elements. -/
theorem IsBabaiSosSidon.card_pairs_le [DecidableEq G] (hS : S.IsBabaiSosSidon) {D : Finset G}
    {P : Finset (G × G)} (hP : ∀ p ∈ P, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ p.1 - p.2 ∈ D) :
    #P ≤ #(D.filter fun d => ¬ (d + d = 0)) + 2 * #(D.filter fun d => d + d = 0) := by
  have hcov : #P ≤ #(P.filter fun p : G × G => ¬ ((p.1 - p.2) + (p.1 - p.2) = 0)) +
      #(P.filter fun p : G × G => (p.1 - p.2) + (p.1 - p.2) = 0) := by
    refine (Finset.card_le_card fun p hp => ?_).trans (Finset.card_union_le _ _)
    by_cases h : (p.1 - p.2) + (p.1 - p.2) = 0
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hp, h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, h⟩)
  have h1 : #(P.filter fun p : G × G => ¬ ((p.1 - p.2) + (p.1 - p.2) = 0)) ≤
      #(D.filter fun d => ¬ (d + d = 0)) := by
    have hinj : Set.InjOn (fun p : G × G => p.1 - p.2)
        (↑(P.filter fun p : G × G => ¬ ((p.1 - p.2) + (p.1 - p.2) = 0)) : Set (G × G)) := by
      intro p hp p' hp' hpp
      obtain ⟨hpP, hpn⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
      obtain ⟨hp'P, -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp')
      obtain ⟨h1, h2, h3, -⟩ := hP p hpP
      obtain ⟨h1', h2', -, -⟩ := hP p' hp'P
      have hpp' : p.1 - p.2 = p'.1 - p'.2 := hpp
      rcases hS.eq_or_eq_swap_of_sub_eq_sub h1 h2 h1' h2' h3 hpp' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Prod.ext e1 e2
      · exfalso
        apply hpn
        calc (p.1 - p.2) + (p.1 - p.2) = (p.1 - p.2) + (p'.1 - p'.2) := by rw [← hpp']
          _ = (p.1 - p.2) + (p.2 - p.1) := by rw [← e1, ← e2]
          _ = 0 := by abel
    rw [← Finset.card_image_of_injOn hinj]
    refine Finset.card_le_card (Finset.image_subset_iff.2 fun p hp => ?_)
    obtain ⟨hpP, hpn⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_filter.2 ⟨(hP p hpP).2.2.2, hpn⟩
  have h2 : #(P.filter fun p : G × G => (p.1 - p.2) + (p.1 - p.2) = 0) ≤
      2 * #(D.filter fun d => d + d = 0) := by
    have hmaps : ∀ p ∈ P.filter fun p : G × G => (p.1 - p.2) + (p.1 - p.2) = 0,
        (fun p : G × G => p.1 - p.2) p ∈ D.filter fun d => d + d = 0 := by
      intro p hp
      obtain ⟨hpP, hpt⟩ := Finset.mem_filter.1 hp
      exact Finset.mem_filter.2 ⟨(hP p hpP).2.2.2, hpt⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ d ∈ D.filter fun d => d + d = 0,
        #((P.filter fun p : G × G => (p.1 - p.2) + (p.1 - p.2) = 0).filter
          fun p => (fun p : G × G => p.1 - p.2) p = d) ≤ 2 := by
      intro d _
      refine card_le_two_of_forall_eq_or_eq_swap fun p hp p' hp' => ?_
      obtain ⟨hp1, hpd⟩ := Finset.mem_filter.1 hp
      obtain ⟨hp1', hpd'⟩ := Finset.mem_filter.1 hp'
      obtain ⟨hpP, -⟩ := Finset.mem_filter.1 hp1
      obtain ⟨hp'P, -⟩ := Finset.mem_filter.1 hp1'
      obtain ⟨h1, h2, -, -⟩ := hP p hpP
      obtain ⟨h1', h2', h3', -⟩ := hP p' hp'P
      have hpp : p'.1 - p'.2 = p.1 - p.2 := hpd'.trans hpd.symm
      rcases hS.eq_or_eq_swap_of_sub_eq_sub h1' h2' h1 h2 h3' hpp with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact .inl (Prod.ext e1 e2)
      · exact .inr (Prod.ext e1 e2)
    refine (Finset.sum_le_sum hfib).trans (le_of_eq ?_)
    rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  omega

/-- **A full class.** Let `S` be a Sidon set in the sense of Babai and Sós, cut into `q` classes
by `c`, such that two different elements of `S` in one class differ by an element of `D`, where
`#{d ∈ D | 2 d ≠ 0} + 2 #{d ∈ D | 2 d = 0} ≤ q ^ 2 + q - 2`. If one class holds `q` elements of
`S`, then `S` has at most `3 q - 2` elements. -/
theorem IsBabaiSosSidon.card_le_of_full_class [DecidableEq G] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hS : S.IsBabaiSosSidon) (c : G → ι) {D : Finset G} {q : ℕ}
    (hc : ∀ a ∈ S, ∀ a' ∈ S, c a = c a' → a ≠ a' → a - a' ∈ D)
    (hD : #(D.filter fun d => ¬ (d + d = 0)) + 2 * #(D.filter fun d => d + d = 0) ≤
      q * q + q - 2)
    (hι : Fintype.card ι = q) (i₀ : ι) (hfull : #(S.filter fun a => c a = i₀) = q) :
    #S ≤ 3 * q - 2 := by
  have hP := hS.card_pairs_le (D := D) (P := S.offDiag.filter fun p : G × G => c p.1 = c p.2)
    (fun p hp => by
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hp1
      exact ⟨h1, h2, h3, hc _ h1 _ h2 hp2 h3⟩)
  have hfib : ∑ i, #((S.offDiag.filter fun p : G × G => c p.1 = c p.2).filter
      fun p => c p.1 = i) = #(S.offDiag.filter fun p : G × G => c p.1 = c p.2) :=
    (Finset.card_eq_sum_card_fiberwise (f := fun p : G × G => c p.1)
      (fun p _ => Finset.mem_univ (c p.1))).symm
  have hle : ∀ i : ι, #(S.filter fun a => c a = i) * #(S.filter fun a => c a = i) -
      #(S.filter fun a => c a = i) ≤
      #((S.offDiag.filter fun p : G × G => c p.1 = c p.2).filter fun p => c p.1 = i) := by
    intro i
    rw [← Finset.offDiag_card]
    refine Finset.card_le_card fun p hp => ?_
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hp
    obtain ⟨h1a, h1b⟩ := Finset.mem_filter.1 h1
    obtain ⟨h2a, h2b⟩ := Finset.mem_filter.1 h2
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2
      ⟨Finset.mem_offDiag.2 ⟨h1a, h2a, h3⟩, h1b.trans h2b.symm⟩, h1b⟩
  have hsum : ∑ i, (#(S.filter fun a => c a = i) * #(S.filter fun a => c a = i) -
      #(S.filter fun a => c a = i)) ≤ q * q + q - 2 :=
    ((Finset.sum_le_sum fun i _ => hle i).trans hfib.le).trans (hP.trans hD)
  have hS' : ∑ i, #(S.filter fun a => c a = i) = #S :=
    (Finset.card_eq_sum_card_fiberwise (f := c) (fun a _ => Finset.mem_univ (c a))).symm
  rw [← hS']
  exact sum_le_three_mul_sub_two_of_full (fun i => #(S.filter fun a => c a = i)) q i₀ hι hfull
    hsum

/-- **`3 · 2 ^ k - 2` is the most with a full class.** A Sidon set in the sense of Babai and Sós
in `(ℤ / 8) ^ k` with `2 ^ k` elements in one class modulo `2 G` (the elements whose coordinates
have the parities given by `x`) has at most `3 · 2 ^ k - 2` elements. -/
theorem IsBabaiSosSidon.card_le_three_mul_two_pow_sub_two {k : ℕ}
    {S : Finset (Fin k → ZMod 8)} (hS : S.IsBabaiSosSidon) (x : Fin k → Bool)
    (hfull : #(S.filter fun a => (fun i => decide ((a i).val % 2 = 1)) = x) = 2 ^ k) :
    #S ≤ 3 * 2 ^ k - 2 := by
  have key1 : ∀ z w : ZMod 8, decide (z.val % 2 = 1) = decide (w.val % 2 = 1) →
      z - w ∈ ({0, 2, 4, 6} : Finset (ZMod 8)) := by decide
  have key2 : ∀ z : ZMod 8, z ∈ ({0, 2, 4, 6} : Finset (ZMod 8)) → z + z = 0 →
      z ∈ ({0, 4} : Finset (ZMod 8)) := by decide
  have c4 : #({0, 2, 4, 6} : Finset (ZMod 8)) = 4 := by decide
  have c2 : #({0, 4} : Finset (ZMod 8)) = 2 := by decide
  have h0 : ∀ F : Finset (ZMod 8), (0 : ZMod 8) ∈ F →
      (0 : Fin k → ZMod 8) ∈ Fintype.piFinset fun _ : Fin k => F :=
    fun F hF => Fintype.mem_piFinset.2 fun _ => hF
  have hD2 : #((Fintype.piFinset fun _ : Fin k => ({0, 4} : Finset (ZMod 8))).erase 0) =
      2 ^ k - 1 := by
    rw [Finset.card_erase_of_mem (h0 _ (by decide))]
    simp only [Fintype.card_piFinset, Finset.prod_const, c2, Finset.card_univ, Fintype.card_fin]
  obtain ⟨D, hDdef⟩ : ∃ D : Finset (Fin k → ZMod 8),
      D = (Fintype.piFinset fun _ : Fin k => ({0, 2, 4, 6} : Finset (ZMod 8))).erase 0 :=
    ⟨_, rfl⟩
  have hDcard : #D = 2 ^ k * 2 ^ k - 1 := by
    rw [hDdef, Finset.card_erase_of_mem (h0 _ (by decide))]
    simp only [Fintype.card_piFinset, Finset.prod_const, c4, Finset.card_univ, Fintype.card_fin]
    rw [← mul_pow]
    norm_num
  have hDmem : ∀ d : Fin k → ZMod 8,
      d ∈ D ↔ d ≠ 0 ∧ ∀ i, d i ∈ ({0, 2, 4, 6} : Finset (ZMod 8)) := by
    intro d
    rw [hDdef, Finset.mem_erase, Fintype.mem_piFinset]
  refine hS.card_le_of_full_class (fun a i => decide ((a i).val % 2 = 1)) (D := D) ?_ ?_ ?_ x
    hfull
  · intro a _ a' _ hcc hne
    exact (hDmem _).2 ⟨sub_ne_zero.2 hne, fun i => key1 (a i) (a' i) (congrFun hcc i)⟩
  · have hu : #((D.filter fun d => d + d = 0) ∪ (D.filter fun d => ¬ (d + d = 0))) =
        #(D.filter fun d => d + d = 0) + #(D.filter fun d => ¬ (d + d = 0)) :=
      Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun _ h1 h2 =>
        (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2)
    have hsub : #((D.filter fun d => d + d = 0) ∪ (D.filter fun d => ¬ (d + d = 0))) ≤ #D :=
      Finset.card_le_card
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have ht : #(D.filter fun d => d + d = 0) ≤ 2 ^ k - 1 := by
      refine (Finset.card_le_card
        (t := (Fintype.piFinset fun _ : Fin k => ({0, 4} : Finset (ZMod 8))).erase 0)
        fun d hd => ?_).trans hD2.le
      obtain ⟨hd1, hd2⟩ := Finset.mem_filter.1 hd
      obtain ⟨hd0, hd4⟩ := (hDmem d).1 hd1
      exact Finset.mem_erase.2 ⟨hd0, Fintype.mem_piFinset.2 fun i =>
        key2 (d i) (hd4 i) (congrFun hd2 i)⟩
    have harith : ∀ X q t nt u : ℕ, 1 ≤ q → q ≤ X → u = t + nt → u ≤ X - 1 → t ≤ q - 1 →
        nt + 2 * t ≤ X + q - 2 := by
      intro X q t nt u _ _ _ _ _
      omega
    exact harith _ _ _ _ _ Nat.one_le_two_pow (Nat.le_mul_self _) hu (hsub.trans hDcard.le) ht
  · rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- **The counting bound.** A Sidon set `S` in the sense of Babai and Sós of a finite
commutative group has `#S (#S - 1)` at most the number of non-zero elements of the group, those
of order 2 counted twice. -/
theorem IsBabaiSosSidon.card_mul_card_sub_card_le [Fintype G] [DecidableEq G]
    (hS : S.IsBabaiSosSidon) :
    #S * #S - #S ≤ #((Finset.univ.erase (0 : G)).filter fun d => ¬ (d + d = 0)) +
      2 * #((Finset.univ.erase (0 : G)).filter fun d => d + d = 0) := by
  have h := hS.card_pairs_le (D := Finset.univ.erase (0 : G)) (P := S.offDiag) (fun p hp => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hp
    exact ⟨h1, h2, h3, Finset.mem_erase.2 ⟨sub_ne_zero.2 h3, Finset.mem_univ _⟩⟩)
  rwa [Finset.offDiag_card] at h

/-- The counting bound with the order of the group: `#S (#S - 1) ≤ |G| - 1 + t`, where `t` is
the number of elements of order 2. -/
theorem IsBabaiSosSidon.card_mul_card_sub_card_le_card_add [Fintype G] [DecidableEq G]
    (hS : S.IsBabaiSosSidon) :
    #S * #S - #S ≤
      Fintype.card G - 1 + #((Finset.univ.erase (0 : G)).filter fun d => d + d = 0) := by
  have h := hS.card_mul_card_sub_card_le
  have hu : #(((Finset.univ.erase (0 : G)).filter fun d => d + d = 0) ∪
      ((Finset.univ.erase (0 : G)).filter fun d => ¬ (d + d = 0))) =
      #((Finset.univ.erase (0 : G)).filter fun d => d + d = 0) +
        #((Finset.univ.erase (0 : G)).filter fun d => ¬ (d + d = 0)) :=
    Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun _ h1 h2 =>
      (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2)
  have hsub : #(((Finset.univ.erase (0 : G)).filter fun d => d + d = 0) ∪
      ((Finset.univ.erase (0 : G)).filter fun d => ¬ (d + d = 0))) ≤
      #(Finset.univ.erase (0 : G)) :=
    Finset.card_le_card
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hc : #(Finset.univ.erase (0 : G)) = Fintype.card G - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have harith : ∀ L nt t X : ℕ, L ≤ nt + 2 * t → t + nt ≤ X → L ≤ X + t := by
    intro L nt t X _ _
    omega
  exact harith _ _ _ _ h ((hu.symm.le.trans hsub).trans hc.le)

/-- **Pairs between classes.** Cut the group into classes (a map `c`), let `σ` send every class
to another class, and let `D` hold the differences `a - b` of the elements of `S` with `a` in
the class `σ x` and `b` in the class `x`, for all `x`. With `m x` the number of elements of `S`
in the class `x`, the number of these ordered pairs is `∑ x, m (σ x) * m x`, and it is at most
`#{d ∈ D | 2 d ≠ 0} + 2 #{d ∈ D | 2 d = 0}`. -/
theorem IsBabaiSosSidon.sum_card_mul_card_le [DecidableEq G] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hS : S.IsBabaiSosSidon) (c : G → ι) (σ : ι → ι) (hσ : ∀ x, σ x ≠ x)
    {D : Finset G} (hD : ∀ a ∈ S, ∀ b ∈ S, c a = σ (c b) → a - b ∈ D) :
    ∑ x, #(S.filter fun a => c a = σ x) * #(S.filter fun a => c a = x) ≤
      #(D.filter fun d => ¬ (d + d = 0)) + 2 * #(D.filter fun d => d + d = 0) := by
  obtain ⟨P, hPdef⟩ : ∃ P : Finset (G × G),
      P = (S ×ˢ S).filter fun p : G × G => c p.1 = σ (c p.2) := ⟨_, rfl⟩
  have hPmem : ∀ p : G × G, p ∈ P ↔ (p.1 ∈ S ∧ p.2 ∈ S) ∧ c p.1 = σ (c p.2) := by
    intro p
    rw [hPdef, Finset.mem_filter, Finset.mem_product]
  have hP := hS.card_pairs_le (D := D) (P := P) (fun p hp => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := (hPmem p).1 hp
    refine ⟨h1, h2, fun e => ?_, hD _ h1 _ h2 h3⟩
    rw [e] at h3
    exact hσ _ h3.symm)
  have hcard : #P = ∑ x, #(S.filter fun a => c a = σ x) * #(S.filter fun a => c a = x) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : G × G => c p.2) (s := P)
      (t := Finset.univ) (by intro p _; exact Finset.mem_coe.2 (Finset.mem_univ _))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.card_product]
    congr 1
    ext p
    rw [Finset.mem_filter, hPmem, Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨h1, by rw [h3, h4]⟩, h2, h4⟩
    · rintro ⟨⟨h1, h3⟩, h2, h4⟩
      exact ⟨⟨⟨h1, h2⟩, by rw [h3, h4]⟩, h4⟩
  rw [← hcard]
  exact hP

/-- **Pairs between classes modulo `2 G` in `(ℤ / 8) ^ k`.** Let `γ` be a pattern of parities
that is not all even. In a Sidon set in the sense of Babai and Sós of `(ℤ / 8) ^ k`, the ordered
pairs `(a, b)` whose difference `a - b` has the parities `γ` number at most `4 ^ k`: with `m x`
the number of elements whose coordinates have the parities `x`, `∑ x, m (x + γ) * m x ≤ 4 ^ k`
(the sum of two patterns is written with `Bool.xor`). -/
theorem IsBabaiSosSidon.sum_card_mul_card_parity_le {k : ℕ} {S : Finset (Fin k → ZMod 8)}
    (hS : S.IsBabaiSosSidon) (γ : Fin k → Bool) (hγ : ∃ i, γ i = true) :
    ∑ x : Fin k → Bool,
        #(S.filter fun a =>
          (fun i => decide ((a i).val % 2 = 1)) = fun i => Bool.xor (x i) (γ i)) *
        #(S.filter fun a => (fun i => decide ((a i).val % 2 = 1)) = x) ≤ 4 ^ k := by
  obtain ⟨i₀, hi₀⟩ := hγ
  have keyD : ∀ (g : Bool) (z w : ZMod 8),
      decide (z.val % 2 = 1) = Bool.xor (decide (w.val % 2 = 1)) g →
      z - w ∈ cond g ({1, 3, 5, 7} : Finset (ZMod 8)) {0, 2, 4, 6} := by decide +kernel
  have keyO : ∀ z : ZMod 8, z ∈ ({1, 3, 5, 7} : Finset (ZMod 8)) → ¬ (z + z = 0) := by decide
  have h4 : ∀ g : Bool, #(cond g ({1, 3, 5, 7} : Finset (ZMod 8)) {0, 2, 4, 6}) = 4 := by
    decide
  have hb : ∀ b : Bool, Bool.xor b true ≠ b := by decide
  obtain ⟨D, hDdef⟩ : ∃ D : Finset (Fin k → ZMod 8), D = Fintype.piFinset fun i : Fin k =>
      cond (γ i) ({1, 3, 5, 7} : Finset (ZMod 8)) {0, 2, 4, 6} := ⟨_, rfl⟩
  have hDmem : ∀ d : Fin k → ZMod 8,
      d ∈ D ↔ ∀ i, d i ∈ cond (γ i) ({1, 3, 5, 7} : Finset (ZMod 8)) {0, 2, 4, 6} := by
    intro d
    rw [hDdef, Fintype.mem_piFinset]
  have hDcard : #D = 4 ^ k := by
    rw [hDdef]
    simp only [Fintype.card_piFinset, h4, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hDno : ∀ d ∈ D, ¬ (d + d = 0) := by
    intro d hd h
    have h1 : d i₀ ∈ cond (γ i₀) ({1, 3, 5, 7} : Finset (ZMod 8)) {0, 2, 4, 6} :=
      (hDmem d).1 hd i₀
    rw [hi₀] at h1
    exact keyO (d i₀) h1 (congrFun h i₀)
  have h := hS.sum_card_mul_card_le (fun a i => decide ((a i).val % 2 = 1))
    (fun x i => Bool.xor (x i) (γ i))
    (fun x e => by
      have h1 : Bool.xor (x i₀) (γ i₀) = x i₀ := congrFun e i₀
      rw [hi₀] at h1
      exact hb _ h1)
    (D := D) (fun a _ b _ hc => (hDmem _).2 fun i => keyD (γ i) (a i) (b i) (congrFun hc i))
  have h0 : #(D.filter fun d => d + d = 0) = 0 := by
    rw [Finset.filter_false_of_mem hDno, Finset.card_empty]
  calc _ ≤ #(D.filter fun d => ¬ (d + d = 0)) + 2 * #(D.filter fun d => d + d = 0) := h
    _ = #(D.filter fun d => ¬ (d + d = 0)) := by rw [h0, Nat.mul_zero, Nat.add_zero]
    _ ≤ #D := Finset.card_filter_le _ _
    _ = 4 ^ k := hDcard

/-- **Pairs between the classes of any homomorphism.** Let `φ` be a homomorphism from a finite
commutative group `G` to a finite group `A`, and `γ ≠ 0` in `A`. With `m x` the number of
elements of a Sidon set `S` in the sense of Babai and Sós that `φ` sends to `x`,
`∑ x, m (x + γ) * m x` is at most the number of elements of `G` that `φ` sends to `γ`, those of
order 2 counted twice. For `φ` the quotient by a subgroup `H`, the classes are the cosets of
`H` and the bound is `|H|` plus the number of elements of order 2 in the coset `γ`. -/
theorem IsBabaiSosSidon.sum_card_mul_card_fiber_le [Fintype G] [DecidableEq G] {A : Type*}
    [AddCommGroup A] [Fintype A] [DecidableEq A] (hS : S.IsBabaiSosSidon) (φ : G →+ A) {γ : A}
    (hγ : γ ≠ 0) :
    ∑ x : A, #(S.filter fun a => φ a = x + γ) * #(S.filter fun a => φ a = x) ≤
      #((Finset.univ.filter fun d : G => φ d = γ).filter fun d => ¬ (d + d = 0)) +
        2 * #((Finset.univ.filter fun d : G => φ d = γ).filter fun d => d + d = 0) := by
  have h := hS.sum_card_mul_card_le (fun a => φ a) (fun x => x + γ)
    (fun x e => hγ (add_left_cancel (e.trans (add_zero x).symm)))
    (D := Finset.univ.filter fun d : G => φ d = γ)
    (fun a _ b _ hc => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      have hc' : φ a = φ b + γ := hc
      rw [map_sub, hc']
      abel⟩)
  exact h

/-- **Pairs inside the classes of any homomorphism.** Let `φ` be a homomorphism from a finite
commutative group `G` to a finite group `A`. With `m x` the number of elements of a Sidon set
`S` in the sense of Babai and Sós that `φ` sends to `x`, `∑ x, m x * (m x - 1)` is at most the
number of non-zero elements of the kernel of `φ`, those of order 2 counted twice. -/
theorem IsBabaiSosSidon.sum_card_mul_card_sub_card_fiber_le [Fintype G] [DecidableEq G]
    {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A] (hS : S.IsBabaiSosSidon)
    (φ : G →+ A) :
    ∑ x : A, (#(S.filter fun a => φ a = x) * #(S.filter fun a => φ a = x) -
        #(S.filter fun a => φ a = x)) ≤
      #(((Finset.univ.filter fun d : G => φ d = 0).erase 0).filter fun d => ¬ (d + d = 0)) +
        2 * #(((Finset.univ.filter fun d : G => φ d = 0).erase 0).filter
          fun d => d + d = 0) := by
  obtain ⟨P, hPdef⟩ : ∃ P : Finset (G × G),
      P = S.offDiag.filter fun p : G × G => φ p.1 = φ p.2 := ⟨_, rfl⟩
  have hPmem : ∀ p : G × G,
      p ∈ P ↔ (p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2) ∧ φ p.1 = φ p.2 := by
    intro p
    rw [hPdef, Finset.mem_filter, Finset.mem_offDiag]
  have hP := hS.card_pairs_le (D := (Finset.univ.filter fun d : G => φ d = 0).erase 0)
    (P := P) (fun p hp => by
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := (hPmem p).1 hp
      exact ⟨h1, h2, h3, Finset.mem_erase.2 ⟨sub_ne_zero.2 h3,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [map_sub, h4, sub_self]⟩⟩⟩)
  have hcard : #P = ∑ x : A, (#(S.filter fun a => φ a = x) * #(S.filter fun a => φ a = x) -
      #(S.filter fun a => φ a = x)) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : G × G => φ p.2) (s := P)
      (t := Finset.univ) (by intro p _; exact Finset.mem_coe.2 (Finset.mem_univ _))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.offDiag_card]
    congr 1
    ext p
    rw [Finset.mem_filter, hPmem, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
      exact ⟨⟨h1, h4.trans h5⟩, ⟨h2, h5⟩, h3⟩
    · rintro ⟨⟨h1, h4⟩, ⟨h2, h5⟩, h3⟩
      exact ⟨⟨⟨h1, h2, h3⟩, h4.trans h5.symm⟩, h5⟩
  rw [← hcard]
  exact hP

end Finset
