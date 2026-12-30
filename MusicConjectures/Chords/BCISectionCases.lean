module

public import MusicConjectures.Chords.BCISectionGraph
public import MusicConjectures.Chords.BCITwoEigenvalues

/-!
# The graph on 105 pairs, 70 triples and 30 blocks of 7 notes

Let `A` be a chord on 210 notes, and `C` a group of symmetries of its web that is 2-transitive on
the classes modulo `N` = 30, 70 or 105 and commutes with the translation by `N`. Let `S` be a
section (`IsSection`): one interval in each class other than that of 0, such that `C` keeps the
graph `y - x ∈ S`. The numbers of common neighbours (`sectionCount`) give a function on `ZMod N`
with two eigenvalues, and *these numbers are 0 but for one shift*. So `C` has 7, 3 or 2 large parts,
and two chords with isomorphic webs are affine images of each other (`IsSection.affineEquiv`).

* `N` = 30, 70: the multiplicities of the eigenvalues, in the fields with 211, 421 and 631 elements.
* `N` = 105: the sum `s` of the function has `s ^ 2 = 104 + l s`, `l` odd: `l` is ±103 or ±5, and 5
  is excluded by the sums over the classes modulo 5. If `l = -103`, the opposite section, `S` plus
  105, has `l = 103`.
-/

@[expose] public section

open Finset ZMod

namespace OrbitCover.Squarefree

variable {n N q : ℕ} [NeZero n] {π : ZMod n →+* ZMod N} {A : Finset (ZMod n)}
  {C : Subgroup (Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n))} {S : Finset (ZMod n)}

omit [NeZero n] in
/-- The multiples of `N`, numbered modulo `q`. -/
theorem exists_kerCoord (hn : n = N * q) (hNq : N.Coprime q) (π : ZMod n →+* ZMod N)
    (ρ : ZMod n →+* ZMod q) : ∃ e : ZMod q → ZMod n, (∀ t, π (e t) = 0) ∧ (∀ t, ρ (e t) = t) ∧
      (∀ t, e (-t) = -e t) ∧ e 0 = 0 ∧ ∀ v, π v = 0 → e (ρ v) = v := by
  choose e he1 he2 using exists_coords hn hNq π ρ 0
  have h : ∀ v, π v = 0 → e (ρ v) = v := fun v hv =>
    eq_of_coords hn hNq (π := π) (ρ := ρ) (by rw [he1, hv]) (he2 _)
  refine ⟨e, he1, he2, fun t => ?_, ?_, h⟩
  · rw [← h (-e t) (by rw [map_neg, he1, neg_zero]), map_neg, he2]
  · simpa using h 0 (map_zero π)

/-! ### Roots of 1 in three finite fields -/

private theorem isPrimitiveRoot_of_forall {p N : ℕ} {η : ZMod p} (hN : 0 < N)
    (h : η ^ N = 1 ∧ ∀ l ∈ Finset.Ioo 0 N, η ^ l ≠ 1) : IsPrimitiveRoot η N :=
  .mk_of_lt _ hN h.1 fun l h1 h2 => h.2 l (Finset.mem_Ioo.2 ⟨h1, h2⟩)

private theorem pow_211_14 : ((14 : ℕ) : ZMod 211) ^ 3 = 1 := by decide +kernel

private theorem prim_211_8 : IsPrimitiveRoot (8 : ZMod 211) 70 :=
  isPrimitiveRoot_of_forall (by norm_num) (by decide +kernel)

private theorem pow_421_20 : ((20 : ℕ) : ZMod 421) ^ 3 = 1 := by decide +kernel

private theorem prim_421_7 : IsPrimitiveRoot (7 : ZMod 421) 70 :=
  isPrimitiveRoot_of_forall (by norm_num) (by decide +kernel)

private theorem pow_631_43 : ((43 : ℕ) : ZMod 631) ^ 3 = 1 := by decide +kernel

private theorem prim_631_6 : IsPrimitiveRoot (6 : ZMod 631) 70 :=
  isPrimitiveRoot_of_forall (by norm_num) (by decide +kernel)

private theorem pow_211_171 : ((171 : ℕ) : ZMod 211) ^ 7 = 1 := by decide +kernel

private theorem prim_211_10 : IsPrimitiveRoot (10 : ZMod 211) 30 :=
  isPrimitiveRoot_of_forall (by norm_num) (by decide +kernel)

private theorem pow_421_370 : ((370 : ℕ) : ZMod 421) ^ 7 = 1 := by decide +kernel

private theorem prim_421_12 : IsPrimitiveRoot (12 : ZMod 421) 30 :=
  isPrimitiveRoot_of_forall (by norm_num) (by decide +kernel)

private theorem pow_631_269 : ((269 : ℕ) : ZMod 631) ^ 7 = 1 := by decide +kernel

private theorem prim_631_69 : IsPrimitiveRoot (69 : ZMod 631) 30 :=
  isPrimitiveRoot_of_forall (by norm_num) (by decide +kernel)

namespace IsSection

/-- The numbers of common neighbours for opposite shifts. -/
theorem count_symm (hS : IsSection π C S) (hC : TwoTransParts π A C) (hn : n = N * q)
    (hNq : N.Coprime q) (hq : q.Prime)
    (hcomm : ∀ w ∈ C, ∀ x, w.1 (x + N) = w.1 x + N) {d v : ZMod n} (hd : d ∈ S) (hv : π v = 0) :
    sectionCount S (d + -v) = sectionCount S (d + v) := by
  rw [← hS.count_neg (d + v), neg_add]
  exact hS.common_eq hC hn hNq hq hcomm hd (hS.neg d hd) (by rw [map_neg, hv, neg_zero])

/-! ### 30 blocks of 7 notes, 70 triples -/

/-- The condition on the multiplicities, `N = 30`. -/
theorem twoEigen_thirty {π : ZMod n →+* ZMod 30} (hS : IsSection π C S) (hC : TwoTransParts π A C)
    (hn : n = 30 * 7) (hcomm : ∀ w ∈ C, ∀ x, w.1 (x + (30 : ℕ)) = w.1 x + (30 : ℕ))
    (ρ : ZMod n →+* ZMod 7) {e : ZMod 7 → ZMod n} (he1 : ∀ t, π (e t) = 0)
    (he2 : ∀ t, ρ (e t) = t) (he3 : ∀ t, e (-t) = -e t) {d₀ : ZMod n} (hd₀ : d₀ ∈ S)
    (p z : ℕ) [Fact p.Prime] (hz : (z : ZMod p) ^ 7 = 1) {η : ZMod p} (hη : IsPrimitiveRoot η 30) :
    twoEigen 30 p (lam30 p z (sectionCount S (d₀ + e 1)) (sectionCount S (d₀ + e 2))
      (sectionCount S (d₀ + e 3))) = true := by
  have h7 : Nat.Prime 7 := by norm_num
  obtain ⟨T, h0, -, hT⟩ := hS.exists_conv_self hC hn (by norm_num) h7 hcomm ρ
    (AddChar.zmodChar 7 hz) he1 he2 hd₀
  have hsum := hS.sum_count hn (by norm_num) ρ he1 he2 hd₀
  have hsy : ∀ t, sectionCount S (d₀ + e (-t)) = sectionCount S (d₀ + e t) := fun t => by
    rw [he3, hS.count_symm hC hn (by norm_num) h7 hcomm hd₀ (he1 t)]
  have h4 : sectionCount S (d₀ + e 4) = sectionCount S (d₀ + e 3) := hsy 3
  have h5 : sectionCount S (d₀ + e 5) = sectionCount S (d₀ + e 2) := hsy 2
  have h6 : sectionCount S (d₀ + e 6) = sectionCount S (d₀ + e 1) := hsy 1
  have hs7 : ∀ {M : Type} [AddCommMonoid M] (f : ZMod 7 → M),
      ∑ t, f t = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := fun f => Fin.sum_univ_seven f
  rw [hs7, h4, h5, h6] at hsum
  refine twoEigen_of_conv_self hη h0 fun r => (hT r).trans ?_
  congr 2
  rw [hs7, h4, h5, h6, lam30, ZMod.natCast_mod,
    show 28 - 2 * (sectionCount S (d₀ + e 1) + sectionCount S (d₀ + e 2) +
      sectionCount S (d₀ + e 3)) = sectionCount S (d₀ + e 0) by omega]
  push_cast [ZMod.natCast_mod]
  simp only [AddChar.zmodChar_apply]
  have e0 : (0 : ZMod 7).val = 0 := rfl
  have e1 : (1 : ZMod 7).val = 1 := rfl
  have e2 : (2 : ZMod 7).val = 2 := rfl
  have e3 : (3 : ZMod 7).val = 3 := rfl
  have e4 : (4 : ZMod 7).val = 4 := rfl
  have e5 : (5 : ZMod 7).val = 5 := rfl
  have e6 : (6 : ZMod 7).val = 6 := rfl
  rw [e0, e1, e2, e3, e4, e5, e6]
  ring

/-- The condition on the multiplicities, `N = 70`. -/
theorem twoEigen_seventy {π : ZMod n →+* ZMod 70} (hS : IsSection π C S)
    (hC : TwoTransParts π A C)
    (hn : n = 70 * 3) (hcomm : ∀ w ∈ C, ∀ x, w.1 (x + (70 : ℕ)) = w.1 x + (70 : ℕ))
    (ρ : ZMod n →+* ZMod 3) {e : ZMod 3 → ZMod n} (he1 : ∀ t, π (e t) = 0)
    (he2 : ∀ t, ρ (e t) = t) (he3 : ∀ t, e (-t) = -e t) {d₀ : ZMod n} (hd₀ : d₀ ∈ S)
    (p z : ℕ) [Fact p.Prime] (hz : (z : ZMod p) ^ 3 = 1) {η : ZMod p} (hη : IsPrimitiveRoot η 70) :
    twoEigen 70 p (lam70 p z (sectionCount S (d₀ + e 1))) = true := by
  have h3 : Nat.Prime 3 := by norm_num
  obtain ⟨T, h0, -, hT⟩ := hS.exists_conv_self hC hn (by norm_num) h3 hcomm ρ
    (AddChar.zmodChar 3 hz) he1 he2 hd₀
  have hsum := hS.sum_count hn (by norm_num) ρ he1 he2 hd₀
  have h2 : sectionCount S (d₀ + e 2) = sectionCount S (d₀ + e 1) := by
    rw [show (2 : ZMod 3) = -1 by decide, he3,
      hS.count_symm hC hn (by norm_num) h3 hcomm hd₀ (he1 1)]
  have hs3 : ∀ {M : Type} [AddCommMonoid M] (f : ZMod 3 → M),
      ∑ t, f t = f 0 + f 1 + f 2 := fun f => Fin.sum_univ_three f
  rw [hs3, h2] at hsum
  refine twoEigen_of_conv_self hη h0 fun r => (hT r).trans ?_
  congr 2
  rw [hs3, h2, lam70, ZMod.natCast_mod,
    show 68 - 2 * sectionCount S (d₀ + e 1) = sectionCount S (d₀ + e 0) by omega]
  push_cast [ZMod.natCast_mod]
  simp only [AddChar.zmodChar_apply]
  have e0 : (0 : ZMod 3).val = 0 := rfl
  have e1 : (1 : ZMod 3).val = 1 := rfl
  have e2 : (2 : ZMod 3).val = 2 := rfl
  rw [e0, e1, e2]
  ring

/-- **70 triples**: no common neighbours for the shifts other than 0. -/
theorem count_eq_zero_seventy {π : ZMod n →+* ZMod 70} (hS : IsSection π C S)
    (hC : TwoTransParts π A C) (hn : n = 70 * 3)
    (hcomm : ∀ w ∈ C, ∀ x, w.1 (x + (70 : ℕ)) = w.1 x + (70 : ℕ)) :
    ∀ d ∈ S, ∀ v, π v = 0 → v ≠ 0 → sectionCount S (d + v) = 0 := by
  intro d₀ hd₀ v hv hv0
  let ρ : ZMod n →+* ZMod 3 := ZMod.castHom ⟨70, by rw [hn, mul_comm]⟩ _
  obtain ⟨e, he1, he2, he3, he0, hev⟩ := exists_kerCoord hn (by norm_num) π ρ
  have hsum := hS.sum_count hn (by norm_num) ρ he1 he2 hd₀
  have h2 : sectionCount S (d₀ + e 2) = sectionCount S (d₀ + e 1) := by
    rw [show (2 : ZMod 3) = -1 by decide, he3,
      hS.count_symm hC hn (by norm_num) Nat.prime_three hcomm hd₀ (he1 1)]
  have hs3 : ∀ f : ZMod 3 → ℕ, ∑ t, f t = f 0 + f 1 + f 2 := fun f => Fin.sum_univ_three f
  rw [hs3, h2] at hsum
  have key := fun p z [Fact p.Prime] hz η hη =>
    hS.twoEigen_seventy hC hn hcomm ρ he1 he2 he3 hd₀ p z hz (η := η) hη
  have : Fact (Nat.Prime 211) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 421) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 631) := ⟨by norm_num⟩
  have h1 := eq_zero_of_two_eigenvalues_seventy ⟨sectionCount S (d₀ + e 1), by omega⟩
    (key 211 14 pow_211_14 8 prim_211_8)
    (key 421 20 pow_421_20 7 prim_421_7)
    (key 631 43 pow_631_43 6 prim_631_6)
  have h1 : sectionCount S (d₀ + e 1) = 0 := congrArg Fin.val h1
  have h4 : ∀ t : ZMod 3, t ≠ 0 → sectionCount S (d₀ + e t) = 0 := fun t ht => by
    have : t = 1 ∨ t = 2 := by revert t; decide
    rcases this with rfl | rfl
    · exact h1
    · rw [h2, h1]
  rw [← hev v hv]
  exact h4 _ fun h => hv0 (by rw [← hev v hv, h, he0])

/-- **30 blocks of 7 notes**: no common neighbours for the shifts other than 0. -/
theorem count_eq_zero_thirty {π : ZMod n →+* ZMod 30} (hS : IsSection π C S)
    (hC : TwoTransParts π A C) (hn : n = 30 * 7)
    (hcomm : ∀ w ∈ C, ∀ x, w.1 (x + (30 : ℕ)) = w.1 x + (30 : ℕ)) :
    ∀ d ∈ S, ∀ v, π v = 0 → v ≠ 0 → sectionCount S (d + v) = 0 := by
  intro d₀ hd₀ v hv hv0
  have h7 : Nat.Prime 7 := by norm_num
  let ρ : ZMod n →+* ZMod 7 := ZMod.castHom ⟨30, by rw [hn, mul_comm]⟩ _
  obtain ⟨e, he1, he2, he3, he0, hev⟩ := exists_kerCoord hn (by norm_num) π ρ
  have hsum := hS.sum_count hn (by norm_num) ρ he1 he2 hd₀
  have hsy : ∀ t, sectionCount S (d₀ + e (-t)) = sectionCount S (d₀ + e t) := fun t => by
    rw [he3, hS.count_symm hC hn (by norm_num) h7 hcomm hd₀ (he1 t)]
  have h4 : sectionCount S (d₀ + e 4) = sectionCount S (d₀ + e 3) := hsy 3
  have h5 : sectionCount S (d₀ + e 5) = sectionCount S (d₀ + e 2) := hsy 2
  have h6 : sectionCount S (d₀ + e 6) = sectionCount S (d₀ + e 1) := hsy 1
  have hs7 : ∀ f : ZMod 7 → ℕ, ∑ t, f t = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 :=
    fun f => Fin.sum_univ_seven f
  rw [hs7, h4, h5, h6] at hsum
  have key := fun p z [Fact p.Prime] hz η hη =>
    hS.twoEigen_thirty hC hn hcomm ρ he1 he2 he3 hd₀ p z hz (η := η) hη
  have : Fact (Nat.Prime 211) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 421) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 631) := ⟨by norm_num⟩
  obtain ⟨h1, h2, h3⟩ := eq_zero_of_two_eigenvalues_thirty ⟨sectionCount S (d₀ + e 1), by omega⟩
    ⟨sectionCount S (d₀ + e 2), by omega⟩ ⟨sectionCount S (d₀ + e 3), by omega⟩
    (by simp only; omega)
    (key 211 171 pow_211_171 10 prim_211_10)
    (key 421 370 pow_421_370 12 prim_421_12)
    (key 631 269 pow_631_269 69 prim_631_69)
  replace h1 : sectionCount S (d₀ + e 1) = 0 := congrArg Fin.val h1
  replace h2 : sectionCount S (d₀ + e 2) = 0 := congrArg Fin.val h2
  replace h3 : sectionCount S (d₀ + e 3) = 0 := congrArg Fin.val h3
  have h8 : ∀ t : ZMod 7, t ≠ 0 → sectionCount S (d₀ + e t) = 0 := fun t ht => by
    have : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by revert t; decide
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rw [← hev v hv]
  exact h8 _ fun h => hv0 (by rw [← hev v hv, h, he0])

/-! ### 105 pairs -/

/-- The opposite section, for pairs. -/
theorem add_half {π : ZMod n →+* ZMod N} (hS : IsSection π C S) (hn : n = N * 2)
    (hcomm : ∀ w ∈ C, ∀ x, w.1 (x + N) = w.1 x + N) :
    IsSection π C (univ.filter fun d => d + (N : ZMod n) ∈ S) := by
  have h2 : (N : ZMod n) + N = 0 := by
    rw [← Nat.cast_add, ← mul_two, ← hn, ZMod.natCast_self]
  have hπ : ∀ d, π (d + N) = π d := fun d => by
    rw [map_add, map_natCast, ZMod.natCast_self, add_zero]
  constructor
  · intro d hd
    rw [← hπ]
    exact hS.ne _ (mem_filter.1 hd).2
  · intro r hr
    obtain ⟨d, hd, h⟩ := hS.exists_mem r hr
    exact ⟨d + N, by simpa [add_assoc, h2] using hd, by rw [hπ, h]⟩
  · intro d hd d' hd' h
    exact add_right_cancel (hS.eq _ (mem_filter.1 hd).2 _ (mem_filter.1 hd').2 (by rw [hπ, hπ, h]))
  · intro d hd
    have h1 := hS.neg _ (mem_filter.1 hd).2
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rwa [show -(d + (N : ZMod n)) = -d + N by linear_combination -h2] at h1
  · intro w hw x y
    have h1 := hS.keep w hw x (y + N)
    rw [hcomm w hw] at h1
    simp only [mem_filter, mem_univ, true_and]
    rwa [show y + N - x = y - x + N by ring, show w.1 y + N - w.1 x = w.1 y - w.1 x + N by ring]
      at h1

omit [NeZero n] in
/-- The sums over the classes of a quotient keep the equation of a function with two
eigenvalues. -/
theorem _root_.ZMod.sum_conv_push {M : ℕ} [NeZero N] [NeZero M] (ψ : ZMod N →+* ZMod M)
    {R : Type*} [CommRing R] {T : ZMod N → R} {k l : R}
    (hT : ∀ r, ∑ x, T x * T (r - x) = (if r = 0 then k else 0) + l * T r) (i : ZMod M) :
    ∑ x, (∑ r with ψ r = x, T r) * (∑ r with ψ r = i - x, T r) =
      (if i = 0 then k else 0) + l * ∑ r with ψ r = i, T r := by
  classical
  have h1 : ∑ r with ψ r = i, ∑ x, T x * T (r - x) =
      ∑ x, T x * ∑ r with ψ r = i - ψ x, T r := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum]
    congr 1
    refine sum_equiv (Equiv.subRight x) (fun r => ?_) fun r _ => rfl
    simp
  have h2 : ∑ x, (∑ r with ψ r = x, T r) * (∑ r with ψ r = i - x, T r) =
      ∑ x, T x * ∑ r with ψ r = i - ψ x, T r := by
    rw [← sum_fiberwise univ ψ]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun r hr => by rw [(mem_filter.1 hr).2]
  rw [h2, ← h1]
  simp_rw [hT, sum_add_distrib, ← mul_sum]
  congr 1
  rw [sum_ite_eq' (univ.filter fun r => ψ r = i)]
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  simp [eq_comm]

/-- **105 pairs**: for `S` or the opposite section, no common neighbours for the shift by 105. -/
theorem count_eq_zero_pairs {π : ZMod n →+* ZMod 105} (hS : IsSection π C S)
    (hC : TwoTransParts π A C) (hn : n = 105 * 2)
    (hcomm : ∀ w ∈ C, ∀ x, w.1 (x + (105 : ℕ)) = w.1 x + (105 : ℕ)) :
    ∃ S', IsSection π C S' ∧ ∀ d ∈ S', ∀ v, π v = 0 → v ≠ 0 → sectionCount S' (d + v) = 0 := by
  classical
  obtain ⟨d₀, hd₀, -⟩ := hS.exists_mem 1 (by decide)
  let ρ : ZMod n →+* ZMod 2 := ZMod.castHom ⟨105, by rw [hn, mul_comm]⟩ _
  obtain ⟨e, he1, he2, he3, he0, hev⟩ := exists_kerCoord hn (by norm_num) π ρ
  have hsum := hS.sum_count hn (by norm_num) ρ he1 he2 hd₀
  have hs2 : ∀ {M : Type} [AddCommMonoid M] (f : ZMod 2 → M), ∑ t, f t = f 0 + f 1 :=
    fun f => Fin.sum_univ_two f
  rw [hs2] at hsum
  set c0 := sectionCount S (d₀ + e 0) with hc0
  set c1 := sectionCount S (d₀ + e 1) with hc1
  -- the shift
  have hv1 : ∀ v, π v = 0 → v ≠ 0 → v = e 1 := fun v hv hv0 => by
    rw [← hev v hv]
    congr 1
    have h1 : ρ v ≠ 0 := fun h => hv0 (by rw [← hev v hv, h, he0])
    revert h1; generalize ρ v = t; revert t; decide
  have hN : ((105 : ℕ) : ZMod n) = e 1 := hv1 _ (by rw [map_natCast]; rfl) fun h => by
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).1 h)
    omega
  -- the function on the classes
  obtain ⟨T, hT0, hTd, hT⟩ := hS.exists_conv_self hC hn (by norm_num) Nat.prime_two hcomm ρ
    (AddChar.zmodChar 2 (ζ := (-1 : ℤ)) (by norm_num)) he1 he2 hd₀
  have hl : (∑ t, (sectionCount S (d₀ + e t) : ℤ) * AddChar.zmodChar 2 (ζ := (-1 : ℤ))
      (by norm_num) t) = c0 - c1 := by
    rw [hs2]
    simp only [AddChar.zmodChar_apply]
    rw [show (0 : ZMod 2).val = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl]
    ring
  simp only [hl] at hT
  have hT1 : ∀ r, r ≠ 0 → T r = 1 ∨ T r = -1 := fun r hr => by
    obtain ⟨d, hd, rfl⟩ := hS.exists_mem r hr
    rw [hTd d hd, AddChar.zmodChar_apply]
    exact neg_one_pow_eq_or ℤ _
  have hTn : ∀ r, T (-r) = T r := fun r => by
    by_cases hr : r = 0
    · rw [hr, neg_zero]
    · obtain ⟨d, hd, rfl⟩ := hS.exists_mem r hr
      rw [← map_neg, hTd d hd, hTd _ (hS.neg d hd), map_neg,
        show ∀ t : ZMod 2, -t = t by decide]
  -- the sum
  set l : ℤ := c0 - c1 with hl'
  have hs : (∑ r, T r) * ∑ r, T r = 104 + l * ∑ r, T r := by
    have h1 := ZMod.sum_conv_push (ZMod.castHom (one_dvd _) (ZMod 1)) hT 0
    have h2 : ∀ i : ZMod 1, (univ.filter fun r : ZMod 105 =>
        ZMod.castHom (one_dvd _) (ZMod 1) r = i) = univ :=
      fun i => filter_true_of_mem fun _ _ => Subsingleton.elim _ _
    simp only [h2] at h1
    simp only [Fintype.sum_subsingleton _ (0 : ZMod 1), ite_true] at h1
    exact h1
  have hl5 : l = 103 ∨ l = -103 ∨ l = 5 ∨ l = -5 := by
    generalize ∑ r, T r = s at hs
    have h1 : s * (s - l) = 104 := by linear_combination hs
    have h2 : s.natAbs ∈ Nat.divisors 104 := by
      rw [Nat.mem_divisors]
      exact ⟨Int.natAbs_dvd_natAbs.2 (Dvd.intro _ h1), by norm_num⟩
    rw [show Nat.divisors 104 = {1, 2, 4, 8, 13, 26, 52, 104} by decide +kernel] at h2
    simp only [mem_insert, mem_singleton] at h2
    have h3 : c0 + c1 = 103 := hsum
    rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
      rcases Int.natAbs_eq s with h4 | h4 <;> rw [h2] at h4 <;> subst h4 <;> omega
  -- the sums over the classes modulo 5
  have hno : l ≠ 5 ∧ l ≠ -5 := by
    let ψ : ZMod 105 →+* ZMod 5 := ZMod.castHom (by norm_num) _
    let t : ZMod 5 → ℤ := fun i => ∑ r with ψ r = i, T r
    have h1 : ∀ i, ∑ x, t x * t (i - x) = (if i = 0 then ((105 - 1 : ℕ) : ℤ) else 0) + l * t i :=
      ZMod.sum_conv_push ψ hT
    have htn : ∀ i, t (-i) = t i := fun i => by
      refine sum_equiv (Equiv.neg _) (fun r => ?_) fun r _ => (hTn r).symm
      simp [neg_eq_iff_eq_neg]
    have h4 : t 4 = t 1 := htn 1
    have h3 : t 3 = t 2 := htn 2
    have hcard : ∀ i, #(univ.filter fun r => ψ r = i) = 21 := card_class (by norm_num)
    have hbd : ∀ i, |t i| ≤ 21 := fun i => by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_card_nsmul _ _ 1 fun r _ => ?_).trans (by rw [hcard]; norm_num)
      by_cases hr : r = 0
      · rw [hr, hT0]; norm_num
      · rcases hT1 r hr with h | h <;> rw [h] <;> norm_num
    have hodd : ∀ i, i ≠ 0 → t i % 2 = 1 := fun i hi => by
      have h5 : ((t i : ℤ) : ZMod 2) = 1 := by
        simp only [t]
        rw [Int.cast_sum, sum_congr rfl fun r hr => (?_ : ((T r : ℤ) : ZMod 2) = 1), sum_const,
          hcard]
        · decide
        · have hr0 : r ≠ 0 := by
            rintro rfl
            exact hi (by rw [← (mem_filter.1 hr).2, map_zero])
          rcases hT1 r hr0 with h | h <;> rw [h] <;> decide
      have h6 : ((t i - 1 : ℤ) : ZMod 2) = 0 := by rw [Int.cast_sub, h5, Int.cast_one, sub_self]
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h6
      omega
    have e0 : t 0 * t 0 + t 1 * t 4 + t 2 * t 3 + t 3 * t 2 + t 4 * t 1 = 104 + l * t 0 :=
      (Fin.sum_univ_five fun x : ZMod 5 => t x * t (0 - x)).symm.trans (h1 0)
    have e1 : t 0 * t 1 + t 1 * t 0 + t 2 * t 4 + t 3 * t 3 + t 4 * t 2 = 0 + l * t 1 :=
      (Fin.sum_univ_five fun x : ZMod 5 => t x * t (1 - x)).symm.trans (h1 1)
    have e2 : t 0 * t 2 + t 1 * t 1 + t 2 * t 0 + t 3 * t 4 + t 4 * t 3 = 0 + l * t 2 :=
      (Fin.sum_univ_five fun x : ZMod 5 => t x * t (2 - x)).symm.trans (h1 2)
    rw [h4, h3] at e0 e1 e2
    have b0 := abs_le.1 (hbd 0)
    have b1 := abs_le.1 (hbd 1)
    have b2 := abs_le.1 (hbd 2)
    have o1 := hodd 1 (by decide)
    have o2 := hodd 2 (by decide)
    have key : ∀ x y z : ℤ, -21 ≤ x ∧ x ≤ 21 → -21 ≤ y ∧ y ≤ 21 → -21 ≤ z ∧ z ≤ 21 → y % 2 = 1 →
        z % 2 = 1 → sumsFive x y z = false := by
      intro x y z hx hy hz hy2 hz2
      have := sumsFive_eq_false ⟨(x + 21).toNat, by omega⟩ ⟨((y + 21) / 2).toNat, by omega⟩
        ⟨((z + 21) / 2).toNat, by omega⟩
      convert this using 2 <;> simp only <;> omega
    constructor
    · intro h
      rw [h] at e0 e1 e2
      refine absurd (key _ _ _ b0 b1 b2 o1 o2) ?_
      rw [Bool.not_eq_false]
      simp only [sumsFive, Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨by linear_combination e0, by linear_combination e1⟩, by linear_combination e2⟩
    · intro h
      rw [h] at e0 e1 e2
      refine absurd (key (-t 0) (-t 1) (-t 2) (by omega) (by omega) (by omega) (by omega)
        (by omega)) ?_
      rw [Bool.not_eq_false]
      simp only [sumsFive, Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨by linear_combination e0, by linear_combination e1⟩, by linear_combination e2⟩
  have h3 : c0 + c1 = 103 := hsum
  rcases hl5 with h | h | h | h
  · refine ⟨S, hS, fun d hd v hv hv0 => ?_⟩
    rw [hS.common_eq hC hn (by norm_num) Nat.prime_two hcomm hd hd₀ hv, hv1 v hv hv0, ← hc1]
    omega
  · -- the opposite section
    have hS' := hS.add_half hn hcomm
    refine ⟨_, hS', fun d hd v hv hv0 => ?_⟩
    have h22 : e 1 + e 1 = 0 := by
      rw [← hN, ← Nat.cast_add, show 105 + 105 = n by omega, ZMod.natCast_self]
    have hd' : d + e 1 ∈ S := by rw [← hN]; exact (mem_filter.1 hd).2
    have h5 : sectionCount (univ.filter fun d => d + ((105 : ℕ) : ZMod n) ∈ S) (d + v) =
        sectionCount S (d + v) := by
      refine card_equiv (Equiv.addRight (e 1)) fun z => ?_
      simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight, hN]
      refine and_congr_right fun _ => iff_of_eq ?_
      congr 1
      linear_combination h22
    have h6 := hS.common_eq hC hn (by norm_num) Nat.prime_two hcomm hd' hd₀ (map_zero π)
    rw [h5, hv1 v hv hv0, ← add_zero (d + e 1), h6, ← he0, ← hc0]
    omega
  · exact absurd h hno.1
  · exact absurd h hno.2

end IsSection

end OrbitCover.Squarefree
