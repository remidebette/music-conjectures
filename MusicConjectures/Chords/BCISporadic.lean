module

public import MusicConjectures.Chords.BCIAlternating
public import MusicConjectures.Chords.BCICyclicStepTwelve
public import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.Sporadic.Order
import all TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.Sporadic.Order

/-!
# The statement on one simple group: the sporadic groups

`BCIAlternating` leaves two families of simple groups. Here the statement `SimplePrimeOnce T n` is
proved for the 26 sporadic groups (`simplePrimeOnce_sporadic`), from two facts on finite groups that
are hypotheses, never axioms:

* `SporadicOrders`: the orders of the 26 groups that Tau Ceti presents are the ones of its table, and
  each has at most twice as many automorphisms. The Lean proof of the classification by Axiom Math
  (AxiomMath/CFSG) has both facts (`sporadicOrdersTable_holds`, `sporadicOuterLeTwo_holds`).
* `SporadicOrderBound`: a 2-transitive group on `n` points, with one of eleven sporadic groups
  (`boundedSporadic`) as normal subgroup, contains the even permutations, or `n` is 11, 12, 23 or 24,
  or its order is at most `n (n - 1) (n - 2) (n - 4) ⋯ (n - 2 ^ k)`, for `2 ^ (k + 1) ≤ n`. This is a
  part of A. Maróti, *On the orders of primitive groups*, J. Algebra 258 (2002), 631–640, Theorem 1.1
  (`TwoTransitiveOrderBound` is its 2-transitive case). M. JafariRaviz has a Lean proof of that
  theorem from the classification (mahdi-jfri/MarotiOrdersOfPrimitiveGroups), and his part on the
  sporadic groups does not need the classification.

*Proof.* Let `G` be 2-transitive on `n` points, with `T` as normal subgroup with trivial centraliser.
Its order divides twice the order of `T`. If each prime `r` of `n` divides it twice, `n` divides
`60060 = 4 · 3 · 5 · 7 · 11 · 13`, as the larger primes divide the orders of the table only once. Also
`n (n - 1)` divides twice the order of `T`, this order divides `n!`, and for the eleven groups it is
at most the bound. Among the 96 divisors only `n = 12` is left, for the Mathieu groups `M11` and
`M12`.

On 12 points no list is needed (`primitivePrimeOnce_twelve`): a primitive group with a full cycle
contains the even permutations, or 9 does not divide its order. For if 9 divides it, the stabiliser of
a point has an element of order 3, which fixes at least three points, and
`eq_top_of_two_pretransitive_twelve` applies.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

/-- The orders of the sporadic groups, and of their groups of automorphisms (a hypothesis). -/
def SporadicOrders : Prop :=
  ∀ s : TauCeti.SporadicName, Nat.card s.Group = TauCeti.sporadicOrder s ∧
    Nat.card (MulAut s.Group) ∣ 2 * TauCeti.sporadicOrder s

/-- The bound `n (n - 1) (n - 2) (n - 4) ⋯` of A. Maróti. -/
def orderBound (n : ℕ) : ℕ := n * ∏ i ∈ Finset.range (Nat.log 2 n), (n - 2 ^ i)

/-- The order of a 2-transitive group that does not contain the even permutations is at most
`orderBound n`, but for the degrees 11, 12, 23 and 24 of four Mathieu groups (a hypothesis). -/
def TwoTransitiveOrderBound : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (G : Subgroup (Equiv.Perm X)),
    MulAction.IsMultiplyPretransitive G X 2 → alternatingGroup X ≤ G ∨
      Nat.card X ∈ [11, 12, 23, 24] ∨ Nat.card G ≤ orderBound (Nat.card X)

/-- The sporadic groups for which a bound on the order of a 2-transitive group is needed: for the
others, the order does not divide `n!`. -/
def boundedSporadic : List TauCeti.SporadicName :=
  [.J2, .HS, .McL, .He, .Ru, .Th, .Co1, .J4, .Fi24Prime, .B, .M]

/-- `TwoTransitiveOrderBound` for the groups with a sporadic normal subgroup of `boundedSporadic`
with trivial centraliser (a hypothesis). -/
def SporadicOrderBound : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (G : Subgroup (Equiv.Perm X)) (S : Subgroup G),
    MulAction.IsMultiplyPretransitive G X 2 → S.Normal → Subgroup.centralizer (S : Set G) = ⊥ →
      ∀ s ∈ boundedSporadic, Nonempty (S ≃* s.Group) → alternatingGroup X ≤ G ∨
        Nat.card X ∈ [11, 12, 23, 24] ∨ Nat.card G ≤ orderBound (Nat.card X)

theorem TwoTransitiveOrderBound.sporadicOrderBound (h : TwoTransitiveOrderBound) :
    SporadicOrderBound :=
  fun X _ _ G _ h2 _ _ _ _ _ => h X G h2

/-- The order of a 2-transitive group on `n` points is a multiple of `n (n - 1)`. -/
theorem mul_pred_dvd_card {X : Type*} [Finite X] [Nontrivial X] {G : Subgroup (Equiv.Perm X)}
    (h2 : MulAction.IsMultiplyPretransitive G X 2) :
    Nat.card X * (Nat.card X - 1) ∣ Nat.card G := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have h1 := MulAction.IsMultiplyPretransitive.index_of_fixingSubgroup_eq (G := G) {x, y}
    (by rwa [Set.ncard_pair hxy])
  rw [Set.ncard_pair hxy, Nat.choose_two_right, Nat.factorial_two,
    Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd] at h1
  exact h1 ▸ Subgroup.index_dvd_card _

/-- **On 12 points**, a primitive group with a full cycle contains the even permutations, or 9 does
not divide its order. -/
theorem primitivePrimeOnce_twelve : PrimitivePrimeOnce 12 := by
  intro X _ _ G hG ⟨c, hcG, h⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact .inl fun g _ => Subsingleton.elim 1 g ▸ one_mem G
  by_cases h9 : 3 ^ 2 ∣ Nat.card G
  swap
  · exact .inr ⟨3, Nat.prime_three, by norm_num, h9⟩
  have hcard := h.card_eq
  have h2 : MulAction.IsMultiplyPretransitive G X 2 :=
    two_pretransitive_of_isFullCycle h hcG (by norm_num) (by norm_num)
  have hF : Fintype.card X = 12 := Nat.card_eq_fintype_card.symm.trans hcard
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨x0⟩ := hX
  have := MulAction.isPretransitive_of_is_two_pretransitive (G := G) (α := X)
  -- an element of order 3 that fixes `x0`
  have h3 : 3 ∣ Nat.card (MulAction.stabilizer G x0) := by
    have h4 := (MulAction.stabilizer G x0).card_mul_index
    rw [MulAction.index_stabilizer_of_transitive, hcard] at h4
    rw [← h4] at h9
    omega
  obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' 3 h3
  have hv' : orderOf v.1.1 = 3 := by rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hv]
  have hv0 : v.1.1 x0 = x0 := v.2
  -- it fixes at least three points
  have h5 := Equiv.Perm.card_fixedPoints_modEq (p := 3) (n := 1) (f := v.1.1)
    (by rw [pow_one, ← hv', Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl)
  have h6 : 2 < Fintype.card (Function.fixedPoints v.1.1) := by
    have : 0 < Fintype.card (Function.fixedPoints v.1.1) := Fintype.card_pos_iff.2 ⟨⟨x0, hv0⟩⟩
    rw [hF] at h5
    have h7 : 12 % 3 = Fintype.card (Function.fixedPoints v.1.1) % 3 := h5
    omega
  obtain ⟨a, b, d, hab, had, hbd⟩ := Fintype.two_lt_card_iff.1 h6
  refine .inl ((eq_top_of_two_pretransitive_twelve hcard hcG
    (h.sign_pow (k := 1) (by decide) odd_one ▸ by rw [pow_one]) v.1.2
    (by rw [← hv', pow_orderOf_eq_one]) (fun h8 => ?_) (fun h8 => hab (Subtype.ext h8.symm))
    (fun h8 => had (Subtype.ext h8.symm)) (fun h8 => hbd (Subtype.ext h8)) a.2 b.2 d.2) ▸ le_top)
  rw [h8, orderOf_one] at hv'
  omega

/-- The primes that divide twice the order of a sporadic group more than once are at most 13. -/
theorem dvd_of_sq_dvd_sporadicOrder {r : ℕ} (hr : r.Prime) (s : TauCeti.SporadicName)
    (h : r ^ 2 ∣ 2 * TauCeti.sporadicOrder s) : r ∣ 30030 := by
  have h1 : ∀ s, 2 * TauCeti.sporadicOrder s ∣
      30030 ^ 47 * (17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 59 * 67 * 71) := by decide +kernel
  by_contra h2
  have h3 := (((Nat.Prime.coprime_iff_not_dvd hr).2 h2).pow 2 47).dvd_of_dvd_mul_left
    (h.trans (h1 s))
  have h4 : Squarefree (17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 59 * 67 * 71) := by
    simp only [Nat.squarefree_mul_iff]
    refine ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
      ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    all_goals first | norm_num; done | exact (Nat.Prime.prime (by norm_num)).squarefree
  exact hr.not_isUnit (h4 r (sq r ▸ h3))

/-- The arithmetic of the sporadic groups. -/
theorem sporadic_check : ∀ a ∈ [1, 2, 4], ∀ b ∈ [1, 3], ∀ c ∈ [1, 5], ∀ d ∈ [1, 7], ∀ e ∈ [1, 11],
    ∀ f ∈ [1, 13], ∀ s : TauCeti.SporadicName, a * b * c * d * e * f ≤ 4 ∨
      a * b * c * d * e * f ∈ [5, 7, 11, 12, 13] ∨
      ¬ a * b * c * d * e * f * (a * b * c * d * e * f - 1) ∣ 2 * TauCeti.sporadicOrder s ∨
      (s ∈ boundedSporadic ∧ orderBound (a * b * c * d * e * f) < TauCeti.sporadicOrder s) ∨
      (∃ r ∈ [2, 3, 5, 7, 11, 13], r ∣ a * b * c * d * e * f ∧
        ¬ r ^ 2 ∣ 2 * TauCeti.sporadicOrder s) ∨
      ¬ TauCeti.sporadicOrder s ∣ (a * b * c * d * e * f).factorial := by
  decide +kernel

/-- **The statement on the sporadic groups**, given their orders and, for eleven of them, the bound of
A. Maróti. -/
theorem simplePrimeOnce_sporadic (hO : SporadicOrders) (hB : SporadicOrderBound) {n : ℕ}
    (hn : AlmostSquarefree n) (hnp : ¬ n.Prime) (h4 : 4 < n) (s : TauCeti.SporadicName) :
    SimplePrimeOnce s.Group n := by
  intro X _ _ G S h2 hc hS hcent ⟨e⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact .inl fun g _ => Subsingleton.elim 1 g ▸ one_mem G
  have hcard : Nat.card X = n := hc.elim fun c hc => hc.2.card_eq
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  by_cases h12 : n = 12
  · subst h12
    exact primitivePrimeOnce_twelve X G (MulAction.isPreprimitive_of_is_two_pretransitive h2) hc
  by_contra! hcon
  obtain ⟨hA, hsq⟩ := hcon
  -- the order of `G`
  obtain ⟨φ, hφ, -⟩ := exists_hom_mulAut S hcent e
  have : Finite (MulAut s.Group) := by
    have : Finite s.Group := Finite.of_equiv S e.toEquiv
    exact Finite.of_injective _ (DFunLike.coe_injective (F := MulAut s.Group))
  have hG := ((Nat.card_congr (φ.ofInjective hφ).toEquiv ▸
    φ.range.card_subgroup_dvd_card).trans (hO s).2 : Nat.card G ∣ _)
  have hfac : TauCeti.sporadicOrder s ∣ n.factorial := by
    rw [← (hO s).1, ← Nat.card_congr e.toEquiv, ← hcard, ← Nat.card_perm]
    exact S.card_subgroup_dvd_card.trans G.card_subgroup_dvd_card
  have hle : s ∈ boundedSporadic → TauCeti.sporadicOrder s ≤ orderBound n := fun hs => by
    rw [← (hO s).1, ← Nat.card_congr e.toEquiv]
    refine (Nat.le_of_dvd Nat.card_pos S.card_subgroup_dvd_card).trans ?_
    rcases (hB X G S h2 hS hcent s hs ⟨e⟩).resolve_left hA with h | h
    · rw [hcard] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact absurd (by norm_num) hnp
      · exact absurd rfl h12
      · exact absurd (by norm_num) hnp
      · exact absurd (by norm_num) hn.1
    · rwa [hcard] at h
  have hr : ∀ r : ℕ, r.Prime → r ∣ n → r ^ 2 ∣ 2 * TauCeti.sporadicOrder s := fun r hr hrn =>
    (hsq r hr hrn).trans hG
  -- `n` is one of the 96 divisors of 60060
  have hdvd : n ∣ 4 * 3 * 5 * 7 * 11 * 13 := by
    refine (Nat.dvd_iff_prime_pow_dvd_dvd _ n).2 fun r k hrp hrk => ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have hrn : r ∣ n := (dvd_pow_self r hk.ne').trans hrk
    have h30 := dvd_of_sq_dvd_sporadicOrder hrp s (hr r hrp hrn)
    by_cases hr2 : r = 2
    · subst hr2
      have : k < 3 := not_le.1 fun h3 => hn.1 ((pow_dvd_pow 2 h3).trans hrk)
      exact (pow_dvd_pow 2 (by omega : k ≤ 2)).trans (by norm_num)
    · have : k < 2 := not_le.1 fun h3 => hn.2 r hrp hr2
        ((by simpa [sq] using pow_dvd_pow r h3 : r * r ∣ r ^ k).trans hrk)
      obtain rfl : k = 1 := by omega
      rw [pow_one]
      exact h30.trans (by norm_num)
  have hlist : ∃ a ∈ [1, 2, 4], ∃ b ∈ [1, 3], ∃ c ∈ [1, 5], ∃ d ∈ [1, 7], ∃ e ∈ [1, 11],
      ∃ f ∈ [1, 13], n = a * b * c * d * e * f := by
    have hsplit : ∀ {p m k : ℕ}, p.Prime → k ∣ m * p → ∃ a b, a ∣ m ∧ b ∈ [1, p] ∧ k = a * b := by
      intro p m k hp hk
      obtain ⟨a, b, ha, hb, rfl⟩ := (Nat.dvd_mul).1 hk
      exact ⟨a, b, ha, by simpa using (Nat.dvd_prime hp).1 hb, rfl⟩
    obtain ⟨m5, f, h5, hf, rfl⟩ := hsplit (by norm_num) hdvd
    obtain ⟨m4, e, h4', he, rfl⟩ := hsplit (by norm_num) h5
    obtain ⟨m3, d, h3, hd, rfl⟩ := hsplit (by norm_num) h4'
    obtain ⟨m2, c, h2', hc', rfl⟩ := hsplit (by norm_num) h3
    obtain ⟨a, b, ha, hb, rfl⟩ := hsplit (by norm_num) h2'
    refine ⟨a, ?_, b, hb, c, hc', d, hd, e, he, f, hf, rfl⟩
    have := Nat.le_of_dvd (by norm_num) ha
    interval_cases a <;> revert ha <;> decide
  obtain ⟨a, ha, b, hb, c, hc', d, hd, e, he, f, hf, hnf⟩ := hlist
  have h := sporadic_check a ha b hb c hc' d hd e he f hf s
  rw [← hnf] at h
  rcases h with h | h | h | ⟨hs, h⟩ | ⟨r, hr1, hrn, h⟩ | h
  · omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact h12 rfl | exact hnp (by norm_num)
  · have h3 := mul_pred_dvd_card h2
    rw [hcard] at h3
    exact h (h3.trans hG)
  · exact h.not_ge (hle hs)
  · refine h (hr r ?_ hrn)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1
    rcases hr1 with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · exact h hfac

/-- **The whole conjecture from the classification of finite simple groups, the orders of the
sporadic groups, the bound of A. Maróti and the statement on the simple groups of Lie type.** -/
theorem bciNoteClockConjecture_of_lie (hC : TauCeti.ClassificationStatement.{0})
    (hO : SporadicOrders) (hB : SporadicOrderBound)
    (hL : ∀ n, AlmostSquarefree n → ¬ n.Prime → 4 < n → ∀ i,
      SimplePrimeOnce (TauCeti.CFSGIndex.lie i).Group n) : BCINoteClockConjecture :=
  bciNoteClockConjecture_of_lie_of_sporadic hC hL fun _ hn hp h4 s =>
    simplePrimeOnce_sporadic hO hB hn hp h4 s

end OrbitCover.Squarefree
