module

public import MusicConjectures.Chords.BCISimpleGroups

/-!
# The statement on one simple group: what the order and the parity give

`BCISimpleGroups` proves the conjecture from the classification of finite simple groups and one
statement on each simple group `T`, `SimplePrimeOnce T n`: it is about the 2-transitive groups on
`n` points that have `T` as a normal subgroup and contain a full cycle. Three general facts.

* `simplePrimeOnce_of_prime_dvd_card`: `SimplePrimeOnce T n` holds if some prime `p` divides the
  order of `T`, with `n < 2 p`, and `n` is none of `p`, `p + 1`, `p + 2`. For then `n < p`, and no
  such action exists, or an element of order `p` is one cycle, that fixes at least 3 points, and a
  theorem of Jordan applies.
* `IsFullCycle.pow_notMem_of_simple`: if `n` is even, no odd power of a full cycle is in a simple
  subgroup that is not commutative. So for `n` even the full cycle is never in `T`.
* `IsFullCycle.odd_natCard_centralizer`: if `n = 2 m` with `m` odd, the elements of `T` that commute
  with `c ^ 2`, of order `m`, form a group of odd order. For `c ^ m` acts on this group, and an
  element of order 2 that it fixes would be a power of `c`, so `c ^ m` itself.

Jordan's theorem is Theorem 13.9 of H. Wielandt, *Finite Permutation Groups*, Academic Press, 1964
(`alternatingGroup_le_of_orderOf`).
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

/-- The statement on a simple group `T` holds for `n` points if a prime `p` divides the order of
`T`, with `n < 2 p` and `n` none of `p`, `p + 1`, `p + 2`. -/
theorem simplePrimeOnce_of_prime_dvd_card {T : Type} [Group T] {n p : ℕ} (hp : p.Prime)
    (hT : p ∣ Nat.card T) (h2 : n < 2 * p) (h0 : n ≠ p) (h1 : n ≠ p + 1) (h1' : n ≠ p + 2) :
    SimplePrimeOnce T n := by
  intro X _ _ G S hG ⟨c, _, h⟩ _ _ ⟨e⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact .inl fun g _ => Subsingleton.elim 1 g ▸ one_mem G
  have hpG : p ∣ Nat.card G := (Nat.card_congr e.toEquiv ▸ hT).trans S.card_subgroup_dvd_card
  have hle : p ≤ n := by
    have h3 := hpG.trans G.card_subgroup_dvd_card
    rw [Nat.card_perm, h.card_eq] at h3
    exact (hp.dvd_factorial).1 h3
  have : Fact p.Prime := ⟨hp⟩
  have := MulAction.isPretransitive_of_is_two_pretransitive (G := G) (α := X)
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hpG
  exact .inl (alternatingGroup_le_of_orderOf hp (by rw [h.card_eq]; omega) (h.card_eq ▸ h2) g.2
    (by rw [Subgroup.orderOf_coe, hg]))

/-- An odd power of a full cycle on an even number of points is an odd permutation. -/
theorem IsFullCycle.sign_pow {X : Type*} [Fintype X] [DecidableEq X] {n k : ℕ}
    {c : Equiv.Perm X} [Nontrivial X] (h : IsFullCycle n c) (hn : Even n) (hk : Odd k) :
    sign (c ^ k) = -1 := by
  have hs : ∀ x, c x ≠ x := fun x hx => by
    obtain ⟨y, hy⟩ := exists_ne x
    obtain ⟨i, hi⟩ := h.trans x y
    exact hy (by rw [← hi, zpow_apply_eq_self_of_apply_eq_self hx])
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have hc : c.IsCycle := ⟨x, hs x, fun y _ => h.trans x y⟩
  have hsupp : c.supportFinset = Finset.univ := by ext y; simp [hs y]
  rw [map_pow, hc.sign, hsupp, Finset.card_univ, ← Nat.card_eq_fintype_card, h.card_eq,
    hn.neg_one_pow, hk.neg_one_pow]

/-- **Parity**: for `n` even, no odd power of a full cycle is in a simple group of permutations that
is not commutative. -/
theorem IsFullCycle.pow_notMem_of_simple {X : Type*} [Finite X] {n k : ℕ} {c : Equiv.Perm X}
    (h : IsFullCycle n c) (hn : Even n) (hk : Odd k) (T : Subgroup (Equiv.Perm X))
    [IsSimpleGroup T] (hT : ¬ IsMulCommutative T) : c ^ k ∉ T := by
  classical
  have := Fintype.ofFinite X
  intro hc
  have : Nontrivial X := by
    by_contra hX
    have := not_nontrivial_iff_subsingleton.1 hX
    exact hT ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩
  let f : T →* ℤˣ := sign.comp T.subtype
  have h1 : f ⟨_, hc⟩ = -1 := h.sign_pow hn hk
  rcases (MonoidHom.normal_ker f).eq_bot_or_eq_top with h2 | h2
  · have h3 := (MonoidHom.ker_eq_bot_iff f).1 h2
    exact hT ⟨⟨fun a b => h3 (by rw [map_mul, map_mul, mul_comm])⟩⟩
  · rw [MonoidHom.mem_ker.1 (h2 ▸ Subgroup.mem_top (⟨_, hc⟩ : T))] at h1
    exact absurd h1 (by decide)

/-- Let `c` be a full cycle on `2 m` points, `m` odd, that normalises `T`. If `c ^ m` is not in `T`,
the elements of `T` that commute with `c ^ 2` form a group of odd order. -/
theorem IsFullCycle.odd_natCard_centralizer {X : Type*} [Finite X] [Nonempty X] {m : ℕ}
    {c : Equiv.Perm X} (h : IsFullCycle (2 * m) c) (hm : Odd m) (T : Subgroup (Equiv.Perm X))
    (hT : c ∈ Subgroup.normalizer (T : Set (Equiv.Perm X))) (hc : c ^ m ∉ T) :
    Odd (Nat.card (T ⊓ Subgroup.centralizer {c ^ 2} : Subgroup (Equiv.Perm X))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set K := T ⊓ Subgroup.centralizer {c ^ 2} with hK
  by_contra hodd
  rw [Nat.not_odd_iff_even, even_iff_two_dvd] at hodd
  have hu2 : c ^ m * c ^ m = 1 := by rw [← pow_add, ← two_mul, h.pow_eq_one]
  have hcK : ∀ x ∈ K, c ^ m * x * (c ^ m)⁻¹ ∈ K := fun x hx => by
    refine ⟨(Subgroup.mem_normalizer_iff.1 (pow_mem hT m) x).1 hx.1, ?_⟩
    have h1 := Subgroup.mem_centralizer_singleton_iff.1 hx.2
    have h2 : Commute x (c ^ 2) := h1
    exact Subgroup.mem_centralizer_singleton_iff.2
      (((Commute.pow_pow_self c m 2).mul_left h2).mul_left (Commute.pow_pow_self c m 2).inv_left).eq
  -- the conjugation by `c ^ m` on `K` fixes an element `z ≠ 1`
  let f : Equiv.Perm K :=
    { toFun := fun x => ⟨_, hcK x x.2⟩
      invFun := fun x => ⟨_, hcK x x.2⟩
      left_inv := fun x => Subtype.ext (by
        change c ^ m * (c ^ m * x.1 * (c ^ m)⁻¹) * (c ^ m)⁻¹ = x.1
        rw [inv_eq_of_mul_eq_one_left hu2]; simp only [mul_assoc, hu2, mul_one]
        rw [← mul_assoc, hu2, one_mul])
      right_inv := fun x => Subtype.ext (by
        change c ^ m * (c ^ m * x.1 * (c ^ m)⁻¹) * (c ^ m)⁻¹ = x.1
        rw [inv_eq_of_mul_eq_one_left hu2]; simp only [mul_assoc, hu2, mul_one]
        rw [← mul_assoc, hu2, one_mul]) }
  have hf2 : f ^ 2 ^ 1 = 1 := Equiv.ext fun x => by rw [pow_one, sq]; exact f.left_inv x
  classical
  have := Fintype.ofFinite K
  have h2 : 2 ∣ Nat.card (K ⊓ Subgroup.centralizer {c ^ m} : Subgroup (Equiv.Perm X)) := by
    have h1 := Equiv.Perm.card_fixedPoints_modEq (f := f) (p := 2) (n := 1)
      (by rw [← Equiv.Perm.coe_pow, hf2]; rfl)
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h1
    refine Nat.modEq_zero_iff_dvd.1 ((Nat.modEq_zero_iff_dvd.2 hodd).symm.trans h1).symm |>.trans
      (Nat.card_congr ?_).dvd
    refine (Equiv.subtypeEquivRight fun x => ?_).trans (Equiv.subtypeSubtypeEquivSubtypeInter
      (· ∈ K) (· ∈ Subgroup.centralizer {c ^ m}))
    rw [Subgroup.mem_centralizer_singleton_iff]
    refine Subtype.ext_iff.trans ?_
    change c ^ m * x.1 * (c ^ m)⁻¹ = x.1 ↔ _
    rw [mul_inv_eq_iff_eq_mul, eq_comm]
    rfl
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 2 h2
  have hzu : Commute z.1 (c ^ m) := Subgroup.mem_centralizer_singleton_iff.1 z.2.2
  have hzc : Commute z.1 c := by
    obtain ⟨k, hk⟩ := hm
    have h1 : c = c ^ m * ((c ^ 2) ^ k)⁻¹ := by rw [hk, ← pow_mul, pow_succ']; group
    have h2 : Commute z.1 (c ^ 2) := Subgroup.mem_centralizer_singleton_iff.1 z.2.1.2
    exact (congrArg (Commute z.1) h1).mpr (hzu.mul_right (h2.pow_right k).inv_right)
  obtain ⟨i, hi⟩ := h.exists_zpow_eq_of_commute hzc
  -- so `z` is the only power of `c` of order 2
  have ho : orderOf z.1 = 2 := by rw [Subgroup.orderOf_coe, hz]
  obtain ⟨x⟩ := ‹Nonempty X›
  have h3 : c ^ (i * 2) = 1 := by
    rw [zpow_mul, hi, zpow_ofNat, ← ho, pow_orderOf_eq_one]
  have hoc : orderOf c = 2 * m := Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one h.pow_eq_one)
    ((h.free x _).1 (by rw [pow_orderOf_eq_one]; rfl))
  have h4 : ((2 * m : ℕ) : ℤ) ∣ i * 2 := hoc ▸ orderOf_dvd_iff_zpow_eq_one.2 h3
  obtain ⟨j, hj⟩ : (m : ℤ) ∣ i := by
    obtain ⟨j, hj⟩ := h4
    exact ⟨j, by push_cast at hj; linarith⟩
  rcases Int.even_or_odd' j with ⟨l, rfl | rfl⟩
  · have h5 : z.1 = 1 := by
      rw [← hi, hj, show (m : ℤ) * (2 * l) = ((2 * m : ℕ) : ℤ) * l by push_cast; ring, zpow_mul,
        zpow_natCast, h.pow_eq_one, one_zpow]
    rw [h5, orderOf_one] at ho
    omega
  · refine hc ?_
    have h5 : z.1 = c ^ m := by
      rw [← hi, hj, show (m : ℤ) * (2 * l + 1) = ((2 * m : ℕ) : ℤ) * l + (m : ℕ) by push_cast; ring,
        zpow_add, zpow_mul, zpow_natCast, h.pow_eq_one, one_zpow, one_mul, zpow_natCast]
    exact h5 ▸ z.2.1.1

end OrbitCover.Squarefree
