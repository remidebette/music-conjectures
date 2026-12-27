module

public import MusicConjectures.Chords.BCISimpleGroups

/-!
# The statement on one simple group: what the order and the parity give

`BCISimpleGroups` proves the conjecture from the classification of finite simple groups and one
statement on each simple group `T`, `SimplePrimeOnce T n`: it is about the 2-transitive groups on
`n` points that have `T` as a normal subgroup and contain a full cycle. Two general facts.

* `simplePrimeOnce_of_prime_dvd_card`: `SimplePrimeOnce T n` holds if some prime `p` divides the
  order of `T`, with `n < 2 p`, and `n` is none of `p`, `p + 1`, `p + 2`. For then `n < p`, and no
  such action exists, or an element of order `p` is one cycle, that fixes at least 3 points, and a
  theorem of Jordan applies.
* `IsFullCycle.pow_notMem_of_simple`: if `n` is even, no odd power of a full cycle is in a simple
  subgroup that is not commutative. So for `n` even the full cycle is never in `T`.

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

end OrbitCover.Squarefree
