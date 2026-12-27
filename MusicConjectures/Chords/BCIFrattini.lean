module

public import MusicConjectures.Chords.BCICyclicStepSylow
public import Mathlib.GroupTheory.Frattini

/-!
# Two facts on the elements of order `p` in a group with a full cycle

Towards the statement on the simple groups of Lie type in characteristic `p` (`BCISimpleGroups`),
when `p` divides the number `n` of points, and only once. Let `c` be a full cycle.

* `exists_forall_mem_frattini_apply_eq`: the elements of the Frattini subgroup of a `p`-group of
  permutations fix a common point. So `c ^ (n / p)`, which fixes no point, has no conjugate there
  (`IsFullCycle.conj_notMem_frattini`).
* `IsFullCycle.card_eq_of_commute_pow`: a `p`-group that contains `c ^ (n / p)`, and whose elements
  commute with `c ^ p`, has order `p`.

*Proofs.* The orbits of a `p`-group have `1`, `p`, `p ^ 2`, … points, so one of them has at most `p`
points. The stabiliser of a point of that orbit is the whole group or a maximal subgroup, and holds
the Frattini subgroup. For the second fact, an element that commutes with `c ^ (n / p)` and `c ^ p`
commutes with `c`, so it is a power of `c`. The centre of the `p`-group is made of such elements, so
it has order `p` and contains `c ^ (n / p)`, and then the whole group commutes with that element.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

variable {X : Type*} [Finite X] {p n : ℕ}

/-- The elements of the Frattini subgroup of a `p`-group of permutations of `n` points, `p ^ 2` not a
divisor of `n`, fix a common point. -/
theorem exists_forall_mem_frattini_apply_eq [Fact p.Prime] (hn : ¬ p ^ 2 ∣ Nat.card X)
    {S : Subgroup (Equiv.Perm X)} (hS : IsPGroup p S) :
    ∃ x : X, ∀ g ∈ frattini S, (g : Equiv.Perm X) x = x := by
  classical
  have := Fintype.ofFinite X
  have hp : p.Prime := Fact.out
  -- an orbit with at most `p` points
  obtain ⟨x, hx⟩ : ∃ x : X, ¬ p ^ 2 ∣ Nat.card (MulAction.orbit S x) := by
    by_contra! h
    refine hn ?_
    rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits S X), Nat.card_sigma]
    refine Finset.dvd_sum fun ω _ => ?_
    exact h ω.out
  obtain ⟨k, hk⟩ := hS.card_orbit x
  have hk2 : k < 2 := by
    by_contra h
    exact hx (hk ▸ pow_dvd_pow p (not_lt.1 h))
  refine ⟨x, fun g hg => ?_⟩
  have hi : (MulAction.stabilizer S x).index = p ^ k := by
    rw [MulAction.index_stabilizer, ← Nat.card_coe_set_eq, hk]
  suffices h : frattini S ≤ MulAction.stabilizer S x from h hg
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · exact le_top.trans_eq (Subgroup.index_eq_one.1 (by simpa using hi)).symm
  · refine frattini_le_coatom ⟨fun h => ?_, fun K hK => ?_⟩
    · rw [h, Subgroup.index_top, pow_one] at hi
      exact hp.one_lt.ne hi
    · have h1 := Subgroup.relIndex_mul_index hK.le
      rw [hi, pow_one] at h1
      rcases (Nat.dvd_prime hp).1 (Dvd.intro_left _ h1) with h2 | h2
      · exact Subgroup.index_eq_one.1 h2
      · rw [h2] at h1
        have h3 : (MulAction.stabilizer S x).relIndex K = 1 :=
          Nat.eq_of_mul_eq_mul_right hp.pos (by rw [h1, one_mul])
        exact (hK.not_ge (Subgroup.relIndex_eq_one.1 h3)).elim

/-- No conjugate of `c ^ (n / p)` is in the Frattini subgroup of a `p`-group of permutations. -/
theorem IsFullCycle.conj_notMem_frattini [Nonempty X] [Fact p.Prime] {c : Equiv.Perm X}
    (h : IsFullCycle n c) (hpn : p ∣ n) (hn : ¬ p ^ 2 ∣ n) {S : Subgroup (Equiv.Perm X)}
    (hS : IsPGroup p S) (g : Equiv.Perm X) :
    ∀ v ∈ frattini S, (v : Equiv.Perm X) ≠ g * c ^ (n / p) * g⁻¹ := by
  have hp : p.Prime := Fact.out
  obtain ⟨x, hx⟩ := exists_forall_mem_frattini_apply_eq (h.card_eq ▸ hn) hS
  intro v hv hvg
  have h1 := hx v hv
  rw [hvg, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← Equiv.Perm.eq_inv_iff_eq] at h1
  have h2 := (h.free (g⁻¹ x) (n / p)).1 h1
  have hn0 : 0 < n := h.card_eq ▸ Nat.card_pos
  exact absurd (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hn0 hpn) hp.pos) h2)
    (not_le.2 (Nat.div_lt_self hn0 hp.one_lt))

/-- A `p`-group that contains `c ^ (n / p)` and commutes with `c ^ p` has order `p`. -/
theorem IsFullCycle.card_eq_of_commute_pow [Nonempty X] [Fact p.Prime] {c : Equiv.Perm X}
    (h : IsFullCycle n c) (hpn : p ∣ n) (hn : ¬ p ^ 2 ∣ n) {S : Subgroup (Equiv.Perm X)}
    (hS : IsPGroup p S) (hc : c ^ (n / p) ∈ S) (hcomm : ∀ g ∈ S, Commute g (c ^ p)) :
    Nat.card S = p := by
  have hp : p.Prime := Fact.out
  have hn0 : 0 < n := h.card_eq ▸ Nat.card_pos
  have hord : orderOf c = n := by
    obtain ⟨x⟩ := ‹Nonempty X›
    exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one h.pow_eq_one)
      ((h.free x _).1 (by rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]))
  obtain ⟨m, rfl⟩ := hpn
  rw [Nat.mul_div_cancel_left _ hp.pos] at hc
  have hpm : Nat.Coprime m p := ((Nat.Prime.coprime_iff_not_dvd hp).2 fun hd =>
    hn (by rw [sq]; exact Nat.mul_dvd_mul_left p hd)).symm
  have hu : orderOf (c ^ m) = p := by
    rw [orderOf_pow, hord, Nat.gcd_mul_left_left, Nat.mul_div_cancel _ (Nat.pos_of_mul_pos_left hn0)]
  -- what commutes with `c ^ m` in `S` is a power of `c ^ m`
  have key : ∀ g ∈ S, Commute g (c ^ m) → g ∈ Subgroup.zpowers (c ^ m) := by
    intro g hg hgm
    have h1 : Commute g c := by
      have h2 := (hgm.zpow_right (m.gcdA p)).mul_right ((hcomm g hg).zpow_right (m.gcdB p))
      rwa [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add,
        ← Nat.gcd_eq_gcd_ab, hpm.gcd_eq_one, Nat.cast_one, zpow_one] at h2
    obtain ⟨k, hk⟩ := h.exists_zpow_eq_of_commute h1
    obtain ⟨j, hj⟩ := hS ⟨g, hg⟩
    have hj' : g ^ p ^ j = 1 := congrArg Subtype.val hj
    rw [← hk, ← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, hord] at hj'
    have h3 : (m : ℤ) ∣ k := by
      have h4 := (Int.natCast_dvd_natCast.2 (Dvd.intro_left p rfl : m ∣ p * m)).trans hj'
      rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at h4
      exact Int.natCast_dvd.2 ((hpm.pow_right j).dvd_of_dvd_mul_right h4)
    obtain ⟨i, rfl⟩ := h3
    exact ⟨i, by rw [← hk, zpow_mul, zpow_natCast]⟩
  have hcard : Nat.card (Subgroup.zpowers (c ^ m)) = p := by rw [Nat.card_zpowers, hu]
  have hne : Nontrivial S := ⟨⟨⟨c ^ m, hc⟩, 1, fun h1 => by
    have h2 : c ^ m = 1 := congrArg Subtype.val h1
    rw [h2, orderOf_one] at hu
    exact hp.one_lt.ne hu⟩⟩
  have := hS.center_nontrivial
  -- the centre
  obtain ⟨⟨z, hz⟩, hz1⟩ := exists_ne (1 : Subgroup.center S)
  have hzc : Commute (z : Equiv.Perm X) (c ^ m) :=
    congrArg Subtype.val ((Subgroup.mem_center_iff.1 hz ⟨c ^ m, hc⟩).symm)
  have hz2 := key z z.2 hzc
  have hz3 : Subgroup.zpowers (z : Equiv.Perm X) = Subgroup.zpowers (c ^ m) := by
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hz2) ?_
    rcases (Nat.dvd_prime hp).1 (hcard ▸ Subgroup.card_dvd_of_le (Subgroup.zpowers_le.2 hz2))
      with h1 | h1
    · refine (hz1 (Subtype.ext (Subtype.ext ?_))).elim
      rw [Nat.card_zpowers, orderOf_eq_one_iff] at h1
      exact h1
    · rw [h1, hcard]
  have hle : S ≤ Subgroup.zpowers (c ^ m) := fun g hg => by
    refine key g hg ?_
    obtain ⟨i, hi⟩ : c ^ m ∈ Subgroup.zpowers (z : Equiv.Perm X) :=
      hz3 ▸ Subgroup.mem_zpowers (c ^ m)
    have h1 : Commute g (z : Equiv.Perm X) :=
      congrArg Subtype.val (Subgroup.mem_center_iff.1 hz ⟨g, hg⟩)
    rw [← hi]
    exact h1.zpow_right i
  rw [le_antisymm hle (Subgroup.zpowers_le.2 hc), hcard]

end OrbitCover.Squarefree
