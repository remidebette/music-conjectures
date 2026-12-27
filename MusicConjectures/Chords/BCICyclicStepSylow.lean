module

public import MusicConjectures.Chords.BCICyclicStep
public import TauCeti.GroupTheory.Sylow.Basic

/-!
# The cyclic step by Sylow's theorem

Two cases of `CyclicStep N` that need Sylow's theorem only, `ℓ` being the largest prime of `N`:

* `cyclicStep_of_lt_sq`: `N < ℓ ^ 2`. The orbits of a Sylow `ℓ`-subgroup have fewer than `ℓ ^ 2`
  points, so they are the orbits of each of its elements that fix no point;
* `cyclicStep_prime_pow`: `N` is a power of `ℓ`. The orbits are those of a central element of order
  `ℓ` of a Sylow `ℓ`-subgroup.

The proofs on paper are in `notes/problems/bci-cyclic-step.md`.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

section Sylow

variable {Y : Type*} [Finite Y] {ℓ : ℕ} [Fact ℓ.Prime]

/-- Two elements of `H` whose orders are powers of `ℓ` lie in one `ℓ`-group, after a conjugation of
the second in `H`. -/
theorem exists_isPGroup_conj_mem {H : Subgroup (Equiv.Perm Y)} {a b : Equiv.Perm Y} (ha : a ∈ H)
    (hb : b ∈ H) {k : ℕ} (hak : a ^ ℓ ^ k = 1) (hbk : b ^ ℓ ^ k = 1) :
    ∃ Q : Subgroup (Equiv.Perm Y), IsPGroup ℓ Q ∧ a ∈ Q ∧ ∃ h ∈ H, h * b * h⁻¹ ∈ Q := by
  have hcyc : IsPGroup ℓ (Subgroup.zpowers (⟨a, ha⟩ : H)) := IsPGroup.of_card_dvd_pow (n := k) (by
    rw [Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one (Subtype.ext hak))
  obtain ⟨P, hP⟩ := hcyc.exists_le_sylow
  obtain ⟨x, hx⟩ := P.exists_isConj_of_orderOf_dvd_pow (g := ⟨b, hb⟩) (n := k)
    (orderOf_dvd_of_pow_eq_one (Subtype.ext hbk))
  obtain ⟨h, hh⟩ := isConj_iff.1 hx.symm
  exact ⟨(P : Subgroup H).map H.subtype, P.isPGroup.map _,
    ⟨⟨a, ha⟩, hP (Subgroup.mem_zpowers _), rfl⟩, h.1, h.2, x.1, x.2, (congrArg Subtype.val hh).symm⟩

/-- The orbits of an `ℓ`-group, if they have fewer than `ℓ ^ 2` points, are the cycles of each of
its elements that fix no point. -/
theorem sameCycle_iff_mem_orbit {Q : Subgroup (Equiv.Perm Y)}
    (hY : ∀ y : Y, Nat.card (MulAction.orbit Q y) < ℓ ^ 2) (hQ : IsPGroup ℓ Q)
    {u : Equiv.Perm Y} (hu : u ∈ Q) (hfix : ∀ x, u x ≠ x) (x y : Y) :
    u.SameCycle x y ↔ y ∈ MulAction.orbit Q x := by
  have hℓ : ℓ.Prime := Fact.out
  have hle : Subgroup.zpowers u ≤ Q := (Subgroup.zpowers_le).2 hu
  have h1 : u.SameCycle x y ↔ y ∈ MulAction.orbit (Subgroup.zpowers u) x :=
    ⟨fun ⟨z, hz⟩ => ⟨⟨u ^ z, z, rfl⟩, hz⟩, fun ⟨⟨_, z, rfl⟩, hz⟩ => ⟨z, hz⟩⟩
  have hsub : MulAction.orbit (Subgroup.zpowers u) x ⊆ MulAction.orbit Q x := by
    rintro _ ⟨g, rfl⟩
    exact ⟨⟨g.1, hle g.2⟩, rfl⟩
  -- the cycle has at least `ℓ` points
  obtain ⟨i, hi⟩ := (hQ.to_le hle).card_orbit x
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [pow_zero, Nat.card_eq_one_iff_unique] at hi
    have h2 := hi.1.elim ⟨u x, ⟨u, Subgroup.mem_zpowers u⟩, rfl⟩ ⟨x, MulAction.mem_orbit_self x⟩
    exact hfix x (congrArg Subtype.val h2)
  -- the orbit has at most `ℓ`
  obtain ⟨j, hj⟩ := hQ.card_orbit x
  have hj1 : j < 2 := (Nat.pow_lt_pow_iff_right hℓ.one_lt).1
    (hj ▸ hY x)
  have heq := Set.eq_of_subset_of_ncard_le hsub (by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hi, hj]
    exact Nat.pow_le_pow_right hℓ.pos (by omega)) (Set.toFinite _)
  rw [h1, heq]

omit [Finite Y] in
/-- The power `N / ℓ` of a full cycle fixes no point. -/
theorem IsFullCycle.pow_div_apply_ne {N : ℕ} {c : Equiv.Perm Y} (h : IsFullCycle N c) (hN : N ≠ 0)
    (hℓN : ℓ ∣ N) (x : Y) : (c ^ (N / ℓ)) x ≠ x := fun hx => by
  have hℓ : ℓ.Prime := Fact.out
  have hN := Nat.pos_of_ne_zero hN
  exact (Nat.div_lt_self hN hℓ.one_lt).not_ge
    (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hN hℓN) hℓ.pos) ((h.free x _).1 hx))

omit [Finite Y] [Fact ℓ.Prime] in
theorem IsFullCycle.pow_div_pow_eq_one {N : ℕ} {c : Equiv.Perm Y} (h : IsFullCycle N c)
    (hℓN : ℓ ∣ N) : (c ^ (N / ℓ)) ^ ℓ ^ 1 = 1 := by
  rw [pow_one, ← pow_mul, Nat.div_mul_cancel hℓN, h.pow_eq_one]

end Sylow

/-- **The cyclic step for `N < ℓ ^ 2`**, `ℓ` the largest prime of `N`, by Sylow's theorem. -/
theorem cyclicStep_of_lt_sq {N : ℕ} (hN : ∀ ℓ, IsMaxPrime ℓ N → N < ℓ ^ 2) : CyclicStep N := by
  intro Y _ H c hc c' hc' h h' ℓ hℓ
  have : Fact ℓ.Prime := ⟨hℓ.prime⟩
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨1, one_mem _, fun x => (hY.false x).elim⟩
  obtain ⟨Q, hQ, hu, g, hg, hu'⟩ := exists_isPGroup_conj_mem (pow_mem hc (N / ℓ))
    (pow_mem hc' (N / ℓ)) (h.pow_div_pow_eq_one hℓ.dvd) (h'.pow_div_pow_eq_one hℓ.dvd)
  rw [← conj_pow] at hu'
  have hY : ∀ y : Y, Nat.card (MulAction.orbit Q y) < ℓ ^ 2 := fun _ =>
    (Nat.card_le_card_of_injective _ Subtype.val_injective).trans_lt
      (h.card_eq.trans_lt (hN ℓ hℓ))
  exact ⟨g, hg, fun x y => by
    rw [sameCycle_iff_mem_orbit hY hQ hu (h.pow_div_apply_ne hℓ.pos.ne' hℓ.dvd),
      sameCycle_iff_mem_orbit hY hQ hu' ((h'.conj_by g).pow_div_apply_ne hℓ.pos.ne' hℓ.dvd)]⟩

/-- `CyclicStep (ℓ e)` for `e < ℓ`. -/
theorem cyclicStep_mul_of_lt {ℓ e : ℕ} (hℓ : ℓ.Prime) (he : e < ℓ) : CyclicStep (ℓ * e) :=
  cyclicStep_of_lt_sq fun p hp => by
    have h1 : ℓ ≤ p := hp.le ℓ hℓ (dvd_mul_right _ _)
    calc ℓ * e < ℓ * ℓ := Nat.mul_lt_mul_of_pos_left he hℓ.pos
      _ ≤ p ^ 2 := by rw [sq]; exact Nat.mul_le_mul h1 h1

/-- A permutation that commutes with a full cycle is a power of it. -/
theorem IsFullCycle.exists_zpow_eq_of_commute {X : Type*} [Nonempty X] {n : ℕ} {c g : Equiv.Perm X}
    (h : IsFullCycle n c) (hg : Commute g c) : ∃ i : ℤ, c ^ i = g := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨i, hi⟩ := h.trans x (g x)
  refine ⟨i, Equiv.ext fun y => ?_⟩
  obtain ⟨j, rfl⟩ := h.trans x y
  have h1 := Equiv.congr_fun (hg.zpow_right j).eq x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at h1
  rw [h1, ← hi, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add, add_comm]

/-- A permutation of prime order `ℓ` that commutes with a full cycle `c` of `N` points has the
orbits of the subgroup of order `ℓ` of `⟨c⟩`. -/
theorem sameCycle_iff_of_commute {Y : Type*} [Finite Y] [Nonempty Y] {N ℓ : ℕ} (hℓ : ℓ.Prime)
    (hd : ℓ ∣ N) {c z : Equiv.Perm Y} (h : IsFullCycle N c) (hz : Commute z c)
    (hzo : orderOf z = ℓ) (x y : Y) : (c ^ (N / ℓ)).SameCycle x y ↔ z.SameCycle x y := by
  obtain ⟨x0⟩ := ‹Nonempty Y›
  -- `z` is a power of `c`, then of `c ^ (N / ℓ)`
  obtain ⟨i, hi⟩ := h.exists_zpow_eq_of_commute hz
  have hzk : z = c ^ i := hi.symm
  have hM : N / ℓ ≠ 0 := (Nat.div_pos (Nat.le_of_dvd h.pos hd) hℓ.pos).ne'
  have hle : Subgroup.zpowers z ≤ Subgroup.zpowers (c ^ (N / ℓ)) := by
    have h1 : (c ^ (i * ℓ)) x0 = x0 := by
      rw [zpow_mul, ← hzk, zpow_natCast, ← hzo, pow_orderOf_eq_one, Equiv.Perm.one_apply]
    rw [zpow_apply_eq_iff h.free, ← Nat.div_mul_cancel hd, Nat.cast_mul] at h1
    obtain ⟨t, rfl⟩ := Int.dvd_of_mul_dvd_mul_right (Int.natCast_ne_zero.2 hℓ.ne_zero) h1
    exact (Subgroup.zpowers_le).2 ⟨t, by rw [hzk, zpow_mul, zpow_natCast]⟩
  have heq := Subgroup.eq_of_le_of_card_ge hle (by
    rw [Nat.card_zpowers, Nat.card_zpowers, hzo]
    exact Nat.le_of_dvd hℓ.pos (orderOf_dvd_of_pow_eq_one (by
      rw [← pow_mul, Nat.div_mul_cancel hd, h.pow_eq_one])))
  have key : ∀ f : Equiv.Perm Y, f.SameCycle x y ↔ ∃ g ∈ Subgroup.zpowers f, g x = y := fun f =>
    ⟨fun ⟨j, hj⟩ => ⟨_, ⟨j, rfl⟩, hj⟩, fun ⟨_, ⟨j, rfl⟩, hj⟩ => ⟨j, hj⟩⟩
  rw [key, key, heq]

/-- **The cyclic step for a power of a prime**, by Sylow's theorem and a central element of order
`ℓ` of a Sylow `ℓ`-subgroup. -/
theorem cyclicStep_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) : CyclicStep (p ^ a) := by
  intro Y _ H c hc c' hc' h h' ℓ ⟨hℓ, hd, _⟩
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hℓ hp).1 (hℓ.dvd_of_dvd_pow hd)
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨Q, hQ, hcQ, g, hg, hcQ'⟩ := exists_isPGroup_conj_mem hc hc' (k := a) h.pow_eq_one
    h'.pow_eq_one
  refine ⟨g, hg, ?_⟩
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact fun x => (hY.false x).elim
  have hne : Nontrivial Q := ⟨⟨c, hcQ⟩, 1, fun h1 => by
    have h3 := (h.free hY.some 1).1 (by rw [show c = 1 from congrArg Subtype.val h1]; simp)
    exact hℓ.one_lt.ne' (Nat.dvd_one.1 (hd.trans h3))⟩
  -- a central element of order `ℓ`
  obtain ⟨m, hm0, hm⟩ :=
    (hQ.to_subgroup (Subgroup.center Q)).nontrivial_iff_card.1 hQ.center_nontrivial
  obtain ⟨⟨z, hz⟩, hzo⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center Q) ℓ
    (hm ▸ dvd_pow_self ℓ hm0.ne')
  have hzo' : orderOf z.1 = ℓ :=
    (Subgroup.orderOf_coe z).trans ((Subgroup.orderOf_coe ⟨z, hz⟩).trans hzo)
  have hcomm : ∀ g ∈ Q, Commute z.1 g := fun g hg =>
    (congrArg Subtype.val (Subgroup.mem_center_iff.1 hz ⟨g, hg⟩)).symm
  exact fun x y => by
    rw [sameCycle_iff_of_commute hℓ hd h (hcomm c hcQ) hzo',
      sameCycle_iff_of_commute hℓ hd (h'.conj_by g) (hcomm _ hcQ') hzo']

end OrbitCover.Squarefree
