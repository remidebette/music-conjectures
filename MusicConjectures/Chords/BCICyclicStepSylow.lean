module

public import MusicConjectures.Chords.BCICyclicStep
public import MusicConjectures.Chords.BCIOfDihedralStep
public import Mathlib.GroupTheory.Sylow

/-!
# The cyclic step by Sylow's theorem, and BCI with no hypothesis

Two cases of `CyclicStep N` that need Sylow's theorem only, `ℓ` being the largest prime of `N`:

* `cyclicStep_of_lt_sq`: `N < ℓ ^ 2`. The orbits of a Sylow `ℓ`-subgroup have fewer than `ℓ ^ 2`
  points, so they are the orbits of each of its elements that fix no point;
* `cyclicStep_prime_pow`: `N` is a power of `ℓ`. The orbits are those of a central element of order
  `ℓ` of a Sylow `ℓ`-subgroup.

With `dihedralStep_of_cyclicStep` and `isBCI_of_dihedralStep`, the first gives `isBCI_of_lt`:
`ZMod n` is a BCI note clock for `n` squarefree when each prime `ℓ` of `n` is larger than the
product of the primes of `n` below it, **with no hypothesis left**. For three primes `p < q < r` the
condition is `p q < r` (`isBCI_mul_mul`): 42, 66 and 78 notes, for instance, but not 30 or 70 (for
30 see `BCIPrimeSucc.lean`).

The proofs on paper are in `notes/problems/bci-4m-dihedral-step.md`, sections 1 and 2.4.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

/-! ### Sylow's theorem in a group of permutations -/

section Sylow

variable {Y : Type*} [Finite Y] {ℓ : ℕ} [Fact ℓ.Prime]

/-- Two elements of `H` whose orders are powers of `ℓ` lie in one `ℓ`-group, after a conjugation of
the second in `H`. -/
theorem exists_isPGroup_conj_mem {H : Subgroup (Equiv.Perm Y)} {a b : Equiv.Perm Y} (ha : a ∈ H)
    (hb : b ∈ H) {k : ℕ} (hak : a ^ ℓ ^ k = 1) (hbk : b ^ ℓ ^ k = 1) :
    ∃ Q : Subgroup (Equiv.Perm Y), IsPGroup ℓ Q ∧ a ∈ Q ∧ ∃ h ∈ H, h * b * h⁻¹ ∈ Q := by
  have hp : ∀ g : H, g ^ ℓ ^ k = 1 → IsPGroup ℓ (Subgroup.zpowers g) := by
    rintro g hg ⟨_, z, rfl⟩
    refine ⟨k, Subtype.ext ?_⟩
    change (g ^ z) ^ ℓ ^ k = 1
    rw [← zpow_natCast, zpow_comm, zpow_natCast, hg, one_zpow]
  obtain ⟨P, hP⟩ := (hp ⟨a, ha⟩ (Subtype.ext hak)).exists_le_sylow
  obtain ⟨P', hP'⟩ := (hp ⟨b, hb⟩ (Subtype.ext hbk)).exists_le_sylow
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H P' P
  refine ⟨(P : Subgroup H).map H.subtype, P.isPGroup.map _,
    ⟨⟨a, ha⟩, hP (Subgroup.mem_zpowers _), rfl⟩, h.1, h.2,
    ⟨h * ⟨b, hb⟩ * h⁻¹, ?_, rfl⟩⟩
  rw [← hh]
  exact Subgroup.smul_mem_pointwise_smul _ (MulAut.conj h) _ (hP' (Subgroup.mem_zpowers _))

/-- On fewer than `ℓ ^ 2` points, the orbits of an `ℓ`-group are the cycles of each of its elements
that fix no point. -/
theorem sameCycle_iff_mem_orbit (hY : Nat.card Y < ℓ ^ 2) {Q : Subgroup (Equiv.Perm Y)}
    (hQ : IsPGroup ℓ Q) {u : Equiv.Perm Y} (hu : u ∈ Q) (hfix : ∀ x, u x ≠ x) (x y : Y) :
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
    (hj ▸ (Nat.card_le_card_of_injective _ Subtype.val_injective).trans_lt hY)
  have heq := Set.eq_of_subset_of_ncard_le hsub (by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hi, hj]
    exact Nat.pow_le_pow_right hℓ.pos (by omega)) (Set.toFinite _)
  rw [h1, heq]

end Sylow

/-! ### Fewer than `ℓ ^ 2` points -/

/-- A cycle of length `N` through all the points: there are at most `N` of them. -/
theorem card_le_of_sameCycle {Y : Type*} [Finite Y] {N : ℕ} {c : Equiv.Perm Y} (hN : N ≠ 0)
    (ht : ∀ x y, c.SameCycle x y) (hf : ∀ x (k : ℕ), (c ^ k) x = x ↔ N ∣ k) : Nat.card Y ≤ N := by
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨x⟩⟩
  · simp
  rw [← Nat.card_fin N]
  refine Nat.card_le_card_of_surjective (fun k : Fin N => (c ^ k.val) x) fun y => ?_
  obtain ⟨z, hz⟩ := ht x y
  obtain ⟨k, hk⟩ := exists_pow_eq_zpow c z
  refine ⟨⟨k % N, Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩, ?_⟩
  have h1 : (c ^ (N * (k / N))) x = x := (hf x _).2 (dvd_mul_right _ _)
  rw [← hz, ← hk]
  conv_rhs => rw [← Nat.mod_add_div k N, pow_add, Equiv.Perm.mul_apply, h1]

/-- **The cyclic step for `N < ℓ ^ 2`**, `ℓ` the largest prime of `N`, by Sylow's theorem. -/
theorem cyclicStep_of_lt_sq {N : ℕ}
    (hN : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ N → (∀ q : ℕ, q.Prime → q ∣ N → q ≤ ℓ) → N < ℓ ^ 2) :
    CyclicStep N := by
  intro Y _ H c c' hc hc' ht ht' hf hf' ℓ hℓ hd hmax
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hN0 : N ≠ 0 := by
    rintro rfl
    obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (ℓ + 1)
    have := hmax q hqp (dvd_zero q)
    omega
  have hY : Nat.card Y < ℓ ^ 2 := (card_le_of_sameCycle hN0 ht hf).trans_lt (hN ℓ hℓ hd hmax)
  have hM : ¬ N ∣ N / ℓ := fun h => by
    have h1 := Nat.div_lt_self (Nat.pos_of_ne_zero hN0) hℓ.one_lt
    have h2 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hd) hℓ.pos
    exact absurd (Nat.le_of_dvd h2 h) (not_le.2 h1)
  have hone : ∀ {d : Equiv.Perm Y}, (∀ x (k : ℕ), (d ^ k) x = x ↔ N ∣ k) →
      (d ^ (N / ℓ)) ^ ℓ ^ 1 = 1 := fun hd' => Equiv.ext fun x => by
    rw [pow_one, ← pow_mul, Nat.div_mul_cancel hd]
    exact (hd' x N).2 dvd_rfl
  obtain ⟨Q, hQ, hu, h, hh, hu'⟩ := exists_isPGroup_conj_mem (pow_mem hc (N / ℓ))
    (pow_mem hc' (N / ℓ)) (hone hf) (hone hf')
  refine ⟨h, hh, fun x y => ?_⟩
  rw [conj_pow, sameCycle_iff_mem_orbit hY hQ hu (fun x hx => hM ((hf x _).1 hx)),
    sameCycle_iff_mem_orbit hY hQ hu' fun x hx => hM ((hf' (h⁻¹ x) _).1 ?_)]
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at hx
  exact Equiv.Perm.eq_inv_iff_eq.2 hx

/-- **The dihedral step for `N < ℓ ^ 2`**, `ℓ` the largest prime of `N`. -/
theorem dihedralStep_of_lt_sq {N : ℕ}
    (hN : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ N → (∀ q : ℕ, q.Prime → q ∣ N → q ≤ ℓ) → N < ℓ ^ 2) :
    DihedralStep N :=
  dihedralStep_of_cyclicStep (cyclicStep_of_lt_sq hN)

/-! ### Powers of a prime -/

/-- A permutation of prime order `ℓ` that commutes with a cycle `c` of length `N` through all the
points has the orbits of the subgroup of order `ℓ` of `⟨c⟩`. -/
theorem sameCycle_iff_of_commute {Y : Type*} [Finite Y] {N ℓ : ℕ} (hℓ : ℓ.Prime) (hd : ℓ ∣ N)
    {c z : Equiv.Perm Y} (ht : ∀ x y, c.SameCycle x y) (hf : ∀ x (k : ℕ), (c ^ k) x = x ↔ N ∣ k)
    (hz : Commute z c) (hzo : orderOf z = ℓ) (x y : Y) :
    (c ^ (N / ℓ)).SameCycle x y ↔ z.SameCycle x y := by
  -- `z` is a power of `c`
  obtain ⟨i, hi⟩ := ht x (z x)
  obtain ⟨k, hk⟩ := exists_pow_eq_zpow c i
  have hzk : z = c ^ k := Equiv.ext fun w => by
    obtain ⟨j, rfl⟩ := ht x w
    rw [← Equiv.Perm.mul_apply, (hz.zpow_right j).eq, Equiv.Perm.mul_apply, ← hi, ← hk,
      ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ((Commute.refl c).pow_left k).zpow_right j]
  have hcN : c ^ N = 1 := Equiv.ext fun w => (hf w N).2 dvd_rfl
  -- a power of `c ^ (N / ℓ)`
  obtain ⟨M, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ hℓ.pos]
  have hkd : ℓ * M ∣ ℓ * k := by
    rw [← hf x, mul_comm ℓ k, pow_mul, ← hzk, ← hzo, pow_orderOf_eq_one, Equiv.Perm.one_apply]
  obtain ⟨l, rfl⟩ := Nat.dvd_of_mul_dvd_mul_left hℓ.pos hkd
  rw [pow_mul] at hzk
  have hco : l.Coprime (orderOf (c ^ M)) := by
    have h1 : (c ^ M) ^ ℓ = 1 := by rw [← pow_mul, mul_comm, hcN]
    refine Nat.Coprime.coprime_dvd_right (orderOf_dvd_of_pow_eq_one h1)
      ((Nat.Prime.coprime_iff_not_dvd hℓ).2 ?_).symm
    rintro ⟨t, rfl⟩
    rw [pow_mul, h1, one_pow] at hzk
    rw [hzk, orderOf_one] at hzo
    exact hℓ.one_lt.ne hzo
  obtain ⟨t, ht'⟩ := exists_pow_eq_self_of_coprime hco
  rw [← hzk] at ht'
  exact ⟨fun h => SameCycle.of_pow (n := t) (by rwa [ht']),
    fun h => SameCycle.of_pow (n := l) (by rwa [← hzk])⟩

/-- **The cyclic step for a power of a prime**, by Sylow's theorem and a central element of order
`ℓ` of a Sylow `ℓ`-subgroup. -/
theorem cyclicStep_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) : CyclicStep (p ^ a) := by
  intro Y _ H c c' hc hc' ht ht' hf hf' ℓ hℓ hd _
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hℓ hp).1 (hℓ.dvd_of_dvd_pow hd)
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨Q, hQ, hcQ, h, hh, hcQ'⟩ := exists_isPGroup_conj_mem hc hc' (k := a)
    (Equiv.ext fun x => (hf x _).2 dvd_rfl) (Equiv.ext fun x => (hf' x _).2 dvd_rfl)
  refine ⟨h, hh, ?_⟩
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨x0⟩⟩
  · exact fun x => (hY.false x).elim
  have hne : Nontrivial Q := ⟨⟨c, hcQ⟩, 1, fun h1 => by
    have h2 : c = 1 := congrArg Subtype.val h1
    have h3 := (hf x0 1).1 (by rw [h2]; simp)
    exact hℓ.one_lt.ne' (Nat.dvd_one.1 (hd.trans h3))⟩
  -- a central element of order `ℓ`
  have hZ := hQ.center_nontrivial
  obtain ⟨m, hm0, hm⟩ := (hQ.to_subgroup (Subgroup.center Q)).nontrivial_iff_card.1 hZ
  obtain ⟨⟨z, hz⟩, hzo⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center Q) ℓ
    (hm ▸ dvd_pow_self ℓ hm0.ne')
  have hzo' : orderOf z.1 = ℓ :=
    (Subgroup.orderOf_coe z).trans ((Subgroup.orderOf_coe ⟨z, hz⟩).trans hzo)
  have hcomm : ∀ g ∈ Q, Commute z.1 g := fun g hg =>
    (congrArg Subtype.val (Subgroup.mem_center_iff.1 hz ⟨g, hg⟩)).symm
  intro x y
  rw [sameCycle_iff_of_commute hℓ hd ht hf (hcomm c hcQ) hzo',
    sameCycle_iff_of_commute hℓ hd (c := h * c' * h⁻¹) (fun x y => sameCycle_conj.2 (ht' _ _))
      (fun x k => ?_) (hcomm _ hcQ') hzo']
  rw [← hf' (h⁻¹ x) k, conj_pow, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    Equiv.Perm.eq_inv_iff_eq]

/-! ### BCI -/

/-- **BCI for a squarefree number of notes** (conditional): the only hypothesis is the cyclic step
for the divisors `d > 1` of `n` that are not prime. -/
theorem isBCI_of_cyclicStep {n : ℕ} [NeZero n] (hn : Squarefree n)
    (hstep : ∀ d, d ∣ n → 1 < d → ¬ d.Prime → CyclicStep d) : IsBCI n :=
  isBCI_of_dihedralStep hn fun d h1 h2 h3 => dihedralStep_of_cyclicStep (hstep d h1 h2 h3)

/-- **BCI with no hypothesis**, for `n` squarefree when each prime `ℓ` of `n` is larger than the
product of the primes of `n` below it. -/
theorem isBCI_of_lt {n : ℕ} [NeZero n] (hn : Squarefree n)
    (hlt : ∀ ℓ m : ℕ, ℓ.Prime → ℓ * m ∣ n → (∀ q : ℕ, q.Prime → q ∣ m → q < ℓ) → m < ℓ) :
    IsBCI n := by
  refine isBCI_of_cyclicStep hn fun d hd _ _ => cyclicStep_of_lt_sq fun ℓ hℓ hℓd hmax => ?_
  obtain ⟨m, rfl⟩ := hℓd
  rw [sq]
  refine Nat.mul_lt_mul_of_pos_left (hlt ℓ m hℓ hd fun q hq hqm => ?_) hℓ.pos
  refine lt_of_le_of_ne (hmax q hq (hqm.mul_left ℓ)) ?_
  rintro rfl
  exact hq.not_isUnit (hn q ((Nat.mul_dvd_mul_left q hqm).trans hd))

/-- **BCI for `p q r` notes** with no hypothesis, for primes `p < q < r` with `p q < r`. -/
theorem isBCI_mul_mul {p q r : ℕ} [NeZero (p * q * r)] (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p < q) (hqr : p * q < r) : IsBCI (p * q * r) := by
  have hqr' : q < r := (Nat.le_mul_of_pos_left q hp.pos).trans_lt hqr
  have c1 : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq.ne
  have c2 : (p * q).Coprime r := Nat.Coprime.mul_left
    ((Nat.coprime_primes hp hr).2 (hpq.trans hqr').ne) ((Nat.coprime_primes hq hr).2 hqr'.ne)
  refine isBCI_of_lt ((Nat.squarefree_mul c2).2
    ⟨(Nat.squarefree_mul c1).2 ⟨hp.squarefree, hq.squarefree⟩, hr.squarefree⟩)
    fun ℓ m hℓ hd hm => ?_
  have hco : ∀ s : ℕ, s.Prime → ℓ ≤ s → m.Coprime s := fun s hs hle =>
    ((Nat.Prime.coprime_iff_not_dvd hs).2 fun h => (hm s hs h).not_ge hle).symm
  have hmd : m ∣ p * q * r := (dvd_mul_left m ℓ).trans hd
  rcases (Nat.Prime.dvd_mul hℓ).1 ((dvd_mul_right ℓ m).trans hd) with h | h
  · rcases (Nat.Prime.dvd_mul hℓ).1 h with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hℓ hp).1 h
      have h1 := (hco r hr (hpq.trans hqr').le).dvd_of_dvd_mul_right hmd
      have h2 := (hco q hq hpq.le).dvd_of_dvd_mul_right h1
      have h3 : m = 1 := (hco ℓ hℓ le_rfl).eq_one_of_dvd h2
      exact h3 ▸ hℓ.one_lt
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hℓ hq).1 h
      have h1 := (hco r hr hqr'.le).dvd_of_dvd_mul_right hmd
      exact (Nat.le_of_dvd hp.pos ((hco ℓ hℓ le_rfl).dvd_of_dvd_mul_right h1)).trans_lt hpq
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hℓ hr).1 h
    exact (Nat.le_of_dvd (Nat.mul_pos hp.pos hq.pos)
      ((hco ℓ hℓ le_rfl).dvd_of_dvd_mul_right hmd)).trans_lt hqr

/-- 42 notes. -/
theorem isBCI_42 : IsBCI 42 :=
  isBCI_mul_mul (p := 2) (q := 3) (r := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- 66 notes. -/
theorem isBCI_66 : IsBCI 66 :=
  isBCI_mul_mul (p := 2) (q := 3) (r := 11) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- 78 notes. -/
theorem isBCI_78 : IsBCI 78 :=
  isBCI_mul_mul (p := 2) (q := 3) (r := 13) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end OrbitCover.Squarefree
