module

public import MusicConjectures.Chords.BCIBlockDegree
public import MusicConjectures.Chords.BCIPrimitive
public import Mathlib.FieldTheory.Finite.Basic

/-!
# The cyclic step on `ℓ` blocks

Let `ℓ` be a prime. The points are cut into `ℓ` blocks of `m` points, numbered by `β : Y → ZMod ℓ`.
Let `u` and `w` be two permutations of order `ℓ`, in one `ℓ`-subgroup `P` of a group `H`, that both
send the block `i` to the block `i + 1`, and suppose that each of them commutes with an element of
`H` that turns every block in one cycle. `BlockStep ℓ m` says that `u` and `w` are then conjugate in
`H`. It holds for `ℓ < m < 2 ℓ` and `m` not a power of a prime (`blockStep_of_lt_two_mul`), for
instance 5 blocks of 6 points, 13 of 15 or 7 of 12. Seven blocks of 15 points are in
`BCIBlockStepFifteen.lean`.

Let `K` be the group of the elements of `H` that keep each block (`blockKer`).

* If some element `≠ 1` of `K` is the identity on some block, some element `≠ 1` of `K` moves the
  points of one block only (`exists_single`), so `K` has all the elements of order `ℓ` of each
  block, and the conjugation is glued block by block (`exists_conj_eq_of_blockFacts`). This uses
  facts on the group of one block, gathered in `BlockFacts ℓ m`.
* If `K` is faithful on each block, `w = u` (`FaithfulStep ℓ m`): otherwise `v = w u⁻¹` has order
  `ℓ` and, if `ℓ ^ 2` does not divide the order of `K`, it commutes with `u` and `w`
  (`exists_div_of_faithful`). For `m ≤ ℓ + 2`, two elements that normalise `⟨v⟩` and do not commute
  with `v`, one commuting with `u` and the other with `w`, give a contradiction (`eq_of_faithful`).
  For `m ≥ ℓ + 3`, `u` and `w` commute with all the elements of `K` that are even on one block, so
  `v` does (`eq_of_faithful_of_large`).

The groups of one block are studied in `BCIBlockDegree.lean`. The proof on paper is in
`notes/problems/bci-cyclic-step.md`.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

/-! ### Lemmas on groups -/

section Group

variable {G : Type*} [Group G] {ℓ : ℕ}

/-- An element `u` with `u ^ ℓ = 1` that normalises a group `⟨v⟩` of prime order `ℓ` commutes with
`v`. -/
theorem commute_of_conj_mem_zpowers (hℓ : ℓ.Prime) {u v : G} (hv : orderOf v = ℓ)
    (hu : u ^ ℓ = 1) (h : u * v * u⁻¹ ∈ Subgroup.zpowers v) : Commute u v := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨a, ha⟩ := h
  change v ^ a = _ at ha
  have h1 : ∀ n : ℕ, u ^ n * v * (u ^ n)⁻¹ = v ^ (a ^ n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have e : u ^ (n + 1) * v * (u ^ (n + 1))⁻¹ = u * (u ^ n * v * (u ^ n)⁻¹) * u⁻¹ := by
        rw [pow_succ']; group
      rw [e, ih, ← conj_zpow, ← ha, ← zpow_mul, pow_succ']
  have h2 := h1 ℓ
  rw [hu, one_mul, inv_one, mul_one] at h2
  have h3 : v ^ (a ^ ℓ - 1) = 1 := by rw [zpow_sub, ← h2, zpow_one, mul_inv_cancel]
  rw [← orderOf_dvd_iff_zpow_eq_one, hv, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
  push_cast at h3
  rw [ZMod.pow_card] at h3
  have h4 : v ^ (a - 1) = 1 := by
    rw [← orderOf_dvd_iff_zpow_eq_one, hv, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast h3
  rw [zpow_sub, zpow_one, mul_inv_eq_one, ha] at h4
  exact mul_inv_eq_iff_eq_mul.1 h4

/-- In a finite group, if `g` normalises `⟨v⟩`, so does `g⁻¹`. -/
theorem inv_conj_mem_zpowers [Finite G] {v g : G} (hg : g * v * g⁻¹ ∈ Subgroup.zpowers v) :
    g⁻¹ * v * g ∈ Subgroup.zpowers v := by
  have h1 : Subgroup.zpowers (g * v * g⁻¹) = Subgroup.zpowers v :=
    Subgroup.eq_of_le_of_card_ge ((Subgroup.zpowers_le).2 hg) (by
      rw [Nat.card_zpowers, Nat.card_zpowers]
      exact (orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective v).ge)
  obtain ⟨c, hc⟩ : v ∈ Subgroup.zpowers (g * v * g⁻¹) := h1 ▸ Subgroup.mem_zpowers v
  refine ⟨c, ?_⟩
  change (g * v * g⁻¹) ^ c = v at hc
  change v ^ c = _
  rw [conj_zpow] at hc
  have h2 : v ^ c = g⁻¹ * (g * v ^ c * g⁻¹) * g := by group
  rw [h2, hc]

/-- Two elements that normalise `⟨v⟩` commute up to an element that commutes with `v`. -/
theorem commute_commutator [Finite G] {v g m : G} (hg : g * v * g⁻¹ ∈ Subgroup.zpowers v)
    (hm : m * v * m⁻¹ ∈ Subgroup.zpowers v) : Commute (g * m * g⁻¹ * m⁻¹) v := by
  obtain ⟨a, ha⟩ := inv_conj_mem_zpowers hg
  obtain ⟨b, hb⟩ := inv_conj_mem_zpowers hm
  change v ^ a = _ at ha
  change v ^ b = _ at hb
  have h1 : g⁻¹ * (m⁻¹ * v * m) * g = m⁻¹ * (g⁻¹ * v * g) * m := by
    have e1 := conj_zpow (i := b) (a := g⁻¹) (b := v)
    have e2 := conj_zpow (i := a) (a := m⁻¹) (b := v)
    rw [inv_inv] at e1 e2
    rw [← ha, ← hb, ← e1, ← e2, ← ha, ← hb, ← zpow_mul, ← zpow_mul, mul_comm]
  have h2 : g * m * g⁻¹ * m⁻¹ * v = g * m * (g⁻¹ * (m⁻¹ * v * m) * g) * g⁻¹ * m⁻¹ := by group
  rw [commute_iff_eq, h2, h1]
  group

/-- **The computation of the faithful case.** Let `v` have prime order. Let `n` and `n'` normalise
`⟨v⟩`, `u` commute with `n`, `w = v u` commute with `n'` and with the commutator of `n` and `n'`.
Then `n` or `n'` commutes with `v`. -/
theorem commute_of_normalizers (hℓ : ℓ.Prime)
    {u v w n n' : G} (hv : orderOf v = ℓ) (hw : w = v * u) (hun : Commute u n)
    (hwn' : Commute w n') (hn : n⁻¹ * v * n ∈ Subgroup.zpowers v)
    (hkv : Commute (n⁻¹ * n' * n * n'⁻¹) v) (hkw : Commute w (n⁻¹ * n' * n * n'⁻¹)) :
    Commute n v ∨ Commute n' v := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  set s := n⁻¹ * v * n * v⁻¹ with hs
  set k := n⁻¹ * n' * n * n'⁻¹ with hk
  have hsv : s ∈ Subgroup.zpowers v := mul_mem hn (inv_mem (Subgroup.mem_zpowers v))
  obtain ⟨i, hi⟩ := id hsv
  change v ^ i = s at hi
  by_cases hs1 : s = 1
  · left
    rw [hs, mul_inv_eq_one, mul_assoc, inv_mul_eq_iff_eq_mul] at hs1
    exact hs1.symm
  right
  -- `w n w⁻¹ = n s`
  have h1 : w * n * w⁻¹ = n * s := by
    have h2 : w * n * w⁻¹ = v * (u * n * u⁻¹) * v⁻¹ := by rw [hw]; group
    rw [h2, hun.eq, mul_inv_cancel_right, hs]
    group
  have h2 : n' * n * n'⁻¹ = n * k := by rw [hk]; group
  have hks : Commute k s := by rw [← hi]; exact hkv.zpow_right i
  -- conjugate by `w`
  have h3 : n' * (n * s) * n'⁻¹ = n * s * k := by
    have h4 := congrArg (MulAut.conj w) h2
    simp only [map_mul, map_inv, MulAut.conj_apply] at h4
    rwa [h1, hwn'.eq, mul_inv_cancel_right, hkw.eq, mul_inv_cancel_right] at h4
  have h4 : n * k * (n' * s * n'⁻¹) = n * k * s := by
    have h5 : n * k * (n' * s * n'⁻¹) = n' * (n * s) * n'⁻¹ := by rw [← h2]; group
    rw [h5, h3, mul_assoc, ← hks.eq, ← mul_assoc]
  have h5 : Commute n' s := mul_inv_eq_iff_eq_mul.1 (mul_left_cancel h4)
  -- `s` generates `⟨v⟩`
  have hso : orderOf s = ℓ := orderOf_eq_prime (by
    rw [← hi, ← zpow_natCast, zpow_comm, zpow_natCast, ← hv, pow_orderOf_eq_one, one_zpow]) hs1
  have hfin : Finite (Subgroup.zpowers v) := Nat.finite_of_card_ne_zero (by
    rw [Nat.card_zpowers, hv]; exact hℓ.ne_zero)
  have h6 : Subgroup.zpowers s = Subgroup.zpowers v := Subgroup.eq_of_le_of_card_ge
    (Subgroup.zpowers_le.2 hsv) (by rw [Nat.card_zpowers, Nat.card_zpowers, hso, hv])
  obtain ⟨j, hj⟩ : v ∈ Subgroup.zpowers s := h6 ▸ Subgroup.mem_zpowers v
  rw [← hj]
  exact h5.zpow_right j

/-- Let `w` and `k` commute with `v`, of odd prime order. If `k ^ 2` and the commutator of `w` and
`k` are powers of `v`, then `w` commutes with `k`. -/
theorem commute_of_sq_mem (hodd : Odd ℓ) {v w k : G} (hv : orderOf v = ℓ)
    (hwv : Commute w v) (hkv : Commute k v) (h1 : k * k ∈ Subgroup.zpowers v)
    (h2 : w * k * w⁻¹ * k⁻¹ ∈ Subgroup.zpowers v) : Commute w k := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  change v ^ i = _ at hi
  change v ^ j = _ at hj
  have h3 : w * k * w⁻¹ = v ^ j * k := by rw [hj, inv_mul_cancel_right]
  have h4 : w * (k * k) * w⁻¹ = k * k := by
    rw [← hi, (hwv.zpow_right i).eq, mul_inv_cancel_right]
  have h5 : v ^ (2 * j) * (k * k) = k * k := by
    rw [two_mul, zpow_add]
    calc v ^ j * v ^ j * (k * k) = v ^ j * (v ^ j * k) * k := by group
      _ = v ^ j * (k * v ^ j) * k := by rw [(hkv.zpow_right j).eq]
      _ = (w * k * w⁻¹) * (w * k * w⁻¹) := by rw [h3]; group
      _ = w * (k * k) * w⁻¹ := by group
      _ = k * k := h4
  have h6 : (ℓ : ℤ) ∣ 2 * j := by
    rw [← hv, orderOf_dvd_iff_zpow_eq_one]
    exact mul_eq_right.1 h5
  have h7 : (ℓ : ℤ) ∣ j := (by
    exact_mod_cast Nat.isCoprime_iff_coprime.2 (Nat.coprime_two_right.2 hodd) :
      IsCoprime (ℓ : ℤ) 2).dvd_of_dvd_mul_left h6
  rw [← hv, orderOf_dvd_iff_zpow_eq_one] at h7
  rw [h7, one_mul] at h3
  exact mul_inv_eq_iff_eq_mul.1 h3

end Group

/-! ### The elements that keep each block -/

variable {ℓ m : ℕ} {Y : Type}

/-- The elements of `H` that keep each block of `β`. -/
def blockKer (H : Subgroup (Equiv.Perm Y)) (β : Y → ZMod ℓ) : Subgroup (Equiv.Perm Y) where
  carrier := {g | g ∈ H ∧ ∀ x, β (g x) = β x}
  one_mem' := ⟨one_mem _, fun _ => rfl⟩
  mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, fun x => (ha.2 _).trans (hb.2 x)⟩
  inv_mem' := fun {g} hg => ⟨inv_mem hg.1, fun x => by simpa using (hg.2 (g⁻¹ x)).symm⟩

/-- Their action on the block `i`. -/
def blockHom (H : Subgroup (Equiv.Perm Y)) (β : Y → ZMod ℓ) (i : ZMod ℓ) :
    blockKer H β →* Equiv.Perm {x // β x = i} :=
  restrictHom (S := fun x => β x = i) (blockKer H β) fun g hg x => by rw [hg.2 x]

variable {H : Subgroup (Equiv.Perm Y)} {β : Y → ZMod ℓ}

theorem blockHom_eq_iff {i : ZMod ℓ} {a b : blockKer H β} :
    blockHom H β i a = blockHom H β i b ↔ ∀ x, β x = i → a.1 x = b.1 x :=
  ⟨fun h x hx => congrArg Subtype.val (Equiv.congr_fun h ⟨x, hx⟩),
    fun h => Equiv.ext fun x => Subtype.ext (h x.1 x.2)⟩

theorem blockHom_eq_one_iff {i : ZMod ℓ} {a : blockKer H β} :
    blockHom H β i a = 1 ↔ ∀ x, β x = i → a.1 x = x := by
  rw [← map_one (blockHom H β i), blockHom_eq_iff]
  exact Iff.rfl

/-- A group of elements of `K` with a cycle on the block `i` is transitive there. -/
theorem isPretransitive_map {i : ZMod ℓ} {L : Subgroup (blockKer H β)} {z : blockKer H β}
    (hzL : z ∈ L) (hz : ∀ x y, β x = β y → z.1.SameCycle x y) :
    MulAction.IsPretransitive (L.map (blockHom H β i)) {x // β x = i} :=
  ⟨fun x y => by
    obtain ⟨k, hk⟩ := hz x.1 y.1 (x.2.trans y.2.symm)
    exact ⟨⟨blockHom H β i (z ^ k), Subgroup.mem_map_of_mem _ (zpow_mem hzL k)⟩, Subtype.ext hk⟩⟩

theorem shift_inv {u : Equiv.Perm Y} {c : ZMod ℓ} (hu : ∀ x, β (u x) = β x + c) (x : Y) :
    β (u⁻¹ x) = β x - c := by
  have := hu (u⁻¹ x)
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at this
  rw [this, add_sub_cancel_right]

theorem shift_pow {u : Equiv.Perm Y} (hu : ∀ x, β (u x) = β x + 1) (n : ℕ) (x : Y) :
    β ((u ^ n) x) = β x + n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hu, ih]; push_cast; ring

theorem conj_mem_blockKer {u k : Equiv.Perm Y} {c : ZMod ℓ} (huH : u ∈ H)
    (hu : ∀ x, β (u x) = β x + c) (hk : k ∈ blockKer H β) : u * k * u⁻¹ ∈ blockKer H β :=
  ⟨mul_mem (mul_mem huH hk.1) (inv_mem huH), fun x => by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hu, hk.2, shift_inv hu, sub_add_cancel]⟩

variable [Finite Y]

/-- An element of `K` in an `ℓ`-group has order `1` or `ℓ` on a block of fewer than `ℓ ^ 2`
points. -/
theorem blockHom_pow_eq_one (hℓ : ℓ.Prime) {i : ZMod ℓ} (h2 : Nat.card {x // β x = i} < ℓ ^ 2)
    {P : Subgroup (Equiv.Perm Y)} (hP : IsPGroup ℓ P) {k : blockKer H β} (hk : k.1 ∈ P) :
    blockHom H β i k ^ ℓ = 1 := by
  obtain ⟨j, hj⟩ := hP ⟨k.1, hk⟩
  refine pow_eq_one_of_card_lt hℓ h2 (k := j) ?_
  rw [← map_pow, blockHom_eq_one_iff]
  intro x _
  exact Equiv.congr_fun (congrArg Subtype.val hj) x

/-! ### The split case -/

/-- In each transitive group of permutations of `m` points, a normal subgroup `≠ 1` has all the
elements of order `ℓ`. -/
def NormalMem (ℓ m : ℕ) : Prop :=
  ∀ (X : Type) [Finite X] (G : Subgroup (Equiv.Perm X)) [MulAction.IsPretransitive G X],
    Nat.card X = m → ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → ∀ v : G, v ^ ℓ = 1 → v ∈ N

/-- What the step on `ℓ` blocks of `m` points uses on one block. -/
structure BlockFacts (ℓ m : ℕ) : Prop where
  prime : ℓ.Prime
  lt : ℓ < m
  lt_of_dvd : ∀ d, d ∣ m → d ≠ m → d < ℓ
  not_isPrimePow : ¬ IsPrimePow m
  normalMem : NormalMem ℓ m

theorem BlockFacts.lt_sq (hB : BlockFacts ℓ m) : m < ℓ ^ 2 := by
  have h1 := hB.prime.one_lt.trans hB.lt
  obtain ⟨p, hp, e, rfl⟩ := Nat.exists_prime_and_dvd h1.ne'
  have hp2 := hp.two_le
  have he : e ≠ 0 := by rintro rfl; simp at h1
  have h2 := hB.lt_of_dvd p (dvd_mul_right _ _) fun h => hB.not_isPrimePow (h ▸ hp.isPrimePow)
  have h3 := hB.lt_of_dvd e (dvd_mul_left _ _) (by nlinarith [Nat.pos_of_ne_zero he])
  rw [sq]
  exact Nat.mul_lt_mul'' h2 h3

theorem BlockFacts.odd (hB : BlockFacts ℓ m) : Odd ℓ := by
  refine hB.prime.odd_of_ne_two fun h => hB.not_isPrimePow (Nat.Prime.isPrimePow ?_)
  have h1 := hB.lt
  refine Nat.prime_def.2 ⟨by omega, fun d hd => or_iff_not_imp_right.2 fun h2 => ?_⟩
  have := hB.lt_of_dvd d hd h2
  have : d ≠ 0 := by rintro rfl; rw [zero_dvd_iff] at hd; omega
  omega

/-- On one block, two elements `≠ 1` do not commute up to conjugation. -/
theorem BlockFacts.exists_not_commute_conj (hB : BlockFacts ℓ m) {X : Type} [Finite X]
    (G : Subgroup (Equiv.Perm X)) [MulAction.IsPretransitive G X] (hcard : Nat.card X = m)
    {v c : Equiv.Perm X} (hvG : v ∈ G) (hv : orderOf v = ℓ) (hcG : c ∈ G)
    (hc : ∀ x y, c.SameCycle x y) {x y : G} (hx : x ≠ 1) (hy : y ≠ 1) :
    ∃ g : G, ¬ Commute x (g * y * g⁻¹) := by
  obtain ⟨hℓ, h1, h2, hm, -⟩ := hB
  subst hcard
  have := isPreprimitive_of_orderOf hℓ h2 hvG hv
  have h3 := hℓ.one_lt.trans h1
  have : Nonempty X := (Nat.card_pos_iff.1 (by omega)).1
  have := two_pretransitive_of_isFullCycle (IsFullCycle.of_sameCycle hc) hcG h3
    fun h => hm h.isPrimePow
  exact Squarefree.exists_not_commute_conj hm h3 hx hy

omit [Finite Y] in
/-- An element that is the identity on a block commutes there with each element of `K`. -/
theorem commutator_apply_eq {a b : Equiv.Perm Y} (ha : a ∈ blockKer H β) (hb : b ∈ blockKer H β)
    {j : ZMod ℓ} (h : (∀ x, β x = j → a x = x) ∨ ∀ x, β x = j → b x = x) (x : Y) (hx : β x = j) :
    (a * b * a⁻¹ * b⁻¹) x = x := by
  have hinv : ∀ {g : Equiv.Perm Y}, g ∈ blockKer H β → (∀ x, β x = j → g x = x) →
      ∀ x, β x = j → g⁻¹ x = x := fun _ h x hx => Equiv.Perm.inv_eq_iff_eq.2 (h x hx).symm
  simp only [Equiv.Perm.mul_apply]
  rcases h with h | h
  · have h1 : β (b⁻¹ x) = j := ((inv_mem hb).2 x).trans hx
    rw [hinv ha h _ h1, ← Equiv.Perm.mul_apply b, mul_inv_cancel, Equiv.Perm.one_apply, h x hx]
  · have h1 : β (a⁻¹ x) = j := ((inv_mem ha).2 x).trans hx
    rw [hinv hb h x hx, h _ h1, ← Equiv.Perm.mul_apply a, mul_inv_cancel, Equiv.Perm.one_apply]

/-- **If `K` is not faithful on some block, some element `≠ 1` of `K` moves the points of one block
only**, for each block. -/
theorem exists_single (hcard : ∀ i, Nat.card {x // β x = i} = m)
    (hB : BlockFacts ℓ m)
    {u z : Equiv.Perm Y} (huH : u ∈ H) (hβu : ∀ x, β (u x) = β x + 1) (hz : z ∈ blockKer H β)
    (hzc : ∀ x y, β x = β y → z.SameCycle x y)
    (hord : ∀ i, ∃ a, orderOf (blockHom H β i a) = ℓ)
    (hF : ∃ k ∈ blockKer H β, k ≠ 1 ∧ ∃ i, ∀ x, β x = i → k x = x) (i : ZMod ℓ) :
    ∃ g ∈ blockKer H β, g ≠ 1 ∧ ∀ x, β x ≠ i → g x = x := by
  classical
  have : Fact ℓ.Prime := ⟨hB.prime⟩
  -- the blocks where an element moves a point
  let M : Equiv.Perm Y → Finset (ZMod ℓ) := fun g =>
    Finset.univ.filter fun i => ∃ x, β x = i ∧ g x ≠ x
  have hMn : ∀ {g : Equiv.Perm Y} {j}, j ∉ M g ↔ ∀ x, β x = j → g x = x := fun {g j} => by
    simp [M]
  have hM : ∀ {g : Equiv.Perm Y} {j}, j ∈ M g ↔ ∃ x, β x = j ∧ g x ≠ x := fun {g j} => by
    simp [M]
  obtain ⟨k0, hk0, hk1, j0, hj0⟩ := hF
  obtain ⟨g, ⟨hgK, hg1⟩, hmin⟩ := Set.exists_min_image {g | g ∈ blockKer H β ∧ g ≠ 1}
    (fun g => (M g).card) (Set.toFinite _) ⟨k0, hk0, hk1⟩
  have huniv : M g ≠ Finset.univ := fun h => by
    have h3 := hmin k0 ⟨hk0, hk1⟩
    simp only [h] at h3
    have h4 := Finset.eq_univ_of_card (M k0) (le_antisymm (Finset.card_le_univ _) h3)
    exact hMn.2 hj0 (h4 ▸ Finset.mem_univ j0)
  have hshift : ∀ n : ℕ, ∀ k ∈ blockKer H β, u ^ n * k * (u ^ n)⁻¹ ∈ blockKer H β := fun n k hk =>
    conj_mem_blockKer (pow_mem huH n) (shift_pow hβu n) hk
  have hMs : ∀ (n : ℕ) (k : Equiv.Perm Y) (j : ZMod ℓ),
      j ∈ M (u ^ n * k * (u ^ n)⁻¹) ↔ j - n ∈ M k := fun n k j => by
    rw [hM, hM]
    constructor
    · rintro ⟨x, hx, h⟩
      refine ⟨(u ^ n)⁻¹ x, by rw [shift_inv (shift_pow hβu n), hx], fun h3 => h ?_⟩
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h3, ← Equiv.Perm.mul_apply, mul_inv_cancel,
        Equiv.Perm.one_apply]
    · rintro ⟨x, hx, h⟩
      refine ⟨(u ^ n) x, by rw [shift_pow hβu, hx, sub_add_cancel], fun h3 => h ?_⟩
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply (u ^ n)⁻¹,
        inv_mul_cancel, Equiv.Perm.one_apply] at h3
      exact (u ^ n).injective h3
  obtain ⟨y0, hy0⟩ := exists_moved hg1
  have hi0 : β y0 ∈ M g := hM.2 ⟨y0, rfl, hy0⟩
  -- `g` moves points of one block
  have hone : ∀ x, β x ≠ β y0 → g x = x := by
    by_contra! hcon
    obtain ⟨y1, hy1, hgy1⟩ := hcon
    have hi1 : β y1 ∈ M g := hM.2 ⟨y1, rfl, hgy1⟩
    set t : ZMod ℓ := β y1 - β y0 with ht
    have ht0 : t ≠ 0 := sub_ne_zero.2 hy1
    set g' := u ^ t.val * g * (u ^ t.val)⁻¹ with hg'
    have hg'K : g' ∈ blockKer H β := hshift _ g hgK
    have hMg' : ∀ j, j ∈ M g' ↔ j - t ∈ M g := fun j => by
      rw [hg', hMs, ZMod.natCast_zmod_val]
    -- a block moved by `g` and not by `g'`
    obtain ⟨j, hj, hj'⟩ : ∃ j ∈ M g, j ∉ M g' := by
      by_contra! hsub
      refine huniv (Finset.eq_univ_iff_forall.2 fun j => ?_)
      have h3 : ∀ n : ℕ, β y0 - n * t ∈ M g := fun n => by
        induction n with
        | zero => simpa using hi0
        | succ n ih =>
          have := (hMg' _).1 (hsub _ ih)
          have e : β y0 - ((n + 1 : ℕ) : ZMod ℓ) * t = β y0 - n * t - t := by push_cast; ring
          rwa [e]
      have h4 := h3 ((β y0 - j) * t⁻¹).val
      rwa [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ ht0, mul_one, sub_sub_cancel] at h4
    -- `g` commutes with all the conjugates of `g'`
    have hcomm : ∀ k ∈ blockKer H β, Commute g (k * g' * k⁻¹) := by
      intro k hk
      have hcK : k * g' * k⁻¹ ∈ blockKer H β := mul_mem (mul_mem hk hg'K) (inv_mem hk)
      have hCK : g * (k * g' * k⁻¹) * g⁻¹ * (k * g' * k⁻¹)⁻¹ ∈ blockKer H β :=
        mul_mem (mul_mem (mul_mem hgK hcK) (inv_mem hgK)) (inv_mem hcK)
      have hC1 : g * (k * g' * k⁻¹) * g⁻¹ * (k * g' * k⁻¹)⁻¹ = 1 := by
        by_contra hC1
        refine absurd (hmin _ ⟨hCK, hC1⟩) (not_le.2 (Finset.card_lt_card ?_))
        refine (Finset.ssubset_iff_of_subset fun l hl => ?_).2 ⟨j, hj, ?_⟩
        · by_contra h
          exact hMn.2 (commutator_apply_eq hgK hcK (.inl (hMn.1 h))) hl
        · refine hMn.2 (commutator_apply_eq hgK hcK (.inr fun x hx => ?_))
          have h3 : β (k⁻¹ x) = j := ((inv_mem hk).2 x).trans hx
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hMn.1 hj' _ h3, ← Equiv.Perm.mul_apply,
            mul_inv_cancel, Equiv.Perm.one_apply]
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at hC1
      exact hC1
    -- this is impossible on the block of `y1`
    set φ := blockHom H β (β y1) with hφ
    obtain ⟨a, ha⟩ := hord (β y1)
    have := isPretransitive_map (i := β y1) (L := ⊤) (z := ⟨z, hz⟩) trivial hzc
    have hne : ∀ k : blockKer H β, β y1 ∈ M k.1 → (⟨φ k, Subgroup.mem_map_of_mem _ trivial⟩ :
        (⊤ : Subgroup (blockKer H β)).map φ) ≠ 1 := fun k hk h => by
      obtain ⟨x, hx, h3⟩ := hM.1 hk
      exact h3 (blockHom_eq_one_iff.1 (congrArg Subtype.val h) x hx)
    have hzφ : ∀ x y, (φ ⟨z, hz⟩).SameCycle x y := fun x y => by
      obtain ⟨k, hk⟩ := hzc x.1 y.1 (x.2.trans y.2.symm)
      exact ⟨k, by rw [← map_zpow]; exact Subtype.ext hk⟩
    obtain ⟨⟨_, k, hkt, rfl⟩, h3⟩ := hB.exists_not_commute_conj ((⊤ : Subgroup _).map φ)
      (hcard _) (Subgroup.mem_map_of_mem φ (Subgroup.mem_top a)) ha
      (Subgroup.mem_map_of_mem φ (Subgroup.mem_top ⟨z, hz⟩)) hzφ (hne ⟨g, hgK⟩ hi1)
      (hne ⟨g', hg'K⟩ ((hMg' _).2 (by rw [ht, sub_sub_cancel]; exact hi0)))
    refine h3 (Subtype.ext ?_)
    have h4 : Commute (⟨g, hgK⟩ : blockKer H β) (k * ⟨g', hg'K⟩ * k⁻¹) :=
      Subtype.ext (hcomm k.1 k.2).eq
    simpa using (h4.map φ).eq
  -- carry it to the block `i`
  refine ⟨_, hshift (i - β y0).val g hgK, fun h => hg1 ?_, fun x hx => ?_⟩
  · rw [mul_inv_eq_one, mul_eq_left] at h
    exact h
  · refine hMn.1 (fun h => ?_) x rfl
    rw [hMs, ZMod.natCast_zmod_val] at h
    obtain ⟨y, hy, hgy⟩ := hM.1 h
    exact hgy (hone y fun h3 => hx (by rw [h3] at hy; linear_combination -hy))

/-- **The step on `ℓ` blocks of `m` points**, from the facts on one block and the case where `K` is
faithful on each block. -/
theorem exists_conj_eq_of_blockFacts (hcard : ∀ i, Nat.card {x // β x = i} = m)
    (hB : BlockFacts ℓ m) {P : Subgroup (Equiv.Perm Y)} (hPH : P ≤ H) (hP : IsPGroup ℓ P)
    {u w z : Equiv.Perm Y} (huP : u ∈ P) (hwP : w ∈ P) (hu : u ^ ℓ = 1) (hw : w ^ ℓ = 1)
    (hβu : ∀ x, β (u x) = β x + 1)
    (hβw : ∀ x, β (w x) = β x + 1) (hz : z ∈ blockKer H β)
    (hzc : ∀ x y, β x = β y → z.SameCycle x y)
    (hfaith : (∀ k ∈ blockKer H β, ∀ i, (∀ x, β x = i → k x = x) → k = 1) → w = u) :
    ∃ h ∈ H, h * u * h⁻¹ = w := by
  classical
  have hℓ := hB.prime
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have h2 := fun i => (hcard i).trans_lt hB.lt_sq
  by_cases hne : w = u
  · exact ⟨1, one_mem _, by simp [hne]⟩
  by_cases hF : ∀ k ∈ blockKer H β, ∀ i, (∀ x, β x = i → k x = x) → k = 1
  · exact absurd (hfaith hF) hne
  push Not at hF
  obtain ⟨k0, hk0, i0, hi0, hk1⟩ := hF
  -- an element of order `ℓ` on each block
  have hvK : w * u⁻¹ ∈ blockKer H β := ⟨hPH (mul_mem hwP (inv_mem huP)), fun x => by
    rw [Equiv.Perm.mul_apply, hβw, shift_inv hβu, sub_add_cancel]⟩
  have hord : ∀ i, ∃ a, orderOf (blockHom H β i a) = ℓ := by
    intro i
    obtain ⟨y, hy⟩ := exists_moved (v := w * u⁻¹) fun h => hne (mul_inv_eq_one.1 h)
    set n := (i - β y).val with hn
    refine ⟨⟨_, conj_mem_blockKer (pow_mem (hPH huP) n) (shift_pow hβu n) hvK⟩,
      orderOf_eq_prime (blockHom_pow_eq_one hℓ (h2 i) hP
        (mul_mem (mul_mem (pow_mem huP n) (mul_mem hwP (inv_mem huP)))
          (inv_mem (pow_mem huP n)))) fun h => ?_⟩
    have h3 := blockHom_eq_one_iff.1 h ((u ^ n) y) (by
      rw [shift_pow hβu, hn, ZMod.natCast_zmod_val]; ring)
    change (u ^ n * (w * u⁻¹) * (u ^ n)⁻¹) ((u ^ n) y) = _ at h3
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply (u ^ n)⁻¹,
      inv_mul_cancel, Equiv.Perm.one_apply] at h3
    exact hy ((u ^ n).injective h3)
  have hsing := exists_single hcard hB (hPH huP) hβu hz hzc hord ⟨k0, hk0, hk1, i0, hi0⟩
  -- the restriction of an element of `P` to one block is in `K`
  have hres : ∀ k ∈ blockKer H β, k ∈ P → ∀ i, ∃ k' ∈ blockKer H β,
      (∀ x, β x = i → k' x = k x) ∧ ∀ x, β x ≠ i → k' x = x := by
    intro k hk hkP i
    let N : Subgroup (blockKer H β) :=
      { carrier := {a | ∀ x, β x ≠ i → a.1 x = x}
        one_mem' := fun _ _ => rfl
        mul_mem' := fun {a b} ha hb x hx => by
          change a.1 (b.1 x) = x
          rw [hb x hx, ha x hx]
        inv_mem' := fun {a} ha x hx => Equiv.Perm.inv_eq_iff_eq.2 (ha x hx).symm }
    have hN : N.Normal := ⟨fun a ha b x hx => by
      change b.1 (a.1 (b.1⁻¹ x)) = x
      rw [ha _ (by rw [(inv_mem b.2).2]; exact hx), ← Equiv.Perm.mul_apply, mul_inv_cancel,
        Equiv.Perm.one_apply]⟩
    set φ := blockHom H β i with hφ
    have hT := isPretransitive_map (i := i) (L := ⊤) (z := ⟨z, hz⟩) trivial hzc
    rw [← MonoidHom.range_eq_map] at hT
    have hN' : (N.map φ.rangeRestrict).Normal := hN.map _ φ.rangeRestrict_surjective
    have hbot : N.map φ.rangeRestrict ≠ ⊥ := fun h => by
      obtain ⟨g, hgK, hg1, hg⟩ := hsing i
      have h3 : φ.rangeRestrict ⟨g, hgK⟩ ∈ N.map φ.rangeRestrict :=
        Subgroup.mem_map_of_mem _ (show (⟨g, hgK⟩ : blockKer H β) ∈ N from hg)
      rw [h, Subgroup.mem_bot] at h3
      have h4 := blockHom_eq_one_iff.1 (congrArg Subtype.val h3)
      refine hg1 (Equiv.ext fun x => ?_)
      by_cases hx : β x = i
      · exact h4 x hx
      · exact hg x hx
    obtain ⟨k', hk', h3⟩ := hB.normalMem _ φ.range (hcard i)
      (N.map φ.rangeRestrict) hbot (φ.rangeRestrict ⟨k, hk⟩) (Subtype.ext (by
        simpa using blockHom_pow_eq_one hℓ (h2 i) hP (k := ⟨k, hk⟩) hkP))
    exact ⟨k'.1, k'.2, blockHom_eq_iff.1 (congrArg Subtype.val h3), hk'⟩
  -- glue
  set κ : ZMod ℓ → Equiv.Perm Y := fun i => w ^ i.val * (u ^ i.val)⁻¹ with hκ
  have hκK : ∀ i, κ i ∈ blockKer H β ∧ κ i ∈ P := fun i =>
    ⟨⟨hPH (mul_mem (pow_mem hwP _) (inv_mem (pow_mem huP _))), fun x => by
      rw [hκ, Equiv.Perm.mul_apply, shift_pow hβw, shift_inv (shift_pow hβu _), sub_add_cancel]⟩,
      mul_mem (pow_mem hwP _) (inv_mem (pow_mem huP _))⟩
  have hglue : ∀ T : Finset (ZMod ℓ), ∃ h ∈ blockKer H β, (∀ x, β x ∈ T → h x = κ (β x) x) ∧
      ∀ x, β x ∉ T → h x = x := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, by simp, fun _ _ => rfl⟩
    | insert i T hi ih =>
      obtain ⟨h, hh, h3, h4⟩ := ih
      obtain ⟨k', hk', h5, h6⟩ := hres (κ i) (hκK i).1 (hκK i).2 i
      refine ⟨h * k', mul_mem hh hk', fun x hx => ?_, fun x hx => ?_⟩
      · rw [Equiv.Perm.mul_apply]
        by_cases hxi : β x = i
        · rw [h4 _ (by rw [hk'.2, hxi]; exact hi), h5 x hxi, hxi]
        · rw [h6 x hxi, h3 x ((Finset.mem_insert.1 hx).resolve_left hxi)]
      · rw [Finset.mem_insert, not_or] at hx
        rw [Equiv.Perm.mul_apply, h6 x hx.1, h4 x hx.2]
  obtain ⟨h, hh, h3, -⟩ := hglue Finset.univ
  refine ⟨h, hh.1, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  refine Equiv.ext fun x => ?_
  have hval : (β x + 1).val = ((β x).val + 1) % ℓ := by
    rw [ZMod.val_add, ZMod.val_one'' hℓ.one_lt.ne']
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h3 _ (Finset.mem_univ _),
    h3 _ (Finset.mem_univ _), hβu, hκ]
  simp only
  rw [hval, ← pow_eq_pow_mod _ hw, ← pow_eq_pow_mod _ hu, pow_succ', pow_succ, mul_inv_rev,
    ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply]
  congr 1
  group

/-! ### The faithful case -/

/-- If `K` is faithful on the block 0, `ℓ ^ 2` does not divide its order, and `w ≠ u`, then
`v = w u⁻¹` has order `ℓ` and commutes with `u` and `w`. -/
theorem exists_div_of_faithful (hℓ : ℓ.Prime) (h2 : Nat.card {x // β x = 0} < ℓ ^ 2)
    (hsq : ¬ ℓ ^ 2 ∣ Nat.card (blockKer H β))
    {P : Subgroup (Equiv.Perm Y)} (hPH : P ≤ H) (hP : IsPGroup ℓ P) {u w : Equiv.Perm Y}
    (huP : u ∈ P) (hwP : w ∈ P) (hu : u ^ ℓ = 1) (hβu : ∀ x, β (u x) = β x + 1)
    (hβw : ∀ x, β (w x) = β x + 1) (hinj : Function.Injective (blockHom H β 0)) (hne : w ≠ u) :
    ∃ v : blockKer H β, v.1 = w * u⁻¹ ∧ orderOf v = ℓ ∧ Commute u v.1 ∧ Commute w v.1 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  set φ := blockHom H β 0 with hφ
  obtain ⟨v, hv⟩ : ∃ v : blockKer H β, v.1 = w * u⁻¹ :=
    ⟨⟨_, hPH (mul_mem hwP (inv_mem huP)), fun x => by
      rw [Equiv.Perm.mul_apply, hβw, shift_inv hβu, sub_add_cancel]⟩, rfl⟩
  have hvP : v.1 ∈ P := hv ▸ mul_mem hwP (inv_mem huP)
  have hvo : orderOf v = ℓ := orderOf_eq_prime (hinj (by
    rw [map_pow, map_one]; exact blockHom_pow_eq_one hℓ h2 hP hvP))
    fun h => hne (by rw [h] at hv; exact (mul_inv_eq_one.1 hv.symm))
  -- the elements of `K` in `P` are the powers of `v`
  set Q : Subgroup (blockKer H β) := P.comap (blockKer H β).subtype with hQdef
  have hQp : IsPGroup ℓ Q := fun g => by
    obtain ⟨j, hj⟩ := hP ⟨g.1.1, g.2⟩
    exact ⟨j, Subtype.ext (Subtype.ext ((congrArg Subtype.val hj :)))⟩
  obtain ⟨j, hj⟩ := IsPGroup.iff_card.1 hQp
  have h4 : j ≤ 1 := by
    by_contra! h4
    exact hsq (((pow_dvd_pow ℓ h4).trans hj.symm.dvd).trans (Subgroup.card_subgroup_dvd_card Q))
  have h5 : Subgroup.zpowers v = Q := Subgroup.eq_of_le_of_card_ge
    ((Subgroup.zpowers_le).2 hvP) (by
      rw [Nat.card_zpowers, hvo, hj]
      exact (Nat.pow_le_pow_right hℓ.pos h4).trans (pow_one ℓ).le)
  obtain ⟨i, hi⟩ : (⟨_, conj_mem_blockKer (hPH huP) hβu v.2⟩ : blockKer H β) ∈
      Subgroup.zpowers v := h5 ▸ mul_mem (mul_mem huP hvP) (inv_mem huP)
  have huv : Commute u v.1 := commute_of_conj_mem_zpowers hℓ ((Subgroup.orderOf_coe v).trans hvo) hu
    ⟨i, congrArg Subtype.val hi⟩
  refine ⟨v, hv, hvo, huv, ?_⟩
  rw [show w = v.1 * u by rw [hv, inv_mul_cancel_right]]
  exact (Commute.refl _).mul_left huv

/-- On blocks of fewer than `2 ℓ` points, `ℓ ^ 2` does not divide the order of `K`. -/
theorem not_sq_dvd_card_blockKer (hℓ : ℓ.Prime) (h2 : Nat.card {x // β x = 0} < 2 * ℓ)
    (hinj : Function.Injective (blockHom H β 0)) : ¬ ℓ ^ 2 ∣ Nat.card (blockKer H β) := by
  rw [← Subgroup.card_top (G := blockKer H β), ← Subgroup.card_map_of_injective hinj]
  exact not_sq_dvd_card hℓ h2 _

omit [Finite Y] in
/-- The elements of `K` that commute with `t` contain a group that is transitive on the block 0, if
`t` commutes with an element that turns every block in one cycle. -/
theorem exists_transitive_commute {t ζ : Equiv.Perm Y} {v : blockKer H β} (hζ : ζ ∈ blockKer H β)
    (hζc : ∀ x y, β x = β y → ζ.SameCycle x y) (htζ : Commute t ζ) (htv : Commute t v.1) :
    ∃ L : Subgroup (blockKer H β), MulAction.IsPretransitive (L.map (blockHom H β 0))
      {x // β x = 0} ∧ v ∈ L ∧ ∀ k ∈ L, Commute t k.1 := by
  refine ⟨(Subgroup.centralizer {t}).comap (blockKer H β).subtype,
    isPretransitive_map (z := ⟨ζ, hζ⟩) ?_ hζc, ?_, fun k hk => ?_⟩
  · exact Subgroup.mem_centralizer_singleton_iff.2 htζ.symm.eq
  · exact Subgroup.mem_centralizer_singleton_iff.2 htv.symm.eq
  · exact (Subgroup.mem_centralizer_singleton_iff.1 hk).symm

/-- **If `K` is faithful on each block, `w = u`**, when `ℓ ^ 2` does not divide the order of `K` and
the powers of an element `v` of order `ℓ` of `K` have index at most 2 in the group of the elements
that commute with `v`. -/
theorem eq_of_faithful (hB : BlockFacts ℓ m) (hsq : ¬ ℓ ^ 2 ∣ Nat.card (blockKer H β))
    (hC : ∀ v k k' : blockKer H β, orderOf v = ℓ → Commute k v → Commute k' v →
      k ∉ Subgroup.zpowers v → k' ∉ Subgroup.zpowers v → k * k' ∈ Subgroup.zpowers v)
    (hcard : ∀ i, Nat.card {x // β x = i} = m)
    {P : Subgroup (Equiv.Perm Y)} (hPH : P ≤ H) (hP : IsPGroup ℓ P) {u w z z' : Equiv.Perm Y}
    (huP : u ∈ P) (hwP : w ∈ P) (hu : u ^ ℓ = 1) (hβu : ∀ x, β (u x) = β x + 1)
    (hβw : ∀ x, β (w x) = β x + 1) (hz : z ∈ blockKer H β) (hz' : z' ∈ blockKer H β)
    (hzc : ∀ x y, β x = β y → z.SameCycle x y) (hzc' : ∀ x y, β x = β y → z'.SameCycle x y)
    (hzu : Commute u z) (hzw : Commute w z') (hinj : Function.Injective (blockHom H β 0)) :
    w = u := by
  by_contra hne
  have hodd := hB.odd
  have hlt := hB.lt_sq
  obtain ⟨hℓ, h1, -, -, hN⟩ := hB
  obtain rfl := hcard 0
  obtain ⟨v, hv, hvo, huv, hwv⟩ :=
    exists_div_of_faithful hℓ hlt hsq hPH hP huP hwP hu hβu hβw hinj hne
  set φ := blockHom H β 0 with hφ
  have hφo : orderOf (φ v) = ℓ := (orderOf_injective φ hinj v).trans hvo
  -- an element that normalises `⟨v⟩` and does not commute with `v`
  have hM : ∀ (t ζ : Equiv.Perm Y), ζ ∈ blockKer H β →
      (∀ x y, β x = β y → ζ.SameCycle x y) → Commute t ζ → Commute t v.1 →
      ∃ n : blockKer H β, n * v * n⁻¹ ∈ Subgroup.zpowers v ∧ ¬ Commute n v ∧ Commute t n.1 := by
    intro t ζ hζ hζc ht1 ht2
    obtain ⟨L, hL, hvL, hLt⟩ := exists_transitive_commute hζ hζc ht1 ht2
    obtain ⟨_, ⟨n, hn, rfl⟩, ⟨i, hi⟩, h4⟩ := exists_normalizes_not_commute (G := L.map φ) hℓ
      (fun h => hsq (h.trans (by
        rw [Subgroup.card_map_of_injective hinj]; exact Subgroup.card_subgroup_dvd_card L))) h1
      (Subgroup.mem_map_of_mem _ hvL) hφo
      fun N _ hN1 => hN _ _ rfl N hN1 _ (Subtype.ext (by
        have h := pow_orderOf_eq_one (φ v)
        rwa [hφo] at h))
    exact ⟨n, ⟨i, hinj ((map_zpow φ v i).trans (hi.trans (by simp [hφ])))⟩,
      fun h => h4 (h.map φ), hLt n hn⟩
  obtain ⟨n, hnn, hnv, hun⟩ := hM u z hz hzc hzu huv
  obtain ⟨n', hnn', hnv', hwn'⟩ := hM w z' hz' hzc' hzw hwv
  have hvo' : orderOf v.1 = ℓ := (Subgroup.orderOf_coe v).trans hvo
  have hcoe : ∀ {k : blockKer H β}, k ∈ Subgroup.zpowers v → k.1 ∈ Subgroup.zpowers v.1 := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  -- `w` commutes with the elements of `K` that commute with `v`
  have hw : ∀ k : blockKer H β, Commute k v → Commute w k.1 := by
    intro k hk
    by_cases hkv : k ∈ Subgroup.zpowers v
    · obtain ⟨i, hi⟩ := hcoe hkv
      exact hi ▸ hwv.zpow_right i
    obtain ⟨s, hs⟩ : ∃ s : blockKer H β, s.1 = w * k.1 * w⁻¹ :=
      ⟨⟨_, conj_mem_blockKer (hPH hwP) hβw k.2⟩, rfl⟩
    have hk' : Commute k.1 v.1 := congrArg Subtype.val hk.eq
    have hsv : Commute s v := Subtype.ext (by
      change s.1 * v.1 = v.1 * s.1
      rw [hs]
      exact ((hwv.mul_left hk').mul_left hwv.inv_left).eq)
    have hs1 : s ∉ Subgroup.zpowers v := by
      rintro ⟨i, hi⟩
      refine hkv ⟨i, Subtype.ext ?_⟩
      have h4 : v.1 ^ i = w * k.1 * w⁻¹ := (congrArg Subtype.val hi).trans hs
      have h5 := (hwv.zpow_right i).eq
      rw [h4, inv_mul_cancel_right] at h5
      exact h4.trans (mul_left_cancel h5)
    exact commute_of_sq_mem hodd hvo' hwv hk' (hcoe (hC v k k hvo hk hk hkv hkv))
      (hs ▸ hcoe (hC v s k⁻¹ hvo hsv hk.inv_left hs1 fun h => hkv ((inv_mem_iff).1 h)))
  have hkv : Commute (n⁻¹ * n' * n * n'⁻¹) v := by
    simpa using commute_commutator (g := n⁻¹) (m := n')
      (by simpa using inv_conj_mem_zpowers hnn) hnn'
  rcases commute_of_normalizers hℓ hvo'
    (show w = v.1 * u by rw [hv, inv_mul_cancel_right]) hun hwn'
    (hcoe (inv_conj_mem_zpowers hnn))
    (show Commute (n⁻¹ * n' * n * n'⁻¹).1 v.1 from congrArg Subtype.val hkv.eq) (hw _ hkv)
    with h4 | h4
  · exact hnv (Subtype.ext h4.eq)
  · exact hnv' (Subtype.ext h4.eq)

/-- **If `K` is faithful on each block, `w = u`**, for blocks of `ℓ + 3` points or more. -/
theorem eq_of_faithful_of_large (hB : BlockFacts ℓ m) (h3 : ℓ + 3 ≤ m) (h2 : m < 2 * ℓ)
    (hcard : ∀ i, Nat.card {x // β x = i} = m)
    {P : Subgroup (Equiv.Perm Y)} (hPH : P ≤ H) (hP : IsPGroup ℓ P) {u w z z' : Equiv.Perm Y}
    (huP : u ∈ P) (hwP : w ∈ P) (hu : u ^ ℓ = 1) (hβu : ∀ x, β (u x) = β x + 1)
    (hβw : ∀ x, β (w x) = β x + 1) (hz : z ∈ blockKer H β) (hz' : z' ∈ blockKer H β)
    (hzc : ∀ x y, β x = β y → z.SameCycle x y) (hzc' : ∀ x y, β x = β y → z'.SameCycle x y)
    (hzu : Commute u z) (hzw : Commute w z') (hinj : Function.Injective (blockHom H β 0)) :
    w = u := by
  classical
  have := Fintype.ofFinite Y
  by_contra hne
  have hlt := hB.lt_sq
  have hℓ := hB.prime
  obtain rfl := hcard 0
  obtain ⟨v, hv, hvo, huv, hwv⟩ := exists_div_of_faithful hℓ hlt
    (not_sq_dvd_card_blockKer hℓ h2 hinj) hPH hP huP hwP hu hβu hβw hinj hne
  set φ := blockHom H β 0 with hφ
  have hφo : orderOf (φ v) = ℓ := (orderOf_injective φ hinj v).trans hvo
  -- each even permutation of the block 0 comes from an element of `K` that commutes with `t`
  have hA : ∀ t ζ : Equiv.Perm Y, ζ ∈ blockKer H β → (∀ x y, β x = β y → ζ.SameCycle x y) →
      Commute t ζ → Commute t v.1 →
      ∀ a ∈ alternatingGroup {x // β x = 0}, ∃ k : blockKer H β, φ k = a ∧ Commute t k.1 := by
    intro t ζ hζ hζc htζ htv a ha
    obtain ⟨L, hL, hvL, hLt⟩ := exists_transitive_commute hζ hζc htζ htv
    obtain ⟨k, hk, e⟩ := alternatingGroup_le_of_orderOf (G := L.map φ) hℓ h3 h2
      (Subgroup.mem_map_of_mem _ hvL) hφo ha
    exact ⟨k, e, hLt k hk⟩
  -- so `v` commutes with them on the block 0
  have hv1 : φ v = 1 := eq_one_of_commute_alternating (by omega) fun a ha => by
    obtain ⟨k, hk, huk⟩ := hA u z hz hzc hzu huv a ha
    obtain ⟨k', hk', hwk⟩ := hA w z' hz' hzc' hzw hwv a ha
    obtain rfl : k = k' := hinj (hk.trans hk'.symm)
    have h4 : Commute v k := Subtype.ext (by
      have h5 : Commute v.1 k.1 := by rw [hv]; exact hwk.mul_left huk.inv_left
      exact h5.eq)
    exact hk ▸ h4.map φ
  rw [hv1, orderOf_one] at hφo
  exact hℓ.one_lt.ne hφo

/-! ### The step -/

/-- **The statement of the step on `ℓ` blocks of `m` points**, for all the groups. Three blocks of
four points are in `BCICyclicStepThree.lean`. -/
def BlockStep (ℓ m : ℕ) : Prop :=
  ∀ (Y : Type) [Finite Y] (H P : Subgroup (Equiv.Perm Y)) (β : Y → ZMod ℓ),
    (∀ i, Nat.card {x // β x = i} = m) → P ≤ H → IsPGroup ℓ P →
    ∀ u ∈ P, ∀ w ∈ P, u ^ ℓ = 1 → w ^ ℓ = 1 → (∀ x, β (u x) = β x + 1) →
      (∀ x, β (w x) = β x + 1) → ∀ z ∈ blockKer H β, ∀ z' ∈ blockKer H β,
      (∀ x y, β x = β y → z.SameCycle x y) → (∀ x y, β x = β y → z'.SameCycle x y) →
      Commute u z → Commute w z' → ∃ h ∈ H, h * u * h⁻¹ = w

/-- The step when the group of the elements that keep each block is faithful on each block. -/
def FaithfulStep (ℓ m : ℕ) : Prop :=
  ∀ (Y : Type) [Finite Y] (H P : Subgroup (Equiv.Perm Y)) (β : Y → ZMod ℓ),
    (∀ i, Nat.card {x // β x = i} = m) → P ≤ H → IsPGroup ℓ P →
    ∀ u ∈ P, ∀ w ∈ P, u ^ ℓ = 1 → w ^ ℓ = 1 → (∀ x, β (u x) = β x + 1) →
      (∀ x, β (w x) = β x + 1) → ∀ z ∈ blockKer H β, ∀ z' ∈ blockKer H β,
      (∀ x y, β x = β y → z.SameCycle x y) → (∀ x y, β x = β y → z'.SameCycle x y) →
      Commute u z → Commute w z' → (∀ i, Function.Injective (blockHom H β i)) → w = u

theorem BlockFacts.blockStep (hB : BlockFacts ℓ m) (hF : FaithfulStep ℓ m) : BlockStep ℓ m := by
  intro Y _ H P β hcard hPH hP u huP w hwP hu hw hβu hβw z hz z' hz' hzc hzc' hzu hzw
  refine exists_conj_eq_of_blockFacts hcard hB hPH hP huP hwP hu hw hβu hβw hz hzc fun hK => ?_
  exact hF Y H P β hcard hPH hP u huP w hwP hu hw hβu hβw z hz z' hz' hzc hzc' hzu hzw fun i =>
    (injective_iff_map_eq_one _).2 fun a ha => Subtype.ext (hK a.1 a.2 i (blockHom_eq_one_iff.1 ha))

theorem normalMem_of_lt_two_mul (hℓ : ℓ.Prime) (h1 : ℓ < m) (h2 : m < 2 * ℓ)
    (hm : ¬ IsPrimePow m) : NormalMem ℓ m := by
  intro X _ G _ hcard N _ hN v hv
  classical
  have := Fintype.ofFinite X
  subst hcard
  have : Fact ℓ.Prime := ⟨hℓ⟩
  by_cases hv1 : v = 1
  · exact hv1 ▸ one_mem N
  have hvo := orderOf_eq_prime hv hv1
  have hvo' : orderOf v.1 = ℓ := (Subgroup.orderOf_coe v).trans hvo
  rcases le_or_gt (ℓ + 3) (Nat.card X) with h3 | h3
  · exact mem_of_alternatingGroup_le (by have := hℓ.two_le; omega)
      (alternatingGroup_le_of_orderOf hℓ h3 h2 v.2 hvo') N hN (hℓ.odd_of_ne_two (by omega)) hv
  -- `ℓ + 1` or `ℓ + 2` points: a power of a prime divisor `p` of `m` is not `ℓ`, nor `m - 1`
  have := isPreprimitive_of_orderOf hℓ (fun _ => lt_of_dvd_of_lt_two_mul (by omega) h2) v.2 hvo'
  refine mem_of_dvd_card hℓ (not_sq_dvd_card hℓ h2 G) N ?_ hv
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by have := hℓ.two_le; omega : Nat.card X ≠ 1)
  refine dvd_card_of_normal hℓ (hvo ▸ orderOf_dvd_natCard v) hm hp hpm
    (h2.trans_le (Nat.mul_le_mul_right ℓ hp.two_le)) (fun b hb => ?_) N hN
  by_contra! h4
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · have := hℓ.two_le
    rw [pow_zero] at h4
    omega
  have hpb : p ∣ p ^ b := dvd_pow_self p hb0.ne'
  obtain h5 | h5 : p ^ b = ℓ ∨ Nat.card X = p ^ b + 1 := by omega
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hℓ).1 (h5 ▸ hpb)
    exact (lt_of_dvd_of_lt_two_mul (by omega) h2 hpm h1.ne).ne rfl
  · rw [h5, Nat.dvd_add_right hpb] at hpm
    exact hp.one_lt.ne' (Nat.dvd_one.1 hpm)

/-- **The step on `ℓ` blocks of `m` points**, for `ℓ < m < 2 ℓ` and `m` not a power of a prime. -/
theorem blockStep_of_lt_two_mul (hℓ : ℓ.Prime) (h1 : ℓ < m) (h2 : m < 2 * ℓ)
    (hm : ¬ IsPrimePow m) : BlockStep ℓ m := by
  have hB : BlockFacts ℓ m := ⟨hℓ, h1, fun _ => lt_of_dvd_of_lt_two_mul (by omega) h2, hm,
    normalMem_of_lt_two_mul hℓ h1 h2 hm⟩
  refine hB.blockStep ?_
  intro Y _ H P β hcard hPH hP u huP w hwP hu _ hβu hβw z hz z' hz' hzc hzc' hzu hzw hinj
  rcases le_or_gt m (ℓ + 2) with h | h
  · have h0 := hcard 0
    refine eq_of_faithful hB (not_sq_dvd_card_blockKer hℓ (h0 ▸ h2) (hinj 0))
      (fun v k k' hv hk hk' h3 h4 => ?_) hcard hPH hP huP hwP hu hβu hβw hz hz' hzc hzc' hzu hzw
      (hinj 0)
    have hmem : ∀ k : blockKer H β,
        blockHom H β 0 k ∈ Subgroup.zpowers (blockHom H β 0 v) ↔ k ∈ Subgroup.zpowers v :=
      fun k => by
      rw [← MonoidHom.map_zpowers]; exact Subgroup.mem_map_iff_mem (hinj 0)
    rw [← hmem, map_mul]
    exact mul_mem_zpowers_of_commute hℓ (h0 ▸ h1) (h0 ▸ h2) (h0 ▸ h)
      ((orderOf_injective _ (hinj 0) v).trans hv) (hk.map _) (hk'.map _) (mt (hmem k).1 h3)
      (mt (hmem k').1 h4)
  · exact eq_of_faithful_of_large hB h h2 hcard hPH hP huP hwP hu hβu hβw hz hz' hzc hzc' hzu hzw
      (hinj 0)

end OrbitCover.Squarefree
