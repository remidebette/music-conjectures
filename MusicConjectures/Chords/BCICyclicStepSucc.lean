module

public import MusicConjectures.Chords.BCIDegreeSucc

/-!
# The cyclic step on `ℓ` blocks of `ℓ + 1` points

`exists_conj_eq_of_succ`. Let `ℓ` be a prime such that `ℓ + 1` is not a power of a prime. The points
are cut into `ℓ` blocks of `ℓ + 1` points, numbered by `β : Y → ZMod ℓ`. Let `u` and `w` be two
permutations of order `ℓ`, in one `ℓ`-subgroup `P` of a group `H`, that both send the block `i` to
the block `i + 1`, and suppose that each of them commutes with an element of `H` that turns every
block in one cycle. Then `u` and `w` are conjugate in `H`.

The proof on paper is in `notes/problems/bci-cyclic-step-lean.md`, section 3. Let `K` be the group
of the elements of `H` that keep each block (`blockKer`). Either some element `≠ 1` of `K` moves the
points of one block only, and the conjugation is glued block by block; or `K` is faithful on each
block, and then `w = u` (`eq_of_faithful`).

The first case is written for `ℓ` blocks of `m` points (`exists_conj_eq_of_blockFacts`), from two
facts on one block (`BlockFacts`). `BlockStep ℓ m` is the statement of the step for every group.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

/-! ### Two lemmas on groups -/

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

omit [Finite Y] in
/-- An element of `K` in an `ℓ`-group has order `1` or `ℓ` on a block, if each element of a power of
`ℓ` has order `1` or `ℓ` there. -/
theorem blockHom_pow_eq_one_of {i : ZMod ℓ}
    (h : ∀ (v : Equiv.Perm {x // β x = i}) (k : ℕ), v ^ ℓ ^ k = 1 → v ^ ℓ = 1)
    {P : Subgroup (Equiv.Perm Y)} (hP : IsPGroup ℓ P) {k : blockKer H β} (hk : k.1 ∈ P) :
    blockHom H β i k ^ ℓ = 1 := by
  obtain ⟨j, hj⟩ := hP ⟨k.1, hk⟩
  refine h _ j ?_
  rw [← map_pow, blockHom_eq_one_iff]
  intro x _
  exact Equiv.congr_fun (congrArg Subtype.val hj) x

/-- An element of `K` in an `ℓ`-group has order `1` or `ℓ` on a block of `ℓ + 1` points. -/
theorem blockHom_pow_eq_one (hℓ : ℓ.Prime) {i : ZMod ℓ}
    (hcard : Nat.card {x // β x = i} = ℓ + 1) {P : Subgroup (Equiv.Perm Y)} (hP : IsPGroup ℓ P)
    {k : blockKer H β} (hk : k.1 ∈ P) : blockHom H β i k ^ ℓ = 1 :=
  blockHom_pow_eq_one_of (fun _ _ => pow_eq_one_of_card_eq_succ hℓ hcard) hP hk

/-! ### The faithful case -/

/-- **If `K` is faithful on each block, `w = u`.** -/
theorem eq_of_faithful (hℓ : ℓ.Prime) (hcard : ∀ i, Nat.card {x // β x = i} = ℓ + 1)
    (h2 : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q ∣ ℓ + 1 ∧ r ∣ ℓ + 1)
    {P : Subgroup (Equiv.Perm Y)} (hPH : P ≤ H) (hP : IsPGroup ℓ P) {u w z z' : Equiv.Perm Y}
    (huP : u ∈ P) (hwP : w ∈ P) (hu : u ^ ℓ = 1) (hβu : ∀ x, β (u x) = β x + 1)
    (hβw : ∀ x, β (w x) = β x + 1) (hz : z ∈ blockKer H β) (hz' : z' ∈ blockKer H β)
    (hzc : ∀ x y, β x = β y → z.SameCycle x y) (hzc' : ∀ x y, β x = β y → z'.SameCycle x y)
    (hzu : Commute u z) (hzw : Commute w z')
    (hF : ∀ k ∈ blockKer H β, ∀ i, (∀ x, β x = i → k x = x) → k = 1) : w = u := by
  have hfix : ∀ k ∈ blockKer H β, (∀ x, β x = 0 → k x = x) → k = 1 := fun k hk h => hF k hk 0 h
  set φ := blockHom H β 0 with hφ
  have hinj : Function.Injective φ := (injective_iff_map_eq_one φ).2 fun a ha =>
    Subtype.ext (hfix a.1 a.2 (blockHom_eq_one_iff.1 ha))
  by_contra hne
  have hvK : w * u⁻¹ ∈ blockKer H β := ⟨hPH (mul_mem hwP (inv_mem huP)), fun x => by
    rw [Equiv.Perm.mul_apply, hβw, shift_inv hβu, sub_add_cancel]⟩
  obtain ⟨v, hv⟩ : ∃ v : blockKer H β, v.1 = w * u⁻¹ := ⟨⟨_, hvK⟩, rfl⟩
  have hvP : v.1 ∈ P := hv ▸ mul_mem hwP (inv_mem huP)
  have hv1 : v ≠ 1 := fun h => hne (by rw [h] at hv; exact (mul_inv_eq_one.1 hv.symm))
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hvo : orderOf v = ℓ := orderOf_eq_prime (hinj (by
    rw [map_pow, map_one]; exact blockHom_pow_eq_one hℓ (hcard 0) hP hvP)) hv1
  have hφo : orderOf (φ v) = ℓ := (orderOf_injective φ hinj v).trans hvo
  have hvo' : orderOf v.1 = ℓ := (Subgroup.orderOf_coe v).trans hvo
  have hzpow : ∀ k : blockKer H β, k ∈ Subgroup.zpowers v ↔ k.1 ∈ Subgroup.zpowers v.1 := fun k =>
    ⟨fun ⟨i, hi⟩ => ⟨i, congrArg Subtype.val hi⟩, fun ⟨i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩
  have hφz : ∀ k : blockKer H β, φ k ∈ Subgroup.zpowers (φ v) → k ∈ Subgroup.zpowers v :=
    fun k ⟨i, hi⟩ => ⟨i, hinj ((map_zpow φ v i).trans hi)⟩
  -- the centraliser of `v`, and the `ℓ`-elements
  have hC : ∀ k : blockKer H β, Commute k v → k ∈ Subgroup.zpowers v := fun k hk =>
    hφz k (mem_zpowers_of_commute hℓ (hcard 0) hφo (hk.map φ))
  have hQ : ∀ k : blockKer H β, k.1 ∈ P → k ∈ Subgroup.zpowers v := by
    set Q : Subgroup (blockKer H β) := P.comap (blockKer H β).subtype with hQdef
    have hQp : IsPGroup ℓ (Q.map φ) := by
      refine IsPGroup.map (fun g => ?_) φ
      obtain ⟨j, hj⟩ := hP ⟨g.1.1, g.2⟩
      exact ⟨j, Subtype.ext (Subtype.ext ((congrArg Subtype.val hj :)))⟩
    obtain ⟨j, hj⟩ := IsPGroup.iff_card.1 hQp
    have h1 := not_sq_dvd_card hℓ (hcard 0) (Q.map φ)
    rw [hj] at h1
    have h3 : j < 2 := by
      by_contra h
      exact h1 (pow_dvd_pow ℓ (not_lt.1 h))
    have h4 : Subgroup.zpowers v = Q := Subgroup.eq_of_le_of_card_ge
      ((Subgroup.zpowers_le).2 hvP) (by
        rw [Nat.card_zpowers, hvo, ← Subgroup.card_map_of_injective hinj, hj]
        exact (Nat.pow_le_pow_right hℓ.pos (by omega : j ≤ 1)).trans (pow_one ℓ).le)
    exact fun k hk => h4 ▸ hk
  -- `u` and `w` commute with `v`
  have huv : Commute u v.1 := commute_of_conj_mem_zpowers hℓ hvo' hu
    ((hzpow ⟨_, conj_mem_blockKer (hPH huP) hβu v.2⟩).1
      (hQ _ (mul_mem (mul_mem huP hvP) (inv_mem huP))))
  have hwe : w = v.1 * u := by rw [hv, inv_mul_cancel_right]
  have hwv : Commute w v.1 := by rw [hwe]; exact (Commute.refl _).mul_left huv
  -- an element that normalises `⟨v⟩` and does not commute with `v`
  have hM : ∀ ζ : Equiv.Perm Y, ζ ∈ blockKer H β → (∀ x y, β x = β y → ζ.SameCycle x y) →
      ∃ m ∈ blockKer H β, m * v.1 * m⁻¹ ∈ Subgroup.zpowers v.1 ∧ ¬ Commute m v.1 ∧
        ∀ t, Commute t ζ → Commute t v.1 → Commute t m := by
    intro ζ hζ hζc
    set L : Subgroup (blockKer H β) := Subgroup.closure {⟨ζ, hζ⟩, v} with hL
    have hvL : v ∈ L := Subgroup.subset_closure (by simp)
    have := isPretransitive_map (i := 0) (L := L) (z := ⟨ζ, hζ⟩)
      (Subgroup.subset_closure (by simp)) hζc
    obtain ⟨_, ⟨m, hm, rfl⟩, h3, h4⟩ := exists_normalizes_not_commute (G := L.map φ) hℓ (hcard 0) h2
      (Subgroup.mem_map_of_mem _ hvL) hφo
    refine ⟨m.1, m.2, (hzpow (m * v * m⁻¹)).1 (hφz _ (by simpa using h3)), fun h => h4 ?_, ?_⟩
    · exact (show Commute m v from Subtype.ext h).map φ
    · intro t ht1 ht2
      have h5 : L.map (blockKer H β).subtype ≤ Subgroup.centralizer {t} := by
        rw [hL, MonoidHom.map_closure, Subgroup.closure_le]
        rintro _ ⟨x, rfl | rfl, rfl⟩
        · exact Subgroup.mem_centralizer_singleton_iff.2 ht1.symm.eq
        · exact Subgroup.mem_centralizer_singleton_iff.2 ht2.symm.eq
      exact (Subgroup.mem_centralizer_singleton_iff.1 (h5 (Subgroup.mem_map_of_mem _ hm))).symm
  obtain ⟨m, hmK, hmn, hmv, hmc⟩ := hM z hz hzc
  obtain ⟨m', hmK', hmn', hmv', hmc'⟩ := hM z' hz' hzc'
  have hum : Commute u m := hmc u hzu huv
  have hwm' : Commute w m' := hmc' w hzw hwv
  -- `w` commutes with `m` too
  have hwm : Commute w m := by
    have hpow : ∀ {t s : Equiv.Perm Y}, Commute t v.1 → s ∈ Subgroup.zpowers v.1 → Commute t s := by
      rintro t _ h ⟨i, rfl⟩
      exact h.zpow_right i
    have hbK : m⁻¹ * w * m * w⁻¹ ∈ blockKer H β := by
      have h3 := conj_mem_blockKer (hPH hwP) hβw hmK
      have e : m⁻¹ * w * m * w⁻¹ = m⁻¹ * (w * m * w⁻¹) := by group
      rw [e]
      exact mul_mem (inv_mem hmK) h3
    -- conjugation by `m` carries what commutes with `m a m⁻¹` to what commutes with `a`
    have hconj : ∀ a : Equiv.Perm Y, Commute w (m * a * m⁻¹) → Commute (m⁻¹ * w * m) a := by
      intro a h
      have h3 := h.map (MulAut.conj m⁻¹).toMonoidHom
      simpa [mul_assoc] using h3
    have hbv : Commute (m⁻¹ * w * m * w⁻¹) v.1 := (hconj _ (hpow hwv hmn)).mul_left hwv.inv_left
    have hbm : Commute (m⁻¹ * w * m * w⁻¹) m' := by
      refine (hconj _ ?_).mul_left hwm'.inv_left
      have h3 := commute_commutator hmn hmn'
      have h4 : m * m' * m⁻¹ * m'⁻¹ ∈ Subgroup.zpowers v.1 :=
        (hzpow ⟨_, mul_mem (mul_mem (mul_mem hmK hmK') (inv_mem hmK)) (inv_mem hmK')⟩).1
          (hC _ (Subtype.ext h3.eq))
      have h5 := (hpow hwv h4).mul_right hwm'
      rwa [inv_mul_cancel_right] at h5
    obtain ⟨b, hb⟩ : ∃ b : blockKer H β, b.1 = m⁻¹ * w * m * w⁻¹ := ⟨⟨_, hbK⟩, rfl⟩
    have hbz : b ∈ Subgroup.zpowers v := hC b (Subtype.ext (by
      change b.1 * v.1 = v.1 * b.1; rw [hb]; exact hbv.eq))
    have hb1 : b = 1 := by
      by_contra hb1
      have h3 : v ∈ Subgroup.zpowers b := by
        have h4 : Subgroup.zpowers b = Subgroup.zpowers v := by
          refine Subgroup.eq_of_le_of_card_ge ((Subgroup.zpowers_le).2 hbz) ?_
          rw [Nat.card_zpowers, Nat.card_zpowers, hvo]
          refine (orderOf_eq_prime ?_ hb1).ge
          obtain ⟨i, rfl⟩ := hbz
          change (v ^ i) ^ ℓ = 1
          rw [← zpow_natCast, zpow_comm, zpow_natCast, orderOf_dvd_iff_pow_eq_one.1 hvo.dvd,
            one_zpow]
        exact h4 ▸ Subgroup.mem_zpowers v
      obtain ⟨i, hi⟩ := h3
      refine hmv' ?_
      rw [← hi]
      change Commute m' (b.1 ^ i)
      rw [hb]
      exact hbm.symm.zpow_right i
    rw [hb1] at hb
    have h3 : m⁻¹ * w * m = w := mul_inv_eq_one.1 hb.symm
    rw [mul_assoc, inv_mul_eq_iff_eq_mul] at h3
    exact h3
  refine hmv ?_
  rw [hv]
  exact (hwm.mul_left hum.inv_left).symm

/-! ### The split case -/

/-- What the step on `ℓ` blocks of `m` points uses on one block: for a transitive group `G` of
permutations of `m` points with an element of order `ℓ`, two elements `≠ 1` do not commute up to
conjugation, and a normal subgroup `≠ 1` has all the elements of order `ℓ`. -/
structure BlockFacts (ℓ m : ℕ) : Prop where
  pow : ∀ (X : Type) [Finite X], Nat.card X = m → ∀ (v : Equiv.Perm X) (k : ℕ),
    v ^ ℓ ^ k = 1 → v ^ ℓ = 1
  conj : ∀ (X : Type) [Finite X] (G : Subgroup (Equiv.Perm X)) [MulAction.IsPretransitive G X],
    Nat.card X = m → ∀ v ∈ G, orderOf v = ℓ → ∀ x y : G, x ≠ 1 → y ≠ 1 →
      ∃ g : G, ¬ Commute x (g * y * g⁻¹)
  normal : ∀ (X : Type) [Finite X] (G : Subgroup (Equiv.Perm X)) [MulAction.IsPretransitive G X],
    Nat.card X = m → ∀ v ∈ G, orderOf v = ℓ → ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ →
      ∀ t : G, t ^ ℓ = 1 → t ∈ N

/-- The facts for `m = ℓ + 1`, not a power of a prime. -/
theorem blockFacts_succ (hℓ : ℓ.Prime)
    (h2 : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q ∣ ℓ + 1 ∧ r ∣ ℓ + 1) :
    BlockFacts ℓ (ℓ + 1) where
  pow _ _ hcard _ _ := pow_eq_one_of_card_eq_succ hℓ hcard
  conj _ _ _ _ hcard _ hvG hv _ _ hx hy := exists_not_commute_conj hℓ hcard h2 hvG hv hx hy
  normal _ _ _ _ hcard _ _ _ N _ hN t ht := mem_of_normal_of_pow_eq_one hℓ hcard h2 N hN t ht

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
theorem exists_single (hℓ : ℓ.Prime) (hcard : ∀ i, Nat.card {x // β x = i} = m)
    (hB : BlockFacts ℓ m)
    {u z : Equiv.Perm Y} (huH : u ∈ H) (hβu : ∀ x, β (u x) = β x + 1) (hz : z ∈ blockKer H β)
    (hzc : ∀ x y, β x = β y → z.SameCycle x y)
    (hord : ∀ i, ∃ a, orderOf (blockHom H β i a) = ℓ)
    (hF : ∃ k ∈ blockKer H β, k ≠ 1 ∧ ∃ i, ∀ x, β x = i → k x = x) (i : ZMod ℓ) :
    ∃ g ∈ blockKer H β, g ≠ 1 ∧ ∀ x, β x ≠ i → g x = x := by
  classical
  have : Fact ℓ.Prime := ⟨hℓ⟩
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
    obtain ⟨⟨_, k, hkt, rfl⟩, h3⟩ := hB.conj _ ((⊤ : Subgroup _).map φ)
      (hcard _) _ (Subgroup.mem_map_of_mem φ (Subgroup.mem_top a)) ha _ _ (hne ⟨g, hgK⟩ hi1)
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
theorem exists_conj_eq_of_blockFacts (hℓ : ℓ.Prime)
    (hcard : ∀ i, Nat.card {x // β x = i} = m) (hB : BlockFacts ℓ m)
    {P : Subgroup (Equiv.Perm Y)} (hPH : P ≤ H) (hP : IsPGroup ℓ P) {u w z : Equiv.Perm Y}
    (huP : u ∈ P) (hwP : w ∈ P) (hu : u ^ ℓ = 1) (hw : w ^ ℓ = 1) (hβu : ∀ x, β (u x) = β x + 1)
    (hβw : ∀ x, β (w x) = β x + 1) (hz : z ∈ blockKer H β)
    (hzc : ∀ x y, β x = β y → z.SameCycle x y)
    (hfaith : (∀ k ∈ blockKer H β, ∀ i, (∀ x, β x = i → k x = x) → k = 1) → w = u) :
    ∃ h ∈ H, h * u * h⁻¹ = w := by
  classical
  have : Fact ℓ.Prime := ⟨hℓ⟩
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
      orderOf_eq_prime (blockHom_pow_eq_one_of (hB.pow _ (hcard i)) hP
        (mul_mem (mul_mem (pow_mem huP n) (mul_mem hwP (inv_mem huP)))
          (inv_mem (pow_mem huP n)))) fun h => ?_⟩
    have h3 := blockHom_eq_one_iff.1 h ((u ^ n) y) (by
      rw [shift_pow hβu, hn, ZMod.natCast_zmod_val]; ring)
    change (u ^ n * (w * u⁻¹) * (u ^ n)⁻¹) ((u ^ n) y) = _ at h3
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply (u ^ n)⁻¹,
      inv_mul_cancel, Equiv.Perm.one_apply] at h3
    exact hy ((u ^ n).injective h3)
  have hsing := exists_single hℓ hcard hB (hPH huP) hβu hz hzc hord ⟨k0, hk0, hk1, i0, hi0⟩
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
    obtain ⟨a, ha⟩ := hord i
    obtain ⟨k', hk', h3⟩ := hB.normal _ φ.range (hcard i) (φ a) ⟨a, rfl⟩ ha (N.map φ.rangeRestrict)
      hbot (φ.rangeRestrict ⟨k, hk⟩) (Subtype.ext (by
        simpa using blockHom_pow_eq_one_of (i := i) (hB.pow _ (hcard i)) hP (k := ⟨k, hk⟩) hkP))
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
    rw [ZMod.val_add, ZMod.val_one'' hℓ.one_lt.ne', ]
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h3 _ (Finset.mem_univ _),
    h3 _ (Finset.mem_univ _), hβu, hκ]
  simp only
  rw [hval, ← pow_eq_pow_mod _ hw, ← pow_eq_pow_mod _ hu, pow_succ', pow_succ, mul_inv_rev,
    ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply]
  congr 1
  group

/-- **The step on `ℓ` blocks of `ℓ + 1` points**, `ℓ + 1` not a power of a prime. -/
theorem exists_conj_eq_of_succ (hℓ : ℓ.Prime) (hcard : ∀ i, Nat.card {x // β x = i} = ℓ + 1)
    (h2 : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q ∣ ℓ + 1 ∧ r ∣ ℓ + 1)
    {P : Subgroup (Equiv.Perm Y)} (hPH : P ≤ H) (hP : IsPGroup ℓ P) {u w z z' : Equiv.Perm Y}
    (huP : u ∈ P) (hwP : w ∈ P) (hu : u ^ ℓ = 1) (hw : w ^ ℓ = 1) (hβu : ∀ x, β (u x) = β x + 1)
    (hβw : ∀ x, β (w x) = β x + 1) (hz : z ∈ blockKer H β) (hz' : z' ∈ blockKer H β)
    (hzc : ∀ x y, β x = β y → z.SameCycle x y) (hzc' : ∀ x y, β x = β y → z'.SameCycle x y)
    (hzu : Commute u z) (hzw : Commute w z') : ∃ h ∈ H, h * u * h⁻¹ = w :=
  exists_conj_eq_of_blockFacts hℓ hcard (blockFacts_succ hℓ h2) hPH hP huP hwP hu hw hβu hβw hz hzc
    (eq_of_faithful hℓ hcard h2 hPH hP huP hwP hu hβu hβw hz hz' hzc hzc' hzu hzw)

/-- **The statement of the step on `ℓ` blocks of `m` points**, for all the groups. It is proved for
`m = ℓ + 1` when `ℓ + 1` is not a power of a prime (`blockStep_succ`), for three blocks of four
points (`BCICyclicStepThree.lean`) and for `ℓ + 3 ≤ m < 2 ℓ` (`BCICyclicStepLarge.lean`). -/
def BlockStep (ℓ m : ℕ) : Prop :=
  ∀ (Y : Type) [Finite Y] (H P : Subgroup (Equiv.Perm Y)) (β : Y → ZMod ℓ),
    (∀ i, Nat.card {x // β x = i} = m) → P ≤ H → IsPGroup ℓ P →
    ∀ u ∈ P, ∀ w ∈ P, u ^ ℓ = 1 → w ^ ℓ = 1 → (∀ x, β (u x) = β x + 1) →
      (∀ x, β (w x) = β x + 1) → ∀ z ∈ blockKer H β, ∀ z' ∈ blockKer H β,
      (∀ x y, β x = β y → z.SameCycle x y) → (∀ x y, β x = β y → z'.SameCycle x y) →
      Commute u z → Commute w z' → ∃ h ∈ H, h * u * h⁻¹ = w

theorem blockStep_succ (hℓ : ℓ.Prime)
    (h2 : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q ∣ ℓ + 1 ∧ r ∣ ℓ + 1) : BlockStep ℓ (ℓ + 1) :=
  fun _ _ _ _ _ hcard hPH hP _ huP _ hwP hu hw hβu hβw _ hz _ hz' hzc hzc' hzu hzw =>
    exists_conj_eq_of_succ hℓ hcard h2 hPH hP huP hwP hu hw hβu hβw hz hz' hzc hzc' hzu hzw

end OrbitCover.Squarefree
