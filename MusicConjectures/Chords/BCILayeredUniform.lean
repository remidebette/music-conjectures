module

public import MusicConjectures.Chords.BCIFlip
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.GroupTheory.Sylow

/-!
# From common block systems to the uniform normal form

Notation of `BCIUniform.lean`: points `Pt p = ∏ ZMod (p i)`, the
levels being primes, except that the first may be 4, and `m`-fibres, the points with the
same coordinates before the level `m`. A permutation is *layered* (`Layered`) when it carries
`m`-fibres onto `m`-fibres for every `m`.

`exists_uniform_of_layered`: let `G` be a group of pairs (notes, blocks) of permutations that holds
the translation by `1`, and let `c ∈ G` be layered and regular on both sides. Then a conjugate of
`c` in `G` is uniform on both sides.

The proof takes one level at a time (`exists_affine_level`). The power of `c` that keeps the
`i`-fibres and has order `p i` lies in a Sylow subgroup of the group of the layered pairs of `G`
that keep the `i`-fibres; a conjugation puts it in a Sylow subgroup that holds the matching
translation. A `q`-group of permutations of `q` points that holds a translation has only
translations (`eq_add_of_isPGroup`). On 4 points, a 2-group that holds the translation by `1` may be
larger, but its elements with one cycle are translations (`eq_add_of_isPGroup_two`). And what
commutes with invertible translations is affine.

Paper proof: `notes/problems/bci-2m-squarefree-proof.md`, section 4, "Normalisations, bottom up"
(items 1–3 of the fibre step of `notes/problems/bci-2qrp-proof.md`, section 4).
-/

@[expose] public section

namespace OrbitCover.Squarefree

open TwoQP

variable {n : ℕ} {p : Fin n → ℕ}

/-- A **layered** permutation carries `m`-fibres onto `m`-fibres, for every level `m`. -/
def Layered (σ : Equiv.Perm (Pt p)) : Prop :=
  ∀ (m : ℕ) (x y : Pt p), Agree m x y ↔ Agree m (σ x) (σ y)

theorem Layered.mul {σ τ : Equiv.Perm (Pt p)} (hσ : Layered σ) (hτ : Layered τ) :
    Layered (σ * τ) := fun m x y => (hτ m x y).trans (hσ m _ _)

theorem Layered.inv {σ : Equiv.Perm (Pt p)} (hσ : Layered σ) : Layered σ⁻¹ := fun m x y => by
  simpa using (hσ m (σ⁻¹ x) (σ⁻¹ y)).symm

theorem Layered.pow {σ : Equiv.Perm (Pt p)} (hσ : Layered σ) (k : ℕ) : Layered (σ ^ k) := by
  induction k with
  | zero => exact fun _ _ _ => Iff.rfl
  | succ k ih => rw [pow_succ]; exact ih.mul hσ

/-- The layered permutations that keep every `i`-fibre. -/
def fixLay (p : Fin n → ℕ) (i : ℕ) : Subgroup (Equiv.Perm (Pt p)) where
  carrier := {σ | Layered σ ∧ ∀ x, Agree i x (σ x)}
  one_mem' := ⟨fun _ _ _ => Iff.rfl, fun _ => .refl _ _⟩
  mul_mem' := fun ha hb => ⟨ha.1.mul hb.1, fun x => (hb.2 x).trans (ha.2 _)⟩
  inv_mem' := fun {a} ha => ⟨ha.1.inv, fun x => by simpa using (ha.2 (a⁻¹ x)).symm⟩

theorem agree_update (i : Fin n) (x : Pt p) (s : ZMod (p i)) :
    Agree i x (Function.update x i s) := fun j hj => by
  rw [Function.update_of_ne (fun h => absurd (h ▸ hj) (lt_irrefl _))]

theorem agree_succ_update {i : Fin n} {x z : Pt p} (h : Agree i x z) :
    Agree (i + 1) (Function.update x i (z i)) z :=
  ((agree_update i x _).symm.trans h).succ (by simp)

/-- The action of `fixLay p i` on the coordinate `i` of the `i`-fibre of `x`. -/
def child (i : Fin n) (x : Pt p) : fixLay p i →* Equiv.Perm (ZMod (p i)) :=
  MonoidHom.toHomPerm
    { toFun := fun σ s => σ.1 (Function.update x i s) i
      map_one' := funext fun s => by change Function.update x i s i = s; simp
      map_mul' := fun σ τ => funext fun s => by
        have h : Agree i x (τ.1 (Function.update x i s)) :=
          (agree_update i x s).trans (τ.2.2 _)
        exact ((σ.2.1 (i + 1) _ _).1 (agree_succ_update h) i (Nat.lt_succ_self _)).symm }

theorem child_apply {i : Fin n} {x z : Pt p} (h : Agree i x z) (σ : fixLay p i) :
    child i x σ (z i) = σ.1 z i :=
  (σ.2.1 (i + 1) _ _).1 (agree_succ_update h) i (Nat.lt_succ_self _)

/-- A `q`-group of permutations of `q` points, `q` prime, that holds the translation by `1` has only
translations. -/
theorem eq_add_of_isPGroup {q : ℕ} [hq : Fact q.Prime] {Q : Subgroup (Equiv.Perm (ZMod q))}
    (hQ : IsPGroup q Q) (h1 : Equiv.addRight 1 ∈ Q) {g : Equiv.Perm (ZMod q)} (hg : g ∈ Q) :
    ∃ b, ∀ s, g s = s + b := by
  have hpow : ∀ (k : ℕ) (s : ZMod q), ((Equiv.addRight (1 : ZMod q)) ^ k) s = s + k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro s; rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [add_assoc]
  have hord : orderOf (Equiv.addRight (1 : ZMod q)) = q := by
    refine orderOf_eq_prime (Equiv.ext fun s => by rw [hpow]; simp) fun h => ?_
    have := congrArg (fun w : Equiv.Perm (ZMod q) => w 0) h
    simp at this
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hQ
  have hcard : Nat.card Q ≤ q := by
    have hd : q ^ k ∣ q.factorial := by
      have := Subgroup.card_subgroup_dvd_card Q
      rwa [hk, Nat.card_eq_fintype_card, Fintype.card_perm, ZMod.card] at this
    rw [hk]
    rcases Nat.lt_or_ge k 2 with h | h
    · calc q ^ k ≤ q ^ 1 := Nat.pow_le_pow_right hq.out.pos (by omega)
        _ = q := pow_one q
    · exfalso
      have h2 : q * q ∣ q * (q - 1).factorial := by
        rw [Nat.mul_factorial_pred hq.out.ne_zero, ← pow_two]
        exact (pow_dvd_pow q h).trans hd
      have h3 := (Nat.Prime.dvd_factorial hq.out).1 (Nat.dvd_of_mul_dvd_mul_left hq.out.pos h2)
      have := hq.out.pos
      omega
  have heq : Subgroup.zpowers (Equiv.addRight (1 : ZMod q)) = Q :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 h1) (by rwa [Nat.card_zpowers, hord])
  rw [← heq, mem_zpowers_iff_mem_range_orderOf, Finset.mem_image] at hg
  obtain ⟨a, -, rfl⟩ := hg
  exact ⟨a, hpow a⟩

/-- The finite check behind `eq_add_of_isPGroup_two`: a permutation of 4 points with one cycle is a
translation, or gives a permutation of order 3 when multiplied by the translation by `1`. -/
theorem four_cycle_cases : ∀ g : Equiv.Perm (ZMod 4), (∀ s, g (g s) ≠ s) →
    (∃ b, ∀ s, g s = s + b) ∨
      ((∀ s, g (g (g (s + 1) + 1) + 1) = s) ∧ ∃ s, g (s + 1) ≠ s) := by decide

/-- A 2-group of permutations of 4 points that holds the translation by `1` has no other elements
with one cycle than translations. -/
theorem eq_add_of_isPGroup_two {Q : Subgroup (Equiv.Perm (ZMod 4))} (hQ : IsPGroup 2 Q)
    (h1 : Equiv.addRight 1 ∈ Q) {g : Equiv.Perm (ZMod 4)} (hg : g ∈ Q) (h2 : ∀ s, g (g s) ≠ s) :
    ∃ b, ∀ s, g s = s + b := by
  refine (four_cycle_cases g h2).resolve_right fun ⟨h3, s, hs⟩ => hs ?_
  obtain ⟨k, hk⟩ := hQ ⟨g * Equiv.addRight 1, mul_mem hg h1⟩
  have e2 : (g * Equiv.addRight 1) ^ 2 ^ k = 1 := congrArg Subtype.val hk
  have e3 : (g * Equiv.addRight 1) ^ 3 = 1 := Equiv.ext fun s => h3 s
  have h4 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one e3) (orderOf_dvd_of_pow_eq_one e2)
  rw [Nat.Coprime.gcd_eq_one (Nat.Coprime.pow_right k (by norm_num)), Nat.dvd_one,
    orderOf_eq_one_iff] at h4
  exact congrArg (fun w : Equiv.Perm (ZMod 4) => w s) h4

/-- The two cases together. The size `q` of a level is a power of a prime `ℓ`, and in an `ℓ`-group
of permutations of `q` points that holds the translation by `1`, the elements with one cycle are
translations. -/
theorem exists_prime_eq_add {q : ℕ} (hq : q.Prime ∨ q = 4) : ∃ ℓ a : ℕ, ℓ.Prime ∧ q = ℓ ^ a ∧
    ∀ Q : Subgroup (Equiv.Perm (ZMod q)), IsPGroup ℓ Q → Equiv.addRight 1 ∈ Q → ∀ g ∈ Q,
      (∀ s, ∀ k : ℕ, (g ^ k) s = s → q ∣ k) → ∃ b, ∀ s, g s = s + b := by
  rcases hq with hq | rfl
  · have : Fact q.Prime := ⟨hq⟩
    exact ⟨q, 1, hq, (pow_one q).symm, fun Q hQ h1 g hg _ => eq_add_of_isPGroup hQ h1 hg⟩
  · exact ⟨2, 2, Nat.prime_two, rfl, fun Q hQ h1 g hg h2 =>
      eq_add_of_isPGroup_two hQ h1 hg fun s hs => absurd (h2 s 2 hs) (by norm_num)⟩

variable {σ : Equiv.Perm (Pt p)}

/-- Affine at the level `i`: on each `i`-fibre, the coordinate `i` moves by an affine map. -/
def AffineAt (i : Fin n) (f : Pt p → Pt p) : Prop :=
  ∀ x, ∃ a, IsUnit a ∧ ∀ x', Agree i x x' → f x' i - f x i = a * (x' i - x i)

theorem uniform_of_affineAt {f : Pt p → Pt p} (h : ∀ i, AffineAt i f) : Uniform f := by
  intro i x x' hx
  obtain ⟨a, ha, h1⟩ := h i x
  have h2 : mu f i x = a := by
    have := h1 _ (agree_add_single le_rfl x 1)
    simpa [mu] using this
  exact ⟨by rw [h2, h1 x' hx], h2 ▸ ha⟩

variable [LevelSizes p]

theorem Layered.agree_pow_iff (hp : Coprimes p) (hσ : Layered σ) (hr : Regular σ)
    {m δ : ℕ} {x : Pt p} :
    Agree m x ((σ ^ δ) x) ↔ ∀ j : Fin n, j.val < m → (δ : ZMod (p j)) = 0 := by
  rw [← mem_levelSub_sub, pow_sub_mem_iff hp hr (H := levelSub p m)
    (fun x v hv => mem_levelSub_sub.2 ((hσ m _ _).1 (by simpa using (Agree.refl m x).add hv)))]
  exact ⟨fun h j hj => by simpa using (h j hj).symm, fun h j hj => by simp [h j hj]⟩

/-- A layered regular permutation is affine at the level `i` when its power of order `p i` acts by
a translation on each `i`-fibre. -/
theorem Layered.affineAt (hp : Coprimes p) (hσ : Layered σ) (hr : Regular σ) {i : Fin n}
    {E : ℕ} (hE : ∀ j, (E : ZMod (p j)) = Pi.single (M := fun j => ZMod (p j)) i 1 j)
    (hb : ∀ x, ∃ b, ∀ z, Agree i x z → (σ ^ E) z i = z i + b) : AffineAt i σ := by
  have hfix : ∀ x, Agree i x ((σ ^ E) x) := fun x => (hσ.agree_pow_iff hp hr).2 fun j hj => by
    rw [hE, Pi.single_eq_of_ne]; exact fun h => absurd (h ▸ hj) (lt_irrefl _)
  have hit : ∀ x b, (∀ z, Agree i x z → (σ ^ E) z i = z i + b) → ∀ k : ℕ,
      Agree i x (((σ ^ E) ^ k) x) ∧ ((σ ^ E) ^ k) x i = x i + k * b := by
    intro x b h k
    induction k with
    | zero => exact ⟨.refl _ _, by simp⟩
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ⟨ih.1.trans (hfix _), by rw [h _ ih.1, ih.2]; push_cast; ring⟩
  have hne : ∀ x b, (∀ z, Agree i x z → (σ ^ E) z i = z i + b) → IsUnit b := by
    intro x b h
    have hz : ∀ a : ZMod (p i), a * b = 0 → a = 0 := fun a ha => by
      obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective a
      obtain ⟨h1, h2⟩ := hit x b h k
      have h3 := h1.succ (by rw [h2, ha, add_zero])
      rw [← pow_mul] at h3
      have h4 := (hσ.agree_pow_iff hp hr).1 h3 i (Nat.lt_succ_self _)
      rwa [Nat.cast_mul, hE, Pi.single_eq_same, one_mul] at h4
    have hinj : Function.Injective (· * b : ZMod (p i) → ZMod (p i)) := fun a a' haa =>
      sub_eq_zero.1 (hz _ (by rw [sub_mul]; exact sub_eq_zero.2 haa))
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.1 hinj 1
    exact IsUnit.of_mul_eq_one a ((mul_comm b a).trans ha)
  intro x
  obtain ⟨b, hbx⟩ := hb x
  obtain ⟨b', hbx'⟩ := hb (σ x)
  have hb0 := hne x b hbx
  refine ⟨b' * ↑hb0.unit⁻¹, (hne _ b' hbx').mul (Units.isUnit _), fun x' hx' => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat hp (Pi.single i ((x' i - x i) * ↑hb0.unit⁻¹))
  have hki : (k : ZMod (p i)) = (x' i - x i) * ↑hb0.unit⁻¹ := by rw [hk, Pi.single_eq_same]
  obtain ⟨h1, h2⟩ := hit x b hbx k
  have h3 : Agree (i + 1) (((σ ^ E) ^ k) x) x' := (h1.symm.trans hx').succ (by
    rw [h2, hki, mul_assoc, IsUnit.val_inv_mul]; ring)
  have h4 := (hσ (i + 1) _ _).1 h3 i (Nat.lt_succ_self _)
  have h5 : σ (((σ ^ E) ^ k) x) = ((σ ^ E) ^ k) (σ x) :=
    congrArg (fun w : Equiv.Perm (Pt p) => w x)
      (((Commute.refl σ).pow_right E).pow_right k).eq
  rw [← h4, h5, (hit (σ x) b' hbx' k).2, hki]
  ring

variable {c : Equiv.Perm (Pt p) × Equiv.Perm (Pt p)}

/-- **The Sylow step at one level.** A conjugation by a pair of `G` that keeps the `i`-fibres makes
`c` affine at the level `i`. -/
theorem exists_affine_level (hp : Coprimes p)
    {G : Subgroup (Equiv.Perm (Pt p) × Equiv.Perm (Pt p))} (ht : shift 1 ∈ G) (hc : c ∈ G)
    (hl1 : Layered c.1) (hl2 : Layered c.2) (hr1 : Regular c.1) (hr2 : Regular c.2) (i : Fin n) :
    ∃ κ ∈ G, κ.1 ∈ fixLay p i ∧ κ.2 ∈ fixLay p i ∧ AffineAt i ⇑(κ * c * κ⁻¹).1 ∧
      AffineAt i ⇑(κ * c * κ⁻¹).2 := by
  obtain ⟨ℓ, a, hℓ, hℓa, hrig⟩ := exists_prime_eq_add
    ((LevelSizes.prime_or (p := p) i).imp_right And.left)
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨E, hE⟩ := exists_nat hp (Pi.single i 1 : Pt p)
  let K : Subgroup (Equiv.Perm (Pt p) × Equiv.Perm (Pt p)) :=
    G ⊓ (fixLay p i).prod (fixLay p i)
  have hE0 : ∀ j : Fin n, j.val < i.val → (E : ZMod (p j)) = 0 := fun j hj => by
    rw [hE, Pi.single_eq_of_ne]; exact fun h => absurd (h ▸ hj) (lt_irrefl _)
  have hE1 : ∀ j, ((E * p i : ℕ) : ZMod (p j)) = 0 := fun j => by
    rw [Nat.cast_mul, hE]
    rcases eq_or_ne j i with rfl | h
    · simp
    · rw [Pi.single_eq_of_ne h, zero_mul]
  -- the translation by `1`
  have hsh : ∀ (k : ℕ) (x : Pt p), ((Equiv.addRight (1 : Pt p)) ^ k) x = x + k • 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro x; rw [pow_succ', Equiv.Perm.mul_apply, ih, succ_nsmul, ← add_assoc]; rfl
  have hshl : Layered (Equiv.addRight (1 : Pt p)) := fun m x y =>
    ((uniform_add (1 : Pt p)).1.agree_iff).symm
  have hshr : Regular (Equiv.addRight (1 : Pt p)) := fun x y => by
    obtain ⟨k, hk⟩ := exists_nat hp (y - x)
    exact ⟨k, by rw [hsh]; ext j; simp [hk]⟩
  have key : ∀ {σ : Equiv.Perm (Pt p)}, Layered σ → Regular σ →
      σ ^ E ∈ fixLay p i ∧ (σ ^ E) ^ p i = 1 := fun hl hr =>
    ⟨⟨hl.pow E, fun x => (hl.agree_pow_iff hp hr).2 hE0⟩, by
      rw [← pow_mul]; exact hr.pow_eq_one hp hE1⟩
  let S : K := ⟨shift 1 ^ E, pow_mem ht E, (key hshl hshr).1, (key hshl hshr).1⟩
  let C : K := ⟨c ^ E, pow_mem hc E, (key hl1 hr1).1, (key hl2 hr2).1⟩
  have hS : S ^ p i = 1 := Subtype.ext (Prod.ext (key hshl hshr).2 (key hshl hshr).2)
  have hC : C ^ p i = 1 := Subtype.ext (Prod.ext (key hl1 hr1).2 (key hl2 hr2).2)
  have hpg : ∀ g : K, g ^ p i = 1 → IsPGroup ℓ (Subgroup.zpowers g) := by
    rintro g hg ⟨_, z, rfl⟩
    refine ⟨a, Subtype.ext ?_⟩
    change (g ^ z) ^ ℓ ^ a = 1
    rw [← hℓa, ← zpow_natCast, zpow_comm, zpow_natCast, hg, one_zpow]
  obtain ⟨P, hP⟩ := (hpg S hS).exists_le_sylow
  obtain ⟨Q, hQ⟩ := (hpg C hC).exists_le_sylow
  obtain ⟨κ, hκ⟩ := MulAction.exists_smul_eq K Q P
  have hmem : κ * C * κ⁻¹ ∈ P := by
    rw [← hκ]
    exact Subgroup.smul_mem_pointwise_smul C (MulAut.conj κ) Q.1 (hQ (Subgroup.mem_zpowers C))
  -- on each fibre, a pair of `P` acts by a translation
  have htr : ∀ (h : K →* Equiv.Perm (ZMod (p i))), h S = Equiv.addRight 1 →
      (∀ s, ∀ k : ℕ, (h (κ * C * κ⁻¹) ^ k) s = s → p i ∣ k) →
      ∃ b, ∀ s, h (κ * C * κ⁻¹) s = s + b := fun h hh =>
    hrig _ (P.isPGroup.map h) (hh ▸ Subgroup.mem_map_of_mem h (hP (Subgroup.mem_zpowers S))) _
      (Subgroup.mem_map_of_mem h hmem)
  let f1 : K →* fixLay p i :=
    { toFun := fun g => ⟨g.1.1, g.2.2.1⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let f2 : K →* fixLay p i :=
    { toFun := fun g => ⟨g.1.2, g.2.2.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hchild : ∀ (x : Pt p) (s : ZMod (p i)),
      ((Equiv.addRight (1 : Pt p)) ^ E) (Function.update x i s) i = s + 1 := fun x s => by
    rw [hsh, Pi.add_apply, nsmul_one_apply, hE]; simp
  have fin : ∀ {σ : Equiv.Perm (Pt p)} (f : K →* fixLay p i), Layered σ → Regular σ →
      (f S).1 = Equiv.addRight 1 ^ E → (f (κ * C * κ⁻¹)).1 = σ ^ E → AffineAt i σ := by
    intro σ f hl hr h1 h2
    refine hl.affineAt hp hr hE fun x => ?_
    obtain ⟨b, hb⟩ := htr ((child i x).comp f) (Equiv.ext fun s => by
      change (f S).1 (Function.update x i s) i = s + 1
      rw [h1, hchild]) fun s k hk => by
        change (((child i x) (f (κ * C * κ⁻¹))) ^ k) s = s at hk
        rw [← map_pow] at hk
        change ((f (κ * C * κ⁻¹)).1 ^ k) (Function.update x i s) i = s at hk
        rw [h2, ← pow_mul] at hk
        have h3 : Agree i (Function.update x i s) ((σ ^ (E * k)) (Function.update x i s)) :=
          (hl.agree_pow_iff hp hr).2 fun j hj => by rw [Nat.cast_mul, hE0 j hj, zero_mul]
        have h4 := (hl.agree_pow_iff hp hr).1 (h3.succ (by rw [hk]; simp)) i (Nat.lt_succ_self _)
        rwa [Nat.cast_mul, hE, Pi.single_eq_same, one_mul, ZMod.natCast_eq_zero_iff] at h4
    refine ⟨b, fun z hz => ?_⟩
    rw [← h2, ← child_apply hz, ← hb]; rfl
  have hkl := κ.2.2
  refine ⟨κ.1, κ.2.1, hkl.1, hkl.2, fin f1 ((hkl.1.1.mul hl1).mul hkl.1.1.inv) (hr1.conj _) rfl ?_,
    fin f2 ((hkl.2.1.mul hl2).mul hkl.2.1.inv) (hr2.conj _) rfl ?_⟩
  · rw [← Prod.pow_fst, conj_pow]; rfl
  · rw [← Prod.pow_snd, conj_pow]; rfl

omit [LevelSizes p] in
/-- Conjugation by a layered permutation that keeps the `i`-fibres does not change the earlier
levels. -/
theorem AffineAt.conj {i j : Fin n} (hji : j < i) (hl : Layered σ) (h : AffineAt j σ)
    {κ : Equiv.Perm (Pt p)} (hκ : κ ∈ fixLay p i) : AffineAt j ⇑(κ * σ * κ⁻¹) := by
  have e : ∀ x, (κ * σ * κ⁻¹) x j = σ x j := fun x => by
    have h1 := (hl i _ _).1 ((inv_mem hκ).2 x)
    exact ((h1.trans (hκ.2 _)) j hji).symm
  intro x
  obtain ⟨a, ha, h1⟩ := h x
  exact ⟨a, ha, fun x' hx' => by rw [e, e, h1 x' hx']⟩

/-- **From block systems to the normal form.** In a group `G` of pairs that holds the translation by
`1`, a layered pair regular on both sides has a conjugate uniform on both sides. -/
theorem exists_uniform_of_layered (hp : Coprimes p)
    {G : Subgroup (Equiv.Perm (Pt p) × Equiv.Perm (Pt p))} (ht : shift 1 ∈ G) (hc : c ∈ G)
    (hl1 : Layered c.1) (hl2 : Layered c.2) (hr1 : Regular c.1) (hr2 : Regular c.2) :
    ∃ g ∈ G, Uniform ⇑(g * c * g⁻¹).1 ∧ Uniform ⇑(g * c * g⁻¹).2 := by
  have H : ∀ m ≤ n, ∃ g ∈ G, Layered (g * c * g⁻¹).1 ∧ Layered (g * c * g⁻¹).2 ∧
      ∀ j : Fin n, j.val < m → AffineAt j ⇑(g * c * g⁻¹).1 ∧ AffineAt j ⇑(g * c * g⁻¹).2 := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨1, one_mem _, by simpa using hl1, by simpa using hl2,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨g, hg, h1, h2, h3⟩ := ih (by omega)
      let i : Fin n := ⟨m, hm⟩
      obtain ⟨κ, hκ, k1, k2, a1, a2⟩ := exists_affine_level hp ht
        (mul_mem (mul_mem hg hc) (inv_mem hg)) h1 h2 (hr1.conj g.1) (hr2.conj g.2) i
      have e : κ * g * c * (κ * g)⁻¹ = κ * (g * c * g⁻¹) * κ⁻¹ := by simp [mul_assoc]
      refine ⟨κ * g, mul_mem hκ hg, ?_⟩
      rw [e]
      refine ⟨(k1.1.mul h1).mul k1.1.inv, (k2.1.mul h2).mul k2.1.inv, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
      · exact ⟨(h3 j h).1.conj (i := i) h h1 k1, (h3 j h).2.conj (i := i) h h2 k2⟩
      · obtain rfl : j = i := Fin.ext h
        exact ⟨a1, a2⟩
  obtain ⟨g, hg, -, -, h⟩ := H n le_rfl
  exact ⟨g, hg, uniform_of_affineAt fun i => (h i i.2).1, uniform_of_affineAt fun i => (h i i.2).2⟩

end OrbitCover.Squarefree
