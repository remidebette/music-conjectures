module

public import MusicConjectures.Paths.FairCayleyAverage
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Nat.Notation
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import MusicConjectures.Paths.FairCayley
public import MusicConjectures.Paths.FairCayleyPaths

/-!
# Nested coset paths in the dihedral groups

For Mathlib's `DihedralGroup n` (rotations `r i`, reflections `sr i`) and a set of colours
`{g, g⁻¹}`, the nested coset path of G5 of [lnv-louis/math](https://github.com/lnv-louis/math)
(`programs/gillibert/RESULTS.md`, AI-written, not checked by us) exists for
every ordering in which all rotation colours come before all reflection colours
(`exists_nested_rotFirst`), or all reflection colours before all rotation colours
(`exists_nested_reflFirst`); its colour counts are the greedy vertex of the rank
(`FairCayley.Nested`).

The steps (`notes/problems/gillibert-fair-traversal.md`): with `ℓ` the last element of the path
so far and `g` the new colour's generator,
* a rotation `g` after a path ending at a rotation, a reflection `g` after one ending at a
  reflection, or a reflection `g` while the subgroup so far has rotations only: copies along
  `(ℓ g)^i` (`step_const`);
* a rotation `g` after a path ending at a reflection: copies along `t i = g, g⁻¹, g, …`, which
  visit the cosets `g^(−i) H` since `ℓ g ℓ = g⁻¹` (`step_alt`).
A reflection after a rotation, once the subgroup has a reflection and the path ends at a
rotation, has no such step (exhaustive search, `scripts/fair_dihedral.py`).

Ours (no source): the statements in Lean and the proofs.
-/

@[expose] public section

namespace FairCayley

open Finset

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
theorem ext_last (L : ℕ) (g p : ℕ → G) {q : ℕ} (hq : 0 < q) (hL : 0 < L) :
    ext L g p (q * L - 1) = g (q - 1) * p (L - 1) := by
  have : q * L - 1 = (q - 1) * L + (L - 1) := by
    rw [Nat.sub_one_mul]; have : L ≤ q * L := Nat.le_mul_of_pos_left L hq; omega
  obtain ⟨a1, a2⟩ := div_mod_add (a := q - 1) (show L - 1 < L by omega)
  simp only [ext, this, a1, a2]

omit [Fintype G] [DecidableEq G] in
theorem tr_const (ℓ g : G) (i : ℕ) : tr ℓ (fun _ => g) i = (ℓ * g) ^ i := by
  induction i with
  | zero => simp [tr]
  | succ i ih => rw [tr, ih, pow_succ, mul_assoc]

omit [Fintype G] [DecidableEq G] in
theorem tr_alt (ℓ g : G) (hℓg : ℓ * g * ℓ = g⁻¹) (i : ℕ) :
    tr ℓ (fun i => if i % 2 = 0 then g else g⁻¹) (2 * i) = g⁻¹ ^ (2 * i) ∧
      tr ℓ (fun i => if i % 2 = 0 then g else g⁻¹) (2 * i + 1) = g⁻¹ ^ (2 * i) * ℓ * g := by
  induction i with
  | zero => simp [tr]
  | succ i ih =>
    have e1 : 2 * (i + 1) = (2 * i + 1) + 1 := by ring
    have h1 : tr ℓ (fun i => if i % 2 = 0 then g else g⁻¹) (2 * (i + 1)) = g⁻¹ ^ (2 * (i + 1)) := by
      rw [e1, tr, ih.2, ite_eq_right (by omega)]
      rw [show g⁻¹ ^ (2 * i) * ℓ * g * ℓ * g⁻¹ = g⁻¹ ^ (2 * i) * (ℓ * g * ℓ) * g⁻¹ by group,
        hℓg, mul_assoc, ← pow_two, ← pow_add]
    refine ⟨h1, ?_⟩
    rw [tr, h1, ite_eq_left (by omega)]

omit [Fintype G] in
/-- The subgroup of an ordering with one more colour `{g, g⁻¹}`. -/
theorem gen_snoc (σ : List (Finset G)) (g : G) :
    gen (σ ++ [({g, g⁻¹} : Finset G)]).toFinset = gen σ.toFinset ⊔ Subgroup.zpowers g := by
  rw [List.toFinset_append, gen_union]
  congr 1
  rw [gen, Subgroup.zpowers_eq_closure]
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro x hx
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty, singleton_biUnion, id,
      coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Subgroup.subset_closure rfl
    · exact Subgroup.inv_mem _ (Subgroup.subset_closure rfl)
  · apply Subgroup.closure_mono
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    simp

omit [Fintype G] [DecidableEq G] in
theorem sup_zpowers_mul_left {H : Subgroup G} {ℓ : G} (hℓ : ℓ ∈ H) (g : G) :
    H ⊔ Subgroup.zpowers (ℓ * g) = H ⊔ Subgroup.zpowers g := by
  apply le_antisymm
  · exact sup_le le_sup_left (Subgroup.zpowers_le.2 (Subgroup.mul_mem _
      (Subgroup.mem_sup_left hℓ) (Subgroup.mem_sup_right (Subgroup.mem_zpowers g))))
  · refine sup_le le_sup_left (Subgroup.zpowers_le.2 ?_)
    have h := Subgroup.mul_mem _ (Subgroup.mem_sup_left (H.inv_mem hℓ))
      (Subgroup.mem_sup_right (Subgroup.mem_zpowers (ℓ * g)))
    rwa [inv_mul_cancel_left] at h

/-- **Step along `(ℓ g)^i`.** -/
theorem step_const {Γ : Set G} {C : Finset (Finset G)} (hC : Colours C) {σ : List (Finset G)}
    {g : G} (hc : ({g, g⁻¹} : Finset G) ∈ C)
    (hcσ : ({g, g⁻¹} : Finset G) ∉ σ) (hgΓ : g ∈ Γ) {p : ℕ → G} (hN : Nested Γ C σ p)
    (hnorm : (Subgroup.zpowers (p (Nat.card (gen σ.toFinset) - 1) * g)).Normal ∨
      (gen σ.toFinset).Normal) :
    ∃ q, 0 < q ∧ Nested Γ C (σ ++ [{g, g⁻¹}])
      (ext (Nat.card (gen σ.toFinset)) (tr (p (Nat.card (gen σ.toFinset) - 1)) fun _ => g) p) ∧
      (p (Nat.card (gen σ.toFinset) - 1) * g) ^ q ∈ gen σ.toFinset ∧
      (∀ i, 0 < i → i < q → (p (Nat.card (gen σ.toFinset) - 1) * g) ^ i ∉ gen σ.toFinset) ∧
      q * Nat.card (gen σ.toFinset) = Nat.card (gen (σ ++ [{g, g⁻¹}]).toFinset) := by
  set H := gen σ.toFinset
  set ℓ := p (Nat.card H - 1)
  have hL : 0 < Nat.card H := Nat.card_pos
  have hℓ : ℓ ∈ H := hN.path.mem _ (Nat.sub_lt hL one_pos)
  have hH' : gen (σ ++ [({g, g⁻¹} : Finset G)]).toFinset = H ⊔ Subgroup.zpowers (ℓ * g) := by
    rw [gen_snoc, sup_zpowers_mul_left hℓ]
  obtain ⟨q, hq, hmem, hdist, hρq, hρmin⟩ :=
    cosets_distinct H (ℓ * g) hnorm (tr ℓ fun _ => g) (fun i => by
      rw [tr_const, inv_mul_cancel]; exact one_mem _)
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, zero_mul] at hq
      have := (Nat.card_pos : 0 < Nat.card (H ⊔ Subgroup.zpowers (ℓ * g) : Subgroup G))
      omega
    · exact h
  rw [← hH'] at hq hmem
  refine ⟨q, hq0, nested_snoc hC hc hcσ hN hq0 (t := fun _ => g) (fun _ => by simp) hq ?_,
    hρq, hρmin, hq⟩
  exact ext_isCosetPath hN.path (hH' ▸ le_sup_left) (fun _ => hgΓ) hq (fun i _ => hmem i) hdist

/-- **Step along `g, g⁻¹, g, …`**, when `ℓ g ℓ = g⁻¹`. -/
theorem step_alt {Γ : Set G} {C : Finset (Finset G)} (hC : Colours C) {σ : List (Finset G)}
    {g : G} (hc : ({g, g⁻¹} : Finset G) ∈ C)
    (hcσ : ({g, g⁻¹} : Finset G) ∉ σ) (hgΓ : g ∈ Γ) (hgΓ' : g⁻¹ ∈ Γ) {p : ℕ → G}
    (hN : Nested Γ C σ p)
    (hℓg : p (Nat.card (gen σ.toFinset) - 1) * g * p (Nat.card (gen σ.toFinset) - 1) = g⁻¹)
    (hnorm : (Subgroup.zpowers g⁻¹).Normal) :
    ∃ p', Nested Γ C (σ ++ [{g, g⁻¹}]) p' := by
  set H := gen σ.toFinset
  set ℓ := p (Nat.card H - 1)
  have hL : 0 < Nat.card H := Nat.card_pos
  have hℓ : ℓ ∈ H := hN.path.mem _ (Nat.sub_lt hL one_pos)
  set t : ℕ → G := fun i => if i % 2 = 0 then g else g⁻¹
  have hH' : gen (σ ++ [({g, g⁻¹} : Finset G)]).toFinset = H ⊔ Subgroup.zpowers g⁻¹ := by
    rw [gen_snoc, Subgroup.zpowers_inv]
  have hρ : ∀ i, (g⁻¹ ^ i)⁻¹ * tr ℓ t i ∈ H := by
    intro i
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
    · rw [(tr_alt ℓ g hℓg j).1, inv_mul_cancel]; exact one_mem _
    · rw [(tr_alt ℓ g hℓg j).2]
      have : (g⁻¹ ^ (2 * j + 1))⁻¹ * (g⁻¹ ^ (2 * j) * ℓ * g) = g * ℓ * g := by
        rw [pow_succ]; group
      rw [this]
      have : g * ℓ * g = ℓ⁻¹ := by
        rw [eq_inv_iff_mul_eq_one]
        calc g * ℓ * g * ℓ = g * (ℓ * g * ℓ) := by group
          _ = 1 := by rw [hℓg, mul_inv_cancel]
      rw [this]; exact H.inv_mem hℓ
  obtain ⟨q, hq, hmem, hdist, -, -⟩ := cosets_distinct H g⁻¹ (Or.inl hnorm) (tr ℓ t) hρ
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, zero_mul] at hq
      have := (Nat.card_pos : 0 < Nat.card (H ⊔ Subgroup.zpowers g⁻¹ : Subgroup G))
      omega
    · exact h
  have ht : ∀ i, t i ∈ ({g, g⁻¹} : Finset G) := fun i => by
    simp only [t]; split_ifs <;> simp
  rw [← hH'] at hq hmem
  refine ⟨_, nested_snoc hC hc hcσ hN hq0 ht hq ?_⟩
  exact ext_isCosetPath hN.path (hH' ▸ le_sup_left)
    (fun i => by simp only [t]; split_ifs; exacts [hgΓ, hgΓ']) hq (fun i _ => hmem i) hdist

end FairCayley

namespace FairDihedral

open DihedralGroup FairCayley Finset

variable {n : ℕ} [NeZero n]

/-- Rotations. -/
def IsRot : DihedralGroup n → Prop
  | r _ => True
  | sr _ => False

/-- The subgroup of rotations (Tau Ceti's `TauCeti.dihedralRotations`). -/
abbrev rot (n : ℕ) : Subgroup (DihedralGroup n) := TauCeti.dihedralRotations n

omit [NeZero n] in
theorem r_mem_rot (i : ZMod n) : r i ∈ rot n := TauCeti.r_mem_dihedralRotations i

omit [NeZero n] in
theorem mem_rot_iff {x : DihedralGroup n} : x ∈ rot n ↔ IsRot x := by
  cases x <;> simp [IsRot, rot, TauCeti.mem_dihedralRotations_iff]

omit [NeZero n] in
theorem sr_notMem_rot (i : ZMod n) : sr i ∉ rot n := TauCeti.sr_notMem_dihedralRotations i

omit [NeZero n] in
/-- The rotations are the cyclic subgroup generated by `r 1` (Mathlib's `Subgroup.zpowers`). -/
theorem rot_eq_zpowers : rot n = Subgroup.zpowers (r 1) := by
  ext x
  rw [Subgroup.mem_zpowers_iff]
  cases x with
  | r i => exact iff_of_true (r_mem_rot i) ⟨(i.cast : ℤ), by rw [r_one_zpow, ZMod.intCast_zmod_cast]⟩
  | sr i => exact iff_of_false (sr_notMem_rot i) (by rintro ⟨k, hk⟩; rw [r_one_zpow] at hk; cases hk)

omit [NeZero n] in
/-- A subgroup of rotations is normal. -/
theorem normal_of_le_rot {K : Subgroup (DihedralGroup n)} (hK : K ≤ rot n) : K.Normal := by
  constructor
  intro x hx g
  obtain ⟨i, rfl⟩ : ∃ i, x = r i := by
    have := hK hx
    cases x with
    | r i => exact ⟨i, rfl⟩
    | sr i => exact absurd this (sr_notMem_rot i)
  cases g with
  | r j =>
    convert hx using 1
    rw [inv_r, r_mul_r, r_mul_r]; congr 1; ring
  | sr j =>
    convert K.inv_mem hx using 1
    rw [inv_sr, sr_mul_r, sr_mul_sr, inv_r]; congr 1; ring

omit [NeZero n] in
theorem zpowers_r_le_rot (k : ZMod n) : Subgroup.zpowers (r k) ≤ rot n :=
  Subgroup.zpowers_le.2 (r_mem_rot k)

/-- **A rotation colour.** -/
theorem step_rot {Γ : Set (DihedralGroup n)} {C : Finset (Finset (DihedralGroup n))}
    (hC : Colours C) {σ : List (Finset (DihedralGroup n))} {k : ZMod n}
    (hc : ({r k, (r k)⁻¹} : Finset _) ∈ C) (hcσ : ({r k, (r k)⁻¹} : Finset _) ∉ σ)
    (hgΓ : r k ∈ Γ) (hgΓ' : (r k)⁻¹ ∈ Γ) {p : ℕ → DihedralGroup n} (hN : Nested Γ C σ p) :
    ∃ p', Nested Γ C (σ ++ [{r k, (r k)⁻¹}]) p' := by
  rcases hℓ : p (Nat.card (gen σ.toFinset) - 1) with j | b
  · have hnorm : (Subgroup.zpowers (p (Nat.card (gen σ.toFinset) - 1) * r k)).Normal := by
      rw [hℓ, r_mul_r]; exact normal_of_le_rot (zpowers_r_le_rot _)
    obtain ⟨q, -, hN', -⟩ := step_const hC hc hcσ hgΓ hN (Or.inl hnorm)
    exact ⟨_, hN'⟩
  · refine step_alt hC hc hcσ hgΓ hgΓ' hN ?_ ?_
    · rw [hℓ, sr_mul_r, sr_mul_sr, inv_r]; congr 1; ring
    · rw [inv_r]; exact normal_of_le_rot (zpowers_r_le_rot _)

/-- **A reflection colour**, after a path that ends at a reflection or while the subgroup has
rotations only; the new path ends at a reflection. -/
theorem step_refl {Γ : Set (DihedralGroup n)} {C : Finset (Finset (DihedralGroup n))}
    (hC : Colours C) {σ : List (Finset (DihedralGroup n))} {b : ZMod n}
    (hc : ({sr b, (sr b)⁻¹} : Finset _) ∈ C) (hcσ : ({sr b, (sr b)⁻¹} : Finset _) ∉ σ)
    (hgΓ : sr b ∈ Γ) {p : ℕ → DihedralGroup n} (hN : Nested Γ C σ p)
    (hinv : IsRot (p (Nat.card (gen σ.toFinset) - 1)) → gen σ.toFinset ≤ rot n) :
    ∃ p', Nested Γ C (σ ++ [{sr b, (sr b)⁻¹}]) p' ∧
      ¬ IsRot (p' (Nat.card (gen (σ ++ [{sr b, (sr b)⁻¹}]).toFinset) - 1)) := by
  set L := Nat.card (gen σ.toFinset)
  have hL : 0 < L := Nat.card_pos
  rcases hℓ : p (L - 1) with j | a
  · have hle := hinv (by rw [hℓ]; trivial)
    obtain ⟨q, hq0, hN', hρq, hρmin, hq⟩ := step_const hC hc hcσ hgΓ hN
      (Or.inr (normal_of_le_rot hle))
    refine ⟨_, hN', ?_⟩
    rw [← hq, ext_last _ _ _ hq0 hL, tr_const, hℓ]
    have hρ : r j * sr b = sr (b - j) := r_mul_sr j b
    rw [hρ]
    have hq2 : q = 2 := by
      rw [hℓ, hρ] at hρq hρmin
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have : q = 1 := by omega
        rw [this, pow_one] at hρq
        exact sr_notMem_rot _ (hle hρq)
      · exact hρmin 2 (by omega) h (by rw [pow_two, sr_mul_sr, sub_self, r_zero]; exact one_mem _)
    rw [hq2, show 2 - 1 = 1 from rfl, pow_one, sr_mul_r]
    exact id
  · have hnorm : (Subgroup.zpowers (p (L - 1) * sr b)).Normal := by
      rw [hℓ, sr_mul_sr]; exact normal_of_le_rot (zpowers_r_le_rot _)
    obtain ⟨q, hq0, hN', -, -, hq⟩ := step_const hC hc hcσ hgΓ hN (Or.inl hnorm)
    refine ⟨_, hN', ?_⟩
    rw [← hq, ext_last _ _ _ hq0 hL, tr_const, hℓ, sr_mul_sr, r_pow, r_mul_sr]
    exact id

/-- A rotation colour of `C` (generator `r k`). -/
def RotColour (Γ : Set (DihedralGroup n)) (C : Finset (Finset (DihedralGroup n)))
    (c : Finset (DihedralGroup n)) : Prop :=
  c ∈ C ∧ ∃ k, c = {r k, (r k)⁻¹} ∧ r k ∈ Γ ∧ (r k)⁻¹ ∈ Γ

/-- A reflection colour of `C` (generator `sr b`). -/
def ReflColour (Γ : Set (DihedralGroup n)) (C : Finset (Finset (DihedralGroup n)))
    (c : Finset (DihedralGroup n)) : Prop :=
  c ∈ C ∧ ∃ b, c = {sr b, (sr b)⁻¹} ∧ sr b ∈ Γ

theorem extend_rots {Γ : Set (DihedralGroup n)} {C : Finset (Finset (DihedralGroup n))}
    (hC : Colours C) (σ τ : List (Finset (DihedralGroup n))) (hnd : (σ ++ τ).Nodup)
    (hτ : ∀ c ∈ τ, RotColour Γ C c) {p : ℕ → DihedralGroup n} (hN : Nested Γ C σ p) :
    ∃ p', Nested Γ C (σ ++ τ) p' := by
  induction τ using List.reverseRecOn with
  | nil => exact ⟨p, by simpa using hN⟩
  | append_singleton τ₀ c ih =>
    rw [← List.append_assoc] at hnd ⊢
    obtain ⟨p₀, hp₀⟩ := ih (List.Nodup.of_append_left hnd)
      (fun c' hc' => hτ c' (List.mem_append_left _ hc'))
    obtain ⟨hcC, k, rfl, hk, hk'⟩ := hτ c (List.mem_append_right _ (List.mem_singleton_self _))
    have hcσ : ({r k, (r k)⁻¹} : Finset _) ∉ σ ++ τ₀ := by
      intro h
      have := List.nodup_append.1 hnd
      exact this.2.2 _ h _ (List.mem_singleton_self _) rfl
    exact step_rot hC hcC hcσ hk hk' hp₀

theorem extend_refls {Γ : Set (DihedralGroup n)} {C : Finset (Finset (DihedralGroup n))}
    (hC : Colours C) (σ π : List (Finset (DihedralGroup n))) (hnd : (σ ++ π).Nodup)
    (hπ : ∀ c ∈ π, ReflColour Γ C c) {p : ℕ → DihedralGroup n} (hN : Nested Γ C σ p)
    (hinv : IsRot (p (Nat.card (gen σ.toFinset) - 1)) → gen σ.toFinset ≤ rot n) :
    ∃ p', Nested Γ C (σ ++ π) p' ∧
      (IsRot (p' (Nat.card (gen (σ ++ π).toFinset) - 1)) → gen (σ ++ π).toFinset ≤ rot n) := by
  induction π using List.reverseRecOn with
  | nil => exact ⟨p, by simpa using hN, by simpa using hinv⟩
  | append_singleton π₀ c ih =>
    rw [← List.append_assoc] at hnd ⊢
    obtain ⟨p₀, hp₀, hinv₀⟩ := ih (List.Nodup.of_append_left hnd)
      (fun c' hc' => hπ c' (List.mem_append_left _ hc'))
    obtain ⟨hcC, b, rfl, hb⟩ := hπ c (List.mem_append_right _ (List.mem_singleton_self _))
    have hcσ : ({sr b, (sr b)⁻¹} : Finset _) ∉ σ ++ π₀ := by
      intro h
      have := List.nodup_append.1 hnd
      exact this.2.2 _ h _ (List.mem_singleton_self _) rfl
    obtain ⟨p', hp', hnot⟩ := step_refl hC hcC hcσ hb hp₀ hinv₀
    exact ⟨p', hp', fun h => absurd h hnot⟩

omit [NeZero n] in
theorem gen_le_rot (τ : List (Finset (DihedralGroup n))) {Γ : Set (DihedralGroup n)}
    {C : Finset (Finset (DihedralGroup n))} (hτ : ∀ c ∈ τ, RotColour Γ C c) :
    gen τ.toFinset ≤ rot n := by
  rw [gen, Subgroup.closure_le]
  intro x hx
  simp only [coe_biUnion, List.coe_toFinset, Set.mem_ofPred_eq, id, Set.mem_iUnion, mem_coe,
    exists_prop] at hx
  obtain ⟨c, hc, hx⟩ := hx
  obtain ⟨-, k, rfl, -, -⟩ := hτ c hc
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact r_mem_rot k
  · exact (rot n).inv_mem (r_mem_rot k)

/-- **Rotations first.** Every ordering with all its rotation colours before all its
reflection colours has a nested coset path. -/
theorem exists_nested_rotFirst {Γ : Set (DihedralGroup n)} {C : Finset (Finset (DihedralGroup n))}
    (hC : Colours C) (τ π : List (Finset (DihedralGroup n))) (hnd : (τ ++ π).Nodup)
    (hτ : ∀ c ∈ τ, RotColour Γ C c) (hπ : ∀ c ∈ π, ReflColour Γ C c) :
    ∃ p, Nested Γ C (τ ++ π) p := by
  obtain ⟨p₁, hp₁⟩ := extend_rots hC [] τ (by simpa using List.Nodup.of_append_left hnd) hτ
    (nested_nil Γ C)
  rw [List.nil_append] at hp₁
  obtain ⟨p, hp, -⟩ := extend_refls hC τ π hnd hπ hp₁ (fun _ => gen_le_rot τ hτ)
  exact ⟨p, hp⟩

/-- **Reflections first.** Every ordering with all its reflection colours before all its
rotation colours has a nested coset path. -/
theorem exists_nested_reflFirst {Γ : Set (DihedralGroup n)}
    {C : Finset (Finset (DihedralGroup n))} (hC : Colours C) (π τ : List (Finset (DihedralGroup n)))
    (hnd : (π ++ τ).Nodup) (hπ : ∀ c ∈ π, ReflColour Γ C c) (hτ : ∀ c ∈ τ, RotColour Γ C c) :
    ∃ p, Nested Γ C (π ++ τ) p := by
  obtain ⟨p₁, hp₁, -⟩ := extend_refls hC [] π (by simpa using List.Nodup.of_append_left hnd) hπ
    (nested_nil Γ C) (fun _ => by
      rw [List.toFinset_nil, gen_empty]; exact bot_le)
  rw [List.nil_append] at hp₁
  exact extend_rots hC π τ hnd hτ hp₁

end FairDihedral
