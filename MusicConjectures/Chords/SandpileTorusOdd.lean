module

public import Mathlib.RingTheory.Filtration
public import MusicConjectures.Chords.SandpileTorusCoords
public import MusicConjectures.Chords.SandpileTorusTriads
public import MusicConjectures.Chords.SandpileH2Assembly

/-!
# H₂, the torus types: the notes at the odd levels

The last piece of H₂ for the notes (torus §4″ of `notes/problems/sandpile-h2-torus.md`). By
`index_nsmul_quot_eq` (`SandpileTorusCoords`), `|Q_b(N)/3^r|` is `3^r [𝔹 : J_b + (3^r)]` times
`[S : n₀Λ + R_b(r)]`, where `S = O × O/ūᵇ` holds the coordinates of `J_b/zJ_b`, `Λ` is the image
of `ℤ₃x₂ + ℤ₃x₁` and `R_b(r)` that of `J_b ∩ 3^r𝔹`. The notes (`n₀ = 1`) and the triads
(`n₀ = v`) differ only in the last factor, and at an odd level `b ≥ 3` it is the same for both
below `r = b` and 3 times larger for the triads from `r = b` on (`index_lam_v_eq`). The triads'
type being known (`card_torsionBy_quot_v_level`), the notes' follows.

* **Two maps onto `O/ūᵇ`** with kernels `Λ` and `vΛ` (`psi1`, `psiV` through `σ_v`), so that
  `[S : Λ + R] = [O/ūᵇ : ψ(R)]` (`index_lam_one_sup`, `index_lam_v_sup`).
* **Below the level**: `R_b(r + 2) = 3 R_b(r)` (`Rimg_add_two`, from the two steps
  `coordF_three_mul`, `two_step`), `R_b(0) = S`, and `R_b(1)` is explicit (`mem_Rimg_one`); the two
  images are then `ūᵏ`-multiples with the same index (`index_lam_eq_of_lt`).
* **Above the level**: `R_b(b + m) = O · 3^m w_b`, `w_b` the coordinates of `3^b`
  (`coordF_three_pow_odd`, by the two steps from `3 ∈ J₁`), and the `ū`-coordinate on `ūⁿO`
  (`cO_tco_sub_mem_odd`) gives the images `ū^(b−1) 3^m (B + a)O` and `ū^(b−1) 3^m B O`.
* **The base**: `3 ∈ J₁` (`three_mem_Jc_one`) from the notes' count at the level `πO` and the
  Artin–Rees lemma (Mathlib's `Ideal.exists_pow_inf_eq_pow_smul`), and the two unit conditions
  on `B₁` from the notes' and triads' counts there (`exists_B₁`).
* **T5 and H₂ for the notes**: `card_torsionBy_quot_one_level`, `sandpile_h2_notes_of_valuation`.

The Artin–Rees lemma is Mathlib's (`Mathlib/RingTheory/Filtration.lean`); the rest is ours
(elementary).
-/

@[expose] public section

open PowerSeries AddCommGroup IsLocalRing

/-! ### Indices along maps -/

section Index

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

theorem AddSubgroup.index_ker_sup_eq_map (f : G →+ H) (hf : Function.Surjective f)
    (R : AddSubgroup G) : (f.ker ⊔ R).index = (R.map f).index := by
  rw [← AddSubgroup.index_comap_of_surjective _ hf, AddSubgroup.comap_map_eq, sup_comm]

theorem AddSubgroup.index_map_sup_eq (σ : G →+ G) (hσ : Function.Injective σ)
    (L R : AddSubgroup G) (hR : R ≤ σ.range) :
    (L.map σ ⊔ R).index = σ.range.index * (L ⊔ R.comap σ).index := by
  have : L.map σ ⊔ R = (L ⊔ R.comap σ).map σ := by
    rw [AddSubgroup.map_sup, AddSubgroup.map_comap_eq, inf_eq_right.2 hR]
  rw [this, AddSubgroup.index_map_of_injective _ hσ, mul_comm]

/-- `m X`. -/
def AddSubgroup.smulSub (m : ℕ) (X : AddSubgroup G) : AddSubgroup G := X.map (m • AddMonoidHom.id G)

theorem AddSubgroup.mem_smulSub {m : ℕ} {X : AddSubgroup G} {x : G} :
    x ∈ X.smulSub m ↔ ∃ y ∈ X, m • y = x := by
  simp [AddSubgroup.smulSub]

theorem AddSubgroup.map_smulSub (f : G →+ H) (m : ℕ) (X : AddSubgroup G) :
    (X.smulSub m).map f = (X.map f).smulSub m := by
  rw [AddSubgroup.smulSub, AddSubgroup.smulSub, AddSubgroup.map_map, AddSubgroup.map_map]
  congr 1
  ext x; simp

theorem AddSubgroup.smulSub_smulSub (m k : ℕ) (X : AddSubgroup G) :
    (X.smulSub m).smulSub k = X.smulSub (k * m) := by
  rw [AddSubgroup.smulSub, AddSubgroup.smulSub, AddSubgroup.smulSub, AddSubgroup.map_map]
  congr 1
  ext x; simp [mul_smul]

theorem AddSubgroup.smulSub_sup (m : ℕ) (X Y : AddSubgroup G) :
    (X ⊔ Y).smulSub m = X.smulSub m ⊔ Y.smulSub m := AddSubgroup.map_sup _ _ _

end Index

namespace Sandpile

namespace CurveRing

/-! ### `n₀Λ` in the coordinates -/

/-- `(s, t) ↦ n(t + ūs, −s)`: the coordinates of `n₀(s x₂ + t x₁)`. -/
noncomputable def lamHom (n : Ob) (b : ℕ) : ℤ_[3] × ℤ_[3] →+ Ob × Tq b where
  toFun st := (n * (cO st.2 + uO * cO st.1), -projT b (n * cO st.1))
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk, mul_add, neg_add]
    congr 1; ring

theorem cimg_Lpre {n₀ : CurveRing} (b : ℕ) : cimg b (Lpre n₀ b) = (lamHom (mkO n₀) b).range := by
  ext p
  rw [mem_cimg]
  constructor
  · rintro ⟨E, hE, -, rfl⟩
    obtain ⟨a, ha, c, hc, rfl⟩ := mem_Lpre.1 hE
    obtain ⟨l, hl⟩ := mem_lineSub.1 ha
    obtain ⟨l', hl'⟩ := mem_lineSub.1 hc
    have ea : mkO a = cO l * mkO n₀ := by
      rw [← sub_eq_zero, RingHom.comp_apply, ← map_mul, ← map_sub]; exact mkO_eq_zero_iff.2 hl
    have ec : mkO c = cO l' * mkO n₀ := by
      rw [← sub_eq_zero, RingHom.comp_apply, ← map_mul, ← map_sub]; exact mkO_eq_zero_iff.2 hl'
    refine ⟨(l, l'), ?_⟩
    rw [coordF_eq (c₂ := a) (c₁ := c) (by ring)]
    simp only [lamHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coordOf, ea, ec]
    congr 1 <;> ring_nf
  · rintro ⟨⟨s, t⟩, rfl⟩
    refine ⟨xB b * (constHom s * n₀) + xA b * (constHom t * n₀),
      mem_Lpre.2 ⟨_, (lineConst n₀ s).2, _, (lineConst n₀ t).2, rfl⟩,
      (Jc b).add_mem (Ideal.mul_mem_right _ _ (xB_mem b)) (Ideal.mul_mem_right _ _ (xA_mem b)), ?_⟩
    rw [coordF_eq (c₂ := constHom s * n₀) (c₁ := constHom t * n₀) (by ring)]
    simp only [lamHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coordOf, map_mul, RingHom.comp_apply]
    congr 1 <;> ring_nf

/-! ### `ūᵏ T_b` -/

/-- `ūᵏ (O/ū^b)`. -/
noncomputable def tsub (b k : ℕ) : AddSubgroup (Tq b) := (uSub k).map (projT b)

theorem uSub_zero : uSub 0 = ⊤ := by
  ext x; simp only [AddSubgroup.mem_top, iff_true]; exact ⟨x, by simp⟩

theorem uSub_sup {k l : ℕ} (h : k ≤ l) : uSub k ⊔ uSub l = uSub k := sup_eq_left.2 (uSub_le h)

theorem index_tsub (b k : ℕ) : (tsub b k).index = 3 ^ min k b := by
  rw [tsub, ← AddSubgroup.index_comap_of_surjective _ (projT_surjective b),
    AddSubgroup.comap_map_eq, QuotientAddGroup.ker_mk']
  rcases le_total k b with h | h
  · rw [uSub_sup h, min_eq_left h, index_uSub]
  · rw [sup_comm, uSub_sup h, min_eq_right h, index_uSub]

theorem tsub_zero (b : ℕ) : tsub b 0 = ⊤ := by
  rw [tsub, uSub_zero, AddSubgroup.map_top_of_surjective _ (projT_surjective b)]

theorem tsub_eq_bot {b k : ℕ} (h : b ≤ k) : tsub b k = ⊥ := by
  rw [tsub, AddSubgroup.map_eq_bot_iff, QuotientAddGroup.ker_mk']; exact uSub_le h

/-- `3 = ū² κ` with `κ = (ū − 1)⁻¹`. -/
theorem exists_three_eq : ∃ κ : Ob, IsUnit κ ∧ 3 = uO ^ 2 * κ := by
  obtain ⟨ι, hι⟩ := isUnit_uO_sub_one.exists_left_inv
  refine ⟨ι, isUnit_iff_exists_inv.2 ⟨uO - 1, hι⟩, ?_⟩
  linear_combination (-ι) * uO_sq_eq - 3 * hι

theorem smulSub_uSub (m k : ℕ) : (uSub k).smulSub (3 ^ m) = uSub (k + 2 * m) := by
  obtain ⟨κ, hκ, h3⟩ := exists_three_eq
  obtain ⟨κ', hκ'⟩ := hκ.exists_left_inv
  ext x
  rw [AddSubgroup.mem_smulSub, mem_uSub]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    refine ⟨κ ^ m * y, ?_⟩
    simp only [AddMonoidHom.coe_mulLeft, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, h3]
    ring
  · rintro ⟨y, rfl⟩
    refine ⟨uO ^ k * (κ' ^ m * y), ⟨κ' ^ m * y, rfl⟩, ?_⟩
    simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, h3, mul_pow]
    calc (uO ^ 2) ^ m * κ ^ m * (uO ^ k * (κ' ^ m * y))
        = uO ^ (k + 2 * m) * ((κ' * κ) ^ m * y) := by ring
      _ = uO ^ (k + 2 * m) * y := by rw [hκ', one_pow, one_mul]

theorem smulSub_tsub (b m k : ℕ) : (tsub b k).smulSub (3 ^ m) = tsub b (k + 2 * m) := by
  rw [tsub, ← AddSubgroup.map_smulSub, smulSub_uSub, tsub]

/-! ### The maps `Ψ` -/

/-- `Ψ(α, β) = β + t(α)`, `t` the `ū`-coordinate: its kernel is `Λ`. -/
noncomputable def psi1 (b : ℕ) : Ob × Tq b →+ Tq b :=
  AddMonoidHom.snd _ _ + (projT b).comp ((cO.toAddMonoidHom.comp tco).comp (AddMonoidHom.fst _ _))

theorem psi1_apply (b : ℕ) (p : Ob × Tq b) : psi1 b p = p.2 + projT b (cO (tco p.1)) := rfl

theorem psi1_surjective (b : ℕ) : Function.Surjective (psi1 b) :=
  fun β => ⟨(0, β), by simp [psi1_apply]⟩

theorem tco_cO (s : ℤ_[3]) : tco (cO s) = 0 := tco_eq (s := s) (t := 0) (by simp)

theorem tco_cO_mul_uO (t : ℤ_[3]) : tco (cO t * uO) = t := tco_eq (s := 0) (by simp)

theorem ker_psi1 (b : ℕ) : (psi1 b).ker = (lamHom 1 b).range := by
  ext ⟨α, β⟩
  rw [AddMonoidHom.mem_ker, psi1_apply]
  constructor
  · intro h
    obtain ⟨s, t, rfl⟩ := exists_coords α
    refine ⟨(t, s), ?_⟩
    simp only [lamHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_mul, Prod.mk.injEq]
    refine ⟨by ring, ?_⟩
    simp only [map_add, tco_cO, tco_cO_mul_uO, zero_add] at h
    exact (neg_eq_of_add_eq_zero_left h)
  · rintro ⟨⟨s, t⟩, he⟩
    simp only [lamHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_mul, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [mul_comm uO, tco_cO_add, neg_add_cancel]

/-- `v̄`. -/
noncomputable abbrev vO : Ob := mkO v

/-- `(α, β) ↦ (v̄α, β)`. -/
noncomputable def sigV (b : ℕ) : Ob × Tq b →+ Ob × Tq b :=
  (AddMonoidHom.mulLeft vO).prodMap (AddMonoidHom.id _)

theorem vO_ne_zero : vO ≠ 0 := fun h => v_notMem_span_z (mkO_eq_zero_iff.1 h)

theorem sigV_injective (b : ℕ) : Function.Injective (sigV b) := by
  rintro ⟨α, β⟩ ⟨α', β'⟩ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  change vO * α = vO * α' at h1
  change β = β' at h2
  rw [mul_left_cancel₀ vO_ne_zero h1, h2]

/-- `v̄ = ū θ` with `θ` a unit. -/
theorem exists_vO_eq : ∃ θ : Ob, IsUnit θ ∧ vO = uO * θ := by
  obtain ⟨ι, hι⟩ := isUnit_uO_sub_one.exists_left_inv
  refine ⟨2 * ι, ?_, ?_⟩
  · refine (IsUnit.mul ?_ (isUnit_iff_exists_inv.2 ⟨uO - 1, hι⟩))
    refine isUnit_iff_exists_inv.2 ⟨cO half, ?_⟩
    have := congrArg mkO mk_const_half_mul_two
    rw [map_mul, map_one] at this
    rw [mul_comm]; exact this
  · show mkO v = _
    rw [mkO_v]
    linear_combination (-(6 - 2 * uO)) * hι - 2 * ι * uO_sq_eq

theorem range_sigV (b : ℕ) : (sigV b).range = (uSub 1).prod ⊤ := by
  obtain ⟨θ, hθ, he⟩ := exists_vO_eq
  obtain ⟨θ', hθ'⟩ := hθ.exists_left_inv
  ext ⟨α, β⟩
  simp only [AddMonoidHom.mem_range, AddSubgroup.mem_prod, AddSubgroup.mem_top, and_true, mem_uSub,
    sigV, AddMonoidHom.coe_prodMap, Prod.map, AddMonoidHom.coe_mulLeft, AddMonoidHom.id_apply,
    Prod.mk.injEq, Prod.exists, pow_one]
  constructor
  · rintro ⟨a, b', rfl, rfl⟩; exact ⟨θ * a, by rw [he]; ring⟩
  · rintro ⟨y, rfl⟩; exact ⟨θ' * y, β, by rw [he]; linear_combination uO * y * hθ', rfl⟩

theorem index_range_sigV (b : ℕ) : (sigV b).range.index = 3 := by
  rw [range_sigV, AddSubgroup.index_prod, index_uSub_one, AddSubgroup.index_top, mul_one]

/-- `Ψ_v(α, β) = β + v̄ t(α)`. -/
noncomputable def psiV (b : ℕ) : Ob × Tq b →+ Tq b :=
  AddMonoidHom.snd _ _ + (projT b).comp (((AddMonoidHom.mulLeft vO).comp
    (cO.toAddMonoidHom.comp tco)).comp (AddMonoidHom.fst _ _))

theorem psiV_apply (b : ℕ) (p : Ob × Tq b) : psiV b p = p.2 + projT b (vO * cO (tco p.1)) := rfl

theorem psiV_surjective (b : ℕ) : Function.Surjective (psiV b) :=
  fun β => ⟨(0, β), by simp [psiV_apply]⟩

/-- `(s, t) ↦ (t + ūs, −v̄s)`, so that `σ_v` of it is `n₀Λ` for `n₀ = v`. -/
noncomputable def lamV (b : ℕ) : ℤ_[3] × ℤ_[3] →+ Ob × Tq b where
  toFun st := (cO st.2 + uO * cO st.1, -projT b (vO * cO st.1))
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk, mul_add, neg_add]
    congr 1; ring

theorem map_sigV_lamV (b : ℕ) : (lamV b).range.map (sigV b) = (lamHom vO b).range := by
  rw [← AddMonoidHom.range_comp]
  congr 1

theorem ker_psiV (b : ℕ) : (psiV b).ker = (lamV b).range := by
  ext ⟨α, β⟩
  rw [AddMonoidHom.mem_ker, psiV_apply]
  constructor
  · intro h
    obtain ⟨s, t, rfl⟩ := exists_coords α
    refine ⟨(t, s), ?_⟩
    simp only [lamV, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq]
    refine ⟨by ring, ?_⟩
    simp only [map_add, tco_cO, tco_cO_mul_uO, zero_add] at h
    exact (neg_eq_of_add_eq_zero_left h)
  · rintro ⟨⟨s, t⟩, he⟩
    simp only [lamV, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [mul_comm uO, tco_cO_add, neg_add_cancel]

/-- **The two counts against the images**: `[S : Λ + R] = [T : Ψ R]` and, for `R ⊂ σ_v S`,
`[S : vΛ + R] = 3 [T : Ψ_v σ_v⁻¹ R]`. -/
theorem index_lam_one_sup (b : ℕ) (R : AddSubgroup (Ob × Tq b)) :
    ((lamHom 1 b).range ⊔ R).index = (R.map (psi1 b)).index := by
  rw [← ker_psi1, AddSubgroup.index_ker_sup_eq_map _ (psi1_surjective b)]

theorem index_lam_v_sup (b : ℕ) (R : AddSubgroup (Ob × Tq b)) (hR : R ≤ (sigV b).range) :
    ((lamHom vO b).range ⊔ R).index = 3 * ((R.comap (sigV b)).map (psiV b)).index := by
  rw [← map_sigV_lamV, AddSubgroup.index_map_sup_eq _ (sigV_injective b) _ _ hR,
    index_range_sigV, ← ker_psiV, AddSubgroup.index_ker_sup_eq_map _ (psiV_surjective b)]

/-! ### The images `R_b(r)` of `J_b ∩ (3^r)` -/

theorem mem_Jc_iff_three_mul {c : ℕ} (hc : 1 ≤ c) (y : CurveRing) :
    y ∈ Jc c ↔ 3 * y ∈ Jc (c + 1) := by
  rw [← idealOf_level, ← idealOf_level]; exact mem_idealOf_level_iff hc y

theorem mem_Jc_iff_three_pow_mul {c : ℕ} (hc : 1 ≤ c) (r : ℕ) (y : CurveRing) :
    y ∈ Jc c ↔ 3 ^ r * y ∈ Jc (c + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [ih, mem_Jc_iff_three_mul (by omega), ← mul_assoc, ← pow_succ', ← add_assoc]

theorem coordF_eq_iff {c : ℕ} {E F : CurveRing} (hE : E ∈ Jc c) (hF : F ∈ Jc c) :
    coordF c E = coordF c F ↔ ∃ w ∈ Jc c, E - F = z * w := by
  have := coord_eq_zero_iff (c := c) ⟨E - F, (Jc c).sub_mem hE hF⟩
  change coordF c (E - F) = 0 ↔ _ at this
  rw [coordF_sub hE hF, sub_eq_zero] at this
  exact this

/-- Below the level, `J_b ∩ (3^r) = 3^r J_(b−r)`. -/
theorem mem_Rimg_iff {b r : ℕ} (hr : r + 1 ≤ b) {p : Ob × Tq b} :
    p ∈ Rimg b r ↔ ∃ E ∈ Jc (b - r), coordF b (3 ^ r * E) = p := by
  rw [mem_cimg]
  constructor
  · rintro ⟨x, ⟨hxJ, hx3⟩, -, rfl⟩
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx3
    refine ⟨y, ?_, by rw [mul_comm]⟩
    have h1 : 3 ^ r * y ∈ Jc b := (mul_comm y (3 ^ r)) ▸ hxJ
    rw [mem_Jc_iff_three_pow_mul (by omega) r, Nat.sub_add_cancel (by omega : r ≤ b)]
    exact h1
  · rintro ⟨E, hE, rfl⟩
    have h : 3 ^ r * E ∈ Jc b := by
      rw [mem_Jc_iff_three_pow_mul (by omega) r, Nat.sub_add_cancel (by omega : r ≤ b)] at hE
      exact hE
    exact ⟨_, ⟨h, Ideal.mem_span_singleton'.2 ⟨E, mul_comm _ _⟩⟩, h, rfl⟩

theorem Rimg_zero (b : ℕ) : Rimg b 0 = ⊤ := by
  rw [eq_top_iff]
  rintro p -
  obtain ⟨⟨E, hE⟩, rfl⟩ := coord_surjective b p
  exact mem_cimg.2 ⟨E, ⟨hE, by simp⟩, hE, rfl⟩

theorem isUnit_of_resO_ne_zero {x : Ob} (h : resO x ≠ 0) : IsUnit x := by
  obtain ⟨y, rfl⟩ := mkO_surjective x
  rw [resO_mkO] at h
  exact ((isUnit_iff y).2 h).map mkO

theorem exists_eq_uO_mul_of_resO {x : Ob} (h : resO x = 0) : ∃ y, x = uO * y := by
  obtain ⟨y, hy⟩ := (mem_uSub_one_iff (α := x)).2 h
  exact ⟨y, by rw [← hy]; simp⟩

/-- **`R_b(1)`**: `{(λα, γ) : γ ≡ α mod ū}` for `b ≥ 2`. -/
theorem mem_Rimg_one {b : ℕ} (hb : 2 ≤ b) {p : Ob × Tq b} :
    p ∈ Rimg b 1 ↔ ∃ α γ : Ob, resO γ = resO α ∧ p = ((3 - uO) * α, projT b γ) := by
  obtain ⟨a, rfl⟩ : ∃ a, b = a + 1 := ⟨b - 1, by omega⟩
  have ha : 1 ≤ a := by omega
  obtain ⟨δ, ⟨d, hd⟩, hδ⟩ := exists_delta ha
  replace hd : uO * d = δ := by simpa using hd
  have hres : resO (1 + δ) = 1 := by
    rw [← hd, map_add, map_one, map_mul, resO_uO, zero_mul, add_zero]
  rw [mem_Rimg_iff (by omega), show a + 1 - 1 = a by omega]
  constructor
  · rintro ⟨E, hE, rfl⟩
    obtain ⟨β, hβ⟩ := projT_surjective a (coordF a E).2
    have h := coordF_three_mul ha hδ hE (α := (coordF a E).1) (β := β) (by rw [hβ])
    rw [pow_one, h]
    refine ⟨_, _, ?_, rfl⟩
    rw [map_mul, hres, one_mul, map_add, map_mul, resO_uO, zero_mul, add_zero]
  · rintro ⟨α, γ, hγ, rfl⟩
    have hu := isUnit_of_resO_ne_zero (x := 1 + δ) (by rw [hres]; exact one_ne_zero)
    obtain ⟨ε, hε⟩ := hu.exists_left_inv
    have hε1 : resO ε = 1 := by
      have := congrArg resO hε; rw [map_mul, hres, mul_one, map_one] at this; exact this
    obtain ⟨β, hβ⟩ := exists_eq_uO_mul_of_resO (x := ε * γ - α) (by
      rw [map_sub, map_mul, hε1, one_mul, hγ, sub_self])
    obtain ⟨⟨E, hE⟩, hEc⟩ := coord_surjective a (α, projT a β)
    have h := coordF_three_mul ha hδ hE (α := α) (β := β) hEc
    refine ⟨E, hE, ?_⟩
    rw [pow_one, h]
    congr 2
    rw [← hβ]
    linear_combination γ * hε

theorem coordF_three_mul' {c : ℕ} {X : CurveRing} (hX : X ∈ Jc c) :
    coordF c (3 * X) = 3 • coordF c X := by
  have := (coord c).map_nsmul 3 (⟨X, hX⟩ : (Jc c).toAddSubgroup)
  change _ = 3 • coordF c X at this
  rw [← this]
  change coordF c (3 * X) = coordF c (3 • X)
  rw [nsmul_eq_mul]; norm_num

theorem uO_sub_one_mul_two_sub : (uO - 1) * (2 - uO) = 1 := by linear_combination -uO_sq

theorem resO_one_add {δ : Ob} (hδ : δ ∈ uSub 1) : resO (1 + δ) = 1 := by
  rw [map_add, map_one, (mem_uSub_one_iff).1 hδ, add_zero]

theorem exists_inv_one_add {δ : Ob} (hδ : δ ∈ uSub 1) : ∃ ε, ε * (1 + δ) = 1 :=
  (isUnit_of_resO_ne_zero (by rw [resO_one_add hδ]; exact one_ne_zero)).exists_left_inv

/-- **Two steps**: `coord_(c+2)(9 J_c) = 3 (J_(c+2)/zJ_(c+2))`, `c ≥ 1`. -/
theorem two_step {c : ℕ} (hc : 1 ≤ c) :
    (∀ E ∈ Jc c, ∃ q, coordF (c + 2) (9 * E) = 3 • q) ∧
      ∀ q, ∃ E ∈ Jc c, coordF (c + 2) (9 * E) = 3 • q := by
  obtain ⟨δ, ⟨d, hd⟩, hδ⟩ := exists_delta hc
  replace hd : uO * d = δ := by simpa using hd
  obtain ⟨δ', hδ'1, hδ'⟩ := exists_delta (a := c + 1) (by omega)
  have key : ∀ E ∈ Jc c, ∀ α β, coordF c E = (α, projT c β) →
      coordF (c + 2) (9 * E) = 3 • ((2 - uO) * α,
        projT (c + 2) ((1 + δ') * (α + (uO - 1) * d * α + (uO - 1) * (1 + δ) * β))) := by
    intro E hE α β h
    have h1 := coordF_three_mul hc hδ hE h
    have h2 := coordF_three_mul (by omega) hδ' ((mem_Jc_iff_three_mul hc E).1 hE) h1
    rw [show (9 : CurveRing) * E = 3 * (3 * E) by ring, h2, Prod.smul_mk, ← map_nsmul]
    congr 1
    · rw [nsmul_eq_mul]; push_cast; linear_combination α * uO_sq
    · congr 1
      rw [nsmul_eq_mul, ← hd]; push_cast
      linear_combination (1 + δ') * (d * α + (1 + uO * d) * β) * uO_sq
  refine ⟨fun E hE => ?_, fun q => ?_⟩
  · obtain ⟨β, hβ⟩ := projT_surjective c (coordF c E).2
    exact ⟨_, key E hE _ β (by rw [hβ])⟩
  · obtain ⟨α', γ'⟩ := q
    obtain ⟨γ, rfl⟩ := projT_surjective _ γ'
    obtain ⟨ε, hε⟩ := exists_inv_one_add (δ := δ) ⟨d, by simpa using hd⟩
    obtain ⟨ε', hε'⟩ := exists_inv_one_add hδ'1
    set α := (uO - 1) * α'
    set β := (2 - uO) * ε * (ε' * γ - α * (1 + (uO - 1) * d))
    obtain ⟨⟨E, hE⟩, hEc⟩ := coord_surjective c (α, projT c β)
    refine ⟨E, hE, ?_⟩
    rw [key E hE α β hEc]
    have e1 : (2 - uO) * α = α' := by
      simp only [α]; linear_combination α' * uO_sub_one_mul_two_sub
    set W := ε' * γ - α * (1 + (uO - 1) * d)
    have e2 : (1 + δ') * (α + (uO - 1) * d * α + (uO - 1) * (1 + δ) * β) = γ := by
      simp only [β]
      linear_combination (1 + δ') * W * (1 + δ) * ε * uO_sub_one_mul_two_sub +
        (1 + δ') * W * hε + γ * hε'
    rw [e1, e2]

theorem three_pow_mul_mem_Jc {c r : ℕ} (hc : 1 ≤ c) {X : CurveRing} (hX : X ∈ Jc c) :
    3 ^ r * X ∈ Jc (c + r) := (mem_Jc_iff_three_pow_mul hc r X).1 hX

/-- **`R_b(r + 2) = 3 R_b(r)`** below the level. -/
theorem Rimg_add_two {b r : ℕ} (hr : r + 3 ≤ b) : Rimg b (r + 2) = (Rimg b r).smulSub 3 := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 + r := ⟨b - r - 2, by omega⟩
  have hc : 1 ≤ c := by omega
  have e1 : c + 2 + r - (r + 2) = c := by omega
  have e2 : c + 2 + r - r = c + 2 := by omega
  -- the common computation: `3^(r+2) E` against `3^(r+1) X` when `9E ≡ 3X`
  have trans : ∀ E ∈ Jc c, ∀ X ∈ Jc (c + 2), coordF (c + 2) (9 * E) = coordF (c + 2) (3 * X) →
      coordF (c + 2 + r) (3 ^ (r + 2) * E) = 3 • coordF (c + 2 + r) (3 ^ r * X) := by
    intro E hE X hX h
    have h9 : 9 * E ∈ Jc (c + 2) := by
      have := three_pow_mul_mem_Jc (r := 2) hc hE; norm_num at this; exact this
    obtain ⟨w, hw, hwe⟩ := (coordF_eq_iff h9 (Ideal.mul_mem_left _ _ hX)).1 h
    have hXr := three_pow_mul_mem_Jc (r := r) (by omega) hX
    have hwr := three_pow_mul_mem_Jc (r := r) (by omega) hw
    have e : 3 ^ (r + 2) * E = 3 * (3 ^ r * X) + z * (3 ^ r * w) := by
      linear_combination 3 ^ r * hwe
    rw [e, coordF_add (Ideal.mul_mem_left _ _ hXr) (Ideal.mul_mem_left _ _ hwr),
      coordF_z_mul hwr, add_zero, coordF_three_mul' hXr]
  ext p
  rw [mem_Rimg_iff (by omega), AddSubgroup.mem_smulSub, e1]
  constructor
  · rintro ⟨E, hE, rfl⟩
    obtain ⟨q, hq⟩ := (two_step hc).1 E hE
    obtain ⟨⟨X, hX⟩, hXq⟩ := coord_surjective (c + 2) q
    have hX' : X ∈ Jc (c + 2) := hX
    refine ⟨_, (mem_Rimg_iff (by omega)).2 ⟨X, by rw [e2]; exact hX', rfl⟩, ?_⟩
    refine (trans E hE X hX' ?_).symm
    rw [hq, coordF_three_mul' hX']; exact congrArg _ hXq.symm
  · rintro ⟨_, hp, rfl⟩
    obtain ⟨X, hX, rfl⟩ := (mem_Rimg_iff (by omega)).1 hp
    rw [e2] at hX
    obtain ⟨E, hE, hEq⟩ := (two_step hc).2 (coordF (c + 2) X)
    exact ⟨E, hE, trans E hE X hX (by rw [hEq, coordF_three_mul' hX])⟩

theorem Rimg_even {b m : ℕ} (hm : 2 * m + 1 ≤ b) : Rimg b (2 * m) = (⊤ : AddSubgroup _).smulSub (3 ^ m) := by
  induction m with
  | zero =>
    rw [Rimg_zero]; ext x; simp [AddSubgroup.mem_smulSub]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, Rimg_add_two (by omega), ih (by omega),
      AddSubgroup.smulSub_smulSub, pow_succ', mul_comm 3 (3 ^ m)]

theorem Rimg_odd {b m : ℕ} (hm : 2 * m + 2 ≤ b) : Rimg b (2 * m + 1) = (Rimg b 1).smulSub (3 ^ m) := by
  induction m with
  | zero => ext x; simp [AddSubgroup.mem_smulSub]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, Rimg_add_two (by omega), ih (by omega),
      AddSubgroup.smulSub_smulSub, pow_succ, mul_comm 3 (3 ^ m)]

/-! ### The images under `Ψ` below the level -/

theorem lam_eq : 3 - uO = uO * (2 - uO) := by linear_combination uO_sq

theorem vO_eq : vO = 2 * (3 - uO) := by show mkO v = _; rw [mkO_v]; ring

theorem tco_lam (s t : ℤ_[3]) : tco ((3 - uO) * (cO s + cO t * uO)) = -s := by
  refine tco_eq (s := 3 * s + 3 * t) ?_
  simp only [map_add, map_mul, map_neg, map_ofNat]
  linear_combination (-(cO t)) * uO_sq

theorem resO_coords (s t : ℤ_[3]) : resO (cO s + cO t * uO) = red s := by
  rw [map_add, map_mul, resO_cO, resO_cO, resO_uO, mul_zero, add_zero]

theorem map_psi1_top (b : ℕ) : (⊤ : AddSubgroup (Ob × Tq b)).map (psi1 b) = tsub b 0 := by
  rw [tsub_zero, AddSubgroup.map_top_of_surjective _ (psi1_surjective b)]

theorem map_psi1_Rimg_one {b : ℕ} (hb : 2 ≤ b) : (Rimg b 1).map (psi1 b) = tsub b 1 := by
  ext y
  simp only [AddSubgroup.mem_map, mem_Rimg_one hb, tsub]
  constructor
  · rintro ⟨_, ⟨α, γ, hγ, rfl⟩, rfl⟩
    obtain ⟨s, t, rfl⟩ := exists_coords α
    refine ⟨γ - cO s, (mem_uSub_one_iff).2 ?_, ?_⟩
    · rw [map_sub, hγ, resO_coords, resO_cO, sub_self]
    · rw [psi1_apply, tco_lam, map_neg, map_sub, sub_eq_add_neg, map_neg]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨_, ⟨0, x, ?_, rfl⟩, ?_⟩
    · rw [(mem_uSub_one_iff).1 hx, map_zero]
    · rw [psi1_apply, mul_zero, map_zero, map_zero, map_zero, add_zero]

theorem Rimg_one_le_range_sigV {b : ℕ} (hb : 2 ≤ b) : Rimg b 1 ≤ (sigV b).range := by
  intro p hp
  obtain ⟨α, γ, -, rfl⟩ := (mem_Rimg_one hb).1 hp
  rw [range_sigV]
  exact ⟨⟨(2 - uO) * α, by rw [lam_eq]; simp; ring⟩, trivial⟩

theorem comap_sigV_smulSub {b : ℕ} (m : ℕ) {X : AddSubgroup (Ob × Tq b)} (hX : X ≤ (sigV b).range) :
    (X.smulSub m).comap (sigV b) = (X.comap (sigV b)).smulSub m := by
  ext p
  simp only [AddSubgroup.mem_comap, AddSubgroup.mem_smulSub]
  constructor
  · rintro ⟨x, hx, hxp⟩
    obtain ⟨y, rfl⟩ := hX hx
    refine ⟨y, hx, sigV_injective b ?_⟩
    rw [map_nsmul, hxp]
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hy, (map_nsmul _ _ _).symm⟩

theorem map_psiV_Rimg_one {b : ℕ} (hb : 2 ≤ b) :
    ((Rimg b 1).comap (sigV b)).map (psiV b) = tsub b 0 := by
  rw [tsub_zero, eq_top_iff]
  rintro y -
  obtain ⟨γ, rfl⟩ := projT_surjective b y
  obtain ⟨l, hl⟩ := ZMod.ringHom_surjective red (resO γ)
  refine ⟨(cO (2 * l), projT b γ), ?_, ?_⟩
  · show sigV b _ ∈ Rimg b 1
    rw [mem_Rimg_one hb]
    refine ⟨2 * cO (2 * l), γ, ?_, ?_⟩
    · rw [map_mul, map_ofNat, resO_cO, map_mul, map_ofNat, hl, ← mul_assoc,
        show (2 : ZMod 3) * 2 = 1 by decide, one_mul]
    · simp only [sigV, AddMonoidHom.coe_prodMap, Prod.map, AddMonoidHom.coe_mulLeft,
        AddMonoidHom.id_apply, Prod.mk.injEq, and_true]
      rw [vO_eq]; ring
  · rw [psiV_apply, tco_cO, map_zero, mul_zero, map_zero, add_zero]

theorem three_eq_uO_mul : (3 : Ob) = uO * (uO * (2 - uO)) := by linear_combination (uO + 1) * uO_sq

theorem smulSub_three_top_le (b : ℕ) :
    (⊤ : AddSubgroup (Ob × Tq b)).smulSub 3 ≤ (sigV b).range := by
  rintro _ ⟨⟨x, y⟩, -, rfl⟩
  rw [range_sigV]
  refine ⟨⟨uO * (2 - uO) * x, ?_⟩, trivial⟩
  show uO ^ 1 * (uO * (2 - uO) * x) = (3 • (x, y)).1
  rw [Prod.smul_fst, nsmul_eq_mul]; push_cast
  linear_combination (-(x * (uO + 1))) * uO_sq

theorem map_psiV_smulSub_three (b : ℕ) :
    (((⊤ : AddSubgroup (Ob × Tq b)).smulSub 3).comap (sigV b)).map (psiV b) = tsub b 1 := by
  ext y
  simp only [AddSubgroup.mem_map, AddSubgroup.mem_comap, AddSubgroup.mem_smulSub,
    AddSubgroup.mem_top, true_and, tsub]
  constructor
  · rintro ⟨⟨α, β⟩, ⟨⟨x, w⟩, hxw⟩, rfl⟩
    have h2 : 3 • w = β := congrArg Prod.snd hxw
    obtain ⟨w', rfl⟩ := projT_surjective b w
    refine ⟨3 * w' + vO * cO (tco α), (mem_uSub_one_iff).2 ?_, ?_⟩
    · rw [map_add, map_mul, map_mul, vO_eq, map_mul, map_sub, resO_uO]
      simp only [map_ofNat]
      rw [show (3 : ZMod 3) = 0 by decide]; ring
    · rw [psiV_apply, ← h2, ← map_nsmul, map_add, nsmul_eq_mul]; push_cast; rfl
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y₀, rfl⟩ : ∃ y₀, uO * y₀ = x := by
      obtain ⟨y₀, h⟩ := hx; exact ⟨y₀, by simpa using h⟩
    obtain ⟨s, t, rfl⟩ := exists_coords y₀
    set e := uO * cO s + (uO - 1) * cO t - 2 * cO s
    refine ⟨(cO s * uO, 3 • projT b e), ⟨(2 * cO s, projT b e), ?_⟩, ?_⟩
    · simp only [sigV, AddMonoidHom.coe_prodMap, Prod.map, AddMonoidHom.coe_mulLeft,
        AddMonoidHom.id_apply, Prod.smul_mk, Prod.mk.injEq, and_true, nsmul_eq_mul]
      rw [vO_eq]; push_cast; linear_combination (2 * cO s) * uO_sq
    · rw [psiV_apply, tco_cO_mul_uO, ← map_nsmul, ← map_add, nsmul_eq_mul, vO_eq]
      congr 1
      simp only [e]; push_cast
      linear_combination (-cO t) * uO_sq

/-- **Below the level the notes and the triads have the same count**: for `b ≥ 2`, `r < b`,
`[S : Λ + R_b(r)] = [S : vΛ + R_b(r)]`. -/
theorem index_lam_eq_of_lt {b r : ℕ} (hb : 2 ≤ b) (hr : r < b) :
    ((lamHom 1 b).range ⊔ Rimg b r).index = ((lamHom vO b).range ⊔ Rimg b r).index := by
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp [Rimg_zero]
  have hle : Rimg b r ≤ (sigV b).range := by
    refine le_trans ?_ (Rimg_one_le_range_sigV hb)
    intro p hp
    obtain ⟨E, ⟨hJ, h3⟩, hE, rfl⟩ := mem_cimg.1 hp
    refine mem_cimg.2 ⟨E, ⟨hJ, ?_⟩, hE, rfl⟩
    exact (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow 3 hr0)) (by simpa using h3)
  rw [index_lam_one_sup, index_lam_v_sup b _ hle]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' r
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hR : Rimg b (2 * (m' + 1)) = ((⊤ : AddSubgroup (Ob × Tq b)).smulSub 3).smulSub (3 ^ m') := by
      rw [Rimg_even (by omega), AddSubgroup.smulSub_smulSub, pow_succ]
    have hA : (Rimg b (2 * (m' + 1))).map (psi1 b) = tsub b (2 * (m' + 1)) := by
      rw [Rimg_even (by omega), AddSubgroup.map_smulSub, map_psi1_top, smulSub_tsub, zero_add]
    have hB : ((Rimg b (2 * (m' + 1))).comap (sigV b)).map (psiV b) = tsub b (1 + 2 * m') := by
      rw [hR, comap_sigV_smulSub _ (smulSub_three_top_le b), AddSubgroup.map_smulSub,
        map_psiV_smulSub_three, smulSub_tsub]
    rw [hA, hB, index_tsub, index_tsub, min_eq_left (by omega), min_eq_left (by omega),
      show 2 * (m' + 1) = 1 + 2 * m' + 1 by ring, pow_succ]
    ring
  · have hA : (Rimg b (2 * m + 1)).map (psi1 b) = tsub b (1 + 2 * m) := by
      rw [Rimg_odd (by omega), AddSubgroup.map_smulSub, map_psi1_Rimg_one hb, smulSub_tsub]
    have hB : ((Rimg b (2 * m + 1)).comap (sigV b)).map (psiV b) = tsub b (0 + 2 * m) := by
      rw [Rimg_odd (by omega), comap_sigV_smulSub _ (Rimg_one_le_range_sigV hb),
        AddSubgroup.map_smulSub, map_psiV_Rimg_one hb, smulSub_tsub]
    rw [hA, hB, index_tsub, index_tsub, min_eq_left (by omega), min_eq_left (by omega),
      show 1 + 2 * m = 0 + 2 * m + 1 by ring, pow_succ]
    ring

/-! ### The `ū`-coordinate on `ūⁿO` -/

theorem red_tco_uO_mul (w : Ob) : red (tco (uO * w)) = resO w := by
  obtain ⟨s, t, rfl⟩ := exists_coords w
  have : tco (uO * (cO s + cO t * uO)) = s + 3 * t := by
    refine tco_eq (s := -3 * t) ?_
    simp only [map_add, map_mul, map_neg, map_ofNat]
    linear_combination (cO t) * uO_sq
  rw [this, resO_coords, map_add, map_mul, map_ofNat, show (3 : ZMod 3) = 0 by decide, zero_mul,
    add_zero]

theorem uO_pow_two_mul (k : ℕ) : uO ^ (2 * k) = 3 ^ k * (uO - 1) ^ k := by
  rw [pow_mul, uO_sq_eq, mul_pow]

theorem tco_three_pow_mul (k : ℕ) (x : Ob) : tco (3 ^ k * x) = 3 ^ k * tco x := by
  have := map_nsmul tco (3 ^ k) x
  simpa [nsmul_eq_mul] using this

theorem cO_tco_mem_even (k : ℕ) {x : Ob} (hx : x ∈ uSub (2 * k)) : cO (tco x) ∈ uSub (2 * k) := by
  obtain ⟨y, rfl⟩ := hx
  change cO (tco (uO ^ (2 * k) * y)) ∈ uSub (2 * k)
  rw [uO_pow_two_mul, mul_assoc, tco_three_pow_mul, map_mul, map_pow, map_ofNat, ← zero_add (2 * k),
    ← smulSub_uSub]
  refine AddSubgroup.mem_smulSub.2 ⟨cO (tco ((uO - 1) ^ k * y)), by rw [uSub_zero]; trivial, ?_⟩
  rw [nsmul_eq_mul]; push_cast; rfl

/-- At an odd power: `t(ū^(2k+1) y) ≡ ū^(2k) y` modulo `ū^(2k+1)`. -/
theorem cO_tco_sub_mem_odd (k : ℕ) (y : Ob) :
    cO (tco (uO ^ (2 * k + 1) * y)) - uO ^ (2 * k) * y ∈ uSub (2 * k + 1) := by
  set w := (uO - 1) ^ k * y
  have e : uO ^ (2 * k + 1) * y = 3 ^ k * (uO * w) := by
    simp only [w]; rw [pow_succ, uO_pow_two_mul]; ring
  have h1 : cO (tco (uO * w)) - w ∈ uSub 1 := by
    rw [mem_uSub_one_iff, map_sub, resO_cO, red_tco_uO_mul, sub_self]
  obtain ⟨z₁, hz₁⟩ := h1
  have h2 : uO ^ (2 * k) * y = 3 ^ k * w := by simp only [w]; rw [uO_pow_two_mul]; ring
  rw [e, tco_three_pow_mul, map_mul, map_pow, map_ofNat, h2, ← mul_sub, show 2 * k + 1 = 1 + 2 * k by ring,
    ← smulSub_uSub]
  replace hz₁ : uO ^ 1 * z₁ = cO (tco (uO * w)) - w := hz₁
  refine AddSubgroup.mem_smulSub.2 ⟨uO ^ 1 * z₁, ⟨z₁, rfl⟩, ?_⟩
  rw [nsmul_eq_mul, hz₁]; push_cast; rfl

/-! ### The coordinates of `3^b` -/

theorem coordF_three_level_one_fst (h3 : (3 : CurveRing) ∈ Jc 1) :
    (coordF 1 3).1 = uO * (2 - uO) ^ 2 := by
  have h := mkO_eq_mul_coord (c := 1) ⟨3, h3⟩
  change mkO 3 = mkO (xA 1) * (coordF 1 3).1 at h
  rw [mkO_xA, map_ofNat, three_eq_uO_mul, pow_one] at h
  have h' : uO * ((uO - 1) * (coordF 1 3).1 - uO * (2 - uO)) = 0 := by linear_combination -h
  have h'' := (mul_eq_zero.1 h').resolve_left uO_ne_zero
  linear_combination (2 - uO) * h'' - (coordF 1 3).1 * uO_sub_one_mul_two_sub

theorem three_pow_mem_Jc (h3 : (3 : CurveRing) ∈ Jc 1) (b : ℕ) : (3 : CurveRing) ^ (b + 1) ∈ Jc (b + 1) := by
  have := three_pow_mul_mem_Jc (r := b) le_rfl h3
  rw [← pow_succ, add_comm 1 b] at this; exact this

/-- **`3^b` at odd `b`**: `(ū^b a, ū^(b−1) B)` with `a ≡ 1` and `B ≡ B₁` modulo `ū`, where
`B₁` is the second coordinate of `3` at level 1. -/
theorem coordF_three_pow_odd (h3 : (3 : CurveRing) ∈ Jc 1) {B₁ : Ob}
    (hB₁ : (coordF 1 3).2 = projT 1 B₁) (k : ℕ) :
    ∃ a B, coordF (2 * k + 1) (3 ^ (2 * k + 1)) =
        (uO ^ (2 * k + 1) * a, projT (2 * k + 1) (uO ^ (2 * k) * B)) ∧
      resO a = 1 ∧ resO B = resO B₁ := by
  induction k with
  | zero =>
    refine ⟨(2 - uO) ^ 2, B₁, ?_, ?_, rfl⟩
    · simp only [mul_zero, zero_add, pow_one, pow_zero, one_mul]
      exact Prod.ext (coordF_three_level_one_fst h3) hB₁
    · simp only [map_pow, map_sub, map_ofNat, resO_uO, sub_zero]; decide
  | succ k ih =>
    obtain ⟨a, B, h, ha, hB⟩ := ih
    set b := 2 * k + 1
    have hb : 1 ≤ b := by omega
    have hE : (3 : CurveRing) ^ b ∈ Jc b := by
      have := three_pow_mem_Jc h3 (2 * k); exact this
    obtain ⟨δ, hδ1, hδ⟩ := exists_delta hb
    obtain ⟨δ', hδ'1, hδ'⟩ := exists_delta (a := b + 1) (by omega)
    have h1 := coordF_three_mul hb hδ hE h
    have h2 := coordF_three_mul (by omega) hδ' ((mem_Jc_iff_three_mul hb _).1 hE) h1
    refine ⟨(2 - uO) ^ 2 * a, (1 + δ') * ((2 - uO) * a + (1 + δ) * (a + B)), ?_, ?_, ?_⟩
    · rw [show 2 * (k + 1) + 1 = b + 1 + 1 by omega, show 2 * (k + 1) = b + 1 by omega,
        show (3 : CurveRing) ^ (b + 1 + 1) = 3 * (3 * 3 ^ b) by ring, h2, lam_eq]
      have hub : uO ^ b = uO * uO ^ (2 * k) := by simp only [b]; ring
      refine Prod.ext ?_ ?_
      · show uO * (2 - uO) * (uO * (2 - uO) * (uO ^ b * a)) = uO ^ (b + 1 + 1) * ((2 - uO) ^ 2 * a)
        ring
      · show projT _ _ = projT _ _
        congr 1
        rw [hub]; ring
    · rw [map_mul, map_pow, ha, map_sub, map_ofNat, resO_uO, sub_zero]; decide
    · rw [map_mul, resO_one_add hδ'1, one_mul, map_add, map_mul, map_mul, resO_one_add hδ1,
        one_mul, map_add, ha, hB, map_sub, map_ofNat, resO_uO, sub_zero]
      ring_nf
      rw [show (3 : ZMod 3) = 0 by decide]; ring

/-! ### Above the level -/

/-- `c O` in `O/ū^b`. -/
noncomputable def lineT (b : ℕ) (c : Ob) : AddSubgroup (Tq b) :=
  (AddMonoidHom.mulLeft c).range.map (projT b)

theorem mem_lineT {b : ℕ} {c : Ob} {y : Tq b} : y ∈ lineT b c ↔ ∃ o, projT b (c * o) = y := by
  simp [lineT]

theorem lineT_mul_unit (b : ℕ) (c : Ob) {e : Ob} (he : IsUnit e) : lineT b (c * e) = lineT b c := by
  obtain ⟨e', he'⟩ := he.exists_left_inv
  ext y
  rw [mem_lineT, mem_lineT]
  constructor
  · rintro ⟨o, rfl⟩; exact ⟨e * o, by ring_nf⟩
  · rintro ⟨o, rfl⟩; exact ⟨e' * o, by rw [show c * e * (e' * o) = c * (e' * e) * o by ring, he', mul_one]⟩

theorem lineT_three_pow (b m n : ℕ) : lineT b (3 ^ m * uO ^ n) = tsub b (n + 2 * m) := by
  obtain ⟨κ, hκ, h3⟩ := exists_three_eq
  rw [h3, mul_pow, ← pow_mul, mul_comm (uO ^ (2 * m)), mul_assoc, ← pow_add, mul_comm,
    lineT_mul_unit _ _ (hκ.pow m), add_comm]
  rfl

theorem uSub_mul_mem {n : ℕ} {x : Ob} (hx : x ∈ uSub n) (y : Ob) : y * x ∈ uSub n := by
  obtain ⟨z, rfl⟩ := hx; exact ⟨y * z, by simp; ring⟩

theorem uO_pow_mul_mem (n : ℕ) (y : Ob) : uO ^ n * y ∈ uSub n := ⟨y, rfl⟩

theorem three_pow_mul_mem_uSub {n m : ℕ} {x : Ob} (hx : x ∈ uSub n) : 3 ^ m * x ∈ uSub (n + 2 * m) := by
  rw [← smulSub_uSub]; exact AddSubgroup.mem_smulSub.2 ⟨x, hx, by simp [nsmul_eq_mul]⟩

theorem projT_of_mem {b n : ℕ} (h : b ≤ n) {x : Ob} (hx : x ∈ uSub n) : projT b x = 0 :=
  projT_eq_zero_iff.2 (uSub_le h hx)

section Top

variable {k : ℕ} {a B : Ob}
  (hw : coordF (2 * k + 1) (3 ^ (2 * k + 1)) = (uO ^ (2 * k + 1) * a, projT (2 * k + 1) (uO ^ (2 * k) * B)))
include hw

theorem mem_Rimg_top (h3 : (3 : CurveRing) ∈ Jc 1) (m : ℕ) {p : Ob × Tq (2 * k + 1)} :
    p ∈ Rimg (2 * k + 1) (2 * k + 1 + m) ↔ ∃ o : Ob,
      p = (o * 3 ^ m * (uO ^ (2 * k + 1) * a), projT (2 * k + 1) (o * 3 ^ m * (uO ^ (2 * k) * B))) := by
  have hE := three_pow_mem_Jc h3 (2 * k)
  rw [mem_cimg]
  constructor
  · rintro ⟨x, ⟨-, h3x⟩, hxJ, rfl⟩
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 h3x
    refine ⟨mkO y, ?_⟩
    rw [show y * 3 ^ (2 * k + 1 + m) = (y * 3 ^ m) * 3 ^ (2 * k + 1) by ring, coordF_mul _ hE, hw]
    simp only [map_mul, map_pow, map_ofNat, mulT_projT]
  · rintro ⟨o, rfl⟩
    obtain ⟨y, rfl⟩ := mkO_surjective o
    have hx : y * 3 ^ (2 * k + 1 + m) ∈ Jc (2 * k + 1) := by
      rw [show y * 3 ^ (2 * k + 1 + m) = (y * 3 ^ m) * 3 ^ (2 * k + 1) by ring]
      exact Ideal.mul_mem_left _ _ hE
    refine ⟨_, ⟨hx, Ideal.mem_span_singleton'.2 ⟨y, rfl⟩⟩, hx, ?_⟩
    rw [show y * 3 ^ (2 * k + 1 + m) = (y * 3 ^ m) * 3 ^ (2 * k + 1) by ring, coordF_mul _ hE, hw]
    simp only [map_mul, map_pow, map_ofNat, mulT_projT]

theorem Rimg_top_le (h3 : (3 : CurveRing) ∈ Jc 1) (m : ℕ) :
    Rimg (2 * k + 1) (2 * k + 1 + m) ≤ (sigV (2 * k + 1)).range := by
  intro p hp
  obtain ⟨o, rfl⟩ := (mem_Rimg_top hw h3 m).1 hp
  rw [range_sigV]
  exact ⟨uSub_le (by omega) (uSub_mul_mem (uO_pow_mul_mem _ a) _), trivial⟩

theorem map_psi1_Rimg_top (h3 : (3 : CurveRing) ∈ Jc 1) (m : ℕ) :
    (Rimg (2 * k + 1) (2 * k + 1 + m)).map (psi1 _) = lineT (2 * k + 1) (3 ^ m * uO ^ (2 * k) * (B + a)) := by
  -- `ψ(o w) = ū^(2k) 3^m o (B + a)` modulo `ū^(2k+1)`
  have key : ∀ o : Ob, psi1 _ (o * 3 ^ m * (uO ^ (2 * k + 1) * a),
      projT (2 * k + 1) (o * 3 ^ m * (uO ^ (2 * k) * B))) =
      projT (2 * k + 1) (3 ^ m * uO ^ (2 * k) * (B + a) * o) := by
    intro o
    obtain ⟨z₁, hz₁⟩ := cO_tco_sub_mem_odd k (o * a)
    replace hz₁ : uO ^ (2 * k + 1) * z₁ = _ := hz₁
    rw [psi1_apply, ← map_add, ← sub_eq_zero, ← map_sub]
    refine projT_of_mem le_rfl ?_
    have e : o * 3 ^ m * (uO ^ (2 * k + 1) * a) = 3 ^ m * (uO ^ (2 * k + 1) * (o * a)) := by ring
    rw [e, tco_three_pow_mul, map_mul, map_pow, map_ofNat]
    have : o * 3 ^ m * (uO ^ (2 * k) * B) + 3 ^ m * cO (tco (uO ^ (2 * k + 1) * (o * a))) -
        3 ^ m * uO ^ (2 * k) * (B + a) * o = 3 ^ m * (uO ^ (2 * k + 1) * z₁) := by
      rw [hz₁]; ring
    rw [this]
    exact uSub_mul_mem (uO_pow_mul_mem _ _) _
  ext y
  simp only [AddSubgroup.mem_map, mem_lineT]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨o, rfl⟩ := (mem_Rimg_top hw h3 m).1 hp
    exact ⟨o, (key o).symm⟩
  · rintro ⟨o, rfl⟩
    exact ⟨_, (mem_Rimg_top hw h3 m).2 ⟨o, rfl⟩, key o⟩

theorem map_psiV_Rimg_top (h3 : (3 : CurveRing) ∈ Jc 1) (m : ℕ) :
    ((Rimg (2 * k + 1) (2 * k + 1 + m)).comap (sigV _)).map (psiV _) =
      lineT (2 * k + 1) (3 ^ m * uO ^ (2 * k) * B) := by
  obtain ⟨θ, hθ, hvθ⟩ := exists_vO_eq
  obtain ⟨θ', hθ'⟩ := hθ.exists_left_inv
  -- the preimage of `o w` under `σ_v` is `(θ⁻¹ o 3^m ū^(2k) a, o 3^m ū^(2k) B)`
  have key : ∀ (o α : Ob), vO * α = o * 3 ^ m * (uO ^ (2 * k + 1) * a) →
      psiV _ (α, projT (2 * k + 1) (o * 3 ^ m * (uO ^ (2 * k) * B))) =
        projT (2 * k + 1) (3 ^ m * uO ^ (2 * k) * B * o) := by
    intro o α hα
    have hα' : α = uO ^ (2 * k) * (θ' * o * 3 ^ m * a) := by
      have h1 : uO * (θ * α) = uO * (uO ^ (2 * k) * (o * 3 ^ m * a)) := by
        rw [← mul_assoc, ← hvθ, hα]; ring
      have h2 := mul_left_cancel₀ uO_ne_zero h1
      calc α = θ' * (θ * α) := by rw [← mul_assoc, hθ', one_mul]
        _ = _ := by rw [h2]; ring
    rw [psiV_apply, ← map_add, ← sub_eq_zero, ← map_sub]
    refine projT_of_mem le_rfl ?_
    have hm := cO_tco_mem_even k (x := α) (by rw [hα']; exact uO_pow_mul_mem _ _)
    obtain ⟨z₁, hz₁⟩ := hm
    replace hz₁ : uO ^ (2 * k) * z₁ = cO (tco α) := hz₁
    have : o * 3 ^ m * (uO ^ (2 * k) * B) + vO * cO (tco α) - 3 ^ m * uO ^ (2 * k) * B * o =
        uO ^ (2 * k + 1) * (θ * z₁) := by
      rw [← hz₁, hvθ]; ring
    rw [this]; exact uO_pow_mul_mem _ _
  ext y
  simp only [AddSubgroup.mem_map, AddSubgroup.mem_comap, mem_lineT]
  constructor
  · rintro ⟨⟨α, β⟩, hp, rfl⟩
    obtain ⟨o, ho⟩ := (mem_Rimg_top hw h3 m).1 hp
    simp only [sigV, AddMonoidHom.coe_prodMap, Prod.map, AddMonoidHom.coe_mulLeft,
      AddMonoidHom.id_apply, Prod.mk.injEq] at ho
    obtain ⟨h1, rfl⟩ := ho
    exact ⟨o, (key o α h1).symm⟩
  · rintro ⟨o, rfl⟩
    set α := θ' * (uO ^ (2 * k) * (o * 3 ^ m * a))
    have hα : vO * α = o * 3 ^ m * (uO ^ (2 * k + 1) * a) := by
      simp only [α]; rw [hvθ]
      linear_combination uO * uO ^ (2 * k) * o * 3 ^ m * a * hθ'
    refine ⟨(α, projT (2 * k + 1) (o * 3 ^ m * (uO ^ (2 * k) * B))), ?_, key o α hα⟩
    refine (mem_Rimg_top hw h3 m).2 ⟨o, ?_⟩
    simp only [sigV, AddMonoidHom.coe_prodMap, Prod.map, AddMonoidHom.coe_mulLeft,
      AddMonoidHom.id_apply, hα]

end Top

/-! ### The base, at the level `πO` -/

theorem index_Jc_one_sup_three : ((Jc 1).toAddSubgroup ⊔ Ts 1).index = 9 := by
  obtain ⟨p, q, -, -, hU, hV, hp, hq, -, -⟩ := branch_xp_level 1
  obtain ⟨hU₁, hV₁⟩ := dvd_branch_xp_two_neg_one 1
  have h1 : branchOrder 1 = 2 := by decide
  have h2 : branchOrder (1 + 1) = 3 := by decide
  rw [h1] at hU hV
  rw [h2] at hU₁ hV₁
  have := index_span_pair_sup_three (d := 2) le_rfl hp hq hU hV hU₁ hV₁
  rw [Submodule.sup_toAddSubgroup] at this
  have e : Ts 1 = (Ideal.span {(3 : CurveRing)}).toAddSubgroup := by
    show (Ideal.span {(3 : CurveRing) ^ 1}).toAddSubgroup = _; rw [pow_one]
  rw [e]; exact this.trans (by norm_num)

theorem index_nsmul_quot_eq_card {n₀ : CurveRing} (hn₀ : n₀ = 1 ∨ n₀ = v) (b j : ℕ) :
    (nsmulSubgroup (Quot n₀ (level b)) (3 ^ j)).index =
      Nat.card (AddSubgroup.torsionBy (Quot n₀ (level b)) ((3 ^ j : ℕ) : ℤ)) * 3 ^ j :=
  (card_torsionBy_quot_mul_eq_index hn₀ (three_pow_smul_mem_level b)
    (index_nsmul_quot_level_ne_zero hn₀ b) j).symm

theorem index_bot_Tq_one : (⊥ : AddSubgroup (Tq 1)).index = 3 := by
  rw [← tsub_eq_bot le_rfl, index_tsub]; rfl

theorem three_mem_uSub_one : (3 : Ob) ∈ uSub 1 := ⟨uO * (2 - uO), by
  rw [three_eq_uO_mul]; simp⟩

theorem three_mul_mem (x : Ob) : 3 * x ∈ uSub 1 := by
  rw [mul_comm]; exact uSub_mul_mem three_mem_uSub_one x

theorem three_smul_mem_lam (p : Ob × Tq 1) : 3 • p ∈ (lamHom 1 1).range := by
  obtain ⟨α, β⟩ := p
  obtain ⟨s, t, rfl⟩ := exists_coords α
  obtain ⟨β, rfl⟩ := projT_surjective 1 β
  refine ⟨(3 * t, 3 * s), ?_⟩
  simp only [lamHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_mul, Prod.smul_mk, nsmul_eq_mul,
    ← map_nsmul, map_mul, map_ofNat]
  refine Prod.ext ?_ ?_
  · show _ = ((3 : ℕ) : Ob) * _; push_cast; ring
  · dsimp only
    rw [projT_of_mem le_rfl (three_mul_mem _), Nat.cast_ofNat, projT_of_mem le_rfl (three_mul_mem _),
      neg_zero]

/-- Artin–Rees for `J₁` and `3`: far enough, `J₁ ∩ 3^r 𝔹 ⊂ 3 J₁`. -/
theorem exists_Rimg_one_le : ∃ r, 2 ≤ r ∧ Rimg 1 r ≤ (lamHom 1 1).range := by
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul (Ideal.span {(3 : CurveRing)}) (Jc 1)
  refine ⟨k + 2, by omega, ?_⟩
  intro p hp
  obtain ⟨E, ⟨hJ, h3⟩, -, rfl⟩ := mem_cimg.1 hp
  have hE : E ∈ Ideal.span {(3 : CurveRing)} ^ (k + 2) • ⊤ ⊓ Jc 1 := by
    refine ⟨?_, hJ⟩
    rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]; exact h3
  set I := Ideal.span {(3 : CurveRing)}
  rw [hk _ (by omega), show k + 2 - k = 1 + 1 by omega, pow_succ, pow_one, Submodule.mul_smul] at hE
  have hle : I • (I ^ k • ⊤ ⊓ Jc 1) ≤ Jc 1 := Submodule.smul_le_right.trans inf_le_right
  have hE' := smul_mono_right I hle hE
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hE'
  obtain ⟨E', hE', rfl⟩ := hE'
  rw [smul_eq_mul, coordF_three_mul' hE']
  exact three_smul_mem_lam _

/-- **`3 ∈ J₁`**, from the notes' count at the level `πO`. -/
theorem three_mem_Jc_one : (3 : CurveRing) ∈ Jc 1 := by
  obtain ⟨r, hr, hR⟩ := exists_Rimg_one_le
  have h := index_nsmul_quot_eq (Or.inl rfl) 1 r
  rw [index_nsmul_quot_eq_card (Or.inl rfl), card_torsionBy_quot_one_level_one, cimg_Lpre,
    map_one, sup_eq_left.2 hR, ← sup_bot_eq (lamHom 1 1).range, index_lam_one_sup,
    AddSubgroup.map_bot, index_bot_Tq_one] at h
  have hc : typeCount 3 {2, 1} r = 27 := by
    simp [typeCount, min_eq_left (show 2 ≤ r by omega), min_eq_left (show 1 ≤ r by omega)]
  rw [hc] at h
  have h9 : ((Jc 1).toAddSubgroup ⊔ Ts r).index = 9 := by
    have : 0 < 3 ^ r := by positivity
    nlinarith
  have hle : (Jc 1).toAddSubgroup ⊔ Ts r ≤ (Jc 1).toAddSubgroup ⊔ Ts 1 := by
    refine sup_le_sup_left ?_ _
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    exact Ideal.mem_span_singleton'.2 ⟨y * 3 ^ (r - 1), by
      rw [pow_one, mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]⟩
  have hrel := AddSubgroup.relIndex_mul_index hle
  rw [h9, index_Jc_one_sup_three] at hrel
  have h1 : ((Jc 1).toAddSubgroup ⊔ Ts r).relIndex ((Jc 1).toAddSubgroup ⊔ Ts 1) = 1 := by omega
  have hge := AddSubgroup.relIndex_eq_one.1 h1
  have h3 : (3 : CurveRing) ∈ (Jc 1).toAddSubgroup ⊔ Ts r :=
    hge (AddSubgroup.mem_sup_right (Ideal.mem_span_singleton'.2 ⟨1, by simp⟩))
  rw [← Submodule.sup_toAddSubgroup] at h3
  obtain ⟨j, hj, w, hw, hjw⟩ := Submodule.mem_sup.1 h3
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hw
  have hu : IsUnit (1 - 3 ^ (r - 1) * y) := by
    refine IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ ?_
    rw [← IsLocalRing.mem_maximalIdeal]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ three_mem_maximalIdeal _ (by omega))
  have e : 3 * (1 - 3 ^ (r - 1) * y) = j := by
    have : (3 : CurveRing) ^ r = 3 * 3 ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    linear_combination -hjw + y * this
  obtain ⟨u, hu⟩ := hu
  have : (3 : CurveRing) = j * ↑u⁻¹ := by rw [← e, ← hu, mul_assoc, Units.mul_inv, mul_one]
  rw [this]; exact Ideal.mul_mem_right _ _ hj

theorem lineT_eq_bot_of_resO {c : Ob} (h : resO c = 0) : lineT 1 c = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨o, rfl⟩ := mem_lineT.1 hy
  rw [AddSubgroup.mem_bot]
  refine projT_of_mem le_rfl ((mem_uSub_one_iff).2 ?_)
  rw [map_mul, h, zero_mul]

theorem resO_two_sub_sq : resO ((2 - uO) ^ 2) = 1 := by
  rw [map_pow, map_sub, map_ofNat, resO_uO, sub_zero]; decide

/-- **The base's two conditions**, from the counts at the level `πO`: the second coordinate `B₁`
of `3 ∈ J₁` has `B₁` and `B₁ + 1` prime to `ū` (the triads and the notes). -/
theorem exists_B₁ : ∃ B₁, (coordF 1 3).2 = projT 1 B₁ ∧ resO B₁ ≠ 0 ∧ resO B₁ + 1 ≠ 0 := by
  obtain ⟨B₁, hB₁⟩ := projT_surjective 1 (coordF 1 3).2
  set a := (2 - uO) ^ 2
  have hw : coordF (2 * 0 + 1) ((3 : CurveRing) ^ (2 * 0 + 1)) =
      (uO ^ (2 * 0 + 1) * a, projT (2 * 0 + 1) (uO ^ (2 * 0) * B₁)) := by
    show coordF 1 (3 ^ 1) = (uO ^ 1 * a, projT 1 (uO ^ 0 * B₁))
    rw [pow_one, pow_one, pow_zero, one_mul]
    exact Prod.ext (coordF_three_level_one_fst three_mem_Jc_one) hB₁.symm
  refine ⟨B₁, hB₁.symm, fun h0 => ?_, fun h0 => ?_⟩
  · -- the triads
    have h := index_nsmul_quot_eq (Or.inr rfl) 1 1
    have hR : Rimg 1 1 ≤ (sigV 1).range := Rimg_top_le hw three_mem_Jc_one 0
    have hV : ((Rimg 1 1).comap (sigV 1)).map (psiV 1) = lineT 1 (3 ^ 0 * uO ^ (2 * 0) * B₁) :=
      map_psiV_Rimg_top hw three_mem_Jc_one 0
    rw [index_nsmul_quot_eq_card (Or.inr rfl), card_torsionBy_quot_v_level_one, cimg_Lpre,
      index_Jc_one_sup_three] at h
    change _ = _ * _ * ((lamHom vO 1).range ⊔ Rimg 1 1).index at h
    rw [index_lam_v_sup 1 _ hR, hV, pow_zero, Nat.mul_zero, pow_zero, one_mul, one_mul,
      lineT_eq_bot_of_resO h0, index_bot_Tq_one] at h
    simp [typeCount] at h
  · -- the notes
    have h := index_nsmul_quot_eq (Or.inl rfl) 1 1
    have hA : (Rimg 1 1).map (psi1 1) = lineT 1 (3 ^ 0 * uO ^ (2 * 0) * (B₁ + a)) :=
      map_psi1_Rimg_top hw three_mem_Jc_one 0
    rw [index_nsmul_quot_eq_card (Or.inl rfl), card_torsionBy_quot_one_level_one, cimg_Lpre,
      map_one, index_Jc_one_sup_three, index_lam_one_sup, hA, pow_zero, Nat.mul_zero, pow_zero,
      one_mul, one_mul, lineT_eq_bot_of_resO (by rw [map_add, resO_two_sub_sq]; exact h0),
      index_bot_Tq_one] at h
    simp [typeCount] at h

/-! ### The comparison and H₂ for the notes -/

/-- **The two counts at an odd level**: for odd `b ≥ 3`, `[S : vΛ + R_b(r)]` is
`[S : Λ + R_b(r)]`, times 3 from `r = b` on. -/
theorem index_lam_v_eq {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    ((lamHom vO (2 * k + 1)).range ⊔ Rimg (2 * k + 1) r).index =
      3 ^ (if 2 * k + 1 ≤ r then 1 else 0) * ((lamHom 1 (2 * k + 1)).range ⊔ Rimg (2 * k + 1) r).index := by
  split_ifs with hr
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
    obtain ⟨B₁, hB₁, hB0, hB1⟩ := exists_B₁
    obtain ⟨a, B, hw, ha, hB⟩ := coordF_three_pow_odd three_mem_Jc_one hB₁ k
    have hu1 : IsUnit (B + a) := isUnit_of_resO_ne_zero (by rw [map_add, ha, hB]; exact hB1)
    have huv : IsUnit B := isUnit_of_resO_ne_zero (by rw [hB]; exact hB0)
    rw [index_lam_v_sup _ _ (Rimg_top_le hw three_mem_Jc_one m), map_psiV_Rimg_top hw three_mem_Jc_one m,
      index_lam_one_sup, map_psi1_Rimg_top hw three_mem_Jc_one m, lineT_mul_unit _ _ hu1,
      lineT_mul_unit _ _ huv, pow_one]
  · rw [pow_zero, one_mul]
    exact (index_lam_eq_of_lt (by omega) (by omega)).symm

theorem typeCount_triadHead (b j : ℕ) (hb : 1 ≤ b) (t : Multiset ℕ) :
    typeCount 3 (triadHead b + t) j = 3 ^ (if b ≤ j then 1 else 0) * typeCount 3 (noteHead b + t) j := by
  simp only [typeCount, triadHead, noteHead, Multiset.map_add, Multiset.sum_add, ← pow_add,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton]
  congr 1
  split_ifs with h <;> omega

/-- **T5 for the notes at the odd levels.** -/
theorem card_torsionBy_quot_one_level_odd {b : ℕ} (hb : 3 ≤ b) (hodd : Odd b) (j : ℕ) :
    Nat.card (AddSubgroup.torsionBy (Quot 1 (level b)) ((3 ^ j : ℕ) : ℤ)) =
      typeCount 3 (noteHead b + torusTail b) j := by
  obtain ⟨k, rfl⟩ := hodd
  have hk : 1 ≤ k := by omega
  have h1 := index_nsmul_quot_eq (Or.inl rfl) (2 * k + 1) j
  have hv := index_nsmul_quot_eq (Or.inr rfl) (2 * k + 1) j
  rw [index_nsmul_quot_eq_card (Or.inl rfl), cimg_Lpre, map_one] at h1
  rw [index_nsmul_quot_eq_card (Or.inr rfl), cimg_Lpre, card_torsionBy_quot_v_level (by omega)] at hv
  change _ = _ * _ * ((lamHom vO (2 * k + 1)).range ⊔ Rimg (2 * k + 1) j).index at hv
  rw [index_lam_v_eq hk, typeCount_triadHead _ _ (by omega)] at hv
  have hpos : 0 < 3 ^ (if 2 * k + 1 ≤ j then 1 else 0) * 3 ^ j := by positivity
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  calc 3 ^ (if 2 * k + 1 ≤ j then 1 else 0) * 3 ^ j * Nat.card _
      = 3 ^ (if 2 * k + 1 ≤ j then 1 else 0) * (Nat.card _ * 3 ^ j) := by ring
    _ = _ := by rw [h1, ← mul_assoc, mul_comm (3 ^ (if 2 * k + 1 ≤ j then 1 else 0)) (3 ^ j * _),
        mul_assoc, ← hv]; ring

/-- **T5 for the notes**: at every level `a ≥ 2` the notes' quotient has the torus type. -/
theorem card_torsionBy_quot_one_level {a : ℕ} (ha : 2 ≤ a) (j : ℕ) :
    Nat.card (AddSubgroup.torsionBy (Quot 1 (level a)) ((3 ^ j : ℕ) : ℤ)) =
      typeCount 3 (noteHead a + torusTail a) j :=
  card_torsionBy_quot_one_level_of_odd (fun _ hb ho => card_torsionBy_quot_one_level_odd hb ho) ha j

variable {P : Type*} [AddCommGroup P] [Fintype P] [DecidableEq P]

/-- **H₂ for the notes.** -/
theorem sandpile_h2_notes_of_valuation {π : ℤ × ℤ →+ P} (hπ : Function.Surjective π) {m k : ℕ}
    (hm : 2 ≤ m) (hLm : π.ker ≤ level m) (hk : π.ker.relIndex (level m) = 3 ^ k)
    (hx : ∃ x ∈ π.ker, x ∉ level (m + 1)) :
    ∃ t, IsH2Tail (m + k) t ∧ ∀ j,
      Nat.card (AddSubgroup.torsionBy (Matrix.intCriticalGroup (lapNote fun i => π (offs i)))
        ((3 ^ j : ℕ) : ℤ)) = typeCount 3 (noteHead (m + k) + t) j :=
  sandpile_h2_notes hπ hm hLm hk hx (card_torsionBy_quot_one_level hm)

end CurveRing

end Sandpile

