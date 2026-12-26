module

public import MusicConjectures.Chords.BCITelescoping
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.ChineseRemainder

/-!
# The class step: making the translations constant

Notation of `BCITelescoping.lean`. Let `c` be a regular uniform symmetry of the web of `A` that acts
as `+1` on the coordinates before the level `i` (`Good A i c`). Its power `c ^ cnt i` adds `rho` to
the coordinate `i`, a function of the `i`-fibre. This file conjugates `c` by a symmetry of the web
that keeps every `i`-fibre (`fibWeb A i`), so that `rho` becomes one constant, the same on the notes
and on the blocks (`exists_rho_const`).

The level `i` is a prime; an earlier one may be 4. The values of `rho` lie in the cyclic group of
units of `ZMod (p i)`. One prime `ℓ` is removed from
their order at a time:

* `exists_average` (Lemma Tr): a product of the maps `slip c k = (+k) c⁻ᵏ` makes the relevant power
  of `rho` constant when `ℓ` is not a prime before `i`, and otherwise a function of the coordinate
  of `ℓ` alone;
* `exists_const_of_coordinate` (Lemma Q): in the second case, a different power of a `slip` is used
  on each residue modulo `ℓ`, on the levels where this keeps the web. When the level of `ℓ = 2` is
  4, two such steps are used (`exists_const_of_coordinate_four`).

Paper proof: `notes/problems/bci-2m-squarefree-proof.md`, Lemmas Tr and Q, stated there for the
levels `i ≥ 2`.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open TwoQP

variable {n : ℕ} {p : Fin n → ℕ} {A : Set (Pt p)}
  {σ τ : Equiv.Perm (Pt p)} {c : Equiv.Perm (Pt p) × Equiv.Perm (Pt p)}

/-! ### Symmetries that keep every fibre -/

/-- The uniform permutations that keep every `m`-fibre. -/
def fibPerm (p : Fin n → ℕ) (m : ℕ) : Subgroup (Equiv.Perm (Pt p)) where
  carrier := {σ | Uniform σ ∧ ∀ x, Agree m x (σ x)}
  one_mem' := ⟨uniform_id.1, fun _ => .refl _ _⟩
  mul_mem' := fun ha hb => ⟨ha.1.comp hb.1, fun x => (hb.2 x).trans (ha.2 _)⟩
  inv_mem' := fun {a} ha => ⟨ha.1.symm, fun x => by simpa using (ha.2 (a⁻¹ x)).symm⟩

/-- The uniform symmetries of the web that keep every `m`-fibre, on both sides. -/
def fibWeb (A : Set (Pt p)) (m : ℕ) : Subgroup (Equiv.Perm (Pt p) × Equiv.Perm (Pt p)) :=
  uniformWeb A ⊓ (fibPerm p m).prod (fibPerm p m)

theorem mem_fibWeb {m : ℕ} {g : Equiv.Perm (Pt p) × Equiv.Perm (Pt p)} :
    g ∈ fibWeb A m ↔ g ∈ uniformWeb A ∧ g.1 ∈ fibPerm p m ∧ g.2 ∈ fibPerm p m := Iff.rfl

theorem mu_mul_fib {i : Fin n} (hσ : σ ∈ fibPerm p i) (hτ : τ ∈ fibPerm p i) (x : Pt p) :
    mu ⇑(σ * τ) i x = mu σ i x * mu τ i x := by
  rw [Equiv.Perm.coe_mul, hσ.1.mu_comp hτ.1, hσ.1.mu_congr (hτ.2 x)]

theorem mu_pow_fib {i : Fin n} (hσ : σ ∈ fibPerm p i) (x : Pt p) (k : ℕ) :
    mu ⇑(σ ^ k) i x = mu σ i x ^ k := by
  induction k with
  | zero => simpa using uniform_id.2 i x
  | succ k ih => rw [pow_succ, mu_mul_fib (pow_mem hσ k) hσ, ih, pow_succ]

/-! ### Regular symmetries that act as `+1` before a level -/

/-- A regular uniform permutation that acts as `+1` on the coordinates before `m`. -/
structure Step (m : ℕ) (σ : Equiv.Perm (Pt p)) : Prop where
  uniform : Uniform σ
  regular : Regular σ
  agree : ∀ x, Agree m (x + 1) (σ x)

/-- A symmetry of the web that is regular and acts as `+1` on the coordinates before `m`, on both
sides. -/
structure Good (A : Set (Pt p)) (m : ℕ) (c : Equiv.Perm (Pt p) × Equiv.Perm (Pt p)) : Prop where
  mem : c ∈ uniformWeb A
  note : Step m c.1
  block : Step m c.2

theorem Regular.conj (h : Regular σ) (τ : Equiv.Perm (Pt p)) : Regular (τ * σ * τ⁻¹) := by
  intro x y
  obtain ⟨k, hk⟩ := h (τ⁻¹ x) (τ⁻¹ y)
  exact ⟨k, by rw [conj_pow, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hk]; simp⟩

theorem Step.conj {m : ℕ} (h : Step m σ) (hτ : τ ∈ fibPerm p m) : Step m (τ * σ * τ⁻¹) where
  uniform := (hτ.1.comp h.uniform).comp hτ.1.symm
  regular := h.regular.conj τ
  agree := fun x => by
    have h1 := h.uniform.agree ((inv_mem hτ).2 x)
    exact ((h.agree x).trans h1).trans (hτ.2 _)

theorem Good.conj {m : ℕ} (h : Good A m c) {ψ : Equiv.Perm (Pt p) × Equiv.Perm (Pt p)}
    (hψ : ψ ∈ fibWeb A m) : Good A m (ψ * c * ψ⁻¹) :=
  ⟨mul_mem (mul_mem hψ.1 h.mem) (inv_mem hψ.1), h.note.conj hψ.2.1, h.block.conj hψ.2.2⟩

/-- Conjugation by a symmetry that keeps the `i`-fibres multiplies `rho` by its multiplier. -/
theorem rho_conj [LevelSizes p] (hp : Coprimes p) {i : Fin n} [Fact (p i).Prime] (hu : Uniform σ)
    (hr : Regular σ)
    (hτ : τ ∈ fibPerm p i) (x : Pt p) : rho (τ * σ * τ⁻¹) i x = mu τ i x * rho σ i x := by
  have h1 := hτ.1.sub_eq (agree_pow_cnt hp hu hr i (τ⁻¹ x))
  have h2 := (inv_mem hτ).2 x
  rw [rho, conj_pow, hτ.1.mu_congr h2, rho_congr hp hu hr h2, rho, ← h1]
  simp

theorem Step.pow_agree {m : ℕ} (h : Step m σ) (k : ℕ) (x : Pt p) :
    Agree m (x + k • 1) ((σ ^ k) x) := by
  induction k with
  | zero => simpa using Agree.refl m x
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, succ_nsmul, ← add_assoc]
    exact (ih.add (.refl m 1)).trans (h.agree _)

/-- The map `(+k) σ⁻ᵏ`. -/
def slip (σ : Equiv.Perm (Pt p)) (k : ℕ) : Equiv.Perm (Pt p) :=
  Equiv.addRight (k • (1 : Pt p)) * σ⁻¹ ^ k

theorem slip_apply (σ : Equiv.Perm (Pt p)) (k : ℕ) (x : Pt p) :
    slip σ k x = (σ⁻¹ ^ k) x + k • 1 := rfl

theorem Step.inv_pow_agree {m : ℕ} (h : Step m σ) (k : ℕ) (x : Pt p) :
    Agree m (x - k • 1) ((σ⁻¹ ^ k) x) := by
  have := (h.pow_agree k ((σ⁻¹ ^ k) x)).sub (.refl m (k • 1))
  simpa [inv_pow] using this.symm

theorem Step.slip_mem {m : ℕ} (h : Step m σ) (k : ℕ) : slip σ k ∈ fibPerm p m :=
  ⟨(uniform_add _).1.comp (h.uniform.symm.pow k), fun x => by
    simpa [slip_apply] using (h.inv_pow_agree k x).add (.refl m (k • 1))⟩

theorem mu_slip (σ : Equiv.Perm (Pt p)) (k : ℕ) (i : Fin n) (x : Pt p) :
    mu (slip σ k) i x = mu ⇑(σ⁻¹ ^ k) i x := by simp [mu, slip_apply]

theorem Step.mu_slip_mul_rho [LevelSizes p] (hp : Coprimes p) {i : Fin n}
    [Fact (p i).Prime] (h : Step i σ) (k : ℕ)
    (x : Pt p) : mu (slip σ k) i x * rho σ i x = rho σ i (x - k • 1) := by
  rw [mu_slip, mu_mul_rho hp h.uniform h.regular (h.uniform.symm.pow k)
    ((Commute.refl σ).inv_left.pow_left k), rho_congr hp h.uniform h.regular (h.inv_pow_agree k x)]

theorem Good.slip_mem {m : ℕ} (h : Good A m c) (k : ℕ) : (slip c.1 k, slip c.2 k) ∈ fibWeb A m :=
  ⟨mul_mem (shift_mem A (k • 1)) (pow_mem (inv_mem h.mem) k), h.note.slip_mem k, h.block.slip_mem k⟩

/-! ### Averages of slips (Lemma Tr) -/

theorem Good.exists_prod [LevelSizes p] (hp : Coprimes p) {i : Fin n} [Fact (p i).Prime]
    (h : Good A i c) (s K : ℕ) :
    ∃ ψ ∈ fibWeb A i,
      (∀ x, mu ψ.1 i x * rho c.1 i x ^ K = ∏ u ∈ Finset.range K, rho c.1 i (x - (s * u) • 1)) ∧
      ∀ y, mu ψ.2 i y * rho c.2 i y ^ K = ∏ u ∈ Finset.range K, rho c.2 i (y - (s * u) • 1) := by
  induction K with
  | zero => exact ⟨1, one_mem _, fun x => by simpa using uniform_id.2 i x,
      fun y => by simpa using uniform_id.2 i y⟩
  | succ K ih =>
    obtain ⟨ψ, hψ, h1, h2⟩ := ih
    have hs := h.slip_mem (s * K)
    refine ⟨ψ * (slip c.1 (s * K), slip c.2 (s * K)), mul_mem hψ hs, fun x => ?_, fun y => ?_⟩
    · rw [Prod.fst_mul, mu_mul_fib hψ.2.1 hs.2.1, Finset.prod_range_succ, ← h1,
        ← h.note.mu_slip_mul_rho hp]
      ring
    · rw [Prod.snd_mul, mu_mul_fib hψ.2.2 hs.2.2, Finset.prod_range_succ, ← h2,
        ← h.block.mu_slip_mul_rho hp]
      ring

theorem prod_stride_periodic [LevelSizes p] (hp : Coprimes p) {i : Fin n} [Fact (p i).Prime]
    (h : Step i σ) {s K : ℕ}
    (hsK : s * K = cnt p i) (x : Pt p) :
    ∏ u ∈ Finset.range K, rho σ i (x + s • 1 - (s * u) • 1) =
      ∏ u ∈ Finset.range K, rho σ i (x - (s * u) • 1) := by
  have h1 := Finset.prod_range_succ (fun u => rho σ i (x + s • 1 - (s * u) • 1)) K
  rw [Finset.prod_range_succ'] at h1
  have h2 : rho σ i (x + s • 1 - (s * K) • 1) = rho σ i (x + s • 1 - (s * 0) • 1) := by
    refine rho_congr hp h.uniform h.regular fun j hj => ?_
    simp only [Pi.sub_apply, nsmul_one_apply, hsK, (cnt_eq_zero_iff hp).2 hj]
    simp
  rw [h2] at h1
  rw [← mul_right_cancel₀ (rho_ne_zero hp h.uniform h.regular i _) h1]
  refine Finset.prod_congr rfl fun u _ => congrArg _ ?_
  rw [mul_add, mul_one, add_nsmul]
  abel

/-- **Averaging** (Lemma Tr). Suppose that the power `ℓ * m` of `rho` is the constant `C`, and that
`cnt i = s * K` with `K` coprime to `ℓ`. A conjugation makes the power `m` of `rho` periodic with
period `s`, its power `ℓ` being still `C`. -/
theorem Good.exists_average [LevelSizes p] (hp : Coprimes p) {i : Fin n} [Fact (p i).Prime]
    (h : Good A i c) {e : Pt p}
    (he : e ∈ Nstar A i) {ℓ m s K : ℕ} (hℓ : 1 < ℓ) (hsK : s * K = cnt p i) (hK : K.Coprime ℓ)
    {C : ZMod (p i)} (h1 : ∀ x, rho c.1 i x ^ (ℓ * m) = C) (h2 : ∀ y, rho c.2 i y ^ (ℓ * m) = C) :
    ∃ ψ ∈ fibWeb A i, ∃ X : Pt p → ZMod (p i),
      (∀ x, (mu ψ.1 i x * rho c.1 i x) ^ m = X x) ∧
      (∀ y, (mu ψ.2 i y * rho c.2 i y) ^ m = X (y - e)) ∧
      (∀ x, X (x + s • 1) = X x) ∧ ∀ x, X x ^ ℓ = C := by
  have hC : C ≠ 0 := h1 0 ▸ pow_ne_zero _ (rho_ne_zero hp h.note.uniform h.note.regular i 0)
  obtain ⟨b, hb⟩ : ∃ b, K * b % ℓ = 1 :=
    (Nat.exists_mul_mod_eq_one_of_coprime hK hℓ).imp fun _ h => h.2
  obtain ⟨w, hw⟩ : ∃ w, K * b = 1 + ℓ * w := ⟨K * b / ℓ, by
    have := Nat.div_add_mod (K * b) ℓ; omega⟩
  obtain ⟨θ, hθ, hQ, hQ'⟩ := h.exists_prod hp s K
  set Q : Pt p → ZMod (p i) := fun x => ∏ u ∈ Finset.range K, rho c.1 i (x - (s * u) • 1) with hQdef
  have key : ∀ μ r q : ZMod (p i), μ * r ^ K = q → r ^ (ℓ * m) = C →
      (μ ^ b * r) ^ m = q ^ (b * m) * (C ^ w)⁻¹ := by
    intro μ r q hq hr
    rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hC), ← hq, ← hr]
    have : r ^ m * (r ^ (ℓ * m)) ^ w = (r ^ K) ^ (b * m) := by
      rw [← pow_mul, ← pow_add, ← pow_mul]
      congr 1
      calc m + ℓ * m * w = (1 + ℓ * w) * m := by ring
        _ = K * (b * m) := by rw [← hw]; ring
    rw [mul_pow, mul_assoc, this, mul_pow, ← pow_mul]
  refine ⟨θ ^ b, pow_mem hθ b, fun x => Q x ^ (b * m) * (C ^ w)⁻¹, fun x => ?_, fun y => ?_,
    fun x => ?_, fun x => ?_⟩
  · rw [Prod.pow_fst, mu_pow_fib hθ.2.1]
    exact key _ _ _ (hQ x) (h1 x)
  · rw [Prod.pow_snd, mu_pow_fib hθ.2.2]
    refine key _ _ _ ((hQ' y).trans (Finset.prod_congr rfl fun u _ => ?_)) (h2 y)
    exact (rho_eq_of_nstar hp h.mem h.note.regular h.block.regular i _ _
      (by rwa [show y - (s * u) • 1 - (y - e - (s * u) • 1) = e by abel])).symm
  · simp only [hQdef, prod_stride_periodic hp h.note hsK]
  · have hQℓ : Q x ^ (ℓ * m) = C ^ K := by
      rw [hQdef, ← Finset.prod_pow, Finset.prod_congr rfl fun u _ => h1 _]
      simp
    calc (Q x ^ (b * m) * (C ^ w)⁻¹) ^ ℓ = (Q x ^ (ℓ * m)) ^ b * ((C ^ w)⁻¹) ^ ℓ := by
          rw [mul_pow, ← pow_mul, ← pow_mul]; congr 2; ring
      _ = C ^ (K * b) * ((C ^ (w * ℓ)))⁻¹ := by rw [hQℓ, ← pow_mul, inv_pow, ← pow_mul]
      _ = C := by
          rw [hw, pow_add, pow_one, mul_comm ℓ w, mul_inv_cancel_right₀ (pow_ne_zero _ hC)]

end OrbitCover.Squarefree
