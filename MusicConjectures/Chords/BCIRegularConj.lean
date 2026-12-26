module

public import MusicConjectures.Chords.BCILevelStep

/-!
# Regular uniform symmetries of a web are conjugate to the translations

The points are `Pt p = ∏ ZMod (p i)`, for a finite family of pairwise coprime levels, primes except
that the first may be 4. The main result here, `Good.exists_conj_pow_eq_shift`: if no coordinate of
`A` is idle (`Nstar A i` is never empty; for a chord without period this holds), and `c` is a
uniform symmetry of the web of `A`, regular on the notes and on the blocks, that acts as `+1` before
a level from which on all levels are primes, then some power `c ^ u`, with `u` prime to the number
of points, is conjugate to the translation by `1` inside the group of the uniform symmetries of the
web. `BCIFlip.lean` reaches this form for a first level 4, and states the theorem for every `c`
(`exists_conj_pow_eq_shift`).

The proof goes up the levels. At level `i` the class step (`Good.exists_rho_const`) makes the
translations of `c ^ cnt i` one constant `C`; the product of all the slips then makes `c` itself act
by one constant on the coordinate `i` (`Good.exists_translation`), and a power makes it `1`.

Paper proofs: `notes/problems/bci-2m-squarefree-proof.md` and `notes/problems/bci-4m.md`. The
version here has no separate bottom level, and the order of the primes plays no part.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open TwoQP

variable {n : ℕ} {p : Fin n → ℕ} [LevelSizes p] {A : Set (Pt p)}
  {σ τ : Equiv.Perm (Pt p)} {c : Equiv.Perm (Pt p) × Equiv.Perm (Pt p)}

/-! ### Equal translations -/

/-- The sum of the displacements at level `i` of the first `K` slips. -/
def slipSum (σ : Equiv.Perm (Pt p)) (i : Fin n) (K : ℕ) (x : Pt p) : ZMod (p i) :=
  ∑ k ∈ Finset.range K, (slip σ k x i - x i)

theorem mu_slip_eq_one (hp : Coprimes p) {i : Fin n} [Fact (p i).Prime] (h : Step i σ)
    {C : ZMod (p i)}
    (hC : ∀ x, rho σ i x = C) (k : ℕ) (x : Pt p) : mu (slip σ k) i x = 1 := by
  have h1 := h.mu_slip_mul_rho hp k x
  rw [hC, hC] at h1
  have h0 : C ≠ 0 := hC x ▸ rho_ne_zero hp h.uniform h.regular i x
  exact mul_right_cancel₀ h0 (h1.trans (one_mul C).symm)

omit [LevelSizes p] in
/-- Displacements add up, for the maps that keep the fibres with multiplier 1. -/
theorem disp_mul {i : Fin n} (h1 : Uniform σ) (hσ : ∀ x, mu σ i x = 1) (hτ : τ ∈ fibPerm p i)
    (x : Pt p) : (σ * τ) x i - x i = (σ x i - x i) + (τ x i - x i) := by
  have := h1.sub_eq (hτ.2 x)
  rw [hσ, one_mul] at this
  rw [Equiv.Perm.mul_apply]
  linear_combination this

omit [LevelSizes p] in
theorem disp_pow {i : Fin n} (hσ : σ ∈ fibPerm p i) (h1 : ∀ x, mu σ i x = 1) (b : ℕ) (x : Pt p) :
    (σ ^ b) x i - x i = b * (σ x i - x i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', disp_mul hσ.1 h1 (pow_mem hσ b), ih]
    push_cast
    ring

theorem Good.exists_slipSum (hp : Coprimes p) {i : Fin n} [Fact (p i).Prime]
    (h : Good A i c) {C : ZMod (p i)} (h1 : ∀ x, rho c.1 i x = C) (h2 : ∀ y, rho c.2 i y = C)
    (K : ℕ) :
    ∃ ψ ∈ fibWeb A i, ((∀ x, mu ψ.1 i x = 1) ∧ ∀ y, mu ψ.2 i y = 1) ∧
      (∀ x, ψ.1 x i - x i = slipSum c.1 i K x) ∧ ∀ y, ψ.2 y i - y i = slipSum c.2 i K y := by
  induction K with
  | zero => exact ⟨1, one_mem _, ⟨uniform_id.2 i, uniform_id.2 i⟩, fun x => by simp [slipSum],
      fun y => by simp [slipSum]⟩
  | succ K ih =>
    obtain ⟨ψ, hψ, ⟨hm1, hm2⟩, h3, h4⟩ := ih
    have hs := h.slip_mem K
    refine ⟨ψ * (slip c.1 K, slip c.2 K), mul_mem hψ hs, ⟨fun x => ?_, fun y => ?_⟩, fun x => ?_,
      fun y => ?_⟩
    · rw [Prod.fst_mul, mu_mul_fib hψ.2.1 hs.2.1, hm1, mu_slip_eq_one hp h.note h1, one_mul]
    · rw [Prod.snd_mul, mu_mul_fib hψ.2.2 hs.2.2, hm2, mu_slip_eq_one hp h.block h2, one_mul]
    · rw [Prod.fst_mul, disp_mul hψ.2.1.1 hm1 hs.2.1, h3, slipSum, slipSum, Finset.sum_range_succ]
    · rw [Prod.snd_mul, disp_mul hψ.2.2.1 hm2 hs.2.2, h4, slipSum, slipSum, Finset.sum_range_succ]

omit [LevelSizes p] in
/-- The telescoping sum: how `slipSum` changes along `σ`. -/
theorem slipSum_apply (σ : Equiv.Perm (Pt p)) (i : Fin n) (K : ℕ) (x : Pt p) :
    slipSum σ i K (σ x) - slipSum σ i K x =
      (σ x i - (σ⁻¹ ^ K) (σ x) i) - K * (σ x i - x i) := by
  induction K with
  | zero => simp [slipSum]
  | succ K ih =>
    have e : (σ⁻¹ ^ (K + 1)) (σ x) = (σ⁻¹ ^ K) x := by
      rw [pow_succ, Equiv.Perm.mul_apply]; simp
    simp only [slipSum, slip_apply, Pi.add_apply] at ih
    simp only [slipSum, slip_apply, Pi.add_apply, Finset.sum_range_succ, e]
    push_cast
    linear_combination ih

omit [LevelSizes p] in
/-- A conjugation of `σ` by a map of displacement `b * slipSum` turns it into a translation of the
coordinate `i`. -/
theorem conj_apply_level {i : Fin n} {C : ZMod (p i)}
    (hC : ∀ x, rho σ i x = C) {b : ℕ} (hb : (cnt p i * b : ZMod (p i)) = 1)
    (hτ : ∀ x, τ x i - x i = b * slipSum σ i (cnt p i) x) (x : Pt p) :
    (τ * σ * τ⁻¹) x i = x i + b * C := by
  obtain ⟨z, rfl⟩ := τ.surjective x
  have h1 := hτ (σ z)
  have h2 := hτ z
  have h3 := slipSum_apply σ i (cnt p i) z
  have h4 := hC ((σ⁻¹ ^ cnt p i) (σ z))
  have hinv : ∀ (f : Equiv.Perm (Pt p)) w, f (f⁻¹ w) = w := fun f w => by simp
  rw [rho, inv_pow, hinv] at h4
  rw [inv_pow] at h3
  have e : (τ * σ * τ⁻¹) (τ z) = τ (σ z) := by simp
  rw [e]
  linear_combination h1 - h2 + (b : ZMod (p i)) * h3 + (b : ZMod (p i)) * h4 -
    (σ z i - z i) * hb

/-- **Equal translations.** After a conjugation, `c` adds one non-zero constant to the coordinate
`i`, the same on the notes and on the blocks. -/
theorem Good.exists_translation (hp : Coprimes p) {i : Fin n} [Fact (p i).Prime]
    (h : Good A i c) (hA : (Nstar A i).Nonempty) :
    ∃ ψ ∈ fibWeb A i, ∃ a ≠ 0, (∀ x, (ψ * c * ψ⁻¹).1 x i = x i + a) ∧
      ∀ y, (ψ * c * ψ⁻¹).2 y i = y i + a := by
  obtain ⟨φ, hφ, C, h1, h2⟩ := h.exists_rho_const hp hA
  have hg := h.conj hφ
  have hC : C ≠ 0 := h1 0 ▸ rho_ne_zero hp hg.note.uniform hg.note.regular i 0
  obtain ⟨θ, hθ, ⟨hm1, hm2⟩, h3, h4⟩ := hg.exists_slipSum hp h1 h2 (cnt p i)
  have hM : (cnt p i : ZMod (p i)) ≠ 0 := fun h0 => lt_irrefl _ ((cnt_eq_zero_iff hp).1 h0)
  obtain ⟨b, hb⟩ := exists_nat hp (Pi.single i (cnt p i : ZMod (p i))⁻¹)
  have hbi : (b : ZMod (p i)) = (cnt p i : ZMod (p i))⁻¹ := by rw [hb, Pi.single_eq_same]
  have hMb : (cnt p i * b : ZMod (p i)) = 1 := by rw [hbi, mul_inv_cancel₀ hM]
  have e : θ ^ b * φ * c * (θ ^ b * φ)⁻¹ = θ ^ b * (φ * c * φ⁻¹) * (θ ^ b)⁻¹ := by
    simp [mul_assoc]
  refine ⟨θ ^ b * φ, mul_mem (pow_mem hθ b) hφ, b * C,
    mul_ne_zero (hbi ▸ inv_ne_zero hM) hC, ?_⟩
  rw [e]
  exact ⟨conj_apply_level (τ := θ.1 ^ b) h1 hMb fun x => by
      rw [disp_pow hθ.2.1 hm1, h3],
    conj_apply_level (τ := θ.2 ^ b) h2 hMb fun x => by
      rw [disp_pow hθ.2.2 hm2, h4]⟩

/-! ### Powers of a regular permutation -/

theorem Regular.pow_eq_one (hp : Coprimes p) (h : Regular σ) {δ : ℕ}
    (hδ : ∀ j, (δ : ZMod (p j)) = 0) : σ ^ δ = 1 := by
  ext1 x
  have h0 : δ • (1 : Pt p) = 0 := by ext j; simp [hδ j]
  have := (pow_sub_mem_iff hp h (H := ⊥) (fun x v hv => by
    rw [AddSubgroup.mem_bot] at hv ⊢; simp [hv]) δ x).2 (by simpa using h0)
  simpa [sub_eq_zero] using this

theorem Regular.pow_congr (hp : Coprimes p) (h : Regular σ) {a b : ℕ}
    (hab : ∀ j, (a : ZMod (p j)) = b) : σ ^ a = σ ^ b := by
  wlog hle : a ≤ b generalizing a b
  · exact (this (fun j => (hab j).symm) (le_of_not_ge hle)).symm
  obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [pow_add, h.pow_eq_one hp (δ := δ) fun j => by simpa using hab j, mul_one]

/-- A power prime to the number of points is still regular. -/
theorem Regular.pow (hp : Coprimes p) (h : Regular σ) {u : ℕ}
    (hu : ∀ j, IsUnit (u : ZMod (p j))) : Regular (σ ^ u) := by
  intro x y
  obtain ⟨k, hk⟩ := h x y
  obtain ⟨k', hk'⟩ := exists_nat hp fun j => ↑(hu j).unit⁻¹ * k
  refine ⟨k', ?_⟩
  rw [← pow_mul, h.pow_congr hp (b := k) fun j => ?_, hk]
  rw [Nat.cast_mul, hk', ← mul_assoc, IsUnit.mul_val_inv, one_mul]

/-! ### Going up the levels -/

theorem Step.succ_pow (hp : Coprimes p) {i : Fin n} (h : Step i σ) {a : ZMod (p i)}
    (ha : ∀ x, σ x i = x i + a) {u : ℕ} (hu : ∀ j, IsUnit (u : ZMod (p j)))
    (hu1 : ∀ j, j < i → (u : ZMod (p j)) = 1) (hua : (u : ZMod (p i)) * a = 1) :
    Step (i + 1) (σ ^ u) where
  uniform := h.uniform.pow u
  regular := h.regular.pow hp hu
  agree := fun x => by
    have h1 : Agree i (x + 1) (x + u • 1) := fun j hj => by simp [hu1 j hj]
    have h2 : ∀ k : ℕ, (σ ^ k) x i = x i + k * a := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ha, ih]; push_cast; ring
    exact (h1.trans (h.pow_agree u x)).succ (by rw [h2, hua]; simp)

/-- **The induction on the levels.** Let the levels from `m₀` on be primes, and none of the
coordinates of `A` idle. A regular symmetry that acts as `+1` before the level `m₀` has a power, of
exponent prime to the number of points, conjugate to the translation by `1`. -/
theorem Good.exists_conj_pow_eq_shift (hp : Coprimes p) (hA : ∀ i, (Nstar A i).Nonempty) {m₀ : ℕ}
    (hpr : ∀ i : Fin n, m₀ ≤ i.val → (p i).Prime) (hc : Good A m₀ c) :
    ∃ ψ ∈ uniformWeb A, ∃ u : ℕ, (∀ j, IsUnit (u : ZMod (p j))) ∧ ψ * c ^ u * ψ⁻¹ = shift 1 := by
  have H : ∀ m, m₀ ≤ m → m ≤ max m₀ n → ∃ ψ ∈ uniformWeb A, ∃ u : ℕ,
      (∀ j, IsUnit (u : ZMod (p j))) ∧ Good A m (ψ * c ^ u * ψ⁻¹) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact fun _ => ⟨1, one_mem _, 1, fun j => by simp, by simpa using hc⟩
    | succ m hm ih =>
      intro hmn
      obtain ⟨ψ, hψ, u, hu, hg⟩ := ih (by omega)
      let i : Fin n := ⟨m, by omega⟩
      have : Fact (p i).Prime := ⟨hpr i hm⟩
      obtain ⟨φ, hφ, a, ha, h3, h4⟩ := Good.exists_translation (i := i) hp hg (hA i)
      have hg' := hg.conj hφ
      obtain ⟨v, hv⟩ := exists_nat hp (Function.update (1 : Pt p) i a⁻¹)
      have hvi : (v : ZMod (p i)) = a⁻¹ := by simp [hv]
      have hv1 : ∀ j, j ≠ i → (v : ZMod (p j)) = 1 := fun j hj => by simp [hv, hj]
      have hv0 : ∀ j, IsUnit (v : ZMod (p j)) := fun j => by
        rcases eq_or_ne j i with rfl | hj
        · rw [hvi]; exact isUnit_iff_ne_zero.2 (inv_ne_zero ha)
        · rw [hv1 j hj]; exact isUnit_one
      have hva : (v : ZMod (p i)) * a = 1 := by rw [hvi, inv_mul_cancel₀ ha]
      refine ⟨φ * ψ, mul_mem hφ.1 hψ, u * v, fun j => by
        rw [Nat.cast_mul]; exact (hu j).mul (hv0 j), ?_⟩
      have e : φ * ψ * c ^ (u * v) * (φ * ψ)⁻¹ = (φ * (ψ * c ^ u * ψ⁻¹) * φ⁻¹) ^ v := by
        rw [conj_pow, conj_pow, pow_mul]; simp [mul_assoc]
      rw [e]
      exact ⟨pow_mem hg'.mem v, hg'.note.succ_pow hp h3 hv0 (fun j hj => hv1 j hj.ne) hva,
        hg'.block.succ_pow hp h4 hv0 (fun j hj => hv1 j hj.ne) hva⟩
  obtain ⟨ψ, hψ, u, hu, hg⟩ := H _ (le_max_left _ _) le_rfl
  refine ⟨ψ, hψ, u, hu, Prod.ext (Equiv.ext fun x => ?_) (Equiv.ext fun y => ?_)⟩
  · exact ((hg.note.agree x).mono (le_max_right _ _)).eq.symm
  · exact ((hg.block.agree y).mono (le_max_right _ _)).eq.symm

end OrbitCover.Squarefree
