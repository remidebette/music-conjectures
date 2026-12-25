module

public import MusicConjectures.Chords.SandpileCurveCounts
public import MusicConjectures.Chords.SandpileH2Lattice
public import MusicConjectures.Chords.SandpileH2Types
public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Tactic.Module

/-!
# H₂: the chain of pairs §4, with bases, and the counts along it

`notes/problems/sandpile-h2-pairs.md`, §4: a lattice `L` of valuation `m` (inside the torus
level `π^m O`, not inside `π^(m+1) O`) is reached from `π^m O` by steps of index 3, every one of
which is a step of `SandpileCurveCounts.lean` for the notes and the triads. So the counts of
`Q_L(N)` are those of `Q_(π^m O)(N)` with every part raised by `k`, `3^k = [π^m O : L]`.

* `Sandpile.exists_basis_of_relIndex_eq_three`: for `L ≤ M ≤ ℤ²` of finite index with
  `[M : L] = 3`, a basis `f₁, f₂` of `M` with `L = ⟨f₁, 3f₂⟩` (Mathlib's Smith normal form,
  `Submodule.smithNormalFormCoeffs`, and the order of the quotient,
  `Submodule.quotientEquivPiZMod`).
* `Sandpile.CurveRing.mem_level_one_iff`, `mem_level_succ_iff`, `eisensteinVal_eq_of_mem_level`:
  the levels `π^a O` and the valuation.
* `Sandpile.CurveRing.exists_good_basis`: in the chain, the basis can be chosen with
  `v(f₁) = m` and `v(f₂) > m` (change `f₂` by `±f₁`).
* `Sandpile.card_torsionBy_chain_of_lt`: `SandpileH2Chain.lean`'s count along a chain of `k`
  steps, with hypotheses on the `k` steps only.
* `Sandpile.CurveRing.card_torsionBy_quot_eq`: **the counts at `L`**, for the notes and the
  triads: `|Q_L[3^j]| = |Q_m[3]|^min(j, k) · |Q_m[3^(j−k)]|`.
* `Sandpile.CurveRing.card_torsionBy_quot_triads`, `…_notes`: given the torus types at
  `π^m O` (torus Result, not yet in Lean), the types at `L` have H₂'s shape (row F).

Ours, apart from the Smith normal form (Mathlib).
-/

@[expose] public section

open AddSubgroup IsLocalRing

namespace Sandpile

theorem closure_pair_neg_le (x y : ℤ × ℤ) : AddSubgroup.closure {-x, y} ≤ AddSubgroup.closure ({x, y} : Set (ℤ × ℤ)) := by
  rw [AddSubgroup.closure_le]; rintro _ (rfl | rfl)
  · exact neg_mem (AddSubgroup.subset_closure (by simp))
  · exact subset_closure (by simp)

theorem closure_pair_neg_left (x y : ℤ × ℤ) : AddSubgroup.closure {-x, y} = AddSubgroup.closure ({x, y} : Set (ℤ × ℤ)) :=
  le_antisymm (closure_pair_neg_le x y) (by simpa using closure_pair_neg_le (-x) y)

theorem closure_pair_neg_right (x y : ℤ × ℤ) : AddSubgroup.closure {x, -y} = AddSubgroup.closure ({x, y} : Set (ℤ × ℤ)) := by
  rw [Set.pair_comm, closure_pair_neg_left, Set.pair_comm]

theorem span_range_coe_basis {V ι : Type*} [AddCommGroup V] (p : Submodule ℤ V)
    (c : Module.Basis ι ℤ p) : Submodule.span ℤ (Set.range fun i => (c i : V)) = p := by
  have : (Set.range fun i => (c i : V)) = p.subtype '' Set.range c := by
    rw [← Set.range_comp]; rfl
  rw [this, ← Submodule.map_span, c.span_eq, Submodule.map_subtype_top]

theorem closure_pair_comm (x y : ℤ × ℤ) : AddSubgroup.closure {x, y} = AddSubgroup.closure ({y, x} : Set (ℤ × ℤ)) := by
  rw [Set.pair_comm]

theorem exists_basis_of_relIndex_eq_three {L M : AddSubgroup (ℤ × ℤ)} (hLM : L ≤ M)
    (h3 : L.relIndex M = 3) (hM : M.index ≠ 0) :
    ∃ f₁ f₂ : ℤ × ℤ, M = AddSubgroup.closure {f₁, f₂} ∧ L = AddSubgroup.closure {f₁, 3 • f₂} := by
  set Mi := toIntSubmodule M
  set N : Submodule ℤ ↥Mi := (toIntSubmodule L).comap Mi.subtype
  have hfinM : Finite ((ℤ × ℤ) ⧸ Mi) := by
    have : M.FiniteIndex := ⟨hM⟩
    exact (inferInstance : Finite ((ℤ × ℤ) ⧸ M))
  have hfinN : Finite (↥Mi ⧸ N) := by
    have : (L.addSubgroupOf M).FiniteIndex := ⟨by rw [← relIndex]; omega⟩
    exact (inferInstance : Finite (↥M ⧸ L.addSubgroupOf M))
  have hrM : Module.finrank ℤ ↥Mi = 2 := by
    rw [(Submodule.finiteQuotient_iff Mi).1 hfinM]; simp
  have h := (Submodule.finiteQuotient_iff N).1 hfinN
  let b := Module.Free.chooseBasis ℤ ↥Mi
  have hι : Fintype.card (Module.Free.ChooseBasisIndex ℤ ↥Mi) = 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, hrM]
  set a := Submodule.smithNormalFormCoeffs b h
  set b' := Submodule.smithNormalFormTopBasis b h
  set ab := Submodule.smithNormalFormBotBasis b h
  have hab := Submodule.smithNormalFormBotBasis_def b h
  have hcard : ∏ i, (a i).natAbs = 3 := by
    rw [← h3, relIndex, index_eq_card]
    change _ = Nat.card (↥Mi ⧸ N)
    rw [Nat.card_congr (Submodule.quotientEquivPiZMod N b h).toEquiv, Nat.card_pi]
    simp [Nat.card_zmod, a]
  -- the two coefficients are `±1` and `±3`
  obtain ⟨e⟩ : Nonempty (Module.Free.ChooseBasisIndex ℤ ↥Mi ≃ Fin 2) :=
    ⟨Fintype.equivFinOfCardEq hι⟩
  have hall (i : Module.Free.ChooseBasisIndex ℤ ↥Mi) : i = e.symm 0 ∨ i = e.symm 1 := by
    have : e i = 0 ∨ e i = 1 := by generalize e i = j; fin_cases j <;> simp
    rcases this with h | h
    · left; rw [← h, Equiv.symm_apply_apply]
    · right; rw [← h, Equiv.symm_apply_apply]
  have hne : e.symm 0 ≠ e.symm 1 := by simp
  have hprod : (a (e.symm 0)).natAbs * (a (e.symm 1)).natAbs = 3 := by
    rw [← hcard, ← Fin.prod_univ_two (f := fun j => (a (e.symm j)).natAbs)]
    exact Fintype.prod_equiv e.symm _ _ (fun _ => rfl)
  -- `M` and `L` from the two bases
  have hrange (f : Module.Free.ChooseBasisIndex ℤ ↥Mi → ℤ × ℤ) :
      Set.range f = {f (e.symm 0), f (e.symm 1)} := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; rcases hall i with rfl | rfl <;> simp
    · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
  have hMspan : M = AddSubgroup.closure {((b' (e.symm 0) : ↥Mi) : ℤ × ℤ), ((b' (e.symm 1) : ↥Mi) : ℤ × ℤ)} := by
    rw [← hrange (fun i => ((b' i : ↥Mi) : ℤ × ℤ)), ← Submodule.span_int_eq_addSubgroupClosure,
      span_range_coe_basis Mi b']
    rfl
  have hLspan : L = AddSubgroup.closure {a (e.symm 0) • ((b' (e.symm 0) : ↥Mi) : ℤ × ℤ),
      a (e.symm 1) • ((b' (e.symm 1) : ↥Mi) : ℤ × ℤ)} := by
    have hval (i) : (((ab i : ↥N) : ↥Mi) : ℤ × ℤ) = a i • ((b' i : ↥Mi) : ℤ × ℤ) := by
      rw [hab]; rfl
    rw [← hval, ← hval, ← hrange (fun i => (((ab i : ↥N) : ↥Mi) : ℤ × ℤ)),
      ← Submodule.span_int_eq_addSubgroupClosure]
    have h1 : (Set.range fun i => (((ab i : ↥N) : ↥Mi) : ℤ × ℤ)) =
        Mi.subtype '' Set.range fun i => ((ab i : ↥N) : ↥Mi) := by
      rw [← Set.range_comp]; rfl
    rw [h1, ← Submodule.map_span, span_range_coe_basis N ab, Submodule.map_comap_subtype,
      inf_eq_right.2 (by exact hLM)]
    rfl
  set x₀ := ((b' (e.symm 0) : ↥Mi) : ℤ × ℤ)
  set x₁ := ((b' (e.symm 1) : ↥Mi) : ℤ × ℤ)
  have hunit (c : ℤ) (y : ℤ × ℤ) (hc : c.natAbs = 1) : c • y = y ∨ c • y = -y := by
    rcases Int.natAbs_eq c with h | h <;> rw [hc] at h <;> simp [h]
  have hthree (c : ℤ) (y : ℤ × ℤ) (hc : c.natAbs = 3) : c • y = 3 • y ∨ c • y = -(3 • y) := by
    rcases Int.natAbs_eq c with h | h <;> rw [hc] at h <;> simp [h]
  have h3' : (a (e.symm 0)).natAbs ∣ 3 := ⟨_, hprod.symm⟩
  rcases (Nat.dvd_prime Nat.prime_three).1 h3' with h0 | h0
  · have h1 : (a (e.symm 1)).natAbs = 3 := by rw [h0, one_mul] at hprod; exact hprod
    refine ⟨x₀, x₁, hMspan, ?_⟩
    rw [hLspan]
    rcases hunit _ x₀ h0 with h | h <;> rcases hthree _ x₁ h1 with h' | h' <;>
      simp only [h, h', closure_pair_neg_left, closure_pair_neg_right]
  · have h1 : (a (e.symm 1)).natAbs = 1 := by
      rw [h0] at hprod; omega
    refine ⟨x₁, x₀, by rw [hMspan, Set.pair_comm], ?_⟩
    rw [hLspan, Set.pair_comm]
    rcases hunit _ x₁ h1 with h | h <;> rcases hthree _ x₀ h0 with h' | h' <;>
      simp only [h, h', closure_pair_neg_left, closure_pair_neg_right]


theorem relIndex_ne_three_of_zero {f₁ : ℤ × ℤ} {L M : AddSubgroup (ℤ × ℤ)}
    (hM : M = AddSubgroup.closure {f₁, 0}) (hL : L = AddSubgroup.closure {f₁, 3 • (0 : ℤ × ℤ)})
    (h3 : L.relIndex M = 3) : False := by
  rw [smul_zero] at hL
  rw [hL, hM, relIndex_self] at h3
  omega

/-- **A chain of `k` steps**, with hypotheses on those steps only
(`SandpileH2Chain.lean`'s `Sandpile.card_torsionBy_chain`). -/
theorem card_torsionBy_chain_of_lt (Q : ℕ → Type*) [∀ i, AddCommGroup (Q i)] (p k : ℕ)
    (f : ∀ i, i < k → (Q (i + 1) →+ Q i)) (hf : ∀ i hi, Function.Surjective (f i hi))
    (hker : ∀ i hi, (f i hi).ker = torsionBy (Q (i + 1)) (p : ℤ))
    (hp : ∀ i, i < k →
      Nat.card (torsionBy (Q (i + 1)) (p : ℤ)) = Nat.card (torsionBy (Q i) (p : ℤ)))
    (j : ℕ) :
    Nat.card (torsionBy (Q k) ((p ^ j : ℕ) : ℤ)) =
      Nat.card (torsionBy (Q 0) (p : ℤ)) ^ min j k *
        Nat.card (torsionBy (Q 0) ((p ^ (j - k) : ℕ) : ℤ)) := by
  have hr : ∀ i ≤ k, Nat.card (torsionBy (Q i) (p : ℤ)) = Nat.card (torsionBy (Q 0) (p : ℤ)) := by
    intro i
    induction i with
    | zero => intro; rfl
    | succ i ih => intro hi; rw [hp i (by omega), ih (by omega)]
  suffices H : ∀ k' ≤ k, ∀ j, Nat.card (torsionBy (Q k') ((p ^ j : ℕ) : ℤ)) =
      Nat.card (torsionBy (Q 0) (p : ℤ)) ^ min j k' *
        Nat.card (torsionBy (Q 0) ((p ^ (j - k') : ℕ) : ℤ)) from H k le_rfl j
  intro k' hk'
  induction k' with
  | zero => intro j; simp
  | succ k' ih =>
    intro j
    cases j with
    | zero => simp only [pow_zero, Nat.zero_sub, Nat.zero_min, mul_one, AddCommGroup.card_torsionBy_one]
    | succ j =>
      rw [pow_succ', AddCommGroup.card_torsionBy_mul_of_ker_eq (f k' (by omega)) (hf k' _)
        (hker k' _), hr (k' + 1) hk', ih (by omega), Nat.succ_sub_succ, Nat.succ_min_succ,
        pow_succ', mul_assoc]

theorem branchOrder_add_two_le_succ {m : ℕ} (hm : 2 ≤ m) :
    branchOrder m + 2 ≤ branchOrder (m + 1) := by
  unfold branchOrder
  rcases Nat.even_or_odd m with h | h
  · have h' : ¬ Even (m + 1) := by rw [Nat.even_add_one]; exact not_not.2 h
    have hd : (m + 1) / 2 = m / 2 := by obtain ⟨k, rfl⟩ := h; omega
    simp only [h, h', ↓reduceIte, hd]
    have : 3 ≤ 3 ^ (m / 2) := by
      calc 3 = 3 ^ 1 := rfl
        _ ≤ 3 ^ (m / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have h' : Even (m + 1) := h.add_one
    have h'' : ¬ Even m := Nat.not_even_iff_odd.2 h
    have hd : (m + 1) / 2 = m / 2 + 1 := by obtain ⟨k, rfl⟩ := h; omega
    simp only [h', h'', ↓reduceIte, hd, pow_succ]
    have : 3 ≤ 3 ^ (m / 2) := by
      calc 3 = 3 ^ 1 := rfl
        _ ≤ 3 ^ (m / 2) := Nat.pow_le_pow_right (by norm_num) (by obtain ⟨k, rfl⟩ := h; omega)
    omega

namespace CurveRing

theorem mem_level_iff {a : ℕ} {x : ℤ × ℤ} : x ∈ level a ↔ ∃ e, mulPiPow a e = x := by
  simp [level]

theorem mulPiPow_succ_apply (a : ℕ) (e : ℤ × ℤ) : mulPiPow (a + 1) e = mulPiPow a (mulPi e) := rfl

theorem mem_level_one_iff {e : ℤ × ℤ} : e ∈ level 1 ↔ (3 : ℤ) ∣ e.1 - e.2 := by
  rw [mem_level_iff]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y.1, ?_⟩
    show (mulPi y).1 - (mulPi y).2 = 3 * y.1
    rw [mulPi_apply]; ring
  · rintro ⟨t, ht⟩
    refine ⟨(t, e.2 + t), ?_⟩
    show mulPi (t, e.2 + t) = e
    rw [mulPi_apply]
    ext <;> dsimp only <;> linarith

theorem mulPiPow_mem_level_succ_iff (a : ℕ) (e : ℤ × ℤ) :
    mulPiPow a e ∈ level (a + 1) ↔ e ∈ level 1 := by
  rw [mem_level_iff, mem_level_iff]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, by rw [mulPiPow_succ_apply] at hy ⊢; exact mulPiPow_injective a hy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩

theorem level_succ_le (a : ℕ) : level (a + 1) ≤ level a := by
  intro x hx
  obtain ⟨y, rfl⟩ := mem_level_iff.1 hx
  exact mem_level_iff.2 ⟨mulPi y, rfl⟩

theorem three_smul_mem_level_succ {a : ℕ} {x : ℤ × ℤ} (hx : x ∈ level a) :
    3 • x ∈ level (a + 1) := by
  obtain ⟨e, rfl⟩ := mem_level_iff.1 hx
  rw [← map_nsmul, mulPiPow_mem_level_succ_iff, mem_level_one_iff]
  exact ⟨e.1 - e.2, by simp; ring⟩

theorem eisensteinVal_eq_of_mem_level {a : ℕ} {x : ℤ × ℤ} (hx : x ∈ level a)
    (hx' : x ∉ level (a + 1)) : eisensteinVal x.1 x.2 = a := by
  obtain ⟨e, rfl⟩ := mem_level_iff.1 hx
  rw [mulPiPow_mem_level_succ_iff, mem_level_one_iff] at hx'
  have he : e ≠ 0 := by rintro rfl; exact hx' (by simp)
  rw [eisensteinVal_mulPiPow a he, eisensteinVal_of_not_dvd hx', zero_add]

theorem le_eisensteinVal_of_mem_level {a : ℕ} {x : ℤ × ℤ} (hx : x ∈ level a) (h0 : x ≠ 0) :
    a ≤ eisensteinVal x.1 x.2 := by
  obtain ⟨e, rfl⟩ := mem_level_iff.1 hx
  have he : e ≠ 0 := by rintro rfl; exact h0 (map_zero _)
  rw [eisensteinVal_mulPiPow a he]; omega

/-- **A good basis for a step of the chain** (pairs §4): `v(f₁) = m` and `f₂ ∈ π^(m+1) O`. -/
theorem exists_good_basis {m : ℕ} {L M L₀ : AddSubgroup (ℤ × ℤ)} (hLM : L ≤ M)
    (h3 : L.relIndex M = 3) (hM : M.index ≠ 0) (hMm : M ≤ level m) (hL₀ : L₀ ≤ L)
    (hx : ∃ x ∈ L₀, x ∉ level (m + 1)) :
    ∃ f₁ f₂ : ℤ × ℤ, M = AddSubgroup.closure {f₁, f₂} ∧ L = AddSubgroup.closure {f₁, 3 • f₂} ∧
      f₁ ∈ level m ∧ f₁ ∉ level (m + 1) ∧ f₂ ∈ level (m + 1) ∧ f₂ ≠ 0 := by
  obtain ⟨f₁, f₂, hMf, hLf⟩ := exists_basis_of_relIndex_eq_three hLM h3 hM
  have hf₁M : f₁ ∈ M := hMf ▸ AddSubgroup.subset_closure (by simp)
  have hf₂M : f₂ ∈ M := hMf ▸ AddSubgroup.subset_closure (by simp)
  have hf₁ : f₁ ∉ level (m + 1) := by
    intro h
    obtain ⟨x, hxL, hx⟩ := hx
    refine hx ?_
    have : L ≤ level (m + 1) := by
      rw [hLf, AddSubgroup.closure_le]
      rintro _ (rfl | rfl)
      · exact h
      · exact three_smul_mem_level_succ (hMm hf₂M)
    exact this (hL₀ hxL)
  obtain ⟨e, he⟩ := mem_level_iff.1 (hMm hf₁M)
  obtain ⟨e', he'⟩ := mem_level_iff.1 (hMm hf₂M)
  have hd : ¬ (3 : ℤ) ∣ e.1 - e.2 := by
    rw [← mem_level_one_iff, ← mulPiPow_mem_level_succ_iff, he]; exact hf₁
  -- change `f₂` by `0`, `f₁` or `−f₁`
  obtain ⟨c, hc⟩ : ∃ c : ℤ, (3 : ℤ) ∣ (e' + c • e).1 - (e' + c • e).2 := by
    set y := e.1 - e.2 with hy
    have hy3 : (3 : ℤ) ∣ (1 - y) * (1 + y) := by
      rcases (by omega : y % 3 = 1 ∨ y % 3 = 2) with h | h
      · exact Dvd.dvd.mul_right (by omega) _
      · exact Dvd.dvd.mul_left (by omega) _
    refine ⟨-((e'.1 - e'.2) * y), ?_⟩
    have : (e' + (-((e'.1 - e'.2) * y)) • e).1 - (e' + (-((e'.1 - e'.2) * y)) • e).2 =
        (e'.1 - e'.2) * ((1 - y) * (1 + y)) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hy]
      ring
    rw [this]; exact Dvd.dvd.mul_left hy3 _
  set g := f₂ + c • f₁
  have hg : g ∈ level (m + 1) := by
    have : g = mulPiPow m (e' + c • e) := by
      simp only [g]; rw [map_add, map_zsmul, he, he']
    rw [this, mulPiPow_mem_level_succ_iff, mem_level_one_iff]
    exact hc
  have hMg : M = AddSubgroup.closure {f₁, g} := by
    rw [hMf]
    exact closure_pair_eq (mem_closure_pair_of_eq c 1 (by simp [g, add_comm]))
      (mem_closure_pair_of_eq (-c) 1 (by simp [g]))
  have hLg : L = AddSubgroup.closure {f₁, 3 • g} := by
    rw [hLf]
    refine closure_pair_eq (mem_closure_pair_of_eq (3 * c) 1 ?_)
      (mem_closure_pair_of_eq (-(3 * c)) 1 ?_)
    · simp only [g]; module
    · simp only [g]; module
  refine ⟨f₁, g, hMg, hLg, hMm hf₁M, hf₁, hg, ?_⟩
  rintro hg0
  rw [hg0] at hMg hLg
  exact relIndex_ne_three_of_zero hMg hLg h3

/-- `step_quotient` for lattices equal to `⟨f₁, f₂⟩` and `⟨f₁, 3f₂⟩`. -/
theorem step_quotient_of_eq {f₁ f₂ : ℤ × ℤ} {L' L : AddSubgroup (ℤ × ℤ)}
    (hL : L = AddSubgroup.closure {f₁, f₂}) (hL' : L' = AddSubgroup.closure {f₁, 3 • f₂})
    (hle : L' ≤ L) (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hv : 2 ≤ eisensteinVal f₁.1 f₁.2)
    (hd : branchOrder (eisensteinVal f₁.1 f₁.2) + 2 ≤ branchOrder (eisensteinVal f₂.1 f₂.2))
    (hI : maximalIdeal CurveRing ≤ (Ideal.span {xp f₁, xp f₂}).radical)
    {n₀ : CurveRing} (hn₀ : n₀ = 1 ∨ n₀ = v) :
    Function.Surjective (quotMap n₀ hle) ∧
      (quotMap n₀ hle).ker = torsionBy (Quot n₀ L') ((3 : ℕ) : ℤ) ∧
      Nat.card (torsionBy (Quot n₀ L') ((3 : ℕ) : ℤ)) =
        Nat.card (torsionBy (Quot n₀ L) ((3 : ℕ) : ℤ)) := by
  subst hL hL'
  exact step_quotient hf₁ hf₂ hv hd hI hn₀

/-- **The chain of pairs §4**: from `π^m O` (`m ≥ 2`) down to a lattice `L` of valuation `m`
with `3^k = [π^m O : L]`, by `k` steps, each a step for the notes and the triads. -/
theorem exists_chain_steps {m k : ℕ} (hm : 2 ≤ m) {L : AddSubgroup (ℤ × ℤ)}
    (hLm : L ≤ level m) (hk : L.relIndex (level m) = 3 ^ k) (hL : L.index ≠ 0)
    (hx : ∃ x ∈ L, x ∉ level (m + 1)) :
    ∃ c : ℕ → AddSubgroup (ℤ × ℤ), c 0 = level m ∧ c k = L ∧
      ∃ hle : ∀ i < k, c (i + 1) ≤ c i, ∀ i (hi : i < k) (n₀ : CurveRing), (n₀ = 1 ∨ n₀ = v) →
        Function.Surjective (quotMap n₀ (hle i hi)) ∧
        (quotMap n₀ (hle i hi)).ker = torsionBy (Quot n₀ (c (i + 1))) ((3 : ℕ) : ℤ) ∧
        Nat.card (torsionBy (Quot n₀ (c (i + 1))) ((3 : ℕ) : ℤ)) =
          Nat.card (torsionBy (Quot n₀ (c i)) ((3 : ℕ) : ℤ)) := by
  obtain ⟨c, hc0, hck, hc⟩ := exists_chain_relIndex_eq_three k hLm hk
  have hcm : ∀ i ≤ k, c i ≤ level m := by
    intro i
    induction i with
    | zero => intro; rw [hc0]
    | succ i ih => intro hi; exact (hc i (by omega)).2.1.trans (ih (by omega))
  have hLc : ∀ i ≤ k, L ≤ c i := by
    intro i hi
    rcases i with _ | i
    · rw [hc0]; exact hLm
    · exact (hc i (by omega)).1
  have hidx : ∀ i ≤ k, (c i).index ≠ 0 := fun i hi h0 =>
    hL (Nat.eq_zero_of_zero_dvd (h0 ▸ AddSubgroup.index_dvd_of_le (hLc i hi)))
  have hgood (i : ℕ) (hi : i < k) := exists_good_basis (hc i hi).2.1 (hc i hi).2.2
    (hidx i (by omega)) (hcm i (by omega)) (hLc (i + 1) (by omega)) hx
  -- the numbers attached to a good basis
  have hnum {f₁ f₂ : ℤ × ℤ} (h₁ : f₁ ∈ level m) (h₁' : f₁ ∉ level (m + 1))
      (h₂ : f₂ ∈ level (m + 1)) (h₂' : f₂ ≠ 0) :
      f₁ ≠ 0 ∧ 2 ≤ eisensteinVal f₁.1 f₁.2 ∧ 1 ≤ eisensteinVal f₂.1 f₂.2 ∧
        branchOrder (eisensteinVal f₁.1 f₁.2) + 2 ≤ branchOrder (eisensteinVal f₂.1 f₂.2) := by
    have hv₁ := eisensteinVal_eq_of_mem_level h₁ h₁'
    have hv₂ := le_eisensteinVal_of_mem_level h₂ h₂'
    refine ⟨fun h => h₁' (h ▸ (level (m + 1)).zero_mem), by omega, by omega, ?_⟩
    rw [hv₁]
    exact (branchOrder_add_two_le_succ hm).trans (branchOrder_mono hv₂)
  -- the ideals stay primary along the chain
  have hprim : ∀ i ≤ k, maximalIdeal CurveRing ≤ (idealOf (c i)).radical := by
    intro i
    induction i with
    | zero => intro; rw [hc0]; exact le_radical_idealOf_level m (by omega)
    | succ i ih =>
      intro hi
      obtain ⟨f₁, f₂, hM, hL', h₁, h₁', h₂, h₂'⟩ := hgood i (by omega)
      obtain ⟨hf₁, hv, hv', hd⟩ := hnum h₁ h₁' h₂ h₂'
      have := ih (by omega)
      rw [hM, idealOf_closure_pair] at this
      rw [hL', idealOf_closure_pair]
      exact (colon_three_eq_xp hf₁ h₂' hv hv' (by omega) this).1
  refine ⟨c, hc0, hck, fun i hi => (hc i hi).2.1, fun i hi n₀ hn₀ => ?_⟩
  obtain ⟨f₁, f₂, hM, hL', h₁, h₁', h₂, h₂'⟩ := hgood i hi
  obtain ⟨hf₁, hv, -, hd⟩ := hnum h₁ h₁' h₂ h₂'
  have hI := hprim i (by omega)
  rw [hM, idealOf_closure_pair] at hI
  exact step_quotient_of_eq hM hL' _ hf₁ h₂' hv hd hI hn₀

/-- **The counts at a lattice of valuation `m ≥ 2`** (pairs §4, Proposition 3 along the chain),
for the notes (`n₀ = 1`) and the triads (`n₀ = v`): with `3^k = [π^m O : L]`,
`|Q_L[3^j]| = |Q_m[3]|^min(j, k) · |Q_m[3^(j−k)]|`, that is, every part of `Q_m` raised by `k`. -/
theorem card_torsionBy_quot_eq {m k : ℕ} (hm : 2 ≤ m) {L : AddSubgroup (ℤ × ℤ)}
    (hLm : L ≤ level m) (hk : L.relIndex (level m) = 3 ^ k) (hL : L.index ≠ 0)
    (hx : ∃ x ∈ L, x ∉ level (m + 1)) {n₀ : CurveRing} (hn₀ : n₀ = 1 ∨ n₀ = v) (j : ℕ) :
    Nat.card (torsionBy (Quot n₀ L) ((3 ^ j : ℕ) : ℤ)) =
      Nat.card (torsionBy (Quot n₀ (level m)) ((3 : ℕ) : ℤ)) ^ min j k *
        Nat.card (torsionBy (Quot n₀ (level m)) ((3 ^ (j - k) : ℕ) : ℤ)) := by
  obtain ⟨c, hc0, hck, hle, hstep⟩ := exists_chain_steps hm hLm hk hL hx
  have := card_torsionBy_chain_of_lt (fun i => Quot n₀ (c i)) 3 k
    (fun i hi => quotMap n₀ (hle i hi)) (fun i hi => (hstep i hi n₀ hn₀).1)
    (fun i hi => (hstep i hi n₀ hn₀).2.1) (fun i hi => (hstep i hi n₀ hn₀).2.2) j
  rw [hc0, hck] at this
  exact this

/-- Counts at `π^m O` of a type `λ` with no part zero give, at `L`, the counts of `λ` raised by
`k`. -/
theorem card_torsionBy_quot_eq_typeCount {m k : ℕ} (hm : 2 ≤ m) {L : AddSubgroup (ℤ × ℤ)}
    (hLm : L ≤ level m) (hk : L.relIndex (level m) = 3 ^ k) (hL : L.index ≠ 0)
    (hx : ∃ x ∈ L, x ∉ level (m + 1)) {n₀ : CurveRing} (hn₀ : n₀ = 1 ∨ n₀ = v)
    {l : Multiset ℕ} (hl : 0 ∉ l)
    (h0 : ∀ j, Nat.card (torsionBy (Quot n₀ (level m)) ((3 ^ j : ℕ) : ℤ)) = typeCount 3 l j)
    (j : ℕ) :
    Nat.card (torsionBy (Quot n₀ L) ((3 ^ j : ℕ) : ℤ)) = typeCount 3 (l.map (· + k)) j := by
  have h1 : Nat.card (torsionBy (Quot n₀ (level m)) ((3 : ℕ) : ℤ)) = 3 ^ Multiset.card l := by
    simpa [typeCount_one hl] using h0 1
  rw [card_torsionBy_quot_eq hm hLm hk hL hx hn₀, h1, h0, typeCount_map_add]

/-- **H₂ for a lattice of valuation `m ≥ 2`, given the torus level `m`**: if the triads' quotient
at `π^m O` has the type of the torus Result, the one at `L` has the type H₂ asks for. -/
theorem card_torsionBy_quot_triads {m k : ℕ} (hm : 2 ≤ m) {L : AddSubgroup (ℤ × ℤ)}
    (hLm : L ≤ level m) (hk : L.relIndex (level m) = 3 ^ k) (hL : L.index ≠ 0)
    (hx : ∃ x ∈ L, x ∉ level (m + 1))
    (h0 : ∀ j, Nat.card (torsionBy (Quot v (level m)) ((3 ^ j : ℕ) : ℤ)) =
      typeCount 3 (triadHead m + torusTail m) j) :
    ∃ t, IsH2Tail (m + k) t ∧ ∀ j,
      Nat.card (torsionBy (Quot v L) ((3 ^ j : ℕ) : ℤ)) = typeCount 3 (triadHead (m + k) + t) j := by
  have hl : 0 ∉ triadHead m + torusTail m :=
    zero_notMem_add_torusTail hm (by simp [triadHead]; omega)
  refine ⟨(torusTail m).map (· + k), isH2Tail_map_add_torusTail hm k, fun j => ?_⟩
  rw [card_torsionBy_quot_eq_typeCount hm hLm hk hL hx (Or.inr rfl) hl h0, Multiset.map_add,
    triadHead_map_add (by omega)]

/-- **The notes**: the same with `noteHead`. -/
theorem card_torsionBy_quot_notes {m k : ℕ} (hm : 2 ≤ m) {L : AddSubgroup (ℤ × ℤ)}
    (hLm : L ≤ level m) (hk : L.relIndex (level m) = 3 ^ k) (hL : L.index ≠ 0)
    (hx : ∃ x ∈ L, x ∉ level (m + 1))
    (h0 : ∀ j, Nat.card (torsionBy (Quot 1 (level m)) ((3 ^ j : ℕ) : ℤ)) =
      typeCount 3 (noteHead m + torusTail m) j) :
    ∃ t, IsH2Tail (m + k) t ∧ ∀ j,
      Nat.card (torsionBy (Quot 1 L) ((3 ^ j : ℕ) : ℤ)) = typeCount 3 (noteHead (m + k) + t) j := by
  have hl : 0 ∉ noteHead m + torusTail m :=
    zero_notMem_add_torusTail hm (by simp [noteHead]; omega)
  refine ⟨(torusTail m).map (· + k), isH2Tail_map_add_torusTail hm k, fun j => ?_⟩
  rw [card_torsionBy_quot_eq_typeCount hm hLm hk hL hx (Or.inl rfl) hl h0, Multiset.map_add,
    noteHead_map_add (by omega)]

end CurveRing

end Sandpile
