module

public import MusicConjectures.Paths.FairDihedral
public import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Fair traversals of Cayley graphs by duality

For a finite group `G` and a set `S` of generators, a family of Hamiltonian paths of the Cayley
graph with nonnegative rational weights whose weighted colour counts are proportional to the
sizes of the colours `{g, g⁻¹}` gives a fair traversal: average over the left translations
(`fair_of_cosetPaths`) and clear the denominators. By Farkas' lemma such weights exist exactly
when no weighting of the colours prevents them: **`fair_of_dual`** asks, for every `F` on the
colours with `0 < ∑ |c| F c`, for one Hamiltonian path along which `F` has a positive sum. So the
weights need not be written down.

A Hamiltonian cycle serves as well as a path (`exists_path_of_cycle`): each edge of the cycle is
on all but one of the paths got by removing an edge, so if `F` has a positive sum along the
cycle, it has one along one of these paths.

Farkas' lemma for finitely many linear forms over an ordered field is Tau Ceti's
(`TauCeti.forall_apply_nonpos_iff_exists_sum_smul_add_sum_smul_eq`). Ours (no source): the
statements in Lean and the proofs. Used for the groups of order `pq` (`FairOrderPQ.lean`,
`notes/problems/gillibert-fair-traversal.md`).
-/

@[expose] public section

namespace FairCayley

open Finset

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [Fintype G] in
/-- A path of `M` steps uses a colour at most `M` times. -/
theorem cnt_le (c : Finset G) (p : ℕ → G) (M : ℕ) : cnt c p M ≤ M := by
  rw [cnt, ← card_filter]
  exact (card_filter_le _ _).trans (card_range M).le

/-- **Fair traversals by duality.** If every weighting `F` of the colours of `S` with
`0 < ∑ |c| F c` has a positive sum along some Hamiltonian path of `mulCayley S`, then
`mulCayley S` has a fair traversal. -/
theorem fair_of_dual (S : Finset G) (hγ : ∃ γ ∈ S, γ ≠ 1)
    (h : ∀ F : Finset G → ℚ, 0 < ∑ c ∈ colours S, (c.card : ℚ) * F c →
      ∃ p, IsCosetPath (steps (S : Set G)) ⊤ p ∧
        0 < ∑ c ∈ colours S, (cnt c p (Fintype.card G - 1) : ℚ) * F c) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  classical
  -- the finitely many colour counts of Hamiltonian paths
  let J := {v : colours S → Fin (Fintype.card G) //
    ∃ p, IsCosetPath (steps (S : Set G)) ⊤ p ∧ ∀ c, cnt c.1 p (Fintype.card G - 1) = v c}
  let A : J → Module.Dual ℚ (colours S → ℚ) := fun v =>
    ∑ c, ((v.1 c : ℕ) : ℚ) • LinearMap.proj c
  let B : Empty → Module.Dual ℚ (colours S → ℚ) := Empty.elim
  let C : Module.Dual ℚ (colours S → ℚ) := ∑ c, (c.1.card : ℚ) • LinearMap.proj c
  have hdual : ∀ x, (∀ v, A v x ≤ 0) → (∀ j, B j x = 0) → C x ≤ 0 := by
    intro x hx _
    by_contra hC
    rw [not_le] at hC
    let F : Finset G → ℚ := fun c => if hc : c ∈ colours S then x ⟨c, hc⟩ else 0
    have hF : ∀ c : colours S, F c.1 = x c := fun c => by simp [F, c.2]
    obtain ⟨p, hp, hpos⟩ := h F (by
      rw [← sum_coe_sort]
      simpa [C, LinearMap.sum_apply, hF] using hC)
    have hlt : ∀ c, cnt c p (Fintype.card G - 1) < Fintype.card G := fun c =>
      (cnt_le c p _).trans_lt (Nat.sub_lt Fintype.card_pos one_pos)
    have := hx ⟨fun c => ⟨_, hlt c.1⟩, p, hp, fun c => rfl⟩
    rw [← sum_coe_sort] at hpos
    simp only [A, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul] at this
    simp only [hF] at hpos
    exact absurd hpos (not_lt.2 this)
  obtain ⟨w, hw0, _, hw⟩ :=
    (TauCeti.forall_apply_nonpos_iff_exists_sum_smul_add_sum_smul_eq A B C).1 hdual
  have hval : ∀ c : colours S, ∑ v, w v * ((v.1 c : ℕ) : ℚ) = c.1.card := by
    intro c
    have := LinearMap.congr_fun hw (Pi.single c 1)
    simpa [A, B, C, LinearMap.sum_apply, Pi.single_apply] using this
  choose p hp hpc using fun v : J => v.2
  -- clear denominators
  set D := ∏ v, (w v).den with hD
  have hDpos : 0 < D := prod_pos fun v _ => (w v).den_pos
  choose m hm using fun v => exists_nat_eq_mul (hw0 v) (dvd_prod_of_mem (fun v => (w v).den)
    (mem_univ v))
  rw [← hD] at hm
  have hcount : ∀ γ ∈ S, γ ≠ 1 → ∑ v, m v * (cnt {γ, γ⁻¹} (p v) (Fintype.card G - 1) *
      (3 - ({γ, γ⁻¹} : Finset G).card)) = 2 * D := by
    intro γ hγS hγ1
    have hc : ({γ, γ⁻¹} : Finset G) ∈ colours S := mem_colours.2 ⟨γ, hγS, hγ1, rfl⟩
    have h3 : ((3 - ({γ, γ⁻¹} : Finset G).card : ℕ) : ℚ) * ({γ, γ⁻¹} : Finset G).card = 2 := by
      obtain ⟨h1, h2⟩ := card_colour hc
      interval_cases ({γ, γ⁻¹} : Finset G).card <;> norm_num
    have hq : ((∑ v, m v * (cnt {γ, γ⁻¹} (p v) (Fintype.card G - 1) *
        (3 - ({γ, γ⁻¹} : Finset G).card)) : ℕ) : ℚ) = ((2 * D : ℕ) : ℚ) := by
      rw [Nat.cast_sum]
      have hv := hval ⟨_, hc⟩
      calc ∑ v, ((m v * (cnt {γ, γ⁻¹} (p v) (Fintype.card G - 1) *
            (3 - ({γ, γ⁻¹} : Finset G).card)) : ℕ) : ℚ)
          = ∑ v, D * ((3 - ({γ, γ⁻¹} : Finset G).card : ℕ) : ℚ) *
              (w v * ((v.1 ⟨_, hc⟩ : ℕ) : ℚ)) := by
            refine sum_congr rfl fun v _ => ?_
            rw [Nat.cast_mul, Nat.cast_mul, hm, ← hpc v ⟨_, hc⟩]; ring
        _ = ((2 * D : ℕ) : ℚ) := by
            rw [← mul_sum, hv, Nat.cast_mul]
            linear_combination (D : ℚ) * h3
    exact_mod_cast hq
  obtain ⟨γ, hγS, hγ1⟩ := hγ
  refine fair_of_cosetPaths S p hp m (2 * D) (by omega) ?_ hcount
  by_contra hj
  simp only [not_exists, not_lt, Nat.le_zero] at hj
  have := hcount γ hγS hγ1
  simp only [hj, zero_mul, sum_const_zero] at this
  omega

/-- A closed Hamiltonian walk of the Cayley graph, as a periodic sequence of vertices with steps
in `Γ`. -/
structure IsCosetCycle (Γ : Set G) (c : ℕ → G) : Prop where
  step : ∀ i, (c i)⁻¹ * c (i + 1) ∈ Γ
  per : ∀ i, c (i + Fintype.card G) = c i
  inj : ∀ i < Fintype.card G, ∀ j < Fintype.card G, c i = c j → i = j

/-- Shifting a sum over a period. -/
theorem sum_range_shift {M : Type*} [AddCommMonoid M] {N : ℕ} (g : ℕ → M)
    (hg : ∀ i, g (i + N) = g i) (t : ℕ) : ∑ i ∈ range N, g (i + t) = ∑ i ∈ range N, g i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← ih]
    cases N with
    | zero => rfl
    | succ N =>
      rw [sum_range_succ, sum_range_succ' (fun i => g (i + t))]
      congr 1
      · exact sum_congr rfl fun i _ => by congr 1; ring
      · rw [← hg (0 + t)]; congr 1; ring

omit [DecidableEq G] in
/-- A cycle is injective on every window of `|G|` steps. -/
theorem IsCosetCycle.window {Γ : Set G} {c : ℕ → G} (hc : IsCosetCycle Γ c) (t : ℕ) :
    ∀ i < Fintype.card G, ∀ j < Fintype.card G, c (t + i) = c (t + j) → i = j := by
  have hmod : ∀ k, c (k % Fintype.card G) = c k := by
    intro k
    conv_rhs => rw [← Nat.mod_add_div k (Fintype.card G)]
    induction k / Fintype.card G with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, ← add_assoc, hc.per, ← ih]
  intro i hi j hj h
  rw [← hmod (t + i), ← hmod (t + j)] at h
  have := hc.inj _ (Nat.mod_lt _ Fintype.card_pos) _ (Nat.mod_lt _ Fintype.card_pos) h
  have h' : i ≡ j [MOD Fintype.card G] := Nat.ModEq.add_left_cancel' t this
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h'

/-- **From a cycle to a path.** If a weighting of colours has a positive sum along a Hamiltonian
cycle, it has a positive sum along one of the paths got by removing an edge. -/
theorem exists_path_of_cycle {Γ : Set G} {c : ℕ → G} (hc : IsCosetCycle Γ c)
    (hG : 1 < Fintype.card G) (C : Finset (Finset G)) (F : Finset G → ℚ)
    (hpos : 0 < ∑ x ∈ C, (cnt x c (Fintype.card G) : ℚ) * F x) :
    ∃ p, IsCosetPath Γ ⊤ p ∧ 0 < ∑ x ∈ C, (cnt x p (Fintype.card G - 1) : ℚ) * F x := by
  set N := Fintype.card G with hN
  let p : ℕ → ℕ → G := fun t i => (c t)⁻¹ * c (t + i)
  have hp : ∀ t, IsCosetPath Γ ⊤ (p t) := by
    intro t
    refine ⟨by simp [p], fun i _ => ?_, fun _ _ => Subgroup.mem_top _, ?_⟩
    · have := hc.step (t + i)
      simpa [p, mul_assoc, add_assoc] using this
    · intro i hi j hj h
      rw [card_top] at hi hj
      exact hc.window t i hi j hj (mul_left_cancel h)
  have hsum : ∀ x, ∑ t ∈ range N, cnt x (p t) (N - 1) = (N - 1) * cnt x c N := by
    intro x
    let g : ℕ → ℕ := fun i => if (c i)⁻¹ * c (i + 1) ∈ x then 1 else 0
    have hg : ∀ i, g (i + N) = g i := by
      intro i
      simp only [g]
      rw [show i + N + 1 = (i + 1) + N by ring, hc.per, hc.per]
    have h1 : ∀ t, cnt x (p t) (N - 1) = ∑ i ∈ range (N - 1), g (t + i) := by
      intro t
      simp only [cnt, p, g]
      refine sum_congr rfl fun i _ => ?_
      simp [mul_assoc, add_assoc]
    simp only [h1]
    rw [sum_comm]
    simp only [sum_range_shift g hg]
    simp [cnt, g]
  by_contra hno
  simp only [not_exists, not_and, not_lt] at hno
  have h1 : ∑ t ∈ range N, ∑ x ∈ C, (cnt x (p t) (N - 1) : ℚ) * F x ≤ 0 :=
    sum_nonpos fun t _ => hno _ (hp t)
  rw [sum_comm] at h1
  have h2 : ∑ x ∈ C, ∑ t ∈ range N, (cnt x (p t) (N - 1) : ℚ) * F x =
      ((N - 1 : ℕ) : ℚ) * ∑ x ∈ C, (cnt x c N : ℚ) * F x := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul, ← Nat.cast_sum, hsum, Nat.cast_mul]; ring
  rw [h2] at h1
  have h3 : (0 : ℚ) < ((N - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < N - 1)
  exact absurd (mul_pos h3 hpos) (not_lt.2 h1)

omit [Fintype G] in
/-- The colours containing `g`: only `{g, g⁻¹}`. -/
theorem sum_colours_mem (S : Finset G) (F : Finset G → ℚ) {g : G}
    (hg : ({g, g⁻¹} : Finset G) ∈ colours S) :
    ∑ c ∈ colours S, (if g ∈ c then 1 else 0) * F c = F {g, g⁻¹} := by
  rw [sum_eq_single_of_mem _ hg]
  · simp
  · intro c hc hne
    have : g ∉ c := fun h => hne (by
      obtain ⟨x, -, -, rfl⟩ := mem_colours.1 hc
      exact (pair_eq_of_mem h).symm)
    simp [this]

end FairCayley
