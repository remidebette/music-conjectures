module

public import MusicConjectures.Paths.FairOrderPQConj
public import MusicConjectures.Paths.ManyStepsDual

/-!
# Fair traversals for `≥ 54` classes in `N` and one class on the line (dual reduction)

Connects `ManyStepsDual.many_steps_dual_nonpos` to `IsPQ.fair_of_ker_nonpos` (`FairOrderPQConj.lean`):
for a non-abelian group `G` of order `p q` (`q < p` odd primes, `q ≥ 5`, `p ≥ 218`) and a generating
set `S` with at least `54` colour classes in the kernel `N` and exactly one colour class `c` outside
`N`, `mulCayley S` has a fair traversal as soon as every `10`-element subset of `kerColours φ S`
contains a pair `u, v` admitting a Hamiltonian path using only `{u, v, c}` with at least `β` edges
of `c`, where `63 * β ≥ (q - 1) * (2 * p - 57)`.

Ours (no source): the Lean wiring.
-/

@[expose] public section

namespace FairOrderPQManySteps

open Finset SimpleGraph FairCayley FairOrderPQ ManyStepsDual

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ}
  {φ : G →* Multiplicative (ZMod q)} [hq : Fact q.Prime]

/-- **Dual reduction for `≥ 54` classes in `N` and one class `{c}` outside `N`.**
Combines `IsPQ.fair_of_ker_nonpos`, `IsPQ.path_ker_nonpos`, and `ManyStepsDual.many_steps_dual_nonpos`. -/
theorem IsPQ.fair_of_many_steps_boards (h : IsPQ p q φ) (hp : p.Prime)
    (hp218 : 218 ≤ p) (hq5 : 5 ≤ q)
    (S : Finset G) {c : Finset G} (hc_eq : outColours φ S = {c})
    (hA54 : 54 ≤ (kerColours φ S).card)
    (β : ℕ) (hβ : (q - 1) * (2 * p - 57) ≤ 63 * β)
    (hboard : ∀ T : Finset (Finset G), T ⊆ kerColours φ S → T.card = 10 →
      ∃ u ∈ T, ∃ v ∈ T, ∃ w : ℕ → G,
        IsCosetPath (steps (S : Set G)) ⊤ w ∧
        β ≤ cnt c w (p * q - 1) ∧
        (∀ x ∈ colours S, x ≠ u → x ≠ v → x ≠ c → cnt x w (p * q - 1) = 0) ∧
        (if u = v then cnt u w (p * q - 1) + cnt c w (p * q - 1)
         else cnt u w (p * q - 1) + cnt v w (p * q - 1) + cnt c w (p * q - 1)) = p * q - 1) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  classical
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have hself : ∀ g : G, g ∈ ({g, g⁻¹} : Finset G) := fun g => mem_insert_self _ _
  have hc_mem : c ∈ outColours φ S := by rw [hc_eq]; exact mem_singleton_self c
  have hOS : outColours φ S ⊆ colours S := outColours_subset
  have hMS : kerColours φ S ⊆ colours S := kerColours_subset
  obtain ⟨s, hsS, -, hs_eq⟩ := mem_colours.1 (hOS hc_mem)
  have hs_step : s ∈ steps (S : Set G) := mem_steps_of_mem_colour (hOS hc_mem) (hs_eq ▸ hself s)
  have hs_out : φ s ≠ 1 := map_ne_one_of_mem hc_mem (hs_eq ▸ hself s)
  have hM_ne : (kerColours φ S).Nonempty := card_pos.1 (by omega)
  obtain ⟨m0, hm0⟩ := hM_ne
  obtain ⟨n0, hn0S, hn0_ne1, hn0_eq⟩ := mem_colours.1 (hMS hm0)
  have hn0_ker : φ n0 = 1 := map_eq_one_of_mem hm0 (hn0_eq ▸ hself n0)
  refine h.fair_of_ker_nonpos hp hp2 hq2 S ⟨s, hsS, hs_out⟩ ⟨n0, hn0S, hn0_ker, hn0_ne1⟩ ?_
  intro F hno hneg _hY
  have hMcard := h.card_kerColours (S := S) hp hp2 hq2
  let M := kerColours φ S
  have hqR : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
  have hpR : (218 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp218
  have hAp : 2 * (Fintype.card M : ℝ) ≤ (p : ℝ) - 1 := by
    have : 2 * M.card + 1 ≤ p := hMcard
    rw [Fintype.card_coe]
    have : (2 * M.card + 1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
    linarith
  have hβR : ((q : ℝ) - 1) * (2 * (p : ℝ) - 57) ≤ 63 * (β : ℝ) := by
    have : (((q - 1) * (2 * p - 57) : ℕ) : ℝ) ≤ ((63 * β : ℕ) : ℝ) := by exact_mod_cast hβ
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul,
        Nat.cast_mul] at this
    push_cast at this; linarith
  let FR : M → ℝ := fun u => (F u.1 : ℝ)
  let YR : ℝ := (F c : ℝ)
  have hlevel : ∀ u : M, (q : ℝ) * ((p : ℝ) - 1) * FR u + ((q : ℝ) - 1) * YR ≤ 0 := by
    intro u
    obtain ⟨n, -, -, hn_eq⟩ := mem_colours.1 (hMS u.2)
    have hq_ineq := h.path_ker_nonpos hp hno
      (mem_steps_of_mem_colour (hMS u.2) (hn_eq ▸ hself n))
      (map_eq_one_of_mem u.2 (hn_eq ▸ hself n))
      hs_step hs_out
    rw [← hn_eq, ← hs_eq] at hq_ineq
    have hR' : ((((q : ℚ) * ((p : ℚ) - 1) * F u.1 + ((q : ℚ) - 1) * F c) : ℚ) : ℝ) ≤ 0 :=
      (Rat.cast_nonpos (K := ℝ)).mpr hq_ineq
    push_cast at hR'
    simpa [FR, YR] using hR'
  have hbd : ∀ S' : Finset M, S'.card = 10 →
      ∃ u ∈ S', ∃ v ∈ S',
        ((p : ℝ) * (q : ℝ) - 1 - (β : ℝ)) * min (FR u) (FR v) + (β : ℝ) * YR ≤ 0 := by
    intro S' hS'
    let T : Finset (Finset G) := S'.image Subtype.val
    have hTsub : T ⊆ M := fun x hx => by
      obtain ⟨u, _, rfl⟩ := mem_image.1 hx; exact u.2
    have hTcard : T.card = 10 := by
      rw [card_image_of_injective _ Subtype.val_injective, hS']
    obtain ⟨u0, hu0T, v0, hv0T, w, hw, hβw, hzero, htot⟩ := hboard T hTsub hTcard
    obtain ⟨u, huS', rfl⟩ := mem_image.1 hu0T
    obtain ⟨v, hvS', rfl⟩ := mem_image.1 hv0T
    refine ⟨u, huS', v, hvS', ?_⟩
    have hpath := hno w hw
    rw [h.card] at hpath
    have hsum_eq : ∑ x ∈ colours S, (cnt x w (p * q - 1) : ℚ) * F x =
        (if u.1 = v.1 then (cnt u.1 w (p * q - 1) : ℚ) * F u.1
         else (cnt u.1 w (p * q - 1) : ℚ) * F u.1 + (cnt v.1 w (p * q - 1) : ℚ) * F v.1) +
        (cnt c w (p * q - 1) : ℚ) * F c := by
      have hsub : ({u.1, v.1, c} : Finset (Finset G)) ⊆ colours S := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hMS u.2
        · exact hMS v.2
        · exact hOS hc_mem
      have huc : u.1 ≠ c := fun h1 => by
        have := map_eq_one_of_mem u.2 (h1 ▸ (hs_eq ▸ hself s)); exact hs_out this
      have hvc : v.1 ≠ c := fun h1 => by
        have := map_eq_one_of_mem v.2 (h1 ▸ (hs_eq ▸ hself s)); exact hs_out this
      rw [← sum_subset hsub fun x hx hxn => by
        simp only [mem_insert, mem_singleton, not_or] at hxn
        rw [hzero x hx hxn.1 hxn.2.1 hxn.2.2]; simp]
      by_cases huv : u.1 = v.1
      · simp only [huv, ↓reduceIte, insert_idem]
        rw [sum_insert (by simp [hvc]), sum_singleton]
      · simp only [huv, ↓reduceIte]
        rw [sum_insert (by simp [huv, huc]), sum_insert (by simp [hvc]), sum_singleton]
        ring
    rw [hsum_eq] at hpath
    have hcc_ge : (β : ℝ) ≤ (cnt c w (p * q - 1) : ℝ) := by exact_mod_cast hβw
    have hYR_pos : 0 < YR := by
      rw [hc_eq, sum_singleton] at _hY
      simpa [YR] using (Rat.cast_pos (K := ℝ)).mpr _hY
    have hmin_le0 : min (FR u) (FR v) ≤ 0 :=
      (min_le_left _ _).trans (by simpa [FR] using (Rat.cast_nonpos (K := ℝ)).mpr (hneg u.1 u.2))
    have hdiff_nn : 0 ≤ (cnt c w (p * q - 1) : ℝ) - (β : ℝ) := by linarith
    have hkey : ((p : ℝ) * (q : ℝ) - 1 - (β : ℝ)) * min (FR u) (FR v) + (β : ℝ) * YR ≤
        ((p : ℝ) * (q : ℝ) - 1 - (cnt c w (p * q - 1) : ℝ)) * min (FR u) (FR v) +
        (cnt c w (p * q - 1) : ℝ) * YR := by
      have : ((p : ℝ) * (q : ℝ) - 1 - (cnt c w (p * q - 1) : ℝ)) * min (FR u) (FR v) +
          (cnt c w (p * q - 1) : ℝ) * YR -
          (((p : ℝ) * (q : ℝ) - 1 - (β : ℝ)) * min (FR u) (FR v) + (β : ℝ) * YR) =
          ((cnt c w (p * q - 1) : ℝ) - (β : ℝ)) * (YR - min (FR u) (FR v)) := by ring
      have : 0 ≤ ((cnt c w (p * q - 1) : ℝ) - (β : ℝ)) * (YR - min (FR u) (FR v)) :=
        mul_nonneg hdiff_nn (by linarith)
      linarith
    have hbound_c : ((p : ℝ) * (q : ℝ) - 1 - (cnt c w (p * q - 1) : ℝ)) * min (FR u) (FR v) +
        (cnt c w (p * q - 1) : ℝ) * YR ≤ 0 := by
      by_cases huv : u.1 = v.1
      · have heq_sub : u = v := Subtype.ext huv
        subst heq_sub
        simp only [↓reduceIte] at hpath
        have hR : (cnt u.1 w (p * q - 1) : ℝ) * FR u + (cnt c w (p * q - 1) : ℝ) * YR ≤ 0 := by
          have h' : (((cnt u.1 w (p * q - 1) : ℚ) * F u.1 +
              (cnt c w (p * q - 1) : ℚ) * F c : ℚ) : ℝ) ≤ 0 :=
            (Rat.cast_nonpos (K := ℝ)).mpr hpath
          push_cast at h'; simpa [FR, YR] using h'
        have htot_eq : (cnt u.1 w (p * q - 1) : ℝ) + (cnt c w (p * q - 1) : ℝ) =
            (p : ℝ) * (q : ℝ) - 1 := by
          simp only [↓reduceIte] at htot
          have : ((cnt u.1 w (p * q - 1) + cnt c w (p * q - 1) : ℕ) : ℝ) =
              ((p * q - 1 : ℕ) : ℝ) := by exact_mod_cast htot
          rw [Nat.cast_sub (by nlinarith : 1 ≤ p * q)] at this
          push_cast at this; exact this
        have : (p : ℝ) * (q : ℝ) - 1 - (cnt c w (p * q - 1) : ℝ) =
            (cnt u.1 w (p * q - 1) : ℝ) := by linarith
        simpa [this, min_self] using hR
      · simp only [huv, ↓reduceIte] at hpath
        have hR : (cnt u.1 w (p * q - 1) : ℝ) * FR u +
            (cnt v.1 w (p * q - 1) : ℝ) * FR v +
            (cnt c w (p * q - 1) : ℝ) * YR ≤ 0 := by
          have h' : (((cnt u.1 w (p * q - 1) : ℚ) * F u.1 +
              (cnt v.1 w (p * q - 1) : ℚ) * F v.1 +
              (cnt c w (p * q - 1) : ℚ) * F c : ℚ) : ℝ) ≤ 0 := by
            exact_mod_cast hpath
          push_cast at h'
          simpa [FR, YR] using h'
        have hcu_nn : (0 : ℝ) ≤ (cnt u.1 w (p * q - 1) : ℝ) := Nat.cast_nonneg _
        have hcv_nn : (0 : ℝ) ≤ (cnt v.1 w (p * q - 1) : ℝ) := Nat.cast_nonneg _
        have htotR : (cnt u.1 w (p * q - 1) : ℝ) + (cnt v.1 w (p * q - 1) : ℝ) +
            (cnt c w (p * q - 1) : ℝ) = (p : ℝ) * (q : ℝ) - 1 := by
          simp only [huv, ↓reduceIte] at htot
          have : ((cnt u.1 w (p * q - 1) + cnt v.1 w (p * q - 1) + cnt c w (p * q - 1) : ℕ) : ℝ) =
              ((p * q - 1 : ℕ) : ℝ) := by exact_mod_cast htot
          rw [Nat.cast_sub (by nlinarith : 1 ≤ p * q)] at this
          push_cast at this; exact this
        have hmin_le : ((p : ℝ) * (q : ℝ) - 1 - (cnt c w (p * q - 1) : ℝ)) * min (FR u) (FR v) ≤
            (cnt u.1 w (p * q - 1) : ℝ) * FR u + (cnt v.1 w (p * q - 1) : ℝ) * FR v := by
          have heq : (p : ℝ) * (q : ℝ) - 1 - (cnt c w (p * q - 1) : ℝ) =
              (cnt u.1 w (p * q - 1) : ℝ) + (cnt v.1 w (p * q - 1) : ℝ) := by linarith
          rw [heq, add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hcu_nn)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hcv_nn)
        linarith
    linarith
  have hmainR : (∑ u : M, FR u) + YR ≤ 0 :=
    many_steps_dual_nonpos hpR hqR (by rw [Fintype.card_coe]; exact hA54) hAp hβR FR YR hlevel hbd
  have hsum_eq : (∑ u : M, FR u) = ((∑ m ∈ M, F m : ℚ) : ℝ) := by
    simp only [FR, Rat.cast_sum]
    exact Finset.sum_coe_sort M (fun m => (F m : ℝ))
  rw [hsum_eq] at hmainR
  rw [hc_eq, sum_singleton]
  have : ((∑ m ∈ M, F m + F c : ℚ) : ℝ) ≤ 0 := by
    push_cast; simpa [YR] using hmainR
  exact_mod_cast this

end FairOrderPQManySteps
