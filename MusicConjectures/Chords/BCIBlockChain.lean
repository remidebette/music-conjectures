module

public import MusicConjectures.Chords.BCICyclicStep
public import MusicConjectures.Chords.BCITelescoping

/-!
# The chain of block systems, from the cyclic step

Let `p 0, …, p (n - 1)` be numbers of which each `p l` with `l > 0` is the largest prime of
`p 0 ⋯ p l`, and let `c` and `c'` be two full cycles of `p 0 ⋯ p (n - 1)` points in a group `H`. The
orbits of the powers `c ^ (p 0 ⋯ p (i - 1))` (`cnt p i`) are the *block systems* of `c`.

`exists_chain`: given the step for the smaller partial products, in the groups met on the way, and
the first step in `H`, a
conjugation of `c'` in `H` makes all the block systems of `c'` equal to those of `c`. The proof
takes one prime at a time, from the largest, in the quotient by the blocks found so far.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

variable {n : ℕ} {p : Fin n → ℕ}

theorem cnt_zero : cnt p 0 = 1 := by simp [cnt]

theorem cnt_succ (l : Fin n) : cnt p (l + 1) = cnt p l * p l := by
  have : (Finset.univ.filter fun j : Fin n => j.val < l.val + 1) =
      insert l (Finset.univ.filter fun j : Fin n => j.val < l.val) := by
    ext j
    simp [Fin.ext_iff]
    omega
  rw [cnt, this, Finset.prod_insert (by simp), mul_comm, cnt]

theorem cnt_dvd {i j : ℕ} (hij : i ≤ j) : cnt p i ∣ cnt p j :=
  Finset.prod_dvd_prod_of_subset _ _ _ fun l hl => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    omega

theorem cnt_eq_prod {i : ℕ} (hi : n ≤ i) : cnt p i = ∏ j, p j := by
  rw [cnt, Finset.filter_true_of_mem fun j _ => j.2.trans_le hi]

theorem cnt_dvd_last (i : ℕ) : cnt p i ∣ cnt p n :=
  Finset.prod_dvd_prod_of_subset _ _ _ fun l hl => by simp

/-- **The chain of block systems.** The step is asked for the groups met on the way: those of the
elements of `H` that keep the orbits of `c ^ cnt p i`, seen on these orbits, when they hold `c` and
a conjugate of `c'`. -/
theorem exists_chain (hmax : ∀ l : Fin n, 0 < l.val → IsMaxPrime (p l) (cnt p (l + 1)))
    {X : Type} [Finite X]
    {H : Subgroup (Equiv.Perm X)} {c c' : Equiv.Perm X} (h : IsFullCycle (cnt p n) c)
    (h' : IsFullCycle (cnt p n) c') (hc : c ∈ H) (hc' : c' ∈ H)
    (hstep : ∀ i < n, 1 < i → ∀ K ≤ H, c ∈ K → (∃ g ∈ H, g * c' * g⁻¹ ∈ K) →
      K ≤ orbKeep (c ^ cnt p i) → StepIn (cnt p i)
        ((K.subgroupOf (orbKeep (c ^ cnt p i))).map (orbMap (c ^ cnt p i))))
    (htop : 1 < n → Aligned H c c' (cnt p (n - 1))) :
    ∃ g ∈ H, ∀ i x y,
      (c ^ cnt p i).SameCycle x y ↔ ((g * c' * g⁻¹) ^ cnt p i).SameCycle x y := by
  have hlast : ∀ g : Equiv.Perm X, ∀ i, n ≤ i → ∀ x y,
      (c ^ cnt p i).SameCycle x y ↔ ((g * c' * g⁻¹) ^ cnt p i).SameCycle x y := fun g i hi x y => by
    rw [cnt_eq_prod hi, ← cnt_eq_prod le_rfl, h.pow_eq_one, (h'.conj_by g).pow_eq_one]
  have main : ∀ k < n, ∃ g ∈ H, ∀ i, n - k ≤ i → ∀ x y,
      (c ^ cnt p i).SameCycle x y ↔ ((g * c' * g⁻¹) ^ cnt p i).SameCycle x y := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨1, one_mem _, hlast 1⟩
    | succ k ih =>
      intro hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · -- the first step
        obtain ⟨g, hg, hgt⟩ := htop (by omega)
        refine ⟨g, hg, fun i hi => ?_⟩
        rcases eq_or_lt_of_le hi with h3 | h3
        · rw [← h3]; exact hgt
        · exact hlast g i (by omega)
      obtain ⟨g, hg, hi⟩ := ih (by omega)
      let l : Fin n := ⟨n - (k + 1), by omega⟩
      have hl : (l : ℕ) + 1 = n - k := by simp only [l]; omega
      have hℓ := hmax l (by simp only [l]; omega)
      -- the group that keeps the block systems found before
      let K : Subgroup (Equiv.Perm X) :=
        H ⊓ ⨅ i : {i // n - k ≤ i}, orbKeep (c ^ cnt p i)
      have hK : ∀ {f}, f ∈ K ↔ f ∈ H ∧ ∀ i, n - k ≤ i → f ∈ orbKeep (c ^ cnt p i) := by
        simp [K, Subgroup.mem_inf, Subgroup.mem_iInf]
      have hcK : c ∈ K := hK.2 ⟨hc, fun i _ => mem_orbKeep_pow c _⟩
      have hρK : g * c' * g⁻¹ ∈ K := hK.2 ⟨conj_mem_of_mem hg hc', fun i h3 => by
        rw [orbKeep_congr (hi i h3)]; exact mem_orbKeep_pow _ _⟩
      obtain ⟨δ, hδ, h3⟩ := (exists_step_quotient h (h'.conj_by g) hcK hρK (cnt_dvd l.2)
        (hstep (l + 1) (by omega) (by omega) K inf_le_left hcK ⟨g, hg, hρK⟩
          fun f hf => (hK.1 hf).2 _ hl.ge) (hi _ hl.ge)
        (fun f hf => (hK.1 hf).2 _ hl.ge) hℓ)
      rw [cnt_succ, Nat.mul_div_cancel _ hℓ.prime.pos] at h3
      refine ⟨δ * g, mul_mem (hK.1 hδ).1 hg, fun i hil x y => ?_⟩
      rw [show δ * g * c' * (δ * g)⁻¹ = δ * (g * c' * g⁻¹) * δ⁻¹ by simp [mul_assoc]]
      rcases eq_or_lt_of_le hil with h4 | h4
      · obtain rfl : i = l := h4.symm
        exact h3 x y
      · rw [conj_pow, sameCycle_conj, ← hi i (by omega)]
        exact inv_mem ((hK.1 hδ).2 i (by omega)) x y
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, one_mem _, fun i => hlast 1 i (Nat.zero_le i)⟩
  obtain ⟨g, hg, hi⟩ := main (n - 1) (by omega)
  refine ⟨g, hg, fun i x y => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [cnt_zero, pow_one, pow_one]
    exact iff_of_true (h.trans x y) ((h'.conj_by g).trans x y)
  · exact hi i (by omega) x y

end OrbitCover.Squarefree
