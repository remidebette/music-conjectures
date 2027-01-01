module

public import Cui.Triple.Fourier

/-! A number-theoretic interface to the common-complement theorem.
This alternative criterion is independent of the main proof by descent.
No projected spectral pair or tiling is assumed by this interface. -/

@[expose] public section

namespace TriplePriority
open ZMod Finset
variable {N : ℕ} [NeZero N]

/-- Product of the primes attached to the pure zero orders of B.
Each order l^t contributes its prime l once. -/
noncomputable def pureProduct (B : Finset (ZMod N)) : ℕ := by
  classical
  exact (((layers N).filter fun d ↦ decide (mask B d.2 = 0)).map Prod.fst).prod

theorem layers_prod (N : ℕ) [NeZero N] : ((layers N).map Prod.fst).prod = N := by
  have aux (ps : List ℕ) :
      ((ps.flatMap fun l ↦ (List.range (N.factorization l)).map fun j ↦
        (l, (↑(N / l^(j+1)) : ZMod N))).map Prod.fst).prod =
        (ps.map (fun l ↦ l ^ N.factorization l)).prod := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_map,
        List.map_cons, List.prod_cons]
      simp [Function.comp_def, List.map_const']
  rw [layers, aux, Finset.prod_map_toList, ← Nat.prod_primeFactors_pow_factorization (NeZero.ne N)]

theorem pure_mul_free (B : Finset (ZMod N)) :
    pureProduct B * ((freeDigits B).map Prod.fst).prod = N := by
  classical
  have split_prod (ds : List (Digit N)) :
      ((ds.filter fun d ↦ decide (mask B d.2 = 0)).map Prod.fst).prod *
      ((ds.filter fun d ↦ decide (mask B d.2 ≠ 0)).map Prod.fst).prod =
      (ds.map Prod.fst).prod := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      rw [List.map_cons, List.prod_cons, ← ih, List.filter_cons, List.filter_cons]
      by_cases h : mask B d.2 = 0 <;> simp [h, mul_assoc, mul_left_comm]
  exact (split_prod (layers N)).trans (layers_prod N)

theorem step_zero {d : ℕ} (hd : d ∣ N) (x : ℕ) :
    ((↑(N / d) : ZMod N) * ↑x = 0) ↔ d ∣ x := by
  have hk := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hd) (Nat.pos_of_dvd_of_pos hd (NeZero.pos N))
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  exact (show N ∣ N/d * x ↔ N/d * d ∣ N/d * x by rw [Nat.div_mul_cancel hd]).trans
    (Nat.mul_dvd_mul_iff_left hk)

theorem cancels_iff {p j : ℕ} (hp : p.Prime) (hd : p^(j+1) ∣ N) (k : ZMod N) :
    Cancels (p, (↑(N / p^(j+1)) : ZMod N)) k ↔
      p^j ∣ k.val ∧ ¬ p^(j+1) ∣ k.val := by
  have h0 := step_zero hd k.val
  rw [ZMod.natCast_zmod_val] at h0
  have h1 := step_zero hd (p*k.val)
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc,
      mul_comm (↑(N / p^(j+1)) : ZMod N), mul_assoc] at h1
  have he : p^(j+1) ∣ p*k.val ↔ p^j ∣ k.val := by
    rw [pow_succ', Nat.mul_dvd_mul_iff_left hp.pos]
  simp only [Cancels, nsmul_eq_mul, h1, he, ne_eq, h0, and_comm]

/-- A frequency with p-adic valuation j on an axis of depth d has
component order p^(d-j). Its reflected pure order on B is p^(j+1). -/
def ReflectedZero (A B : Finset (ZMod N)) : Prop :=
  ∀ k : ZMod N, k ≠ 0 →
    (∀ p j : ℕ, p.Prime → p^(j+1) ∣ N → p^j ∣ k.val → ¬ p^(j+1) ∣ k.val →
      mask B (↑(N / p^(j+1))) = 0) → mask A k = 0

theorem reflected_of_levels {A B : Finset (ZMod N)} (he : A.card = B.card)
    (h1 : pureProduct B = B.card) (h2 : ReflectedZero A B) :
    ReflectedMasks A B := by
  refine ⟨by rw [he, ← h1, pure_mul_free], ?_⟩
  intro k hk hc
  apply h2 k hk
  intro p j hp hd hj hn
  apply hc (p, (↑(N / p^(j+1)) : ZMod N)) _ ((cancels_iff hp hd k).mpr ⟨hj,hn⟩)
  refine List.mem_flatMap.mpr ⟨p, Finset.mem_toList.mpr (Nat.mem_primeFactors.mpr
    ⟨hp, dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero j)) hd, NeZero.ne _⟩), ?_⟩
  exact List.mem_map.mpr ⟨j, List.mem_range.mpr
    ((hp.pow_dvd_iff_le_factorization (NeZero.ne N)).mp hd), rfl⟩

/-- Conditional end of the proof, with no divisibility assumption on m. -/
theorem common_of_levels (m : ℕ)
    (hs : ∀ A B : Finset (ZMod N), B.card = m → SpectralPair A B →
      pureProduct B = B.card ∧ ReflectedZero A B) : CommonAt N m := by
  apply commonAt_of_reflected
  intro A B hB h
  exact (hs A B hB h).elim (reflected_of_levels h.1)

end TriplePriority
