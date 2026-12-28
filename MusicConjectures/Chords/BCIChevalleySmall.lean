module

public import MusicConjectures.Chords.BCIChevalleyFamily
public import MusicConjectures.Chords.BCIChevalleyOrder
public import MusicConjectures.Chords.BCIOrders

/-!
# The groups `D₄(2)`, `G₂(3)`, `G₂(4)`, `F₄(2)` and `F₄(4)`

The general argument of `BCIChevalleyFamily.lean` does not cover these groups. The section "Small
fields, by the orders" of `notes/problems/bci-lie-type-argument.md` does: a prime `r` that divides
the order once only, larger than `q` and than the rank, is not the order of an automorphism that
preserves the Sylow subgroup `U` (`TitsSystem.RootGroups.mulAut_eq_one`), so
`simplePrimeOnce_of_orders` applies (`ChevalleyDatum.simplePrimeOnce_of_countSum`).

| group | primes `r` | numbers `n` left |
|---|---|---|
| `D₄(2)` | 7 | 10, 15 |
| `G₂(3)` | 7, 13 | |
| `G₂(4)` | 7, 13 | 15 |
| `F₄(2)` | 13, 17 | 21, 28, 35, 105 |
| `F₄(4)` | 241, 257 | 273, 442 |

For the odd `n`, and for 442, the general argument applies (`simplePrimeOnce_of_not_dvd`,
`simplePrimeOnce_of_not_four_dvd`). For 10 and 28, an element of order 7, or 17, is a cycle, and the
theorem of Jordan applies (`simplePrimeOnce_of_prime_dvd_card`).
-/

@[expose] public section

namespace TauCeti

namespace TitsSystem.RootGroups

variable {G : Type*} [Group G] {T : TitsSystem G} {p q : ℕ} (R : T.RootGroups p q)

include R in
/-- The normaliser of `U` is `B`. -/
theorem normalizer_U (hq : 1 < q) : Subgroup.normalizer (R.U : Set G) = T.subgroupB := by
  have hB : T.subgroupB ≤ Subgroup.normalizer (R.U : Set G) := fun b hb =>
    Subgroup.mem_normalizer_iff.2 fun x => ⟨fun hx => R.conj_mem_U hb hx, fun hx => by
      have := R.conj_mem_U (inv_mem hb) hx
      simpa [mul_assoc] using this⟩
  rw [← T.standardParabolic_eq_of_subgroupB_le hB]
  refine Eq.trans (congrArg _ ?_) T.standardParabolic_empty
  refine Set.eq_empty_iff_forall_notMem.2 fun i hi => ?_
  obtain ⟨n, hn⟩ := exists_rep (T := T) (i : T.WeylGroup)
  have hX : 1 < Nat.card (R.X i) := hq.trans_le (R.le_card_X i)
  have : Finite (R.X i) := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial (R.X i) := Finite.one_lt_card_iff_nontrivial.1 hX
  obtain ⟨x, hx⟩ := exists_ne (1 : R.X i)
  have h1 := R.simple_conj_mem_bruhatCell hn x.2 fun h => hx (Subtype.ext h)
  have h2 : (x : G) ∈ R.U := R.part_univ ▸ R.X_le_part (Set.mem_univ i) x.2
  have h3 := R.U_le ((Subgroup.mem_normalizer_iff.1 (hi (mem_bruhatCell_of_mk hn)) x).1 h2)
  have h4 := T.eq_of_mem_bruhatCell_of_mem (T.bruhatCell_one.ge h3) h1
  have h5 := T.coxeterSystem.length_simple i
  rw [T.coxeterSystem_simple, ← h4, T.coxeterSystem.length_one] at h5
  omega

end TitsSystem.RootGroups

namespace DynkinType.ChevalleyDatum

open OrbitCover.Squarefree

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht) {K : Type} [Field K] [Finite K]
  {p f : ℕ} [Fact p.Prime]

/-- **The statement on a Chevalley group from its order**, if its centre is trivial. The order
divides `N = s q ^ a (q - 1) ^ l`, where `s` is the sum of the `q ^ ℓ(w)` over the Weyl group. -/
theorem simplePrimeOnce_of_countSum (hK : Nat.card K = p ^ f) (hf : f ≠ 0) (hr : 0 < t.rank)
    (hZ : Subgroup.center (D.elementarySubgroup K) = ⊥) {m s N : ℕ} (hs0 : s ≠ 0)
    (hs : CoxeterSystem.countSum t.cartanMatrix (fun _ => Nat.card K) m
      [(List.replicate t.rank 1, 1)] 0 = some s)
    (hN : s * (Nat.card K ^ (t.numRoots / 2) * (Nat.card K - 1) ^ t.rank) = N) {P l : List ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ∣ s ∧ t.rank < r ∧ Nat.card K < r ∧ ¬ r ^ 2 ∣ N)
    (hl : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ N → q ∈ P ∨ q ∈ l) {n : ℕ} (hn : AlmostSquarefree n)
    (H : ∀ k ∈ (almostSquarefreeList l).filter fun k => k ≠ 1 ∧ ∀ r ∈ P, r ≤ (k - 1).gcd N,
      k = n → SimplePrimeOnce (D.elementarySubgroup K) k) :
    SimplePrimeOnce (D.elementarySubgroup K) n := by
  have hp : p.Prime := Fact.out
  have hq : 1 < p ^ f := Nat.one_lt_pow hf hp.one_lt
  set R := D.rootGroups K hK with hR
  have : Finite (D.elementaryTitsSystem K).simple :=
    Finite.of_injective _ (D.simpleNode_bijective K).1
  have hcard := D.natCard_elementarySubgroup_eq hK hs
  have : Nontrivial (D.elementarySubgroup K) := by
    let i := (Equiv.ofBijective _ (D.simpleNode_bijective K)).symm ⟨0, hr⟩
    have h1 : 1 < Nat.card (R.X i) := hq.trans_le (R.le_card_X i)
    have := Finite.one_lt_card_iff_nontrivial.1 h1
    exact (R.X i).subtype_injective.nontrivial
  let Q : Sylow p (D.elementarySubgroup K) :=
    IsPGroup.toSylow R.isPGroup (D.not_dvd_index_rootGroups_U K hK hf)
  refine simplePrimeOnce_of_orders (N := N) ?_ ?_ (P := P) (fun r hr => ?_) hl Q
    (fun r hr φ hφ hφQ => ?_) hn H
  · rw [← hN]
    have := Nat.sub_ne_zero_of_lt hq
    rw [hK]
    exact mul_ne_zero hs0 (mul_ne_zero (pow_ne_zero _ (by omega)) (pow_ne_zero _ this))
  · rw [hcard, ← hN]
    exact mul_dvd_mul_left s (D.natCard_subgroupB_dvd hK)
  · obtain ⟨h1, h2, -, -, h3⟩ := hP r hr
    exact ⟨h1, hcard ▸ h2.mul_right _, h3⟩
  · obtain ⟨h1, -, h2, h3, -⟩ := hP r hr
    refine R.mulAut_eq_one (D.normalCore_elementaryTitsSystem_subgroupB hZ) h1 ?_
      (fun i => ?_) hφ ?_
    · rwa [Nat.card_congr (Equiv.ofBijective _ (D.simpleNode_bijective K)), Nat.card_fin]
    · rwa [D.natCard_rootGroups_X hK]
    · -- `φ` preserves the normaliser of `U`
      have hφU : R.U.map φ.toMonoidHom = R.U := by
        refine Subgroup.eq_of_le_of_card_ge (Subgroup.map_le_iff_le_comap.2 hφQ) ?_
        rw [Subgroup.card_map_of_injective φ.injective]
      intro x hx
      rw [← R.normalizer_U hq, Subgroup.mem_normalizer_iff] at hx ⊢
      intro y
      obtain ⟨z, rfl⟩ := φ.surjective y
      have hU : ∀ z, φ z ∈ R.U ↔ z ∈ R.U := fun z => by
        refine ⟨fun h => ?_, fun h => hφQ z h⟩
        rw [← hφU] at h
        obtain ⟨y, hy, hyx⟩ := h
        exact φ.injective hyx ▸ hy
      change φ z ∈ R.U ↔ φ x * φ z * (φ x)⁻¹ ∈ R.U
      rw [← map_inv, ← map_mul, ← map_mul, hU, hU]
      exact hx z

/-- If 4 does not divide `n`, the general argument gives the statement for `q = 4`. -/
theorem simplePrimeOnce_of_not_four_dvd (hK : Nat.card K = 2 ^ 2) (hA : ∀ n, t ≠ A n)
    (hr : 1 < t.rank) [Nontrivial (D.elementarySubgroup K)] {n : ℕ} (hn : ¬ 4 ∣ n) :
    SimplePrimeOnce (D.elementarySubgroup K) n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine simplePrimeOnce_of_forall_equalOrbits (MonoidHom.id _) Function.surjective_id
    fun hX hor => D.exists_stabilizer_eq_top hK two_ne_zero hA hr (e := 1) (by norm_num) ?_
      (by rwa [hX]) hor
  intro L i hi hL
  interval_cases i
  · exact D.V_le_of_relIndex_eq_one hK (by simpa using hL)
  · exact D.V_le_of_relIndex_eq_prime hK (by norm_num) (fun _ => by norm_num) (by simpa using hL)

/-- If `p` does not divide `n`, the general argument gives the statement for each `q`. -/
theorem simplePrimeOnce_of_not_dvd (hK : Nat.card K = p ^ f) (hf : f ≠ 0) (hA : ∀ n, t ≠ A n)
    (hr : 1 < t.rank) [Nontrivial (D.elementarySubgroup K)] {n : ℕ} (hn : ¬ p ∣ n) :
    SimplePrimeOnce (D.elementarySubgroup K) n := by
  refine simplePrimeOnce_of_forall_equalOrbits (MonoidHom.id _) Function.surjective_id
    fun hX hor => D.exists_stabilizer_eq_top hK hf hA hr (e := 0)
      (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.zero_le f)) ?_
      (by rwa [hX, zero_add, pow_one]) hor
  intro L i hi hL
  obtain rfl : i = 0 := by omega
  exact D.V_le_of_relIndex_eq_one hK (by simpa using hL)

/-- **The statement on `D₄(2)`.** -/
theorem simplePrimeOnce_D4_two {ht : (DynkinType.D 4).Valid} (D : ChevalleyDatum (.D 4) ht)
    (hK : Nat.card K = 2) {n : ℕ}
    (hn : AlmostSquarefree n) : SimplePrimeOnce (D.elementarySubgroup K) n := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hK' : Nat.card K = 2 ^ 1 := by rw [hK]; norm_num
  have hs : CoxeterSystem.countSum (DynkinType.D 4).cartanMatrix (fun _ => Nat.card K) 20
      [(List.replicate (DynkinType.D 4).rank 1, 1)] 0 = some 42525 := by
    rw [hK, cartanMatrix_D]
    change CoxeterSystem.countSum (r := 4) _ _ _ _ _ = _
    decide +kernel
  have hcard := D.natCard_elementarySubgroup_eq hK' hs
  have hdvd : ∀ r, r ∣ 42525 → r ∣ Nat.card (D.elementarySubgroup K) := fun r hr =>
    hcard ▸ hr.mul_right _
  have : Nontrivial (D.elementarySubgroup K) := by
    refine not_subsingleton_iff_nontrivial.1 fun h => ?_
    have := Nat.le_of_dvd Nat.card_pos (hdvd 42525 dvd_rfl)
    rw [Nat.card_of_subsingleton 1] at this
    omega
  refine D.simplePrimeOnce_of_countSum hK' (by norm_num) (by simp)
    (D.center_eq_bot_of_natCard_eq_two hK) (s := 42525)
    (N := 42525 * 4096) (P := [7]) (l := [3, 5]) (by norm_num) hs ?_ ?_ ?_ hn ?_
  · rw [hK]; simp
  · rw [hK]; simp; norm_num
  · intro q hq hq2 hqN
    have := mem_of_dvd_prod_pow (k := 12) (L := [2, 7, 3, 5]) (by decide +kernel)
      (by norm_num) hq hqN
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto
  · have : ((almostSquarefreeList [3, 5]).filter fun k => k ≠ 1 ∧ ∀ r ∈ [7], r ≤
        (k - 1).gcd (42525 * 4096)) = [15, 10] := by decide +kernel
    rw [this]
    intro k hk _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact D.simplePrimeOnce_of_not_dvd hK' (by norm_num) (by simp) (by simp) (by norm_num)
    · exact simplePrimeOnce_of_prime_dvd_card (p := 7) (by norm_num) (hdvd _ (by norm_num))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **The statement on `G₂(3)`.** -/
theorem simplePrimeOnce_G2_three {ht : DynkinType.G2.Valid} (D : ChevalleyDatum .G2 ht)
    (hZ : Subgroup.center (D.elementarySubgroup K) = ⊥) (hK : Nat.card K = 3) {n : ℕ}
    (hn : AlmostSquarefree n) : SimplePrimeOnce (D.elementarySubgroup K) n := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hK' : Nat.card K = 3 ^ 1 := by rw [hK]; norm_num
  have hs : CoxeterSystem.countSum DynkinType.G2.cartanMatrix (fun _ => Nat.card K) 10
      [(List.replicate DynkinType.G2.rank 1, 1)] 0 = some 1456 := by
    rw [hK, cartanMatrix_G2]
    change CoxeterSystem.countSum (r := 2) _ _ _ _ _ = _
    decide +kernel
  have hcard := D.natCard_elementarySubgroup_eq hK' hs
  have hdvd : ∀ r, r ∣ 1456 → r ∣ Nat.card (D.elementarySubgroup K) := fun r hr =>
    hcard ▸ hr.mul_right _
  have : Nontrivial (D.elementarySubgroup K) := by
    refine not_subsingleton_iff_nontrivial.1 fun h => ?_
    have := Nat.le_of_dvd Nat.card_pos (hdvd 1456 dvd_rfl)
    rw [Nat.card_of_subsingleton 1] at this
    omega
  refine D.simplePrimeOnce_of_countSum hK' (by norm_num) (by simp) hZ (s := 1456)
    (N := 1456 * 2916) (P := [7, 13]) (l := [3]) (by norm_num) hs ?_ ?_ ?_ hn ?_
  · rw [hK]; simp
  · rw [hK]; simp; norm_num
  · intro q hq hq2 hqN
    have := mem_of_dvd_prod_pow (k := 12) (L := [2, 7, 13, 3]) (by decide +kernel)
      (by norm_num) hq hqN
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto
  · have : ((almostSquarefreeList [3]).filter fun k => k ≠ 1 ∧ ∀ r ∈ [7, 13], r ≤
        (k - 1).gcd (1456 * 2916)) = [] := by decide +kernel
    rw [this]
    simp

/-- **The statement on `G₂(4)`.** -/
theorem simplePrimeOnce_G2_four {ht : DynkinType.G2.Valid} (D : ChevalleyDatum .G2 ht)
    (hZ : Subgroup.center (D.elementarySubgroup K) = ⊥) (hK : Nat.card K = 4) {n : ℕ}
    (hn : AlmostSquarefree n) : SimplePrimeOnce (D.elementarySubgroup K) n := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hK' : Nat.card K = 2 ^ 2 := by rw [hK]; norm_num
  have hs : CoxeterSystem.countSum DynkinType.G2.cartanMatrix (fun _ => Nat.card K) 10
      [(List.replicate DynkinType.G2.rank 1, 1)] 0 = some 6825 := by
    rw [hK, cartanMatrix_G2]
    change CoxeterSystem.countSum (r := 2) _ _ _ _ _ = _
    decide +kernel
  have hcard := D.natCard_elementarySubgroup_eq hK' hs
  have hdvd : ∀ r, r ∣ 6825 → r ∣ Nat.card (D.elementarySubgroup K) := fun r hr =>
    hcard ▸ hr.mul_right _
  have : Nontrivial (D.elementarySubgroup K) := by
    refine not_subsingleton_iff_nontrivial.1 fun h => ?_
    have := Nat.le_of_dvd Nat.card_pos (hdvd 6825 dvd_rfl)
    rw [Nat.card_of_subsingleton 1] at this
    omega
  refine D.simplePrimeOnce_of_countSum hK' (by norm_num) (by simp) hZ (s := 6825)
    (N := 6825 * 36864) (P := [7, 13]) (l := [3, 5]) (by norm_num) hs ?_ ?_ ?_ hn ?_
  · rw [hK]; simp
  · rw [hK]; simp; norm_num
  · intro q hq hq2 hqN
    have := mem_of_dvd_prod_pow (k := 12) (L := [2, 7, 13, 3, 5]) (by decide +kernel)
      (by norm_num) hq hqN
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto
  · have : ((almostSquarefreeList [3, 5]).filter fun k => k ≠ 1 ∧ ∀ r ∈ [7, 13], r ≤
        (k - 1).gcd (6825 * 36864)) = [15] := by decide +kernel
    rw [this]
    intro k hk _
    obtain rfl := List.mem_singleton.1 hk
    exact D.simplePrimeOnce_of_not_dvd hK' (by norm_num) (by simp) (by simp) (by norm_num)

/-- **The statement on `F₄(2)`.** -/
theorem simplePrimeOnce_F4_two {ht : DynkinType.F4.Valid} (D : ChevalleyDatum .F4 ht)
    (hZ : Subgroup.center (D.elementarySubgroup K) = ⊥) (hK : Nat.card K = 2) {n : ℕ}
    (hn : AlmostSquarefree n) : SimplePrimeOnce (D.elementarySubgroup K) n := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hK' : Nat.card K = 2 ^ 1 := by rw [hK]; norm_num
  have hs : CoxeterSystem.countSum DynkinType.F4.cartanMatrix (fun _ => Nat.card K) 40
      [(List.replicate DynkinType.F4.rank 1, 1)] 0 = some 197358525 := by
    rw [hK, cartanMatrix_F4]
    change CoxeterSystem.countSum (r := 4) _ _ _ _ _ = _
    decide +kernel
  have hcard := D.natCard_elementarySubgroup_eq hK' hs
  have hdvd : ∀ r, r ∣ 197358525 → r ∣ Nat.card (D.elementarySubgroup K) := fun r hr =>
    hcard ▸ hr.mul_right _
  have : Nontrivial (D.elementarySubgroup K) := by
    refine not_subsingleton_iff_nontrivial.1 fun h => ?_
    have := Nat.le_of_dvd Nat.card_pos (hdvd 197358525 dvd_rfl)
    rw [Nat.card_of_subsingleton 1] at this
    omega
  refine D.simplePrimeOnce_of_countSum hK' (by norm_num) (by simp) hZ (s := 197358525)
    (N := 197358525 * 16777216) (P := [13, 17]) (l := [3, 5, 7]) (by norm_num) hs ?_ ?_ ?_ hn ?_
  · rw [hK]; simp
  · rw [hK]; simp; norm_num
  · intro q hq hq2 hqN
    have := mem_of_dvd_prod_pow (k := 24) (L := [2, 13, 17, 3, 5, 7]) (by decide +kernel)
      (by norm_num) hq hqN
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto
  · have : ((almostSquarefreeList [3, 5, 7]).filter fun k => k ≠ 1 ∧ ∀ r ∈ [13, 17], r ≤
        (k - 1).gcd (197358525 * 16777216)) = [35, 21, 105, 28] := by decide +kernel
    rw [this]
    intro k hk _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact D.simplePrimeOnce_of_not_dvd hK' (by norm_num) (by simp) (by simp) (by norm_num)
    · exact D.simplePrimeOnce_of_not_dvd hK' (by norm_num) (by simp) (by simp) (by norm_num)
    · exact D.simplePrimeOnce_of_not_dvd hK' (by norm_num) (by simp) (by simp) (by norm_num)
    · exact simplePrimeOnce_of_prime_dvd_card (p := 17) (by norm_num) (hdvd _ (by norm_num))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **The statement on `F₄(4)`.** -/
theorem simplePrimeOnce_F4_four {ht : DynkinType.F4.Valid} (D : ChevalleyDatum .F4 ht)
    (hZ : Subgroup.center (D.elementarySubgroup K) = ⊥) (hK : Nat.card K = 4) {n : ℕ}
    (hn : AlmostSquarefree n) : SimplePrimeOnce (D.elementarySubgroup K) n := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hK' : Nat.card K = 2 ^ 2 := by rw [hK]; norm_num
  have hs : CoxeterSystem.countSum DynkinType.F4.cartanMatrix (fun _ => Nat.card K) 40
      [(List.replicate DynkinType.F4.rank 1, 1)] 0 = some 833783545310625 := by
    rw [hK, cartanMatrix_F4]
    change CoxeterSystem.countSum (r := 4) _ _ _ _ _ = _
    decide +kernel
  have hcard := D.natCard_elementarySubgroup_eq hK' hs
  have hdvd : ∀ r, r ∣ 833783545310625 → r ∣ Nat.card (D.elementarySubgroup K) := fun r hr =>
    hcard ▸ hr.mul_right _
  have : Nontrivial (D.elementarySubgroup K) := by
    refine not_subsingleton_iff_nontrivial.1 fun h => ?_
    have := Nat.le_of_dvd Nat.card_pos (hdvd 833783545310625 dvd_rfl)
    rw [Nat.card_of_subsingleton 1] at this
    omega
  refine D.simplePrimeOnce_of_countSum hK' (by norm_num) (by simp) hZ (s := 833783545310625)
    (N := 833783545310625 * 22799473113563136) (P := [241, 257]) (l := [3, 5, 7, 13, 17])
    (by norm_num) hs ?_ ?_ ?_ hn ?_
  · rw [hK]; simp
  · rw [hK]; simp; norm_num
  · intro q hq hq2 hqN
    have := mem_of_dvd_prod_pow (k := 48) (L := [2, 241, 257, 3, 5, 7, 13, 17]) (by decide +kernel)
      (by norm_num) hq hqN
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto
  · have : ((almostSquarefreeList [3, 5, 7, 13, 17]).filter fun k => k ≠ 1 ∧ ∀ r ∈ [241, 257], r ≤
        (k - 1).gcd (833783545310625 * 22799473113563136)) = [273, 442] := by decide +kernel
    rw [this]
    intro k hk _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact D.simplePrimeOnce_of_not_dvd hK' (by norm_num) (by simp) (by simp) (by norm_num)
    · exact D.simplePrimeOnce_of_not_four_dvd hK' (by simp) (by simp) (by norm_num)

end DynkinType.ChevalleyDatum

end TauCeti
