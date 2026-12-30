module

public import MusicConjectures.Paths.EightNeighbours
public import MusicConjectures.Paths.TwoTourStepOrd4

/-!
# Eight neighbours: a step with two tours, `z` of order 4, one generator and one even step

Extends `EightNeighboursTwoToursOrd4.lean` to the largest remaining subfamily of `addOrderOf z = 4`
(2,048 of the 3,179 note-clock cases up to 100 notes):

* **`EightSteps.isHamiltonDecomposableInto_of_two_tours_ord4_one_gen_even`**: `y` makes two tours
  (`E = ⟨y⟩` of index 2), `z ∉ E` has order 4 and odd index `g ≥ 5`, `u` generates `E`, and `v` is
  in `⟨y + y⟩` (even multiple of `y`).

Unlike the both-generating case, here we take an arbitrary Hamilton decomposition `(D 0, D 1)` of
`Cay(E, {±u, ±v})` from `FourSteps.isHamiltonDecomposableInto` and show by a short parity and
periodicity argument that it must contain a matching pair of same-step edges `(α - nw, α)` and
`(α + g, α + g + nw)` (with `w ∈ {u, v}`) in opposite cycles, feeding directly into
`TwoTourStep.isHamiltonDecomposableInto_of_double_ord4`.
-/

@[expose] public section

namespace EightSteps

open SimpleGraph SymmetricSteps PaperLib.SimpleGraph

variable {A : Type*} [AddCommGroup A] [Finite A]

private lemma nodup_of_toFinset_card_eq {α : Type*} [DecidableEq α] :
    ∀ l : List α, l.toFinset.card = l.length → l.Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    simp only [List.toFinset_cons, List.length_cons] at h
    by_cases ha : a ∈ t.toFinset
    · rw [Finset.insert_eq_of_mem ha] at h
      have hle : t.toFinset.card ≤ t.length := List.toFinset_card_le t
      omega
    · rw [Finset.card_insert_of_notMem ha] at h
      exact List.nodup_cons.2 ⟨fun hm => ha (List.mem_toFinset.2 hm),
        nodup_of_toFinset_card_eq t (by omega)⟩

private lemma bool_periodic_of_add {f : ℤ → Bool} {p q : ℤ}
    (hp : ∀ x, f (x + p) = f x) (hq : ∀ x, f (x + q) = f x) :
    ∀ x, f (x + (Int.gcd p q : ℤ)) = f x := by
  have hsub : ∀ (r : ℤ), (∀ x, f (x + r) = f x) → ∀ x, f (x - r) = f x := fun r hr x => by
    have := hr (x - r); simpa using this.symm
  have hzsmul : ∀ (r : ℤ), (∀ x, f (x + r) = f x) → ∀ (k : ℤ) x, f (x + k * r) = f x := by
    intro r hr k x
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show x + ((n : ℤ) + 1) * r = (x + (n : ℤ) * r) + r by ring, hr, ih]
    | pred n ih =>
      rw [show x + (-(n : ℤ) - 1) * r = (x + (-(n : ℤ)) * r) - r by ring, hsub r hr, ih]
  intro x
  have hbez := Int.gcd_eq_gcd_ab p q
  rw [hbez, show x + (p * Int.gcdA p q + q * Int.gcdB p q) =
      (x + Int.gcdA p q * p) + Int.gcdB p q * q by ring,
    hzsmul q hq, hzsmul p hp]

private lemma bool_periodic_of_dvd {f : ℤ → Bool} {p q d : ℤ}
    (hp : ∀ x, f (x + p) = f x) (hq : ∀ x, f (x + q) = f x)
    (hd : (Int.gcd p q : ℤ) ∣ d) : ∀ x, f (x + d) = f x := by
  obtain ⟨k, rfl⟩ := hd
  have h := bool_periodic_of_add hp hq
  intro x
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show x + (Int.gcd p q : ℤ) * ((n : ℤ) + 1) =
        (x + (Int.gcd p q : ℤ) * (n : ℤ)) + (Int.gcd p q : ℤ) by ring, h, ih]
  | pred n ih =>
    have hsub : ∀ y, f (y - (Int.gcd p q : ℤ)) = f y := fun y => by
      have := h (y - (Int.gcd p q : ℤ)); simpa using this.symm
    rw [show x + (Int.gcd p q : ℤ) * (-(n : ℤ) - 1) =
        (x + (Int.gcd p q : ℤ) * (-(n : ℤ))) - (Int.gcd p q : ℤ) by ring, hsub, ih]

/-- **Eight neighbours, `z` of order 4, one step generates `⟨y⟩` and the other is even**:
the graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_two_tours_ord4_one_gen_even [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S) {y z u v : A}
    (hy : y ∈ S) (hz : z ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (two : (AddSubgroup.zmultiples y).index = 2) (out : z ∉ AddSubgroup.zmultiples y)
    (odd : Odd (AddSubgroup.zmultiples z).index) (five : 5 ≤ (AddSubgroup.zmultiples z).index)
    (ord4 : addOrderOf z = 4)
    (hgenu : AddSubgroup.zmultiples u = AddSubgroup.zmultiples y)
    (hv_even : v ∈ AddSubgroup.zmultiples (y + y))
    (hS : S = {y, -y, z, -z, u, -u, v, -v}) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  classical
  have := Fintype.ofFinite A
  set E := AddSubgroup.zmultiples y with hE
  set g := (AddSubgroup.zmultiples z).index with hg
  set M := addOrderOf y with hM
  have g2 : g % 2 = 1 := Nat.odd_iff.1 odd
  have hM_eq : M = 2 * g := by
    have c1 := (AddSubgroup.zmultiples y).index_mul_card
    have c2 := (AddSubgroup.zmultiples z).index_mul_card
    rw [← hE, two, hE, Nat.card_zmultiples, ← hM] at c1
    rw [Nat.card_zmultiples, ← hg, ord4] at c2
    omega
  have hM_ge10 : 10 ≤ M := by omega
  have hy_dvd : ∀ n : ℤ, n • y = 0 ↔ (M : ℤ) ∣ n := fun n => addOrderOf_dvd_iff_zsmul_eq_zero.symm
  have hy' : ∀ n m : ℤ, n • y = m • y ↔ (M : ℤ) ∣ n - m := fun n m => by
    rw [← sub_eq_zero, ← sub_smul, hy_dvd]
  have inE : ∀ n : ℤ, n • y ∈ E := fun n => ⟨n, rfl⟩
  have huE : u ∈ E := hgenu ▸ AddSubgroup.mem_zmultiples u
  have hvE : v ∈ E := by
    obtain ⟨k, hk⟩ := hv_even
    dsimp only at hk
    refine ⟨2 * k, ?_⟩
    change (2 * k) • y = v
    rw [← hk, mul_smul, two_smul, smul_add]
  have hnodup : [y, -y, z, -z, u, -u, v, -v].Nodup := by
    apply nodup_of_toFinset_card_eq
    have heq : [y, -y, z, -z, u, -u, v, -v].toFinset = S := by
      ext x; simp [hS]
    rw [heq, eight]; rfl
  -- Express u and v (possibly negated) as nu • y and nv • y with 0 < nu, nv < g
  have norm_gen : ∀ w ∈ E, w ≠ 0 → ∃ n : ℤ, 0 < n ∧ n < M ∧ n • y = w := by
    intro w ⟨n, hn⟩ hw0
    have hnn : 0 ≤ n % M := Int.emod_nonneg n (by omega)
    have hlt : n % M < M := Int.emod_lt_of_pos n (by omega)
    have hsm : (n % M) • y = w := by
      rw [← hn]; exact (hy' _ _).2 ⟨-(n / M), by have := Int.emod_add_mul_ediv n M; linarith⟩
    have hpos : 0 < n % M := by
      by_contra h
      have : n % M = 0 := by omega
      rw [this, zero_smul] at hsm
      exact hw0 hsm.symm
    exact ⟨n % M, hpos, hlt, hsm⟩
  obtain ⟨nu0, hnu0_pos, hnu0_hi, hnu0⟩ := norm_gen u huE (fun h => zero (h ▸ hu))
  obtain ⟨nv0, hnv0_pos, hnv0_hi, hnv0⟩ := norm_gen v hvE (fun h => zero (h ▸ hv))
  have hgcd_u0 : Int.gcd nu0 M = 1 := by
    have hy_in : y ∈ AddSubgroup.zmultiples u := by
      rw [hgenu]; exact AddSubgroup.mem_zmultiples y
    obtain ⟨k, hk⟩ := hy_in
    dsimp only at hk
    rw [← hnu0, smul_smul] at hk
    obtain ⟨q, hq⟩ := (hy' (k * nu0) 1).1 (by rwa [one_smul])
    have h1 : (Int.gcd nu0 M : ℤ) ∣ 1 := by
      have : (1 : ℤ) = k * nu0 - q * M := by linarith
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left nu0 M) k)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right nu0 M) q)
    exact Nat.dvd_one.1 (Int.ofNat_dvd.1 h1)
  have hnu0_odd : nu0 % 2 = 1 := by
    by_contra h
    have h2u : (2 : ℤ) ∣ nu0 := by omega
    have h2M : (2 : ℤ) ∣ (M : ℤ) := by omega
    have h2g : (2 : ℤ) ∣ (Int.gcd nu0 M : ℤ) := by
      exact_mod_cast Int.dvd_gcd h2u h2M
    rw [hgcd_u0] at h2g; omega
  have hnu0_neg : nu0 ≠ g := by
    intro h
    have hgu : (g : ℤ) ∣ (Int.gcd nu0 M : ℤ) := by
      have hd1 : (g : ℤ) ∣ nu0 := by rw [h]
      have hd2 : (g : ℤ) ∣ (M : ℤ) := ⟨2, by omega⟩
      exact_mod_cast Int.dvd_gcd hd1 hd2
    rw [hgcd_u0] at hgu
    have := Int.le_of_dvd (by omega) hgu
    omega
  have hnv0_even : nv0 % 2 = 0 := by
    obtain ⟨k, hk⟩ := hv_even
    dsimp only at hk
    obtain ⟨q, hq⟩ := (hy' nv0 (2 * k)).1 (by rw [hnv0, ← hk, mul_smul, two_smul, smul_add])
    have : nv0 - 2 * k = 2 * ((g : ℤ) * q) := by rw [hq]; push_cast [hM_eq]; ring
    omega
  set nu : ℤ := if nu0 < g then nu0 else (M : ℤ) - nu0
  set nv : ℤ := if nv0 < g then nv0 else (M : ℤ) - nv0
  have hnu_lo : 0 < nu := by dsimp [nu]; split_ifs <;> omega
  have hnu_hi : nu < g := by dsimp [nu]; split_ifs <;> omega
  have hnu_odd : nu % 2 = 1 := by dsimp [nu]; split_ifs <;> omega
  have hnv_lo : 0 < nv := by dsimp [nv]; split_ifs <;> omega
  have hnv_hi : nv < g := by dsimp [nv]; split_ifs <;> omega
  have hnv_even : nv % 2 = 0 := by dsimp [nv]; split_ifs <;> omega
  have hgcd_u : Int.gcd nu M = 1 := by
    dsimp [nu]
    split_ifs
    · exact hgcd_u0
    · apply Nat.dvd_one.1
      refine Int.ofNat_dvd.1 ?_
      have ha : (Int.gcd ((M : ℤ) - nu0) M : ℤ) ∣ (M : ℤ) - nu0 := Int.gcd_dvd_left _ _
      have hb : (Int.gcd ((M : ℤ) - nu0) M : ℤ) ∣ (M : ℤ) := Int.gcd_dvd_right _ _
      have hnu0_dvd : (Int.gcd ((M : ℤ) - nu0) M : ℤ) ∣ nu0 := by
        simpa using dvd_sub hb ha
      have : (Int.gcd ((M : ℤ) - nu0) M : ℤ) ∣ (Int.gcd nu0 M : ℤ) := by
        exact_mod_cast Int.dvd_gcd hnu0_dvd hb
      rwa [hgcd_u0] at this
  set u' : A := nu • y
  set v' : A := nv • y
  have hu'_pm : u' = u ∨ u' = -u := by
    dsimp [u', nu]; split_ifs
    · exact Or.inl hnu0
    · right; rw [sub_smul, (hy_dvd M).2 (dvd_refl _), zero_sub, hnu0]
  have hv'_pm : v' = v ∨ v' = -v := by
    dsimp [v', nv]; split_ifs
    · exact Or.inl hnv0
    · right; rw [sub_smul, (hy_dvd M).2 (dvd_refl _), zero_sub, hnv0]
  have hpm_u : ∀ x, (x = u ∨ x = -u) ↔ (x = u' ∨ x = -u') := fun x => by
    rcases hu'_pm with h | h <;> simp [h, or_comm]
  have hpm_v : ∀ x, (x = v ∨ x = -v) ↔ (x = v' ∨ x = -v') := fun x => by
    rcases hv'_pm with h | h <;> simp [h, or_comm]
  set F := S \ {y, -y, z, -z} with hF
  have memF : ∀ {x}, x ∈ F ↔ x ∈ S ∧ x ≠ y ∧ x ≠ -y ∧ x ≠ z ∧ x ≠ -z := fun {x} => by
    simp [hF]
  have hF_eq : ∀ x, x ∈ F ↔ x = u' ∨ x = -u' ∨ x = v' ∨ x = -v' := by
    intro x
    have hnd := hnodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have hnot : ∀ w, (w = u ∨ w = -u ∨ w = v ∨ w = -v) →
        w ≠ y ∧ w ≠ -y ∧ w ≠ z ∧ w ≠ -z := by
      rintro w (rfl | rfl | rfl | rfl)
      · exact ⟨Ne.symm hnd.1.2.2.2.1, Ne.symm hnd.2.1.2.2.1, Ne.symm hnd.2.2.1.2.1,
          Ne.symm hnd.2.2.2.1.1⟩
      · exact ⟨Ne.symm hnd.1.2.2.2.2.1, Ne.symm hnd.2.1.2.2.2.1, Ne.symm hnd.2.2.1.2.2.1,
          Ne.symm hnd.2.2.2.1.2.1⟩
      · exact ⟨Ne.symm hnd.1.2.2.2.2.2.1, Ne.symm hnd.2.1.2.2.2.2.1, Ne.symm hnd.2.2.1.2.2.2.1,
          Ne.symm hnd.2.2.2.1.2.2.1⟩
      · exact ⟨Ne.symm hnd.1.2.2.2.2.2.2, Ne.symm hnd.2.1.2.2.2.2.2, Ne.symm hnd.2.2.1.2.2.2.2,
          Ne.symm hnd.2.2.2.1.2.2.2⟩
    rw [memF, hS]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      have hx : x = u ∨ x = -u ∨ x = v ∨ x = -v := by
        rcases h1 with h | h | h | h | h | h | h | h
        · exact (h2 h).elim
        · exact (h3 h).elim
        · exact (h4 h).elim
        · exact (h5 h).elim
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      rcases hx with hx | hx | hx | hx
      · rcases (hpm_u x).1 (Or.inl hx) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases (hpm_u x).1 (Or.inr hx) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases (hpm_v x).1 (Or.inl hx) with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · rcases (hpm_v x).1 (Or.inr hx) with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    · intro hx
      have hux : x = u ∨ x = -u ∨ x = v ∨ x = -v := by
        rcases hx with h | h | h | h
        · rcases (hpm_u x).2 (Or.inl h) with h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inl h')
        · rcases (hpm_u x).2 (Or.inr h) with h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inl h')
        · rcases (hpm_v x).2 (Or.inl h) with h' | h'
          · exact Or.inr (Or.inr (Or.inl h'))
          · exact Or.inr (Or.inr (Or.inr h'))
        · rcases (hpm_v x).2 (Or.inr h) with h' | h'
          · exact Or.inr (Or.inr (Or.inl h'))
          · exact Or.inr (Or.inr (Or.inr h'))
      refine ⟨?_, hnot x hux⟩
      rcases hux with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  have sub_yz : ({y, -y, z, -z} : Finset A) ⊆ S := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hy, neg y hy, hz, neg z hz⟩
  have four : F.card = 4 := by
    have hnd := hnodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rw [hF, Finset.card_sdiff_of_subset sub_yz, eight,
      Finset.card_insert_of_notMem (by simp [hnd.1.1, hnd.1.2.1, hnd.1.2.2.1]),
      Finset.card_insert_of_notMem (by simp [hnd.2.1.1, hnd.2.1.2.1]),
      Finset.card_pair hnd.2.2.1.1]
  have negF : ∀ x ∈ F, -x ∈ F := fun x hx => by
    have h := memF.1 hx
    refine memF.2 ⟨neg x h.1, ?_, ?_, ?_, ?_⟩
    exacts [fun h' => h.2.2.1 (by rw [← h', neg_neg]), fun h' => h.2.1 (neg_inj.1 h'),
      fun h' => h.2.2.2.2 (by rw [← h', neg_neg]), fun h' => h.2.2.2.1 (neg_inj.1 h')]
  have inE_F : ∀ x ∈ F, x ∈ E := fun x hx => by
    rcases (hF_eq x).1 hx with rfl | rfl | rfl | rfl
    exacts [inE nu, neg_mem (inE nu), inE nv, neg_mem (inE nv)]
  have zeroF : 0 ∉ F := fun h => zero (memF.1 h).1
  have genF : AddSubgroup.closure (F : Set A) = E := by
    apply le_antisymm
    · exact (AddSubgroup.closure_le E).2 inE_F
    · rw [← hgenu]
      apply AddSubgroup.zmultiples_le.2
      have huF : u ∈ F := (hF_eq u).2 (by
        rcases (hpm_u u).1 (Or.inl rfl) with h | h <;> simp [h])
      exact AddSubgroup.subset_closure huF
  have coe : {t : E | (t : A) ∈ (F : Set A)} = ((F.subtype (· ∈ E) : Finset _) : Set _) := by
    ext t; simp
  have cycles := FourSteps.isHamiltonDecomposableInto
    (S := F.subtype (· ∈ E))
    (by rw [Finset.card_subtype, Finset.filter_true_of_mem inE_F, four])
    (by simpa using zeroF) (fun x hx => by simpa using negF _ (Finset.mem_subtype.1 hx))
    (by rw [← coe]; exact LayerStages.closure_preimage genF)
  obtain ⟨D, hD⟩ := isHamiltonDecomposableInto_iff.1 cycles
  obtain ⟨cyc, dis, sup⟩ := isHamiltonDecomposition_iff.1 hD
  have fac := fun r => isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1 (cyc r)
  have adjD : ∀ {w₁ w₂ : E}, (∃ r, (D r).Adj w₁ w₂) ↔ w₁ ≠ w₂ ∧
      ((w₁ : A) - w₂ ∈ F ∨ (w₂ : A) - w₁ ∈ F) := fun {w₁ w₂} => by
    rw [← iSup_adj, sup, circulantGraph_adj]; simp
  have degD : ∀ r w, ((D r).neighborSet w).encard = 2 := fun r w => (fac r).2.2.1.2 w
  have connD : ∀ r, (D r).Connected := fun r => (fac r).2.2.2
  have disD : Disjoint (D 0) (D 1) := dis (by decide)
  have stepD : ∀ r w₁ w₂, (D r).Adj w₁ w₂ → (w₂ : A) - w₁ ≠ y := fun r w₁ w₂ h h' => by
    rcases (adjD.1 ⟨r, h⟩).2 with h1 | h1
    · exact (memF.1 h1).2.2.1 (by rw [← neg_sub, h'])
    · exact (memF.1 h1).2.1 h'
  have hG_iff : ∀ w₁ w₂ : A, (circulantGraph (S : Set A)).Adj w₁ w₂ ↔
      (∃ r, (TwoTourStep.double z (D r)).Adj w₁ w₂) ∨
        (circulantGraph {y}).Adj w₁ w₂ ∨ (circulantGraph {z}).Adj w₁ w₂ := by
    intro w₁ w₂
    have y0 : y ≠ 0 := fun h => zero (h ▸ hy)
    have z0 : z ≠ 0 := fun h => zero (h ▸ hz)
    have memS : ∀ x, x ∈ S ↔ x = y ∨ x = -y ∨ x = z ∨ x = -z ∨ x ∈ F := fun x => by
      rw [memF]
      constructor
      · intro hx
        by_cases h1 : x = y
        · exact Or.inl h1
        by_cases h2 : x = -y
        · exact Or.inr (Or.inl h2)
        by_cases h3 : x = z
        · exact Or.inr (Or.inr (Or.inl h3))
        by_cases h4 : x = -z
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, h1, h2, h3, h4⟩)))
      · rintro (rfl | rfl | rfl | rfl | h)
        exacts [hy, neg _ hy, hz, neg _ hz, h.1]
    have cov : ∀ a, a ∈ E ∨ a - z ∈ E := fun a => by
      by_cases h : a ∈ E
      · exact Or.inl h
      · refine Or.inr ?_
        rw [sub_eq_add_neg, AddSubgroup.add_mem_iff_of_index_two two, neg_mem_iff]
        tauto
    have dbl : (∃ r, (TwoTourStep.double z (D r)).Adj w₁ w₂) ↔ w₁ - w₂ ∈ F ∨ w₂ - w₁ ∈ F := by
      constructor
      · rintro ⟨r, a, b, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact (adjD.1 ⟨r, h⟩).2
        · simpa using (adjD.1 ⟨r, h⟩).2
      · intro h
        have hdE : w₂ - w₁ ∈ E := by
          rcases h with h | h
          · rw [← neg_sub]; exact neg_mem (inE_F _ h)
          · exact inE_F _ h
        have ne : w₁ ≠ w₂ := fun h' => by
          rw [h', sub_self, or_self] at h; exact zeroF h
        rcases cov w₁ with hw1 | hw1
        · have hw2 : w₂ ∈ E := by simpa using add_mem hdE hw1
          obtain ⟨r, hr⟩ := (adjD (w₁ := ⟨w₁, hw1⟩) (w₂ := ⟨w₂, hw2⟩)).2
            ⟨fun h' => ne (congrArg Subtype.val h'), h⟩
          exact ⟨r, _, _, hr, Or.inl ⟨rfl, rfl⟩⟩
        · have hw2 : w₂ - z ∈ E := by
            rw [show w₂ - z = w₂ - w₁ + (w₁ - z) by abel]; exact add_mem hdE hw1
          obtain ⟨r, hr⟩ := (adjD (w₁ := ⟨w₁ - z, hw1⟩) (w₂ := ⟨w₂ - z, hw2⟩)).2
            ⟨fun h' => ne (sub_left_injective (congrArg Subtype.val h')), by simpa using h⟩
          exact ⟨r, _, _, hr, Or.inr ⟨(sub_add_cancel _ _).symm, (sub_add_cancel _ _).symm⟩⟩
    rw [dbl, LiftedTours.step_adj y0, LiftedTours.step_adj z0, ColourSwitch.circulantGraph_adj'
      (by simpa using zero), Finset.mem_coe, Finset.mem_coe, memS, memS]
    have e1 : ∀ x : A, w₂ - w₁ = x ↔ w₂ = w₁ + x := fun x => by rw [sub_eq_iff_eq_add']
    have e2 : ∀ x : A, w₂ - w₁ = -x ↔ w₂ = w₁ - x := fun x => by rw [e1, sub_eq_add_neg]
    have e3 : ∀ x : A, w₁ - w₂ = x ↔ w₂ = w₁ - x := fun x => by
      rw [← e2, ← neg_sub w₂ w₁, neg_eq_iff_eq_neg]
    have e4 : ∀ x : A, w₁ - w₂ = -x ↔ w₂ = w₁ + x := fun x => by rw [e3, sub_neg_eq_add]
    rw [e1 y, e2 y, e1 z, e2 z, e3 y, e4 y, e3 z, e4 z]
    generalize (w₂ = w₁ + y) = P₁, (w₂ = w₁ - y) = P₂, (w₂ = w₁ + z) = P₃, (w₂ = w₁ - z) = P₄,
      (w₁ - w₂ ∈ F) = P₅, (w₂ - w₁ ∈ F) = P₆
    clear * -
    tauto
  -- Helper: if D 0 has edge (α - nw, α) and D 1 has edge (α + g, α + g + nw) for nw ∈ {nu, nv}, done!
  have build_from_pair : ∀ (D' : Fin 2 → SimpleGraph E)
      (_ : ∀ r w, ((D' r).neighborSet w).encard = 2)
      (_ : ∀ r, (D' r).Connected) (_ : Disjoint (D' 0) (D' 1))
      (_ : ∀ r w₁ w₂, (D' r).Adj w₁ w₂ → (w₂ : A) - w₁ ≠ y)
      (_ : ∀ w₁ w₂ : A, (circulantGraph (S : Set A)).Adj w₁ w₂ ↔
        (∃ r, (TwoTourStep.double z (D' r)).Adj w₁ w₂) ∨
          (circulantGraph {y}).Adj w₁ w₂ ∨ (circulantGraph {z}).Adj w₁ w₂)
      (α nw : ℤ), 0 < nw → nw < g →
      (D' 0).Adj ⟨α • y, inE α⟩ ⟨(α - nw) • y, inE (α - nw)⟩ →
      (D' 1).Adj ⟨(α + g) • y, inE (α + g)⟩ ⟨(α + g + nw) • y, inE (α + g + nw)⟩ →
      IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
    intro D' deg' conn' dis' step' hG' α nw hnw_lo hnw_hi haD hpD
    refine TwoTourStep.isHamiltonDecomposableInto_of_double_ord4 rfl two out odd five ord4
      deg' conn' dis' step' ?_ hG'
    refine ⟨⟨α • y, inE α⟩, ⟨(α - nw) • y, inE (α - nw)⟩,
      ⟨(α + g) • y, inE (α + g)⟩, ⟨(α + g + nw) • y, inE (α + g + nw)⟩,
      α, α - nw, α + g, α + g + nw, haD, hpD, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have h' : (g : ℤ) ∣ nw := by
        simpa [sub_sub_cancel_left] using h.neg_right
      have := Int.le_of_dvd (by omega) h'; omega
    · change (g : ℤ) ∣ (α + g) - α; simp
    · intro h
      have h' : (M : ℤ) ∣ (g : ℤ) := by simpa [add_sub_cancel_left] using h
      have := Int.le_of_dvd (by omega) h'; omega
    · intro h
      have h' : (M : ℤ) ∣ (g : ℤ) + nw := by
        simpa [show (α + g + nw) - α = (g : ℤ) + nw by ring] using h
      have := Int.le_of_dvd (by omega) h'; omega
    · right
      have h1 : ((α - nw) - α) % (g : ℤ) = (g : ℤ) - nw := by
        rw [show (α - nw) - α = ((g : ℤ) - nw) - (g : ℤ) by ring,
          Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      have h2 : ((α + g + nw) - (α + g)) % (g : ℤ) = nw := by
        rw [add_sub_cancel_left, Int.emod_eq_of_lt (by omega) (by omega)]
      change (((α - nw) - α) % (g : ℤ) + ((α + g + nw) - (α + g)) % (g : ℤ)) % 2 = 1
      rw [h1, h2]; omega
    · intro n hn1 hn2 h
      have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by omega, by omega⟩); omega
    · intro n hn1 hn2 h
      have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by omega, by omega⟩); omega
  -- Define coloring fu, fv : ℤ → Bool (true iff edge {x, x + nw} is in D 1)
  let mkAdj : ℤ → ℤ → Prop := fun x d =>
    (D 1).Adj ⟨x • y, inE x⟩ ⟨(x + d) • y, inE (x + d)⟩
  let fu : ℤ → Bool := fun x => decide (mkAdj x nu)
  let fv : ℤ → Bool := fun x => decide (mkAdj x nv)
  have hedge_in : ∀ (x nw : ℤ), (nw = nu ∨ nw = nv) →
      (D 0).Adj ⟨x • y, inE x⟩ ⟨(x + nw) • y, inE (x + nw)⟩ ∨
        (D 1).Adj ⟨x • y, inE x⟩ ⟨(x + nw) • y, inE (x + nw)⟩ := by
    intro x nw hnw
    have hne : (⟨x • y, inE x⟩ : E) ≠ ⟨(x + nw) • y, inE (x + nw)⟩ := by
      intro h
      have := (hy' x (x + nw)).1 (congrArg Subtype.val h)
      have hnw_lo : 0 < nw := by rcases hnw with rfl | rfl <;> omega
      have hnw_hi : nw < g := by rcases hnw with rfl | rfl <;> omega
      have := Int.eq_zero_of_abs_lt_dvd this (abs_lt.2 ⟨by omega, by omega⟩); omega
    have hmemF : ((x + nw) • y - x • y) ∈ F := by
      rw [← sub_smul, add_sub_cancel_left]
      rcases hnw with rfl | rfl
      · exact (hF_eq _).2 (Or.inl rfl)
      · exact (hF_eq _).2 (Or.inr (Or.inr (Or.inl rfl)))
    obtain ⟨r, hr⟩ := adjD.2 ⟨hne, Or.inr hmemF⟩
    fin_cases r
    · exact Or.inl hr
    · exact Or.inr hr
  have not_both : ∀ (x nw : ℤ),
      (D 0).Adj ⟨x • y, inE x⟩ ⟨(x + nw) • y, inE (x + nw)⟩ →
      (D 1).Adj ⟨x • y, inE x⟩ ⟨(x + nw) • y, inE (x + nw)⟩ → False := fun x nw h0 h1 => by
    have hinf : (D 0 ⊓ D 1).Adj ⟨x • y, inE x⟩ ⟨(x + nw) • y, inE (x + nw)⟩ := ⟨h0, h1⟩
    rw [disD.eq_bot] at hinf
    exact hinf
  -- Swap helper for D
  let Dswap : Fin 2 → SimpleGraph E := fun r => D (1 - r)
  have degS : ∀ r w, ((Dswap r).neighborSet w).encard = 2 := fun r w => degD (1 - r) w
  have connS : ∀ r, (Dswap r).Connected := fun r => connD (1 - r)
  have disS : Disjoint (Dswap 0) (Dswap 1) := disD.symm
  have stepS : ∀ r w₁ w₂, (Dswap r).Adj w₁ w₂ → (w₂ : A) - w₁ ≠ y := fun r => stepD (1 - r)
  have hGS : ∀ w₁ w₂ : A, (circulantGraph (S : Set A)).Adj w₁ w₂ ↔
      (∃ r, (TwoTourStep.double z (Dswap r)).Adj w₁ w₂) ∨
        (circulantGraph {y}).Adj w₁ w₂ ∨ (circulantGraph {z}).Adj w₁ w₂ := by
    intro w₁ w₂
    rw [hG_iff]
    constructor <;> rintro (⟨r, hr⟩ | h)
    · exact Or.inl ⟨1 - r, by simpa [Dswap] using hr⟩
    · exact Or.inr h
    · exact Or.inl ⟨1 - r, hr⟩
    · exact Or.inr h
  -- Check if some α gives a same-step pair for nu or nv
  by_cases hαu : ∃ α : ℤ, fu (α - nu) ≠ fu (α + g)
  · obtain ⟨α, hα⟩ := hαu
    have hD0_of_f : ∀ x, fu x = false → (D 0).Adj ⟨x • y, inE x⟩ ⟨(x + nu) • y, inE (x + nu)⟩ := by
      intro x hx
      rcases hedge_in x nu (Or.inl rfl) with h0 | h1
      · exact h0
      · simp [fu, mkAdj, h1] at hx
    have hD1_of_t : ∀ x, fu x = true → (D 1).Adj ⟨x • y, inE x⟩ ⟨(x + nu) • y, inE (x + nu)⟩ := by
      intro x hx; simpa [fu, mkAdj] using hx
    cases h1 : fu (α - nu) <;> cases h2 : fu (α + g) <;> simp [h1, h2] at hα
    · refine build_from_pair D degD connD disD stepD hG_iff α nu hnu_lo hnu_hi ?_ (hD1_of_t _ h2)
      have := hD0_of_f (α - nu) h1
      rw [show (α - nu + nu : ℤ) = α by ring] at this
      exact this.symm
    · refine build_from_pair Dswap degS connS disS stepS hGS α nu hnu_lo hnu_hi ?_ ?_
      · have := hD1_of_t (α - nu) h1
        rw [show (α - nu + nu : ℤ) = α by ring] at this
        simpa [Dswap] using this.symm
      · simpa [Dswap] using hD0_of_f (α + g) h2
  by_cases hαv : ∃ α : ℤ, fv (α - nv) ≠ fv (α + g)
  · obtain ⟨α, hα⟩ := hαv
    have hD0_of_f : ∀ x, fv x = false → (D 0).Adj ⟨x • y, inE x⟩ ⟨(x + nv) • y, inE (x + nv)⟩ := by
      intro x hx
      rcases hedge_in x nv (Or.inr rfl) with h0 | h1
      · exact h0
      · simp [fv, mkAdj, h1] at hx
    have hD1_of_t : ∀ x, fv x = true → (D 1).Adj ⟨x • y, inE x⟩ ⟨(x + nv) • y, inE (x + nv)⟩ := by
      intro x hx; simpa [fv, mkAdj] using hx
    cases h1 : fv (α - nv) <;> cases h2 : fv (α + g) <;> simp [h1, h2] at hα
    · refine build_from_pair D degD connD disD stepD hG_iff α nv hnv_lo hnv_hi ?_ (hD1_of_t _ h2)
      have := hD0_of_f (α - nv) h1
      rw [show (α - nv + nv : ℤ) = α by ring] at this
      exact this.symm
    · refine build_from_pair Dswap degS connS disS stepS hGS α nv hnv_lo hnv_hi ?_ ?_
      · have := hD1_of_t (α - nv) h1
        rw [show (α - nv + nv : ℤ) = α by ring] at this
        simpa [Dswap] using this.symm
      · simpa [Dswap] using hD0_of_f (α + g) h2
  -- Otherwise both fu and fv are periodic, yielding a contradiction!
  exfalso
  push Not at hαu hαv
  have hfu_per : ∀ x, fu (x + ((g : ℤ) + nu)) = fu x := fun x => by
    have := hαu (x + nu)
    rw [show x + nu - nu = x by ring, show x + nu + (g : ℤ) = x + ((g : ℤ) + nu) by ring] at this
    exact this.symm
  have hfv_per : ∀ x, fv (x + ((g : ℤ) + nv)) = fv x := fun x => by
    have := hαv (x + nv)
    rw [show x + nv - nv = x by ring, show x + nv + (g : ℤ) = x + ((g : ℤ) + nv) by ring] at this
    exact this.symm
  have hfu_M : ∀ x, fu (x + (M : ℤ)) = fu x := fun x => by
    dsimp [fu, mkAdj]
    have h1 : (⟨(x + (M : ℤ)) • y, inE _⟩ : E) = ⟨x • y, inE x⟩ :=
      Subtype.ext ((hy' _ _).2 (by simp))
    have h2 : (⟨(x + (M : ℤ) + nu) • y, inE _⟩ : E) = ⟨(x + nu) • y, inE _⟩ :=
      Subtype.ext ((hy' _ _).2 (by simp))
    simp only [h1, h2]
  have hfv_M : ∀ x, fv (x + (M : ℤ)) = fv x := fun x => by
    dsimp [fv, mkAdj]
    have h1 : (⟨(x + (M : ℤ)) • y, inE _⟩ : E) = ⟨x • y, inE x⟩ :=
      Subtype.ext ((hy' _ _).2 (by simp))
    have h2 : (⟨(x + (M : ℤ) + nv) • y, inE _⟩ : E) = ⟨(x + nv) • y, inE _⟩ :=
      Subtype.ext ((hy' _ _).2 (by simp))
    simp only [h1, h2]
  -- Step A: gcd(g + nu, 2g) = 2, so fu has period 2
  have hgcd_gu : (Int.gcd ((g : ℤ) + nu) (M : ℤ) : ℤ) ∣ 2 := by
    have h1 : (Int.gcd ((g : ℤ) + nu) (M : ℤ) : ℤ) ∣ 2 * nu := by
      have ha : (Int.gcd ((g : ℤ) + nu) (M : ℤ) : ℤ) ∣ (g : ℤ) + nu := Int.gcd_dvd_left _ _
      have hb : (Int.gcd ((g : ℤ) + nu) (M : ℤ) : ℤ) ∣ (M : ℤ) := Int.gcd_dvd_right _ _
      have : 2 * nu = 2 * ((g : ℤ) + nu) - (M : ℤ) := by omega
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right ha 2) hb
    have h2 : (Int.gcd ((g : ℤ) + nu) (M : ℤ) : ℤ) ∣ 2 * (M : ℤ) :=
      dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) 2
    have h3 : (Int.gcd ((g : ℤ) + nu) (M : ℤ) : ℤ) ∣ (Int.gcd (2 * nu) (2 * (M : ℤ)) : ℤ) := by
      exact_mod_cast Int.dvd_gcd h1 h2
    have h4 : Int.gcd (2 * nu) (2 * (M : ℤ)) = 2 * Int.gcd nu (M : ℤ) := by
      rw [Int.gcd_mul_left]; norm_num
    rw [h4, hgcd_u, mul_one] at h3
    exact h3
  have hfu_par : ∀ x, fu (x + 2) = fu x := bool_periodic_of_dvd hfu_per hfu_M hgcd_gu
  have hfu_mod2 : ∀ x, fu x = fu (x % 2) := fun x => by
    have : x = x % 2 + 2 * (x / 2) := by omega
    conv_lhs => rw [this]
    induction (x / 2) using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show x % 2 + 2 * ((n : ℤ) + 1) = (x % 2 + 2 * (n : ℤ)) + 2 by ring, hfu_par, ih]
    | pred n ih =>
      have hsub : ∀ z, fu (z - 2) = fu z := fun z => by
        have := hfu_par (z - 2); simpa using this.symm
      rw [show x % 2 + 2 * (-(n : ℤ) - 1) = (x % 2 + 2 * (-(n : ℤ))) - 2 by ring, hsub, ih]
  -- Step B: fu 0 ≠ fu 1 (otherwise one cycle has no u-edges, hence only v-edges, disconnected!)
  have hfu01 : fu 0 ≠ fu 1 := by
    intro heq
    have hconst : ∀ x, fu x = fu 0 := fun x => by
      rw [hfu_mod2 x]
      have : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases this with h | h <;> simp [h, heq]
    -- Show that for whichever cycle r lacks all u-edges, every edge has diff in ⟨y + y⟩
    have reach_even : ∀ (r : Fin 2), (∀ x, ¬ (D r).Adj ⟨x • y, inE x⟩ ⟨(x + nu) • y, inE _⟩) →
        ∀ w₁ w₂ : E, (D r).Reachable w₁ w₂ → ((w₁ : A) - w₂) ∈ AddSubgroup.zmultiples (y + y) := by
      intro r hno w₁ w₂ hr
      obtain ⟨p⟩ := hr
      induction p with
      | nil => simp
      | @cons a b c hab _ ih =>
        have hstep : (a : A) - b ∈ AddSubgroup.zmultiples (y + y) := by
          rcases (adjD.1 ⟨r, hab⟩).2 with hf | hf
          · rcases (hF_eq _).1 hf with h | h | h | h
            · obtain ⟨x, hx⟩ := b.2
              dsimp only at hx
              exfalso; apply hno x
              have hb : (⟨x • y, inE x⟩ : E) = b := Subtype.ext hx
              have ha : (⟨(x + nu) • y, inE _⟩ : E) = a := Subtype.ext (by
                change (x + nu) • y = a
                rw [add_smul, hx]; change (b : A) + u' = a
                have : (a : A) - b = u' := h
                rw [← this]; abel)
              rw [hb, ha]; exact hab.symm
            · obtain ⟨x, hx⟩ := a.2
              dsimp only at hx
              exfalso; apply hno x
              have ha : (⟨x • y, inE x⟩ : E) = a := Subtype.ext hx
              have hb : (⟨(x + nu) • y, inE _⟩ : E) = b := Subtype.ext (by
                change (x + nu) • y = b
                rw [add_smul, hx]; change (a : A) + u' = b
                have : (a : A) - b = -u' := h
                have : (b : A) - a = u' := by rw [← neg_sub, this, neg_neg]
                rw [← this]; abel)
              rw [ha, hb]; exact hab
            · rw [h]; exact hv'_pm.elim (fun he => he ▸ hv_even)
                (fun he => he ▸ neg_mem hv_even)
            · rw [h]; exact neg_mem (hv'_pm.elim (fun he => he ▸ hv_even)
                (fun he => he ▸ neg_mem hv_even))
          · rcases (hF_eq _).1 hf with h | h | h | h
            · obtain ⟨x, hx⟩ := a.2
              dsimp only at hx
              exfalso; apply hno x
              have ha : (⟨x • y, inE x⟩ : E) = a := Subtype.ext hx
              have hb : (⟨(x + nu) • y, inE _⟩ : E) = b := Subtype.ext (by
                change (x + nu) • y = b
                rw [add_smul, hx]; change (a : A) + u' = b
                have : (b : A) - a = u' := h
                rw [← this]; abel)
              rw [ha, hb]; exact hab
            · obtain ⟨x, hx⟩ := b.2
              dsimp only at hx
              exfalso; apply hno x
              have hb : (⟨x • y, inE x⟩ : E) = b := Subtype.ext hx
              have ha : (⟨(x + nu) • y, inE _⟩ : E) = a := Subtype.ext (by
                change (x + nu) • y = a
                rw [add_smul, hx]; change (b : A) + u' = a
                have : (b : A) - a = -u' := h
                have : (a : A) - b = u' := by rw [← neg_sub, this, neg_neg]
                rw [← this]; abel)
              rw [hb, ha]; exact hab.symm
            · have : (a : A) - b = -v' := by rw [← neg_sub, h]
              rw [this]; exact neg_mem (hv'_pm.elim (fun he => he ▸ hv_even)
                (fun he => he ▸ neg_mem hv_even))
            · have : (a : A) - b = v' := by rw [← neg_sub, h, neg_neg]
              rw [this]; exact hv'_pm.elim (fun he => he ▸ hv_even)
                (fun he => he ▸ neg_mem hv_even)
        have := (AddSubgroup.zmultiples (y + y)).add_mem hstep ih
        simpa [sub_add_sub_cancel] using this
    cases hf0 : fu 0
    · have hno : ∀ x, ¬ (D 1).Adj ⟨x • y, inE x⟩ ⟨(x + nu) • y, inE _⟩ := fun x hx => by
        have := hconst x; rw [hf0] at this; simp [fu, mkAdj, hx] at this
      have hy_ev := reach_even 1 hno ⟨y, AddSubgroup.mem_zmultiples y⟩ ⟨0, E.zero_mem⟩
        ((connD 1).preconnected _ _)
      obtain ⟨k, hk⟩ := hy_ev
      dsimp only at hk
      obtain ⟨q, hq⟩ := (hy' (2 * k) 1).1 (by
        have h1 : (2 * k) • y = k • (y + y) := by rw [mul_smul, two_smul, smul_add]
        rw [h1, hk]; simp)
      have : 2 * k - 1 = 2 * ((g : ℤ) * q) := by rw [hq]; push_cast [hM_eq]; ring
      omega
    · have hno : ∀ x, ¬ (D 0).Adj ⟨x • y, inE x⟩ ⟨(x + nu) • y, inE _⟩ := fun x hx => by
        have h1 : fu x = true := by rw [hconst x, hf0]
        exact not_both x nu hx (by simpa [fu, mkAdj] using h1)
      have hy_ev := reach_even 0 hno ⟨y, AddSubgroup.mem_zmultiples y⟩ ⟨0, E.zero_mem⟩
        ((connD 0).preconnected _ _)
      obtain ⟨k, hk⟩ := hy_ev
      dsimp only at hk
      obtain ⟨q, hq⟩ := (hy' (2 * k) 1).1 (by
        have h1 : (2 * k) • y = k • (y + y) := by rw [mul_smul, two_smul, smul_add]
        rw [h1, hk]; simp)
      have : 2 * k - 1 = 2 * ((g : ℤ) * q) := by rw [hq]; push_cast [hM_eq]; ring
      omega
  -- Step C: ∀ x, fu (x - nu) ≠ fu x
  have hfu_alt : ∀ x, fu (x - nu) ≠ fu x := fun x => by
    rw [hfu_mod2 (x - nu), hfu_mod2 x]
    have h1 : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases h1 with h | h
    · have : (x - nu) % 2 = 1 := by omega
      rw [h, this]; exact hfu01.symm
    · have : (x - nu) % 2 = 0 := by omega
      rw [h, this]; exact hfu01
  -- Step D: degree-2 counting at vertex x • y forces fv (x - nv) ≠ fv x
  have hfv_alt : ∀ x, fv (x - nv) ≠ fv x := by
    intro x heq
    set vx : E := ⟨x • y, inE x⟩
    set n1 : E := ⟨(x + nu) • y, inE _⟩
    set n2 : E := ⟨(x - nu) • y, inE _⟩
    set n3 : E := ⟨(x + nv) • y, inE _⟩
    set n4 : E := ⟨(x - nv) • y, inE _⟩
    have hne : ∀ a b : ℤ, -(M : ℤ) < a - b → a - b < M → a ≠ b →
        (⟨a • y, inE a⟩ : E) ≠ ⟨b • y, inE b⟩ := fun a b h1 h2 h3 he => by
      have := Int.eq_zero_of_abs_lt_dvd ((hy' a b).1 (congrArg Subtype.val he))
        (abs_lt.2 ⟨h1, h2⟩)
      omega
    have h12 : n1 ≠ n2 := hne _ _ (by omega) (by omega) (by omega)
    have h13 : n1 ≠ n3 := hne _ _ (by omega) (by omega) (by omega)
    have h14 : n1 ≠ n4 := hne _ _ (by omega) (by omega) (by omega)
    have h23 : n2 ≠ n3 := hne _ _ (by omega) (by omega) (by omega)
    have h24 : n2 ≠ n4 := hne _ _ (by omega) (by omega) (by omega)
    have h34 : n3 ≠ n4 := hne _ _ (by omega) (by omega) (by omega)
    have hnb_sub : (D 1).neighborSet vx ⊆ ({n1, n2, n3, n4} : Finset E) := by
      intro w hw
      have hf := (adjD.1 ⟨1, hw⟩).2
      have hmem : (w : A) - x • y ∈ F := by
        rcases hf with h | h
        · have := negF _ h; simpa [neg_sub] using this
        · exact h
      rcases (hF_eq _).1 hmem with h | h | h | h
      · have : w = n1 := Subtype.ext (by
          change (w : A) = (x + nu) • y; rw [add_smul]; have : (w : A) - x • y = nu • y := h
          rw [← this]; abel)
        simp [this]
      · have : w = n2 := Subtype.ext (by
          change (w : A) = (x - nu) • y; rw [sub_smul, sub_eq_add_neg]
          have : (w : A) - x • y = -(nu • y) := h
          rw [← this]; abel)
        simp [this]
      · have : w = n3 := Subtype.ext (by
          change (w : A) = (x + nv) • y; rw [add_smul]; have : (w : A) - x • y = nv • y := h
          rw [← this]; abel)
        simp [this]
      · have : w = n4 := Subtype.ext (by
          change (w : A) = (x - nv) • y; rw [sub_smul, sub_eq_add_neg]
          have : (w : A) - x • y = -(nv • y) := h
          rw [← this]; abel)
        simp [this]
    have h1_iff : n1 ∈ (D 1).neighborSet vx ↔ fu x = true := by simp [fu, mkAdj, vx, n1]
    have h2_iff : n2 ∈ (D 1).neighborSet vx ↔ fu (x - nu) = true := by
      simp only [SimpleGraph.mem_neighborSet, fu, mkAdj, decide_eq_true_eq]
      have : (⟨(x - nu + nu) • y, inE _⟩ : E) = vx := Subtype.ext (by
        change (x - nu + nu) • y = x • y; rw [sub_add_cancel])
      rw [this, SimpleGraph.adj_comm]
    have h3_iff : n3 ∈ (D 1).neighborSet vx ↔ fv x = true := by simp [fv, mkAdj, vx, n3]
    have h4_iff : n4 ∈ (D 1).neighborSet vx ↔ fv (x - nv) = true := by
      simp only [SimpleGraph.mem_neighborSet, fv, mkAdj, decide_eq_true_eq]
      have : (⟨(x - nv + nv) • y, inE _⟩ : E) = vx := Subtype.ext (by
        change (x - nv + nv) • y = x • y; rw [sub_add_cancel])
      rw [this, SimpleGraph.adj_comm]
    have hcard : (({n1, n2, n3, n4} : Finset E).filter (· ∈ (D 1).neighborSet vx)).card = 2 := by
      have hset : (({n1, n2, n3, n4} : Finset E).filter (· ∈ (D 1).neighborSet vx) : Set E) =
          (D 1).neighborSet vx := by
        ext w; simp only [Finset.mem_coe, Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hnb_sub h, h⟩⟩
      have hd := degD 1 vx
      rw [← hset, Set.encard_coe_eq_coe_finsetCard] at hd
      exact_mod_cast hd
    have hfilter_add : ∀ (P : E → Prop) [DecidablePred P] (a : E) (s : Finset E), a ∉ s →
        (insert a s |>.filter P).card = (if P a then 1 else 0) + (s.filter P).card := by
      intro P _ a s ha
      rw [Finset.filter_insert]
      by_cases hPa : P a
      · simp [hPa, Finset.card_insert_of_notMem (fun hm => ha (Finset.mem_filter.1 hm).1)]
        omega
      · simp [hPa]
    have hcnt : (if fu x = true then 1 else 0) + (if fu (x - nu) = true then 1 else 0) +
        (if fv x = true then 1 else 0) + (if fv (x - nv) = true then 1 else 0) = 2 := by
      have h1_not : n1 ∉ ({n2, n3, n4} : Finset E) := by simp [h12, h13, h14]
      have h2_not : n2 ∉ ({n3, n4} : Finset E) := by simp [h23, h24]
      have h3_not : n3 ∉ ({n4} : Finset E) := by simp [h34]
      rw [hfilter_add _ n1 {n2, n3, n4} h1_not,
        hfilter_add _ n2 {n3, n4} h2_not,
        hfilter_add _ n3 {n4} h3_not,
        Finset.filter_singleton] at hcard
      have hs4 : (if n4 ∈ (D 1).neighborSet vx then ({n4} : Finset E) else ∅).card =
          if n4 ∈ (D 1).neighborSet vx then 1 else 0 := by split_ifs <;> simp
      rw [hs4] at hcard
      simp only [h1_iff, h2_iff, h3_iff, h4_iff] at hcard
      omega
    have hu_sum := hfu_alt x
    have h4way : ∀ a b c d : Bool, b ≠ a → d = c →
        (if a = true then 1 else 0) + (if b = true then 1 else 0) +
          (if c = true then 1 else 0) + (if d = true then 1 else 0) ≠ 2 := by
      decide
    exact h4way (fu x) (fu (x - nu)) (fv x) (fv (x - nv)) hu_sum heq hcnt
  -- Step E: fv g ≠ fv 0
  have hfv_g_ne : fv (g : ℤ) ≠ fv 0 := by
    have h1 := hfv_alt ((g : ℤ) + nv)
    rw [add_sub_cancel_right] at h1
    have h2 : fv ((g : ℤ) + nv) = fv 0 := by simpa using hfv_per 0
    rwa [h2] at h1
  -- Step F: gcd(g + nv, 2g) ∣ g (since g + nv is odd), so fv g = fv 0!
  have hgcd_gv : (Int.gcd ((g : ℤ) + nv) (M : ℤ) : ℤ) ∣ (g : ℤ) := by
    have hd1 : (Int.gcd ((g : ℤ) + nv) (M : ℤ) : ℤ) ∣ (g : ℤ) + nv := Int.gcd_dvd_left _ _
    have hd2 : (Int.gcd ((g : ℤ) + nv) (M : ℤ) : ℤ) ∣ 2 * (g : ℤ) := by
      have hdiv := Int.gcd_dvd_right ((g : ℤ) + nv) (M : ℤ)
      have hM2 : (M : ℤ) = 2 * (g : ℤ) := by omega
      exact dvd_trans hdiv (by rw [hM2])
    have hodd_d : (Int.gcd ((g : ℤ) + nv) (M : ℤ) : ℤ) % 2 = 1 := by
      by_contra h
      have h2d : (2 : ℤ) ∣ (Int.gcd ((g : ℤ) + nv) (M : ℤ) : ℤ) := by omega
      have h2gnv : (2 : ℤ) ∣ (g : ℤ) + nv := h2d.trans hd1
      omega
    have hcop : IsCoprime (Int.gcd ((g : ℤ) + nv) (M : ℤ) : ℤ) 2 := by
      refine Int.isCoprime_iff_gcd_eq_one.2 ?_
      have hdiv : Int.gcd (Int.gcd ((g : ℤ) + nv) (M : ℤ) : ℤ) 2 ∣ 2 :=
        Int.ofNat_dvd.1 (Int.gcd_dvd_right _ _)
      have hne2 : Int.gcd (Int.gcd ((g : ℤ) + nv) (M : ℤ) : ℤ) 2 ≠ 2 := by
        intro h2
        have : (2 : ℤ) ∣ (Int.gcd ((g : ℤ) + nv) (M : ℤ) : ℤ) := by
          have := Int.gcd_dvd_left (Int.gcd ((g : ℤ) + nv) (M : ℤ) : ℤ) 2
          rwa [h2] at this
        omega
      have hle : Int.gcd (Int.gcd ((g : ℤ) + nv) (M : ℤ) : ℤ) 2 ≤ 2 :=
        Nat.le_of_dvd (by decide) hdiv
      have hpos : 0 < Int.gcd (Int.gcd ((g : ℤ) + nv) (M : ℤ) : ℤ) 2 :=
        Nat.pos_of_dvd_of_pos hdiv (by decide)
      omega
    exact hcop.dvd_of_dvd_mul_left hd2
  have hfv_g_eq : fv (g : ℤ) = fv 0 := by
    have := bool_periodic_of_dvd hfv_per hfv_M hgcd_gv 0
    simpa using this
  exact hfv_g_ne hfv_g_eq

end EightSteps
