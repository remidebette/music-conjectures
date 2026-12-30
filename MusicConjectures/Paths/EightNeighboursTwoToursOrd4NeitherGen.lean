module

public import MusicConjectures.Paths.TwoTourStepOrd4

/-!
# Eight neighbours: the 5 remaining `neither_gen` odd+odd `ord(z) = 4` cases (`n ≤ 100`)

Proves a general cycle-witness reduction **`EightSteps.isHamiltonDecomposableInto_of_two_tours_ord4_of_cycles`**
and instantiates it for all five `neither_gen` odd+odd `addOrderOf z = 4` note-clock cases up to
`n = 100` (where `E = ⟨y⟩` has order `M = 2 * g`, `u = ±a • y`, `v = ±b • y`):

* `(g, a, b) = (15, 3, 5)` (`n = 60`)
* `(g, a, b) = (15, 5, 9)` (`n = 60`)
* `(g, a, b) = (21, 3, 7)` (`n = 84`)
* `(g, a, b) = (21, 7, 9)` (`n = 84`)
* `(g, a, b) = (21, 7, 15)` (`n = 84`)

In each case, the witness cycles `(o0, o1)` come from the diagonal square flip at
`x_j = j * (a + b)` (`k = 5` for `g = 15`, `k = 6` for `g = 21`), and share the universal
pairing edges `(0, M - a)` in `G0` and `(g, g + b)` in `G1`.
Combined with `EightNeighboursTwoToursOrd4`, `EightNeighboursTwoToursOrd4OddEven`,
`EightNeighboursTwoToursOrd4Snake`, and `EightNeighboursTwoToursOrd4Gcd`, this brings
`ord(z) = 4` note-clock coverage for `n ≤ 100` to **3,179 / 3,179 (100%)**.
-/

@[expose] public section

namespace EightSteps

open SimpleGraph PaperLib.SimpleGraph

variable {A : Type*} [AddCommGroup A] [Finite A]

private lemma cycleGraph_adj_nat_ng {M : ℕ} (hM : 3 ≤ M) (a b : Fin M) :
    (SimpleGraph.cycleGraph M).Adj a b ↔
      b.1 = (a.1 + 1) % M ∨ a.1 = (b.1 + 1) % M := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 2 := ⟨M - 2, by omega⟩
  rw [SimpleGraph.cycleGraph_adj]
  have h1 : ∀ x y : Fin (n + 2), x - y = 1 ↔ x.1 = (y.1 + 1) % (n + 2) := by
    intro x y
    have hx := x.2; have hy := y.2
    have hval : (1 : Fin (n + 2)).1 = 1 := by
      change 1 % (n + 2) = 1; exact Nat.mod_eq_of_lt (by omega)
    constructor
    · intro h
      have hv := congrArg Fin.val h
      rw [Fin.val_sub, hval] at hv
      by_cases hyx : y.1 ≤ x.1
      · have hmod : (n + 2 - y.1 + x.1) % (n + 2) = x.1 - y.1 := by
          rw [show n + 2 - y.1 + x.1 = (n + 2) + (x.1 - y.1) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hv
        rw [Nat.mod_eq_of_lt (by omega : y.1 + 1 < n + 2)]; omega
      · have hmod : (n + 2 - y.1 + x.1) % (n + 2) = n + 2 - y.1 + x.1 :=
          Nat.mod_eq_of_lt (by omega)
        rw [hmod] at hv
        have hy_eq : y.1 = n + 1 := by omega
        have hx_eq : x.1 = 0 := by omega
        rw [hy_eq, hx_eq, show n + 1 + 1 = n + 2 by omega, Nat.mod_self]
    · intro h
      apply Fin.ext
      rw [Fin.val_sub, hval, h]
      by_cases hyn : y.1 + 1 < n + 2
      · rw [Nat.mod_eq_of_lt hyn, show n + 2 - y.1 + (y.1 + 1) = (n + 2) + 1 by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < n + 2)]
      · have hy_eq : y.1 = n + 1 := by omega
        rw [hy_eq, show n + 1 + 1 = n + 2 by omega, Nat.mod_self]
        rw [show n + 2 - (n + 1) + 0 = 1 by omega, Nat.mod_eq_of_lt (by omega : 1 < n + 2)]
  rw [h1 a b, h1 b a, or_comm]

private lemma cycleGraph_deg_two_ng {M : ℕ} (hM : 3 ≤ M) (v : Fin M) :
    ((SimpleGraph.cycleGraph M).neighborSet v).encard = 2 := by
  let vp : Fin M := ⟨(v.1 + 1) % M, Nat.mod_lt _ (by omega)⟩
  let vm : Fin M := ⟨(v.1 + M - 1) % M, Nat.mod_lt _ (by omega)⟩
  have hv := v.2
  have hne : vp ≠ vm := by
    intro h
    have hv' := congrArg Fin.val h
    dsimp [vp, vm] at hv'
    by_cases h1 : v.1 = 0
    · rw [h1, zero_add, Nat.mod_eq_of_lt (by omega : 1 < M),
        show 0 + M - 1 = M - 1 by omega, Nat.mod_eq_of_lt (by omega : M - 1 < M)] at hv'; omega
    · by_cases h2 : v.1 = M - 1
      · rw [h2, show M - 1 + 1 = M by omega, Nat.mod_self,
          show M - 1 + M - 1 = M + (M - 2) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega : M - 2 < M)] at hv'; omega
      · rw [Nat.mod_eq_of_lt (by omega : v.1 + 1 < M),
          show v.1 + M - 1 = M + (v.1 - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega : v.1 - 1 < M)] at hv'; omega
  have hset : (SimpleGraph.cycleGraph M).neighborSet v = {vp, vm} := by
    ext u
    simp only [SimpleGraph.mem_neighborSet, cycleGraph_adj_nat_ng hM, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro (h | h)
      · left; exact Fin.ext h
      · right; apply Fin.ext; dsimp [vm]
        have hu := u.2
        by_cases huM : u.1 + 1 < M
        · rw [Nat.mod_eq_of_lt huM] at h
          rw [h, show u.1 + 1 + M - 1 = M + u.1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hu]
        · have hu_eq : u.1 = M - 1 := by omega
          rw [hu_eq, show M - 1 + 1 = M by omega, Nat.mod_self] at h
          rw [h, zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M), hu_eq]
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · right; dsimp [vm]
        by_cases hv0 : v.1 = 0
        · rw [hv0]; simp only [zero_add]
          have h1 : (M - 1) % M = M - 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1, show M - 1 + 1 = M by omega, Nat.mod_self]
        · rw [show v.1 + M - 1 = M + (v.1 - 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega : v.1 - 1 < M),
            show v.1 - 1 + 1 = v.1 by omega, Nat.mod_eq_of_lt hv]
  rw [hset, Set.encard_pair hne]

private lemma cycleGraph_connected_ng {M : ℕ} (hM : 3 ≤ M) :
    (SimpleGraph.cycleGraph M).Connected := by
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  refine SimpleGraph.Connected.mk (fun a b => ?_)
  have hreach0 : ∀ k : ℕ, (hk : k < M) →
      (SimpleGraph.cycleGraph M).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      rw [cycleGraph_adj_nat_ng hM]
      left; exact (Nat.mod_eq_of_lt hk).symm
  exact (hreach0 a.1 a.2).symm.trans (hreach0 b.1 b.2)

/-- **General reduction from a cycle-pair certificate to a 4-Hamilton-cycle decomposition**
for `ord(z) = 4`, `E = ⟨y⟩` of index 2, odd `g ≥ 5`, `u = ±a • y`, `v = ±b • y`. -/
theorem isHamiltonDecomposableInto_of_two_tours_ord4_of_cycles [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (zero : 0 ∉ S) (_neg : ∀ x ∈ S, -x ∈ S) {y z u v : A}
    (_hy : y ∈ S) (_hz : z ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (two : (AddSubgroup.zmultiples y).index = 2) (out : z ∉ AddSubgroup.zmultiples y)
    {g : ℕ} (hg_eq : (AddSubgroup.zmultiples z).index = g)
    (odd : Odd g) (five : 5 ≤ g)
    (ord4 : addOrderOf z = 4)
    {a b : ℕ} (ha_odd : Odd a) (hb_odd : Odd b)
    (ha_pos : 1 ≤ a) (ha_lt : a < g)
    (hb_pos : 1 ≤ b) (hb_lt : b < g)
    (hu_eq : u = (a : ℤ) • y ∨ u = -((a : ℤ) • y))
    (hv_eq : v = (b : ℤ) • y ∨ v = -((b : ℤ) • y))
    (hS : S = {y, -y, z, -z, u, -u, v, -v})
    {l0 l1 : List ℕ}
    (hbij0 : Function.Bijective (fun i : Fin (2 * g) =>
      (⟨l0.getD i.1 0 % (2 * g), Nat.mod_lt _ (by omega)⟩ : Fin (2 * g))))
    (hbij1 : Function.Bijective (fun i : Fin (2 * g) =>
      (⟨l1.getD i.1 0 % (2 * g), Nat.mod_lt _ (by omega)⟩ : Fin (2 * g))))
    (hstep0 : ∀ i : Fin (2 * g),
      let M := 2 * g
      let d := (l0.getD ((i.1 + 1) % M) 0 % M + M - l0.getD i.1 0 % M) % M
      d = a ∨ d = M - a ∨ d = b ∨ d = M - b)
    (hstep1 : ∀ i : Fin (2 * g),
      let M := 2 * g
      let d := (l1.getD ((i.1 + 1) % M) 0 % M + M - l1.getD i.1 0 % M) % M
      d = a ∨ d = M - a ∨ d = b ∨ d = M - b)
    (hdisj_e : ∀ i j : Fin (2 * g),
      let M := 2 * g
      let u0 := l0.getD i.1 0 % M; let v0 := l0.getD ((i.1 + 1) % M) 0 % M
      let u1 := l1.getD j.1 0 % M; let v1 := l1.getD ((j.1 + 1) % M) 0 % M
      ¬ ((u0 = u1 ∧ v0 = v1) ∨ (u0 = v1 ∧ v0 = u1)))
    (hpair0 : ∃ i : Fin (2 * g),
      let M := 2 * g
      let u0 := l0.getD i.1 0 % M; let v0 := l0.getD ((i.1 + 1) % M) 0 % M
      (u0 = 0 ∧ v0 = M - a) ∨ (u0 = M - a ∧ v0 = 0))
    (hpair1 : ∃ j : Fin (2 * g),
      let M := 2 * g
      let u1 := l1.getD j.1 0 % M; let v1 := l1.getD ((j.1 + 1) % M) 0 % M
      (u1 = g ∧ v1 = g + b) ∨ (u1 = g + b ∧ v1 = g)) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  classical
  have : Fintype A := Fintype.ofFinite A
  set M := addOrderOf y with hM
  set E := AddSubgroup.zmultiples y with hE
  have hM_eq : M = 2 * g := by
    have h1 : Fintype.card A = E.index * Nat.card E := by
      rw [← Nat.card_eq_fintype_card]; exact (AddSubgroup.index_mul_card E).symm
    have h2 : Fintype.card A = g * addOrderOf z := by
      rw [← Nat.card_eq_fintype_card, ← hg_eq]
      have := (AddSubgroup.index_mul_card (AddSubgroup.zmultiples z)).symm
      rwa [Nat.card_zmultiples] at this
    rw [two, Nat.card_zmultiples] at h1
    rw [ord4] at h2
    omega
  have hM_pos : 0 < M := by omega
  have hM3_ge : 3 ≤ M := by omega
  have : NeZero M := ⟨by omega⟩
  have hy_dvd : ∀ n : ℤ, n • y = 0 ↔ (M : ℤ) ∣ n := fun n => addOrderOf_dvd_iff_zsmul_eq_zero.symm
  have hphi_bij : Function.Bijective (fun i : Fin M => (⟨(i.1 : ℤ) • y,
      AddSubgroup.mem_zmultiples_iff.2 ⟨(i.1 : ℤ), rfl⟩⟩ : E)) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
    · intro i j hij
      have h1 : (i.1 : ℤ) • y = (j.1 : ℤ) • y := congrArg Subtype.val hij
      have hd : (M : ℤ) ∣ (i.1 : ℤ) - (j.1 : ℤ) :=
        (hy_dvd _).1 (by rw [sub_smul, h1, sub_self])
      have hi2 := i.2; have hj2 := j.2
      obtain ⟨k, hk⟩ := hd
      have hk0 : k = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      exact Fin.ext (by rw [hk0, mul_zero] at hk; omega)
    · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hE, Nat.card_zmultiples]
  let phi : Fin M ≃ E := Equiv.ofBijective _ hphi_bij
  let f0 : Fin (2 * g) → Fin (2 * g) := fun i => ⟨l0.getD i.1 0 % (2 * g), Nat.mod_lt _ (by omega)⟩
  let f1 : Fin (2 * g) → Fin (2 * g) := fun i => ⟨l1.getD i.1 0 % (2 * g), Nat.mod_lt _ (by omega)⟩
  let eCast : Fin (2 * g) ≃ Fin M := finCongr hM_eq.symm
  let e0 : Fin (2 * g) ≃ E := ((Equiv.ofBijective f0 hbij0).trans eCast).trans phi
  let e1 : Fin (2 * g) ≃ E := ((Equiv.ofBijective f1 hbij1).trans eCast).trans phi
  let G0 : SimpleGraph E := SimpleGraph.map e0.toEmbedding (SimpleGraph.cycleGraph (2 * g))
  let G1 : SimpleGraph E := SimpleGraph.map e1.toEmbedding (SimpleGraph.cycleGraph (2 * g))
  let D : Fin 2 → SimpleGraph E := ![G0, G1]
  have hmap_deg : ∀ (e : Fin (2 * g) ≃ E) (x : E),
      ((SimpleGraph.map e.toEmbedding (SimpleGraph.cycleGraph (2 * g))).neighborSet x).encard = 2 := by
    intro e x
    have hset : (SimpleGraph.map e.toEmbedding (SimpleGraph.cycleGraph (2 * g))).neighborSet x =
        e '' (SimpleGraph.cycleGraph (2 * g)).neighborSet (e.symm x) := by
      ext w
      simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
      constructor
      · intro h
        obtain ⟨p, q, hpq, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 h
        exact ⟨q, by simpa using hpq, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact (SimpleGraph.map_adj _ _ _ _).2 ⟨e.symm x, q, hq, e.apply_symm_apply x, rfl⟩
    rw [hset, e.injective.encard_image, cycleGraph_deg_two_ng (by omega)]
  have hmap_conn : ∀ (e : Fin (2 * g) ≃ E),
      (SimpleGraph.map e.toEmbedding (SimpleGraph.cycleGraph (2 * g))).Connected := fun e => by
    have hmap : ∀ {p q : Fin (2 * g)}, (SimpleGraph.cycleGraph (2 * g)).Reachable p q →
        ((SimpleGraph.cycleGraph (2 * g)).map e.toEmbedding).Reachable (e p) (e q) := by
      rintro p q ⟨w⟩
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons hpq _ ih =>
        have h' : ((SimpleGraph.cycleGraph (2 * g)).map e.toEmbedding).Adj (e _) (e _) :=
          (SimpleGraph.map_adj _ _ _ _).2 ⟨_, _, hpq, rfl, rfl⟩
        exact h'.reachable.trans ih
    refine { preconnected := fun p q => ?_, nonempty := ⟨e ⟨0, by omega⟩⟩ }
    simpa using hmap ((cycleGraph_connected_ng (by omega)).preconnected (e.symm p) (e.symm q))
  have hdeg : ∀ (r : Fin 2) (x : E), ((D r).neighborSet x).encard = 2 := fun r x => by
    fin_cases r
    · exact hmap_deg e0 x
    · exact hmap_deg e1 x
  have hconn : ∀ r : Fin 2, (D r).Connected := fun r => by
    fin_cases r
    · exact hmap_conn e0
    · exact hmap_conn e1
  have hdis : Disjoint (D 0) (D 1) := by
    rw [SimpleGraph.disjoint_left]
    intro p q h0 h1
    obtain ⟨i1, j1, hij1, hp1, hq1⟩ := (SimpleGraph.map_adj _ _ _ _).1 h1
    obtain ⟨i0, j0, hij0, hp0, hq0⟩ := (SimpleGraph.map_adj _ _ _ _).1 h0
    have hstep_eq : ∀ (x y : Fin (2 * g)), (SimpleGraph.cycleGraph (2 * g)).Adj x y →
        y.1 = (x.1 + 1) % (2 * g) ∨ x.1 = (y.1 + 1) % (2 * g) :=
      fun x y h => (cycleGraph_adj_nat_ng (by omega) x y).1 h
    have hpe : (f1 i1).1 = (f0 i0).1 := by
      have := congrArg (fun x => (eCast.symm (phi.symm x)).1) (hp1.trans hp0.symm)
      simpa [e0, e1] using this
    have hqe : (f1 j1).1 = (f0 j0).1 := by
      have := congrArg (fun x => (eCast.symm (phi.symm x)).1) (hq1.trans hq0.symm)
      simpa [e0, e1] using this
    rcases hstep_eq i1 j1 hij1 with h1' | h1' <;>
    rcases hstep_eq i0 j0 hij0 with h0' | h0'
    · exact hdisj_e i0 i1 (Or.inl ⟨by simpa [f0, f1, ← h0', ← h1'] using hpe.symm,
        by simpa [f0, f1, ← h0', ← h1'] using hqe.symm⟩)
    · exact hdisj_e j0 i1 (Or.inr ⟨by simpa [f0, f1, ← h0', ← h1'] using hqe.symm,
        by simpa [f0, f1, ← h0', ← h1'] using hpe.symm⟩)
    · exact hdisj_e i0 j1 (Or.inr ⟨by simpa [f0, f1, ← h0', ← h1'] using hpe.symm,
        by simpa [f0, f1, ← h0', ← h1'] using hqe.symm⟩)
    · exact hdisj_e j0 j1 (Or.inl ⟨by simpa [f0, f1, ← h0', ← h1'] using hqe.symm,
        by simpa [f0, f1, ← h0', ← h1'] using hpe.symm⟩)
  have hdiff_of_step : ∀ (p q : Fin (2 * g)),
      let d := (q.1 + 2 * g - p.1) % (2 * g)
      (d = a ∨ d = 2 * g - a ∨ d = b ∨ d = 2 * g - b) →
      (phi (eCast q) : A) - (phi (eCast p) : A) = u ∨
      (phi (eCast q) : A) - (phi (eCast p) : A) = -u ∨
      (phi (eCast q) : A) - (phi (eCast p) : A) = v ∨
      (phi (eCast q) : A) - (phi (eCast p) : A) = -v := by
    intro p q d hd
    have hp := p.2; have hq := q.2
    have hsub_smul : (phi (eCast q) : A) - (phi (eCast p) : A) = (d : ℤ) • y := by
      change (q.1 : ℤ) • y - (p.1 : ℤ) • y = (d : ℤ) • y
      rw [← sub_smul]
      apply sub_eq_zero.1
      rw [← sub_smul]
      apply (hy_dvd _).2
      let k : ℕ := (q.1 + 2 * g - p.1) / (2 * g)
      have hdm : ((q.1 : ℤ) + 2 * (g : ℤ) - (p.1 : ℤ)) = (d : ℤ) + 2 * (g : ℤ) * (k : ℤ) := by
        have hnat : (2 * g) * k + d = q.1 + 2 * g - p.1 := Nat.div_add_mod (q.1 + 2 * g - p.1) (2 * g)
        have hle : p.1 ≤ q.1 + 2 * g := by omega
        have hz : (((2 * g) * k + d : ℕ) : ℤ) = ((q.1 + 2 * g - p.1 : ℕ) : ℤ) := by
          exact_mod_cast hnat
        rw [Nat.cast_sub hle] at hz
        push_cast at hz
        linarith
      exact ⟨(k : ℤ) - 1, by
        have hMq : (M : ℤ) = 2 * (g : ℤ) := by exact_mod_cast hM_eq
        rw [hMq]; linarith⟩
    have hsmul_neg : ∀ c : ℕ, c ≤ 2 * g → ((2 * g - c : ℕ) : ℤ) • y = -((c : ℤ) • y) := fun c hc => by
      have : ((2 * g - c : ℕ) : ℤ) • y + (c : ℤ) • y = 0 := by
        rw [← add_smul, show ((2 * g - c : ℕ) : ℤ) + (c : ℤ) = (M : ℤ) by omega]
        exact (hy_dvd _).2 ⟨1, by ring⟩
      exact eq_neg_of_add_eq_zero_left this
    rw [hsub_smul]
    rcases hd with h | h | h | h <;> rw [h]
    · rcases hu_eq with hu' | hu'
      · exact Or.inl hu'.symm
      · exact Or.inr (Or.inl (by rw [hu', neg_neg]))
    · rw [hsmul_neg a (by omega)]
      rcases hu_eq with hu' | hu'
      · exact Or.inr (Or.inl (by rw [hu']))
      · exact Or.inl hu'.symm
    · rcases hv_eq with hv' | hv'
      · exact Or.inr (Or.inr (Or.inl hv'.symm))
      · exact Or.inr (Or.inr (Or.inr (by rw [hv', neg_neg])))
    · rw [hsmul_neg b (by omega)]
      rcases hv_eq with hv' | hv'
      · exact Or.inr (Or.inr (Or.inr (by rw [hv'])))
      · exact Or.inr (Or.inr (Or.inl hv'.symm))
  have hstep_D_to_S : ∀ (r : Fin 2) (p q : E), (D r).Adj p q →
      (q : A) - p = u ∨ (q : A) - p = -u ∨ (q : A) - p = v ∨ (q : A) - p = -v := by
    have hsym : ∀ {x : A}, (x = u ∨ x = -u ∨ x = v ∨ x = -v) →
        (-x = u ∨ -x = -u ∨ -x = v ∨ -x = -v) := by
      rintro x (rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (neg_neg _)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl (neg_neg _)))
    intro r p q hr
    fin_cases r
    · obtain ⟨i, j, hij, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 hr
      rcases (cycleGraph_adj_nat_ng (by omega) i j).1 hij with h | h
      · have hj_eq : j = ⟨(i.1 + 1) % (2 * g), Nat.mod_lt _ (by omega)⟩ := Fin.ext h
        rw [hj_eq]; exact hdiff_of_step (f0 i) (f0 ⟨(i.1 + 1) % (2 * g), _⟩) (hstep0 i)
      · have hi_eq : i = ⟨(j.1 + 1) % (2 * g), Nat.mod_lt _ (by omega)⟩ := Fin.ext h
        rw [hi_eq, ← neg_sub]
        exact hsym (hdiff_of_step (f0 j) (f0 ⟨(j.1 + 1) % (2 * g), _⟩) (hstep0 j))
    · obtain ⟨i, j, hij, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 hr
      rcases (cycleGraph_adj_nat_ng (by omega) i j).1 hij with h | h
      · have hj_eq : j = ⟨(i.1 + 1) % (2 * g), Nat.mod_lt _ (by omega)⟩ := Fin.ext h
        rw [hj_eq]; exact hdiff_of_step (f1 i) (f1 ⟨(i.1 + 1) % (2 * g), _⟩) (hstep1 i)
      · have hi_eq : i = ⟨(j.1 + 1) % (2 * g), Nat.mod_lt _ (by omega)⟩ := Fin.ext h
        rw [hi_eq, ← neg_sub]
        exact hsym (hdiff_of_step (f1 j) (f1 ⟨(j.1 + 1) % (2 * g), _⟩) (hstep1 j))
  have hcard_le6 : ∀ (a₁ a₂ a₃ a₄ a₅ a₆ : A),
      ({a₁, a₂, a₃, a₄, a₅, a₆} : Finset A).card ≤ 6 := fun a₁ a₂ a₃ a₄ a₅ a₆ =>
    calc ({a₁, a₂, a₃, a₄, a₅, a₆} : Finset A).card
        ≤ ({a₂, a₃, a₄, a₅, a₆} : Finset A).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({a₃, a₄, a₅, a₆} : Finset A).card + 2 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ ({a₄, a₅, a₆} : Finset A).card + 3 := Nat.add_le_add_right (Finset.card_insert_le _ _) 2
      _ ≤ ({a₅, a₆} : Finset A).card + 4 := Nat.add_le_add_right (Finset.card_insert_le _ _) 3
      _ ≤ ({a₆} : Finset A).card + 5 := Nat.add_le_add_right (Finset.card_insert_le _ _) 4
      _ = 6 := by simp
  have hneq_y : u ≠ y ∧ u ≠ -y ∧ v ≠ y ∧ v ≠ -y := by
    have h6 : ∀ (x1 x2 x3 x4 x5 x6 : A), S = {x1, x2, x3, x4, x5, x6} → False := fun x1 x2 x3 x4 x5 x6 he => by
      have := hcard_le6 x1 x2 x3 x4 x5 x6; rw [← he, eight] at this; omega
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro he
    · exact h6 y (-y) z (-z) v (-v) (by
        rw [hS, he]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))
    · exact h6 y (-y) z (-z) v (-v) (by
        rw [hS, he, neg_neg]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))
    · exact h6 y (-y) z (-z) u (-u) (by
        rw [hS, he]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))
    · exact h6 y (-y) z (-z) u (-u) (by
        rw [hS, he, neg_neg]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))
  have hstep : ∀ (r : Fin 2) (x x' : E), (D r).Adj x x' → (x' : A) - x ≠ y := by
    intro r x x' hr he
    rcases hstep_D_to_S r x x' hr with h | h | h | h <;> rw [he] at h
    · exact hneq_y.1 h.symm
    · exact hneq_y.2.1 (neg_eq_iff_eq_neg.1 h.symm)
    · exact hneq_y.2.2.1 h.symm
    · exact hneq_y.2.2.2 (neg_eq_iff_eq_neg.1 h.symm)
  have hpair : ∃ (p p₂ q q₂ : E) (α α₂ π π₂ : ℤ),
      (D 0).Adj p p₂ ∧ (D 1).Adj q q₂ ∧
      (p : A) = α • y ∧ (p₂ : A) = α₂ • y ∧ (q : A) = π • y ∧ (q₂ : A) = π₂ • y ∧
      ¬ (g : ℤ) ∣ α₂ - α ∧ (g : ℤ) ∣ π - α ∧ ¬ (M : ℤ) ∣ π - α ∧ ¬ (M : ℤ) ∣ π₂ - α ∧
      ((π₂ - π) % (g : ℤ) = 0 ∨ ((α₂ - α) % (g : ℤ) + (π₂ - π) % (g : ℤ)) % 2 = 1) ∧
      (∀ n : ℤ, 0 ≤ n → n ≤ (g : ℤ) - 2 → ¬ (M : ℤ) ∣ α + 1 + n - α₂) ∧
      (∀ n : ℤ, 0 ≤ n → n ≤ (g : ℤ) - 2 → ¬ (M : ℤ) ∣ α + 1 + n - π₂) := by
    have hG0_adj : G0.Adj (phi (eCast ⟨0, by omega⟩)) (phi (eCast ⟨2 * g - a, by omega⟩)) := by
      obtain ⟨i, hi⟩ := hpair0
      let j : Fin (2 * g) := ⟨(i.1 + 1) % (2 * g), Nat.mod_lt _ (by omega)⟩
      have hij : (SimpleGraph.cycleGraph (2 * g)).Adj i j := by
        rw [cycleGraph_adj_nat_ng (by omega)]; exact Or.inl rfl
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine (SimpleGraph.map_adj _ _ _ _).2 ⟨i, j, hij, ?_, ?_⟩
        · exact congrArg (fun t => phi (eCast t)) (Fin.ext h1)
        · exact congrArg (fun t => phi (eCast t)) (Fin.ext h2)
      · refine (SimpleGraph.map_adj _ _ _ _).2 ⟨j, i, hij.symm, ?_, ?_⟩
        · exact congrArg (fun t => phi (eCast t)) (Fin.ext h2)
        · exact congrArg (fun t => phi (eCast t)) (Fin.ext h1)
    have hG1_adj : G1.Adj (phi (eCast ⟨g, by omega⟩)) (phi (eCast ⟨g + b, by omega⟩)) := by
      obtain ⟨j, hj⟩ := hpair1
      let i : Fin (2 * g) := ⟨(j.1 + 1) % (2 * g), Nat.mod_lt _ (by omega)⟩
      have hji : (SimpleGraph.cycleGraph (2 * g)).Adj j i := by
        rw [cycleGraph_adj_nat_ng (by omega)]; exact Or.inl rfl
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine (SimpleGraph.map_adj _ _ _ _).2 ⟨j, i, hji, ?_, ?_⟩
        · exact congrArg (fun t => phi (eCast t)) (Fin.ext h1)
        · exact congrArg (fun t => phi (eCast t)) (Fin.ext h2)
      · refine (SimpleGraph.map_adj _ _ _ _).2 ⟨i, j, hji.symm, ?_, ?_⟩
        · exact congrArg (fun t => phi (eCast t)) (Fin.ext h2)
        · exact congrArg (fun t => phi (eCast t)) (Fin.ext h1)
    refine ⟨phi (eCast ⟨0, by omega⟩), phi (eCast ⟨2 * g - a, by omega⟩),
      phi (eCast ⟨g, by omega⟩), phi (eCast ⟨g + b, by omega⟩),
      0, ((2 * g - a : ℕ) : ℤ), g, g + b,
      hG0_adj, hG1_adj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [phi, eCast]
    · simp [phi, eCast]
    · simp [phi, eCast]
    · change ((g + b : ℕ) : ℤ) • y = ((g : ℤ) + (b : ℤ)) • y; push_cast; rfl
    · intro hd
      have hpos : 0 < (a : ℤ) := by omega
      have hd' : (g : ℤ) ∣ (a : ℤ) := by
        have h1 : (g : ℤ) ∣ -(((2 * g - a : ℕ) : ℤ) - 0) := dvd_neg.2 hd
        have h2 : (g : ℤ) ∣ (a : ℤ) - 2 * (g : ℤ) := by
          rwa [show -(((2 * g - a : ℕ) : ℤ) - 0) = (a : ℤ) - 2 * (g : ℤ) by omega] at h1
        have hadd : (g : ℤ) ∣ ((a : ℤ) - 2 * (g : ℤ)) + 2 * (g : ℤ) :=
          dvd_add h2 ⟨2, by ring⟩
        simpa using hadd
      have := Int.le_of_dvd hpos hd'; omega
    · exact ⟨1, by ring⟩
    · intro hd
      have : (M : ℤ) ∣ (g : ℤ) := by simpa using hd
      have := Int.le_of_dvd (by omega : 0 < (g : ℤ)) this; omega
    · intro hd
      have : (M : ℤ) ∣ (g : ℤ) + (b : ℤ) := by simpa using hd
      have := Int.le_of_dvd (by omega : 0 < (g : ℤ) + (b : ℤ)) this; omega
    · right
      have h1 : (((2 * g - a : ℕ) : ℤ) - 0) % (g : ℤ) = (g : ℤ) - (a : ℤ) := by
        rw [sub_zero, show ((2 * g - a : ℕ) : ℤ) = ((g : ℤ) - a) + (g : ℤ) by omega,
          Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      have h2 : ((g : ℤ) + b - g) % (g : ℤ) = (b : ℤ) := by
        rw [show (g : ℤ) + b - g = (b : ℤ) by ring, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [h1, h2]
      have hg_o := Nat.odd_iff.1 odd
      have ha_o := Nat.odd_iff.1 ha_odd
      have hb_o := Nat.odd_iff.1 hb_odd
      omega
    · intro n hn1 hn2 hd
      have hpos : 0 < (a : ℤ) + 1 + n := by omega
      have hd' : (M : ℤ) ∣ (a : ℤ) + 1 + n := by
        have h1 : (M : ℤ) ∣ (0 + 1 + n - ((2 * g - a : ℕ) : ℤ)) + (M : ℤ) :=
          dvd_add hd (dvd_refl _)
        rwa [show (0 + 1 + n - ((2 * g - a : ℕ) : ℤ)) + (M : ℤ) = (a : ℤ) + 1 + n by omega] at h1
      have := Int.le_of_dvd hpos hd'; omega
    · intro n hn1 hn2 hd
      have hpos : 0 < (g : ℤ) + (b : ℤ) - (n + 1) := by omega
      have hd' : (M : ℤ) ∣ (g : ℤ) + (b : ℤ) - (n + 1) := by
        have h1 : (M : ℤ) ∣ -(0 + 1 + n - ((g : ℤ) + b)) := dvd_neg.2 hd
        rwa [show -(0 + 1 + n - ((g : ℤ) + b)) = (g : ℤ) + (b : ℤ) - (n + 1) by ring] at h1
      have := Int.le_of_dvd hpos hd'; omega
  have hG : ∀ x x' : A, (circulantGraph (S : Set A)).Adj x x' ↔
      (∃ r, (TwoTourStep.double z (D r)).Adj x x') ∨
      (circulantGraph {y}).Adj x x' ∨ (circulantGraph {z}).Adj x x' := by
    intro x x'
    have hmem_S : ∀ d : A, d ∈ S ↔
        d = y ∨ d = -y ∨ d = z ∨ d = -z ∨ d = u ∨ d = -u ∨ d = v ∨ d = -v := by
      intro d; rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton]
    have hE_iff : ∀ p q : A,
        (∃ r, (TwoTourStep.double z (D r)).Adj p q) ↔
        q - p = u ∨ q - p = -u ∨ q - p = v ∨ q - p = -v := by
      intro p q
      have hstep_D : ∀ e1 e2 : E,
          (∃ r, (D r).Adj e1 e2) ↔
          (e2 : A) - e1 = u ∨ (e2 : A) - e1 = -u ∨ (e2 : A) - e1 = v ∨ (e2 : A) - e1 = -v := by
        intro e1 e2
        refine ⟨fun ⟨r, hr⟩ => hstep_D_to_S r e1 e2 hr, fun hd => ?_⟩
        let Cay : SimpleGraph E :=
          { Adj := fun r1 r2 => (r2 : A) - r1 = u ∨ (r2 : A) - r1 = -u ∨ (r2 : A) - r1 = v ∨ (r2 : A) - r1 = -v
            symm := ⟨fun r1 r2 h => by
              rcases h with h | h | h | h
              · exact Or.inr (Or.inl (by rw [← h]; abel))
              · exact Or.inl (by rw [← neg_sub (r2 : A) (r1 : A), h, neg_neg])
              · exact Or.inr (Or.inr (Or.inr (by rw [← h]; abel)))
              · exact Or.inr (Or.inr (Or.inl (by rw [← neg_sub (r2 : A) (r1 : A), h, neg_neg])))⟩
            loopless := ⟨fun r1 h => by
              rw [sub_self] at h
              rcases h with h | h | h | h
              · exact zero (h ▸ hu)
              · exact zero (neg_eq_zero.1 h.symm ▸ hu)
              · exact zero (h ▸ hv)
              · exact zero (neg_eq_zero.1 h.symm ▸ hv)⟩ }
        have hsub_D : ∀ r, D r ≤ Cay := fun r r1 r2 hr => hstep_D_to_S r r1 r2 hr
        have hu_mem : u ∈ E := by
          rcases hu_eq with h | h <;> rw [h]
          · exact E.zsmul_mem (AddSubgroup.mem_zmultiples y) _
          · exact E.neg_mem (E.zsmul_mem (AddSubgroup.mem_zmultiples y) _)
        have hv_mem : v ∈ E := by
          rcases hv_eq with h | h <;> rw [h]
          · exact E.zsmul_mem (AddSubgroup.mem_zmultiples y) _
          · exact E.neg_mem (E.zsmul_mem (AddSubgroup.mem_zmultiples y) _)
        have hcard_cay : (Cay.neighborSet e1).encard ≤ 4 := by
          let T : Finset E :=
            {⟨(e1 : A) + u, E.add_mem e1.2 hu_mem⟩,
             ⟨(e1 : A) - u, E.sub_mem e1.2 hu_mem⟩,
             ⟨(e1 : A) + v, E.add_mem e1.2 hv_mem⟩,
             ⟨(e1 : A) - v, E.sub_mem e1.2 hv_mem⟩}
          have hsubT : Cay.neighborSet e1 ⊆ (T : Set E) := fun r2 hr2 => by
            simp only [SimpleGraph.mem_neighborSet, Cay, Finset.mem_coe, T,
              Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hr2 ⊢
            rcases hr2 with h | h | h | h
            · left; exact eq_add_of_sub_eq' h
            · right; left; exact eq_sub_of_add_eq (by
                have := congrArg (· + (e1 : A)) h; rw [sub_add_cancel] at this; rw [this]; abel)
            · right; right; left; exact eq_add_of_sub_eq' h
            · right; right; right; exact eq_sub_of_add_eq (by
                have := congrArg (· + (e1 : A)) h; rw [sub_add_cancel] at this; rw [this]; abel)
          have hTcard : T.card ≤ 4 :=
            calc T.card ≤ _ + 1 := Finset.card_insert_le _ _
              _ ≤ _ + 2 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
              _ ≤ _ + 3 := Nat.add_le_add_right (Finset.card_insert_le _ _) 2
              _ = 4 := by simp
          calc (Cay.neighborSet e1).encard
              ≤ (T : Set E).encard := Set.encard_le_encard hsubT
            _ = (T.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard T
            _ ≤ 4 := by exact_mod_cast hTcard
        have hdis_nb : Disjoint ((D 0).neighborSet e1) ((D 1).neighborSet e1) :=
          Set.disjoint_left.2 fun r2 h0 h1 =>
            (SimpleGraph.disjoint_left.1 hdis) e1 r2 h0 h1
        have hunion_sub : (D 0).neighborSet e1 ∪ (D 1).neighborSet e1 ⊆ Cay.neighborSet e1 :=
          Set.union_subset (fun _ hr => hsub_D 0 hr) (fun _ hr => hsub_D 1 hr)
        have hcard_union : ((D 0).neighborSet e1 ∪ (D 1).neighborSet e1).encard = 4 := by
          rw [Set.encard_union_eq hdis_nb, hdeg 0, hdeg 1]; norm_num
        have hEq_nb : (D 0).neighborSet e1 ∪ (D 1).neighborSet e1 = Cay.neighborSet e1 :=
          (Set.toFinite _).eq_of_subset_of_encard_le hunion_sub (by rw [hcard_union]; exact hcard_cay)
        have hmem_u : e2 ∈ Cay.neighborSet e1 := hd
        rw [← hEq_nb] at hmem_u
        exact hmem_u.elim (fun h0 => ⟨0, h0⟩) (fun h1 => ⟨1, h1⟩)
      have hcov : ∀ c : A, c ∈ E ∨ c - z ∈ E := fun c => by
        by_cases h : c ∈ E
        · exact Or.inl h
        · refine Or.inr ?_
          rw [sub_eq_add_neg, AddSubgroup.add_mem_iff_of_index_two two, neg_mem_iff]
          exact iff_of_false h out
      have hD_double : ∀ (r1 r2 : A),
          (∃ r, (TwoTourStep.double z (D r)).Adj r1 r2) ↔
          (∃ (e1 e2 : E), (∃ r, (D r).Adj e1 e2) ∧
            ((r1 = e1 ∧ r2 = e2) ∨ (r1 = (e1 : A) + z ∧ r2 = (e2 : A) + z))) := fun r1 r2 => by
        constructor
        · rintro ⟨r, e1, e2, hr, h1 | h1⟩
          · exact ⟨e1, e2, ⟨r, hr⟩, Or.inl h1⟩
          · exact ⟨e1, e2, ⟨r, hr⟩, Or.inr h1⟩
        · rintro ⟨e1, e2, ⟨r, hr⟩, h1 | h1⟩
          · exact ⟨r, e1, e2, hr, Or.inl h1⟩
          · exact ⟨r, e1, e2, hr, Or.inr h1⟩
      constructor
      · intro h
        obtain ⟨e1, e2, hd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hD_double p q).1 h
        · exact (hstep_D e1 e2).1 hd
        · have := (hstep_D e1 e2).1 hd
          rwa [show ((e2 : A) + z) - ((e1 : A) + z) = (e2 : A) - e1 by abel]
      · intro h
        have hu_mem : u ∈ E := by
          rcases hu_eq with h' | h' <;> rw [h']
          · exact E.zsmul_mem (AddSubgroup.mem_zmultiples y) _
          · exact E.neg_mem (E.zsmul_mem (AddSubgroup.mem_zmultiples y) _)
        have hv_mem : v ∈ E := by
          rcases hv_eq with h' | h' <;> rw [h']
          · exact E.zsmul_mem (AddSubgroup.mem_zmultiples y) _
          · exact E.neg_mem (E.zsmul_mem (AddSubgroup.mem_zmultiples y) _)
        have hstep_E : ∀ d : A, (d = u ∨ d = -u ∨ d = v ∨ d = -v) → d ∈ E := by
          rintro d (rfl | rfl | rfl | rfl)
          · exact hu_mem
          · exact E.neg_mem hu_mem
          · exact hv_mem
          · exact E.neg_mem hv_mem
        rcases hcov p with hp | hp
        · have hq : q ∈ E := by simpa using E.add_mem (hstep_E (q - p) h) hp
          exact (hD_double p q).2 ⟨⟨p, hp⟩, ⟨q, hq⟩, (hstep_D ⟨p, hp⟩ ⟨q, hq⟩).2 h, Or.inl ⟨rfl, rfl⟩⟩
        · have hq : q - z ∈ E := by
            have := E.add_mem (hstep_E (q - p) h) hp
            rwa [show (q - p) + (p - z) = q - z by abel] at this
          exact (hD_double p q).2 ⟨⟨p - z, hp⟩, ⟨q - z, hq⟩,
            (hstep_D ⟨p - z, hp⟩ ⟨q - z, hq⟩).2 (by simpa [sub_sub_sub_cancel_right] using h),
            Or.inr ⟨by dsimp; abel, by dsimp; abel⟩⟩
    rw [circulantGraph_adj]
    have hne_step : ∀ {d : A}, (d = y ∨ d = -y ∨ d = z ∨ d = -z ∨
        d = u ∨ d = -u ∨ d = v ∨ d = -v) → d ≠ 0 := fun hd h0 => by
      subst h0; exact zero ((hmem_S 0).2 hd)
    constructor
    · rintro ⟨hne, hx | hx⟩
      · have hx' : x' - x ∈ S := by
          have := _neg _ hx; rwa [neg_sub] at this
        rcases (hmem_S _).1 hx' with h | h | h | h | h | h | h | h
        · exact Or.inr (Or.inl (by rw [circulantGraph_adj]; exact ⟨hne, Or.inr h⟩))
        · exact Or.inr (Or.inl (by rw [circulantGraph_adj]; exact ⟨hne, Or.inl (by rwa [← neg_eq_iff_eq_neg, neg_sub] at h)⟩))
        · exact Or.inr (Or.inr (by rw [circulantGraph_adj]; exact ⟨hne, Or.inr h⟩))
        · exact Or.inr (Or.inr (by rw [circulantGraph_adj]; exact ⟨hne, Or.inl (by rwa [← neg_eq_iff_eq_neg, neg_sub] at h)⟩))
        · exact Or.inl ((hE_iff x x').2 (Or.inl h))
        · exact Or.inl ((hE_iff x x').2 (Or.inr (Or.inl h)))
        · exact Or.inl ((hE_iff x x').2 (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inl ((hE_iff x x').2 (Or.inr (Or.inr (Or.inr h))))
      · rcases (hmem_S _).1 hx with h | h | h | h | h | h | h | h
        · exact Or.inr (Or.inl (by rw [circulantGraph_adj]; exact ⟨hne, Or.inr h⟩))
        · exact Or.inr (Or.inl (by rw [circulantGraph_adj]; exact ⟨hne, Or.inl (by rwa [← neg_eq_iff_eq_neg, neg_sub] at h)⟩))
        · exact Or.inr (Or.inr (by rw [circulantGraph_adj]; exact ⟨hne, Or.inr h⟩))
        · exact Or.inr (Or.inr (by rw [circulantGraph_adj]; exact ⟨hne, Or.inl (by rwa [← neg_eq_iff_eq_neg, neg_sub] at h)⟩))
        · exact Or.inl ((hE_iff x x').2 (Or.inl h))
        · exact Or.inl ((hE_iff x x').2 (Or.inr (Or.inl h)))
        · exact Or.inl ((hE_iff x x').2 (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inl ((hE_iff x x').2 (Or.inr (Or.inr (Or.inr h))))
    · rintro (h | h | h)
      · have hd := (hE_iff x x').1 h
        have hne : x ≠ x' := fun he => by
          subst he; rw [sub_self] at hd
          rcases hd with h' | h' | h' | h'
          · exact hne_step (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))) rfl
          · exact hne_step (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))) rfl
          · exact hne_step (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))))) rfl
          · exact hne_step (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))))) rfl
        exact ⟨hne, Or.inr ((hmem_S _).2 (Or.inr (Or.inr (Or.inr (Or.inr hd)))))⟩
      · rw [circulantGraph_adj] at h
        refine ⟨h.1, ?_⟩
        rcases h.2 with hy1 | hy1
        · exact Or.inl ((hmem_S _).2 (Or.inl (by simpa using hy1)))
        · exact Or.inr ((hmem_S _).2 (Or.inl (by simpa using hy1)))
      · rw [circulantGraph_adj] at h
        refine ⟨h.1, ?_⟩
        rcases h.2 with hz1 | hz1
        · exact Or.inl ((hmem_S _).2 (Or.inr (Or.inr (Or.inl (by simpa using hz1)))))
        · exact Or.inr ((hmem_S _).2 (Or.inr (Or.inr (Or.inl (by simpa using hz1)))))
  have hpair' : ∃ (p p₂ q q₂ : E) (α α₂ π π₂ : ℤ),
      (D 0).Adj p p₂ ∧ (D 1).Adj q q₂ ∧
      (p : A) = α • y ∧ (p₂ : A) = α₂ • y ∧ (q : A) = π • y ∧ (q₂ : A) = π₂ • y ∧
      ¬ ((AddSubgroup.zmultiples z).index : ℤ) ∣ α₂ - α ∧
      ((AddSubgroup.zmultiples z).index : ℤ) ∣ π - α ∧ ¬ (M : ℤ) ∣ π - α ∧ ¬ (M : ℤ) ∣ π₂ - α ∧
      ((π₂ - π) % ((AddSubgroup.zmultiples z).index : ℤ) = 0 ∨
        ((α₂ - α) % ((AddSubgroup.zmultiples z).index : ℤ) +
          (π₂ - π) % ((AddSubgroup.zmultiples z).index : ℤ)) % 2 = 1) ∧
      (∀ n : ℤ, 0 ≤ n → n ≤ ((AddSubgroup.zmultiples z).index : ℤ) - 2 → ¬ (M : ℤ) ∣ α + 1 + n - α₂) ∧
      (∀ n : ℤ, 0 ≤ n → n ≤ ((AddSubgroup.zmultiples z).index : ℤ) - 2 → ¬ (M : ℤ) ∣ α + 1 + n - π₂) := by
    rw [hg_eq]; exact hpair
  exact TwoTourStep.isHamiltonDecomposableInto_of_double_ord4 hE two out (hg_eq.symm ▸ odd)
    (hg_eq.symm ▸ five) ord4 hdeg hconn hdis hstep hpair' hG

private lemma list_mod_bij {n : ℕ} (hn : 0 < n) (l : List ℕ)
    (hlen : l.length = n) (hnd : (l.map (· % n)).Nodup) :
    Function.Bijective (fun i : Fin n => (⟨l.getD i.1 0 % n, Nat.mod_lt _ hn⟩ : Fin n)) := by
  refine Finite.injective_iff_bijective.1 ?_
  intro i j hij
  have heq : l.getD i.1 0 % n = l.getD j.1 0 % n := congrArg Fin.val hij
  have hi : i.1 < (l.map (· % n)).length := by simp [hlen]
  have hj : j.1 < (l.map (· % n)).length := by simp [hlen]
  have hi' : i.1 < l.length := hlen.symm ▸ i.2
  have hj' : j.1 < l.length := hlen.symm ▸ j.2
  have h1 : (l.map (· % n))[i.1]'hi = l.getD i.1 0 % n := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  have h2 : (l.map (· % n))[j.1]'hj = l.getD j.1 0 % n := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
  have hij_fin : (⟨i.1, hi⟩ : Fin (l.map (· % n)).length) = ⟨j.1, hj⟩ :=
    (List.nodup_iff_injective_getElem.1 hnd) (by dsimp; rw [h1, h2, heq])
  exact Fin.ext (Fin.mk.inj hij_fin)

private def ng15_3_5_l0 : List ℕ :=
  [0, 5, 10, 13, 8, 3, 6, 9, 12, 15, 18, 21, 16, 11, 14, 17, 20, 23, 26, 29, 24, 19, 22, 25, 28, 1, 4, 7, 2, 27]
private def ng15_3_5_l1 : List ℕ :=
  [0, 3, 28, 23, 18, 13, 16, 19, 14, 9, 4, 29, 2, 5, 8, 11, 6, 1, 26, 21, 24, 27, 22, 17, 12, 7, 10, 15, 20, 25]

private def ng15_5_9_l0 : List ℕ :=
  [0, 9, 4, 29, 24, 19, 28, 7, 2, 27, 22, 17, 26, 5, 14, 23, 18, 13, 8, 3, 12, 21, 16, 11, 6, 1, 10, 15, 20, 25]
private def ng15_5_9_l1 : List ℕ :=
  [0, 5, 10, 19, 14, 9, 18, 27, 6, 15, 24, 3, 28, 23, 2, 11, 20, 29, 8, 17, 12, 7, 16, 25, 4, 13, 22, 1, 26, 21]

private def ng21_3_7_l0 : List ℕ :=
  [0, 7, 4, 1, 8, 15, 12, 9, 6, 3, 10, 17, 14, 11, 18, 21, 24, 27, 20, 13, 16, 19, 22, 25, 28, 31, 34, 37, 30, 23, 26, 29, 32, 35, 38, 41, 2, 5, 40, 33, 36, 39]
private def ng21_3_7_l1 : List ℕ :=
  [0, 3, 38, 31, 24, 17, 20, 23, 16, 9, 2, 37, 40, 1, 36, 29, 22, 15, 18, 25, 32, 39, 4, 11, 8, 5, 12, 19, 26, 33, 30, 27, 34, 41, 6, 13, 10, 7, 14, 21, 28, 35]

private def ng21_7_9_l0 : List ℕ :=
  [0, 9, 2, 37, 30, 23, 32, 41, 34, 27, 20, 13, 22, 31, 24, 17, 10, 3, 12, 19, 26, 33, 40, 5, 38, 29, 36, 1, 8, 15, 6, 39, 4, 11, 18, 25, 16, 7, 14, 21, 28, 35]
private def ng21_7_9_l1 : List ℕ :=
  [0, 7, 40, 31, 38, 3, 36, 27, 18, 9, 16, 23, 14, 5, 12, 21, 30, 39, 32, 25, 34, 1, 10, 19, 28, 37, 4, 13, 6, 41, 8, 17, 26, 35, 2, 11, 20, 29, 22, 15, 24, 33]

private def ng21_7_15_l0 : List ℕ :=
  [0, 15, 8, 1, 36, 29, 2, 17, 10, 3, 38, 31, 4, 19, 12, 5, 40, 33, 6, 13, 20, 27, 34, 41, 26, 11, 18, 25, 32, 39, 24, 9, 16, 23, 30, 37, 22, 7, 14, 21, 28, 35]
private def ng21_7_15_l1 : List ℕ :=
  [0, 7, 34, 19, 26, 33, 18, 3, 30, 15, 22, 29, 14, 41, 6, 21, 36, 9, 2, 37, 10, 25, 40, 13, 28, 1, 16, 31, 24, 17, 32, 5, 20, 35, 8, 23, 38, 11, 4, 39, 12, 27]

/-- `(g, a, b) = (15, 3, 5)` (`n = 60`). -/
theorem isHamiltonDecomposableInto_of_two_tours_ord4_15_3_5 [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S) {y z u v : A}
    (hy : y ∈ S) (hz : z ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (two : (AddSubgroup.zmultiples y).index = 2) (out : z ∉ AddSubgroup.zmultiples y)
    (hg15 : (AddSubgroup.zmultiples z).index = 15) (ord4 : addOrderOf z = 4)
    (hu_eq : u = (3 : ℤ) • y ∨ u = -((3 : ℤ) • y))
    (hv_eq : v = (5 : ℤ) • y ∨ v = -((5 : ℤ) • y))
    (hS : S = {y, -y, z, -z, u, -u, v, -v}) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  refine isHamiltonDecomposableInto_of_two_tours_ord4_of_cycles eight zero neg hy hz hu hv
    two out hg15 (by decide) (by decide) ord4 (a := 3) (b := 5)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hu_eq hv_eq hS
    (l0 := ng15_3_5_l0) (l1 := ng15_3_5_l1)
    (list_mod_bij (by decide) ng15_3_5_l0 (by decide) (by decide))
    (list_mod_bij (by decide) ng15_3_5_l1 (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `(g, a, b) = (15, 5, 9)` (`n = 60`). -/
theorem isHamiltonDecomposableInto_of_two_tours_ord4_15_5_9 [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S) {y z u v : A}
    (hy : y ∈ S) (hz : z ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (two : (AddSubgroup.zmultiples y).index = 2) (out : z ∉ AddSubgroup.zmultiples y)
    (hg15 : (AddSubgroup.zmultiples z).index = 15) (ord4 : addOrderOf z = 4)
    (hu_eq : u = (5 : ℤ) • y ∨ u = -((5 : ℤ) • y))
    (hv_eq : v = (9 : ℤ) • y ∨ v = -((9 : ℤ) • y))
    (hS : S = {y, -y, z, -z, u, -u, v, -v}) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  refine isHamiltonDecomposableInto_of_two_tours_ord4_of_cycles eight zero neg hy hz hu hv
    two out hg15 (by decide) (by decide) ord4 (a := 5) (b := 9)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hu_eq hv_eq hS
    (l0 := ng15_5_9_l0) (l1 := ng15_5_9_l1)
    (list_mod_bij (by decide) ng15_5_9_l0 (by decide) (by decide))
    (list_mod_bij (by decide) ng15_5_9_l1 (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `(g, a, b) = (21, 3, 7)` (`n = 84`). -/
theorem isHamiltonDecomposableInto_of_two_tours_ord4_21_3_7 [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S) {y z u v : A}
    (hy : y ∈ S) (hz : z ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (two : (AddSubgroup.zmultiples y).index = 2) (out : z ∉ AddSubgroup.zmultiples y)
    (hg21 : (AddSubgroup.zmultiples z).index = 21) (ord4 : addOrderOf z = 4)
    (hu_eq : u = (3 : ℤ) • y ∨ u = -((3 : ℤ) • y))
    (hv_eq : v = (7 : ℤ) • y ∨ v = -((7 : ℤ) • y))
    (hS : S = {y, -y, z, -z, u, -u, v, -v}) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  refine isHamiltonDecomposableInto_of_two_tours_ord4_of_cycles eight zero neg hy hz hu hv
    two out hg21 (by decide) (by decide) ord4 (a := 3) (b := 7)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hu_eq hv_eq hS
    (l0 := ng21_3_7_l0) (l1 := ng21_3_7_l1)
    (list_mod_bij (by decide) ng21_3_7_l0 (by decide) (by decide))
    (list_mod_bij (by decide) ng21_3_7_l1 (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `(g, a, b) = (21, 7, 9)` (`n = 84`). -/
theorem isHamiltonDecomposableInto_of_two_tours_ord4_21_7_9 [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S) {y z u v : A}
    (hy : y ∈ S) (hz : z ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (two : (AddSubgroup.zmultiples y).index = 2) (out : z ∉ AddSubgroup.zmultiples y)
    (hg21 : (AddSubgroup.zmultiples z).index = 21) (ord4 : addOrderOf z = 4)
    (hu_eq : u = (7 : ℤ) • y ∨ u = -((7 : ℤ) • y))
    (hv_eq : v = (9 : ℤ) • y ∨ v = -((9 : ℤ) • y))
    (hS : S = {y, -y, z, -z, u, -u, v, -v}) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  refine isHamiltonDecomposableInto_of_two_tours_ord4_of_cycles eight zero neg hy hz hu hv
    two out hg21 (by decide) (by decide) ord4 (a := 7) (b := 9)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hu_eq hv_eq hS
    (l0 := ng21_7_9_l0) (l1 := ng21_7_9_l1)
    (list_mod_bij (by decide) ng21_7_9_l0 (by decide) (by decide))
    (list_mod_bij (by decide) ng21_7_9_l1 (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `(g, a, b) = (21, 7, 15)` (`n = 84`). -/
theorem isHamiltonDecomposableInto_of_two_tours_ord4_21_7_15 [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S) {y z u v : A}
    (hy : y ∈ S) (hz : z ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (two : (AddSubgroup.zmultiples y).index = 2) (out : z ∉ AddSubgroup.zmultiples y)
    (hg21 : (AddSubgroup.zmultiples z).index = 21) (ord4 : addOrderOf z = 4)
    (hu_eq : u = (7 : ℤ) • y ∨ u = -((7 : ℤ) • y))
    (hv_eq : v = (15 : ℤ) • y ∨ v = -((15 : ℤ) • y))
    (hS : S = {y, -y, z, -z, u, -u, v, -v}) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  refine isHamiltonDecomposableInto_of_two_tours_ord4_of_cycles eight zero neg hy hz hu hv
    two out hg21 (by decide) (by decide) ord4 (a := 7) (b := 15)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hu_eq hv_eq hS
    (l0 := ng21_7_15_l0) (l1 := ng21_7_15_l1)
    (list_mod_bij (by decide) ng21_7_15_l0 (by decide) (by decide))
    (list_mod_bij (by decide) ng21_7_15_l1 (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

end EightSteps
