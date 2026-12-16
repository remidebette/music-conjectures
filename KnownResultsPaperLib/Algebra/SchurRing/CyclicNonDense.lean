module

public import KnownResultsPaperLib.Algebra.SchurRing.CyclicEight
public import KnownResultsPaperLib.Algebra.SchurRing.CyclicTrivialSplit
public import PaperLib.Algebra.SchurRing.BasicExt

/-!
# Non-dense Schur rings over a cyclic group with prime-order subgroups

When a Schur ring over a finite cyclic group is not dense, and every nontrivial `A`-subgroup
contains an `A`-subgroup of prime order, the ring is a wedge product
(`Algebra.SchurRing.isWedgeProduct_of_not_isDense`).

The proof first extends Proposition 2.7 to elements whose 2-part has arbitrary `q`-power order
(`Algebra.SchurRing.exists_coprime_of_not_isPeriodicAt`), deduces that either the ring is a wedge
product or every Hall `q'`-subgroup is an `A`-subgroup (`isWedgeProduct_or_isASubgroup_hallCompl`),
and then analyses the minimal failure of density inside a Sylow `p`-subgroup via quotienting by the
Hall `p'`-subgroup.

**Source.** K. H. Leung and S. H. Man, "On Schur rings over cyclic groups", Israel J. Math. 106
(1998) 251–267, Proposition 2.7, Lemma 2.8, and §§4–5, pp. 256–267. The Lean rests on PaperLib's
Schur rings (`PaperLib/Algebra/SchurRing/`, release v4.36.0; PaperLib is AI-written and
agent-reviewed).
-/

@[expose] public section

open Finset

namespace Algebra.SchurRing

private theorem mem_finset_inf_subgroup {ι G : Type*} [Group G]
    (s : Finset ι) (H : ι → Subgroup G) (g : G) :
    g ∈ s.inf H ↔ ∀ i ∈ s, g ∈ H i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.inf_insert, Subgroup.mem_inf, ih]
    exact ⟨fun ⟨ha', hs'⟩ i hi => (Finset.mem_insert.mp hi).elim (fun h => h ▸ ha') (hs' i),
      fun h => ⟨h a (Finset.mem_insert_self a s), fun i hi => h i (Finset.mem_insert_of_mem hi)⟩⟩

section CyclicSubgroups

variable (G : Type*) [CommGroup G] [Finite G]

/-- The Hall `q'`-subgroup of a finite commutative group, consisting of the elements of order not
divisible by the prime `q`. -/
def hallComplSubgroup (q : ℕ) (hq : q.Prime) : Subgroup G where
  carrier := {g : G | ¬ q ∣ orderOf g}
  one_mem' := by simp [hq.not_dvd_one]
  mul_mem' {a b} ha hb := fun h => by
    rcases hq.dvd_mul.mp (h.trans (Commute.all a b).orderOf_mul_dvd_mul_orderOf) with h1 | h1
    · exact ha h1
    · exact hb h1
  inv_mem' {a} ha := by simpa [orderOf_inv] using ha

variable {G}

omit [Finite G] in
theorem mem_hallComplSubgroup {q : ℕ} (hq : q.Prime) {g : G} :
    g ∈ hallComplSubgroup G q hq ↔ ¬ q ∣ orderOf g := Iff.rfl

omit [Finite G] in
theorem mem_primaryComponent_iff {q : ℕ} (hq : q.Prime) {g : G} :
    g ∈ CommGroup.primaryComponent G q ↔ ∃ k : ℕ, orderOf g = q ^ k :=
  have := Fact.mk hq
  CommGroup.mem_primaryComponent_iff_orderOf

omit [Finite G] in
theorem hallComplSubgroup_inf_primaryComponent {q : ℕ} (hq : q.Prime) :
    hallComplSubgroup G q hq ⊓ CommGroup.primaryComponent G q = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun g ⟨hg1, hg2⟩ => ?_
  obtain ⟨k, hk⟩ := (mem_primaryComponent_iff hq).mp hg2
  change ¬ q ∣ orderOf g at hg1
  rw [hk] at hg1
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact orderOf_eq_one_iff.mp (by simpa using hk)
  · exact absurd (dvd_pow_self q hk0.ne') hg1

theorem hallComplSubgroup_sup_primaryComponent [IsCyclic G] {q : ℕ} (hq : q.Prime) :
    hallComplSubgroup G q hq ⊔ CommGroup.primaryComponent G q = ⊤ := by
  rw [_root_.eq_top_iff]
  intro g _
  obtain ⟨k, c, hqc, hkc⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g).ne' q hq.ne_one
  have hcop : c.Coprime (q ^ k) := ((hq.coprime_iff_not_dvd.mpr hqc).pow_left k).symm
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_mul_of_orderOf_eq_mul (by rw [hkc, mul_comm]) hcop
  exact Subgroup.mul_mem_sup (by rwa [mem_hallComplSubgroup, ha])
    ((mem_primaryComponent_iff hq).mpr ⟨k, hb⟩)

theorem not_dvd_card_hallComplSubgroup [IsCyclic G] {q : ℕ} (hq : q.Prime) :
    ¬ q ∣ Nat.card (hallComplSubgroup G q hq) := by
  intro hd
  have := Fact.mk hq
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' q
    (hd.trans (Subgroup.card_subgroup_dvd_card _))
  have hzmem : z ∈ hallComplSubgroup G q hq :=
    mem_of_orderOf_dvd_card (hz ▸ hd)
  exact hzmem (hz ▸ dvd_rfl)

omit [Finite G] in
theorem le_hallComplSubgroup_of_not_dvd_card {K : Subgroup G} {q : ℕ} (hq : q.Prime)
    (hK : ¬ q ∣ Nat.card K) : K ≤ hallComplSubgroup G q hq := fun _k hk h =>
  hK (h.trans (Subgroup.orderOf_dvd_natCard K hk))

omit [Finite G] in
theorem eq_hallComplSubgroup_of_le_of_sup_eq_top {K : Subgroup G} {q : ℕ} (hq : q.Prime)
    (hle : K ≤ hallComplSubgroup G q hq)
    (hsup : K ⊔ CommGroup.primaryComponent G q = ⊤) : K = hallComplSubgroup G q hq := by
  refine le_antisymm hle fun g hg => ?_
  obtain ⟨k, hk, s, hs, hks⟩ := Subgroup.mem_sup.mp (hsup ▸ Subgroup.mem_top g)
  have hs1 : s ∈ hallComplSubgroup G q hq ⊓ CommGroup.primaryComponent G q := by
    refine ⟨?_, hs⟩
    rw [show s = k⁻¹ * g by rw [← hks, inv_mul_cancel_left]]
    exact (hallComplSubgroup G q hq).mul_mem ((hallComplSubgroup G q hq).inv_mem (hle hk)) hg
  rw [hallComplSubgroup_inf_primaryComponent, Subgroup.mem_bot] at hs1
  rw [← hks, hs1, mul_one]
  exact hk

theorem primaryComponent_eq_inf_hallComplSubgroup {p : ℕ} (hp : p.Prime) :
    CommGroup.primaryComponent G p =
      ((Nat.card G).primeFactors.erase p).inf
        (fun q => if hq : q.Prime then hallComplSubgroup G q hq else ⊤) := by
  ext g
  rw [mem_finset_inf_subgroup, mem_primaryComponent_iff hp]
  constructor
  · rintro ⟨k, hk⟩ q hqmem
    have hqne : q ≠ p := (mem_erase.mp hqmem).1
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (mem_erase.mp hqmem).2
    simp only [hqp, ↓reduceDIte]
    rw [mem_hallComplSubgroup, hk]
    intro hdvd
    exact hqne ((Nat.prime_dvd_prime_iff_eq hqp hp).mp (hqp.dvd_of_dvd_pow hdvd))
  · intro hg
    by_contra hnot
    have hg1 : orderOf g ≠ 1 := fun h1 => hnot ⟨0, by simp [h1]⟩
    have hex : ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ orderOf g := by
      by_contra! hall
      have hp_only : ∀ q : ℕ, q.Prime → q ∣ orderOf g → q = p := by
        intro q hq hqg
        by_contra hqp
        exact hall q hq hqp hqg
      obtain ⟨k, m, hpm, hkm⟩ :=
        Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g).ne' p hp.ne_one
      have hm1 : m = 1 := by
        by_contra hmne
        obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hmne
        have hqp := hp_only q hq (hkm ▸ hqm.mul_left _)
        exact hpm (hqp ▸ hqm)
      exact hnot ⟨k, by rw [hkm, hm1, mul_one]⟩
    obtain ⟨q, hq, hqp, hqg⟩ := hex
    have hqG : q ∈ (Nat.card G).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, hqg.trans (orderOf_dvd_natCard g), Nat.card_pos.ne'⟩
    have h1 := hg q (mem_erase.mpr ⟨hqp, hqG⟩)
    simp only [hq, ↓reduceDIte] at h1
    exact h1 hqg

theorem eq_sup_inf_primaryComponent [IsCyclic G] (U : Subgroup G) :
    U = (Nat.card G).primeFactors.sup
      (fun q => U ⊓ CommGroup.primaryComponent G q) := by
  refine le_antisymm ?_ (Finset.sup_le fun q _ => ?_)
  · intro u hu
    have key : ∀ n : ℕ, ∀ u ∈ U, orderOf u = n →
        u ∈ (Nat.card G).primeFactors.sup
          (fun q => U ⊓ CommGroup.primaryComponent G q) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro u hu ho
        rcases eq_or_ne n 1 with rfl | hn1
        · rw [orderOf_eq_one_iff.mp ho]
          exact Subgroup.one_mem _
        obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd hn1
        obtain ⟨e, m, hqm, huem⟩ :=
          Nat.exists_eq_pow_mul_and_not_dvd (ho ▸ orderOf_pos u).ne' q hq.ne_one
        have he0 : e ≠ 0 := by
          rintro rfl
          rw [pow_zero, one_mul] at huem
          exact hqm (huem ▸ hqn)
        have hcop : m.Coprime (q ^ e) := ((hq.coprime_iff_not_dvd.mpr hqm).pow_left e).symm
        obtain ⟨a, b, ha, hb, rfl⟩ :=
          exists_mul_of_orderOf_eq_mul (by rw [ho, huem, mul_comm]) hcop
        have haU : a ∈ U := Subgroup.zpowers_le.mpr hu
          (IsCyclic.mem_zpowers_iff_orderOf_dvd.mpr (by rw [ha, ho, huem]; exact dvd_mul_left _ _))
        have hbU : b ∈ U := Subgroup.zpowers_le.mpr hu
          (IsCyclic.mem_zpowers_iff_orderOf_dvd.mpr (by rw [hb, ho, huem]; exact dvd_mul_right _ _))
        have hm0 : 0 < m := ha ▸ orderOf_pos a
        have hlt : m < n := by
          rw [huem]
          exact lt_mul_of_one_lt_left hm0 (one_lt_pow₀ hq.one_lt he0)
        have ha_mem := ih m hlt a haU ha
        have hqG : q ∈ (Nat.card G).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hq, (hqn.trans (ho ▸ orderOf_dvd_natCard _)), Nat.card_pos.ne'⟩
        have hb_mem : b ∈ (Nat.card G).primeFactors.sup
            (fun q => U ⊓ CommGroup.primaryComponent G q) := by
          refine (Finset.le_sup (f := fun q =>
            U ⊓ CommGroup.primaryComponent G q) hqG) ?_
          exact ⟨hbU, (mem_primaryComponent_iff hq).mpr ⟨e, hb⟩⟩
        exact Subgroup.mul_mem _ ha_mem hb_mem
    exact key (orderOf u) u hu rfl
  · exact inf_le_left

end CyclicSubgroups

variable {F G : Type*} [Field F] [CharZero F] [CommGroup G] [Finite G] [IsCyclic G]

/-- Two elements of a subgroup `L` outside `L ^ q` have the same `q`-part in their orders. -/
theorem same_prime_pow_dvd_orderOf_of_not_mem_map_pow {L : Subgroup G} {q : ℕ} (hq : q.Prime)
    (hL : q ∣ Nat.card L) {u v : G} (huL : u ∈ L) (hvL : v ∈ L)
    (huM : u ∉ L.map (powMonoidHom q)) (hvM : v ∉ L.map (powMonoidHom q)) (k : ℕ) :
    q ^ k ∣ orderOf u ↔ q ^ k ∣ orderOf v := by
  obtain ⟨e, m, hqm, hLm⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := L)).ne' q hq.ne_one
  have he0 : 1 ≤ e := by
    by_contra h0
    have hez : e = 0 := by omega
    rw [hez, pow_zero, one_mul] at hLm
    exact hqm (hLm ▸ hL)
  obtain ⟨g, hg⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq L).mp inferInstance
  have hgo : orderOf g = q ^ e * m := by rw [← Nat.card_zpowers, hg, hLm]
  have hqg : q ∣ orderOf g := hgo ▸ (dvd_pow_self q (by omega)).mul_right m
  have hgqo : orderOf (g ^ q) = q ^ (e - 1) * m := by
    rw [orderOf_pow_of_dvd hq.ne_zero hqg, hgo]
    conv_lhs => rw [← Nat.sub_add_cancel he0, pow_succ', mul_assoc,
      Nat.mul_div_cancel_left _ hq.pos]
  have hkey : ∀ w ∈ L, w ∉ L.map (powMonoidHom q) → (q ^ k ∣ orderOf w ↔ k ≤ e) := by
    intro w hwL hwM
    have hnot : ¬ orderOf w ∣ orderOf (g ^ q) := fun h => hwM (by
      have h1 : w ∈ Subgroup.zpowers (g ^ q) := IsCyclic.mem_zpowers_iff_orderOf_dvd.mpr h
      have h2 : Subgroup.zpowers (g ^ q) ≤ L.map (powMonoidHom q) :=
        Subgroup.zpowers_le.mpr ⟨g, hg ▸ Subgroup.mem_zpowers g, rfl⟩
      exact h2 h1)
    have hwdvd : orderOf w ∣ q ^ e * m := by
      rw [← hgo, ← IsCyclic.mem_zpowers_iff_orderOf_dvd, hg]
      exact hwL
    obtain ⟨j, c, hqc, hwjc⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos w).ne' q hq.ne_one
    have hcm : c ∣ m := by
      have hc_cop : c.Coprime (q ^ e) := (hq.coprime_iff_not_dvd.mpr hqc).symm.pow_right e
      exact hc_cop.dvd_of_dvd_mul_left ((dvd_mul_left c (q ^ j)).trans (hwjc ▸ hwdvd))
    have hj_le : j ≤ e := by
      have hq_cop : (q ^ j).Coprime m := (hq.coprime_iff_not_dvd.mpr hqm).pow_left j
      exact (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp
        (hq_cop.dvd_of_dvd_mul_right ((dvd_mul_right (q ^ j) c).trans (hwjc ▸ hwdvd)))
    have hj_ge : e ≤ j := by
      by_contra hlt
      exact hnot (by
        rw [hwjc, hgqo]
        exact mul_dvd_mul (pow_dvd_pow q (by omega)) hcm)
    have hje : j = e := le_antisymm hj_le hj_ge
    rw [hwjc, hje]
    constructor
    · intro hkd
      by_contra hkgt
      have h1 : q ^ (e + 1) ∣ q ^ e * c := (pow_dvd_pow q (by omega)).trans hkd
      rw [pow_succ] at h1
      exact hqc ((mul_dvd_mul_iff_left (pow_ne_zero e hq.ne_zero)).mp h1)
    · intro hk
      exact (pow_dvd_pow q hk).mul_right c
  exact (hkey u huL huM).trans (hkey v hvL hvM).symm

/-- **Extension of Proposition 2.7.** Let the subgroup of order `q` be a union of basic sets. If
the basic set of `u = a * b` is not periodic at `q`, where `q` does not divide `orderOf a` and
`orderOf b = q ^ k`, then `a` lies in an `A`-subgroup of order not divisible by `q`. -/
theorem exists_coprime_of_not_isPeriodicAt {A : SchurRing F G} {Q : Subgroup G} {q : ℕ}
    (hq : q.Prime) (hQA : A.IsASubgroup Q) (hQ : Nat.card Q = q) :
    ∀ (k : ℕ) {u a b : G}, ¬ A.IsPeriodicAt q u → ¬ q ∣ orderOf a → orderOf b = q ^ k →
      a * b = u → ∃ J : Subgroup G, A.IsASubgroup J ∧ ¬ q ∣ Nat.card J ∧ a ∈ J := by
  intro k
  induction k with
  | zero =>
    intro u a b hper ha hb hab
    have hb1 : b = 1 := orderOf_eq_one_iff.mp (by simpa using hb)
    have hua : u = a := by rw [← hab, hb1, mul_one]
    subst hua
    exact ⟨Subgroup.closure (A.basicSet u : Set G),
      A.isASubgroup_closure_of_isASet (A.isASet_basicSet u),
      not_dvd_card_closure hq hQA hQ hper ha,
      Subgroup.subset_closure (A.mem_basicSet_self u)⟩
  | succ k ih =>
    intro u a b hper ha hb hab
    by_cases hpow : A.IsPeriodicAt q (u ^ q)
    · obtain ⟨rfl, h8u, h16u⟩ := eq_two_of_isPeriodicAt_pow hq hQA hQ hper hpow
      set L := Subgroup.closure (A.basicSet u : Set G) with hL
      have h2L : 2 ∣ Nat.card L :=
        (by decide : 2 ∣ 8).trans (h8u.trans (Subgroup.orderOf_dvd_natCard L
          (Subgroup.subset_closure (A.mem_basicSet_self u))))
      have huM : u ∉ L.map (powMonoidHom 2) :=
        not_mem_map_pow Nat.prime_two hQA hQ hper h2L (A.mem_basicSet_self u)
      have h8 : ∀ v ∈ A.basicSet u, ∃ av bv : G,
          ¬ 2 ∣ orderOf av ∧ orderOf bv = 8 ∧ av * bv = v := by
        intro v hv
        have hvL : v ∈ L := Subgroup.subset_closure hv
        have hvM : v ∉ L.map (powMonoidHom 2) :=
          not_mem_map_pow Nat.prime_two hQA hQ hper h2L hv
        have h8v : 8 ∣ orderOf v := by
          rw [show (8 : ℕ) = 2 ^ 3 by decide,
            ← same_prime_pow_dvd_orderOf_of_not_mem_map_pow Nat.prime_two h2L
              (Subgroup.subset_closure (A.mem_basicSet_self u)) hvL huM hvM 3]
          exact h8u
        have h16v : ¬ 16 ∣ orderOf v := by
          rw [show (16 : ℕ) = 2 ^ 4 by decide,
            ← same_prime_pow_dvd_orderOf_of_not_mem_map_pow Nat.prime_two h2L
              (Subgroup.subset_closure (A.mem_basicSet_self u)) hvL huM hvM 4]
          exact h16u
        obtain ⟨e, c, hc2, hvec⟩ :=
          Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos v).ne' 2 (by decide)
        have he3 : e = 3 := by
          have h1 : 2 ^ 3 ∣ 2 ^ e :=
            ((Nat.prime_two.coprime_iff_not_dvd.mpr hc2).pow_left 3).dvd_of_dvd_mul_right
              (hvec ▸ h8v)
          have h2 : ¬ 2 ^ 4 ∣ 2 ^ e * c := fun h => h16v (hvec ▸ h)
          have hle : 3 ≤ e := (Nat.pow_dvd_pow_iff_le_right (by decide)).mp h1
          have hlt : ¬ 4 ≤ e := fun h => h2 ((pow_dvd_pow 2 h).mul_right c)
          omega
        have hcop : c.Coprime 8 := (Nat.prime_two.coprime_iff_not_dvd.mpr hc2).symm.pow_right 3
        obtain ⟨av, bv, hav, hbv, habv⟩ :=
          exists_mul_of_orderOf_eq_mul (by rw [hvec, he3, mul_comm]; rfl) hcop
        exact ⟨av, bv, hav ▸ hc2, hbv, habv⟩
      obtain ⟨J, hJA, hJ2, hu8⟩ := exists_odd_of_eight hQA hQ hper h8 hpow
      have hcop_ab : (orderOf a).Coprime (orderOf b) := by
        rw [hb]
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr ha).symm.pow_right (k + 1)
      have hou : orderOf u = orderOf a * orderOf b := by
        rw [← hab, (Commute.all a b).orderOf_mul_eq_mul_orderOf_of_coprime hcop_ab]
      have hb8_dvd : orderOf b ∣ 8 := by
        have h1 : 2 ^ (k + 1) ∣ orderOf u := by
          rw [hou, hb]
          exact dvd_mul_left _ _
        have hle : k + 1 ≤ 3 := by
          by_contra h4
          exact h16u ((pow_dvd_pow 2 (show 4 ≤ k + 1 by omega)).trans h1)
        rw [hb, show (8 : ℕ) = 2 ^ 3 by decide]
        exact pow_dvd_pow 2 hle
      have hb8 : b ^ 8 = 1 := orderOf_dvd_iff_pow_eq_one.mp hb8_dvd
      have ha8J : a ^ 8 ∈ J := by
        rwa [← hab, mul_pow, hb8, mul_one] at hu8
      have ha_mem : a ∈ Subgroup.zpowers (a ^ 8) := by
        rw [IsCyclic.mem_zpowers_iff_orderOf_dvd,
          Nat.Coprime.orderOf_pow ((Nat.prime_two.coprime_iff_not_dvd.mpr ha).symm.pow_right 3)]
      exact ⟨J, hJA, hJ2, Subgroup.zpowers_le.mpr ha8J ha_mem⟩
    · have hbq : orderOf (b ^ q) = q ^ k := by
        rw [orderOf_pow_of_dvd hq.ne_zero (hb ▸ dvd_pow_self q (Nat.succ_ne_zero k)), hb,
          pow_succ, Nat.mul_div_cancel _ hq.pos]
      have haq : ¬ q ∣ orderOf (a ^ q) := fun h => ha (h.trans (orderOf_pow_dvd q))
      have habq : a ^ q * b ^ q = u ^ q := by rw [← mul_pow, hab]
      obtain ⟨J, hJA, hJq, haqJ⟩ := ih hpow haq hbq habq
      have ha_mem : a ∈ Subgroup.zpowers (a ^ q) := by
        rw [IsCyclic.mem_zpowers_iff_orderOf_dvd,
          Nat.Coprime.orderOf_pow (hq.coprime_iff_not_dvd.mpr ha).symm]
      exact ⟨J, hJA, hJq, Subgroup.zpowers_le.mpr haqJ ha_mem⟩

/-- If the subgroup of prime order `q` is a union of basic sets, then either `A` is a wedge product
or the Hall `q'`-subgroup is a union of basic sets. -/
theorem isWedgeProduct_or_isASubgroup_hallCompl {A : SchurRing F G} {Q : Subgroup G} {q : ℕ}
    (hq : q.Prime) (hQA : A.IsASubgroup Q) (hQ : Nat.card Q = q) :
    A.IsWedgeProduct ∨ A.IsASubgroup (hallComplSubgroup G q hq) := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨K, ⟨hK, hKq⟩, hmax⟩ := Set.Finite.exists_maximalFor (fun K : Subgroup G => Nat.card K)
    {K : Subgroup G | A.IsASubgroup K ∧ ¬ q ∣ Nat.card K} (Set.toFinite _)
    ⟨⊥, A.isASubgroup_bot, by simpa using hq.not_dvd_one⟩
  have hle : ∀ J : Subgroup G, A.IsASubgroup J → ¬ q ∣ Nat.card J → J ≤ K := by
    intro J hJ hJq
    have hJK_sub : J ⊔ K ≤ hallComplSubgroup G q hq :=
      sup_le (le_hallComplSubgroup_of_not_dvd_card hq hJq)
        (le_hallComplSubgroup_of_not_dvd_card hq hKq)
    have hJKq : ¬ q ∣ Nat.card (J ⊔ K : Subgroup G) := fun h =>
      not_dvd_card_hallComplSubgroup hq (h.trans (Subgroup.card_dvd_of_le hJK_sub))
    have h2 := hmax ⟨isASubgroup_sup hJ hK, hJKq⟩ (Subgroup.card_le_of_le le_sup_right)
    exact le_sup_left.trans (Subgroup.eq_of_le_of_card_ge le_sup_right h2).ge
  let Sq : Set G := {g : G | ¬ A.IsPeriodicAt q g}
  have hSq : A.IsASet Sq := fun g hg h hh hp => hg (hp.of_mem hQA hQ (A.mem_basicSet_comm.mp hh))
  have hSq_mem : ∀ g ∈ Sq, g ∈ K ⊔ CommGroup.primaryComponent G q := by
    intro g hg
    obtain ⟨k, c, hqc, hgc⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g).ne' q hq.ne_one
    have hcop : c.Coprime (q ^ k) := ((hq.coprime_iff_not_dvd.mpr hqc).pow_left k).symm
    obtain ⟨a, b, ha, hb, hab⟩ := exists_mul_of_orderOf_eq_mul (by rw [hgc, mul_comm]) hcop
    obtain ⟨J, hJA, hJq, haJ⟩ :=
      exists_coprime_of_not_isPeriodicAt hq hQA hQ k hg (ha ▸ hqc) hb hab
    rw [← hab]
    exact Subgroup.mul_mem_sup (hle J hJA hJq haJ) ((mem_primaryComponent_iff hq).mpr ⟨k, hb⟩)
  let H : Subgroup G := Subgroup.closure Sq ⊔ Q
  have hH : A.IsASubgroup H := isASubgroup_sup (A.isASubgroup_closure_of_isASet hSq) hQA
  by_cases htop : H = ⊤
  · right
    have hQ_syl : Q ≤ CommGroup.primaryComponent G q := by
      intro z hz
      rw [mem_primaryComponent_iff hq]
      have hzd : orderOf z ∣ q := hQ ▸ Subgroup.orderOf_dvd_natCard Q hz
      rcases (Nat.dvd_prime hq).mp hzd with h1 | hq1
      · exact ⟨0, by simpa using h1⟩
      · exact ⟨1, by simpa using hq1⟩
    have hsup : K ⊔ CommGroup.primaryComponent G q = ⊤ := by
      rw [_root_.eq_top_iff, ← htop]
      exact sup_le ((Subgroup.closure_le _).mpr hSq_mem) (hQ_syl.trans le_sup_right)
    rw [← eq_hallComplSubgroup_of_le_of_sup_eq_top hq
      (le_hallComplSubgroup_of_not_dvd_card hq hKq) hsup]
    exact hK
  · left
    have hQ1 : Q ≠ ⊥ := fun h => hq.one_lt.ne' (by rw [← hQ, h, Subgroup.card_bot])
    refine ⟨Q, H, hQ1, le_sup_right, htop, inferInstance, hQA, hH, fun g hg k hk => ?_⟩
    have hgSq : g ∉ Sq := fun h => hg (Subgroup.mem_sup_left (Subgroup.subset_closure h))
    have hper : A.IsPeriodicAt q g := by simpa [Sq] using hgSq
    have hkq : k ^ q = 1 := orderOf_dvd_iff_pow_eq_one.mp (hQ ▸ Subgroup.orderOf_dvd_natCard Q hk)
    rw [mul_comm]
    exact hper k hkq

/-- **Main theorem for non-dense Schur rings with prime-order subgroups.** If `A` is not dense and
every nontrivial `A`-subgroup contains an `A`-subgroup of prime order, then `A` is a wedge
product. -/
theorem isWedgeProduct_of_not_isDense {A : SchurRing F G} (hdense : ¬ A.IsDense)
    (hprime : ∀ H : Subgroup G, A.IsASubgroup H → H ≠ ⊥ →
      ∃ Q : Subgroup G, Q ≤ H ∧ A.IsASubgroup Q ∧ (Nat.card Q).Prime) :
    A.IsWedgeProduct := by
  classical
  by_contra hnw
  let S : Finset ℕ := (Nat.card G).primeFactors.filter
    (fun q => ∃ Q : Subgroup G, A.IsASubgroup Q ∧ Nat.card Q = q)
  have hS_compl : ∀ q ∈ S, ∃ hq : q.Prime, A.IsASubgroup (hallComplSubgroup G q hq) := by
    intro q hqS
    obtain ⟨hqG, Q, hQA, hQ⟩ := mem_filter.mp hqS
    have hq := Nat.prime_of_mem_primeFactors hqG
    exact ⟨hq, (isWedgeProduct_or_isASubgroup_hallCompl hq hQA hQ).resolve_left hnw⟩
  let M : Subgroup G := S.inf (fun q => if hq : q.Prime then hallComplSubgroup G q hq else ⊤)
  have hM : A.IsASubgroup M := by
    have key : ∀ T : Finset ℕ, (∀ q ∈ T, ∃ hq : q.Prime, A.IsASubgroup (hallComplSubgroup G q hq)) →
        A.IsASubgroup (T.inf (fun q => if hq : q.Prime then hallComplSubgroup G q hq else ⊤)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | insert q T hqT ih =>
        intro hT
        rw [Finset.inf_insert]
        obtain ⟨hq, hqA⟩ := hT q (mem_insert_self q T)
        have h1 : A.IsASubgroup (if hq : q.Prime then hallComplSubgroup G q hq else ⊤) := by
          simp only [hq, ↓reduceDIte]
          exact hqA
        exact A.isASubgroup_inf h1 (ih fun r hr => hT r (mem_insert_of_mem hr))
    exact key S hS_compl
  have hM_bot : M = ⊥ := by
    by_contra hM1
    obtain ⟨Q, hQM, hQA, hQp⟩ := hprime M hM hM1
    have hQG : Nat.card Q ∈ (Nat.card G).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hQp, Subgroup.card_subgroup_dvd_card Q, Nat.card_pos.ne'⟩
    have hQS : Nat.card Q ∈ S := mem_filter.mpr ⟨hQG, Q, hQA, rfl⟩
    have hQ_le : Q ≤ hallComplSubgroup G (Nat.card Q) hQp := by
      have h1 := hQM.trans (Finset.inf_le (f := fun q =>
        if hq : q.Prime then hallComplSubgroup G q hq else ⊤) hQS)
      simp only [hQp, ↓reduceDIte] at h1
      exact h1
    exact not_dvd_card_hallComplSubgroup hQp (Subgroup.card_dvd_of_le hQ_le)
  have hall_S : ∀ q ∈ (Nat.card G).primeFactors, q ∈ S := by
    intro q hqG
    by_contra hqnS
    have hq := Nat.prime_of_mem_primeFactors hqG
    have := Fact.mk hq
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' q (Nat.dvd_of_mem_primeFactors hqG)
    have hzM : z ∈ M := by
      rw [mem_finset_inf_subgroup]
      intro r hrS
      have hr : r.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hrS).1
      simp only [hr, ↓reduceDIte]
      rw [mem_hallComplSubgroup, hz]
      intro hdvd
      have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp hdvd
      exact hqnS (hrq ▸ hrS)
    rw [hM_bot, Subgroup.mem_bot] at hzM
    rw [hzM, orderOf_one] at hz
    exact hq.one_lt.ne hz
  have hQ_all : ∀ {q : ℕ}, q.Prime → q ∣ Nat.card G →
      ∃ Q : Subgroup G, A.IsASubgroup Q ∧ Nat.card Q = q := by
    intro q hq hqG
    exact (mem_filter.mp (hall_S q (Nat.mem_primeFactors.mpr ⟨hq, hqG, Nat.card_pos.ne'⟩))).2
  have hcompl_all : ∀ {q : ℕ} (hq : q.Prime), q ∣ Nat.card G →
      A.IsASubgroup (hallComplSubgroup G q hq) := by
    intro q hq hqG
    obtain ⟨Q, hQA, hQ⟩ := hQ_all hq hqG
    exact (isWedgeProduct_or_isASubgroup_hallCompl hq hQA hQ).resolve_left hnw
  have hsyl_all : ∀ {q : ℕ} (hq : q.Prime), q ∣ Nat.card G →
      A.IsASubgroup (CommGroup.primaryComponent G q) := by
    intro q hq _
    rw [primaryComponent_eq_inf_hallComplSubgroup hq]
    have key : ∀ T : Finset ℕ, T ⊆ (Nat.card G).primeFactors →
        A.IsASubgroup (T.inf (fun r => if hr : r.Prime then hallComplSubgroup G r hr else ⊤)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | insert r T hrT ih =>
        intro hsub
        rw [Finset.inf_insert]
        have hrG := hsub (mem_insert_self r T)
        have hr := Nat.prime_of_mem_primeFactors hrG
        have h1 : A.IsASubgroup (if hr : r.Prime then hallComplSubgroup G r hr else ⊤) := by
          simp only [hr, ↓reduceDIte]
          exact hcompl_all hr (Nat.dvd_of_mem_primeFactors hrG)
        exact A.isASubgroup_inf h1 (ih (fun x hx => hsub (mem_insert_of_mem hx)))
    exact key _ (erase_subset _ _)
  -- find a prime `p` whose Sylow subgroup contains a subgroup not equal to a union of basic sets
  have hnot_dense : ∃ U : Subgroup G, ¬ A.IsASubgroup U := by
    by_contra! h
    exact hdense h
  obtain ⟨U, hU⟩ := hnot_dense
  have hex_p : ∃ p ∈ (Nat.card G).primeFactors,
      ∃ hp : p.Prime, ¬ A.IsASubgroup (U ⊓ CommGroup.primaryComponent G p) := by
    by_contra! h0
    refine hU ?_
    rw [eq_sup_inf_primaryComponent U]
    have key : ∀ T : Finset ℕ, T ⊆ (Nat.card G).primeFactors →
        A.IsASubgroup (T.sup (fun q => U ⊓ CommGroup.primaryComponent G q)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | insert q T hqT ih =>
        intro hsub
        rw [Finset.sup_insert]
        have hqG := hsub (mem_insert_self q T)
        have hq := Nat.prime_of_mem_primeFactors hqG
        have h1 : A.IsASubgroup (U ⊓ CommGroup.primaryComponent G q) := h0 q hqG hq
        exact isASubgroup_sup h1 (ih fun x hx => hsub (mem_insert_of_mem hx))
    exact key _ (Subset.refl _)
  obtain ⟨p, hpG, hp, hUp⟩ := hex_p
  have := Fact.mk hp
  set Gp := CommGroup.primaryComponent G p
  set Gpc := hallComplSubgroup G p hp
  have hp_dvd_G : p ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hpG
  obtain ⟨P, hPA, hP⟩ := hQ_all hp hp_dvd_G
  have hGpA : A.IsASubgroup Gp := hsyl_all hp hp_dvd_G
  have hGpcA : A.IsASubgroup Gpc := hcompl_all hp hp_dvd_G
  -- witness `w₁ ∈ U ⊓ Gp` and `w₂ ∈ A.basicSet w₁` with `w₂ ∉ U ⊓ Gp`
  obtain ⟨w₁, hw₁U, w₂, hw₂, hw₂U⟩ :
      ∃ w₁ ∈ U ⊓ Gp, ∃ w₂ ∈ A.basicSet w₁, w₂ ∉ U ⊓ Gp := by
    by_contra! h0
    exact hUp fun x hx y hy => h0 x hx y hy
  have hw₁Gp : w₁ ∈ Gp := hw₁U.2
  have hw₂Gp : w₂ ∈ Gp := hGpA w₁ hw₁Gp hw₂
  obtain ⟨a, ha⟩ := (mem_primaryComponent_iff hp).mp hw₁Gp
  obtain ⟨b, hb⟩ := (mem_primaryComponent_iff hp).mp hw₂Gp
  have hab_lt : a < b := by
    have ha_dvd : p ^ a ∣ Nat.card (U ⊓ Gp : Subgroup G) :=
      ha ▸ Subgroup.orderOf_dvd_natCard _ hw₁U
    have hnot_b : ¬ p ^ b ∣ Nat.card (U ⊓ Gp : Subgroup G) := fun h => by
      have hw₂_mem : w₂ ∈ U ⊓ Gp := mem_of_orderOf_dvd_card (hb ▸ h)
      exact hw₂U hw₂_mem
    by_contra hle
    exact hnot_b ((pow_dvd_pow p (by omega : b ≤ a)).trans ha_dvd)
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have hcases : a = 0 ∨ a = 1 := by omega
    rcases hcases with rfl | rfl
    · have hw₁1 : w₁ = 1 := orderOf_eq_one_iff.mp (by simpa using ha)
      rw [hw₁1, A.basicSet_one, mem_singleton] at hw₂
      exact hw₂U (by rw [hw₂, ← hw₁1]; exact hw₁U)
    · have hw₁P : w₁ ∈ P := mem_of_orderOf_dvd_card (by rw [hP, ha, pow_one])
      have hw₂P : w₂ ∈ P := hPA w₁ hw₁P hw₂
      have hbdvd : p ^ b ∣ Nat.card P := hb ▸ Subgroup.orderOf_dvd_natCard P hw₂P
      rw [hP] at hbdvd
      have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (hbdvd.trans (pow_one p).symm.dvd)
      omega
  -- quotient projection lemma: lifting from `Gp` to `x * y` with `y ∈ Gpc`
  have hproj : ∀ {x y w : G}, x ∈ Gp → y ∈ Gpc → w ∈ A.basicSet x →
      ∃ y' ∈ Gpc, w * y' ∈ A.basicSet (x * y) := by
    intro x y w _ hy hw
    have hy1 : QuotientGroup.mk' Gpc y = 1 := by
      rwa [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    have hmk : QuotientGroup.mk' Gpc (x * y) = QuotientGroup.mk' Gpc x := by
      rw [map_mul, hy1, mul_one]
    have himg : QuotientGroup.mk' Gpc w ∈
        QuotientGroup.mk' Gpc '' (A.basicSet (x * y) : Set G) := by
      have h1 := A.quotient_basicSet_coe Gpc hGpcA (x * y)
      have h2 := A.quotient_basicSet_coe Gpc hGpcA x
      rw [hmk, h2] at h1
      have hw_img : QuotientGroup.mk' Gpc w ∈
          QuotientGroup.mk' Gpc '' (A.basicSet x : Set G) := ⟨w, hw, rfl⟩
      rw [← h1]
      exact hw_img
    obtain ⟨v, hv, hv_eq⟩ := himg
    refine ⟨w⁻¹ * v, ?_, ?_⟩
    · have hker : w⁻¹ * v ∈ (QuotientGroup.mk' Gpc).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hv_eq, inv_mul_cancel]
      rwa [QuotientGroup.ker_mk'] at hker
    · rwa [mul_inv_cancel_left]
  -- periodicity of all elements of `p`-part ≥ `p ^ a`
  have hper_ge : ∀ (k : ℕ) {x y : G}, x ∈ Gp → orderOf x = p ^ (a + k) → y ∈ Gpc →
      A.IsPeriodicAt p (x * y) := by
    intro k
    induction k with
    | zero =>
      intro x y hxGp hx hy
      rw [add_zero] at hx
      obtain ⟨τ, hτ⟩ := IsCyclic.exists_mulAut_apply_eq (ha.trans hx.symm)
      have hτw₂ : τ w₂ ∈ A.basicSet x := by
        rw [← hτ, A.mulAut_mem_basicSet_iff]
        exact hw₂
      obtain ⟨y', hy', hmem⟩ := hproj hxGp hy hτw₂
      by_contra hnot
      set L := Subgroup.closure (A.basicSet (x * y) : Set G) with hL
      have hcop_xy : (orderOf x).Coprime (orderOf y) := by
        rw [hx]
        exact (hp.coprime_iff_not_dvd.mpr hy).pow_left a
      have hoxy : orderOf (x * y) = p ^ a * orderOf y := by
        rw [(Commute.all x y).orderOf_mul_eq_mul_orderOf_of_coprime hcop_xy, hx]
      have hpL : p ∣ Nat.card L := by
        have hpa : p ∣ p ^ a := dvd_pow_self p (by omega)
        exact (hpa.trans (hoxy ▸ dvd_mul_right _ _)).trans
          (Subgroup.orderOf_dvd_natCard L (Subgroup.subset_closure (A.mem_basicSet_self _)))
      have hxyM : x * y ∉ L.map (powMonoidHom p) :=
        not_mem_map_pow hp hPA hP hnot hpL (A.mem_basicSet_self _)
      have hmemM : τ w₂ * y' ∉ L.map (powMonoidHom p) :=
        not_mem_map_pow hp hPA hP hnot hpL hmem
      have hiff := same_prime_pow_dvd_orderOf_of_not_mem_map_pow hp hpL
        (Subgroup.subset_closure (A.mem_basicSet_self _)) (Subgroup.subset_closure hmem)
        hxyM hmemM (a + 1)
      have hnot_lhs : ¬ p ^ (a + 1) ∣ orderOf (x * y) := by
        rw [hoxy]
        intro h1
        have h2 : p ^ (a + 1) ∣ p ^ a :=
          ((hp.coprime_iff_not_dvd.mpr hy).pow_left (a + 1)).dvd_of_dvd_mul_right h1
        have h3 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h2
        omega
      have h_rhs : p ^ (a + 1) ∣ orderOf (τ w₂ * y') := by
        have hτo : orderOf (τ w₂) = p ^ b := by rw [MulEquiv.orderOf_eq, hb]
        have hcop' : (orderOf (τ w₂)).Coprime (orderOf y') := by
          rw [hτo]
          exact (hp.coprime_iff_not_dvd.mpr hy').pow_left b
        rw [(Commute.all (τ w₂) y').orderOf_mul_eq_mul_orderOf_of_coprime hcop', hτo]
        exact (pow_dvd_pow p (by omega : a + 1 ≤ b)).mul_right _
      exact hnot_lhs (hiff.mpr h_rhs)
    | succ k ih =>
      intro x y hxGp hx hy
      have hxp_o : orderOf (x ^ p) = p ^ (a + k) := by
        rw [orderOf_pow_of_dvd hp.ne_zero (hx ▸ dvd_pow_self p (by omega)), hx, ← add_assoc,
          pow_succ, Nat.mul_div_cancel _ hp.pos]
      have hpow : A.IsPeriodicAt p ((x * y) ^ p) := by
        rw [mul_pow]
        exact ih (Gp.pow_mem hxGp p) hxp_o (Gpc.pow_mem hy p)
      by_contra hnot
      obtain ⟨rfl, h8, h16⟩ := eq_two_of_isPeriodicAt_pow hp hPA hP hnot hpow
      have hcop_xy : (orderOf x).Coprime (orderOf y) := by
        rw [hx]
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr hy).pow_left (a + (k + 1))
      have hoxy : orderOf (x * y) = 2 ^ (a + (k + 1)) * orderOf y := by
        rw [(Commute.all x y).orderOf_mul_eq_mul_orderOf_of_coprime hcop_xy, hx]
      have hak : a + (k + 1) ≤ 3 := by
        by_contra h4
        exact h16 ((pow_dvd_pow 2 (show 4 ≤ a + (k + 1) by omega)).trans
          (hoxy ▸ dvd_mul_right _ _))
      have ha_eq : a = 2 := by omega
      have hk_eq : k = 0 := by omega
      have hxp2 : orderOf (x ^ 2) = 4 := by simp [hxp_o, ha_eq, hk_eq]
      have hw₁o : orderOf w₁ = 4 := by rw [ha, ha_eq]; decide
      obtain ⟨τ, hτ⟩ := IsCyclic.exists_mulAut_apply_eq (hw₁o.trans hxp2.symm)
      have hτw₂ : τ w₂ ∈ A.basicSet (x ^ 2) := by
        rw [← hτ, A.mulAut_mem_basicSet_iff]
        exact hw₂
      obtain ⟨y', hy', hmem⟩ := hproj (Gp.pow_mem hxGp 2) (Gpc.pow_mem hy 2) hτw₂
      have hτo : orderOf (τ w₂) = 2 ^ b := by rw [MulEquiv.orderOf_eq, hb]
      have h8τ : 8 ∣ orderOf (τ w₂) := by
        rw [hτo, show (8 : ℕ) = 2 ^ 3 by decide]
        exact pow_dvd_pow 2 (by omega : 3 ≤ b)
      have hcop' : (orderOf (τ w₂)).Coprime (orderOf y') := by
        rw [hτo]
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr hy').pow_left b
      have h8_mem : 8 ∣ orderOf (τ w₂ * y') := by
        rw [(Commute.all (τ w₂) y').orderOf_mul_eq_mul_orderOf_of_coprime hcop']
        exact h8τ.mul_right _
      have hE := isASet_pow_of_not_isPeriodicAt Nat.prime_two hPA hP hnot
      rw [← mul_pow] at hmem
      obtain ⟨v, hv, hv2⟩ := hE ((x * y) ^ 2) ⟨x * y, A.mem_basicSet_self _, rfl⟩ hmem
      set L := Subgroup.closure (A.basicSet (x * y) : Set G) with hL
      have h2L : 2 ∣ Nat.card L := (by decide : 2 ∣ 8).trans
        (h8.trans (Subgroup.orderOf_dvd_natCard L
          (Subgroup.subset_closure (A.mem_basicSet_self _))))
      have hxyM : x * y ∉ L.map (powMonoidHom 2) :=
        not_mem_map_pow Nat.prime_two hPA hP hnot h2L (A.mem_basicSet_self _)
      have hvM : v ∉ L.map (powMonoidHom 2) :=
        not_mem_map_pow Nat.prime_two hPA hP hnot h2L hv
      have h16v : ¬ 16 ∣ orderOf v := by
        rw [show (16 : ℕ) = 2 ^ 4 by decide,
          ← same_prime_pow_dvd_orderOf_of_not_mem_map_pow Nat.prime_two h2L
            (Subgroup.subset_closure (A.mem_basicSet_self _)) (Subgroup.subset_closure hv)
            hxyM hvM 4]
        exact h16
      have h2v : 2 ∣ orderOf v :=
        (by decide : 2 ∣ 8).trans (h8_mem.trans (hv2 ▸ orderOf_pow_dvd 2))
      have h8v2 : 8 ∣ orderOf (v ^ 2) := hv2 ▸ h8_mem
      rw [orderOf_pow_of_dvd two_ne_zero h2v] at h8v2
      exact h16v ((Nat.dvd_div_iff_mul_dvd h2v).mp h8v2)
  -- construct the wedge decomposition `(P, H)`
  let Sp : Set G := {g : G | ¬ A.IsPeriodicAt p g}
  have hSp : A.IsASet Sp := fun g hg h hh hp => hg (hp.of_mem hPA hP (A.mem_basicSet_comm.mp hh))
  let H : Subgroup G := Subgroup.closure Sp ⊔ P
  have hH : A.IsASubgroup H := isASubgroup_sup (A.isASubgroup_closure_of_isASet hSp) hPA
  let H₀ : Subgroup G := Subgroup.zpowers (w₁ ^ p)
  have hH₀_o : Nat.card H₀ = p ^ (a - 1) := by
    rw [Nat.card_zpowers, orderOf_pow_of_dvd hp.ne_zero (ha ▸ dvd_pow_self p (by omega)), ha]
    conv_lhs =>
      rw [← Nat.sub_add_cancel (by omega : 1 ≤ a), pow_succ, Nat.mul_div_cancel _ hp.pos]
  have hP_le : P ≤ H₀ := fun z hz => by
    refine mem_of_orderOf_dvd_card ?_
    rw [hH₀_o]
    exact (hP ▸ Subgroup.orderOf_dvd_natCard P hz).trans (dvd_pow_self p (by omega))
  have hH₀_Gp : H₀ ≤ Gp := Subgroup.zpowers_le.mpr (Gp.pow_mem hw₁U.2 p)
  have hSp_le : Sp ⊆ (H₀ ⊔ Gpc : Subgroup G) := by
    intro g hg
    obtain ⟨y, hy, x, hx, hxy⟩ := Subgroup.mem_sup.mp
      ((hallComplSubgroup_sup_primaryComponent (G := G) hp).symm ▸ Subgroup.mem_top g)
    obtain ⟨j, hj⟩ := (mem_primaryComponent_iff hp).mp hx
    have hja : j < a := by
      by_contra hle
      have hj_eq : j = a + (j - a) := by omega
      have hper : A.IsPeriodicAt p g := by
        rw [← hxy, mul_comm]
        exact hper_ge (j - a) hx (hj_eq ▸ hj) hy
      exact hg hper
    have hxH₀ : x ∈ H₀ :=
      mem_of_orderOf_dvd_card (by rw [hH₀_o, hj]; exact pow_dvd_pow p (by omega))
    rw [← hxy, mul_comm]
    exact Subgroup.mul_mem_sup hxH₀ hy
  have hH_le : H ≤ H₀ ⊔ Gpc :=
    sup_le ((Subgroup.closure_le _).mpr hSp_le) (hP_le.trans le_sup_left)
  have hw₁_not : w₁ ∉ H₀ ⊔ Gpc := by
    intro hmem
    obtain ⟨h, hh, y, hy, hhy⟩ := Subgroup.mem_sup.mp hmem
    have hy_bot : y ∈ Gpc ⊓ Gp := by
      refine ⟨hy, ?_⟩
      rw [(eq_inv_mul_iff_mul_eq (a := y) (b := h) (c := w₁)).mpr hhy]
      exact Gp.mul_mem (Gp.inv_mem (hH₀_Gp hh)) hw₁U.2
    rw [hallComplSubgroup_inf_primaryComponent, Subgroup.mem_bot] at hy_bot
    rw [hy_bot, mul_one] at hhy
    have h1 : p ^ a ∣ p ^ (a - 1) := by
      rw [← hH₀_o, ← ha]
      exact Subgroup.orderOf_dvd_natCard H₀ (hhy ▸ hh)
    have h2 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h1
    omega
  have hH_ne_top : H ≠ ⊤ := fun htop => hw₁_not (hH_le (htop ▸ Subgroup.mem_top w₁))
  have hP1 : P ≠ ⊥ := fun h => hp.one_lt.ne' (by rw [← hP, h, Subgroup.card_bot])
  refine hnw ⟨P, H, hP1, le_sup_right, hH_ne_top, inferInstance, hPA, hH, fun g hg k hk => ?_⟩
  have hgSp : g ∉ Sp := fun h => hg (Subgroup.mem_sup_left (Subgroup.subset_closure h))
  have hper : A.IsPeriodicAt p g := by simpa [Sp] using hgSp
  have hkp : k ^ p = 1 := orderOf_dvd_iff_pow_eq_one.mp (hP ▸ Subgroup.orderOf_dvd_natCard P hk)
  rw [mul_comm]
  exact hper k hkp

end Algebra.SchurRing
