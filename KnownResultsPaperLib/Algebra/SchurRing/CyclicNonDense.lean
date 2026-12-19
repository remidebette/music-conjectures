module

public import KnownResultsPaperLib.Algebra.SchurRing.CyclicEight
public import KnownResultsPaperLib.Algebra.SchurRing.CyclicTrivialSplit
public import PaperLib.Algebra.SchurRing.BasicExt

/-!
# Non-dense Schur rings over a cyclic group with prime-order subgroups

When a Schur ring over a finite cyclic group is not dense, and every nontrivial `A`-subgroup
contains an `A`-subgroup of prime order, the ring is a wedge product
(`Algebra.SchurRing.isWedgeProduct_of_not_isDense`).

The proof first extends Proposition 2.7 to elements whose order has any power of `q`
(`Algebra.SchurRing.exists_coprime_of_not_isPeriodicAt`). So, for the order `q` of an `A`-subgroup,
either the ring is a wedge product or the elements of order prime to `q` form an `A`-subgroup
(`isWedgeProduct_or_isASubgroup_notDvd`). If the ring is not a wedge product, take `g` and an
element of its basic set whose order has a larger power of a prime `p`: modulo the elements of order
prime to `p`, the same happens at every element whose order has the same power `p ^ a` of `p`, and
the ring is periodic at `p` at every element whose order is divisible by `p ^ a`.

**Source.** K. H. Leung and S. H. Man, "On Schur rings over cyclic groups", Israel J. Math. 106
(1998) 251–267, Proposition 2.7, Lemma 2.8, and §§4–5, pp. 256–267. The Lean rests on PaperLib's
Schur rings (`PaperLib/Algebra/SchurRing/`, release v4.36.0; PaperLib is AI-written and
agent-reviewed).
-/

@[expose] public section

open Finset

namespace Algebra.SchurRing

/-- The elements of a finite commutative group whose order is not divisible by `q ^ (k + 1)`, for a
prime `q`. For `k = 0` it is the Hall `q'`-subgroup. -/
def notDvdSubgroup (G : Type*) [CommGroup G] [Finite G] {q : ℕ} (hq : q.Prime) (k : ℕ) :
    Subgroup G where
  carrier := {g : G | ¬ q ^ (k + 1) ∣ orderOf g}
  one_mem' := by simp [hq.ne_one]
  mul_mem' {a b} ha hb h := by
    have ha0 := (orderOf_pos a).ne'
    have hb0 := (orderOf_pos b).ne'
    have h1 := h.trans (Commute.all a b).orderOf_mul_dvd_lcm
    rw [hq.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha0 hb0), Nat.factorization_lcm ha0 hb0,
      Finsupp.sup_apply, le_sup_iff, ← hq.pow_dvd_iff_le_factorization ha0,
      ← hq.pow_dvd_iff_le_factorization hb0] at h1
    rcases h1 with h1 | h1
    · exact ha h1
    · exact hb h1
  inv_mem' {a} ha := by simpa [orderOf_inv] using ha

theorem mem_notDvdSubgroup {G : Type*} [CommGroup G] [Finite G] {q : ℕ} (hq : q.Prime) {k : ℕ}
    {g : G} :
    g ∈ notDvdSubgroup G hq k ↔ ¬ q ^ (k + 1) ∣ orderOf g := Iff.rfl

/-- Multiplying by an element of order prime to `q` does not change the powers of `q` that divide
the order. -/
theorem pow_dvd_orderOf_mul_iff {G : Type*} [CommGroup G] {q : ℕ} (hq : q.Prime) {x y : G}
    (hy : ¬ q ∣ orderOf y) (k : ℕ) : q ^ k ∣ orderOf (x * y) ↔ q ^ k ∣ orderOf x := by
  have key : ∀ {u v : G}, ¬ q ∣ orderOf v → q ^ k ∣ orderOf (u * v) → q ^ k ∣ orderOf u :=
    fun hv h => ((hq.coprime_iff_not_dvd.mpr hv).pow_left k).dvd_of_dvd_mul_right
      (h.trans (Commute.all _ _).orderOf_mul_dvd_mul_orderOf)
  exact ⟨key hy, fun h => key (u := x * y) (v := y⁻¹) (by rwa [orderOf_inv])
    (by rwa [mul_inv_cancel_right])⟩

/-- An element of finite order is the product of an element of order prime to `q` and one of order a
power of `q`. -/
theorem exists_mul_eq_of_prime {G : Type*} [CommGroup G] [Finite G] [IsCyclic G] {q : ℕ}
    (hq : q.Prime) (g : G) :
    ∃ (k : ℕ) (a b : G), ¬ q ∣ orderOf a ∧ orderOf b = q ^ k ∧ a * b = g := by
  obtain ⟨k, c, hqc, hgc⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g).ne' q hq.ne_one
  obtain ⟨a, b, ha, hb, hab⟩ := exists_mul_of_orderOf_eq_mul (by rw [hgc, mul_comm])
    ((hq.coprime_iff_not_dvd.mpr hqc).pow_left k).symm
  exact ⟨k, a, b, ha ▸ hqc, hb, hab⟩

variable {F G : Type*} [Field F] [CharZero F] [CommGroup G] [Finite G] [IsCyclic G]

/-- Two elements of a subgroup `L` outside `L ^ q` have the same `q`-part in their orders. -/
theorem same_prime_pow_dvd_orderOf_of_not_mem_map_pow {L : Subgroup G} {q : ℕ} (hq : q.Prime)
    (hL : q ∣ Nat.card L) {u v : G} (huL : u ∈ L) (hvL : v ∈ L)
    (huM : u ∉ L.map (powMonoidHom q)) (hvM : v ∉ L.map (powMonoidHom q)) (k : ℕ) :
    q ^ k ∣ orderOf u ↔ q ^ k ∣ orderOf v := by
  obtain ⟨g, hg⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq L).mp inferInstance
  have hgo : orderOf g = Nat.card L := by rw [← Nat.card_zpowers, hg]
  have hkey : ∀ w ∈ L, w ∉ L.map (powMonoidHom q) → (q ^ k ∣ orderOf w ↔ q ^ k ∣ Nat.card L) := by
    intro w hwL hwM
    obtain ⟨t, ht⟩ := Subgroup.orderOf_dvd_natCard L hwL
    refine ⟨fun h => h.trans ⟨t, ht⟩, fun h => ?_⟩
    by_cases hqt : q ∣ t
    · obtain ⟨s, rfl⟩ := hqt
      have h1 : w ∈ Subgroup.zpowers (g ^ q) := by
        rw [IsCyclic.mem_zpowers_iff_orderOf_dvd, orderOf_pow_of_dvd hq.ne_zero (hgo ▸ hL), hgo, ht,
          mul_left_comm, Nat.mul_div_cancel_left _ hq.pos]
        exact dvd_mul_right _ _
      have h2 : g ^ q ∈ L.map (powMonoidHom q) := ⟨g, hg ▸ Subgroup.mem_zpowers g, rfl⟩
      exact absurd (Subgroup.zpowers_le.mpr h2 h1) hwM
    · exact ((hq.coprime_iff_not_dvd.mpr hqt).pow_left k).dvd_of_dvd_mul_right (ht ▸ h)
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

/-- If the subgroup `Q` of prime order `q` is a union of basic sets and the elements at which `A` is
not periodic are in a proper subgroup that contains `Q`, then `A` is a wedge product. -/
theorem isWedgeProduct_of_not_isPeriodicAt_mem {A : SchurRing F G} {Q L : Subgroup G} {q : ℕ}
    (hq : q.Prime) (hQA : A.IsASubgroup Q) (hQ : Nat.card Q = q) (hQL : Q ≤ L) (hL : L ≠ ⊤)
    (h : ∀ g, ¬ A.IsPeriodicAt q g → g ∈ L) : A.IsWedgeProduct := by
  classical
  have := Fintype.ofFinite G
  let S : Set G := {g : G | ¬ A.IsPeriodicAt q g}
  have hS : A.IsASet S := fun g hg h hh hp => hg (hp.of_mem hQA hQ (A.mem_basicSet_comm.mp hh))
  have hle : Subgroup.closure S ⊔ Q ≤ L := sup_le ((Subgroup.closure_le _).mpr h) hQL
  refine ⟨Q, Subgroup.closure S ⊔ Q, fun h => hq.ne_one (by rw [← hQ, h, Subgroup.card_bot]),
    le_sup_right, fun h => hL (top_le_iff.mp (h ▸ hle)), inferInstance, hQA,
    isASubgroup_sup (A.isASubgroup_closure_of_isASet hS) hQA, fun g hg k hk => ?_⟩
  have hper : A.IsPeriodicAt q g := not_not.mp fun h =>
    hg (Subgroup.mem_sup_left (Subgroup.subset_closure h))
  rw [mul_comm]
  exact hper k (orderOf_dvd_iff_pow_eq_one.mp (hQ ▸ Subgroup.orderOf_dvd_natCard Q hk))

/-- If the subgroup of prime order `q` is a union of basic sets, then either `A` is a wedge product
or the Hall `q'`-subgroup is a union of basic sets. -/
theorem isWedgeProduct_or_isASubgroup_notDvd {A : SchurRing F G} {Q : Subgroup G} {q : ℕ}
    (hq : q.Prime) (hQA : A.IsASubgroup Q) (hQ : Nat.card Q = q) :
    A.IsWedgeProduct ∨ A.IsASubgroup (notDvdSubgroup G hq 0) := by
  refine or_iff_not_imp_right.mpr fun hnot => ?_
  -- `K` is the largest `A`-subgroup of order prime to `q`
  obtain ⟨K, ⟨hK, hKq⟩, hmax⟩ := Set.Finite.exists_maximalFor (fun K : Subgroup G => Nat.card K)
    {K : Subgroup G | A.IsASubgroup K ∧ K ≤ notDvdSubgroup G hq 0} (Set.toFinite _)
    ⟨⊥, A.isASubgroup_bot, bot_le⟩
  have hle : ∀ J : Subgroup G, A.IsASubgroup J → J ≤ notDvdSubgroup G hq 0 → J ≤ K :=
    fun J hJ hJq => le_sup_left.trans (Subgroup.eq_of_le_of_card_ge le_sup_right
      (hmax ⟨isASubgroup_sup hJ hK, sup_le hJq hKq⟩ (Subgroup.card_le_of_le le_sup_right))).ge
  obtain ⟨n, m, hqm, hGm⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := G)).ne' q hq.ne_one
  have hn : ∀ {b : G} {k : ℕ}, orderOf b = q ^ k → b ^ q ^ n = 1 := fun {b k} hb =>
    orderOf_dvd_iff_pow_eq_one.mp (hb ▸ ((hq.coprime_iff_not_dvd.mpr hqm).pow_left k)
      |>.dvd_of_dvd_mul_right (hGm ▸ hb ▸ orderOf_dvd_natCard b))
  refine isWedgeProduct_of_not_isPeriodicAt_mem hq hQA hQ
    (L := K.comap (powMonoidHom (q ^ n))) (fun z hz => ?_) (fun htop => hnot ?_) fun g hg => ?_
  · obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hq).mp
      (((Subgroup.orderOf_dvd_natCard Q hz).trans hQ.dvd).trans (pow_one q).symm.dvd)
    exact Subgroup.mem_comap.mpr (by rw [powMonoidHom_apply, hn hk]; exact K.one_mem)
  · refine le_antisymm hKq (fun y hy => ?_) ▸ hK
    have h1 : y ^ q ^ n ∈ K := Subgroup.mem_comap.mp (htop ▸ Subgroup.mem_top y)
    rw [mem_notDvdSubgroup, zero_add, pow_one] at hy
    refine Subgroup.zpowers_le.mpr h1 (IsCyclic.mem_zpowers_iff_orderOf_dvd.mpr ?_)
    rw [Nat.Coprime.orderOf_pow ((hq.coprime_iff_not_dvd.mpr hy).symm.pow_right n)]
  · obtain ⟨k, a, b, ha, hb, hab⟩ := exists_mul_eq_of_prime hq g
    obtain ⟨J, hJA, hJq, haJ⟩ := exists_coprime_of_not_isPeriodicAt hq hQA hQ k hg ha hb hab
    refine Subgroup.mem_comap.mpr ?_
    rw [powMonoidHom_apply, ← hab, mul_pow, hn hb, mul_one]
    refine K.pow_mem (hle J hJA (fun j hj h => hJq ?_) haJ) _
    exact (by simpa using h : q ∣ orderOf j).trans (Subgroup.orderOf_dvd_natCard J hj)

/-- **Main theorem for non-dense Schur rings with prime-order subgroups.** If `A` is not dense and
every nontrivial `A`-subgroup contains an `A`-subgroup of prime order, then `A` is a wedge
product. -/
theorem isWedgeProduct_of_not_isDense {A : SchurRing F G} (hdense : ¬ A.IsDense)
    (hprime : ∀ H : Subgroup G, A.IsASubgroup H → H ≠ ⊥ →
      ∃ Q : Subgroup G, Q ≤ H ∧ A.IsASubgroup Q ∧ (Nat.card Q).Prime) :
    A.IsWedgeProduct := by
  classical
  by_contra hnw
  -- for each prime `q` that divides the order of `G`, the subgroup of order `q` is an `A`-subgroup
  have hQ_all : ∀ {q : ℕ}, q.Prime → q ∣ Nat.card G →
      ∃ Q : Subgroup G, A.IsASubgroup Q ∧ Nat.card Q = q := by
    intro q hq hqG
    have := Fact.mk hq
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' q hqG
    have hzN := Subgroup.subset_closure (A.mem_basicSet_self z)
    obtain ⟨Q, hQN, hQA, hQ⟩ := hprime (Subgroup.closure (A.basicSet z : Set G))
      (A.isASubgroup_closure_of_isASet (A.isASet_basicSet z)) fun h => hq.ne_one <| by
        rw [h] at hzN; rw [← hz, Subgroup.mem_bot.mp hzN, orderOf_one]
    refine ⟨Q, hQA, by_contra fun hne => ?_⟩
    have hR := (isWedgeProduct_or_isASubgroup_notDvd hQ hQA rfl).resolve_left hnw
    have hzR : z ∈ notDvdSubgroup G hQ 0 := by
      rw [mem_notDvdSubgroup, zero_add, pow_one, hz]
      exact fun h => hne ((Nat.prime_dvd_prime_iff_eq hQ hq).mp h)
    have := Fact.mk hQ
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := Q) _ dvd_rfl
    refine (Subgroup.closure_le _).mpr (hR z hzR) (hQN y.2) ?_
    rw [zero_add, pow_one, Subgroup.orderOf_coe, hy]
  -- an element `g` and an element `w` of its basic set whose order has a larger power of `p`
  obtain ⟨U, hU⟩ := not_forall.mp hdense
  obtain ⟨g, w, hw, hwg⟩ : ∃ g, ∃ w ∈ A.basicSet g, ¬ orderOf w ∣ orderOf g := by
    by_contra! h0
    exact hU fun x hx y hy =>
      IsCyclic.mem_of_orderOf_dvd_card ((h0 x y hy).trans (Subgroup.orderOf_dvd_natCard U hx))
  obtain ⟨p, a, hp, hpw, hpg⟩ : ∃ p a : ℕ, p.Prime ∧ p ^ (a + 1) ∣ orderOf w ∧
      p ^ a ∣ orderOf g ∧ ¬ p ^ (a + 1) ∣ orderOf g := by
    obtain ⟨p, k, hp, hk, hkg⟩ : ∃ p k : ℕ, p.Prime ∧ p ^ k ∣ orderOf w ∧ ¬ p ^ k ∣ orderOf g := by
      by_contra! h0
      exact hwg ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p k hp => h0 p k hp)
    obtain ⟨e, c, hpc, hgc⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g).ne' p hp.ne_one
    have he : ¬ p ^ (e + 1) ∣ orderOf g := by
      rw [hgc, pow_succ]
      exact fun h => hpc ((mul_dvd_mul_iff_left (pow_ne_zero e hp.ne_zero)).mp h)
    have hek : e + 1 ≤ k := by
      by_contra hlt
      exact hkg ((pow_dvd_pow p (by omega)).trans (hgc ▸ dvd_mul_right _ _))
    exact ⟨p, e, hp, (pow_dvd_pow p hek).trans hk, hgc ▸ dvd_mul_right _ _, he⟩
  obtain ⟨P, hPA, hP⟩ := hQ_all hp
    ((dvd_pow_self p a.succ_ne_zero).trans (hpw.trans (orderOf_dvd_natCard w)))
  have hRA := (isWedgeProduct_or_isASubgroup_notDvd hp hPA hP).resolve_left hnw
  set R := notDvdSubgroup G hp 0
  have hR : ∀ {y : G}, y ∈ R ↔ ¬ p ∣ orderOf y := by
    intro y; rw [mem_notDvdSubgroup, zero_add, pow_one]
  have hPL : ∀ {k : ℕ}, 1 ≤ k → P ≤ notDvdSubgroup G hp k := fun {k} hk x hx h => by
    have h1 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt (k := k + 1) (l := 1)).mp
      (h.trans ((Subgroup.orderOf_dvd_natCard P hx).trans (by rw [hP, pow_one])))
    omega
  have ha2 : 2 ≤ a := by
    by_contra hlt
    obtain ⟨j, x, y, hx, hy, hxy⟩ := exists_mul_eq_of_prime hp g
    have hgPR : g ∈ P ⊔ R := by
      rw [← hxy, mul_comm]
      refine Subgroup.mul_mem_sup (IsCyclic.mem_of_orderOf_dvd_card ?_) (hR.mpr hx)
      have h1 : ¬ p ^ (a + 1) ∣ p ^ j := by
        rw [← hy, ← pow_dvd_orderOf_mul_iff hp hx, mul_comm, hxy]; exact hpg.2
      have h2 : ¬ a + 1 ≤ j := fun h => h1 (pow_dvd_pow p h)
      rw [hP, hy]
      exact (pow_dvd_pow p (by omega : j ≤ 1)).trans (pow_one p).dvd
    have hwPR := isASubgroup_sup hPA hRA g hgPR hw
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    · exact hRA g hpg.2 hw hpw
    · exact sup_le (hPL le_rfl) (fun y hy h => hR.mp hy ((dvd_pow_self p two_ne_zero).trans h))
        hwPR hpw
  -- the same holds at every element whose order has the same power of `p` as that of `g`
  have hjump : ∀ x : G, p ^ a ∣ orderOf x → ¬ p ^ (a + 1) ∣ orderOf x →
      ∃ v ∈ A.basicSet x, p ^ (a + 1) ∣ orderOf v := by
    intro x hx hx'
    have hpart : ∀ {h : G}, p ^ a ∣ orderOf h → ¬ p ^ (a + 1) ∣ orderOf h →
        ∃ c b : G, ¬ p ∣ orderOf c ∧ orderOf b = p ^ a ∧ c * b = h := by
      intro h h1 h2
      obtain ⟨j, c, b, hc, hb, hcb⟩ := exists_mul_eq_of_prime hp h
      rw [← hcb, mul_comm, pow_dvd_orderOf_mul_iff hp hc, hb,
        Nat.pow_dvd_pow_iff_le_right hp.one_lt] at h1 h2
      exact ⟨c, b, hc, (by omega : j = a) ▸ hb, hcb⟩
    obtain ⟨c, b, hc, hb, hcb⟩ := hpart hpg.1 hpg.2
    obtain ⟨c', b', hc', hb', hcb'⟩ := hpart hx hx'
    obtain ⟨τ, hτ⟩ := IsCyclic.exists_mulAut_apply_eq (hb.trans hb'.symm)
    have hmk : QuotientGroup.mk' R x = QuotientGroup.mk' R (τ g) := by
      have h1 : QuotientGroup.mk' R c' = 1 := (QuotientGroup.eq_one_iff c').mpr (hR.mpr hc')
      have h2 : QuotientGroup.mk' R (τ c) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (hR.mpr (by rwa [MulEquiv.orderOf_eq]))
      rw [← hcb', ← hcb, map_mul τ, map_mul, map_mul, h1, h2, hτ]
    obtain ⟨v, hv, hvw⟩ : QuotientGroup.mk' R (τ w) ∈
        QuotientGroup.mk' R '' (A.basicSet x : Set G) := by
      rw [← A.quotient_basicSet_coe R hRA x, hmk, A.quotient_basicSet_coe R hRA]
      exact ⟨τ w, (A.mulAut_mem_basicSet_iff τ).mpr hw, rfl⟩
    refine ⟨v, hv, ?_⟩
    have h1 : v⁻¹ * τ w ∈ R := QuotientGroup.eq.mp hvw
    rw [← pow_dvd_orderOf_mul_iff hp (hR.mp h1), mul_inv_cancel_left, MulEquiv.orderOf_eq]
    exact hpw
  -- so `A` is periodic at every element whose order is divisible by `p ^ a`
  have hsame : ∀ {x v : G}, ¬ A.IsPeriodicAt p x → p ∣ orderOf x → v ∈ A.basicSet x → ∀ k,
      (p ^ k ∣ orderOf x ↔ p ^ k ∣ orderOf v) := by
    intro x v hnot hpx hv
    have hxL := Subgroup.subset_closure (A.mem_basicSet_self x)
    have hpL := hpx.trans (Subgroup.orderOf_dvd_natCard _ hxL)
    exact same_prime_pow_dvd_orderOf_of_not_mem_map_pow hp hpL hxL (Subgroup.subset_closure hv)
      (not_mem_map_pow hp hPA hP hnot hpL (A.mem_basicSet_self x))
      (not_mem_map_pow hp hPA hP hnot hpL hv)
  have hper : ∀ (k : ℕ) {x : G}, p ^ (a + k) ∣ orderOf x → ¬ p ^ (a + k + 1) ∣ orderOf x →
      A.IsPeriodicAt p x := by
    intro k
    induction k with
    | zero =>
      intro x hx hx'
      by_contra hnot
      obtain ⟨v, hv, hpv⟩ := hjump x hx hx'
      exact hx' ((hsame hnot ((dvd_pow_self p (by omega)).trans hx) hv _).mpr hpv)
    | succ k ih =>
      intro x hx hx'
      have hpx : p ∣ orderOf x := (dvd_pow_self p (by omega)).trans hx
      have hdiv : ∀ j, p ^ j ∣ orderOf (x ^ p) ↔ p ^ (j + 1) ∣ orderOf x := fun j => by
        rw [orderOf_pow_of_dvd hp.ne_zero hpx, Nat.dvd_div_iff_mul_dvd hpx, pow_succ']
      have hxp := (hdiv (a + k)).mpr hx
      have hxp' := mt (hdiv (a + k + 1)).mp hx'
      by_contra hnot
      obtain ⟨rfl, h8, h16⟩ := eq_two_of_isPeriodicAt_pow hp hPA hP hnot (ih hxp hxp')
      have hak : ¬ 4 ≤ a + (k + 1) := fun h => h16 ((pow_dvd_pow 2 h).trans hx)
      obtain ⟨rfl, rfl⟩ : a = 2 ∧ k = 0 := by omega
      obtain ⟨v', hv', h8v'⟩ := hjump (x ^ 2) hxp hxp'
      obtain ⟨v, hv, rfl⟩ := isASet_pow_of_not_isPeriodicAt hp hPA hP hnot (x ^ 2)
        ⟨x, A.mem_basicSet_self x, rfl⟩ hv'
      have h2v : 2 ∣ orderOf v := by simpa using (hsame hnot hpx hv 1).mp (by simpa using hpx)
      rw [orderOf_pow_of_dvd two_ne_zero h2v, Nat.dvd_div_iff_mul_dvd h2v, ← pow_succ'] at h8v'
      exact h16 ((hsame hnot hpx hv 4).mpr h8v')
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  refine hnw (isWedgeProduct_of_not_isPeriodicAt_mem hp hPA hP (hPL (by omega : 1 ≤ b))
    (fun h => (h ▸ Subgroup.mem_top g : g ∈ notDvdSubgroup G hp b) hpg.1) fun x hx h => hx ?_)
  obtain ⟨e, c, hpc, hxc⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos x).ne' p hp.ne_one
  have he : ¬ p ^ (e + 1) ∣ orderOf x := by
    rw [hxc, pow_succ]
    exact fun h => hpc ((mul_dvd_mul_iff_left (pow_ne_zero e hp.ne_zero)).mp h)
  have hle : b + 1 ≤ e := by
    by_contra hlt
    exact he ((pow_dvd_pow p (by omega)).trans h)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact hper k (hxc ▸ dvd_mul_right _ _) he

end Algebra.SchurRing
