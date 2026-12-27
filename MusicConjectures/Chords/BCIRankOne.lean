module

public import MusicConjectures.Chords.BCIEqualOrbits
public import MusicConjectures.Chords.BCIParabolicStep
public import MusicConjectures.Chords.BCISymplecticSylow
public import Mathlib.GroupTheory.GroupAction.Quotient
public import TauCeti.GroupTheory.GroupAction.TwoTransitive.DoubleCoset

/-!
# The point stabilisers of a group of rank one

A *group of rank one* acts here on a set `Y` of `p ^ a + 1` points, and the stabiliser `B` of a
point `o` has a normal subgroup `U` with `p ^ a` elements that moves each other point, and whose
index in `B` is not a multiple of `p` (`RankOne`). The Suzuki groups and the Ree groups `²G₂(q)` are
of this kind. This file is the general argument of `notes/problems/bci-lie-type-argument.md` for
them, where the diagram has one node only, so there is no proper parabolic subgroup but `B`.

Let the group act on another set `X` transitively, with orbits of the same length for the
stabiliser `L` of a point on the other points, and let `T = L ∩ U` be a Sylow `p`-subgroup of `L`.

* `RankOne.stabilizer_eq`: if `L` is contained in `B`, it is equal to `B`.
* `RankOne.dvd_of_orbit`: if not, the orbit of `o` under `L` has `1 + s |T|` points, and this number
  divides `h (p ^ e - s)`, where `h` is the index of `U` in `B` and `p ^ e` that of `T` in `U`.
* `RankOne.normalClosure_le`: if this orbit is `Y`, `L` contains the conjugates of each subset of
  `L` that `B` normalises.

M. Suzuki, *On a class of doubly transitive groups*, Annals of Mathematics 75 (1962), 105-145;
W. M. Kantor, W. M. O'Nan, G. M. Seitz, *2-transitive groups in which the stabilizer of two points
is cyclic*, J. Algebra 21 (1972), 17-50.
-/

@[expose] public section

open MulAction
open scoped commutatorElement

/-- A group of rank one: a group `Γ` that acts on a set `Y` of `p ^ a + 1` points, with a point `o`
whose stabiliser has a normal subgroup `U` of order `p ^ a` that acts freely on the other points,
and of index `h` not a multiple of `p`. -/
structure RankOne (Γ Y : Type*) [Group Γ] [MulAction Γ Y] (p a h : ℕ) where
  /-- The fixed point. -/
  o : Y
  /-- The normal subgroup of the stabiliser. -/
  U : Subgroup Γ
  U_le : U ≤ stabilizer Γ o
  conj_mem : ∀ b ∈ stabilizer Γ o, ∀ u ∈ U, b * u * b⁻¹ ∈ U
  free : ∀ u ∈ U, ∀ y : Y, y ≠ o → u • y = y → u = 1
  card_U : Nat.card U = p ^ a
  card_Y : Nat.card Y = p ^ a + 1
  card_B : Nat.card (stabilizer Γ o) = p ^ a * h
  not_dvd : ¬ p ∣ h

/-- **A group of rank one from its double cosets**: a group `Γ = B ∪ U w B`, where `B` normalises
`U` and `w⁻¹ u w` is not in `B` for `u` in `U - 1`, acts on the cosets of `B`. -/
def RankOne.ofDoubleCoset {Γ : Type*} [Group Γ] {p a h : ℕ} (hp : p ≠ 0) (B U : Subgroup Γ) (w : Γ)
    (hUB : U ≤ B) (hBU : ∀ b ∈ B, ∀ u ∈ U, b * u * b⁻¹ ∈ U) (hwB : w ∉ B)
    (hw : ∀ u ∈ U, w⁻¹ * u * w ∈ B → u = 1)
    (hΓ : ∀ g : Γ, g ∈ B ∨ ∃ u ∈ U, ∃ b ∈ B, g = u * w * b) (cU : Nat.card U = p ^ a)
    (cB : Nat.card B = p ^ a * h) (hh : ¬ p ∣ h) : RankOne Γ (Γ ⧸ B) p a h where
  o := (1 : Γ)
  U := U
  U_le := by rwa [stabilizer_quotient]
  conj_mem := by rwa [stabilizer_quotient]
  free := by
    intro u hu y hy huy
    induction y using QuotientGroup.induction_on with | H g => ?_
    rcases hΓ g with hg | ⟨v, hv, b, hb, rfl⟩
    · exact absurd (QuotientGroup.eq.2 (by simpa using hg) : (g : Γ ⧸ B) = (1 : Γ)) hy
    have h1 : (v * w * b)⁻¹ * (u * (v * w * b)) ∈ B := QuotientGroup.eq.1 huy.symm
    have h2 := B.mul_mem (B.mul_mem hb h1) (B.inv_mem hb)
    have h3 := hw (v⁻¹ * u * v) (U.mul_mem (U.mul_mem (U.inv_mem hv) hu) hv) (by
      convert h2 using 1; group)
    rw [mul_assoc, inv_mul_eq_one] at h3
    exact mul_eq_right.1 h3.symm
  card_U := cU
  card_Y := by
    have : Finite U := Nat.finite_of_card_ne_zero (cU ▸ pow_ne_zero _ hp)
    have h1 := Subgroup.natCard_quotient_eq_one_add_natCard_of_mem_or_mem_doubleCoset hUB hwB
      (fun g => (hΓ g).imp_right fun ⟨u, hu, b, hb, h⟩ =>
        DoubleCoset.mem_doubleCoset.2 ⟨u, hu, b, hb, h⟩) (by
        intro u hu v hv b hb b' hb' h
        refine (inv_mul_eq_one.1 (hw (v⁻¹ * u) (U.mul_mem (U.inv_mem hv) hu) ?_)).symm
        have h1 : w⁻¹ * (v⁻¹ * u) * w = b' * b⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq]
          calc w⁻¹ * (v⁻¹ * u) * w * b = w⁻¹ * v⁻¹ * (u * w * b) := by group
            _ = b' := by rw [h]; group
        rw [h1]
        exact B.mul_mem hb' (B.inv_mem hb))
    rw [h1, cU, add_comm]
  card_B := by rwa [stabilizer_quotient]
  not_dvd := hh

/-- If a finite group acts freely on a set, its order divides the number of points. -/
theorem MulAction.card_dvd_card_of_free {G D : Type*} [Group G] [MulAction G D]
    (h : ∀ d : D, stabilizer G d = ⊥) : Nat.card G ∣ Nat.card D := by
  rw [Nat.card_congr (selfEquivOrbitsQuotientProd h), Nat.card_prod]
  exact dvd_mul_left _ _

/-- If all the points have the same stabiliser, its index divides the number of points. -/
theorem MulAction.index_dvd_card {G D : Type*} [Group G] [MulAction G D] [Finite D] {K : Subgroup G}
    (h : ∀ d : D, stabilizer G d = K) : K.index ∣ Nat.card D := by
  have := Fintype.ofFinite (Quotient (orbitRel G D))
  rw [Nat.card_congr (selfEquivSigmaOrbits G D), Nat.card_sigma]
  refine Finset.dvd_sum fun o _ => ?_
  rw [Nat.card_coe_set_eq, ← index_stabilizer, h]

/-- In a transitive group on `m + 1` points where each element but 1 has at most one fixed point, at
most `m` elements have no fixed point. -/
theorem MulAction.card_fixedPointFree_le {G Y : Type*} [Group G] [MulAction G Y] [Finite G]
    [Finite Y] [IsPretransitive G Y] [Nonempty Y] {m : ℕ} (hm : Nat.card Y = m + 1)
    (h : ∀ g : G, ∀ y z : Y, g • y = y → g • z = z → y ≠ z → g = 1) :
    Nat.card {g : G // ∀ y : Y, g • y ≠ y} ≤ m := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite Y
  have := Fintype.ofFinite (Quotient (orbitRel G Y))
  have h1 := sum_card_fixedBy_eq_card_orbits_mul_card_group G Y
  have h2 : Fintype.card (Quotient (orbitRel G Y)) = 1 := by
    have := pretransitive_iff_subsingleton_quotient G Y |>.1 inferInstance
    obtain ⟨y⟩ := ‹Nonempty Y›
    exact Fintype.card_eq_one_iff.2 ⟨Quotient.mk'' y, fun _ => Subsingleton.elim _ _⟩
  rw [h2, one_mul] at h1
  have h3 : ∑ g : G, (Fintype.card (fixedBy Y g) + if ∀ y : Y, g • y ≠ y then 1 else 0) ≤
      ∑ g : G, (1 + if g = 1 then m else 0) := by
    refine Finset.sum_le_sum fun g _ => ?_
    split_ifs with hN h0 h0
    · obtain ⟨y⟩ := ‹Nonempty Y›
      exact absurd (h0 ▸ one_smul G y) (hN y)
    · have : IsEmpty (fixedBy Y g) := ⟨fun y => hN y y.2⟩
      rw [Fintype.card_eq_zero]
    · refine (Fintype.card_le_of_injective _ Subtype.val_injective).trans ?_
      rw [← Nat.card_eq_fintype_card, hm, add_comm]
    · refine Fintype.card_le_one_iff_subsingleton.2 ⟨fun y z => ?_⟩
      by_contra hyz
      exact h0 (h g y z y.2 z.2 fun h => hyz (Subtype.ext h))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, Finset.sum_ite_eq' Finset.univ 1,
    ite_eq_left (Finset.mem_univ _), Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    ← Finset.card_filter] at h3
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  omega

namespace RankOne

variable {Γ Y : Type*} [Group Γ] [MulAction Γ Y] {p a h : ℕ} (R : RankOne Γ Y p a h)
include R

theorem finite_Y : Finite Y := Nat.finite_of_card_ne_zero (by rw [R.card_Y]; omega)

/-- The order of a subgroup of `U` divides the number of points of a set with a map to `Y - o` that
preserves the actions. -/
theorem card_dvd {T : Subgroup Γ} (hT : T ≤ R.U) {D : Type*} [MulAction T D] (f : D → Y)
    (hf : ∀ (t : T) d, f (t • d) = (t : Γ) • f d) (ho : ∀ d, f d ≠ R.o) :
    Nat.card T ∣ Nat.card D := by
  refine MulAction.card_dvd_card_of_free fun d => (Subgroup.eq_bot_iff_forall _).2 fun t ht => ?_
  have h1 : (t : Γ) • f d = f d := by rw [← hf, show t • d = d from ht]
  exact Subtype.ext (R.free t (hT t.2) _ (ho d) h1)

/-- The orbit of `o` under a subgroup `L` has `1 + s |T|` points, for each subgroup `T` of `L`
contained in `U`. -/
theorem exists_card_orbit {L T : Subgroup Γ} (hTL : T ≤ L) (hT : T ≤ R.U) :
    ∃ s, Nat.card (orbit L R.o) = s * Nat.card T + 1 := by
  have := R.finite_Y
  let D : SubMulAction T Y :=
    { carrier := orbit L R.o \ {R.o}
      smul_mem' := by
        rintro t y ⟨hy, hyo⟩
        refine ⟨(orbit_eq_iff.2 hy ▸ ⟨⟨t, hTL t.2⟩, rfl⟩ : t • y ∈ orbit L R.o), fun h => hyo ?_⟩
        have h1 : (t : Γ) • y = R.o := h
        rw [Set.mem_singleton_iff, ← inv_smul_smul (t : Γ) y, h1]
        exact (stabilizer Γ R.o).inv_mem (R.U_le (hT t.2)) }
  obtain ⟨s, hs⟩ := R.card_dvd hT (D := D) Subtype.val (fun _ _ => rfl) fun d => d.2.2
  refine ⟨s, ?_⟩
  have h1 : Nat.card D = (orbit L R.o \ {R.o}).ncard := rfl
  rw [Nat.card_coe_set_eq, ← Set.ncard_sdiff_singleton_add_one (mem_orbit_self (M := L) R.o),
    ← h1, hs, mul_comm]

/-- If `L` is transitive on `Y`, it contains the conjugates of each of its subsets that the
stabiliser of `o` normalises. -/
theorem normalClosure_le {L : Subgroup Γ} (hL : orbit L R.o = Set.univ) {Z : Set Γ}
    [IsPretransitive Γ Y] (hZ : Z ⊆ L) (hB : ∀ b ∈ stabilizer Γ R.o, ∀ z ∈ Z, b * z * b⁻¹ ∈ Z) :
    Subgroup.normalClosure Z ≤ L := by
  refine (Subgroup.closure_le _).2 fun x hx => ?_
  obtain ⟨z, hz, hzx⟩ := Group.mem_conjugatesOfSet_iff.1 hx
  obtain ⟨g, rfl⟩ := isConj_iff.1 hzx
  obtain ⟨⟨l, hl⟩, hlo⟩ : g • R.o ∈ orbit L R.o := hL ▸ Set.mem_univ _
  have hb : l⁻¹ * g ∈ stabilizer Γ R.o := by
    have h0 : l • R.o = g • R.o := hlo
    rw [mem_stabilizer_iff, mul_smul, ← h0, inv_smul_smul]
  have h1 := L.mul_mem (L.mul_mem hl (hZ (hB _ hb z hz))) (L.inv_mem hl)
  rwa [show l * (l⁻¹ * g * z * (l⁻¹ * g)⁻¹) * l⁻¹ = g * z * g⁻¹ by group] at h1

theorem card_group [IsPretransitive Γ Y] : Nat.card Γ = (p ^ a + 1) * (p ^ a * h) := by
  rw [← R.card_Y, ← R.card_B, ← index_stabilizer_of_transitive Γ R.o, mul_comm,
    Subgroup.card_mul_index]

/-- If the orbit of `o` under `L` is not `Y`, its number of points divides `h (p ^ e - s)`. -/
theorem dvd_of_orbit [Finite Γ] [Fact p.Prime] [IsPretransitive Γ Y] {L T : Subgroup Γ}
    {e s : ℕ} (he : e < a) (hTe : Nat.card T * p ^ e = p ^ a)
    (hs : Nat.card (orbit L R.o) = s * Nat.card T + 1) (hse : s ≤ p ^ e) :
    s * Nat.card T + 1 ∣ h * (p ^ e - s) := by
  have hp : p.Prime := Fact.out
  have hpT : p ∣ Nat.card T := by
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro _ hTe)
    rw [hi]
    refine dvd_pow_self p fun h0 => ?_
    rw [hi, h0, pow_zero, one_mul] at hTe
    exact he.ne (Nat.pow_right_injective hp.two_le hTe)
  set δ := s * Nat.card T + 1 with hδ
  have hcop : δ.Coprime p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, hδ]
    exact fun h => hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (hpT.mul_left s)).1 h))
  have h1 : δ ∣ (p ^ a + 1) * (p ^ a * h) := by
    rw [← R.card_group, ← hs]
    refine dvd_trans ?_ L.card_subgroup_dvd_card
    rw [Nat.card_coe_set_eq, ← index_stabilizer]
    exact Subgroup.index_dvd_card _
  have h2 : δ ∣ (p ^ a + 1) * h := by
    refine (Nat.Coprime.pow_right a hcop).dvd_of_dvd_mul_left ?_
    rwa [mul_left_comm] at h1
  have h3 : δ * p ^ e = s * (p ^ a + 1) + (p ^ e - s) := by
    rw [hδ, add_mul, mul_assoc, hTe]
    have : s * (p ^ a + 1) = s * p ^ a + s := by ring
    omega
  have h4 : δ ∣ s * (p ^ a + 1) * h + (p ^ e - s) * h := by
    rw [← add_mul, ← h3, mul_assoc]
    exact dvd_mul_right _ _
  rw [mul_comm h]
  refine (Nat.dvd_add_right ?_).1 h4
  rw [mul_assoc]
  exact h2.mul_left s

/-- The index of `U` in the stabiliser of `o`. -/
theorem relIndex_U [Fact p.Prime] : R.U.relIndex (stabilizer Γ R.o) = h := by
  have h6 := Subgroup.relIndex_mul_card R.U (stabilizer Γ R.o)
  rw [inf_of_le_left R.U_le, R.card_U, R.card_B, mul_comm] at h6
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos a) h6

/-- **The stabilisers contained in the Borel subgroup.** Let `Γ` act transitively on `X`, so that
the orbits of the stabiliser `L` of `x` on the other points have the same number of points. If `L`
is contained in the stabiliser `B` of `o` and `L ∩ U` is a Sylow `p`-subgroup of `L`, not trivial,
which is `U` if `p` does not divide the number of points, then `L = B`. -/
theorem stabilizer_eq [Finite Γ] [Fact p.Prime] [IsPretransitive Γ Y] {X : Type*} [Finite X]
    [MulAction Γ X] [IsPretransitive Γ X] {x : X} (hL : stabilizer Γ x ≤ stabilizer Γ R.o)
    (hor : ∀ y z : X, y ≠ x → z ≠ x →
      Nat.card (orbit (stabilizer Γ x) y) = Nat.card (orbit (stabilizer Γ x) z))
    (hT : stabilizer Γ x ⊓ R.U ≠ ⊥) (hU : p ∣ Nat.card X ∨ R.U ≤ stabilizer Γ x) :
    stabilizer Γ x = stabilizer Γ R.o := by
  have hp : p.Prime := Fact.out
  have := R.finite_Y
  set L := stabilizer Γ x with hLdef
  -- the map from `X` to `Y`
  choose r hr using fun y : X => exists_smul_eq Γ x y
  let π : X → Y := fun y => r y • R.o
  have hπ : ∀ (g : Γ) (y : X), π (g • y) = g • π y := by
    intro g y
    have h1 : (g * r y)⁻¹ * r (g • y) ∈ stabilizer Γ R.o := hL (by
      rw [hLdef, mem_stabilizer_iff, mul_smul, hr, inv_smul_eq_iff, mul_smul, hr])
    rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, mul_smul] at h1
    exact h1
  have hπx : π x = R.o := hL (hr x)
  -- a point outside
  obtain ⟨y, hy⟩ : ∃ y, π y ≠ R.o := by
    have : Nontrivial Y := Finite.one_lt_card_iff_nontrivial.1 (by
      rw [R.card_Y]; have := pow_pos hp.pos a; omega)
    obtain ⟨w, hw⟩ := exists_ne R.o
    obtain ⟨g, hg⟩ := exists_smul_eq Γ R.o w
    exact ⟨g • x, by rwa [hπ, hπx, hg]⟩
  have hyx : y ≠ x := fun h => hy (h ▸ hπx)
  -- its orbit is a multiple of `p`
  have h1 : Nat.card (L ⊓ R.U : Subgroup Γ) ∣ Nat.card (orbit L y) := by
    let _ : MulAction (L ⊓ R.U : Subgroup Γ) (orbit L y) :=
      MulAction.compHom _ (Subgroup.inclusion (inf_le_left : L ⊓ R.U ≤ L))
    refine R.card_dvd inf_le_right (D := orbit L y) (fun z => π z) (fun t d => hπ _ _) ?_
    rintro ⟨_, ⟨⟨l, hl⟩, rfl⟩⟩ h
    refine hy ?_
    have h2 : l • π y = R.o := (hπ l y).symm.trans h
    rw [← inv_smul_smul l (π y), h2]
    exact (stabilizer Γ R.o).inv_mem (hL hl)
  have h2 : p ∣ Nat.card (orbit L y) := by
    refine dvd_trans ?_ h1
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1
      (R.card_U ▸ Subgroup.card_dvd_of_le (inf_le_right : L ⊓ R.U ≤ R.U))
    rw [hi]
    refine dvd_pow_self p fun h0 => hT (Subgroup.card_eq_one.1 ?_)
    rw [hi, h0, pow_zero]
  have hU : R.U ≤ L := hU.resolve_left fun h =>
    not_dvd_card_orbit_stabilizer hp.ne_one (fun z hz => hor y z hyx hz) h h2
  -- a point of the same fibre
  refine le_antisymm hL fun b hb => ?_
  by_contra hbL
  have hbx : b • x ≠ x := hbL
  have h3 : p ∣ Nat.card (orbit L (b • x)) := hor y _ hyx hbx ▸ h2
  have h4 : R.U.subgroupOf L ≤ stabilizer L (b • x) := by
    intro u hu
    have h5 : b⁻¹ * u * b ∈ R.U := by
      simpa using R.conj_mem b⁻¹ ((stabilizer Γ R.o).inv_mem hb) u (Subgroup.mem_subgroupOf.1 hu)
    have h6 : (b⁻¹ * u * b : Γ) • x = x := hU h5
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at h6
    exact h6
  rw [Nat.card_coe_set_eq, ← index_stabilizer] at h3
  have h5 : p ∣ R.U.relIndex (stabilizer Γ R.o) :=
    (h3.trans (Subgroup.index_dvd_of_le h4)).trans
      (Dvd.intro _ (Subgroup.relIndex_mul_relIndex _ _ _ hU hL))
  exact R.not_dvd (R.relIndex_U ▸ h5)

theorem not_dvd_index [IsPretransitive Γ Y] [Fact p.Prime] (ha : a ≠ 0) : ¬ p ∣ R.U.index := by
  have hp : p.Prime := Fact.out
  rw [← Subgroup.relIndex_mul_index R.U_le, R.relIndex_U, index_stabilizer_of_transitive,
    R.card_Y, hp.dvd_mul]
  rintro (h | h)
  · exact R.not_dvd h
  · exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_pow_self p ha)).1 h))

/-- **The stabilisers of the points.** Let `Γ` act transitively on `X`, so that the orbits of the
stabiliser of a point on the other points have the same number of points, and let `p ^ (E + 1)` not
divide the number of points. If the divisions of `RankOne.dvd_of_orbit` are impossible, there is a
point whose stabiliser `L` is the stabiliser of `o`, or is transitive on `Y` and contains a subgroup
of `U` of index at most `p ^ E`. -/
theorem exists_stabilizer [Finite Γ] [Fact p.Prime] [IsPretransitive Γ Y] {X : Type*} [Finite X]
    [Nonempty X] [MulAction Γ X] [IsPretransitive Γ X] {E : ℕ} (hE : E < a)
    (hN : ∀ e ≤ E, ∀ s, 0 < s → s < p ^ e → ¬ s * p ^ (a - e) + 1 ∣ h * (p ^ e - s))
    (hX : ¬ p ^ (E + 1) ∣ Nat.card X)
    (hor : ∀ x y z : X, y ≠ x → z ≠ x →
      Nat.card (orbit (stabilizer Γ x) y) = Nat.card (orbit (stabilizer Γ x) z)) :
    ∃ x : X, stabilizer Γ x = stabilizer Γ R.o ∨ orbit (stabilizer Γ x) R.o = Set.univ ∧
      ∃ e ≤ E, (stabilizer Γ x).relIndex R.U = p ^ e := by
  have hp : p.Prime := Fact.out
  have := R.finite_Y
  have hX0 : Nat.card X ≠ 0 := Nat.card_pos.ne'
  set v := (Nat.card X).factorization p with hv
  have hve : v ≤ E := by
    by_contra h
    exact hX ((pow_dvd_pow p (by omega)).trans (Nat.ordProj_dvd _ p))
  obtain ⟨x, e, he, hxe⟩ := (IsPGroup.of_card R.card_U).exists_index_stabilizer (X := X)
    (m := v + 1) (Nat.pow_succ_factorization_not_dvd hX0 hp)
  have hxe : (stabilizer Γ x).relIndex R.U = p ^ e := hxe
  have hcard := Subgroup.relIndex_mul_card (stabilizer Γ x) R.U
  rw [hxe, R.card_U] at hcard
  have hT : Nat.card (stabilizer Γ x ⊓ R.U : Subgroup Γ) = p ^ (a - e) := by
    refine Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e) ?_
    rw [hcard, ← pow_add, Nat.add_sub_cancel' (by omega)]
  refine ⟨x, or_iff_not_imp_left.2 fun hne => ⟨?_, e, by omega, hxe⟩⟩
  have hLB : ¬ stabilizer Γ x ≤ stabilizer Γ R.o := fun hL => by
    refine hne (R.stabilizer_eq hL (hor x) (fun h0 => ?_) ?_)
    · rw [h0, Subgroup.card_bot] at hT
      exact (Nat.one_lt_pow (by omega) hp.one_lt).ne hT
    · by_cases hpX : p ∣ Nat.card X
      · exact Or.inl hpX
      · have : v = 0 := Nat.factorization_eq_zero_of_not_dvd hpX
        obtain rfl : e = 0 := by omega
        exact Or.inr (Subgroup.relIndex_eq_one.1 (by rw [hxe, pow_zero]))
  obtain ⟨s, hs⟩ := R.exists_card_orbit (L := stabilizer Γ x) inf_le_left inf_le_right
  have hs0 : 0 < s := by
    refine Nat.pos_of_ne_zero fun h0 => hLB fun l hl => ?_
    rw [h0, zero_mul, zero_add, Nat.card_coe_set_eq, Set.ncard_eq_one] at hs
    obtain ⟨w, hw⟩ := hs
    have h1 : R.o ∈ orbit (stabilizer Γ x) R.o := mem_orbit_self _
    have h2 : l • R.o ∈ orbit (stabilizer Γ x) R.o := ⟨⟨l, hl⟩, rfl⟩
    rw [hw, Set.mem_singleton_iff] at h1 h2
    exact h2.trans h1.symm
  have hle : Nat.card (orbit (stabilizer Γ x) R.o) ≤ Nat.card Y :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  have hse : s ≤ p ^ e := by
    rw [hs, R.card_Y, ← hcard, mul_comm (p ^ e)] at hle
    exact Nat.le_of_mul_le_mul_right (by rw [mul_comm (p ^ e)]; omega) (Nat.card_pos (α :=
      (stabilizer Γ x ⊓ R.U : Subgroup Γ)))
  rcases hse.lt_or_eq with hlt | rfl
  · refine absurd ?_ (hN e (by omega) s hs0 hlt)
    rw [← hT]
    exact R.dvd_of_orbit (by omega) (by rw [mul_comm, hcard]) hs hse
  · refine (Set.eq_univ_iff_ncard _).2 ?_
    rw [← Nat.card_coe_set_eq, hs, hcard, R.card_Y]

/-- If `U` is not commutative, `L` is transitive on `Y` and the index of `L ∩ U` in `U` is 1 or `p`,
then `L` is the whole simple group. -/
theorem eq_top_of_relIndex [Finite Γ] [Fact p.Prime] [IsPretransitive Γ Y] [IsSimpleGroup Γ]
    {L : Subgroup Γ} (hL : orbit L R.o = Set.univ) {e : ℕ} (he : e < 2)
    (hLe : L.relIndex R.U = p ^ e) {u v : Γ} (hu : u ∈ R.U) (hv : v ∈ R.U) (huv : u * v ≠ v * u) :
    L = ⊤ := by
  have h1 := (IsPGroup.of_card R.card_U).commutator_le_of_index he hLe
  let Z : Set Γ := {z | ∃ u ∈ R.U, ∃ v ∈ R.U, ⁅u, v⁆ = z}
  have hZ : Z ⊆ L := by
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact Subgroup.mem_subgroupOf.1 (h1 (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top (⟨u, hu⟩ : R.U)) (Subgroup.mem_top (⟨v, hv⟩ : R.U))))
  have h2 := R.normalClosure_le hL hZ (by
    rintro b hb _ ⟨u, hu, v, hv, rfl⟩
    exact ⟨_, R.conj_mem b hb u hu, _, R.conj_mem b hb v hv, by
      simp only [commutatorElement_def]; group⟩)
  rcases Subgroup.Normal.eq_bot_or_eq_top (Subgroup.normalClosure Z) with h | h
  · have h3 : ⁅u, v⁆ ∈ Subgroup.normalClosure Z :=
      Subgroup.subset_normalClosure ⟨u, hu, v, hv, rfl⟩
    rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h3
    exact absurd h3 huv
  · exact top_le_iff.1 (h ▸ h2)

/-- **The subgroups that meet the involutions in half of them.** Let `Z` be a central subgroup of
`U` with `2 ^ k` elements, `3 ≤ k`, of square 1, normalised by the stabiliser `B` of `o`, in which
only `U` commutes with an element of `Z - 1`. No subgroup `L` transitive on `Y` has half of `Z`:
`L ∩ B` would be in `U`, and the products of an involution of `L ∩ Z` and one of a conjugate would
be too many elements without a fixed point. -/
theorem card_inf_ne [Finite Γ] {L Z : Subgroup Γ} {k : ℕ} (hk : 3 ≤ k) (hh : h = 2 ^ k - 1)
    (hL : orbit L R.o = Set.univ) (hZU : Z ≤ R.U) (hZ2 : ∀ z ∈ Z, z * z = 1)
    (hZB : ∀ b ∈ stabilizer Γ R.o, ∀ z ∈ Z, b * z * b⁻¹ ∈ Z)
    (hZc : ∀ u ∈ R.U, ∀ z ∈ Z, u * z = z * u)
    (hc : ∀ b ∈ stabilizer Γ R.o, ∀ z ∈ Z, z ≠ 1 → b * z = z * b → b ∈ R.U) [Fact p.Prime] :
    Nat.card (L ⊓ Z : Subgroup Γ) ≠ 2 ^ (k - 1) := by
  intro hcard
  have := R.finite_Y
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hcard
  have hj : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right two_pos (by omega)
  let D := {z : (L ⊓ Z : Subgroup Γ) // z ≠ 1}
  have hD : Nat.card D = 2 ^ j - 1 := by
    have h1 := Set.ncard_add_ncard_compl ({1} : Set (L ⊓ Z : Subgroup Γ))
    rw [Set.ncard_singleton, hcard] at h1
    have h2 : Nat.card D = ({1}ᶜ : Set (L ⊓ Z : Subgroup Γ)).ncard := rfl
    omega
  -- the stabiliser of `o` in `L` is in `U`
  have hLU : L ⊓ stabilizer Γ R.o ≤ R.U := by
    let _ : MulAction (L ⊓ stabilizer Γ R.o : Subgroup Γ) D :=
      { smul := fun m z => ⟨⟨m * z * (m : Γ)⁻¹,
          L.mul_mem (L.mul_mem m.2.1 z.1.2.1) (L.inv_mem m.2.1), hZB _ m.2.2 _ z.1.2.2⟩,
          fun h => z.2 (Subtype.ext (conj_eq_one_iff.1 (congrArg Subtype.val h)))⟩
        one_smul := fun z => Subtype.ext (Subtype.ext (by
          change (1 : Γ) * z * (1 : Γ)⁻¹ = z; group))
        mul_smul := fun m n z => Subtype.ext (Subtype.ext (by
          change (m * n : Γ) * z * (m * n : Γ)⁻¹ = m * (n * z * (n : Γ)⁻¹) * (m : Γ)⁻¹; group)) }
    have h1 := MulAction.index_dvd_card (G := (L ⊓ stabilizer Γ R.o : Subgroup Γ)) (D := D)
      (K := R.U.subgroupOf (L ⊓ stabilizer Γ R.o)) (by
        intro z
        ext m
        rw [mem_stabilizer_iff, Subgroup.mem_subgroupOf]
        have h2 : m • z = z ↔ (m : Γ) * z * (m : Γ)⁻¹ = z :=
          ⟨fun h => congrArg (fun z : D => ((z : (L ⊓ Z : Subgroup Γ)) : Γ)) h,
            fun h => Subtype.ext (Subtype.ext h)⟩
        rw [h2, mul_inv_eq_iff_eq_mul]
        exact ⟨hc m m.2.2 z z.1.2.2 fun h => z.2 (Subtype.ext h), fun h => hZc m h z z.1.2.2⟩)
    have h2 : R.U.relIndex (L ⊓ stabilizer Γ R.o) ∣ h := by
      have : (R.U.subgroupOf (stabilizer Γ R.o)).Normal :=
        ⟨fun u hu b => Subgroup.mem_subgroupOf.2
          (R.conj_mem b b.2 u (Subgroup.mem_subgroupOf.1 hu))⟩
      have h3 := Subgroup.relIndex_dvd_index_of_normal (R.U.subgroupOf (stabilizer Γ R.o))
        ((L ⊓ stabilizer Γ R.o).subgroupOf (stabilizer Γ R.o))
      rw [Subgroup.relIndex_subgroupOf inf_le_right] at h3
      exact h3.trans (dvd_of_eq R.relIndex_U)
    have h1 : R.U.relIndex (L ⊓ stabilizer Γ R.o) ∣ 2 ^ j - 1 := hD ▸ h1
    have h3 : 2 ^ (j + 1) - 1 = 2 * (2 ^ j - 1) + 1 := by rw [pow_succ]; omega
    have h2 := h2.trans (dvd_of_eq (hh.trans h3))
    exact Subgroup.relIndex_eq_one.1
      (Nat.dvd_one.1 ((Nat.dvd_add_right (h1.mul_left 2)).1 h2))
  have htr : ∀ y : Y, ∃ l ∈ L, l • R.o = y := fun y => by
    obtain ⟨⟨l, hl⟩, h⟩ : y ∈ orbit L R.o := hL ▸ Set.mem_univ y
    exact ⟨l, hl, h⟩
  -- an element of `L` that is not 1 has at most one fixed point
  have hfix : ∀ g ∈ L, ∀ y z : Y, g • y = y → g • z = z → y ≠ z → g = 1 := by
    intro g hg y z hy hz hyz
    obtain ⟨l, hl, rfl⟩ := htr y
    have h1 : l⁻¹ * g * l ∈ R.U := hLU ⟨L.mul_mem (L.mul_mem (L.inv_mem hl) hg) hl,
      mem_stabilizer_iff.2 (by rw [mul_smul, mul_smul, hy, inv_smul_smul])⟩
    have h2 := R.free _ h1 (l⁻¹ • z) (fun h => hyz (by rw [← h, smul_inv_smul]))
      (by rw [mul_smul, mul_smul, smul_inv_smul, hz])
    rw [mul_assoc, inv_mul_eq_one] at h2
    exact (mul_eq_right.1 h2.symm)
  have : IsPretransitive L Y := ⟨fun y z => by
    obtain ⟨l, hl, rfl⟩ := htr y
    obtain ⟨m, hm, rfl⟩ := htr z
    exact ⟨⟨m * l⁻¹, L.mul_mem hm (L.inv_mem hl)⟩, by
      change (m * l⁻¹) • l • R.o = m • R.o
      rw [mul_smul, inv_smul_smul]⟩⟩
  have : Nonempty Y := ⟨R.o⟩
  have hle := MulAction.card_fixedPointFree_le (G := L) (Y := Y) R.card_Y
    fun g y z hy hz hyz => Subtype.ext (hfix g g.2 y z hy hz hyz)
  -- the products
  have hnt : Nontrivial (L ⊓ Z : Subgroup Γ) := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨⟨t, htL, htZ⟩, ht1⟩ := exists_ne (1 : (L ⊓ Z : Subgroup Γ))
  have ht1 : t ≠ 1 := fun h => ht1 (Subtype.ext h)
  have hto : t • R.o = R.o := R.U_le (hZU htZ)
  choose l hlL hlo using htr
  have hconj : ∀ (y : Y) (z : D), (l y * z * (l y)⁻¹ : Γ) • y = y := fun y z => by
    have h1 : (z : Γ) • R.o = R.o := R.U_le (hZU z.1.2.2)
    have h2 : (l y)⁻¹ • y = R.o := by rw [inv_smul_eq_iff, hlo]
    rw [mul_smul, mul_smul, h2, h1, hlo]
  have hconj1 : ∀ (y : Y) (z : D), (l y * z * (l y)⁻¹ : Γ) ≠ 1 := fun y z h =>
    z.2 (Subtype.ext (conj_eq_one_iff.1 h))
  have hconjL : ∀ (y : Y) (z : D), (l y * z * (l y)⁻¹ : Γ) ∈ L := fun y z =>
    L.mul_mem (L.mul_mem (hlL y) z.1.2.1) (L.inv_mem (hlL y))
  let F : {y : Y // y ≠ R.o} × D → {g : L // ∀ y : Y, g • y ≠ y} := fun a =>
    ⟨⟨t * (l a.1 * a.2 * (l a.1)⁻¹), L.mul_mem htL (hconjL _ _)⟩, by
      rintro w hw
      obtain ⟨⟨y, hy⟩, z⟩ := a
      have hw : (t * (l y * z * (l y)⁻¹)) • w = w := hw
      have hs := hconj y z
      have hs1 := hconj1 y z
      have hsL := hconjL y z
      have hs2 : (l y * z * (l y)⁻¹ : Γ) * (l y * z * (l y)⁻¹) = 1 := by
        rw [show (l y * z * (l y)⁻¹ : Γ) * (l y * z * (l y)⁻¹) = l y * (z * z) * (l y)⁻¹ by group,
          hZ2 _ z.1.2.2]
        group
      generalize (l y * z * (l y)⁻¹ : Γ) = s at hw hs hs1 hsL hs2
      have ht2 := hZ2 t htZ
      have hsw : s • w = t • w := by
        have h1 := congrArg (t • ·) hw
        simp only [← mul_smul, ← mul_assoc, ht2, one_mul] at h1
        exact h1
      have hg1 : t * s ≠ 1 := fun h => by
        have h1 : s = t := by
          rw [← one_mul s, ← ht2, mul_assoc, h, mul_one]
        exact ht1 (hfix t htL y R.o (h1 ▸ hs) hto hy)
      have htw : t • w = w := by
        by_contra hne
        refine hg1 (hfix _ (L.mul_mem htL hsL) (t • w) w ?_ hw hne)
        rw [mul_smul, ← hsw, ← mul_smul s s, hs2, one_smul, hsw]
      have hwo : w = R.o := by
        by_contra hne
        exact ht1 (hfix t htL w R.o htw hto hne)
      subst hwo
      exact hs1 (hfix s hsL y R.o hs (hsw.trans hto) hy)⟩
  have hF : Function.Injective F := by
    rintro ⟨⟨y, hy⟩, z⟩ ⟨⟨y', hy'⟩, z'⟩ hyz
    have h1 : (l y * z * (l y)⁻¹ : Γ) = l y' * z' * (l y')⁻¹ :=
      mul_left_cancel (congrArg (fun g : {g : L // ∀ y : Y, g • y ≠ y} => ((g : L) : Γ)) hyz)
    obtain rfl : y = y' := by
      by_contra hne
      exact hconj1 y z (hfix _ (hconjL y z) y y' (hconj y z) (h1 ▸ hconj y' z') hne)
    have h2 : (z : Γ) = z' := mul_left_cancel (mul_right_cancel h1)
    exact Prod.ext rfl (Subtype.ext (Subtype.ext h2))
  have h1 := (Nat.card_le_card_of_injective F hF).trans hle
  have h2 : Nat.card {y : Y // y ≠ R.o} = p ^ a := by
    have h1 := Set.ncard_add_ncard_compl ({R.o} : Set Y)
    rw [Set.ncard_singleton, R.card_Y] at h1
    have h2 : Nat.card {y : Y // y ≠ R.o} = ({R.o}ᶜ : Set Y).ncard := rfl
    omega
  rw [Nat.card_prod, h2, hD] at h1
  have h3 := pow_pos (Fact.out : p.Prime).pos a
  have h4 : 2 ^ j - 1 ≤ 1 := Nat.le_of_mul_le_mul_left (by rwa [mul_one]) h3
  omega

omit R in
/-- Let `U` be a group of order `2 ^ (2 k)` with a subgroup `Z` of order `2 ^ k` that has the
squares, where two elements with the same square are in the same coset of `Z`. A subgroup of index 4
has at least half of `Z`: a subgroup of index 2 has at least `2 ^ (k - 1)` squares. -/
theorem card_inf_of_sq [Finite Γ] {U L Z : Subgroup Γ} {k : ℕ} (hk : 1 ≤ k)
    (hU : Nat.card U = 2 ^ (2 * k)) (hZ : Nat.card Z = 2 ^ k) (hsq : ∀ u ∈ U, u * u ∈ Z)
    (hsq' : ∀ u ∈ U, ∀ v ∈ U, u * u = v * v → u⁻¹ * v ∈ Z) (hL : L.relIndex U = 2 ^ 2)
    (hLZ : ¬ Z ≤ L) : Nat.card (L ⊓ Z : Subgroup Γ) = 2 ^ (k - 1) := by
  classical
  have := Fintype.ofFinite Γ
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h1 := Subgroup.relIndex_mul_card L U
  have h2 : Nat.card (L ⊓ U : Subgroup Γ) = 2 ^ (2 * j) := by
    rw [hL, hU, show 2 * (j + 1) = 2 + 2 * j by ring, pow_add] at h1
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h1
  obtain ⟨K, hK, hLK, hKU⟩ := Sylow.exists_subgroup_card_pow_prime_le_le Nat.prime_two
    (n := 2 * j + 1) (H := L ⊓ U) (L := U) (by rw [h2]; exact pow_dvd_pow 2 (by omega))
    (by rw [hU]; exact pow_dvd_pow 2 (by omega)) inf_le_right
  have h3 : ((L ⊓ U).subgroupOf K).index = 2 := by
    have h4 := Subgroup.relIndex_mul_card (L ⊓ U) K
    rw [inf_of_le_left hLK, h2, hK, pow_succ, mul_comm] at h4
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h4
  have h4 : ∀ u ∈ K, u * u ∈ L ⊓ Z := fun u hu =>
    ⟨(Subgroup.mem_subgroupOf.1 (Subgroup.mul_self_mem_of_index_two h3 ⟨u, hu⟩)).1,
      hsq u (hKU hu)⟩
  have h6 : ∀ H : Subgroup Γ, (Finset.univ.filter (· ∈ H)).card = Nat.card H := fun H => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h5 := Finset.card_le_mul_card_image_of_maps_to (s := Finset.univ.filter (· ∈ K))
    (t := Finset.univ.filter (· ∈ L ⊓ Z)) (f := fun u => u * u)
    (fun u hu => by simpa using h4 u (by simpa using hu)) (2 ^ (j + 1)) (by
      intro b _
      rcases Finset.eq_empty_or_nonempty
        ((Finset.univ.filter (· ∈ K)).filter fun u => u * u = b) with h0 | ⟨v, hv⟩
      · rw [h0]; exact Nat.zero_le _
      rw [← hZ, ← h6]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine Finset.card_le_card_of_injOn (fun u => v⁻¹ * u) (fun u hu => ?_)
        fun u _ w _ h => mul_left_cancel h
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hu ⊢
      exact hsq' v (hKU hv.1) u (hKU hu.1) (hv.2.trans hu.2.symm))
  rw [h6, h6, hK] at h5
  have h7 : 2 ^ j ≤ Nat.card (L ⊓ Z : Subgroup Γ) := by
    have h8 : 2 ^ (j + 1) * 2 ^ j ≤ 2 ^ (j + 1) * Nat.card (L ⊓ Z : Subgroup Γ) := by
      rw [← pow_add]
      exact (Nat.pow_le_pow_right two_pos (by omega)).trans h5
    exact Nat.le_of_mul_le_mul_left h8 (pow_pos two_pos _)
  have h8 : Nat.card (L ⊓ Z : Subgroup Γ) ∣ 2 ^ (j + 1) :=
    hZ ▸ Subgroup.card_dvd_of_le inf_le_right
  obtain ⟨i, hi, hi'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h8
  rw [hi'] at h7 ⊢
  have h9 := (Nat.pow_le_pow_iff_right one_lt_two).1 h7
  have h10 : i ≠ j + 1 := by
    rintro rfl
    exact hLZ (inf_eq_right.1 (Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hi', hZ])))
  rw [show i = j by omega]

end RankOne

/-- **A prime that divides the order once.** Let a 2-transitive group `G` of permutations of `X`
have a normal subgroup that is the image of a group of rank one, whose point stabilisers in `X` are the
stabilisers `B`. A prime `r` where the order of `p` is `2 a` does not divide the order of the
stabiliser of two points in `G`: an element of order `r` there would normalise the image of `U`,
fix all of it, and be 1. So if `r ^ 2` does not divide `p ^ a + 1`, it does not divide the order
of `G`. -/
theorem RankOne.not_sq_dvd_card {Γ Y X : Type*} [Group Γ] [Finite Γ] [MulAction Γ Y]
    [IsPretransitive Γ Y] {p a h : ℕ} [Fact p.Prime] (R : RankOne Γ Y p a h) (ha : a ≠ 0)
    [Finite X] [MulAction Γ X] [IsPretransitive Γ X] (G : Subgroup (Equiv.Perm X)) (φ : Γ →* G)
    (hφ : ∀ (g : Γ) (x : X), g • x = φ g • x) (hinj : Function.Injective φ) (hn : φ.range.Normal)
    (hG : IsMultiplyPretransitive G X 2) {x : X} (hx : stabilizer Γ x = stabilizer Γ R.o)
    {r : ℕ} (hr : r.Prime) (hrp : orderOf (p : ZMod r) = 2 * a) (hrn : ¬ r ^ 2 ∣ p ^ a + 1) :
    ¬ r ^ 2 ∣ Nat.card G := by
  classical
  have hp : p.Prime := Fact.out
  have : Fact r.Prime := ⟨hr⟩
  have hXc : Nat.card X = p ^ a + 1 := by
    rw [← index_stabilizer_of_transitive Γ x, hx, index_stabilizer_of_transitive, R.card_Y]
  have hpa := pow_pos hp.pos a
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨y, hyx⟩ := exists_ne x
  have hpr : (p : ZMod r) ≠ 0 := fun h0 => by
    have := pow_orderOf_eq_one (p : ZMod r)
    rw [hrp, h0, zero_pow (by omega)] at this
    exact zero_ne_one this
  -- the order of `G`
  have : IsPretransitive G X := isPretransitive_of_is_two_pretransitive
  let S : Subgroup G := stabilizer G x
  have h1 : orbit S y = {x}ᶜ := by
    ext z
    constructor
    · rintro ⟨g, rfl⟩ h
      have h0 : (g : G) • y = x := h
      refine hyx ?_
      rw [← inv_smul_smul (g : G) y, h0]
      exact S.inv_mem g.2
    · intro hz
      obtain ⟨g, hg1, hg2⟩ := (is_two_pretransitive_iff (G := G) (α := X)).1 hG hyx.symm
        (Ne.symm hz : x ≠ z)
      exact ⟨⟨g, hg1⟩, hg2⟩
  have h2 : Nat.card G = (p ^ a + 1) * (p ^ a * Nat.card (stabilizer S y)) := by
    rw [← Subgroup.card_mul_index S, index_stabilizer_of_transitive, hXc,
      ← Subgroup.card_mul_index (stabilizer S y), index_stabilizer, h1]
    have h3 := Set.ncard_add_ncard_compl ({x} : Set X)
    rw [Set.ncard_singleton, hXc] at h3
    rw [show ({x}ᶜ : Set X).ncard = p ^ a by omega]
    ring
  intro hdvd
  -- an element of order `r` that fixes `x` and `y`
  have h3 : r ∣ Nat.card (stabilizer S y) := by
    by_contra h3
    have h4 : Nat.Coprime (r ^ 2) (p ^ a * Nat.card (stabilizer S y)) := by
      refine Nat.Coprime.pow_left 2 (Nat.Coprime.mul_right (Nat.Coprime.pow_right a ?_)
        ((Nat.Prime.coprime_iff_not_dvd hr).2 h3))
      exact (Nat.Prime.coprime_iff_not_dvd hr).2 fun h => hpr ((ZMod.natCast_eq_zero_iff _ _).2 h)
    exact hrn (h4.dvd_of_dvd_mul_right (h2 ▸ hdvd))
  obtain ⟨⟨⟨g, hgx⟩, hgy⟩, hg⟩ := exists_prime_orderOf_dvd_card' r h3
  have hgx : g • x = x := hgx
  have hgy : g • y = y := hgy
  have hg : orderOf g = r := (Subgroup.orderOf_coe (⟨g, hgx⟩ : S)).trans
    ((Subgroup.orderOf_coe (⟨⟨g, hgx⟩, hgy⟩ : stabilizer S y)).trans hg)
  -- it normalises the image of `U`
  have hstab : ∀ b : Γ, φ b • x = x ↔ b ∈ stabilizer Γ R.o := fun b => by
    rw [← hφ, ← hx, mem_stabilizer_iff]
  have hconj : ∀ g' : G, g' • x = x → ∀ u ∈ R.U, ∃ v ∈ R.U, φ v = g' * φ u * g'⁻¹ := by
    intro g' hg' u hu
    obtain ⟨v, hv⟩ := hn.conj_mem (φ u) ⟨u, rfl⟩ g'
    refine ⟨v, ?_, hv⟩
    have hvB : v ∈ stabilizer Γ R.o := by
      rw [← hstab, hv, mul_smul, mul_smul, inv_smul_eq_iff.2 hg'.symm,
        (hstab u).2 (R.U_le hu), hg']
    have hvp : v ^ p ^ a = 1 := by
      refine hinj ?_
      rw [map_pow, hv, conj_pow, ← map_pow, ← R.card_U]
      have : u ^ Nat.card R.U = 1 :=
        congrArg Subtype.val (pow_card_eq_one' (x := (⟨u, hu⟩ : R.U)))
      rw [this, map_one, mul_one]; exact mul_inv_cancel _
    have hnorm : (R.U.subgroupOf (stabilizer Γ R.o)).Normal :=
      ⟨fun u hu b => Subgroup.mem_subgroupOf.2 (R.conj_mem b b.2 u (Subgroup.mem_subgroupOf.1 hu))⟩
    let q := QuotientGroup.mk' (R.U.subgroupOf (stabilizer Γ R.o))
    have h5 : orderOf (q ⟨v, hvB⟩) ∣ p ^ a := orderOf_dvd_of_pow_eq_one (by
      rw [← map_pow, show (⟨v, hvB⟩ : stabilizer Γ R.o) ^ p ^ a = 1 from Subtype.ext hvp, map_one])
    have h6 : orderOf (q ⟨v, hvB⟩) ∣ h := (orderOf_dvd_natCard _).trans (dvd_of_eq R.relIndex_U)
    have h7 : orderOf (q ⟨v, hvB⟩) = 1 := Nat.eq_one_of_dvd_coprimes
      (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).2 R.not_dvd)) h5 h6
    exact Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 (orderOf_eq_one_iff.1 h7))
  -- the action on the image of `U`
  let V : Subgroup G := R.U.map φ
  have hVc : Nat.card V = p ^ a := by
    rw [← R.card_U]
    exact (Nat.card_congr (R.U.equivMapOfInjective φ hinj).toEquiv).symm
  have hV : ∀ g' : G, g' • x = x → ∀ v ∈ V, g' * v * g'⁻¹ ∈ V := by
    rintro g' hg' _ ⟨u, hu, rfl⟩
    obtain ⟨v, hv, h⟩ := hconj g' hg' u hu
    exact ⟨v, hv, h⟩
  let C := Subgroup.zpowers g
  have hCx : ∀ c ∈ C, c • x = x := fun c hc =>
    (Subgroup.zpowers_le (H := stabilizer G x)).2 hgx hc
  let _ : MulAction C V :=
    { smul := fun c v => ⟨c * v * (c : G)⁻¹, hV c (hCx c c.2) v v.2⟩
      one_smul := fun v => Subtype.ext (by change (1 : G) * v * (1 : G)⁻¹ = v; group)
      mul_smul := fun c d v => Subtype.ext (by
        change (c * d : G) * v * (c * d : G)⁻¹ = c * (d * v * (d : G)⁻¹) * (c : G)⁻¹; group) }
  have hsm : ∀ (c : C) (v : V), c • v = v ↔ (c : G) * v = v * c := fun c v => by
    rw [← mul_inv_eq_iff_eq_mul]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hCr : IsPGroup r C := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hg, pow_one])
  have h5 := hCr.card_modEq_card_fixedPoints V
  let W : Subgroup V := (Subgroup.centralizer (C : Set G)).subgroupOf V
  have h6 : fixedPoints C V = W := by
    ext v
    rw [mem_fixedPoints, SetLike.mem_coe, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff]
    exact ⟨fun h c hc => (hsm ⟨c, hc⟩ v).1 (h ⟨c, hc⟩), fun h c => (hsm c v).2 (h c c.2)⟩
  obtain ⟨c, hca, hc⟩ := (Nat.dvd_prime_pow hp).1 (hVc ▸ Subgroup.card_subgroup_dvd_card W)
  have h7 : c = a := by
    rw [h6, hVc] at h5
    have h5 : p ^ a ≡ p ^ c [MOD r] := h5.trans (by rw [← hc]; rfl)
    have h8 : (p : ZMod r) ^ a = (p : ZMod r) ^ c := by
      have := (ZMod.natCast_eq_natCast_iff _ _ _).2 h5
      push_cast at this
      exact this
    have h9 : (p : ZMod r) ^ (a - c) = 1 := by
      refine mul_left_cancel₀ (pow_ne_zero c hpr) ?_
      rw [← pow_add, Nat.add_sub_cancel' hca, h8, mul_one]
    have h10 := orderOf_dvd_of_pow_eq_one h9
    rw [hrp] at h10
    by_contra hne
    have := Nat.le_of_dvd (by omega) h10
    omega
  have hW : W = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [hc, h7, hVc])
  -- `V` is transitive on the other points
  have hfree : ∀ u ∈ R.U, ∀ z : X, z ≠ x → φ u • z = z → u = 1 := by
    intro u hu z hz h
    obtain ⟨b, rfl⟩ := exists_smul_eq Γ x z
    refine R.free u hu (b • R.o) (fun h0 => hz ?_) ?_
    · have h0 : b ∈ stabilizer Γ R.o := h0
      rw [← hx] at h0
      exact h0
    · rw [← hφ] at h
      have h0 : b⁻¹ * u * b ∈ stabilizer Γ x := by
        rw [mem_stabilizer_iff, mul_smul, mul_smul, h, inv_smul_smul]
      rw [hx, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff] at h0
      exact h0
  have hsurj : ∀ z : X, z ≠ x → ∃ v ∈ V, v • y = z := by
    have hVx : ∀ v ∈ V, v • x = x := by
      rintro _ ⟨u, hu, rfl⟩
      exact (hstab u).2 (R.U_le hu)
    let F : V → ({x}ᶜ : Set X) := fun v => ⟨(v : G) • y, fun h => hyx (by
      have h0 : (v : G) • y = x := h
      rw [← inv_smul_smul (v : G) y, h0]
      exact hVx _ (V.inv_mem v.2))⟩
    have hF : Function.Injective F := by
      rintro ⟨_, u, hu, rfl⟩ ⟨_, w, hw, rfl⟩ h
      have h0 : φ u • y = φ w • y := congrArg Subtype.val h
      have h8 := hfree (w⁻¹ * u) (R.U.mul_mem (R.U.inv_mem hw) hu) y hyx (by
        rw [map_mul, map_inv, mul_smul, h0, inv_smul_smul])
      exact Subtype.ext (congrArg φ (inv_mul_eq_one.1 h8).symm)
    have hcard : Nat.card V = Nat.card ({x}ᶜ : Set X) := by
      have h3 := Set.ncard_add_ncard_compl ({x} : Set X)
      rw [Set.ncard_singleton, hXc] at h3
      rw [hVc, Nat.card_coe_set_eq]
      omega
    intro z hz
    obtain ⟨v, hv⟩ := ((Nat.bijective_iff_injective_and_card F).2 ⟨hF, hcard⟩).2 ⟨z, hz⟩
    exact ⟨v, v.2, congrArg Subtype.val hv⟩
  have hg1 : g = 1 := by
    refine Subtype.ext (Equiv.ext fun z => ?_)
    change g • z = z
    by_cases hz : z = x
    · rw [hz, hgx]
    obtain ⟨v, hv, rfl⟩ := hsurj z hz
    have h8 : (⟨v, hv⟩ : V) ∈ W := hW ▸ Subgroup.mem_top _
    have h9 := Subgroup.mem_centralizer_iff.1 (Subgroup.mem_subgroupOf.1 h8) g
      (Subgroup.mem_zpowers g)
    have h9 : g * v = v * g := h9
    rw [← mul_smul, h9, mul_smul, hgy]
  rw [hg1, orderOf_one] at hg
  exact hr.one_lt.ne hg

open OrbitCover OrbitCover.Squarefree in
/-- **The statement for a simple group of rank one.** Suppose that the divisions of
`RankOne.dvd_of_orbit` are impossible, that a subgroup transitive on `Y` with a subgroup of `U` of
index at most `p ^ E` is the whole group, and that there is a prime `r` where the order of `p` is
`2 a`. Then the statement holds for the group, for each `n` that `p ^ (E + 1)` does not divide. -/
theorem RankOne.simplePrimeOnce {Γ Y : Type*} [Group Γ] [Finite Γ] [IsSimpleGroup Γ]
    [MulAction Γ Y] [IsPretransitive Γ Y] {p a h : ℕ} [Fact p.Prime] (R : RankOne Γ Y p a h) {E : ℕ}
    (hE : E < a)
    (hN : ∀ e ≤ E, ∀ s, 0 < s → s < p ^ e → ¬ s * p ^ (a - e) + 1 ∣ h * (p ^ e - s))
    (htop : ∀ L : Subgroup Γ, orbit L R.o = Set.univ → ∀ e ≤ E, L.relIndex R.U = p ^ e → L = ⊤)
    (hr : ∃ r : ℕ, r.Prime ∧ orderOf (p : ZMod r) = 2 * a) {T : Type} [Group T] (e : Γ ≃* T)
    {n : ℕ} (hn : AlmostSquarefree n) (hpn : ¬ p ^ (E + 1) ∣ n) : SimplePrimeOnce T n := by
  have hp : p.Prime := Fact.out
  have := e.symm.toEquiv.nontrivial
  refine simplePrimeOnce_of_forall_normal e.toMonoidHom e.surjective ?_
  intro X _ _ _ _ G φ hφ _ hrange hG hX hor
  subst hX
  obtain ⟨x, hx | ⟨hx, i, hi, hxi⟩⟩ := R.exists_stabilizer hE hN hpn hor
  swap
  · exact .inl ⟨x, htop _ hx i hi hxi⟩
  right
  obtain ⟨r, hr, hra⟩ := hr
  have hXc : Nat.card X = p ^ a + 1 := by
    rw [← index_stabilizer_of_transitive Γ x, hx, index_stabilizer_of_transitive, R.card_Y]
  have hr2 : r ≠ 2 := by
    rintro rfl
    have h1 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h1 (p : ZMod 2) with h | h
    · have := pow_orderOf_eq_one (p : ZMod 2)
      rw [hra, h, zero_pow (by omega)] at this
      exact zero_ne_one this
    · rw [h, orderOf_one] at hra
      omega
  have : Fact r.Prime := ⟨hr⟩
  have hrn : r ∣ p ^ a + 1 := by
    have h1 : ((p : ZMod r) ^ a - 1) * ((p : ZMod r) ^ a + 1) = 0 := by
      have h2 := pow_orderOf_eq_one (p : ZMod r)
      rw [hra, mul_comm, pow_mul] at h2
      linear_combination h2
    rcases mul_eq_zero.1 h1 with h | h
    · have h2 := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one (sub_eq_zero.1 h))
      omega
    · refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
      push_cast
      exact h
  refine ⟨r, hr, hXc ▸ hrn, R.not_sq_dvd_card (by omega) G φ hφ ?_ hrange hG hx hr hra ?_⟩
  · rcases Subgroup.Normal.eq_bot_or_eq_top φ.ker with h | h
    · exact (MonoidHom.ker_eq_bot_iff φ).1 h
    · exfalso
      have h1 : stabilizer Γ x = ⊤ := top_le_iff.1 fun g _ => by
        have h2 : φ g = 1 := MonoidHom.mem_ker.1 (h ▸ Subgroup.mem_top g)
        rw [mem_stabilizer_iff, hφ, h2, one_smul]
      have h2 := index_stabilizer_of_transitive Γ x
      rw [h1, Subgroup.index_top, hXc] at h2
      have := pow_pos hp.pos a
      omega
  · rw [← hXc, pow_two]
    exact hn.2 r hr hr2
