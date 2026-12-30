module

public import MusicConjectures.Chords.BCIOfSolvable

/-!
# Groups that are minimal for their full cycles

A group `G` of permutations of `N` points is *minimal* (`IsMinimal N G`) when no proper subgroup
controls its full cycles (`ControlsCycles`, `BCIOfSolvable.lean`): `MinimalSolvable N` says that
such a group is solvable, if it has a full cycle. This file has the part of the proof that uses
Sylow's theorem only, with no list of groups and no hypothesis. `G` is minimal, contains a full
cycle `c`, and keeps the partition in the orbits of `c ^ M`, `M k = N`: `M` blocks of `k` points.

* `IsMinimal.quotient`: the group that `G` induces on the blocks is minimal.
* `IsMinimal.le_orbKeep_of_not_sq_dvd`: let `r` be a prime divisor of `k`, such that `r ^ 2` does
  not divide the order of the group that the kernel (`partKer`, the elements that keep each block)
  induces on a block. Then `G` keeps a partition in blocks of `r` points.
* `IsMinimal.isSolvable_partKer`: if `k` is a prime, the kernel is solvable.

Each time, a subgroup of `G` is shown to control the full cycles: the group that keeps a partition,
or the normaliser of a subgroup of the kernel. It is then `G` (`IsMinimal.le_of_conj`).

These are Proposition 4.1, p. 598, and Lemma 4.3, pp. 598–599, of M. Muzychuk, *On the isomorphism
problem for cyclic combinatorial objects*, Discrete Math. 197/198 (1999), 589–606. Two differences.
In the second, only one factor `r` is allowed, where the paper has a power of `r`. In the third, the
subgroup of the kernel is the centraliser of `c ^ M`, and it is not needed that it is a Sylow
subgroup.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

/-- `G` is *minimal* for its full cycles, on `N` points: no proper subgroup controls them. -/
def IsMinimal {X : Type*} (N : ℕ) (G : Subgroup (Equiv.Perm X)) : Prop :=
  ∀ F, ControlsCycles N F G → F = G

/-- The elements of `G` that keep each orbit of `a`. -/
def partKer {X : Type*} (G : Subgroup (Equiv.Perm X)) (a : Equiv.Perm X) :
    Subgroup (Equiv.Perm X) where
  carrier := {g | g ∈ G ∧ ∀ x, a.SameCycle x (g x)}
  one_mem' := ⟨one_mem _, fun x => SameCycle.refl _ x⟩
  mul_mem' := fun {f g} hf hg => ⟨mul_mem hf.1 hg.1, fun x => (hg.2 x).trans (hf.2 (g x))⟩
  inv_mem' := fun {f} hf => ⟨inv_mem hf.1, fun x => by simpa using (hf.2 (f⁻¹ x)).symm⟩

section

variable {X : Type*} {N M : ℕ} {G : Subgroup (Equiv.Perm X)} {a b c e : Equiv.Perm X}

theorem partKer_keep {g : Equiv.Perm X} (hg : g ∈ partKer G a) (y x : X) :
    a.SameCycle y (g x) ↔ a.SameCycle y x :=
  ⟨fun h => h.trans (hg.2 x).symm, fun h => h.trans (hg.2 x)⟩

/-- The action of `partKer G a` on the orbit of `y`. -/
def partHom (G : Subgroup (Equiv.Perm X)) (a : Equiv.Perm X) (y : X) :
    partKer G a →* Equiv.Perm {x // a.SameCycle y x} :=
  restrictHom (partKer G a) fun _ hg => partKer_keep hg y

/-- `partKer G a` is normalised by the elements of `G` that keep the partition. -/
theorem conj_mem_partKer {g k : Equiv.Perm X} (hg : g ∈ G) (hga : g ∈ orbKeep a)
    (hk : k ∈ partKer G a) : g * k * g⁻¹ ∈ partKer G a :=
  ⟨conj_mem_of_mem hg hk.1, fun x => by
    have := (hga _ _).1 (hk.2 (g⁻¹ x))
    simpa using this⟩

theorem pow_mem_partKer (hc : c ∈ G) {j : ℕ} (hj : M ∣ j) : c ^ j ∈ partKer G (c ^ M) :=
  ⟨pow_mem hc j, fun x => by
    obtain ⟨t, rfl⟩ := hj
    exact ⟨t, by rw [zpow_natCast, pow_mul]⟩⟩

theorem partKer_congr (h : ∀ x y, a.SameCycle x y ↔ b.SameCycle x y) :
    partKer G a = partKer G b := by
  ext g
  exact and_congr_right fun _ => forall_congr' fun x => h x _

/-- A subgroup that contains a conjugate, in `G`, of each full cycle of a minimal group `G`
contains `G`. -/
theorem IsMinimal.le_of_conj (hG : IsMinimal N G) {F : Subgroup (Equiv.Perm X)}
    (hF : ∀ e ∈ G, IsFullCycle N e → ∃ g ∈ G, g * e * g⁻¹ ∈ F) : G ≤ F :=
  inf_eq_left.1 (hG (G ⊓ F) ⟨inf_le_left, fun e he h => by
    obtain ⟨g, hg, h1⟩ := hF e he h
    exact ⟨g, hg, conj_mem_of_mem hg he, h1⟩⟩)

/-! ### Elements that keep each orbit of `a` and commute with `a` -/

/-- Two permutations that keep each orbit of `a` and commute with `a` commute. -/
theorem commute_of_commute {f g : Equiv.Perm X} (hf : ∀ x, a.SameCycle x (f x))
    (hg : ∀ x, a.SameCycle x (g x)) (hfa : Commute f a) (hga : Commute g a) : Commute f g := by
  ext x
  obtain ⟨i, hi⟩ := hf x
  obtain ⟨j, hj⟩ := hg x
  have h1 := Equiv.congr_fun (hfa.zpow_right j).eq x
  have h2 := Equiv.congr_fun (hga.zpow_right i).eq x
  have h3 := Equiv.congr_fun ((Commute.refl a).zpow_zpow i j).eq x
  simp only [Equiv.Perm.mul_apply] at h1 h2 h3 ⊢
  rw [← hi, ← hj, h1, h2, ← hi, ← hj, h3]

/-- The part of the centraliser of `a` that keeps each orbit of `a` depends only on the orbits,
among permutations that commute. -/
theorem partKer_inf_centralizer_congr (h : ∀ x y, a.SameCycle x y ↔ b.SameCycle x y)
    (hab : Commute a b) :
    partKer G a ⊓ Subgroup.centralizer {a} = partKer G b ⊓ Subgroup.centralizer {b} := by
  have h1 : ∀ x, a.SameCycle x (b x) := fun x => (h _ _).2 ⟨1, by simp⟩
  have h2 : ∀ x, b.SameCycle x (a x) := fun x => (h _ _).1 ⟨1, by simp⟩
  rw [partKer_congr h]
  ext g
  simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
  refine and_congr_right fun hg => ⟨fun h3 => ?_, fun h3 => ?_⟩
  · exact commute_of_commute (fun x => (h _ _).2 (hg.2 x)) h1 h3 hab.symm
  · exact commute_of_commute hg.2 h2 h3 hab

variable [Finite X]

/-- On blocks of a prime number `p` of points, a `p`-group of permutations that keep each block, and
contains `a`, commutes with `a`. -/
theorem commute_of_isPGroup {p : ℕ} (hp : p.Prime)
    (hcard : ∀ y, Nat.card {x // a.SameCycle y x} = p)
    {Q : Subgroup (Equiv.Perm X)} (hQ : IsPGroup p Q) (hQa : Q ≤ partKer G a) (haQ : a ∈ Q)
    {g : Equiv.Perm X} (hg : g ∈ Q) : Commute g a := by
  have : Fact p.Prime := ⟨hp⟩
  ext y
  let φ := (partHom G a y).comp (Subgroup.inclusion hQa)
  obtain ⟨j, hj⟩ := IsPGroup.iff_card.1 (hQ.of_surjective _ φ.rangeRestrict_surjective)
  have hj1 : j < 2 := by
    by_contra h
    have h1 : p ^ 2 ∣ p.factorial := (pow_dvd_pow p (not_lt.1 h)).trans
      (hj ▸ (Subgroup.card_subgroup_dvd_card _).trans (by rw [Nat.card_perm, hcard]))
    have := hp.sq_dvd_factorial_iff.mp h1
    have := hp.pos
    omega
  have hcomm : ∀ s t : φ.range, s * t = t * s := by
    have : IsCyclic φ.range := by
      interval_cases j
      · have := (Nat.card_eq_one_iff_unique.1 (hj.trans (pow_zero p))).1
        infer_instance
      · exact isCyclic_of_prime_card (hj.trans (pow_one p))
    exact fun s t => mul_comm' s t
  have h1 := congrArg Subtype.val (hcomm (φ.rangeRestrict ⟨g, hg⟩) (φ.rangeRestrict ⟨a, haQ⟩))
  exact congrArg Subtype.val (Equiv.congr_fun h1 ⟨y, SameCycle.refl _ _⟩)

/-! ### The blocks -/

omit [Finite X] in
/-- `c ^ M` is a full cycle on each of its orbits, of `N / M` points. -/
theorem IsFullCycle.partHom (h : IsFullCycle N c) {k : ℕ} (hMk : M * k = N) (hM : M ≠ 0) (y : X)
    (hK : c ^ M ∈ partKer G (c ^ M)) :
    IsFullCycle k (Squarefree.partHom G (c ^ M) y ⟨_, hK⟩) := by
  refine ⟨fun x z => ?_, fun x t => ?_⟩
  · obtain ⟨t, ht⟩ := x.2.symm.trans z.2
    exact ⟨t, by rw [← map_zpow]; exact Subtype.ext ht⟩
  · rw [← map_pow, Subtype.ext_iff]
    exact free_pow h.free hMk hM x.1 t

/-- The orbits of `c ^ M` have `N / M` points. -/
theorem IsFullCycle.natCard_sameCycle (h : IsFullCycle N c) {k : ℕ} (hMk : M * k = N) (hM : M ≠ 0)
    (y : X) : Nat.card {x // (c ^ M).SameCycle y x} = k :=
  have : Nonempty {x // (c ^ M).SameCycle y x} := ⟨⟨y, SameCycle.refl _ y⟩⟩
  (h.partHom hMk hM y (pow_mem_partKer (G := ⊤) trivial dvd_rfl)).card_eq

/-- **The group that a minimal group induces on the blocks is minimal.** -/
theorem IsMinimal.quotient (hG : IsMinimal N G) (h : IsFullCycle N c) (hM : M ∣ N)
    (hGM : G ≤ orbKeep (c ^ M)) :
    IsMinimal M ((G.subgroupOf (orbKeep (c ^ M))).map (orbMap (c ^ M))) := by
  intro F hF
  refine le_antisymm hF.1 ?_
  have h1 : G ≤ (F.comap (orbMap (c ^ M))).map (orbKeep (c ^ M)).subtype := by
    refine hG.le_of_conj fun e he h' => ?_
    obtain ⟨_, ⟨g, hg, rfl⟩, h2⟩ := hF.2 (orbMap (c ^ M) ⟨e, hGM he⟩)
      (Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 he))
      (h'.quotient hM (h.sameCycle_pow_iff h' hM (hGM he)) (hGM he))
    exact ⟨g.1, hg, g * ⟨e, hGM he⟩ * g⁻¹, by simpa using h2, rfl⟩
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨g', hg', h2⟩ := h1 hg
  obtain rfl : g' = g := Subtype.ext h2
  exact hg'

/-- **Smaller blocks.** Let a minimal group `G` keep the partition in the orbits of `c ^ M`, with
`M k = N`, and let `r` be a prime divisor of `k`. If `r ^ 2` does not divide the order of the group
that the elements keeping each block induce on a block, `G` keeps the partition in the orbits, of
`r` points, of `c ^ (N / r)`. -/
theorem IsMinimal.le_orbKeep_of_not_sq_dvd (hG : IsMinimal N G) (hc : c ∈ G) (h : IsFullCycle N c)
    {k r : ℕ} (hMk : M * k = N) (hN : N ≠ 0) (hGM : G ≤ orbKeep (c ^ M)) (hr : r.Prime)
    (hrk : r ∣ k) (hsq : ∀ y, ¬ r ^ 2 ∣ Nat.card (partHom G (c ^ M) y).range) :
    G ≤ orbKeep (c ^ (N / r)) := by
  have : Fact r.Prime := ⟨hr⟩
  have hrN : r ∣ N := hrk.trans ⟨M, by rw [← hMk, mul_comm]⟩
  have hMr : M ∣ N / r := ⟨k / r, by rw [← hMk, Nat.mul_div_assoc _ hrk]⟩
  refine hG.le_of_conj fun e he h' => ?_
  have heK : e ^ (N / r) ∈ partKer G (c ^ M) := by
    rw [partKer_congr (h.sameCycle_pow_iff h' ⟨k, hMk.symm⟩ (hGM he))]
    exact pow_mem_partKer he hMr
  obtain ⟨Q, hQ, hcQ, g, hg, heQ⟩ :=
    exists_isPGroup_conj_mem (pow_mem_partKer hc hMr) heK (h.pow_div_pow_eq_one hrN)
      (h'.pow_div_pow_eq_one hrN)
  have hQ' : IsPGroup r (Q ⊓ partKer G (c ^ M) : Subgroup _) := hQ.to_le inf_le_left
  -- the orbits of `Q ⊓ partKer G (c ^ M)` have fewer than `r ^ 2` points
  have horb : ∀ y : X,
      Nat.card (MulAction.orbit (Q ⊓ partKer G (c ^ M) : Subgroup _) y) < r ^ 2 := by
    intro y
    obtain ⟨j, hj⟩ := hQ'.card_orbit y
    rw [hj]
    refine Nat.pow_lt_pow_right hr.one_lt (not_le.1 fun h2 => hsq y ((pow_dvd_pow r h2).trans ?_))
    let φ := (partHom G (c ^ M) y).comp
      (Subgroup.inclusion (inf_le_right : Q ⊓ partKer G (c ^ M) ≤ _))
    have h3 : Nat.card (MulAction.orbit (Q ⊓ partKer G (c ^ M) : Subgroup _) y) =
        Nat.card (MulAction.orbit φ.range (⟨y, SameCycle.refl _ y⟩ :
           {x // (c ^ M).SameCycle y x})) :=
      Nat.card_congr
        { toFun := fun x => ⟨⟨x.1, by
            obtain ⟨_, ⟨q, rfl⟩⟩ := x
            exact q.2.2.2 y⟩, by
            obtain ⟨_, ⟨q, rfl⟩⟩ := x
            exact ⟨⟨φ q, q, rfl⟩, rfl⟩⟩
          invFun := fun x => ⟨x.1.1, by
            obtain ⟨_, ⟨⟨_, q, rfl⟩, rfl⟩⟩ := x
            exact ⟨q, rfl⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [← hj, h3]
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer _ _)]
    exact (Subgroup.index_dvd_card _).trans (Subgroup.card_dvd_of_le (by
      rintro _ ⟨q, rfl⟩
      exact ⟨_, rfl⟩))
  refine ⟨g, hg.1, ?_⟩
  have hs : ∀ x y, (c ^ (N / r)).SameCycle x y ↔ ((g * e * g⁻¹) ^ (N / r)).SameCycle x y :=
    fun x y => by
      rw [sameCycle_iff_mem_orbit horb hQ' ⟨hcQ, pow_mem_partKer hc hMr⟩ 
          (h.pow_div_apply_ne hN hrN),
        sameCycle_iff_mem_orbit horb hQ' (by
          rw [conj_pow]; exact ⟨heQ, conj_mem_of_mem hg heK⟩) 
          ((h'.conj_by g).pow_div_apply_ne hN hrN)]
  rw [orbKeep_congr hs]
  exact mem_orbKeep_pow _ _

/-- **Blocks of a prime number of points.** Let a minimal group `G` keep the partition in the orbits
of `c ^ M`, with `M p = N` and `p` a prime. The elements of `G` that keep each block form a solvable
group. -/
theorem IsMinimal.isSolvable_partKer (hG : IsMinimal N G) (hc : c ∈ G) (h : IsFullCycle N c)
    {p : ℕ} (hMp : M * p = N) (hM : M ≠ 0) (hGM : G ≤ orbKeep (c ^ M)) (hp : p.Prime) :
    Group.IsSolvable (partKer G (c ^ M)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hMN : M ∣ N := ⟨p, hMp.symm⟩
  set a := c ^ M with ha
  have haK : a ∈ partKer G a := pow_mem_partKer hc dvd_rfl
  have hcard : ∀ y, Nat.card {x // a.SameCycle y x} = p := h.natCard_sameCycle hMp hM
  -- `G` normalises the centraliser of `a` in the kernel
  have hnorm : G ≤ Subgroup.normalizer
      (partKer G a ⊓ Subgroup.centralizer {a} : Subgroup (Equiv.Perm X)) := by
    refine hG.le_of_conj fun e he h' => ?_
    have hs := h.sameCycle_pow_iff h' hMN (hGM he)
    have heK : e ^ M ∈ partKer G a := by
      rw [partKer_congr hs]; exact pow_mem_partKer he dvd_rfl
    have hone : ∀ {d : Equiv.Perm X}, IsFullCycle N d → (d ^ M) ^ p ^ 1 = 1 := fun hd => by
      rw [pow_one, ← pow_mul, hMp, hd.pow_eq_one]
    obtain ⟨Q, hQ, hcQ, g, hg, heQ⟩ := exists_isPGroup_conj_mem haK heK (hone h) (hone h')
    refine ⟨g, hg.1, ?_⟩
    have hb : (g * e * g⁻¹) ^ M ∈ partKer G a := by
      rw [conj_pow]; exact conj_mem_of_mem hg heK
    have hab : Commute a ((g * e * g⁻¹) ^ M) :=
      (commute_of_isPGroup (G := G) hp hcard (hQ.to_le inf_le_left) inf_le_right ⟨hcQ, haK⟩
        ⟨by rw [conj_pow]; exact heQ, hb⟩).symm
    have he' := conj_mem_of_mem hg.1 he
    have hs' := h.sameCycle_pow_iff (h'.conj_by g) hMN (hGM he')
    rw [partKer_inf_centralizer_congr hs' hab]
    -- `g * e * g⁻¹` commutes with its power
    generalize g * e * g⁻¹ = f at he'
    refine Subgroup.mem_normalizer_fintype fun k hk =>
      ⟨conj_mem_partKer he' (mem_orbKeep_pow f M) hk.1, ?_⟩
    have h1 := Subgroup.mem_centralizer_singleton_iff.1 hk.2
    refine Subgroup.mem_centralizer_singleton_iff.2 ?_
    have h2 : Commute f (f ^ M) := (Commute.refl f).pow_right M
    exact ((h2.mul_left h1).mul_left h2.inv_left)
  -- so the commutators of the kernel commute with `a`
  have hcomm : ∀ s t : partKer G a, Commute (s * t * s⁻¹ * t⁻¹) ⟨a, haK⟩ := by
    have hpow : ∀ (s : partKer G a) y, partHom G a y s * partHom G a y ⟨a, haK⟩ *
        (partHom G a y s)⁻¹ ∈ Subgroup.zpowers (partHom G a y ⟨a, haK⟩) := by
      intro s y
      have h1 := ((Subgroup.mem_normalizer_iff.1 (hnorm s.2.1) a).1
        ⟨haK, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩)
      have h2 : Commute (s.1 * a * s.1⁻¹) a := Subgroup.mem_centralizer_singleton_iff.1 h1.2
      obtain ⟨i, hi⟩ := h1.1.2 y
      refine ⟨i, ?_⟩
      ext x
      obtain ⟨j, hj⟩ := x.2
      simp only [← map_zpow, ← map_inv, ← map_mul]
      change (a ^ i) x.1 = (s.1 * a * s.1⁻¹) x.1
      rw [← hj]
      have h3 : (s.1 * a * s.1⁻¹) ((a ^ j) y) = (a ^ j) ((s.1 * a * s.1⁻¹) y) :=
        Equiv.congr_fun (h2.zpow_right j).eq y
      have h4 : (a ^ i) ((a ^ j) y) = (a ^ j) ((a ^ i) y) :=
        Equiv.congr_fun ((Commute.refl a).zpow_zpow i j).eq y
      rw [h4, hi, h3]
    intro s t
    refine Subtype.ext (Equiv.ext fun y => ?_)
    have h1 := (commute_commutator (hpow s y) (hpow t y)).eq
    simp only [← map_inv, ← map_mul] at h1
    exact congrArg Subtype.val (Equiv.congr_fun h1 ⟨y, SameCycle.refl _ y⟩)
  have hle : commutator (partKer G a) ≤ Subgroup.centralizer {⟨a, haK⟩} := by
    rw [commutator_def, Subgroup.commutator_le]
    exact fun s _ t _ => Subgroup.mem_centralizer_singleton_iff.2 (hcomm s t)
  have hsol : Group.IsSolvable (commutator (partKer G a)) :=
    Group.isSolvable_of_comm fun s t => Subtype.ext (Subtype.ext (commute_of_commute s.1.2.2 t.1.2.2
      (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.1 (hle s.2)))
      (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.1 (hle t.2)))).eq)
  exact Group.isSolvable_of_ker_le_range (commutator (partKer G a)).subtype Group.Abelianization.of
    (by rw [Group.Abelianization.ker_of, Subgroup.range_subtype])

end

end OrbitCover.Squarefree
