module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Sylow

/-!
# The index of a normal subgroup, from two opposite subgroups

Let `S` be a normal subgroup with trivial centraliser of a finite group `G`, and `U` a subgroup of
`G`. An *opposite* of `U` is here a member of a family `O` of conjugates of `U`, which the
normaliser of `U` permutes, whose number of members is a power of `p`, and such that `U` and each
member of `O` generate a group that contains `S`.

Let `r ≠ p` be a prime such that an element of order `r` of `G` that normalises `U` commutes with
its elements. Then `r` does not divide the order of the normaliser of `U`
(`not_dvd_card_normalizer_of_opposite`). If `G` is the product of `S` and this normaliser, as when
`U` is a Sylow subgroup of `S` (Frattini), `r` does not divide the index of `S`
(`not_dvd_index_of_opposite`).

*Proof.* Such an element `y` permutes `O`, so it keeps some `V` in `O`, and it commutes with the
elements of `V`, a conjugate of `U`. So it commutes with `S`, and it is 1.

The condition on `r` holds if `U` has a series of subgroups that `y` keeps, each of index `p ^ i` in
the next, `r` not a divisor of any `p ^ j - 1`, `0 < j ≤ i`: one step is
`commute_of_card_eq_prime_pow_of_le`.

This is meant for the simple groups of Lie type in characteristic `p`, with `U` a Sylow
`p`-subgroup, or the unipotent radical of a parabolic subgroup, and `O` the opposite ones.
-/

@[expose] public section

variable {G : Type*} [Group G]

/-- An element whose order is a prime `r` or 1, that normalises a group `N` of order `p ^ f` and
commutes with a subgroup `M` of order `p ^ b`, commutes with `N` if `r` divides neither `p` nor any
`p ^ i - 1`, `0 < i ≤ f - b`. -/
theorem commute_of_card_eq_prime_pow_of_le {p f b r : ℕ} (hp : p.Prime)
    (hr : r.Prime) (hrp : ¬ r ∣ p) (h : ∀ i, 0 < i → i + b ≤ f → ¬ r ∣ p ^ i - 1) {y : G}
    (hy : y ^ r = 1) {N : Subgroup G} (hN : Nat.card N = p ^ f)
    (hyN : N.map (MulAut.conj y).toMonoidHom = N)
    {M : Subgroup G} (hMN : M ≤ N) (hM : Nat.card M = p ^ b) (hyM : ∀ x ∈ M, Commute y x) {x : G}
    (hx : x ∈ N) : Commute y x := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  have : Finite N := Nat.finite_of_card_ne_zero (by rw [hN]; exact (pow_pos hp.pos f).ne')
  have := Fintype.ofFinite N
  let F : N → N := fun x => ⟨y * x * y⁻¹, hyN.le ⟨x, x.2, rfl⟩⟩
  have hF : ∀ (m : ℕ) (x : N), (F^[m] x).1 = y ^ m * x * (y ^ m)⁻¹ := fun m => by
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [Function.iterate_succ', Function.comp_apply]
      change y * (F^[m] x).1 * y⁻¹ = _
      rw [ih, pow_succ']
      group
  have h1 := Equiv.Perm.card_fixedPoints_modEq (f := F) (p := r) (n := 1)
    (funext fun x => Subtype.ext (by rw [hF, pow_one, hy]; simp))
  let C : Subgroup N := (Subgroup.centralizer {y}).subgroupOf N
  have hC : ∀ x : N, x ∈ C ↔ F x = x := fun x => by
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff, Subtype.ext_iff]
    exact ⟨fun h => mul_inv_eq_iff_eq_mul.2 h.symm, fun h => (mul_inv_eq_iff_eq_mul.1 h).symm⟩
  have h2 : Fintype.card (Function.fixedPoints F) = Nat.card C := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => (hC x).symm)
  obtain ⟨j, hj, h3⟩ := (Nat.dvd_prime_pow hp).1 (C.card_subgroup_dvd_card.trans hN.dvd)
  rw [h2, h3, ← Nat.card_eq_fintype_card, hN] at h1
  have hbj : b ≤ j := by
    have h5 : M.subgroupOf N ≤ C := fun x hx => Subgroup.mem_subgroupOf.2
      (Subgroup.mem_centralizer_singleton_iff.2 (hyM x hx).eq.symm)
    have h6 := Subgroup.card_dvd_of_le h5
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hMN).toEquiv, hM, h3] at h6
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h6
  have h4 : j = f := by
    by_contra hjf
    have h5 := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_right hp.pos hj)).1 h1.symm
    have h6 : p ^ f - p ^ j = p ^ j * (p ^ (f - j) - 1) := by
      rw [Nat.mul_sub, ← pow_add, Nat.add_sub_cancel' hj, mul_one]
    rw [h6] at h5
    exact h (f - j) (by omega) (by omega) ((hr.dvd_mul.1 h5).resolve_left fun h7 =>
      hrp (hr.dvd_of_dvd_pow h7))
  have h5 : C = ⊤ := Subgroup.eq_top_of_card_eq C (by rw [h3, h4, hN])
  have h6 := (hC ⟨x, hx⟩).1 (by rw [h5]; trivial)
  exact mul_inv_eq_iff_eq_mul.1 (congrArg Subtype.val h6)

/-- An element whose order is a prime `r` or 1, and that normalises a group of order `p ^ f`,
commutes with it if `r` divides neither `p` nor any `p ^ i - 1`, `0 < i ≤ f`. -/
theorem commute_of_card_eq_prime_pow {p f r : ℕ} (hp : p.Prime) (hr : r.Prime) (hrp : ¬ r ∣ p)
    (h : ∀ i, 0 < i → i ≤ f → ¬ r ∣ p ^ i - 1) {y : G} (hy : y ^ r = 1) {N : Subgroup G}
    (hN : Nat.card N = p ^ f) (hyN : N.map (MulAut.conj y).toMonoidHom = N) {x : G}
    (hx : x ∈ N) : Commute y x :=
  commute_of_card_eq_prime_pow_of_le (b := 0) hp hr hrp h hy hN hyN bot_le
    (by rw [Subgroup.card_bot, pow_zero])
    (fun x hx => (Subgroup.mem_bot.1 hx) ▸ Commute.one_right y) hx

/-! ### Frattini's argument -/

theorem Subgroup.map_conj_eq_of_mem_normalizer {U : Subgroup G} {y : G}
    (hy : y ∈ Subgroup.normalizer (U : Set G)) : U.map (MulAut.conj y).toMonoidHom = U :=
  Subgroup.mem_normalizer_iff_map_conj_eq.1 hy

/-- If the conjugates of `U` in `G` are its conjugates by elements of `S`, then `G` is the product
of the normaliser of `U` and `S`. -/
theorem Subgroup.normalizer_sup_eq_top_of_map_conj {S U : Subgroup G}
    (h : ∀ y : G, ∃ s ∈ S,
      U.map (MulAut.conj y).toMonoidHom = U.map (MulAut.conj s).toMonoidHom) :
    Subgroup.normalizer (U : Set G) ⊔ S = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨s, hs, h1⟩ := h y
  have h2 : s⁻¹ * y ∈ Subgroup.normalizer (U : Set G) := by
    refine Subgroup.mem_normalizer_iff_map_conj_eq.2 ?_
    have h3 : ∀ a b : G, (U.map (MulAut.conj a).toMonoidHom).map (MulAut.conj b).toMonoidHom =
        U.map (MulAut.conj (b * a)).toMonoidHom := fun a b => by
      rw [Subgroup.map_map, map_mul]; rfl
    change U.map (MulAut.conj (s⁻¹ * y)).toMonoidHom = U
    rw [← h3, h1, h3, inv_mul_cancel, map_one]
    exact Subgroup.map_id _
  have h3 := mul_mem (Subgroup.mem_sup_right hs : s ∈ Subgroup.normalizer (U : Set G) ⊔ S)
    (Subgroup.mem_sup_left h2)
  rwa [mul_inv_cancel_left] at h3

/-- If `G` is the product of a normal subgroup `S` and the normaliser of `U`, the index of `S`
divides the order of the normaliser. -/
theorem Subgroup.index_dvd_card_normalizer [Finite G] {S U : Subgroup G} [S.Normal]
    (hG : Subgroup.normalizer (U : Set G) ⊔ S = ⊤) :
    S.index ∣ Nat.card (Subgroup.normalizer (U : Set G)) := by
  have h4 := Subgroup.relIndex_sup_right (H := Subgroup.normalizer (U : Set G)) (K := S)
  rw [hG, Subgroup.relIndex_top_right] at h4
  rw [h4]
  exact Subgroup.relIndex_dvd_card _ _

/-- A prime that divides the order of the normaliser of `U` is the order of an element of it. -/
theorem Subgroup.exists_mem_normalizer_pow_eq_one [Finite G] {U : Subgroup G} {r : ℕ}
    (hr : r.Prime) (h : r ∣ Nat.card (Subgroup.normalizer (U : Set G))) :
    ∃ y ∈ Subgroup.normalizer (U : Set G), y ^ r = 1 ∧ y ≠ 1 := by
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨⟨y, hyU⟩, hy⟩ := exists_prime_orderOf_dvd_card' r h
  rw [Subgroup.orderOf_mk] at hy
  exact ⟨y, hyU, hy ▸ pow_orderOf_eq_one y, fun h1 => hr.one_lt.ne (by rw [← hy, h1, orderOf_one])⟩

/-! ### Opposite subgroups -/

/-- **The normaliser of a subgroup with an opposite.** -/
theorem not_dvd_card_normalizer_of_opposite [Finite G] {S U : Subgroup G}
    (hS : Subgroup.centralizer (S : Set G) = ⊥) {p r a : ℕ} (hr : r.Prime) (hrp : ¬ r ∣ p)
    (hU : ∀ y : G, y ^ r = 1 → y ∈ Subgroup.normalizer (U : Set G) → ∀ x ∈ U, Commute y x)
    (O : Set (Subgroup G)) (hO : Nat.card O = p ^ a)
    (hOU : ∀ y ∈ Subgroup.normalizer (U : Set G), ∀ V ∈ O,
      V.map (MulAut.conj y).toMonoidHom ∈ O)
    (hOc : ∀ V ∈ O, ∃ s : G, V = U.map (MulAut.conj s).toMonoidHom)
    (hOS : ∀ V ∈ O, S ≤ U ⊔ V) :
    ¬ r ∣ Nat.card (Subgroup.normalizer (U : Set G)) := by
  classical
  intro h
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨y, hyU, hyr, hy1⟩ := Subgroup.exists_mem_normalizer_pow_eq_one hr h
  -- `y` keeps an element of `O`
  have : Finite O := Nat.finite_of_card_ne_zero (hO ▸ pow_ne_zero a fun h0 =>
    hrp (h0 ▸ dvd_zero r))
  have := Fintype.ofFinite O
  let F : O → O := fun V => ⟨V.1.map (MulAut.conj y).toMonoidHom, hOU y hyU V V.2⟩
  have hF : ∀ (m : ℕ) (V : O), (F^[m] V).1 = V.1.map (MulAut.conj (y ^ m)).toMonoidHom := by
    intro m
    induction m with
    | zero => intro V; rw [pow_zero, map_one]; exact (Subgroup.map_id _).symm
    | succ m ih =>
      intro V
      rw [Function.iterate_succ', Function.comp_apply]
      change (F^[m] V).1.map _ = _
      rw [ih, Subgroup.map_map, pow_succ', map_mul]
      rfl
  have h1 := Equiv.Perm.card_fixedPoints_modEq (f := F) (p := r) (n := 1)
    (funext fun V => Subtype.ext (by
      rw [hF, pow_one, hyr, map_one]; exact Subgroup.map_id _))
  obtain ⟨V, hV⟩ : (Function.fixedPoints F).Nonempty := by
    by_contra h2
    have h3 : IsEmpty (Function.fixedPoints F) :=
      Set.isEmpty_coe_sort.2 (Set.not_nonempty_iff_eq_empty.1 h2)
    rw [Fintype.card_eq_zero_iff.2 h3, Nat.modEq_zero_iff_dvd, ← Nat.card_eq_fintype_card,
      hO] at h1
    exact hrp (hr.dvd_of_dvd_pow h1)
  have hyV : V.1.map (MulAut.conj y).toMonoidHom = V.1 := congrArg Subtype.val hV
  obtain ⟨s, hs⟩ := hOc V V.2
  -- it commutes with the elements of `V`
  have h2 : ∀ x ∈ V.1, Commute y x := by
    intro x hx
    have h3 : s⁻¹ * y * s ∈ Subgroup.normalizer (U : Set G) := by
      have h4 : ∀ b, b ∈ U ↔ s * b * s⁻¹ ∈ V.1 := fun b => by
        rw [hs]
        exact ⟨fun hb => ⟨b, hb, rfl⟩, fun ⟨c, hc, h5⟩ => (MulAut.conj s).injective h5 ▸ hc⟩
      have h5 : ∀ b, b ∈ V.1 ↔ y * b * y⁻¹ ∈ V.1 := fun b => by
        conv_rhs => rw [← hyV]
        exact ⟨fun hb => ⟨b, hb, rfl⟩, fun ⟨c, hc, h5⟩ => (MulAut.conj y).injective h5 ▸ hc⟩
      refine Subgroup.mem_normalizer_iff.2 fun b => ?_
      rw [h4 b, h5]
      refine Iff.trans (Eq.to_iff ?_) (h4 _).symm
      congr 1
      group
    have h4 : (s⁻¹ * y * s) ^ r = 1 := by
      have := map_pow (MulAut.conj s⁻¹) y r
      rw [hyr, map_one, MulAut.conj_apply, inv_inv] at this
      exact this.symm
    obtain ⟨b, hb, rfl⟩ : x ∈ U.map (MulAut.conj s).toMonoidHom := hs ▸ hx
    have h5 := (hU _ h4 h3 b hb).map (MulAut.conj s)
    rwa [MulAut.conj_apply, show s * (s⁻¹ * y * s) * s⁻¹ = y by group] at h5
  -- so it is 1
  have h3 : U ⊔ V.1 ≤ Subgroup.centralizer {y} := sup_le
    (fun x hx => Subgroup.mem_centralizer_singleton_iff.2 (hU y hyr hyU x hx).eq.symm)
    (fun x hx => Subgroup.mem_centralizer_singleton_iff.2 (h2 x hx).eq.symm)
  exact hy1 ((Subgroup.eq_bot_iff_forall _).1 hS y (Subgroup.mem_centralizer_iff.2
    fun x hx => Subgroup.mem_centralizer_singleton_iff.1 (h3 (hOS V V.2 hx))))

/-- **The index of a normal subgroup that has two opposite subgroups.** -/
theorem not_dvd_index_of_opposite [Finite G] {S U : Subgroup G} [S.Normal]
    (hS : Subgroup.centralizer (S : Set G) = ⊥) {p r a : ℕ} (hr : r.Prime) (hrp : ¬ r ∣ p)
    (hG : Subgroup.normalizer (U : Set G) ⊔ S = ⊤)
    (hU : ∀ y : G, y ^ r = 1 → y ∈ Subgroup.normalizer (U : Set G) → ∀ x ∈ U, Commute y x)
    (O : Set (Subgroup G)) (hO : Nat.card O = p ^ a)
    (hOU : ∀ y ∈ Subgroup.normalizer (U : Set G), ∀ V ∈ O,
      V.map (MulAut.conj y).toMonoidHom ∈ O)
    (hOc : ∀ V ∈ O, ∃ s : G, V = U.map (MulAut.conj s).toMonoidHom)
    (hOS : ∀ V ∈ O, S ≤ U ⊔ V) : ¬ r ∣ S.index := fun h =>
  not_dvd_card_normalizer_of_opposite hS hr hrp hU O hO hOU hOc hOS
    (h.trans (Subgroup.index_dvd_card_normalizer hG))
