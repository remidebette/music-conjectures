module

public import MusicConjectures.Chords.BCIEqualOrbits
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# A group in which one prime fixes no Sylow subgroup

Let `S` be a normal subgroup with trivial centraliser of a 2-transitive group `G` of permutations of
`n` points, and `r` a prime that divides the order of `S` once only. If no automorphism of `S` of
order `r` preserves a Sylow subgroup `Q` of `S`, then `r` divides the order of `G` once only
(`Subgroup.not_sq_dvd_card_of_sylow`): by the Frattini argument `G = S N(Q)`.

If `r` does not divide `n`, the action is excluded by the order of `S`. This is done for the order
`2 ^ a * 3 ^ 3 * 5 ^ 2 * 13` and `r = 13` (`simplePrimeOnce_of_card_of_sylow`), for the Tits group.
-/

@[expose] public section

/-- Let `S` be a normal subgroup of `G` with trivial centraliser, and `Q` a Sylow subgroup of `S`.
If `r ^ 2` does not divide the order of `S`, and no automorphism of `S` of order `r` preserves `Q`,
then `r ^ 2` does not divide the order of `G`. -/
theorem Subgroup.not_sq_dvd_card_of_sylow {G : Type*} [Group G] [Finite G] {S : Subgroup G}
    [S.Normal] (hS : Subgroup.centralizer (S : Set G) = ⊥) {p r : ℕ} [Fact p.Prime] [Fact r.Prime]
    (hr : ¬ r ^ 2 ∣ Nat.card S) (Q : Sylow p S)
    (h : ∀ φ : MulAut S, φ ^ r = 1 → (∀ x ∈ Q, φ x ∈ Q) → φ = 1) : ¬ r ^ 2 ∣ Nat.card G := by
  intro hG
  have hrp : r.Prime := Fact.out
  set N : Subgroup G := Subgroup.normalizer ((Q : Subgroup S).map S.subtype : Set G) with hN
  have h1 : N ⊔ S = ⊤ := Q.normalizer_sup_eq_top
  have h2 : Nat.card G ∣ Nat.card N * Nat.card S := by
    have h3 : S.relIndex N = S.index := by
      rw [← Subgroup.relIndex_sup_right, h1, Subgroup.relIndex_top_right]
    rw [← S.card_mul_index, mul_comm, ← h3]
    exact mul_dvd_mul_right (Subgroup.relIndex_dvd_card _ _) _
  have h3 : r ∣ Nat.card N := by
    by_contra h4
    exact hr ((((Nat.Prime.coprime_iff_not_dvd hrp).2 h4).pow_left 2).dvd_of_dvd_mul_left
      (hG.trans h2))
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' r h3
  have h4 : (MulAut.conjNormal (g : G) : MulAut S) = 1 := by
    refine h _ ?_ fun x hx => ?_
    · have h5 : (g : G) ^ r = 1 := congrArg Subtype.val (hg ▸ pow_orderOf_eq_one g : g ^ r = 1)
      rw [← map_pow, h5, map_one]
    · obtain ⟨y, hy, hyx⟩ := (Subgroup.mem_normalizer_iff.1 g.2 x).1 ⟨x, hx, rfl⟩
      have : MulAut.conjNormal (g : G) x = y :=
        Subtype.ext ((MulAut.conjNormal_apply _ _).trans hyx.symm)
      exact this ▸ hy
  have h5 : (g : G) = 1 := by
    rw [← Subgroup.mem_bot, ← hS, Subgroup.mem_centralizer_iff]
    intro s hs
    have h6 := congrArg Subtype.val (DFunLike.congr_fun h4 ⟨s, hs⟩)
    rw [MulAut.conjNormal_apply] at h6
    exact (mul_inv_eq_iff_eq_mul.1 h6).symm
  have h6 : g = 1 := Subtype.ext h5
  rw [h6, orderOf_one] at hg
  exact hrp.one_lt.ne hg

namespace OrbitCover.Squarefree

/-- A group of order `2 ^ a * 3 ^ 3 * 5 ^ 2 * 13` does not act faithfully and transitively on `n`
points, `n` almost squarefree and not divisible by 13, so that the orbits of a stabiliser on the
other points have the same number of points. -/
theorem false_of_card_of_equalOrbits {T : Type*} [Group T] {a : ℕ}
    (hT : Nat.card T = 2 ^ a * 8775) {X : Type*} [Finite X] [Nonempty X] [MulAction T X]
    [MulAction.IsPretransitive T X] (hinj : Function.Injective (MulAction.toPermHom T X))
    (hn : AlmostSquarefree (Nat.card X)) (h13 : ¬ 13 ∣ Nat.card X)
    (hor : ∀ x y z : X, y ≠ x → z ≠ x →
      Nat.card (MulAction.orbit (MulAction.stabilizer T x) y) =
        Nat.card (MulAction.orbit (MulAction.stabilizer T x) z)) : False := by
  classical
  have := Fintype.ofFinite X
  have : Finite T := Nat.finite_of_card_ne_zero (by rw [hT]; positivity)
  obtain ⟨x⟩ := ‹Nonempty X›
  have hx : Nat.card X * Nat.card (MulAction.stabilizer T x) = Nat.card T := by
    rw [← MulAction.index_stabilizer_of_transitive T x, mul_comm]
    exact Subgroup.card_mul_index _
  -- the number of points
  have h1 : 13 ≤ Nat.card X := by
    have h2 : Nat.card T ∣ (Nat.card X).factorial := by
      rw [← Nat.card_perm]
      exact Subgroup.card_dvd_of_injective _ hinj
    exact (Nat.Prime.dvd_factorial (by norm_num)).1
      (((hT ▸ Dvd.dvd.mul_left (by norm_num) _ : 13 ∣ Nat.card T)).trans h2)
  have h60 : Nat.card X ∣ 60 := by
    have h2 : Nat.card X ∣ 2 ^ a * 8775 := hT ▸ ⟨_, hx.symm⟩
    refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun r k hrp hrk => ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have hrn : r ∣ Nat.card X := (dvd_pow_self r hk.ne').trans hrk
    by_cases hr2 : r = 2
    · subst hr2
      have : k < 3 := not_le.1 fun h3 => hn.1 ((pow_dvd_pow 2 h3).trans hrk)
      exact (pow_dvd_pow 2 (by omega : k ≤ 2)).trans (by norm_num)
    · have : k < 2 := not_le.1 fun h3 => hn.2 r hrp hr2
        ((by simpa [sq] using pow_dvd_pow r h3 : r * r ∣ r ^ k).trans hrk)
      obtain rfl : k = 1 := by omega
      rw [pow_one]
      have h3 : r ∣ 3 ^ 3 * 5 ^ 2 * 13 := (hrp.dvd_mul.1 (hrn.trans h2)).resolve_left fun h =>
        hr2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).1 (hrp.dvd_of_dvd_pow h))
      rcases hrp.dvd_mul.1 h3 with h3 | h3
      · rcases hrp.dvd_mul.1 h3 with h3 | h3
        · exact (hrp.dvd_of_dvd_pow h3).trans (by norm_num)
        · exact (hrp.dvd_of_dvd_pow h3).trans (by norm_num)
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hrp (by norm_num)).1 h3 ▸ hrn) h13
  have hlist : Nat.card X = 15 ∨ Nat.card X = 20 ∨ Nat.card X = 30 ∨ Nat.card X = 60 := by
    have h2 := Nat.le_of_dvd (by norm_num) h60
    generalize Nat.card X = n at *
    clear hT hx hn hor
    interval_cases n <;> revert h60 <;> decide
  -- the orbits of the stabiliser have at most two points
  have hd : ∀ y, y ≠ x → Nat.card (MulAction.orbit (MulAction.stabilizer T x) y) ∣ 2 := by
    intro y hy
    have h2 := MulAction.card_orbit_stabilizer_dvd (G := T) (x := x) (y := y)
      fun z hz => hor x y z hy hz
    have h3 : Nat.card (MulAction.orbit (MulAction.stabilizer T x) y) ∣ 2 ^ a * 8775 := by
      refine Dvd.dvd.trans ?_ (hT ▸ (MulAction.stabilizer T x).card_subgroup_dvd_card)
      rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer]
      exact Subgroup.index_dvd_card _
    generalize Nat.card (MulAction.orbit (MulAction.stabilizer T x) y) = d at h2 h3
    have h4 : Nat.Coprime 7 (2 ^ a * 8775) := (Nat.Coprime.pow_right a (by norm_num)).mul_right
      (by norm_num)
    have h5 : ∀ s : ℕ, s.Prime → s ≠ 2 → ¬ s ∣ 8775 → d ∣ s → d ∣ 2 := by
      intro s hs hs2 hs' hds
      have h6 : Nat.Coprime s (2 ^ a * 8775) :=
        (Nat.Coprime.pow_right a ((Nat.coprime_primes hs Nat.prime_two).2 hs2)).mul_right
          ((Nat.Prime.coprime_iff_not_dvd hs).2 hs')
      exact (Nat.dvd_one.1 (h6 ▸ Nat.dvd_gcd hds h3 : d ∣ 1)) ▸ one_dvd 2
    rcases hlist with h | h | h | h <;> rw [h] at h2
    · exact (h4.symm.coprime_dvd_left h3).dvd_of_dvd_mul_left (h2 : d ∣ 7 * 2)
    · exact h5 19 (by norm_num) (by norm_num) (by norm_num) h2
    · exact h5 29 (by norm_num) (by norm_num) (by norm_num) h2
    · exact h5 59 (by norm_num) (by norm_num) (by norm_num) h2
  -- so the stabiliser is a 2-group
  have hsq : ∀ g : MulAction.stabilizer T x, g ^ 2 = 1 := by
    intro g
    refine Subtype.ext (hinj (Equiv.ext fun y => ?_))
    change ((g ^ 2 : MulAction.stabilizer T x) : T) • y = (1 : T) • y
    rw [one_smul]
    by_cases hy : y = x
    · rw [hy]; exact (g ^ 2).2
    by_cases h2 : g • y = y
    · change g ^ 2 • y = y
      rw [sq, mul_smul, h2, h2]
    change g ^ 2 • y = y
    rw [sq, mul_smul]
    by_contra h3
    have h4 : ({y, g • y, g • g • y} : Finset X).card = 3 :=
      Finset.card_eq_three.2 ⟨_, _, _, Ne.symm h2, Ne.symm h3,
        fun h5 => h2 (smul_left_cancel g h5.symm), rfl⟩
    have h5 : ({y, g • y, g • g • y} : Finset X).card ≤
        Nat.card (MulAction.orbit (MulAction.stabilizer T x) y) := by
      rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun z hz => ?_) (Set.toFinite _)
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact MulAction.mem_orbit_self _
      · exact MulAction.mem_orbit _ _
      · exact ⟨g * g, mul_smul g g y⟩
    have := Nat.le_of_dvd (by norm_num) (hd y hy)
    omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := IsPGroup.exists_card_eq (p := 2) (G := MulAction.stabilizer T x)
    fun g => ⟨1, by rw [pow_one]; exact hsq g⟩
  have h27 : 3 ^ 3 ∣ Nat.card X := by
    refine (Nat.Coprime.pow 3 k (by norm_num : Nat.Coprime 3 2)).dvd_of_dvd_mul_right ?_
    rw [← hk, hx, hT]
    exact Dvd.dvd.mul_left (by norm_num) _
  rcases hlist with h | h | h | h <;> rw [h] at h27 <;> revert h27 <;> decide

/-- **The statement for a group of order `2 ^ a * 3 ^ 3 * 5 ^ 2 * 13`** in which no
automorphism of order 13 preserves a Sylow 2-subgroup. -/
theorem simplePrimeOnce_of_card_of_sylow {T : Type} [Group T] {a : ℕ}
    (hT : Nat.card T = 2 ^ a * 8775) (Q : Sylow 2 T)
    (hQ : ∀ φ : MulAut T, φ ^ 13 = 1 → (∀ x ∈ Q, φ x ∈ Q) → φ = 1) {n : ℕ}
    (hn : AlmostSquarefree n) : SimplePrimeOnce T n := by
  by_cases h13 : 13 ∣ n
  swap
  · have : Finite T := Nat.finite_of_card_ne_zero (by rw [hT]; positivity)
    have : Nontrivial T := Finite.one_lt_card_iff_nontrivial.1 (by
      rw [hT]; exact lt_of_lt_of_le (by norm_num) (Nat.le_mul_of_pos_left _ (by positivity)))
    refine simplePrimeOnce_of_forall_normal (MonoidHom.id T) Function.surjective_id ?_
    intro X _ _ _ _ G φ hφ hker _ _ hX hor
    subst hX
    refine (false_of_card_of_equalOrbits hT ?_ hn h13 hor).elim
    refine (injective_iff_map_eq_one _).2 fun g hg => ?_
    have h1 : g ∈ φ.ker := Subtype.ext (Equiv.ext fun x =>
      (hφ g x).symm.trans (congrArg (fun f : Equiv.Perm X => f x) hg))
    rwa [hker] at h1
  intro X _ _ G S h2 hc hS hcent ⟨e⟩
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have : Finite T := Nat.finite_of_card_ne_zero (by rw [hT]; positivity)
  have : Finite S := Finite.of_equiv T e.symm.toEquiv
  refine .inr ⟨13, by norm_num, h13, ?_⟩
  refine Subgroup.not_sq_dvd_card_of_sylow hcent ?_
    (Q.mapSurjective (f := e.symm.toMonoidHom) e.symm.surjective) fun φ hφ hφQ => ?_
  · rw [Nat.card_congr e.toEquiv, hT]
    intro h
    have h1 : Nat.Coprime (13 ^ 2) (2 ^ a) := Nat.Coprime.pow 2 a (by norm_num)
    have := h1.dvd_of_dvd_mul_left h
    revert this
    decide
  · have h1 : MulAut.congr e φ = 1 := by
      refine hQ _ (by rw [← map_pow, hφ, map_one]) fun x hx => ?_
      obtain ⟨y, hy, hyx⟩ := hφQ (e.symm x) ⟨x, hx, rfl⟩
      have : MulAut.congr e φ x = y := by
        change e (φ (e.symm x)) = y
        rw [← hyx]
        exact e.apply_symm_apply y
      exact this ▸ hy
    exact (map_eq_one_iff _ (MulAut.congr e).injective).1 h1

end OrbitCover.Squarefree
