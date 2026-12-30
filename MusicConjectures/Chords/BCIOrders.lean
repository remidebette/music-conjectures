module

public import MusicConjectures.Chords.BCIChamberAutomorphism
public import MusicConjectures.Chords.BCIEqualOrbits
public import MusicConjectures.Chords.BCISimpleGroupOrders

/-!
# The statement on a simple group from its order

Let `S` be a normal simple subgroup with trivial centraliser of a 2-transitive group `G` of
permutations of `n` points, and `r` a prime that divides the order of `S` once only, such that no
automorphism of `S` of order `r` preserves a Sylow subgroup `Q` of `S`.

* `Subgroup.not_sq_dvd_card_of_sylow`: `r` divides the order of `G` once only, as `G = S N(Q)` by
  the Frattini argument. This is what is asked for if `r` divides `n`.
* `MulAction.le_gcd_of_equalOrbits`: if `r` does not divide `n`, then `r` is at most the greatest
  common divisor of `n - 1` and the order of `S`: an element of order `r` fixes a point and moves
  another one, so the orbits of the stabiliser of the point have at least `r` elements.
* `simplePrimeOnce_of_orders`: with several such primes and the order of `S`, or a multiple of it,
  the statement `SimplePrimeOnce` holds but for the numbers `n` of a short list, which is computed.
-/

@[expose] public section

/-- Let `T` act faithfully and transitively on `X`, so that the orbits of the stabiliser of a point
on the other points have the same number of points. A prime divisor of the order of `T` that does
not divide `|X|` is at most the greatest common divisor of `|X| - 1` and the order of `T`. -/
theorem MulAction.le_gcd_of_equalOrbits {T X : Type*} [Group T] [Finite T] [Finite X] [Nonempty X]
    [MulAction T X] [MulAction.IsPretransitive T X]
    (hinj : Function.Injective (MulAction.toPermHom T X))
    (hor : ∀ x y z : X, y ≠ x → z ≠ x →
      Nat.card (MulAction.orbit (MulAction.stabilizer T x) y) =
        Nat.card (MulAction.orbit (MulAction.stabilizer T x) z))
    {r : ℕ} (hr : r.Prime) (hT : r ∣ Nat.card T) (hX : ¬ r ∣ Nat.card X) :
    r ≤ (Nat.card X - 1).gcd (Nat.card T) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have : Fact r.Prime := ⟨hr⟩
  have h1 : Nat.card X * Nat.card (MulAction.stabilizer T x) = Nat.card T := by
    rw [← MulAction.index_stabilizer_of_transitive T x, mul_comm]
    exact Subgroup.card_mul_index _
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := MulAction.stabilizer T x) r
    ((hr.dvd_mul.1 (h1 ▸ hT)).resolve_left hX)
  have hgr : ∀ y : X, (fun z : X => g • z)^[r] y = y := fun y => by
    rw [smul_iterate, ← hg, pow_orderOf_eq_one]
    exact one_smul _ y
  obtain ⟨y, hy⟩ : ∃ y : X, g • y ≠ y := by
    by_contra! h
    have h2 : g = 1 := Subtype.ext (hinj (Equiv.ext fun y => (h y).trans (one_smul T y).symm))
    rw [h2, orderOf_one] at hg
    exact hr.one_lt.ne hg
  have hyx : y ≠ x := by rintro rfl; exact hy g.2
  have h2 : r ≤ Nat.card (MulAction.orbit (MulAction.stabilizer T x) y) := by
    by_contra h
    refine hy (Function.IsPeriodicPt.isFixedPt_of_ncard_lt hr (hgr y) (Set.toFinite _) ?_
      (MulAction.mem_orbit_self y) (by rw [← Nat.card_coe_set_eq]; exact not_le.1 h))
    rintro _ ⟨k, rfl⟩
    exact ⟨g * k, mul_smul g k y⟩
  refine h2.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ Nat.card_pos) (Nat.dvd_gcd ?_ ?_))
  · exact MulAction.card_orbit_stabilizer_dvd fun z hz => hor x y z hyx hz
  · refine Dvd.dvd.trans ?_ (MulAction.stabilizer T x).card_subgroup_dvd_card
    rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer]
    exact Subgroup.index_dvd_card _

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

/-! ### The almost squarefree numbers with given prime divisors -/

/-- The products of the sublists of a list. -/
def sublistProds : List ℕ → List ℕ
  | [] => [1]
  | p :: l => sublistProds l ++ (sublistProds l).map (p * ·)

/-- The almost squarefree numbers whose odd prime divisors are in a list. -/
def almostSquarefreeList (l : List ℕ) : List ℕ :=
  sublistProds l ++ ((sublistProds l).map (2 * ·) ++ (sublistProds l).map (4 * ·))

theorem mem_sublistProds {l : List ℕ} : ∀ {n : ℕ}, Squarefree n → (∀ p, p.Prime → p ∣ n → p ∈ l) →
    n ∈ sublistProds l := by
  induction l with
  | nil =>
    intro n _ h
    rw [sublistProds, List.mem_singleton]
    by_contra hn
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn
    exact List.not_mem_nil (h p hp hpn)
  | cons q l ih =>
    intro n hn h
    rw [sublistProds, List.mem_append]
    by_cases hq : q.Prime ∧ q ∣ n
    · obtain ⟨hq, m, rfl⟩ := hq
      refine .inr (List.mem_map.2 ⟨m, ih (hn.squarefree_of_dvd (dvd_mul_left m q)) fun p hp hpm =>
        ?_, rfl⟩)
      refine (List.mem_cons.1 (h p hp (hpm.mul_left q))).resolve_left ?_
      rintro rfl
      exact hp.one_lt.ne' (Nat.isUnit_iff.1 (hn p (mul_dvd_mul_left p hpm)))
    · refine .inl (ih hn fun p hp hpn => (List.mem_cons.1 (h p hp hpn)).resolve_left ?_)
      rintro rfl
      exact hq ⟨hp, hpn⟩

theorem mem_almostSquarefreeList {l : List ℕ} {n : ℕ} (hn : AlmostSquarefree n)
    (h : ∀ p, p.Prime → p ≠ 2 → p ∣ n → p ∈ l) : n ∈ almostSquarefreeList l := by
  have key : ∀ m, m ∣ n → ¬ 2 ∣ m → m ∈ sublistProds l := fun m hm h2 =>
    mem_sublistProds (Nat.squarefree_iff_prime_squarefree.2 fun p hp hpm => by
      by_cases hp2 : p = 2
      · exact h2 (hp2 ▸ (dvd_mul_right p p).trans hpm)
      · exact hn.2 p hp hp2 (hpm.trans hm)) fun p hp hpm =>
      h p hp (by rintro rfl; exact h2 hpm) (hpm.trans hm)
  rw [almostSquarefreeList, List.mem_append, List.mem_append]
  by_cases h2 : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h2
    by_cases h4 : 2 ∣ m
    · obtain ⟨k, rfl⟩ := h4
      refine .inr (.inr (List.mem_map.2 ⟨k, key k ⟨4, by ring⟩ fun h8 => hn.1 ?_, by ring⟩))
      obtain ⟨j, rfl⟩ := h8
      exact ⟨j, by ring⟩
    · exact .inr (.inl (List.mem_map.2 ⟨m, key m (dvd_mul_left _ _) h4, rfl⟩))
  · exact .inl (key n dvd_rfl h2)

/-- A prime divisor of a number that divides a power of a product of primes is one of them. -/
theorem mem_of_dvd_prod_pow {N k : ℕ} {L : List ℕ} (h : N ∣ L.prod ^ k) (hL : ∀ p ∈ L, p.Prime)
    {q : ℕ} (hq : q.Prime) (hqN : q ∣ N) : q ∈ L := by
  obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_prod_iff).1 (hq.dvd_of_dvd_pow (hqN.trans h))
  exact (Nat.prime_dvd_prime_iff_eq hq (hL p hp)).1 hqp ▸ hp

/-! ### The statement -/

/-- The statement for the multiples `n` of a prime `r` which divides the order of `T` once only, if
no automorphism of `T` of order `r` preserves a Sylow subgroup `Q`. -/
theorem simplePrimeOnce_of_prime_dvd {T : Type} [Group T] [Finite T] {p r n : ℕ} [Fact p.Prime]
    (hr : r.Prime) (hrn : r ∣ n) (hT : ¬ r ^ 2 ∣ Nat.card T) (Q : Sylow p T)
    (hQ : ∀ φ : MulAut T, φ ^ r = 1 → (∀ x ∈ Q, φ x ∈ Q) → φ = 1) : SimplePrimeOnce T n := by
  intro X _ _ G S h2 hc hS hcent ⟨e⟩
  have : Fact r.Prime := ⟨hr⟩
  have : Finite S := Finite.of_equiv T e.symm.toEquiv
  refine .inr ⟨r, hr, hrn, ?_⟩
  refine Subgroup.not_sq_dvd_card_of_sylow hcent (by rwa [Nat.card_congr e.toEquiv])
    (Q.mapSurjective (f := e.symm.toMonoidHom) e.symm.surjective) fun φ hφ hφQ => ?_
  have h1 : MulAut.congr e φ = 1 := by
    refine hQ _ (by rw [← map_pow, hφ, map_one]) fun x hx => ?_
    obtain ⟨y, hy, hyx⟩ := hφQ (e.symm x) ⟨x, hx, rfl⟩
    have : MulAut.congr e φ x = y := by
      change e (φ (e.symm x)) = y
      rw [← hyx]
      exact e.apply_symm_apply y
    exact this ▸ hy
  exact (map_eq_one_iff _ (MulAut.congr e).injective).1 h1

theorem simplePrimeOnce_one (T : Type) [Group T] : SimplePrimeOnce T 1 := by
  intro X _ _ G S _ ⟨c, _, hc⟩ _ _ _
  rcases isEmpty_or_nonempty X with hX | hX
  · exact .inl fun g _ => Subsingleton.elim 1 g ▸ one_mem G
  have : Subsingleton X := Finite.card_le_one_iff_subsingleton.1 hc.card_eq.le
  exact .inl fun g _ => Subsingleton.elim 1 g ▸ one_mem G

/-- **The statement on a simple group from a multiple `N` of its order.** Let `P` be a list of
primes that divide the order of `T`, whose squares do not divide `N`, such that no automorphism of
`T` of such an order preserves a Sylow subgroup `Q`. Let `l` contain the other odd prime divisors of
`N`. Then the statement holds, if it does for the almost squarefree numbers `n` with prime divisors
2 and those in `l`, such that no number in `P` is larger than the greatest common divisor of `n - 1`
and `N`. -/
theorem simplePrimeOnce_of_orders {T : Type} [Group T] [Nontrivial T] {N : ℕ} (hN0 : N ≠ 0)
    (hN : Nat.card T ∣ N) {P l : List ℕ} (hP : ∀ r ∈ P, r.Prime ∧ r ∣ Nat.card T ∧ ¬ r ^ 2 ∣ N)
    (hl : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ N → q ∈ P ∨ q ∈ l) {p : ℕ} [Fact p.Prime] (Q : Sylow p T)
    (hQ : ∀ r ∈ P, ∀ φ : MulAut T, φ ^ r = 1 → (∀ x ∈ Q, φ x ∈ Q) → φ = 1) {n : ℕ}
    (hn : AlmostSquarefree n)
    (H : ∀ k ∈ (almostSquarefreeList l).filter fun k => k ≠ 1 ∧ ∀ r ∈ P, r ≤ (k - 1).gcd N,
      k = n → SimplePrimeOnce T k) : SimplePrimeOnce T n := by
  have hT0 : Nat.card T ≠ 0 := fun h => hN0 (Nat.eq_zero_of_zero_dvd (h ▸ hN))
  have : Finite T := Nat.finite_of_card_ne_zero hT0
  by_cases h1 : n = 1
  · exact h1 ▸ simplePrimeOnce_one T
  by_cases hr : ∃ r ∈ P, r ∣ n
  · obtain ⟨r, hr, hrn⟩ := hr
    exact simplePrimeOnce_of_prime_dvd (hP r hr).1 hrn
      (fun h => (hP r hr).2.2 (h.trans hN)) Q (hQ r hr)
  push Not at hr
  by_cases hgcd : n ∣ N ∧ ∀ r ∈ P, r ≤ (n - 1).gcd N
  · refine H n (List.mem_filter.2 ⟨mem_almostSquarefreeList hn fun q hq hq2 hqn => ?_, ?_⟩) rfl
    · exact (hl q hq hq2 (hqn.trans hgcd.1)).resolve_left fun h => hr q h hqn
    · simpa using ⟨h1, hgcd.2⟩
  · refine simplePrimeOnce_of_forall_normal (MonoidHom.id T) Function.surjective_id ?_
    intro X _ _ _ _ G φ hφ hker _ _ hX hor
    subst hX
    refine absurd ⟨?_, fun r hrP => ?_⟩ hgcd
    · obtain ⟨x⟩ := ‹Nonempty X›
      rw [← MulAction.index_stabilizer_of_transitive T x]
      exact (Subgroup.index_dvd_card _).trans hN
    · refine (MulAction.le_gcd_of_equalOrbits ?_ hor (hP r hrP).1 (hP r hrP).2.1 (hr r hrP)).trans
        (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hN0))
          (Nat.gcd_dvd_gcd_of_dvd_right _ hN))
      refine (injective_iff_map_eq_one _).2 fun g hg => ?_
      have h1 : g ∈ φ.ker := Subtype.ext (Equiv.ext fun x =>
        (hφ g x).symm.trans (congrArg (fun f : Equiv.Perm X => f x) hg))
      rwa [hker] at h1

end OrbitCover.Squarefree
