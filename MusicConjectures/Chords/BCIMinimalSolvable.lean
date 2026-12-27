module

public import MusicConjectures.Chords.BCIMinimalBlocks
public import TauCeti.GroupTheory.Solvable.Basic
public import TauCeti.NumberTheory.PrimitivePrimeDivisors.Order
public import TauCeti.NumberTheory.PrimitivePrimeDivisors.Zsigmondy

/-!
# Minimal groups are solvable, from the list of primitive groups with a full cycle

`PrimitiveFullCycle n` is a hypothesis on the primitive groups of permutations of `n` points, `n`
not a prime, that contain a full cycle: such a group contains all the even permutations, or its
order divides that of the group `PΓL(d, q)` of a projective space with `n` points. It follows from
the list of these groups: G. A. Jones, *Primitive permutation groups containing a cycle*, Bull.
Aust. Math. Soc. 89 (2014), 159–165, Theorem 1.2, p. 160 (see also G. A. Jones, *Cyclic regular
subgroups of primitive permutation groups*, J. Group Theory 5 (2002), 403–407, Theorem 3).
The list rests on the classification of finite simple groups. It is taken as a
hypothesis, never as an axiom.

* `minimalSolvable_of_primitivePrimeOnce`: what the proof uses is weaker (`PrimitivePrimeOnce n`):
  such a group contains all the even permutations, or some prime divides `n` and divides its order
  only once.
* `minimalSolvable_of_primitiveFullCycle`: for `N` almost squarefree (not a multiple of 8, nor of
  the square of an odd prime), `MinimalSolvable N` holds given `PrimitiveFullCycle n` for the
  divisors `n` of `N` that are not primes.
* `bciNoteClockConjecture_of_primitiveFullCycle`: so the whole conjecture holds given
  `PrimitiveFullCycle n` for every almost squarefree `n` that is not a prime.

The first is Theorem 1.8, p. 593, of M. Muzychuk, *On the isomorphism problem for cyclic
combinatorial objects*, Discrete Math. 197/198 (1999), 589–606, for these `N`, and the proof follows
the one there, pp. 600–602. For these `N` the projective groups are met through their order only: by
Zsigmondy's theorem some prime divides `n` once, and divides the order of `PΓL(d, q)` no more than
once (`exists_prime_not_sq_dvd`). The one exception, `PSL(6, 2)` on 63 points, is left out as 9
divides 63.

*Proof.* By induction on `N`. Take a partition kept by the minimal group `G`, with parts of the
least size `k > 1`. The group that `G` induces on the parts is minimal, so solvable. If `k` is a
prime or 4, the kernel is solvable, and so is `G`. Otherwise the group of a block is primitive with
a full cycle, and in both cases of `PrimitivePrimeOnce k`, `G` keeps a partition in parts of `r`
points, for some prime `r < k`: a contradiction.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

/-- **Primitive groups with a full cycle**, on `n` points (a hypothesis for general `n`, meant for
`n` not a prime): such a group contains all the even permutations, or `n = (q ^ d - 1) / (q - 1)`
with `q = p ^ f` a power of a prime and `d ≥ 2`, and its order divides that of `PΓL(d, q)`. -/
def PrimitiveFullCycle (n : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (G : Subgroup (Equiv.Perm X)),
    MulAction.IsPreprimitive G X → (∃ c ∈ G, IsFullCycle n c) → alternatingGroup X ≤ G ∨
      ∃ p f d : ℕ, p.Prime ∧ 0 < f ∧ 2 ≤ d ∧ n * (p ^ f - 1) = p ^ (f * d) - 1 ∧
        Nat.card G ∣ f * p ^ (f * d.choose 2) * ∏ i ∈ Finset.Icc 2 d, (p ^ (f * i) - 1)

/-- What the proof needs of the primitive groups of permutations of `n` points with a full cycle
(a hypothesis for general `n`, meant for `n > 4` almost squarefree and not a prime): such a group
contains all the even permutations, or some prime divides `n` and divides its order only once. -/
def PrimitivePrimeOnce (n : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (G : Subgroup (Equiv.Perm X)),
    MulAction.IsPreprimitive G X → (∃ c ∈ G, IsFullCycle n c) → alternatingGroup X ≤ G ∨
      ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ ¬ r ^ 2 ∣ Nat.card G

/-- Let `n = (q ^ d - 1) / (q - 1) > 4` be almost squarefree, with `q = p ^ f`. Some prime divisor
`r` of `n` is such that `r ^ 2` does not divide the order of `PΓL(d, q)`. -/
theorem exists_prime_not_sq_dvd {n p f d : ℕ} (hn : AlmostSquarefree n) (hn4 : 4 < n)
    (hp : p.Prime) (hf : 0 < f) (hd : 2 ≤ d) (hq : n * (p ^ f - 1) = p ^ (f * d) - 1) :
    ∃ r : ℕ, r.Prime ∧ r ∣ n ∧
      ¬ r ^ 2 ∣ f * p ^ (f * d.choose 2) * ∏ i ∈ Finset.Icc 2 d, (p ^ (f * i) - 1) := by
  have hfd : 2 ≤ f * d := by nlinarith
  have hprod : ∏ i ∈ Finset.Icc 2 d, (p ^ (f * i) - 1) =
      (∏ i ∈ Finset.Ico 2 d, (p ^ (f * i) - 1)) * (p ^ (f * d) - 1) := by
    rw [← Finset.insert_right_Ico hd, Finset.prod_insert (by simp), mul_comm]
  by_cases h2 : f * d = 2 ∧ ∃ s, p + 1 = 2 ^ s
  · -- `n = p + 1` is a power of 2
    obtain ⟨h2, s, hs⟩ := h2
    obtain ⟨rfl, rfl⟩ : f = 1 ∧ d = 2 := by constructor <;> nlinarith
    have hp1 : 0 < p - 1 := by have := hp.two_le; omega
    have hnp : n = p + 1 := by
      refine Nat.eq_of_mul_eq_mul_right hp1 ?_
      have h3 := Nat.sq_sub_sq p 1
      rw [pow_one, one_mul, one_pow] at *
      omega
    have h3 : 3 ≤ s := by
      by_contra! h3
      have := Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.le_of_lt_succ h3)
      omega
    exact absurd (hnp ▸ hs ▸ pow_dvd_pow 2 h3) hn.1
  by_cases h6 : f * d = 6 ∧ p = 2
  · obtain ⟨h6, rfl⟩ := h6
    rw [h6] at hq
    have hd6 : d ∣ 6 := ⟨f, by rw [← h6, mul_comm]⟩
    have hd7 := Nat.le_of_dvd (by norm_num) hd6
    interval_cases d
    · obtain rfl : f = 3 := by omega
      exact absurd ⟨1, by omega⟩ (hn.2 3 (by norm_num) (by norm_num))
    · obtain rfl : f = 2 := by omega
      obtain rfl : n = 21 := by omega
      exact ⟨7, by norm_num, by norm_num, by decide +kernel⟩
    · omega
    · omega
    · obtain rfl : f = 1 := by omega
      exact absurd ⟨7, by omega⟩ (hn.2 3 (by norm_num) (by norm_num))
  -- a prime that divides `p ^ (f d) - 1` and no smaller `p ^ i - 1`
  obtain ⟨r, hr, hr1, hr2⟩ := TauCeti.exists_prime_dvd_pow_sub_pow one_pos hp.one_lt
    (Nat.coprime_one_right p) hfd (fun h => fun h' => h2 ⟨h, h'⟩)
      (fun h => .inl fun h' => h6 ⟨h, h'⟩)
  have hlt := hr.exponent_lt_of_primitive hr1 hr2
  simp only [one_pow] at hr1 hr2
  have hrf : ¬ r ∣ p ^ f - 1 := hr2 f hf (by nlinarith)
  refine ⟨r, hr, ((Nat.Prime.dvd_mul hr).1 (hq ▸ hr1)).resolve_right hrf, fun h => ?_⟩
  have hrp : ¬ r ∣ p := fun h1 => by
    have h3 : r ∣ p ^ (f * d) := h1.trans (dvd_pow_self p (by omega))
    have h4 := (Nat.dvd_sub h3 hr1)
    rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hp.pos)] at h4
    exact hr.one_lt.ne' (Nat.dvd_one.1 h4)
  have hcop : Nat.Coprime r
      (f * p ^ (f * d.choose 2) * ∏ i ∈ Finset.Ico 2 d, (p ^ (f * i) - 1)) := by
    refine Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_
    · exact (Nat.Prime.coprime_iff_not_dvd hr).2 fun h1 => by
        have := Nat.le_of_dvd hf h1
        nlinarith
    · exact ((Nat.Prime.coprime_iff_not_dvd hr).2 hrp).pow_right _
    · refine Nat.Coprime.prod_right fun i hi => (Nat.Prime.coprime_iff_not_dvd hr).2 ?_
      have := Finset.mem_Ico.1 hi
      exact hr2 _ (by nlinarith) (Nat.mul_lt_mul_of_pos_left this.2 hf)
  rw [hprod, ← mul_assoc] at h
  have h3 := (hcop.pow_left 2).dvd_of_dvd_mul_left h
  rw [← hq] at h3
  have h4 := (((Nat.Prime.coprime_iff_not_dvd hr).2 hrf).pow_left 2).dvd_of_dvd_mul_right h3
  exact hn.2 r hr (by omega) (by rwa [← sq])

theorem PrimitiveFullCycle.primitivePrimeOnce {n : ℕ} (h : PrimitiveFullCycle n)
    (hn : AlmostSquarefree n) (hn4 : 4 < n) : PrimitivePrimeOnce n := by
  intro X _ _ G hG hc
  refine (h X G hG hc).imp_right ?_
  rintro ⟨p, f, d, hp, hf, hd, hq, hdvd⟩
  obtain ⟨r, hr, hrn, hsq⟩ := exists_prime_not_sq_dvd hn hn4 hp hf hd hq
  exact ⟨r, hr, hrn, fun h1 => hsq (h1.trans hdvd)⟩

variable {X : Type*} {N M : ℕ} {G : Subgroup (Equiv.Perm X)} {a c : Equiv.Perm X}

/-- The kernel induces groups of the same order on all the blocks. -/
theorem natCard_range_partHom [Finite X] (h : IsFullCycle N c) (hc : c ∈ G)
    (hGa : G ≤ orbKeep a) (y z : X) :
    Nat.card (partHom G a y).range ∣ Nat.card (partHom G a z).range := by
  obtain ⟨i, hi⟩ := h.trans z y
  have hg : c ^ i ∈ G := zpow_mem hc i
  -- the conjugation by `c ^ i`
  let e : {x // a.SameCycle z x} ≃ {x // a.SameCycle y x} :=
    (c ^ i).subtypeEquiv fun x => by rw [← hi]; exact hGa hg z x
  have h1 : (partHom G a y).range ≤ (partHom G a z).range.map e.permCongrHom.toMonoidHom := by
    rintro _ ⟨k, rfl⟩
    refine ⟨_, ⟨⟨_, conj_mem_partKer (inv_mem hg) (inv_mem (hGa hg)) k.2⟩, rfl⟩, ?_⟩
    ext x
    change (c ^ i) (((c ^ i)⁻¹ * k.1 * (c ^ i)⁻¹⁻¹) ((c ^ i)⁻¹ x.1)) = k.1 x.1
    simp
  exact (Subgroup.card_dvd_of_le h1).trans (Subgroup.card_map_dvd _ _)

/-- **Minimal groups are solvable, given a prime that divides once the order of each primitive group
with a full cycle**, for `N` almost squarefree. -/
theorem minimalSolvable_of_primitivePrimeOnce {N : ℕ} (hN : AlmostSquarefree N)
    (hP : ∀ n, n ∣ N → ¬ n.Prime → 4 < n → PrimitivePrimeOnce n) : MinimalSolvable N := by
  induction N using Nat.strong_induction_on with | _ N ih
  intro X _ G ⟨c, hc, h⟩ hG
  classical
  have := Fintype.ofFinite X
  replace hG : IsMinimal N G := hG
  have hN0 : N ≠ 0 := by rintro rfl; exact hN.1 (dvd_zero 8)
  rcases subsingleton_or_nontrivial X with hX | hX
  · infer_instance
  have hN1 : 1 < N := h.card_eq ▸ Finite.one_lt_card
  -- the smallest blocks
  have hex : ∃ k, 1 < k ∧ ∃ M, M * k = N ∧ G ≤ orbKeep (c ^ M) :=
    ⟨N, hN1, 1, one_mul N, fun g _ x y => by simp [h.trans]⟩
  obtain ⟨hk1, M, hMk, hGM⟩ := Nat.find_spec hex
  have hmin : ∀ M' k', M' * k' = N → 1 < k' → k' < Nat.find hex → ¬ G ≤ orbKeep (c ^ M') :=
    fun M' k' h1 h2 h3 h4 => Nat.find_min hex h3 ⟨h2, M', h1, h4⟩
  generalize Nat.find hex = k at hk1 hMk hmin
  have hM0 : M ≠ 0 := left_ne_zero_of_mul (hMk ▸ hN0)
  have hMN : M ∣ N := ⟨k, hMk.symm⟩
  have hkN : k ∣ N := ⟨M, by rw [← hMk, mul_comm]⟩
  have hkA := hN.of_dvd hkN
  have hcard := h.natCard_sameCycle hMk hM0
  -- the group induced on the blocks is solvable: it is enough that the kernel is
  suffices hK : Group.IsSolvable (partKer G (c ^ M)) by
    have hlt : M < N := by
      rw [← hMk]; exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hM0) hk1
    have hQ := ih M hlt (hN.of_dvd hMN) (fun n hn => hP n (hn.trans hMN)) _ _
      ⟨_, Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 hc : (⟨c, hGM hc⟩ : orbKeep _) ∈ _),
        h.quotient hMN (fun _ _ => Iff.rfl) (hGM hc)⟩ (hG.quotient h hMN hGM)
    let φ : G →* (G.subgroupOf (orbKeep (c ^ M))).map (orbMap (c ^ M)) :=
      ((orbMap (c ^ M)).comp (Subgroup.inclusion hGM)).codRestrict _ fun g =>
        Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 g.2)
    refine Group.isSolvable_of_ker_le_range
      (Subgroup.inclusion (fun _ hg => hg.1 : partKer G (c ^ M) ≤ G)) φ fun g hg => ?_
    refine ⟨⟨g.1, g.2, fun x => ?_⟩, rfl⟩
    have h1 := Equiv.congr_fun (congrArg Subtype.val hg) (Quotient.mk _ x)
    exact (mk_eq_mk.1 h1).symm
  by_cases hkp : k.Prime
  · exact hG.isSolvable_partKer hc h hMk hM0 hGM hkp
  by_cases hk4 : k ≤ 4
  · have : ∀ y, Group.IsSolvable (Equiv.Perm {x // (c ^ M).SameCycle y x}) := fun y =>
      Equiv.Perm.isSolvable ((hcard y).le.trans hk4)
    refine Group.isSolvable_of_isSolvable_injective (f := MonoidHom.pi (partHom G (c ^ M)))
      fun f g hfg => Subtype.ext (Equiv.ext fun y => ?_)
    exact congrArg Subtype.val (Equiv.congr_fun (congrFun hfg y) ⟨y, SameCycle.refl _ y⟩)
  -- the other sizes are impossible
  exfalso
  have hfalse : ∀ r : ℕ, r.Prime → r ∣ k → ¬ G ≤ orbKeep (c ^ (N / r)) := fun r hr hrk =>
    hmin _ r (Nat.div_mul_cancel (hrk.trans hkN)) hr.one_lt
      (lt_of_le_of_ne (Nat.le_of_dvd (by omega) hrk) fun h1 => hkp (h1 ▸ hr))
  have hblock : ∀ y, alternatingGroup {x // (c ^ M).SameCycle y x} ≤ blockGroup G (c ^ M) y := by
    intro y
    have hcK : c ^ M ∈ partKer G (c ^ M) := pow_mem_partKer hc dvd_rfl
    refine (hP k hkN hkp (by omega) _ (blockGroup G (c ^ M) y)
      (isPreprimitive_blockGroup h hc hMk hN0 hGM hmin y)
      ⟨_, range_partHom_le y ⟨⟨_, hcK⟩, rfl⟩, h.partHom hMk hM0 y hcK⟩).resolve_right ?_
    rintro ⟨r, hr, hrk, hsq⟩
    exact hfalse r hr hrk (hG.le_orbKeep_of_not_sq_dvd hc h hMk hN0 hGM hr hrk fun z hz => hsq
      ((hz.trans (natCard_range_partHom h hc hGM z y)).trans
        (Subgroup.card_dvd_of_le (range_partHom_le y))))
  -- an odd prime divisor of `k`
  obtain ⟨r, hr, hr2, hrk⟩ : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ k := by
    by_contra! h1
    have h2 := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : k ≠ 0) (p := 2) fun {q} hq hqk =>
      by_contra fun h3 => h1 q hq h3 hqk
    refine hkA.1 (h2 ▸ pow_dvd_pow 2 (by_contra fun h3 => ?_ : 3 ≤ _))
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.le_of_lt_succ (not_le.1 h3))
    omega
  exact hfalse r hr hrk (hG.le_orbKeep_of_alternatingGroup_le hc h hMk hN0 hGM (by omega) hr
    (hr.odd_of_ne_two hr2) hrk
    (lt_of_le_of_ne (Nat.le_of_dvd (by omega) hrk) fun h1 => hkp (h1 ▸ hr)) hblock)

/-- **Minimal groups are solvable, given the list of primitive groups with a full cycle**, for `N`
almost squarefree. -/
theorem minimalSolvable_of_primitiveFullCycle {N : ℕ} (hN : AlmostSquarefree N)
    (hP : ∀ n, n ∣ N → ¬ n.Prime → PrimitiveFullCycle n) : MinimalSolvable N :=
  minimalSolvable_of_primitivePrimeOnce hN fun n hn hp h4 =>
    (hP n hn hp).primitivePrimeOnce (hN.of_dvd hn) h4

/-- **The whole conjecture from the list of primitive groups with a full cycle.** -/
theorem bciNoteClockConjecture_of_primitiveFullCycle
    (hP : ∀ n, AlmostSquarefree n → ¬ n.Prime → PrimitiveFullCycle n) : BCINoteClockConjecture :=
  bciNoteClockConjecture_of_solvableConj fun _ hd _ _ =>
    (minimalSolvable_of_primitiveFullCycle hd fun n hn => hP n (hd.of_dvd hn)).solvableConj

end OrbitCover.Squarefree
