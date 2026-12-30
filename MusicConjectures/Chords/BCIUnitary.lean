module

public import MusicConjectures.Chords.BCIUnitaryCount
public import MusicConjectures.Chords.BCIUnitaryStabilizer
public import MusicConjectures.Chords.BCIUnitarySylow

/-!
# The statement on one simple group: the unitary groups over a field with more than 4 elements

The statement `SimplePrimeOnce T n` is proved for the image `T`, modulo scalars, of a unitary group
`Γ` of dimension `N ≥ 3` over a finite field `K` with more than 4 elements
(`simplePrimeOnce_of_isUnitaryGroup`).

*Proof.* Let `|K| = q ^ 2`, with `q > 2` a power of the prime `p`, and let `G` be 2-transitive on
`n` points, with `T` as normal subgroup with trivial centraliser. Suppose that `l ^ 2` divides the
order of `G` for each prime `l` of `n`.

* Let `M` be the odd one of `N` and `N - 1`. By the theorem of Bang and Zsigmondy there is a prime
  `r` that divides `q ^ (2 M) - 1` and no `p ^ i - 1` with `0 < i` and `p ^ i < q ^ (2 M)`. It
  divides `q ^ M + 1`, so the number of isotropic vectors other than 0, and so the order of `Γ`
  (`BCIUnitaryCount.lean`).
* `r` does not divide the index of `T` in `G` (`BCIUnitarySylow.lean`), so it divides the order of
  the stabiliser of each point in `Γ`.
* Let `v` be an isotropic vector and `Q v` its group. It has an orbit of at most `p` points, or of 4
  points if `p = 2`, as `n` is not a multiple of `p ^ 2`, or of 8 if `p = 2`. So the stabiliser `H`
  of some point has the commutators of a subgroup of `Q v` of index 1 or 2, and meets `Q v` in a
  subgroup of index less than `q ^ 2`.
* So `H = Γ` (`BCIUnitaryStabilizer.lean`), and `n = 1`.

For `|K| = 4` the last step fails: the stabiliser of a vector that is not isotropic is then an
example of such a subgroup `H`. That field is in `BCIUnitaryTwo.lean`.

The result is a part of the list of G. A. Jones, *Primitive permutation groups containing a cycle*,
Bull. Aust. Math. Soc. 89 (2014), 159–165, Theorem 1.2, p. 160. The full cycle is not used here.
-/

@[expose] public section

/-- A subgroup `L` of a `p`-group `U`, of index 1 or `p`, or of index 4 if `p = 2`, has the
commutators of a subgroup of `U` of index 1 or 2. -/
theorem IsPGroup.exists_commutator_mem {U : Type*} [Group U] [Finite U] {p : ℕ} [Fact p.Prime]
    (hU : IsPGroup p U) {L : Subgroup U} {j : ℕ} (hj : L.index = p ^ j)
    (hj2 : j < 2 ∨ p = 2 ∧ j = 2) :
    ∃ M : Subgroup U, (∀ g k, g ∉ M → k ∉ M → g⁻¹ * k ∈ M) ∧
      ∀ g ∈ M, ∀ k ∈ M, g⁻¹ * k⁻¹ * g * k ∈ L := by
  have key : ∀ {W : Type _} [Group W] (A : Subgroup W), commutator W ≤ A →
      ∀ g k : W, g⁻¹ * k⁻¹ * g * k ∈ A := fun A hA g k => by
    have h1 := hA (Subgroup.commutator_mem_commutator (Subgroup.mem_top g⁻¹) (Subgroup.mem_top k⁻¹))
    rwa [commutatorElement_def, inv_inv, inv_inv] at h1
  rcases hj2 with hj2 | ⟨rfl, rfl⟩
  · exact ⟨⊤, fun _ _ h => absurd (Subgroup.mem_top _) h, fun g _ k _ =>
      key L (hU.commutator_le_of_index hj2 hj) g k⟩
  obtain ⟨a, ha⟩ := (hU.to_subgroup L).exists_card_eq
  have hUL : Nat.card U = 2 ^ a * 2 ^ 2 := by rw [← hj, ← ha, Subgroup.card_mul_index]
  obtain ⟨M, hM, hLM⟩ := Sylow.exists_subgroup_card_pow_succ (p := 2) (n := a)
    (hUL ▸ ⟨2, by ring⟩) ha
  have hMi : M.index = 2 := by
    have h1 := M.card_mul_index
    rw [hM, hUL, pow_succ] at h1
    refine Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pow_pos two_pos a) two_pos) (h1.trans ?_)
    ring
  have hLi : (L.subgroupOf M).index = 2 ^ 1 := by
    have h1 := Subgroup.relIndex_mul_index hLM
    rw [hMi, hj] at h1
    change L.relIndex M = _
    omega
  refine ⟨M, fun g k hg hk => (Subgroup.mul_mem_iff_of_index_two hMi).2
    ⟨fun h => absurd (inv_mem_iff.1 h) hg, fun h => absurd h hk⟩, fun g hg k hk => ?_⟩
  exact key _ ((hU.to_subgroup M).commutator_le_of_index one_lt_two hLi) ⟨g, hg⟩ ⟨k, hk⟩

/-- **A large prime of the order of a unitary group**: `r` divides the order of `Γ` and no
`p ^ i - 1` with `0 < i` and `p ^ i < |K| ^ (N - 1)`. The exceptions are dimensions 3 and 4 over the
field with 4 elements. -/
theorem LinearMap.IsUnitaryGroup.exists_prime_dvd_card {K V : Type*} [Field K] [Finite K]
    {σ : K →+* K} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {h : V →ₛₗ[σ] V →ₗ[K] K}
    {Γ : Subgroup (V ≃ₗ[K] V)} (hU : h.IsUnitaryForm) (hΓ : h.IsUnitaryGroup Γ)
    (hdim : 3 ≤ Module.finrank K V) (hK : Nat.card K = 4 → 5 ≤ Module.finrank K V) (p : ℕ)
    [Fact p.Prime] [CharP K p] :
    ∃ f r : ℕ, 0 < f ∧ Nat.card K = p ^ (2 * f) ∧ r.Prime ∧ ¬ r ∣ p ∧ ¬ r ∣ 2 ∧
      r ∣ Nat.card Γ ∧ ∀ i, 0 < i → i < 2 * f * (Module.finrank K V - 1) → ¬ r ∣ p ^ i - 1 := by
  have : Finite V := Module.finite_of_finite K
  have hpp : p.Prime := Fact.out
  -- the orders of the fields
  set q := Nat.card {a : K // σ a = a} with hqdef
  have hKq : Nat.card K = q ^ 2 := hU.card_fixed
  obtain ⟨f, hf⟩ : ∃ f : ℕ, q = p ^ f := by
    have := Fintype.ofFinite K
    obtain ⟨m, -, hm⟩ := FiniteField.card K p
    have h1 : q ∣ p ^ (m : ℕ) := by
      rw [← hm, ← Nat.card_eq_fintype_card, hKq]; exact dvd_pow_self q two_ne_zero
    obtain ⟨f, -, hf⟩ := (Nat.dvd_prime_pow hpp).1 h1
    exact ⟨f, hf⟩
  have hKf : Nat.card K = p ^ (2 * f) := by rw [hKq, hf, ← pow_mul, mul_comm]
  have hf0 : 0 < f := Nat.pos_of_ne_zero fun h0 => by
    have h1 := Finite.one_lt_card (α := K)
    rw [hKf, h0] at h1; norm_num at h1
  -- the prime `r`
  set N := Module.finrank K V with hN
  obtain ⟨M, hM3, hMN, hMN', hMo⟩ : ∃ M, 3 ≤ M ∧ N - 1 ≤ M ∧ M ≤ N ∧ Odd M := by
    rcases Nat.even_or_odd N with h1 | h1
    · obtain ⟨a, ha⟩ := h1
      exact ⟨N - 1, by omega, le_rfl, by omega, ⟨a - 1, by omega⟩⟩
    · exact ⟨N, hdim, by omega, le_rfl, h1⟩
  have hfM : 2 * f * (N - 1) ≤ 2 * f * M := Nat.mul_le_mul_left _ hMN
  have hfM3 : f * 3 ≤ f * M := Nat.mul_le_mul_left _ hM3
  have hfM2 : 2 * f * M = f * M + f * M := by ring
  obtain ⟨r, hr, hrp, hr2, hr1, hri⟩ := OrbitCover.Squarefree.exists_prime_dvd_pow_sub_one
    (m := 2 * f * M) hpp (by
    by_contra! hc
    have hf1 : f = 1 := by
      have h1 : 0 < f * M := Nat.mul_pos hf0 (by omega)
      omega
    have h1 := hK (by rw [hKf, hc.1, hf1]; norm_num)
    rw [hf1] at hc
    omega) (by omega)
  have hrq : ¬ r ∣ q := fun h1 => hrp (hr.dvd_of_dvd_pow (hf ▸ h1))
  have hrM : r ∣ q ^ M + 1 := by
    have h1 : p ^ (2 * f * M) - 1 = (q ^ M + 1) * (q ^ M - 1) := by
      rw [hf, ← pow_mul, hfM2, pow_add, ← Nat.sq_sub_sq _ 1, one_pow, pow_two]
    rw [h1, hr.dvd_mul] at hr1
    refine hr1.resolve_right ?_
    rw [hf, ← pow_mul]
    exact hri _ (by omega) (by omega)
  have hrK : ¬ r ∣ Nat.card K - 1 := by
    rw [hKf]
    exact hri _ (by omega) (by omega)
  have hrc : r ∣ Nat.card {x : V // h x x = 0} - 1 := by
    have h1 := IsUnitaryForm.card_isotropic N V h hU rfl
    rw [← hqdef] at h1
    have h2 : 0 < Nat.card {x : V // h x x = 0} :=
      Nat.card_pos_iff.2 ⟨⟨⟨0, map_zero _⟩⟩, inferInstance⟩
    have h3 : (r : ℤ) ∣ (q : ℤ) ^ M + 1 := by exact_mod_cast hrM
    have h4 : (r : ℤ) ∣ q * ((Nat.card {x : V // h x x = 0} : ℤ) - 1) := by
      refine h3.trans ?_
      rcases Nat.even_or_odd N with h5 | h5
      · have hL : N = M + 1 := by
          rcases (show M = N ∨ N = M + 1 by omega) with h6 | h6
          · exact absurd h5 (Nat.not_even_iff_odd.2 (h6 ▸ hMo))
          · exact h6
        refine ⟨(q : ℤ) ^ (M + 2) - q, ?_⟩
        rw [mul_sub, h1, h5.neg_pow, hL]
        ring
      · have h6 : N = M := by
          rcases (show M = N ∨ N = M + 1 by omega) with h6 | h6
          · exact h6.symm
          · exact absurd hMo.add_one (Nat.not_even_iff_odd.2 (h6 ▸ h5))
        refine ⟨(q : ℤ) ^ M - q, ?_⟩
        rw [mul_sub, h1, h5.neg_pow, h6]
        ring
    have h5 : (r : ℤ) ∣ ((Nat.card {x : V // h x x = 0} - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub h2, Nat.cast_one]
      exact ((Nat.prime_iff_prime_int.1 hr).dvd_mul.1 h4).resolve_left
        fun h6 => hrq (Int.natCast_dvd_natCast.1 h6)
    exact Int.natCast_dvd_natCast.1 h5
  obtain ⟨v, hv, hvv⟩ := hU.exists_isotropic_ne_zero (by omega)
  exact ⟨f, r, hf0, hKf, hr, hrp, hr2, hΓ.dvd_card hv hvv hr hrK hrc,
    fun i hi hi' => hri i hi (lt_of_lt_of_le hi' hfM)⟩

namespace OrbitCover.Squarefree

open LinearMap LinearMap.IsUnitaryGroup

universe u

/-- **The statement for a unitary group of dimension at least 3 over a field with more than 4
elements**, modulo scalars. -/
theorem simplePrimeOnce_of_isUnitaryGroup {K : Type*} [Field K] [Finite K] {σ : K →+* K}
    {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {h : V →ₛₗ[σ] V →ₗ[K] K} {Γ : Subgroup (V ≃ₗ[K] V)} (hU : IsUnitaryForm h)
    (hΓ : IsUnitaryGroup h Γ) (hK : 4 < Nat.card K) (hdim : 3 ≤ Module.finrank K V) {T : Type}
    [Group T] [Nontrivial T] (τ : Γ →* T) (hτ : Function.Surjective τ)
    (hker : ∀ g ∈ τ.ker, ∃ c : K, ∀ x, g.1 x = c • x) {n : ℕ} (hn : AlmostSquarefree n) :
    SimplePrimeOnce T n := by
  have : Finite V := Module.finite_of_finite K
  have : Finite Γ := Finite.of_injective (fun g : Γ => (g.1 : V → V)) fun g k hgk =>
    Subtype.ext (LinearEquiv.ext (congrFun hgk))
  obtain ⟨p, hp⟩ := CharP.exists K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  have hpp : p.Prime := Fact.out
  obtain ⟨f, r, hf0, hKf, hr, hrp, hr2, hrΓ, hri⟩ :=
    hΓ.exists_prime_dvd_card hU hdim (fun h4 => absurd h4 hK.ne') p
  obtain ⟨v, hv, hvv⟩ := hU.exists_isotropic_ne_zero (by omega)
  refine simplePrimeOnce_of_stabilizer_eq_top τ hτ hn hr hr2 hrΓ
    (fun π hτπ _ hcent => hΓ.not_dvd_index_range π (fun g hg => hker g (hτπ g hg)) p hU hdim
      hcent hv hvv hr hrp fun i hi hi' => hri i hi ?_)
    fun {X} _ _ _ hcard hrH => ?_
  · rw [hKf, ← pow_mul] at hi'
    exact (Nat.pow_lt_pow_iff_right hpp.one_lt).1 hi'
  -- a small orbit of `Q v`
  have hQ := hΓ.isPGroup_unitaryRadical p v
  obtain ⟨x, j, hj, hj2⟩ : ∃ x : X, ∃ j,
      (MulAction.stabilizer (unitaryRadical h Γ v) x).index = p ^ j ∧ (j < 2 ∨ p = 2 ∧ j = 2) := by
    by_cases hp2 : p = 2
    · obtain ⟨x, j, h1, h2⟩ := hQ.exists_index_stabilizer (X := X) (m := 3) (by
        rw [hcard, hp2]; exact hn.1)
      exact ⟨x, j, h2, by omega⟩
    · obtain ⟨x, j, h1, h2⟩ := hQ.exists_index_stabilizer (X := X) (m := 2) (by
        rw [hcard, pow_two]; exact hn.2 p hpp hp2)
      exact ⟨x, j, h2, .inl h1⟩
  have hjK : p ^ j < Nat.card K := by
    rcases hj2 with h1 | ⟨h1, h2⟩
    · rw [hKf]
      exact Nat.pow_lt_pow_right hpp.one_lt (by omega)
    · rw [h1, h2]; exact hK
  obtain ⟨M', hM2, hMH⟩ := hQ.exists_commutator_mem hj hj2
  refine ⟨x, ?_⟩
  obtain ⟨⟨A, hAH⟩, hA⟩ := @exists_prime_orderOf_dvd_card' _ _ _ r ⟨hr⟩ (hrH x)
  have hA' : orderOf A = r := (Subgroup.orderOf_mk A hAH).symm.trans hA
  refine hΓ.eq_top_of_index_lt hU hK hdim hv hvv (M := M'.map (Subgroup.subtype _)) ?_ ?_ ?_ ?_
    hKf hr hrp hri hAH (hA' ▸ pow_orderOf_eq_one A)
    fun h1 => hr.one_lt.ne (by rw [← hA', h1, orderOf_one])
  · rintro _ ⟨g, -, rfl⟩
    exact g.2
  · intro g hg k hk hgM hkM
    exact ⟨_, hM2 ⟨g, hg⟩ ⟨k, hk⟩ (fun h1 => hgM ⟨_, h1, rfl⟩) fun h1 => hkM ⟨_, h1, rfl⟩, rfl⟩
  · rintro _ ⟨g, hg, rfl⟩ _ ⟨k, hk, rfl⟩
    exact hMH g hg k hk
  · intro e he
    by_contra! hc
    have h1 : Function.Injective fun a : K =>
        (QuotientGroup.mk ⟨e a, he a⟩ :
          unitaryRadical h Γ v ⧸ MulAction.stabilizer (unitaryRadical h Γ v) x) := by
      intro a b hab
      by_contra h2
      exact hc a b h2 (show _ ∈ _ from QuotientGroup.eq (s := MulAction.stabilizer
        (unitaryRadical h Γ v) x) (a := ⟨e a, he a⟩) (b := ⟨e b, he b⟩) |>.1 hab)
    exact hjK.not_ge (hj ▸ Nat.card_le_card_of_injective _ h1)

end OrbitCover.Squarefree
