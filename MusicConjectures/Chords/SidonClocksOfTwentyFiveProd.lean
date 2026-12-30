module

public import MusicConjectures.Chords.SidonClocksOfTwentyFiveCone

/-!
# Paired Sidon sets in `(ℤ / 25) ^ m × (ℤ / 5) ^ r` via `WittFive`

`SidonClocksOfTwentyFive.lean` (PR #299) and `SidonClocksOfTwentyFiveCone.lean` (PR #305) show
that in `WittFive F ≃+ (Fin m → ZMod 25)` over `F = 𝔽_{5^m}`, any collision
`⟨a, 0⟩ + ⟨b, 0⟩ = ⟨d, 0⟩ + ⟨e, 0⟩` with `a, b, d, e ∈ half F` satisfies either `{a, b} = {d, e}`
or `a² + b² + d² + e² = 0`.

Pairing `WittFive F` with an elementary `5`-group `(Fin r → ZMod 5)` turns this 4-term
obstruction into a **2-term** obstruction. Fix a `ZMod 5`-linear map
`φ : F →ₗ[ZMod 5] (Fin r → ZMod 5)` and a half-set `H_r ⊆ (Fin r → ZMod 5) \ {0}` (so
`u + v ≠ 0` for all `u, v ∈ H_r`, of size `(5 ^ r - 1) / 2`). Set

  `S = {((0, 0), 0)} ∪ {((x, 0), φ (x ^ 2)) : x ∈ half F, φ (x ^ 2) ∈ H_r}`.

If two pairs in `S` share a sum, then the `WittFive` carry gives either the same pair or
`a² + b² + d² + e² = 0`; applying `φ` and combining with `φ(a²) + φ(b²) = φ(d²) + φ(e²)` yields
`2 (φ(a²) + φ(b²)) = 0`, hence `φ(a²) + φ(b²) = 0`, contradicting `H_r ∩ (-H_r) = ∅` (and
`0 ∉ H_r`).

Averaging over all `r × m` matrices `M : Fin r → Fin m → ZMod 5` (every nonzero `v` maps
uniformly onto `Fin r → ZMod 5`) gives a `φ` with

  `4 * 5 ^ r * #S ≥ (5 ^ r - 1) * 5 ^ m`

for **every `m ≥ 1` and `r ≥ 1`**. In particular:
* `r = 1` (`(ℤ / 25) ^ m × ℤ / 5`): `5 * #S ≥ 5 ^ m` (`≥ 0.0894 √n`);
* `r = 2` (`(ℤ / 25) ^ m × (ℤ / 5) ^ 2`): `25 * #S ≥ 6 * 5 ^ m` (`≥ 0.0480 √n`);
* `r = 3` (`(ℤ / 25) ^ m × (ℤ / 5) ^ 3`): `125 * #S ≥ 31 * 5 ^ m` (`≥ 0.0222 √n`, more than
  double Green's constant `0.01`, and nearly double the subquotient bound `0.0107` from PR #305).

(For `r = 4`, `(5 ^ 4 - 1) / (4 · 5 ^ 4 · 25) = 0.009984`, just `0.000016` below `0.01`.)

## Sources

* `MusicConjectures/Chords/SidonClocksOfTwentyFive.lean` (PR #299).
* `MusicConjectures/Chords/SidonClocksOfTwentyFiveCone.lean` (PR #305).
* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114.
* B. Green, *100 open problems*, problem 31.
-/

@[expose] public section

open Finset

namespace WittFive

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The `1 / 2`-density asymmetric subset of `Fin r → ZMod 5` (one element from each `{v, -v}`
pair, excluding `0`): vectors whose first nonzero coordinate is `1` or `2`. -/
def halfPos (r : ℕ) : Finset (Fin r → ZMod 5) :=
  univ.filter fun v => ∃ i : Fin r, (v i = 1 ∨ v i = 2) ∧ ∀ j < i, v j = 0

theorem zero_not_mem_halfPos (r : ℕ) : (0 : Fin r → ZMod 5) ∉ halfPos r := by
  simp only [halfPos, mem_filter, mem_univ, true_and, Pi.zero_apply, not_exists, not_and]
  intro i hi _
  rcases hi with h | h <;> exact absurd h (by decide)

theorem add_ne_zero_of_mem_halfPos {r : ℕ} {u v : Fin r → ZMod 5}
    (hu : u ∈ halfPos r) (hv : v ∈ halfPos r) : u + v ≠ 0 := by
  obtain ⟨iu, hiu, hlu⟩ := (mem_filter.1 hu).2
  obtain ⟨iv, hiv, hlv⟩ := (mem_filter.1 hv).2
  intro hsum
  rcases lt_trichotomy iu iv with hlt | rfl | hgt
  · have hcoord := congrFun hsum iu
    simp only [Pi.add_apply, Pi.zero_apply, hlv iu hlt, add_zero] at hcoord
    rcases hiu with h | h
    · simp [h] at hcoord
    · rw [h] at hcoord; exact absurd hcoord (by decide)
  · have hcoord := congrFun hsum iu
    simp only [Pi.add_apply, Pi.zero_apply] at hcoord
    rcases hiu with h1 | h1 <;> rcases hiv with h2 | h2 <;>
      rw [h1, h2] at hcoord <;> exact absurd hcoord (by decide)
  · have hcoord := congrFun hsum iv
    simp only [Pi.add_apply, Pi.zero_apply, hlu iv hgt, zero_add] at hcoord
    rcases hiv with h | h
    · simp [h] at hcoord
    · rw [h] at hcoord; exact absurd hcoord (by decide)

theorem two_mul_card_halfPos (r : ℕ) : 2 * #(halfPos r) = 5 ^ r - 1 := by
  let S := halfPos r
  let K := S.map (Equiv.neg (Fin r → ZMod 5)).toEmbedding
  have hK : ∀ v, v ∈ K ↔ -v ∈ S := fun v => by simp [K, mem_map_equiv]
  have hdisj : Disjoint S K := by
    rw [disjoint_left]
    intro v hv hv'
    exact add_ne_zero_of_mem_halfPos hv ((hK v).1 hv') (add_neg_cancel v)
  have hunion : S ∪ K = univ.erase 0 := by
    ext v
    simp only [mem_union, hK, mem_erase, mem_univ, and_true]
    constructor
    · rintro (hv | hv)
      · exact fun h0 => zero_not_mem_halfPos r (h0 ▸ hv)
      · exact fun h0 => zero_not_mem_halfPos r (by simpa [h0] using hv)
    · intro hv0
      have hne : (univ.filter fun i : Fin r => v i ≠ 0).Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        apply hv0
        ext i
        by_contra hi
        have : i ∈ univ.filter fun i : Fin r => v i ≠ 0 := mem_filter.2 ⟨mem_univ _, hi⟩
        simp [hemp] at this
      let i := (univ.filter fun i : Fin r => v i ≠ 0).min' hne
      have hi_mem : v i ≠ 0 := (mem_filter.1 (min'_mem _ hne)).2
      have hlt_zero : ∀ j < i, v j = 0 := by
        intro j hj
        by_contra hne'
        have : i ≤ j := min'_le _ j (mem_filter.2 ⟨mem_univ _, hne'⟩)
        omega
      have hcases : v i = 1 ∨ v i = 2 ∨ v i = 3 ∨ v i = 4 := by
        have h' : ∀ a : ZMod 5, a ≠ 0 → a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by decide
        exact h' (v i) hi_mem
      rcases hcases with h | h | h | h
      · exact Or.inl (mem_filter.2 ⟨mem_univ _, i, Or.inl h, hlt_zero⟩)
      · exact Or.inl (mem_filter.2 ⟨mem_univ _, i, Or.inr h, hlt_zero⟩)
      · exact Or.inr (mem_filter.2 ⟨mem_univ _, i, Or.inr (by simp [h]; decide),
          fun j hj => by simp [hlt_zero j hj]⟩)
      · exact Or.inr (mem_filter.2 ⟨mem_univ _, i, Or.inl (by simp [h]; decide),
          fun j hj => by simp [hlt_zero j hj]⟩)
  have hcard := card_union_of_disjoint hdisj
  rw [hunion, card_map, card_erase_of_mem (mem_univ (0 : Fin r → ZMod 5)), card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
  change 5 ^ r - 1 = #(halfPos r) + #(halfPos r) at hcard
  omega

/-- Embedding `x ↦ (teichmuller x, φ (x ^ 2))` into `WittFive F × (Fin r → ZMod 5)`. -/
def pairedLift {F : Type*} [CommRing F] [Algebra (ZMod 5) F] {r : ℕ}
    (φ : F →ₗ[ZMod 5] (Fin r → ZMod 5)) (x : F) : WittFive F × (Fin r → ZMod 5) :=
  (teichmuller x, φ (x ^ 2))

theorem pairedLift_injective {F : Type*} [CommRing F] [Algebra (ZMod 5) F] {r : ℕ}
    (φ : F →ₗ[ZMod 5] (Fin r → ZMod 5)) : Function.Injective (pairedLift φ) :=
  fun _ _ h => teichmuller_injective (congrArg Prod.fst h)

/-- **Main pairing theorem:** for any finite field `F` of characteristic `5`, any `ZMod 5`-linear
map `φ : F →ₗ[ZMod 5] (Fin r → ZMod 5)`, and any `H_r` avoiding `0` and `u + v = 0`, the set
`{(0, 0)} ∪ {(teichmuller x, φ (x ^ 2)) : x ∈ half F, φ (x ^ 2) ∈ H_r}` is a Babai–Sós (and
strict) Sidon set in `WittFive F × (Fin r → ZMod 5)`. -/
theorem isBabaiSosSidon_teichmullerPaired {F : Type*} [Field F] [CharP F 5] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 5) F] {r : ℕ} (φ : F →ₗ[ZMod 5] (Fin r → ZMod 5))
    (Hr : Finset (Fin r → ZMod 5)) (h0 : (0 : Fin r → ZMod 5) ∉ Hr)
    (hfree : ∀ u ∈ Hr, ∀ v ∈ Hr, u + v ≠ 0) :
    (((half F).filter fun x => x = 0 ∨ φ (x ^ 2) ∈ Hr).image (pairedLift φ)).IsBabaiSosSidon := by
  simp only [IsBabaiSosSidon, forall_mem_image, Prod.mk_add_mk, Prod.mk.injEq,
    pairedLift, teichmuller_add_teichmuller, WittFive.mk.injEq]
  intro a ha b hb d hd e he ⟨⟨h1, h2⟩, h3⟩
  have ha' : a = 0 ∨ φ (a ^ 2) ∈ Hr := (mem_filter.1 ha).2
  have hb' : b = 0 ∨ φ (b ^ 2) ∈ Hr := (mem_filter.1 hb).2
  have hd' : d = 0 ∨ φ (d ^ 2) ∈ Hr := (mem_filter.1 hd).2
  have he' : e = 0 ∨ φ (e ^ 2) ∈ Hr := (mem_filter.1 he).2
  have hmem_zero : ∀ x : F, x = 0 ∨ φ (x ^ 2) ∈ Hr → φ (x ^ 2) = 0 ∨ φ (x ^ 2) ∈ Hr := by
    intro x hx
    rcases hx with rfl | hx
    · exact Or.inl (by simp)
    · exact Or.inr hx
  have hpa := hmem_zero a ha'
  have hpb := hmem_zero b hb'
  have hpd := hmem_zero d hd'
  have hpe := hmem_zero e he'
  by_cases hs : a + b = 0
  · have hb0 : b = -a := by linear_combination hs
    have ha0 : a = 0 :=
      eq_zero_of_mem_half_of_neg_mem_half (mem_filter.1 ha).1 (hb0 ▸ (mem_filter.1 hb).1)
    have hbe0 : b = 0 := by simp [hb0, ha0]
    have hde : d + e = 0 := by linear_combination -h1 + hs
    have he0 : e = -d := by linear_combination hde
    have hd0 : d = 0 :=
      eq_zero_of_mem_half_of_neg_mem_half (mem_filter.1 hd).1 (he0 ▸ (mem_filter.1 he).1)
    have hee0 : e = 0 := by simp [he0, hd0]
    exact Or.inl ⟨by simp [ha0, hd0], by simp [hbe0, hee0]⟩
  · have hcar_a : carry a b = (a + b) * ((a * b) ^ 2 - (a + b) ^ 2 * (a * b)) := by
      unfold carry; ring
    have hcar_d : carry d e = (a + b) * ((d * e) ^ 2 - (a + b) ^ 2 * (d * e)) := by
      unfold carry; rw [h1]; ring
    have hfac : (a + b) * (a * b - d * e) * (a * b + d * e - (a + b) ^ 2) = 0 := by
      rw [hcar_a, hcar_d] at h2
      linear_combination h2
    rcases mul_eq_zero.1 hfac with hfac1 | hsum_eq
    · rcases mul_eq_zero.1 hfac1 with h | ht
      · exact False.elim (hs h)
      · have hp : a * b = d * e := sub_eq_zero.1 ht
        have hroot : (a - d) * (a - e) = 0 := by linear_combination a * h1 - hp
        rcases mul_eq_zero.1 hroot with h' | h'
        · obtain rfl := sub_eq_zero.1 h'
          have hbe : b = e := by linear_combination h1
          exact Or.inl ⟨⟨rfl, rfl⟩, by simp [hbe]⟩
        · obtain rfl := sub_eq_zero.1 h'
          have hbd : b = d := by linear_combination h1
          exact Or.inr (Or.inl ⟨⟨rfl, rfl⟩, by simp [hbd]⟩)
    · have hsq : a ^ 2 + b ^ 2 + d ^ 2 + e ^ 2 = 0 := by
        linear_combination -2 * hsum_eq - (a + b + d + e) * h1
      have hφsum : φ (a ^ 2) + φ (b ^ 2) + φ (d ^ 2) + φ (e ^ 2) = 0 := by
        have := congrArg φ hsq
        simpa [map_add, map_zero] using this
      have h2ab : (2 : ZMod 5) • (φ (a ^ 2) + φ (b ^ 2)) = 0 := by
        rw [two_smul]
        calc φ (a ^ 2) + φ (b ^ 2) + (φ (a ^ 2) + φ (b ^ 2))
            = φ (a ^ 2) + φ (b ^ 2) + (φ (d ^ 2) + φ (e ^ 2)) := by rw [h3]
          _ = φ (a ^ 2) + φ (b ^ 2) + φ (d ^ 2) + φ (e ^ 2) := by abel
          _ = 0 := hφsum
      have hab0 : φ (a ^ 2) + φ (b ^ 2) = 0 := by
        have hinv := congrArg (fun v => (3 : ZMod 5) • v) h2ab
        simpa [smul_smul, show (3 : ZMod 5) * 2 = 1 by decide] using hinv
      have hde0 : φ (d ^ 2) + φ (e ^ 2) = 0 := by rwa [← h3]
      rcases hpa with hpa0 | hpaH <;> rcases hpb with hpb0 | hpbH
      · -- Both `a = 0` and `b = 0`, contradicting `hs : a + b ≠ 0`.
        have ha0 : a = 0 := ha'.resolve_right (fun h => h0 (hpa0 ▸ h))
        have hb0 : b = 0 := hb'.resolve_right (fun h => h0 (hpb0 ▸ h))
        exact False.elim (hs (by simp [ha0, hb0]))
      · rw [hpa0, zero_add] at hab0
        exact False.elim (h0 (hab0 ▸ hpbH))
      · rw [hpb0, add_zero] at hab0
        exact False.elim (h0 (hab0 ▸ hpaH))
      · exact False.elim (hfree _ hpaH _ hpbH hab0)

/-- The matrix linear map `v ↦ (fun j => ∑ i, M j i * v i)`. -/
def matLin {m r : ℕ} (M : Fin r → Fin m → ZMod 5) :
    (Fin m → ZMod 5) →ₗ[ZMod 5] (Fin r → ZMod 5) where
  toFun v j := ∑ i : Fin m, M j i * v i
  map_add' u v := by ext j; simp [mul_add, sum_add_distrib]
  map_smul' c v := by ext j; simp [mul_sum, mul_left_comm]

/-- Every nonzero vector `v : Fin m → ZMod 5` hits every target `w : Fin r → ZMod 5` under
exactly `5 ^ (r * (m - 1))` matrices `M : Fin r → Fin m → ZMod 5` (for `1 ≤ m`). -/
private lemma card_matLin_eq {m r : ℕ} (hm : 1 ≤ m) {v : Fin m → ZMod 5} (hv : v ≠ 0)
    (w : Fin r → ZMod 5) :
    5 ^ r * #{M : Fin r → Fin m → ZMod 5 | matLin M v = w} = 5 ^ (r * m) := by
  have hi0 : ∃ i0 : Fin m, v i0 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  obtain ⟨i0, hi0⟩ := hi0
  -- Bijection between `{M | matLin M v = w}` and `Fin r → {i : Fin m // i ≠ i0} → ZMod 5`.
  let Rest := Fin r → {i : Fin m // i ≠ i0} → ZMod 5
  let fwd : {M : Fin r → Fin m → ZMod 5 // matLin M v = w} → Rest :=
    fun M j i => M.1 j i.1
  have hbij : Function.Bijective fwd := by
    constructor
    · rintro ⟨M1, h1⟩ ⟨M2, h2⟩ heq
      ext j i
      by_cases hi : i = i0
      · rw [hi]
        have eq1 := congrFun h1 j
        have eq2 := congrFun h2 j
        simp only [matLin, LinearMap.coe_mk, AddHom.coe_mk] at eq1 eq2
        rw [← add_sum_erase _ _ (mem_univ i0)] at eq1 eq2
        have hs : ∑ x ∈ univ.erase i0, M1 j x * v x = ∑ x ∈ univ.erase i0, M2 j x * v x := by
          refine sum_congr rfl fun x hx => ?_
          have := congrFun (congrFun heq j) ⟨x, (mem_erase.1 hx).1⟩
          simpa [fwd] using congrArg (· * v x) this
        have hmul : M1 j i0 * v i0 = M2 j i0 * v i0 := by
          rw [hs] at eq1; exact add_right_cancel (eq1.trans eq2.symm)
        exact mul_right_cancel₀ hi0 hmul
      · exact congrFun (congrFun heq j) ⟨i, hi⟩
    · intro R
      let M : Fin r → Fin m → ZMod 5 := fun j i =>
        if h : i = i0 then
          (w j - ∑ x : {k : Fin m // k ≠ i0}, R j x * v x.1) * (v i0)⁻¹
        else R j ⟨i, h⟩
      refine ⟨⟨M, ?_⟩, ?_⟩
      · ext j
        simp only [matLin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← add_sum_erase _ _ (mem_univ i0)]
        have hs : ∑ x ∈ univ.erase i0, M j x * v x =
            ∑ x : {k : Fin m // k ≠ i0}, R j x * v x.1 := by
          refine sum_bij (fun x hx => ⟨x, (mem_erase.1 hx).1⟩) (fun _ _ => mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun ⟨x, hx⟩ _ => ⟨x, mem_erase.2 ⟨hx, mem_univ _⟩, rfl⟩)
            (fun x hx => by simp [M, (mem_erase.1 hx).1])
        rw [hs]
        simp only [M, ↓reduceDIte, mul_assoc, inv_mul_cancel₀ hi0, mul_one, sub_add_cancel]
      · ext j ⟨i, hi⟩
        simp [fwd, M, hi]
  have hcard_eq : #{M : Fin r → Fin m → ZMod 5 | matLin M v = w} = Fintype.card Rest := by
    rw [← Fintype.card_coe]
    have h1 : Fintype.card (univ.filter fun M : Fin r → Fin m → ZMod 5 => matLin M v = w) =
        Fintype.card {M : Fin r → Fin m → ZMod 5 // matLin M v = w} :=
      Fintype.card_congr ⟨fun x => ⟨x.1, (mem_filter.1 x.2).2⟩,
        fun x => ⟨x.1, mem_filter.2 ⟨mem_univ _, x.2⟩⟩, fun _ => rfl, fun _ => rfl⟩
    rw [h1]
    exact Fintype.card_congr (Equiv.ofBijective fwd hbij)
  rw [hcard_eq]
  have hrest : Fintype.card Rest = 5 ^ (r * (m - 1)) := by
    simp only [Rest, Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl,
      Fintype.card_unique, Fintype.card_fin, ← pow_mul]
    rw [mul_comm]
  rw [hrest, ← pow_add]
  congr 1
  calc r + r * (m - 1) = r * (1 + (m - 1)) := by ring
    _ = r * m := by rw [Nat.add_sub_cancel' hm]

/-- Averaging over all `r × m` matrices over `ZMod 5`: for any `H : Finset (Fin m → ZMod 5)` with
`0 ∉ H` (`m ≥ 1`) and any `Hr : Finset (Fin r → ZMod 5)`, there exists a linear map
`φ : (Fin m → ZMod 5) →ₗ[ZMod 5] (Fin r → ZMod 5)` with `5 ^ r * #{v ∈ H | φ v ∈ Hr} ≥ #H * #Hr`. -/
theorem exists_lin_card_mem_ge {m r : ℕ} (hm : 1 ≤ m) (H : Finset (Fin m → ZMod 5))
    (h0 : (0 : Fin m → ZMod 5) ∉ H) (Hr : Finset (Fin r → ZMod 5)) :
    ∃ φ : (Fin m → ZMod 5) →ₗ[ZMod 5] (Fin r → ZMod 5),
      5 ^ r * #(H.filter fun v => φ v ∈ Hr) ≥ #H * #Hr := by
  let Mats := univ (α := Fin r → Fin m → ZMod 5)
  have hMats_card : #Mats = 5 ^ (r * m) := by
    simp [Mats, ZMod.card, Fintype.card_fin, ← pow_mul, mul_comm]
  have hsum : 5 ^ r * ∑ M ∈ Mats, #(H.filter fun v => matLin M v ∈ Hr) = #Mats * (#H * #Hr) := by
    calc 5 ^ r * ∑ M ∈ Mats, #(H.filter fun v => matLin M v ∈ Hr)
        = 5 ^ r * ∑ M ∈ Mats, ∑ v ∈ H, (if matLin M v ∈ Hr then 1 else 0) := by
          congr 1
          exact sum_congr rfl fun M _ => card_filter _ _
      _ = ∑ v ∈ H, 5 ^ r * ∑ M ∈ Mats, (if matLin M v ∈ Hr then 1 else 0) := by
          rw [sum_comm, mul_sum]
      _ = ∑ v ∈ H, ∑ w ∈ Hr, 5 ^ r * #{M : Fin r → Fin m → ZMod 5 | matLin M v = w} := by
          refine sum_congr rfl fun v _ => ?_
          have hinner : ∑ M ∈ Mats, (if matLin M v ∈ Hr then 1 else 0) =
              ∑ w ∈ Hr, #{M : Fin r → Fin m → ZMod 5 | matLin M v = w} := by
            calc ∑ M ∈ Mats, (if matLin M v ∈ Hr then 1 else 0)
                = ∑ M ∈ Mats, ∑ w ∈ Hr, (if matLin M v = w then 1 else 0) := by
                  refine sum_congr rfl fun M _ => ?_
                  simp
              _ = ∑ w ∈ Hr, ∑ M ∈ Mats, (if matLin M v = w then 1 else 0) := sum_comm
              _ = ∑ w ∈ Hr, #{M : Fin r → Fin m → ZMod 5 | matLin M v = w} :=
                  sum_congr rfl fun w _ => (card_filter _ _).symm
          rw [hinner, mul_sum]
      _ = ∑ v ∈ H, ∑ _w ∈ Hr, #Mats := by
          refine sum_congr rfl fun v hv => sum_congr rfl fun w _ => ?_
          rw [hMats_card]
          exact card_matLin_eq hm (fun hz => h0 (hz ▸ hv)) w
      _ = #Mats * (#H * #Hr) := by
          simp [sum_const]; ring
  have hne : Mats.Nonempty := ⟨0, mem_univ _⟩
  obtain ⟨M, _, hMmax⟩ := exists_max_image Mats (fun M => #(H.filter fun v => matLin M v ∈ Hr)) hne
  refine ⟨matLin M, ?_⟩
  have hle : ∑ M' ∈ Mats, #(H.filter fun v => matLin M' v ∈ Hr) ≤
      #Mats * #(H.filter fun v => matLin M v ∈ Hr) := by
    calc ∑ M' ∈ Mats, #(H.filter fun v => matLin M' v ∈ Hr)
        ≤ ∑ _M' ∈ Mats, #(H.filter fun v => matLin M v ∈ Hr) :=
          sum_le_sum fun M' hM' => hMmax M' hM'
      _ = #Mats * #(H.filter fun v => matLin M v ∈ Hr) := by simp [sum_const]
  have hmul_le : #Mats * (#H * #Hr) ≤ #Mats * (5 ^ r * #(H.filter fun v => matLin M v ∈ Hr)) := by
    rw [← hsum]
    calc 5 ^ r * ∑ M' ∈ Mats, #(H.filter fun v => matLin M' v ∈ Hr)
        ≤ 5 ^ r * (#Mats * #(H.filter fun v => matLin M v ∈ Hr)) := Nat.mul_le_mul_left _ hle
      _ = #Mats * (5 ^ r * #(H.filter fun v => matLin M v ∈ Hr)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul_le (card_pos.2 hne)

/-- **Uniform paired Sidon bound in `WittFive F × (Fin r → ZMod 5)`:** for every finite field `F`
of characteristic `5` with `Fintype.card F = 5 ^ m` (`m ≥ 1`) and every `r : ℕ`, there exists a
Babai–Sós Sidon set `S` with `4 * 5 ^ r * #S ≥ (5 ^ r - 1) * 5 ^ m`. -/
theorem exists_isBabaiSosSidon_paired_bound {F : Type*} [Field F] [CharP F 5] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 5) F] {m r : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card F = 5 ^ m) :
    ∃ S : Finset (WittFive F × (Fin r → ZMod 5)), S.IsBabaiSosSidon ∧
      4 * 5 ^ r * #S ≥ (5 ^ r - 1) * 5 ^ m := by
  have hfin : Module.finrank (ZMod 5) F = m := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 5) (V := F)
    rw [ZMod.card, hcard] at hc
    exact Nat.pow_right_injective (by norm_num) hc.symm
  let e : F ≃ₗ[ZMod 5] (Fin m → ZMod 5) :=
    (Module.finBasisOfFinrankEq (ZMod 5) F hfin).equivFun
  have hsq_inj : Set.InjOn (fun x : F => x ^ 2) ((half F).erase 0 : Set F) := by
    intro x hx y hy hxy
    have hfac : (x - y) * (x + y) = 0 := by linear_combination hxy
    rcases mul_eq_zero.1 hfac with h | h
    · exact sub_eq_zero.1 h
    · have hnx : -x = y := by linear_combination -h
      have hx0 := eq_zero_of_mem_half_of_neg_mem_half (mem_erase.1 hx).2
        (hnx ▸ (mem_erase.1 hy).2)
      exact False.elim ((mem_erase.1 hx).1 hx0)
  let H : Finset (Fin m → ZMod 5) := ((half F).erase 0).image fun x => e (x ^ 2)
  have h0H : (0 : Fin m → ZMod 5) ∉ H := by
    simp only [H, mem_image, mem_erase, not_exists, not_and]
    rintro x hx0 hsq
    have hpow : x ^ 2 = 0 := e.injective (by rwa [map_zero])
    exact hx0.1 (eq_zero_of_pow_eq_zero hpow)
  obtain ⟨ψ, hψ⟩ := exists_lin_card_mem_ge hm H h0H (halfPos r)
  let φ : F →ₗ[ZMod 5] (Fin r → ZMod 5) := ψ.comp e.toLinearMap
  let S0 : Finset F := (half F).filter fun x => x = 0 ∨ φ (x ^ 2) ∈ halfPos r
  refine ⟨S0.image (pairedLift φ),
    isBabaiSosSidon_teichmullerPaired φ (halfPos r) (zero_not_mem_halfPos r)
      (fun _ hu _ hv => add_ne_zero_of_mem_halfPos hu hv), ?_⟩
  rw [card_image_of_injective _ (pairedLift_injective φ)]
  have h0_half : (0 : F) ∈ half F := by simp [mem_half]
  let A : Finset (Fin m → ZMod 5) := H.filter fun v => ψ v ∈ halfPos r
  have hS0_sub : S0.erase 0 = ((half F).erase 0).filter fun x => e (x ^ 2) ∈ A := by
    ext x
    simp only [S0, A, H, mem_erase, mem_filter, mem_image, φ, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨hx0, hxh, hmem⟩
      refine ⟨⟨hx0, hxh⟩, ⟨x, ⟨hx0, hxh⟩, rfl⟩, hmem.resolve_left hx0⟩
    · rintro ⟨⟨hx0, hxh⟩, _, hmem⟩
      exact ⟨hx0, hxh, Or.inr hmem⟩
  have hA_eq : (S0.erase 0).image (fun x => e (x ^ 2)) = A := by
    ext v
    simp only [hS0_sub, mem_image, mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hv⟩, rfl⟩; exact hv
    · intro hv
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_filter.1 hv).1
      exact ⟨x, ⟨hx, hv⟩, rfl⟩
  have hS0_card : #S0 = 1 + #A := by
    have h0S0 : (0 : F) ∈ S0 := mem_filter.2 ⟨h0_half, Or.inl rfl⟩
    have he_inj : Set.InjOn (fun x : F => e (x ^ 2)) ((S0.erase 0) : Set F) := by
      intro x hx y hy hxy
      have hx' : x ∈ (half F).erase 0 := mem_erase.2 ⟨(mem_erase.1 hx).1, (mem_filter.1 (mem_erase.1 hx).2).1⟩
      have hy' : y ∈ (half F).erase 0 := mem_erase.2 ⟨(mem_erase.1 hy).1, (mem_filter.1 (mem_erase.1 hy).2).1⟩
      exact hsq_inj hx' hy' (e.injective hxy)
    have hcard_er : #(S0.erase 0) = #A := by
      rw [← hA_eq]
      exact (card_image_of_injOn he_inj).symm
    rw [← card_erase_add_one h0S0, hcard_er, add_comm]
  have hH_card : 2 * #H = 5 ^ m - 1 := by
    have he_inj : Set.InjOn (fun x : F => e (x ^ 2)) ((half F).erase 0 : Set F) :=
      fun x hx y hy hxy => hsq_inj hx hy (e.injective hxy)
    rw [card_image_of_injOn he_inj, two_mul_card_half_erase_zero, hcard]
  have hHr_card : 2 * #(halfPos r) = 5 ^ r - 1 := two_mul_card_halfPos r
  have hprod : 4 * (5 ^ r * #A) ≥ (5 ^ m - 1) * (5 ^ r - 1) := by
    calc (5 ^ m - 1) * (5 ^ r - 1)
        = (2 * #H) * (2 * #(halfPos r)) := by rw [hH_card, hHr_card]
      _ = 4 * (#H * #(halfPos r)) := by ring
      _ ≤ 4 * (5 ^ r * #A) := Nat.mul_le_mul_left 4 hψ
  rw [hS0_card]
  have h5m : 1 ≤ 5 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have h5r : 1 ≤ 5 ^ r := Nat.one_le_pow _ _ (by norm_num)
  calc (5 ^ r - 1) * 5 ^ m
      ≤ (5 ^ m - 1) * (5 ^ r - 1) + 4 * 5 ^ r := by
        have h : (5 ^ r - 1) * 5 ^ m = (5 ^ m - 1) * (5 ^ r - 1) + (5 ^ r - 1) := by
          zify [h5m, h5r]; ring
        omega
    _ ≤ 4 * (5 ^ r * #A) + 4 * 5 ^ r := Nat.add_le_add_right hprod _
    _ = 4 * 5 ^ r * (1 + #A) := by ring

end WittFive

namespace Finset

/-- **Uniform paired Sidon bound in `(ℤ / 25) ^ m × (ℤ / 5) ^ r`:** for every `m ≥ 1` and `r : ℕ`,
there is a Babai–Sós Sidon set `S` with `4 * 5 ^ r * #S ≥ (5 ^ r - 1) * 5 ^ m`. -/
theorem exists_isBabaiSosSidon_pi_zmod_twentyfive_prod_pow_five (m r : ℕ) (hm : 1 ≤ m) :
    ∃ S : Finset ((Fin m → ZMod 25) × (Fin r → ZMod 5)), S.IsBabaiSosSidon ∧
      4 * 5 ^ r * #S ≥ (5 ^ r - 1) * 5 ^ m := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let F := GaloisField 5 m
  have : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 5 ^ m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 5 m (by omega)]
  obtain ⟨S, hS, hbound⟩ := WittFive.exists_isBabaiSosSidon_paired_bound (F := F) (r := r) hm hcard
  let e : WittFive F × (Fin r → ZMod 5) ≃+ (Fin m → ZMod 25) × (Fin r → ZMod 5) :=
    AddEquiv.prodCongr
      (WittFive.addEquivPiZModTwentyFive (F := F) (GaloisField.finrank 5 (by omega))).symm
      (AddEquiv.refl _)
  refine ⟨S.image e, hS.image_of_injective e e.injective, ?_⟩
  rwa [card_image_of_injective _ e.injective]

/-- **`(ℤ / 25) ^ m × (ℤ / 5) ^ 3` has a Babai–Sós Sidon set with `125 * #S ≥ 31 * 5 ^ m`**
(`≥ 0.0222 √n`, more than twice Green's `0.01`). -/
theorem exists_isBabaiSosSidon_pi_zmod_twentyfive_prod_five_cube (m : ℕ) (hm : 1 ≤ m) :
    ∃ S : Finset ((Fin m → ZMod 25) × (Fin 3 → ZMod 5)), S.IsBabaiSosSidon ∧
      125 * #S ≥ 31 * 5 ^ m := by
  obtain ⟨S, hS, hbound⟩ := exists_isBabaiSosSidon_pi_zmod_twentyfive_prod_pow_five m 3 hm
  refine ⟨S, hS, ?_⟩
  norm_num at hbound
  omega

end Finset
