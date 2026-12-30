module

public import MusicConjectures.Chords.SidonClocksOfTwentyFive

/-!
# Tighter `0.12 √n` (asymptotically `0.125 √n`) Sidon sets in `(ℤ / 25) ^ m`

`MusicConjectures/Chords/SidonClocksOfTwentyFive.lean` proves that any single nonzero trace slice
`S_c = {⟨x, 0⟩ : x ∈ half F, Algebra.trace (ZMod 5) F (x ^ 2) = c}` is a Babai–Sós (and strict)
Sidon set in `WittFive F ≃+ (Fin m → ZMod 25)` of size at least `0.08 √n` (asymptotically
`(0.1 - o(1)) √n`).

The algebraic proof uses only that `x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 ≠ 0` for all
`x₁, x₂, x₃, x₄` in the set (and `0` is excluded). That means **any** 4-sum-free subset
`A ⊆ F \ {0}` (meaning `a + b + c + d ≠ 0` for all `a, b, c, d ∈ A`, with repeats allowed) yields
a Babai–Sós Sidon set `{(x, 0) : x ∈ half F, x ^ 2 ∈ A}` in `WittFive F`.

In `ZMod 5`, the maximum 4-sum-free subset has size `1` (density `1 / 5 = 0.20`). In higher
dimension `V = (ZMod 5) ^ m`, the lexicographic cone of vectors whose first nonzero coordinate is
`1` is 4-sum-free of size `(5 ^ m - 1) / 4` (density approaching `1 / 4 = 0.25`, which is tight up
to `1` element since `2 |A| - 1 ≤ |A + A| ≤ (|V| - 1) / 2`).

For an arbitrary finite subset `H ⊆ V \ {0}` (here the `(q - 1) / 2` nonzero squares in `𝔽_{5^m}`),
a short strong-induction hyperplane-slicing argument finds a 4-sum-free subset `A ⊆ H` with
`4 * #A ≥ #H`:
- pick a nonzero coordinate functional `φ` that does not vanish identically on `H`;
- take the largest nonzero fiber `H_c` (`c ∈ {1, 2, 3, 4}`), which has `4 * #H_c ≥ #H - #H_0`;
- recurse on `H_0 = {y ∈ H : φ y = 0}` to obtain `S_0`, and set `A = H_c ∪ S_0`.

Taking `S = {(x, 0) : x ∈ half F, x ^ 2 ∈ A}` yields:
* `8 * #S + 1 ≥ 5 ^ m` (`|S| ≥ (0.125 - o(1)) √n`) for **every** `m ≥ 1`, and
* `25 * #S ≥ 3 * 5 ^ m` (`|S| ≥ 0.12 √n`) for **every** `m ≥ 1` (improving `0.08` by `50%`).

In particular, since `(3 / 25) / √144 = 0.01` and `125 ≤ 144`, this also extends Green's
Problem 31 to index-`≤ 144` subquotients isomorphic to `(ℤ / 25) ^ m`, including
`(ℤ / 25) ^ m × (ℤ / 5) ^ 3` for every `m ≥ 1`.

## Sources

* `MusicConjectures/Chords/SidonClocksOfTwentyFive.lean` (PR #299, `WittFive` and trace slices).
* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114.
* B. Green, *100 open problems*, problem 31.
-/

@[expose] public section

open Finset

namespace WittFive

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- If `c ≠ 0` in `ZMod 5` and four elements of `{0, c}` sum to `0`, then all four are `0`. -/
private lemma eq_zero_of_four_sum_zero_mem_pair {c w x y z : ZMod 5} (hc : c ≠ 0)
    (hw : w = 0 ∨ w = c) (hx : x = 0 ∨ x = c) (hy : y = 0 ∨ y = c) (hz : z = 0 ∨ z = c)
    (hsum : w + x + y + z = 0) : w = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0 := by
  have h1 : c ≠ 0 := hc
  have h2 : (2 : ZMod 5) * c ≠ 0 := mul_ne_zero (by decide) hc
  have h3 : (3 : ZMod 5) * c ≠ 0 := mul_ne_zero (by decide) hc
  have h4 : (4 : ZMod 5) * c ≠ 0 := mul_ne_zero (by decide) hc
  rcases hw with rfl | hw <;> rcases hx with rfl | hx <;>
    rcases hy with rfl | hy <;> rcases hz with rfl | hz
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · subst hz; exact False.elim (h1 (by linear_combination hsum))
  · subst hy; exact False.elim (h1 (by linear_combination hsum))
  · subst hy hz; exact False.elim (h2 (by linear_combination hsum))
  · subst hx; exact False.elim (h1 (by linear_combination hsum))
  · subst hx hz; exact False.elim (h2 (by linear_combination hsum))
  · subst hx hy; exact False.elim (h2 (by linear_combination hsum))
  · subst hx hy hz; exact False.elim (h3 (by linear_combination hsum))
  · subst hw; exact False.elim (h1 (by linear_combination hsum))
  · subst hw hz; exact False.elim (h2 (by linear_combination hsum))
  · subst hw hy; exact False.elim (h2 (by linear_combination hsum))
  · subst hw hy hz; exact False.elim (h3 (by linear_combination hsum))
  · subst hw hx; exact False.elim (h2 (by linear_combination hsum))
  · subst hw hx hz; exact False.elim (h3 (by linear_combination hsum))
  · subst hw hx hy; exact False.elim (h3 (by linear_combination hsum))
  · subst hw hx hy hz; exact False.elim (h4 (by linear_combination hsum))

/-- Any finite subset `H` of a finite-dimensional `ZMod 5`-vector space not containing `0`
contains a 4-sum-free subset `A ⊆ H` with `4 * #A ≥ #H`. -/
theorem exists_fourSumFree_subset_zmod_five {V : Type*} [AddCommGroup V] [Module (ZMod 5) V]
    [Module.Finite (ZMod 5) V] [DecidableEq V] (H : Finset V) (h0 : (0 : V) ∉ H) :
    ∃ A ⊆ H, 4 * #A ≥ #H ∧ ∀ a ∈ A, ∀ b ∈ A, ∀ d ∈ A, ∀ e ∈ A, a + b + d + e ≠ 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  induction hcard : #H using Nat.strong_induction_on generalizing H with
  | ind n ih =>
    by_cases hne : H.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
      let bas := Module.finBasis (ZMod 5) V
      have hi : ∃ i, bas.coord i x ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hx0
        have hrepr : bas.repr x = 0 := by
          ext i
          exact hall i
        exact bas.repr.injective (by simpa using hrepr)
      obtain ⟨i, hi⟩ := hi
      let φ : V →ₗ[ZMod 5] ZMod 5 := bas.coord i
      let H0 : Finset V := H.filter fun y => φ y = 0
      have hH0_sub : H0 ⊆ H := filter_subset _ _
      have hH0_lt : #H0 < n := by
        rw [← hcard]
        exact card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hH0_sub, fun heq => by
          have : x ∈ H0 := heq ▸ hx
          exact hi (mem_filter.1 this).2⟩)
      obtain ⟨S0, hS0_sub, hS0_card, hS0_free⟩ :=
        ih #H0 hH0_lt H0 (fun h => h0 (hH0_sub h)) rfl
      let nz : Finset (ZMod 5) := univ.erase 0
      have hnz_card : #nz = 4 := by
        rw [card_erase_of_mem (mem_univ (0 : ZMod 5)), card_univ, ZMod.card]
      let Hc : ZMod 5 → Finset V := fun c => H.filter fun y => φ y = c
      have hpart : ∑ c ∈ nz, #(Hc c) = #(H \ H0) := by
        have hbiU : nz.biUnion Hc = H \ H0 := by
          ext y
          simp only [mem_biUnion, mem_sdiff, nz, Hc, H0, mem_erase, mem_univ, and_true, mem_filter]
          constructor
          · rintro ⟨c, hc0, hy, hfy⟩
            exact ⟨hy, fun ⟨_, h0'⟩ => hc0 (hfy.symm.trans h0')⟩
          · rintro ⟨hy, hnot⟩
            refine ⟨φ y, fun h0' => hnot ⟨hy, h0'⟩, hy, rfl⟩
        have hpd : (nz : Set (ZMod 5)).PairwiseDisjoint Hc := by
          intro c₁ _ c₂ _ hne'
          dsimp only [Function.onFun]
          rw [disjoint_left]
          intro y hy₁ hy₂
          exact hne' ((mem_filter.1 hy₁).2.symm.trans (mem_filter.1 hy₂).2)
        rw [← card_biUnion hpd, hbiU]
      have hnz_ne : nz.Nonempty := ⟨1, mem_erase.2 ⟨one_ne_zero, mem_univ _⟩⟩
      obtain ⟨c, hc_mem, hc_max⟩ := exists_max_image nz (fun c => #(Hc c)) hnz_ne
      have hc0 : c ≠ 0 := (mem_erase.1 hc_mem).1
      have hHc_card : 4 * #(Hc c) ≥ #(H \ H0) := by
        have hsum_le : ∑ c' ∈ nz, #(Hc c') ≤ ∑ _c' ∈ nz, #(Hc c) :=
          sum_le_sum fun c' hc' => hc_max c' hc'
        rw [sum_const, hnz_card, smul_eq_mul, hpart] at hsum_le
        exact hsum_le
      have hdisj : Disjoint (Hc c) S0 := by
        rw [disjoint_left]
        intro y hy₁ hy₂
        have hf1 : φ y = c := (mem_filter.1 hy₁).2
        have hf2 : φ y = 0 := (mem_filter.1 (hS0_sub hy₂)).2
        exact hc0 (hf1.symm.trans hf2)
      refine ⟨Hc c ∪ S0, union_subset (filter_subset _ _) (hS0_sub.trans hH0_sub), ?_, ?_⟩
      · rw [card_union_of_disjoint hdisj]
        have hsdiff : #(H \ H0) + #H0 = #H := card_sdiff_add_card_eq_card hH0_sub
        omega
      · intro a ha b hb d hd e he hsum
        have hmem_pair : ∀ y ∈ Hc c ∪ S0, φ y = 0 ∨ φ y = c := by
          intro y hy
          rcases mem_union.1 hy with hy | hy
          · exact Or.inr (mem_filter.1 hy).2
          · exact Or.inl (mem_filter.1 (hS0_sub hy)).2
        have hfsum : φ a + φ b + φ d + φ e = 0 := by
          have := congrArg φ hsum
          simpa [map_add, map_zero] using this
        obtain ⟨hfa, hfb, hfd, hfe⟩ := eq_zero_of_four_sum_zero_mem_pair hc0
          (hmem_pair a ha) (hmem_pair b hb) (hmem_pair d hd) (hmem_pair e he) hfsum
        have hmem_S0 : ∀ y ∈ Hc c ∪ S0, φ y = 0 → y ∈ S0 := by
          intro y hy hfy
          rcases mem_union.1 hy with hy | hy
          · exact False.elim (hc0 ((mem_filter.1 hy).2.symm.trans hfy))
          · exact hy
        exact hS0_free a (hmem_S0 a ha hfa) b (hmem_S0 b hb hfb)
          d (hmem_S0 d hd hfd) e (hmem_S0 e he hfe) hsum
    · rw [not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, Subset.rfl, by simp [← hcard], by simp⟩

section FourSumFreeSet

variable {F : Type*} [Field F] [CharP F 5] [Fintype F] [DecidableEq F]

/-- Given any 4-sum-free subset `A ⊆ F` with `0 ∉ A`, the Teichmüller lifts of
`{x ∈ half F : x ^ 2 ∈ A}` form a Babai–Sós (and strict) Sidon set in `WittFive F`. -/
theorem isBabaiSosSidon_teichmullerOfFourSumFree (A : Finset F) (h0 : (0 : F) ∉ A)
    (hA : ∀ a ∈ A, ∀ b ∈ A, ∀ d ∈ A, ∀ e ∈ A, a + b + d + e ≠ 0) :
    (((half F).filter fun x => x ^ 2 ∈ A).image teichmuller).IsBabaiSosSidon := by
  simp only [IsBabaiSosSidon, forall_mem_image, teichmuller_add_teichmuller, WittFive.mk.injEq]
  intro a ha b hb d hd e he ⟨h1, h2⟩
  have hsqa : a ^ 2 ∈ A := (mem_filter.1 ha).2
  have hsqb : b ^ 2 ∈ A := (mem_filter.1 hb).2
  have hsqd : d ^ 2 ∈ A := (mem_filter.1 hd).2
  have hsqe : e ^ 2 ∈ A := (mem_filter.1 he).2
  have ha_half : a ∈ half F := (mem_filter.1 ha).1
  have hb_half : b ∈ half F := (mem_filter.1 hb).1
  have ha0 : a ≠ 0 := fun hz => h0 (by simpa [hz] using hsqa)
  have hs0 : a + b ≠ 0 := by
    intro hs
    have hnb : -a = b := by linear_combination -hs
    exact ha0 (eq_zero_of_mem_half_of_neg_mem_half ha_half (hnb ▸ hb_half))
  have hcar_a : carry a b = (a + b) * ((a * b) ^ 2 - (a + b) ^ 2 * (a * b)) := by
    unfold carry; ring
  have hcar_d : carry d e = (a + b) * ((d * e) ^ 2 - (a + b) ^ 2 * (d * e)) := by
    unfold carry; rw [h1]; ring
  have hfac : (a + b) * (a * b - d * e) * (a * b + d * e - (a + b) ^ 2) = 0 := by
    rw [hcar_a, hcar_d] at h2
    linear_combination h2
  rcases mul_eq_zero.1 hfac with hfac1 | hsum_eq
  · rcases mul_eq_zero.1 hfac1 with h | ht
    · exact False.elim (hs0 h)
    · have hp : a * b = d * e := sub_eq_zero.1 ht
      have hroot : (a - d) * (a - e) = 0 := by linear_combination a * h1 - hp
      rcases mul_eq_zero.1 hroot with h' | h'
      · obtain rfl := sub_eq_zero.1 h'
        exact .inl ⟨rfl, congrArg teichmuller (by linear_combination h1)⟩
      · obtain rfl := sub_eq_zero.1 h'
        exact .inr (.inl ⟨rfl, congrArg teichmuller (by linear_combination h1)⟩)
  · have hsq : a ^ 2 + b ^ 2 + d ^ 2 + e ^ 2 = 0 := by
      linear_combination -2 * hsum_eq - (a + b + d + e) * h1
    exact False.elim (hA (a ^ 2) hsqa (b ^ 2) hsqb (d ^ 2) hsqd (e ^ 2) hsqe hsq)

/-- The nonzero elements of `half F` have cardinality `(Fintype.card F - 1) / 2`. -/
theorem two_mul_card_half_erase_zero :
    2 * #((half F).erase 0) = Fintype.card F - 1 := by
  let S := (half F).erase 0
  let K := S.map (Equiv.neg F).toEmbedding
  have hK : ∀ x, x ∈ K ↔ -x ∈ S := fun x => by simp [K, mem_map_equiv]
  have hdisj : Disjoint S K := by
    rw [disjoint_left]
    intro x hx hx'
    rw [hK] at hx'
    have hx0 : x = 0 :=
      eq_zero_of_mem_half_of_neg_mem_half (mem_erase.1 hx).2 (mem_erase.1 hx').2
    exact (mem_erase.1 hx).1 hx0
  have hunion : S ∪ K = univ.erase 0 := by
    ext x
    simp only [mem_union, hK, mem_erase, mem_univ, and_true, S]
    constructor
    · rintro (⟨hx0, _⟩ | ⟨hnx0, _⟩)
      · exact hx0
      · exact fun hx0 => hnx0 (by simp [hx0])
    · intro hx0
      rcases le_total (Fintype.equivFin F x) (Fintype.equivFin F (-x)) with hle | hle
      · exact Or.inl ⟨hx0, mem_half.2 hle⟩
      · exact Or.inr ⟨neg_ne_zero.2 hx0, by simpa [mem_half] using hle⟩
  have hcard := card_union_of_disjoint hdisj
  rw [hunion, card_map, card_erase_of_mem (mem_univ (0 : F)), card_univ] at hcard
  change Fintype.card F - 1 = #((half F).erase 0) + #((half F).erase 0) at hcard
  omega

/-- **Optimal 4-sum-free lift bound in `WittFive F`:** for every finite field `F` of
characteristic `5`, `WittFive F` contains a Babai–Sós Sidon set `S` with
`8 * #S + 1 ≥ Fintype.card F`. -/
theorem exists_isBabaiSosSidon_teichmullerFourSumFree_bound [Algebra (ZMod 5) F] :
    ∃ S : Finset (WittFive F), S.IsBabaiSosSidon ∧ 8 * #S + 1 ≥ Fintype.card F := by
  have hsq_inj : Set.InjOn (fun x : F => x ^ 2) ((half F).erase 0 : Set F) := by
    intro x hx y hy hxy
    have hfac : (x - y) * (x + y) = 0 := by linear_combination hxy
    rcases mul_eq_zero.1 hfac with h | h
    · exact sub_eq_zero.1 h
    · have hnx : -x = y := by linear_combination -h
      have hx0 := eq_zero_of_mem_half_of_neg_mem_half (mem_erase.1 hx).2
        (hnx ▸ (mem_erase.1 hy).2)
      exact False.elim ((mem_erase.1 hx).1 hx0)
  let H : Finset F := ((half F).erase 0).image fun x => x ^ 2
  have h0 : (0 : F) ∉ H := by
    simp only [H, mem_image, mem_erase, not_exists, not_and]
    rintro x hx0 hsq
    exact hx0.1 (eq_zero_of_pow_eq_zero hsq)
  obtain ⟨A, hA_sub, hA_card, hA_free⟩ := exists_fourSumFree_subset_zmod_five H h0
  let S₀ : Finset F := (half F).filter fun x => x ^ 2 ∈ A
  refine ⟨S₀.image teichmuller, isBabaiSosSidon_teichmullerOfFourSumFree A
    (fun h => h0 (hA_sub h)) hA_free, ?_⟩
  rw [card_image_of_injective _ teichmuller_injective]
  have hS0_eq : S₀.image (fun x => x ^ 2) = A := by
    ext y
    simp only [S₀, mem_image, mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hxy⟩, rfl⟩
      exact hxy
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (hA_sub hy)
      exact ⟨x, ⟨(mem_erase.1 hx).2, hy⟩, rfl⟩
  have hS0_card : #S₀ = #A := by
    rw [← hS0_eq]
    exact (card_image_of_injOn (hsq_inj.mono fun x hx =>
      mem_erase.2 ⟨fun hz => h0 (hA_sub (by simpa [hz] using (mem_filter.1 hx).2)),
        (mem_filter.1 hx).1⟩)).symm
  have hH_card : 2 * #H = Fintype.card F - 1 := by
    rw [card_image_of_injOn hsq_inj]
    exact two_mul_card_half_erase_zero
  have hFpos : 1 ≤ Fintype.card F := Fintype.card_pos
  omega

end FourSumFreeSet

end WittFive

namespace Finset

/-- **`(ℤ / 25) ^ m` has a Babai–Sós Sidon set `S` with `8 * #S + 1 ≥ 5 ^ m` for every `m ≥ 1`**
(asymptotically `(0.125 - o(1)) √n`). -/
theorem exists_isBabaiSosSidon_pi_zmod_twentyfive_cone_exact (m : ℕ) (hm : 1 ≤ m) :
    ∃ S : Finset (Fin m → ZMod 25), S.IsBabaiSosSidon ∧ 8 * #S + 1 ≥ 5 ^ m := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let F := GaloisField 5 m
  have : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 5 ^ m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 5 m (by omega)]
  obtain ⟨S, hS, hbound⟩ := WittFive.exists_isBabaiSosSidon_teichmullerFourSumFree_bound (F := F)
  let e := WittFive.addEquivPiZModTwentyFive (F := F) (GaloisField.finrank 5 (by omega))
  refine ⟨S.image e.symm, hS.image_of_injective e.symm e.symm.injective, ?_⟩
  rw [card_image_of_injective _ e.symm.injective]
  rwa [hcard] at hbound

/-- **`(ℤ / 25) ^ m` has a Babai–Sós Sidon set of size at least `0.12 √n` for every `m ≥ 1`.**
This improves `exists_isBabaiSosSidon_pi_zmod_twentyfive` (`0.08 √n`) by `50%` and yields
Green's constant `0.01` up to index `144` (covering `(ℤ / 25) ^ m × (ℤ / 5) ^ 3`). -/
theorem exists_isBabaiSosSidon_pi_zmod_twentyfive_cone (m : ℕ) (hm : 1 ≤ m) :
    ∃ S : Finset (Fin m → ZMod 25), S.IsBabaiSosSidon ∧ 25 * #S ≥ 3 * 5 ^ m := by
  obtain ⟨S, hS, hbound⟩ := exists_isBabaiSosSidon_pi_zmod_twentyfive_cone_exact m hm
  refine ⟨S, hS, ?_⟩
  by_cases hm1 : m = 1
  · subst hm1
    omega
  · have h25 : 25 ≤ 5 ^ m := by
      calc 25 = 5 ^ 2 := by norm_num
        _ ≤ 5 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

end Finset
