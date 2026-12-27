module

public import Mathlib.GroupTheory.IndexNormal
public import MusicConjectures.Paths.FairOrderPQCycles

/-!
# Fair traversals for the non-abelian groups of order `pq`

Gillibert's question (`notes/problems/gillibert-fair-traversal.md`, "Groups of order pq") for a
non-abelian group `G` of order `p q`, `q < p` primes, `q ≠ 2` (then `q` divides `p - 1`, and `G`
is `ℤ/p ⋊ ℤ/q`; the case `q = 2` is the dihedral group of `FairDihedral.lean`).

**Theorem** (`fair_order_pq`). If the elements of order `q` of `S` do not all lie in one subgroup
of order `q`, the Cayley graph `mulCayley S` has a nonempty list of Hamiltonian paths using every
edge equally often. The elements of order `q` are those outside the normal subgroup `N` of order
`p`. Two of them in different subgroups of order `q` generate `G`, so the hypothesis contains that
`S` generates `G`. The remaining generating sets (all the generators outside `N` in one subgroup
of order `q`, and one at least in `N`) are treated in `FairOrderThreePrime.lean`: settled for
`q = 3`, open in general for `q ≥ 5` (`FairOrderPQSmall.lean`: settled for `p q < 2000`).

No model of `G` is chosen: the proof works with a map `φ` onto `ℤ/q` of kernel `N` (`IsPQ`), which
every such group has (`exists_isPQ`).

The proof is by duality (`fair_of_dual`), in place of the explicit weights of the note: let `F` be
a weighting of the colours whose sum along every Hamiltonian path is at most `0`; then its total
is at most `0` (`sum_nonpos`). Outside `N`, let `d` be the colour where `F` is largest, `s` the
one where it is largest off the subgroup of `d`. The cycle with `q - 2` steps of `d` for two of
`s` gives `(q - 2) F d + 2 F s ≤ 0`, which is enough unless `s` is alone and the subgroup of `d`
is full of generators; then one of these, `e`, is `s` modulo `N`, and the cycle with `q - 1` steps
of `e` for one of `s` closes the gap. The colours in `N` follow from the paths that walk each
coset of `N`.

Ours (no source): the theorem, the statements in Lean and the proofs. The cycles come from the
Factor Group Lemma (D. Witte, J. A. Gallian, Discrete Math. 51 (1984) 293–304, §2.2, p. 294).
-/

@[expose] public section

namespace FairOrderPQ

open Finset FairCayley

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ}
  {φ : G →* Multiplicative (ZMod q)} [hq : Fact q.Prime]

omit [DecidableEq G] in
/-- There is no involution: the order is odd. -/
theorem IsPQ.ne_inv (h : IsPQ p q φ) (hp : p.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) {g : G}
    (hg : g ≠ 1) : g ≠ g⁻¹ := by
  intro he
  have h2 : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one (by
    rw [pow_two]; nth_rw 2 [he]; exact mul_inv_cancel g)
  have h3 : orderOf g ∣ p * q := h.card ▸ orderOf_dvd_card
  have hodd : Odd (p * q) := (hp.odd_of_ne_two hp2).mul (hq.1.odd_of_ne_two hq2)
  have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h2
    (Nat.coprime_two_left.2 hodd)) h3
  exact hg (orderOf_eq_one_iff.1 this)

/-- Colours inside a subgroup `H`, and a set `T` of elements of `H` they avoid: two elements a
colour. -/
theorem two_mul_card_colours (h : IsPQ p q φ) (hp : p.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    {S : Finset G} {A : Finset (Finset G)} (hA : A ⊆ colours S) (H : Subgroup G)
    (hAH : ∀ c ∈ A, ∀ x ∈ c, x ∈ H) (T : Finset G) (hT : ∀ x ∈ T, x ∈ H)
    (hAT : ∀ c ∈ A, ∀ x ∈ c, x ∉ T) : 2 * A.card + T.card ≤ Nat.card H := by
  have hcard : (A.biUnion id).card = 2 * A.card := by
    rw [card_biUnion (t := id) fun x hx y hy hxy =>
        colours_disjoint S x (hA hx) y (hA hy) hxy,
      sum_const_nat (m := 2) (fun c hc => ?_), mul_comm]
    obtain ⟨g, -, hg, rfl⟩ := mem_colours.1 (hA hc)
    exact card_pair (h.ne_inv hp hp2 hq2 hg)
  have hdisj : Disjoint (A.biUnion id) T := by
    rw [disjoint_left]
    intro x hx
    obtain ⟨c, hc, hxc⟩ := mem_biUnion.1 hx
    exact hAT c hc x hxc
  rw [← hcard, ← card_union_of_disjoint hdisj]
  have hsub : ((A.biUnion id ∪ T : Finset G) : Set G) ⊆ (H : Set G) := by
    intro x hx
    rcases mem_union.1 (mem_coe.1 hx) with hx | hx
    · obtain ⟨c, hc, hxc⟩ := mem_biUnion.1 hx
      exact hAH c hc x hxc
    · exact hT x hx
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rwa [Set.ncard_coe_finset, ← Nat.card_coe_set_eq] at this

/-- **The weighting of the colours outside the kernel.** -/
theorem sum_outside_nonpos (h : IsPQ p q φ) (hp : p.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (S : Finset G) (F : Finset G → ℚ) (O : Finset (Finset G)) (hOS : O ⊆ colours S)
    (hO : ∀ c ∈ O, ∀ x ∈ c, φ x ≠ 1) (hne : O.Nonempty)
    (hline : ∀ H : Subgroup G, Nat.card H = q → ∃ c ∈ O, ∃ x ∈ c, x ∉ H)
    (hF2 : ∀ d s, ({d, d⁻¹} : Finset G) ∈ O → ({s, s⁻¹} : Finset G) ∈ O →
      s ∉ Subgroup.zpowers d → ((q : ℚ) - 2) * F {d, d⁻¹} + 2 * F {s, s⁻¹} ≤ 0)
    (hF1 : ∀ d s, ({d, d⁻¹} : Finset G) ∈ O → ({s, s⁻¹} : Finset G) ∈ O → φ s = φ d → s ≠ d →
      ((q : ℚ) - 1) * F {d, d⁻¹} + F {s, s⁻¹} ≤ 0) :
    ∑ c ∈ O, F c ≤ 0 := by
  have hq3 : (3 : ℚ) ≤ q := by
    exact_mod_cast (lt_of_le_of_ne hq.1.two_le hq2.symm : 2 < q)
  obtain ⟨cd, hcd, hmax⟩ := exists_max_image O F hne
  obtain ⟨d, -, hd1, rfl⟩ := mem_colours.1 (hOS hcd)
  have hφd : φ d ≠ 1 := hO _ hcd d (mem_insert_self _ _)
  set A := F {d, d⁻¹}
  rcases le_or_gt A 0 with hA | hA
  · exact sum_nonpos fun c hc => (hmax c hc).trans hA
  have hcardd : Nat.card (Subgroup.zpowers d) = q := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime (h.pow_eq_one hφd) hd1
  classical
  -- `L` on the subgroup of `d`, `B` off it
  set L := O.filter fun c => ∀ x ∈ c, x ∈ Subgroup.zpowers d with hL
  set B := O.filter fun c => ¬ ∀ x ∈ c, x ∈ Subgroup.zpowers d with hB
  have hLO : L ⊆ O := filter_subset _ _
  have hBO : B ⊆ O := filter_subset _ _
  have hsplit : ∑ c ∈ O, F c = ∑ c ∈ L, F c + ∑ c ∈ B, F c :=
    (sum_filter_add_sum_filter_not O _ F).symm
  have hBne : B.Nonempty := by
    obtain ⟨c, hc, x, hx, hxd⟩ := hline _ hcardd
    exact ⟨c, mem_filter.2 ⟨hc, fun hall => hxd (hall x hx)⟩⟩
  obtain ⟨cs, hcs, hmaxs⟩ := exists_max_image B F hBne
  obtain ⟨s, hs, rfl⟩ : ∃ s, s ∉ Subgroup.zpowers d ∧ cs = {s, s⁻¹} := by
    have := (mem_filter.1 hcs).2
    simp only [not_forall] at this
    obtain ⟨x, hx, hxd⟩ := this
    exact ⟨x, hxd, colour_eq (hOS (hBO hcs)) hx⟩
  have i1 := hF2 d s hcd (hBO hcs) hs
  set b := F {s, s⁻¹}
  have hLsum : ∑ c ∈ L, F c ≤ L.card * A := by
    rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun c hc => hmax c (hLO hc)
  have hBsum : ∑ c ∈ B, F c ≤ B.card * b := by
    rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ hmaxs
  have hLH : ∀ c ∈ L, ∀ x ∈ c, x ∈ Subgroup.zpowers d := fun c hc => (mem_filter.1 hc).2
  have hL1 : 2 * L.card + 1 ≤ q := by
    have := two_mul_card_colours h hp hp2 hq2 (hLO.trans hOS) _ hLH {1}
      (by simp [one_mem]) (fun c hc x hx => by
        rw [mem_singleton]; rintro rfl; exact one_notMem_colour (hOS (hLO hc)) hx)
    rwa [hcardd, card_singleton] at this
  have hL1' : 2 * (L.card : ℚ) + 1 ≤ q := by exact_mod_cast hL1
  have hb : b < 0 := by nlinarith
  rw [hsplit]
  rcases Nat.lt_or_ge 1 B.card with hB2 | hB1
  · -- two colours at least off the subgroup of `d`
    have hB2' : (2 : ℚ) ≤ B.card := by exact_mod_cast hB2
    nlinarith [mul_nonneg (sub_nonneg.2 hB2') (neg_pos.2 hb).le,
      mul_le_mul_of_nonneg_right hL1' hA.le]
  -- one colour off the subgroup of `d`
  have hBcard : B.card = 1 := le_antisymm hB1 hBne.card_pos
  rw [hBcard, Nat.cast_one, one_mul] at hBsum
  have hφs : φ s ≠ 1 := hO _ (hBO hcs) s (mem_insert_self _ _)
  obtain ⟨k, -, hk⟩ := exists_pow_eq hφd (φ s)
  have hed : d ^ k ∈ Subgroup.zpowers d := Subgroup.npow_mem_zpowers d k
  rw [← map_pow] at hk
  set e := d ^ k
  have he1 : e ≠ 1 := fun h1 => hφs (by rw [← hk, h1, map_one])
  by_cases heL : ({e, e⁻¹} : Finset G) ∈ L
  · -- the generator `e` is `s` modulo the kernel
    have i2 := hF1 e s (hLO heL) (hBO hcs) hk.symm (fun h' => hs (h' ▸ hed))
    have hLsum' : ∑ c ∈ L, F c ≤ F {e, e⁻¹} + (L.card - 1 : ℚ) * A := by
      rw [← add_sum_erase _ _ heL]
      have : ∑ c ∈ L.erase {e, e⁻¹}, F c ≤ (L.erase {e, e⁻¹}).card * A := by
        rw [← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun c hc => hmax c (hLO (mem_of_mem_erase hc))
      rw [card_erase_of_mem heL, Nat.cast_pred (card_pos.2 ⟨_, heL⟩)] at this
      linarith
    have hx : (L.card - 1 : ℚ) * A ≤ (q - 3) / 2 * A := by
      apply mul_le_mul_of_nonneg_right _ hA.le; linarith
    have h1 : (q - 1 : ℚ) * (F {e, e⁻¹} + (q - 3) / 2 * A + b) ≤ 0 := by nlinarith
    have h2 : F {e, e⁻¹} + (q - 3) / 2 * A + b ≤ 0 := by
      by_contra hcon
      rw [not_le] at hcon
      nlinarith [mul_pos (by linarith : (0 : ℚ) < q - 1) hcon]
    linarith
  · -- a pair of elements of the subgroup of `d` is missing
    have hL3 : 2 * L.card + 3 ≤ q := by
      have := two_mul_card_colours h hp hp2 hq2 (hLO.trans hOS) _ hLH {1, e, e⁻¹}
        (by simp [one_mem, hed]) (fun c hc x hx hxT => by
          simp only [mem_insert, mem_singleton] at hxT
          rcases hxT with rfl | rfl | rfl
          · exact one_notMem_colour (hOS (hLO hc)) hx
          · exact heL (colour_eq (hOS (hLO hc)) hx ▸ hc)
          · have := (inv_mem_colour (hOS (hLO hc))).1 hx
            exact heL (colour_eq (hOS (hLO hc)) this ▸ hc))
      rwa [hcardd, card_insert_of_notMem (by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨he1.symm, fun h' => he1 (inv_eq_one.1 h'.symm)⟩),
        card_pair (h.ne_inv hp hp2 hq2 he1)] at this
    have hL3' : 2 * (L.card : ℚ) + 3 ≤ q := by exact_mod_cast hL3
    nlinarith [mul_le_mul_of_nonneg_right hL3' hA.le]

/-! ### The colours in the kernel and outside it -/

section KerOut

variable (φ) in
/-- The colours of `S` outside the kernel. -/
def outColours (S : Finset G) : Finset (Finset G) := (colours S).filter fun c => ∀ x ∈ c, φ x ≠ 1

variable (φ) in
/-- The colours of `S` in the kernel. -/
def kerColours (S : Finset G) : Finset (Finset G) :=
  (colours S).filter fun c => ¬ ∀ x ∈ c, φ x ≠ 1

variable {S : Finset G}

theorem outColours_subset : outColours φ S ⊆ colours S := filter_subset _ _

theorem kerColours_subset : kerColours φ S ⊆ colours S := filter_subset _ _

theorem map_ne_one_of_mem {c : Finset G} (hc : c ∈ outColours φ S) {x : G} (hx : x ∈ c) :
    φ x ≠ 1 := (mem_filter.1 hc).2 x hx

omit [Fintype G] in
theorem map_pair_ne_one {s : G} (hs : φ s ≠ 1) : ∀ x ∈ ({s, s⁻¹} : Finset G), φ x ≠ 1 := by
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact hs
  · rwa [map_inv, Ne, inv_eq_one]

theorem map_eq_one_of_mem {c : Finset G} (hc : c ∈ kerColours φ S) {x : G} (hx : x ∈ c) :
    φ x = 1 := by
  obtain ⟨hcS, hex⟩ := mem_filter.1 hc
  by_contra h1
  exact hex (colour_eq hcS hx ▸ map_pair_ne_one h1)

theorem pair_mem_outColours {s : G} (hs : s ∈ S) (h1 : φ s ≠ 1) :
    ({s, s⁻¹} : Finset G) ∈ outColours φ S :=
  mem_filter.2 ⟨mem_colours.2 ⟨s, hs, fun h2 => h1 (by rw [h2, map_one]), rfl⟩, map_pair_ne_one h1⟩

theorem pair_mem_kerColours {n : G} (hn : n ∈ S) (hn1 : n ≠ 1) (h1 : φ n = 1) :
    ({n, n⁻¹} : Finset G) ∈ kerColours φ S :=
  mem_filter.2 ⟨mem_colours.2 ⟨n, hn, hn1, rfl⟩, fun h => h n (mem_insert_self _ _) h1⟩

theorem IsPQ.card_kerColours (h : IsPQ p q φ) (hp : p.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) :
    2 * (kerColours φ S).card + 1 ≤ p := by
  have := two_mul_card_colours h hp hp2 hq2 (kerColours_subset (φ := φ) (S := S)) φ.ker
    (fun c hc x hx => map_eq_one_of_mem hc hx) {1} (by simp) (fun c hc x hx => by
      rw [mem_singleton]; rintro rfl; exact one_notMem_colour (kerColours_subset hc) hx)
  rwa [h.card_ker, card_singleton] at this

/-- Every colour has two elements. -/
theorem IsPQ.sum_card_mul (h : IsPQ p q φ) (hp : p.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (F : Finset G → ℚ) : ∑ c ∈ colours S, (c.card : ℚ) * F c =
      2 * (∑ m ∈ kerColours φ S, F m + ∑ c ∈ outColours φ S, F c) := by
  rw [add_comm, show ∑ c ∈ outColours φ S, F c + ∑ c ∈ kerColours φ S, F c = ∑ c ∈ colours S, F c
    from sum_filter_add_sum_filter_not _ _ F, mul_sum]
  refine sum_congr rfl fun c hc => ?_
  obtain ⟨g, -, hg, rfl⟩ := mem_colours.1 hc
  rw [card_pair (h.ne_inv hp hp2 hq2 hg)]; norm_num

omit [Group G] [Fintype G] [DecidableEq G] hq in
/-- An inequality for every pair of a colour of `M` and one of `O`, summed. -/
theorem sum_pairs_nonpos {M O : Finset (Finset G)} {F : Finset G → ℚ} {α β : ℚ}
    (h : ∀ m ∈ M, ∀ c ∈ O, α * F m + β * F c ≤ 0) :
    O.card * α * ∑ m ∈ M, F m + M.card * β * ∑ c ∈ O, F c ≤ 0 := by
  have : ∑ m ∈ M, ∑ c ∈ O, (α * F m + β * F c) ≤ 0 :=
    sum_nonpos fun m hm => sum_nonpos fun c hc => h m hm c hc
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at this
  linarith

/-- **The weight of the paths that walk the cosets of the kernel** (`IsPQ.exists_path_ker`). -/
theorem IsPQ.path_ker_nonpos (h : IsPQ p q φ) (hp : p.Prime) {F : Finset G → ℚ}
    (hno : ∀ w, IsCosetPath (steps (S : Set G)) ⊤ w →
      ∑ c ∈ colours S, (cnt c w (Fintype.card G - 1) : ℚ) * F c ≤ 0)
    {n s : G} (hnS : n ∈ steps (S : Set G)) (hn : φ n = 1) (hsS : s ∈ steps (S : Set G))
    (hs : φ s ≠ 1) : (q * (p - 1) : ℚ) * F {n, n⁻¹} + (q - 1) * F {s, s⁻¹} ≤ 0 := by
  obtain ⟨w, hw, hcnt⟩ := h.exists_path_ker hp hn hnS.1 hs hnS hsS
  have h1 := hno w hw
  rwa [sum_colours_two S F n s (q * (p - 1)) (q - 1) _ (pair_mem_colours hnS)
    (pair_mem_colours hsS) fun x _ => by
      rw [hcnt x]; push_cast [Nat.cast_sub hq.1.pos, Nat.cast_sub hp.pos]; ring] at h1

/-- These paths, for all the colours at once. -/
theorem IsPQ.sum_ker_nonpos (h : IsPQ p q φ) (hp : p.Prime) {F : Finset G → ℚ}
    (hno : ∀ w, IsCosetPath (steps (S : Set G)) ⊤ w →
      ∑ c ∈ colours S, (cnt c w (Fintype.card G - 1) : ℚ) * F c ≤ 0) :
    (outColours φ S).card * (q * (p - 1) : ℚ) * ∑ m ∈ kerColours φ S, F m +
      (kerColours φ S).card * (q - 1) * ∑ c ∈ outColours φ S, F c ≤ 0 := by
  refine sum_pairs_nonpos fun m hm c hc => ?_
  obtain ⟨n, -, -, rfl⟩ := mem_colours.1 (kerColours_subset hm)
  obtain ⟨s, -, -, rfl⟩ := mem_colours.1 (outColours_subset hc)
  have hn : n ∈ ({n, n⁻¹} : Finset G) := mem_insert_self _ _
  have hs : s ∈ ({s, s⁻¹} : Finset G) := mem_insert_self _ _
  exact h.path_ker_nonpos hp hno (mem_steps_of_mem_colour (kerColours_subset hm) hn)
    (map_eq_one_of_mem hm hn) (mem_steps_of_mem_colour (outColours_subset hc) hs)
    (map_ne_one_of_mem hc hs)

end KerOut

/-- **The theorem, for a map onto `ℤ/q`.** -/
theorem IsPQ.fair (h : IsPQ p q φ) (hp : p.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (S : Finset G)
    (hline : ¬ ∃ H : Subgroup G, Nat.card H = q ∧ ∀ s ∈ S, φ s ≠ 1 → s ∈ H) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  classical
  have hq0 : 0 < q := hq.1.pos
  have hq1 := hq.1.two_le
  have hp1 := hp.two_le
  have hline' : ∀ H : Subgroup G, Nat.card H = q → ∃ s ∈ S, φ s ≠ 1 ∧ s ∉ H := by
    intro H hH
    by_contra hcon
    exact hline ⟨H, hH, fun s hs h1 => by_contra fun h2 => hcon ⟨s, hs, h1, h2⟩⟩
  have hker : ∃ d, φ d ≠ 1 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have h1 : Nat.card φ.ker = Nat.card G := by
      rw [(Subgroup.eq_top_iff' _).2 fun x => MonoidHom.mem_ker.2 (hcon x), Subgroup.card_top]
    rw [h.card_ker, Nat.card_eq_fintype_card, h.card] at h1
    nlinarith
  obtain ⟨d0, hd0⟩ := hker
  have hd0q : Nat.card (Subgroup.zpowers d0) = q := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (h.pow_eq_one hd0) fun h1 => hd0 (by rw [h1, map_one])
  obtain ⟨s0, hs0S, hs0, -⟩ := hline' _ hd0q
  refine fair_of_dual S ⟨s0, hs0S, fun h1 => hs0 (by rw [h1, map_one])⟩ fun F hF => ?_
  by_contra hno
  simp only [not_exists, not_and, not_lt] at hno
  set Γ := steps (S : Set G)
  have hΓ : ∀ c ∈ colours S, ∀ x ∈ c, x ∈ Γ := fun c hc x hx => mem_steps_of_mem_colour hc hx
  have hG1 : 1 < Fintype.card G := by rw [h.card]; nlinarith
  -- `F` along cycles
  have hcyc : ∀ c, IsCosetCycle Γ c →
      ∑ x ∈ colours S, (cnt x c (Fintype.card G) : ℚ) * F x ≤ 0 := by
    intro c hc
    by_contra hcon
    obtain ⟨p', hp', hpos⟩ := exists_path_of_cycle hc hG1 _ F (not_le.1 hcon)
    exact absurd hpos (not_lt.2 (hno p' hp'))
  have hppos : (0 : ℚ) < p := by exact_mod_cast hp.pos
  let O := outColours φ S
  have hOS : O ⊆ colours S := outColours_subset
  have hO : ∀ c ∈ O, ∀ x ∈ c, φ x ≠ 1 := fun c hc x hx => map_ne_one_of_mem hc hx
  have hOmem : ∀ s ∈ S, φ s ≠ 1 → ({s, s⁻¹} : Finset G) ∈ O := fun s hs h1 =>
    pair_mem_outColours hs h1
  have hself : ∀ g : G, g ∈ ({g, g⁻¹} : Finset G) := fun g => mem_insert_self _ _
  have hself' : ∀ g : G, g⁻¹ ∈ ({g, g⁻¹} : Finset G) := fun g =>
    mem_insert_of_mem (mem_singleton_self _)
  have hOsum : ∑ c ∈ O, F c ≤ 0 := by
    refine sum_outside_nonpos h hp hp2 hq2 S F O hOS hO ⟨_, hOmem s0 hs0S hs0⟩ ?_ ?_ ?_
    · intro H hH
      obtain ⟨s, hs, h1, h2⟩ := hline' H hH
      exact ⟨_, hOmem s hs h1, s, hself s, h2⟩
    · intro d s hd hs hds
      obtain ⟨c, hc, hcnt⟩ := h.exists_cycle_two hp hq2 (Γ := Γ) (hO _ hd d (hself d))
        (hO _ hs s (hself s)) hds (hΓ _ (hOS hd) _ (hself d)) (hΓ _ (hOS hd) _ (hself' d))
        (hΓ _ (hOS hs) _ (hself s))
      have h1 := hcyc c hc
      rw [sum_colours_two S F d s (p * (q - 2)) (p * 2) _ (hOS hd) (hOS hs) fun x hx => by
        rw [hcnt x (inv_mem_colour hx)]; push_cast [Nat.cast_sub hq1]; ring] at h1
      by_contra hcon
      nlinarith [mul_pos hppos (not_le.1 hcon)]
    · intro d s hd hs hφ hne
      obtain ⟨c, hc, hcnt⟩ := h.exists_cycle_one hp (Γ := Γ) (hO _ hd d (hself d)) hφ hne
        (hΓ _ (hOS hd) _ (hself d)) (hΓ _ (hOS hs) _ (hself s))
      have h1 := hcyc c hc
      rw [sum_colours_two S F d s (p * (q - 1)) p _ (hOS hd) (hOS hs) fun x _ => by
        rw [hcnt x]; push_cast [Nat.cast_sub hq0]; ring] at h1
      by_contra hcon
      nlinarith [mul_pos hppos (not_le.1 hcon)]
  -- the colours in the kernel
  have hMcard := h.card_kerColours (S := S) hp hp2 hq2
  have hOcard : 1 ≤ O.card := card_pos.2 ⟨_, hOmem s0 hs0S hs0⟩
  have hdouble := h.sum_ker_nonpos hp hno
  rw [h.sum_card_mul hp hp2 hq2] at hF
  set M := kerColours φ S
  set X := ∑ m ∈ M, F m
  set Y := ∑ c ∈ O, F c
  have hM' : 2 * (M.card : ℚ) + 1 ≤ p := by exact_mod_cast hMcard
  have hO' : (1 : ℚ) ≤ O.card := by exact_mod_cast hOcard
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq1
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp1
  have hM0 : (0 : ℚ) ≤ M.card := Nat.cast_nonneg _
  have hle : (M.card : ℚ) * (q - 1) ≤ O.card * (q * (p - 1)) := by
    calc (M.card : ℚ) * (q - 1) ≤ (p - 1) * q := by
          apply mul_le_mul <;> linarith
      _ = 1 * (q * (p - 1)) := by ring
      _ ≤ O.card * (q * (p - 1)) := by
          apply mul_le_mul_of_nonneg_right hO'
          apply mul_nonneg <;> linarith
  have hKpos : (0 : ℚ) < O.card * (q * (p - 1)) := by
    apply mul_pos (by linarith); apply mul_pos <;> linarith
  have h1 := mul_pos hKpos (by linarith : 0 < X + Y)
  nlinarith [mul_nonneg (sub_nonneg.2 hle) (neg_nonneg.2 hOsum)]

omit [DecidableEq G] in
/-- **Every non-abelian group of order `p q`, `q < p`, maps onto `ℤ/q`** with a kernel of order
`p` whose elements other than `1` commute with nothing outside it. -/
theorem exists_isPQ (hp : p.Prime) (hqp : q < p) (hG : Fintype.card G = p * q)
    (hnc : ¬ ∀ a b : G, a * b = b * a) : ∃ φ : G →* Multiplicative (ZMod q), IsPQ p q φ := by
  have hp' : Fact p.Prime := ⟨hp⟩
  have hcard : Nat.card G = p * q := by rw [Nat.card_eq_fintype_card, hG]
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p (hG ▸ dvd_mul_right p q)
  have hN : Nat.card (Subgroup.zpowers x) = p := by rw [Nat.card_zpowers, hx]
  have hidx : (Subgroup.zpowers x).index = q := by
    have := (Subgroup.zpowers x).index_mul_card
    rw [hN, hcard, mul_comm] at this
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have hmin : (Nat.card G).minFac = q := by
    rw [hcard]
    have hle : (p * q).minFac ≤ q := Nat.minFac_le_of_dvd hq.1.two_le (dvd_mul_left q p)
    have hpr : (p * q).minFac.Prime := Nat.minFac_prime (by
      have := hp.two_le; have := hq.1.two_le; nlinarith)
    rcases hpr.dvd_mul.1 (Nat.minFac_dvd (p * q)) with h1 | h1
    · have := (Nat.prime_dvd_prime_iff_eq hpr hp).1 h1; omega
    · exact (Nat.prime_dvd_prime_iff_eq hpr hq.1).1 h1
  have hnorm : (Subgroup.zpowers x).Normal :=
    Subgroup.normal_of_index_eq_minFac_card (hidx.trans hmin.symm)
  let ψ : (G ⧸ Subgroup.zpowers x) ≃* Multiplicative (ZMod q) :=
    mulEquivOfPrimeCardEq (p := q) hidx (by simp)
  let φ : G →* Multiplicative (ZMod q) := ψ.toMonoidHom.comp (QuotientGroup.mk' _)
  have hker : φ.ker = Subgroup.zpowers x := by
    ext g
    simp [φ]
  have hcker : Nat.card φ.ker = p := by rw [hker, hN]
  refine ⟨φ, hcker, hG, fun d ν hd hν hcomm => ?_⟩
  by_contra h1
  refine hnc ?_
  have hz := zpowers_eq_ker hcker hp hν h1
  -- `ν` commutes with every `dᵏ m`, `m` in the kernel, so with everything
  have hcen : ν ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨k, -, hk⟩ := exists_pow_eq hd (φ g)
    have hm : (d ^ k)⁻¹ * g ∈ Subgroup.zpowers ν := by
      rw [hz, MonoidHom.mem_ker, map_mul, map_inv, map_pow, hk, inv_mul_cancel]
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hm
    have hg : g = d ^ k * ν ^ j := by rw [hj, mul_inv_cancel_left]
    have c1 : Commute (d ^ k) ν := Commute.pow_left hcomm k
    have c2 : Commute (ν ^ j) ν := (Commute.refl ν).zpow_left j
    rw [hg]
    exact c1.mul_left c2
  have := φ.isMulCommutative_of_isCyclic_of_ker_le_center
    (by rw [← hz]; exact Subgroup.zpowers_le.2 hcen)
  exact mul_comm'

/-- **Fair traversals for the non-abelian groups of order `p q`.** Let `G` be a non-abelian group
of order `p q`, with `q < p` primes and `q ≠ 2`, and `S` a set of elements of `G`. If the elements
of `S` of order `q` do not all lie in one subgroup of order `q`, then `mulCayley S` has a
nonempty list of Hamiltonian paths that use every edge the same positive number of times. -/
theorem fair_order_pq {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hqp : q < p) (hq2 : q ≠ 2) (hG : Fintype.card G = p * q)
    (hnc : ¬ ∀ a b : G, a * b = b * a) (S : Finset G)
    (hline : ¬ ∃ H : Subgroup G, Nat.card H = q ∧ ∀ s ∈ S, orderOf s = q → s ∈ H) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  have hq' : Fact q.Prime := ⟨hq⟩
  obtain ⟨φ, h⟩ := exists_isPQ hp hqp hG hnc
  have := hq.two_le
  refine h.fair hp (by omega) hq2 S fun ⟨H, hH, hall⟩ => hline ⟨H, hH, fun s hs hord => ?_⟩
  refine hall s hs fun h1 => ?_
  have h2 : orderOf s ∣ Nat.card φ.ker := Subgroup.orderOf_dvd_natCard _ (MonoidHom.mem_ker.2 h1)
  rw [hord, h.card_ker] at h2
  have := (Nat.prime_dvd_prime_iff_eq hq hp).1 h2
  omega

end FairOrderPQ
