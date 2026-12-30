module

public import MusicConjectures.Chords.BCIOrders
public import MusicConjectures.Chords.BCIReeF4Family
public import MusicConjectures.Chords.BCISylowAutomorphism

/-!
# The statement on the Tits group

The Tits group `²F₄(2)'` is the derived group `Γ` of the group `H = ²F₄(2)` of the points of `F₄`
fixed by the Steinberg endomorphism (`reeEnd K 0`). The general argument of
`notes/problems/bci-lie-type-argument.md` needs `q > 2` for `²F₄(q)`; here the prime 13 does the
work.

* `card_reeF4`: the order of `²F₄(q)`, as the sum of the numbers of elements of the 16 cells: the
  cell of a reduced word in the two simple reflections `a`, `b` has `|B|` elements times `q` for
  each `a` and `q ^ 2` for each `b`. For `q = 2`, `|H| = 2 ^ 12 * 8775`, and
  `8775 = 3 ^ 3 * 5 ^ 2 * 13`.
* `simplePrimeOnce_reeEnd_zero`: the statement on `Γ`. No automorphism of `Γ` of order 13 preserves
  the Sylow 2-subgroup `U ∩ Γ` (`RootGroups.eq_one_of_pow_eq_one_of_normal`), so 13 divides the
  order of a group of permutations over `Γ` once only; and `Γ` has no action of the kind asked for
  on a number of points that 13 does not divide (`simplePrimeOnce_of_orders`).
* `simplePrimeOnce_lie_tits`: the statement on the group of the classification.

J. Tits, *Algebraic and abstract simple groups*, Annals of Mathematics 80 (1964), 313-329;
R. Steinberg, *Lectures on Chevalley Groups*, University Lecture Series 66, American Mathematical
Society, 2016, §11.
-/

@[expose] public section

open Multiplicative

namespace TauCeti.F4ShortRoot

open DynkinType TitsSystem.FixedPointData

variable (K : Type) [Field K] [Algebra (ZMod 2) K] [IsAlgClosed K] [CharP K 2] (m : ℕ)

/-! ### The orders of the groups of fixed points -/

/-- The group of the fixed points of a list of `2 k` roots has `q ^ k` elements. -/
theorem card_fixedPart : ∀ {l : List (Fin 48)}, isPaired l →
    Nat.card (fixedPart K m l) = reeOrder m ^ (l.length / 2)
  | [], _ => by
    have : fixedPart K m [] = ⊥ :=
      eq_bot_iff.2 (inf_le_left.trans (partPoints_le_iff.2 (by simp)))
    rw [this, Subgroup.card_bot]
    simp
  | [_], h => by simp [isPaired] at h
  | i :: j :: l, h => by
    have hl := card_fixedPart (isPaired_cons.1 h).2.2.2
    have hc := isChain_of_isPaired h
    choose f hf hF using fun c : frobeniusFixedSubfield K 2 (2 * m + 1) =>
      exists_fixed (m := m) h (mem_frobeniusFixedSubfield.1 c.2)
    have hj : partPoints K l ≤ partPoints K (j :: l) := partPoints_mono (List.subset_cons_self _ _)
    have hi : partPoints K (j :: l) ≤ partPoints K (i :: j :: l) :=
      partPoints_mono (List.subset_cons_self _ _)
    let φ : frobeniusFixedSubfield K 2 (2 * m + 1) × fixedPart K m l →
        fixedPart K m (i :: j :: l) := fun z => ⟨x i (z.1 : K) * f z.1 * z.2,
      mul_mem (mul_mem (x_mem_partPoints (by simp) _) (hi (hf _))) (hi (hj z.2.2.1)),
      mul_mem (show _ ∈ fixedSubgroup (reeEnd K m) from hF z.1) z.2.2.2⟩
    have hφ : Function.Bijective φ := by
      constructor
      · rintro ⟨c, n, hn⟩ ⟨d, n', hn'⟩ e
        have e1 : x i (c : K) * f c * n = x i (d : K) * f d * n' := congrArg Subtype.val e
        have e2 : c = d := Subtype.ext (x_mul_inj hc (mul_mem (hf c) (hj hn.1))
          (mul_mem (hf d) (hj hn'.1)) (by rw [← mul_assoc, ← mul_assoc]; exact e1))
        subst e2
        obtain rfl := mul_left_cancel e1
        rfl
      · rintro ⟨g, hg, hgF⟩
        obtain ⟨c, n, hn, rfl⟩ := exists_eq_mul_of_mem hc hg
        have hcq := (coord_of_fixed h hn hgF).1
        let c' : frobeniusFixedSubfield K 2 (2 * m + 1) := ⟨c, mem_frobeniusFixedSubfield.2 hcq⟩
        have h1 : (x i c * f c')⁻¹ * (x i c * n) ∈ fixedSubgroup (reeEnd K m) :=
          mul_mem (inv_mem (hF c')) hgF
        have h2 : (x i c * f c')⁻¹ * (x i c * n) ∈ partPoints K l := by
          refine mem_of_fixed h h1 ?_
          have := mul_mem (inv_mem (hf c')) hn
          convert this using 1
          group
        exact ⟨⟨c', _, h2, h1⟩, Subtype.ext (mul_inv_cancel_left _ _)⟩
    rw [← Nat.card_congr (Equiv.ofBijective φ hφ), Nat.card_prod, hl,
      card_frobeniusFixedSubfield K 2 (2 * m + 1) (by omega), List.length_cons, List.length_cons,
      show (l.length + 1 + 1) / 2 = l.length / 2 + 1 by omega]
    exact (pow_succ' _ _).symm

theorem card_eq_of_map {L : Subgroup (fixedSubgroup (ChevalleyDatum.elementaryEnd (reeEnd K m)))}
    {l : List (Fin 48)} (hl : isPaired l) (h : L.map (reeVal K m) = fixedPart K m l) :
    Nat.card L = reeOrder m ^ (l.length / 2) := by
  rw [← card_fixedPart K m hl, ← h]
  exact Nat.card_congr (L.equivMapOfInjective _ (reeVal_injective K m)).toEquiv

theorem card_reeRootGroups_U : Nat.card (reeRootGroups K m).U = reeOrder m ^ 12 :=
  card_eq_of_map K m (l := reeU) (by decide +kernel) (map_reeRootGroups_U K m)

theorem map_reeRootGroups_X (s) : ((reeRootGroups K m).X s).map (reeVal K m) =
    fixedPart K m (block (orbitRoot K m s)) := by
  ext g
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨(mem_iSup_orbit_iff K m s _).1 hg, congrArg Subtype.val g.2⟩
  · rintro ⟨hg, hF⟩
    exact ⟨⟨⟨g, chevalleyDatum.mem_elementarySubgroup_of_isAlgClosed K g⟩, Subtype.ext hF⟩,
      (mem_iSup_orbit_iff K m s _).2 hg, rfl⟩

/-! ### The cells -/

/-- The word of length `k` with alternating letters that starts with `s`. -/
def altWord : Bool → ℕ → List Bool
  | _, 0 => []
  | s, k + 1 => s :: altWord (!s) k

/-- The reduced words of the dihedral group with 16 elements, one for each element. -/
def reeWords : List (List Bool) :=
  altWord true 0 :: altWord true 8 ::
    (List.range 7).flatMap fun k => [altWord true (k + 1), altWord false (k + 1)]

/-- The action of a word on the 48 roots. -/
def evalBool (l : List Bool) (γ : Fin 48) : Fin 48 :=
  l.foldr (fun s => evalWord (if s then [0, 3] else [1, 2, 1, 2])) γ

theorem reeWords_cons : ∀ l ∈ reeWords, ∀ s : Bool, ∃ l' ∈ reeWords,
    l'.length ≤ l.length + 1 ∧ ∀ γ, evalBool (s :: l) γ = evalBool l' γ := by
  decide +kernel

theorem reeWords_inj : ∀ l ∈ reeWords, ∀ l' ∈ reeWords, (∀ γ, evalBool l γ = evalBool l' γ) →
    l = l' := by
  decide +kernel

theorem reeWords_tail : ∀ l ∈ reeWords, l.tail ∈ reeWords := by decide +kernel

theorem reeWords_nodup : reeWords.Nodup := by decide +kernel

/-- **The numbers of elements of the cells**: the word of a cell contributes `q` for each letter
`a` and `q ^ 2` for each letter `b`. -/
theorem exists_card_bruhatCell : ∃ w : List Bool → (titsReeF4 K m).WeylGroup,
    Set.BijOn w {l | l ∈ reeWords} Set.univ ∧ ∀ l ∈ reeWords,
      Nat.card ((titsReeF4 K m).bruhatCell (w l)) =
        (l.map fun s => if s then reeOrder m else reeOrder m ^ 2).prod *
          Nat.card (titsReeF4 K m).subgroupB := by
  obtain ⟨a, b, hab, ha, hb, ha', hb'⟩ := exists_simple_reeF4_eq K m
  have := finite_fixedSubgroup_reeEnd K m
  let T := titsReeF4 K m
  let f : Bool → T.simple := fun s => if s then a else b
  let w : List Bool → T.WeylGroup := fun l => (l.map fun s => (f s : T.WeylGroup)).prod
  have hw (s : Bool) (l : List Bool) : w (s :: l) = f s * w l := List.prod_cons
  have hperm : ∀ l γ, reeWeylPerm K m (w l) γ = evalBool l γ := by
    intro l
    induction l with
    | nil => intro γ; change reeWeylPerm K m 1 γ = γ; rw [map_one]; rfl
    | cons s l ih =>
      intro γ
      rw [hw, map_mul, Equiv.Perm.mul_apply, ih]
      cases s
      · exact hb' _
      · exact ha' _
  have hinj {l l' : List Bool} (h : ∀ γ, evalBool l γ = evalBool l' γ) : w l = w l' :=
    reeWeylPerm_injective K m (Equiv.ext fun γ => by rw [hperm, hperm, h])
  -- each element is given by a word that is not longer than its length
  have hsurj : ∀ ω : List T.simple, ∃ l ∈ reeWords, l.length ≤ ω.length ∧
      w l = T.coxeterSystem.wordProd ω := by
    intro ω
    induction ω with
    | nil => exact ⟨[], by decide, le_rfl, (T.coxeterSystem.wordProd_nil).symm⟩
    | cons i ω ih =>
      obtain ⟨l, hl, h1, h2⟩ := ih
      obtain ⟨s, rfl⟩ : ∃ s, i = f s := (hab i).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
      obtain ⟨l', hl', h3, h4⟩ := reeWords_cons l hl s
      refine ⟨l', hl', h3.trans (Nat.succ_le_succ h1), ?_⟩
      rw [← hinj h4, hw, h2, T.coxeterSystem.wordProd_cons, TitsSystem.coxeterSystem_simple]
  have hwinj : ∀ l ∈ reeWords, ∀ l' ∈ reeWords, w l = w l' → l = l' := fun l hl l' hl' h =>
    reeWords_inj l hl l' hl' fun γ => by rw [← hperm, ← hperm, h]
  have hlen : ∀ l ∈ reeWords, T.coxeterSystem.length (w l) = l.length := by
    intro l hl
    apply le_antisymm
    · have h1 : w l = T.coxeterSystem.wordProd (l.map f) := by
        rw [CoxeterSystem.wordProd, List.map_map]
        refine congrArg List.prod (List.map_congr_left fun s _ => ?_)
        exact (TitsSystem.coxeterSystem_simple _ _).symm
      rw [h1]
      exact (T.coxeterSystem.length_wordProd_le _).trans (List.length_map _).le
    · obtain ⟨ω, hω, h1⟩ := T.coxeterSystem.exists_isReduced (w l)
      obtain ⟨l', hl', h2, h3⟩ := hsurj ω
      obtain rfl := hwinj l hl l' hl' (h1.trans h3.symm)
      rw [h1, hω]
      exact h2
  refine ⟨w, ⟨fun _ _ => trivial, fun l hl l' hl' => hwinj l hl l' hl', fun v _ => ?_⟩, ?_⟩
  · obtain ⟨ω, -, rfl⟩ := T.coxeterSystem.exists_isReduced v
    obtain ⟨l, hl, -, h⟩ := hsurj ω
    exact ⟨l, hl, h⟩
  have hX : ∀ s, Nat.card ((reeRootGroups K m).X (f s)) =
      if s then reeOrder m else reeOrder m ^ 2 := by
    have hd : ∀ r : Fin 48, (r : ℕ) < 4 → (0 ∈ block r → (block r).length / 2 = 1) ∧
        (1 ∈ block r → (block r).length / 2 = 2) := by decide +kernel
    intro s
    rw [card_eq_of_map K m (isPaired_block _ (orbitRoot_lt K m _)) (map_reeRootGroups_X K m _)]
    cases s
    · exact congrArg (reeOrder m ^ ·) ((hd _ (orbitRoot_lt K m b)).2 ((hb 1).2 (by decide)))
    · exact (congrArg (reeOrder m ^ ·)
        ((hd _ (orbitRoot_lt K m a)).1 ((ha 0).2 (by decide)))).trans (pow_one _)
  intro l
  induction l with
  | nil =>
    intro _
    rw [List.map_nil, List.prod_nil, one_mul]
    change Nat.card (T.bruhatCell 1) = _
    rw [T.bruhatCell_one]
    rfl
  | cons s l ih =>
    intro hl
    have hl' : l ∈ reeWords := reeWords_tail _ hl
    have h1 : T.coxeterSystem.length (w l) < T.coxeterSystem.length (f s * w l) := by
      rw [← hw, hlen _ hl, hlen _ hl', List.length_cons]
      exact Nat.lt_succ_self _
    rw [hw, (reeRootGroups K m).card_bruhatCell_simple_mul h1, hX, ih hl', List.map_cons,
      List.prod_cons, mul_assoc]

/-- **The order of the group of the fixed points**, from that of `B`. -/
theorem card_reeF4 : Nat.card (fixedSubgroup (ChevalleyDatum.elementaryEnd (reeEnd K m))) =
    (reeWords.map fun l => (l.map fun s => if s then reeOrder m else reeOrder m ^ 2).prod).sum *
      Nat.card (titsReeF4 K m).subgroupB := by
  classical
  have := finite_fixedSubgroup_reeEnd K m
  obtain ⟨w, hw, h⟩ := exists_card_bruhatCell K m
  have : Finite (titsReeF4 K m).WeylGroup := Set.finite_univ_iff.1
    (hw.image_eq ▸ (List.finite_toSet reeWords).image w)
  have := Fintype.ofFinite (titsReeF4 K m).WeylGroup
  rw [(titsReeF4 K m).card_eq_sum_bruhatCell, ← List.sum_toFinset _ reeWords_nodup, Finset.sum_mul]
  refine (Finset.sum_bij (fun l _ => w l) (fun _ _ => Finset.mem_univ _)
    (fun l hl l' hl' => hw.injOn (List.mem_toFinset.1 hl) (List.mem_toFinset.1 hl'))
    (fun v _ => ?_) fun l hl => (h l (List.mem_toFinset.1 hl)).symm).symm
  obtain ⟨l, hl, rfl⟩ := hw.surjOn (Set.mem_univ v)
  exact ⟨l, List.mem_toFinset.2 hl, rfl⟩

/-! ### The group `²F₄(2)` -/

theorem subgroupB_le_U : (titsReeF4 K 0).subgroupB ≤ (reeRootGroups K 0).U := by
  intro b hb
  obtain ⟨u, hu, s, hsB, hsN, rfl⟩ := (reeRootGroups K 0).exists_mul_eq hb
  have h1 : s = 1 := by
    obtain ⟨t, ht⟩ := exists_torusPoints_eq_reeVal K 0 ⟨hsB, hsN⟩
    have h1 := frobenius_reeVal K 0 s
    rw [← ht, chevalleyDatum.torusPoints_mem_fixedSubgroup_frobenius_iff] at h1
    have h2 : t = 1 := by
      have h3 : t * t = t := by rw [← pow_two]; exact h1
      exact mul_eq_left.1 h3
    apply reeVal_injective K 0
    rw [← ht, h2, map_one, map_one]
  rw [h1, mul_one]
  exact hu

theorem card_subgroupB : Nat.card (titsReeF4 K 0).subgroupB = 2 ^ 12 := by
  rw [(subgroupB_le_U K).antisymm (reeRootGroups K 0).U_le, card_reeRootGroups_U]
  rfl

theorem index_subgroupB : (titsReeF4 K 0).subgroupB.index = 8775 := by
  have h1 := card_reeF4 K 0
  rw [← (titsReeF4 K 0).subgroupB.card_mul_index, mul_comm] at h1
  exact (Nat.eq_of_mul_eq_mul_right (by rw [card_subgroupB]; norm_num) h1).trans
    (by decide +kernel)

theorem normalCore_subgroupB : (titsReeF4 K 0).subgroupB.normalCore = ⊥ := by
  have := finite_fixedSubgroup_reeEnd K 0
  obtain ⟨w, -, h⟩ := exists_card_bruhatCell K 0
  refine TitsSystem.normalCore_subgroupB_eq_bot (w := w (altWord true 8)) ?_
  rw [h _ (by decide)]
  congr 1
  rw [card_subgroupB]
  decide +kernel

/-- `V` is not commutative. -/
theorem commutator_reeV_ne_bot : ⁅(reeRootGroups K m).V, (reeRootGroups K m).V⁆ ≠ ⊥ := by
  intro h
  have h1 := congrArg (Subgroup.map (reeVal K m)) h
  rw [Subgroup.map_commutator, map_reeRootGroups_V, Subgroup.map_bot] at h1
  have p4 : isPaired [4, 10, 12, 15] := by decide +kernel
  have h2 := fixedPart_le_step (K := K) (m := m) (M := fixedPart K m reeV)
    (fun _ hg _ hh => Subgroup.commutator_mem_commutator hg hh)
    ((Subgroup.commutator_le_self _).trans inf_le_right)
    (β := 17) (β' := 21) (B := []) (δ := 20) (δ' := 23)
    (l := []) (isChain_of_isPaired p4) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fixedPart_mono (by decide)) (mem_coords_of_le p4 (fixedPart_mono (by decide)) (one_pow _))
    one_ne_zero (one_pow _) (inf_le_left.trans (le_trans (partPoints_le_iff.2 (by simp)) bot_le))
  rw [h1, le_bot_iff] at h2
  have h3 := card_fixedPart K m (l := [20, 23]) (by decide +kernel)
  rw [h2, Subgroup.card_bot] at h3
  have : 1 < reeOrder m := Nat.one_lt_two_pow (by omega)
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceDiv, pow_one] at h3
  exact absurd h3 this.ne

/-! ### The statement -/

open OrbitCover.Squarefree

/-- **The statement on the Tits group**, the derived group of `²F₄(2)`. -/
theorem simplePrimeOnce_reeEnd_zero {n : ℕ} (hn : AlmostSquarefree n) :
    SimplePrimeOnce (FixedPointCandidate (reeEnd K 0)) n := by
  have := finite_fixedSubgroup_reeEnd K 0
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  let R := reeRootGroups K 0
  let Γ := commutator (fixedSubgroup (ChevalleyDatum.elementaryEnd (reeEnd K 0)))
  have hirr : (titsReeF4 K 0).IsIrreducible := (reeFixedPointData K 0).isIrreducible_fixedPoints
    (chevalleyDatum.isIrreducible_elementaryTitsSystem K)
  have hcore := normalCore_subgroupB K
  have hVV := commutator_reeV_ne_bot K 0
  have hVVΓ : ⁅R.V, R.V⁆ ≤ Γ := Subgroup.commutator_mono le_top le_top
  obtain ⟨a, b, hab, ha, hb, -⟩ := exists_simple_reeF4_eq K 0
  have hBU : R.U = (titsReeF4 K 0).subgroupB := R.U_le.antisymm (subgroupB_le_U K)
  -- the order of the derived group
  have hP : IsPGroup 2 (R.U.subgroupOf Γ) :=
    R.isPGroup.comap_of_injective _ (Subgroup.subtype_injective _)
  have hidx : (R.U.subgroupOf Γ).index = 8775 := by
    rw [← index_subgroupB K, ← R.relIndex_eq_index_of_normal hirr hcore hVV hVVΓ, ← hBU]
    rfl
  obtain ⟨c, hc⟩ := hP.exists_card_eq
  have hcard : Nat.card Γ = 2 ^ c * 8775 := by
    rw [← (R.U.subgroupOf Γ).card_mul_index, hidx, hc]
  let Q : Sylow 2 Γ := hP.toSylow (by rw [hidx]; norm_num)
  have h : SimplePrimeOnce Γ n := by
    have hdvd : Nat.card Γ ∣ 2 ^ 12 * 8775 := by
      refine Γ.card_subgroup_dvd_card.trans (dvd_of_eq ?_)
      rw [← (titsReeF4 K 0).subgroupB.card_mul_index, card_subgroupB, index_subgroupB]
    have : Nontrivial Γ := Finite.one_lt_card_iff_nontrivial.1
      (lt_of_lt_of_le (by norm_num) (Nat.le_of_dvd Nat.card_pos
        ⟨2 ^ c, hcard.trans (mul_comm _ _)⟩))
    refine simplePrimeOnce_of_orders (by norm_num) hdvd (P := [13]) (l := [3, 5]) ?_ ?_ Q
      (fun r hr φ hφ hφQ => ?_) hn ?_
    · simpa using ⟨by norm_num, hcard ▸ Dvd.dvd.mul_left (by norm_num) _⟩
    · intro q hq hq2 hqN
      have := mem_of_dvd_prod_pow (k := 12) (L := [2, 13, 3, 5]) (by decide +kernel) (by norm_num)
        hq hqN
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      tauto
    rotate_left
    · have : ((almostSquarefreeList [3, 5]).filter fun k => k ≠ 1 ∧ ∀ r ∈ [13], r ≤
          (k - 1).gcd (2 ^ 12 * 8775)) = [] := by decide +kernel
      rw [this]
      simp
    obtain rfl := List.mem_singleton.1 hr
    refine R.eq_one_of_pow_eq_one_of_normal hVVΓ (r := 13) (e := 12) (by norm_num) ?_
      (subgroupB_le_U K) hab hirr hcore hVV (card_reeRootGroups_U K 0).le (fun s => ?_) hφ hφQ
    · intro k h1 h2
      interval_cases k <;> norm_num
    · have hd : ∀ r : Fin 48, (r : ℕ) < 4 → 2 ^ ((block r).length / 2) + 1 < 13 := by
        decide +kernel
      rw [card_eq_of_map K 0 (isPaired_block _ (orbitRoot_lt K 0 _)) (map_reeRootGroups_X K 0 _)]
      exact hd _ (orbitRoot_lt K 0 s)
  have hZ : Subgroup.center Γ = ⊥ := R.center_eq_bot_of_normal hirr hcore hVV hVVΓ
  have h' : SimplePrimeOnce
      (FixedPointCandidate (ChevalleyDatum.elementaryEnd (reeEnd K 0))) n :=
    h.congr ((QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot).symm
  let ψ : chevalleyDatum.elementarySubgroup K ≃* chevalleyDatum.points K :=
    (MulEquiv.subgroupCongr (eq_top_iff.2 fun g _ =>
      chevalleyDatum.mem_elementarySubgroup_of_isAlgClosed K g)).trans Subgroup.topEquiv
  exact SimplePrimeOnce.congr h' (FixedPointCandidate.congr ψ (MonoidHom.ext fun _ => rfl))

end TauCeti.F4ShortRoot

namespace OrbitCover.Squarefree

open TauCeti F4ShortRoot

theorem TitsLieIndex.simplePrimeOnce (d : TitsLieIndex) {n : ℕ} (hn : AlmostSquarefree n) :
    SimplePrimeOnce (FixedPointCandidate d.steinberg) n := by
  refine (simplePrimeOnce_reeEnd_zero d.val.Closure hn).congr
    (FixedPointCandidate.congr (F' := d.steinberg) (primeFieldEquiv d.val.Closure)
      (MonoidHom.ext fun g => ((primeFieldEquiv d.val.Closure).apply_pow_end
        (primeFieldEquiv_specialIsogenyEnd d.val.Closure) (2 * 0 + 1) g).trans ?_))
  rw [TitsLieIndex.steinberg_eq_specialIsogeny_pow, TitsLieIndex.fieldExponent_eq_one]
  rfl

/-- **The statement on the Tits group `²F₄(2)'` of the classification.** -/
theorem simplePrimeOnce_lie_tits {n : ℕ} (hn : AlmostSquarefree n)
    (hv : LieTypeIndex.tits.Valid) : SimplePrimeOnce (ValidLieTypeIndex.Group ⟨_, hv⟩) n := by
  unfold ValidLieTypeIndex.Group
  rw [ValidLieTypeIndex.steinberg_tits]
  have h := TitsLieIndex.simplePrimeOnce ⟨⟨_, hv⟩, by simp⟩ hn
  exact h

end OrbitCover.Squarefree
