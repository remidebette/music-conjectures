module

public import MusicConjectures.Paths.FairCayley

/-!
# Nested coset paths in a finite group

The construction of G5 of [lnv-louis/math](https://github.com/lnv-louis/math),
`programs/gillibert/RESULTS.md` (AI-written, not checked by us), for any finite
group, in the form we use for the dihedral groups (`notes/problems/gillibert-fair-traversal.md`).

A *coset path* of a subgroup `H` (`IsCosetPath`) is a list `p 0 = 1, p 1, …, p (|H| − 1)` of the
elements of `H`, each once, whose steps `(p i)⁻¹ * p (i + 1)` lie in a set `Γ` of generators.
From one, with `ℓ` its last element, a sequence `t i ∈ Γ` gives the translates
`g 0 = 1`, `g (i + 1) = g i * ℓ * t i` (`tr`); if the cosets `g i H` (`i < q`) are distinct and
`q |H| = |H'|`, the copies `g i * p` one after the other make a coset path of `H'`
(`ext_isCosetPath`), which uses `t` once between consecutive copies (`cnt_ext`).

`cosets_distinct` gives the distinct cosets when `g i H = ρ^i H` and `zpowers ρ` or `H` is
normal: then `H ⊔ zpowers ρ` is the union of the `e` cosets `ρ^i H`, `e` the least positive
power of `ρ` in `H`.

Ours (no source): the statements in Lean and the proofs.
-/

@[expose] public section

namespace FairCayley

open Finset Pointwise

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- A path through the elements of `H`, from `1`, with steps in `Γ`. -/
structure IsCosetPath (Γ : Set G) (H : Subgroup G) (p : ℕ → G) : Prop where
  zero : p 0 = 1
  step : ∀ i, i + 1 < Nat.card H → (p i)⁻¹ * p (i + 1) ∈ Γ
  mem : ∀ i < Nat.card H, p i ∈ H
  inj : ∀ i < Nat.card H, ∀ j < Nat.card H, p i = p j → i = j

/-- The translates: `g 0 = 1`, `g (i + 1) = g i * ℓ * t i`. -/
def tr (ℓ : G) (t : ℕ → G) : ℕ → G
  | 0 => 1
  | i + 1 => tr ℓ t i * ℓ * t i

/-- The copies `g i * p` one after the other, each of length `L`. -/
def ext (L : ℕ) (g : ℕ → G) (p : ℕ → G) (k : ℕ) : G := g (k / L) * p (k % L)

/-- How often a path of `M` steps uses the colour `c`. -/
def cnt (c : Finset G) (p : ℕ → G) (M : ℕ) : ℕ :=
  ∑ i ∈ range M, if (p i)⁻¹ * p (i + 1) ∈ c then 1 else 0

omit [Fintype G] [DecidableEq G] in
theorem tr_const (ℓ g : G) (i : ℕ) : tr ℓ (fun _ => g) i = (ℓ * g) ^ i := by
  induction i with
  | zero => simp [tr]
  | succ i ih => rw [tr, ih, pow_succ, mul_assoc]

theorem div_mod_succ_of_lt {L k : ℕ} (hL : 0 < L) (h : k % L + 1 < L) :
    (k + 1) / L = k / L ∧ (k + 1) % L = k % L + 1 := by
  rw [Nat.div_mod_unique hL]
  refine ⟨?_, h⟩
  have := Nat.mod_add_div k L
  omega

theorem div_mod_succ_of_eq {L k : ℕ} (hL : 0 < L) (h : k % L + 1 = L) :
    (k + 1) / L = k / L + 1 ∧ (k + 1) % L = 0 := by
  rw [Nat.div_mod_unique hL]
  refine ⟨?_, hL⟩
  have := Nat.mod_add_div k L
  rw [Nat.mul_succ]
  omega

theorem div_mod_add {L a b : ℕ} (hb : b < L) : (a * L + b) / L = a ∧ (a * L + b) % L = b := by
  have hL : 0 < L := by omega
  rw [Nat.div_mod_unique hL]
  exact ⟨by ring, hb⟩

omit [DecidableEq G] in
/-- **The copies of a coset path along distinct cosets make a coset path.** -/
theorem ext_isCosetPath {Γ : Set G} {H H' : Subgroup G} {p : ℕ → G} (hp : IsCosetPath Γ H p)
    (hH : H ≤ H') {t : ℕ → G} (ht : ∀ i, t i ∈ Γ) {q : ℕ} (hq : q * Nat.card H = Nat.card H')
    (hg : ∀ i < q, tr (p (Nat.card H - 1)) t i ∈ H')
    (hdist : ∀ i < q, ∀ j < q, (tr (p (Nat.card H - 1)) t i)⁻¹ * tr (p (Nat.card H - 1)) t j ∈ H →
      i = j) :
    IsCosetPath Γ H' (ext (Nat.card H) (tr (p (Nat.card H - 1)) t) p) := by
  set L := Nat.card H with hLdef
  have hL : 0 < L := Nat.card_pos
  set g := tr (p (L - 1)) t with hgdef
  constructor
  · simp [ext, Nat.zero_div, Nat.zero_mod, hgdef, tr, hp.zero]
  · intro k hk
    simp only [ext]
    by_cases h : k % L + 1 < L
    · obtain ⟨h1, h2⟩ := div_mod_succ_of_lt hL h
      rw [h1, h2, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      exact hp.step _ h
    · have h' : k % L + 1 = L := by have := Nat.mod_lt k hL; omega
      obtain ⟨h1, h2⟩ := div_mod_succ_of_eq hL h'
      rw [h1, h2, hp.zero, mul_one, hgdef, tr, show k % L = L - 1 by omega]
      simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      exact ht _
  · intro k hk
    simp only [ext]
    have hkq : k / L < q := by
      rw [Nat.div_lt_iff_lt_mul hL, hq]; exact hk
    exact H'.mul_mem (hg _ hkq) (hH (hp.mem _ (Nat.mod_lt k hL)))
  · intro k hk k' hk' heq
    simp only [ext] at heq
    have hkq : k / L < q := by rw [Nat.div_lt_iff_lt_mul hL, hq]; exact hk
    have hkq' : k' / L < q := by rw [Nat.div_lt_iff_lt_mul hL, hq]; exact hk'
    have hmem : (g (k / L))⁻¹ * g (k' / L) ∈ H := by
      have : (g (k / L))⁻¹ * g (k' / L) = p (k % L) * (p (k' % L))⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, heq, mul_assoc, mul_inv_cancel, mul_one]
      rw [this]
      exact H.mul_mem (hp.mem _ (Nat.mod_lt k hL)) (H.inv_mem (hp.mem _ (Nat.mod_lt k' hL)))
    have hd := hdist _ hkq _ hkq' hmem
    rw [hd] at heq
    have hm := hp.inj _ (Nat.mod_lt k hL) _ (Nat.mod_lt k' hL) (mul_left_cancel heq)
    rw [← Nat.mod_add_div k L, ← Nat.mod_add_div k' L, hm, hd]

omit [Fintype G] in
/-- **How the copies use a colour**: `q` times as often as the path, plus the steps between
copies. -/
theorem cnt_ext (c : Finset G) {p : ℕ → G} (hp0 : p 0 = 1) (t : ℕ → G) {L : ℕ} (hL : 0 < L) :
    ∀ q : ℕ, 0 < q →
      cnt c (ext L (tr (p (L - 1)) t) p) (q * L - 1) =
        q * cnt c p (L - 1) + ((range (q - 1)).filter fun i => t i ∈ c).card := by
  intro q hq
  induction q with
  | zero => omega
  | succ q ih =>
    rcases Nat.eq_zero_or_pos q with rfl | hq'
    · simp only [zero_add, one_mul, Nat.sub_self, range_zero, filter_empty, card_empty,
        add_zero]
      unfold cnt
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      have h1 : i / L = 0 := Nat.div_eq_of_lt (by omega)
      have h2 : i % L = i := Nat.mod_eq_of_lt (by omega)
      have h3 : (i + 1) / L = 0 := Nat.div_eq_of_lt (by omega)
      have h4 : (i + 1) % L = i + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [ext, h1, h2, h3, h4, tr, one_mul]
    · have e1 : (q + 1) * L - 1 = (q * L - 1) + 1 + (L - 1) := by
        have : 1 ≤ q * L := Nat.one_le_iff_ne_zero.2 (by positivity)
        rw [Nat.succ_mul]; omega
      rw [e1, cnt, sum_range_add, sum_range_succ, ← cnt, ih hq']
      -- the step between copies `q - 1` and `q`
      have hlast : (ext L (tr (p (L - 1)) t) p (q * L - 1))⁻¹ *
          ext L (tr (p (L - 1)) t) p (q * L - 1 + 1) = t (q - 1) := by
        have hqL : q * L - 1 = (q - 1) * L + (L - 1) := by
          rw [Nat.sub_one_mul]; have : L ≤ q * L := Nat.le_mul_of_pos_left L hq'; omega
        have hqL' : q * L - 1 + 1 = q * L + 0 := by
          have : 1 ≤ q * L := Nat.one_le_iff_ne_zero.2 (by positivity); omega
        obtain ⟨a1, a2⟩ := div_mod_add (a := q - 1) (show L - 1 < L by omega)
        obtain ⟨b1, b2⟩ := div_mod_add (a := q) hL
        simp only [ext]
        rw [hqL', b1, b2, hqL, a1, a2]
        obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        simp only [Nat.add_sub_cancel, tr, mul_inv_rev, mul_assoc, inv_mul_cancel_left, hp0,
          mul_one]
      have hblock : ∑ j ∈ range (L - 1),
          (if (ext L (tr (p (L - 1)) t) p (q * L - 1 + 1 + j))⁻¹ *
            ext L (tr (p (L - 1)) t) p (q * L - 1 + 1 + j + 1) ∈ c then 1 else 0) =
          cnt c p (L - 1) := by
        unfold cnt
        refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        have hq1 : 1 ≤ q * L := Nat.one_le_iff_ne_zero.2 (by positivity)
        rw [show q * L - 1 + 1 + j = q * L + j by omega,
          show q * L + j + 1 = q * L + (j + 1) by omega]
        obtain ⟨a1, a2⟩ := div_mod_add (a := q) (show j < L by omega)
        obtain ⟨b1, b2⟩ := div_mod_add (a := q) (show j + 1 < L by omega)
        simp only [ext, a1, a2, b1, b2, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      rw [hlast, hblock]
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      simp only [Nat.add_sub_cancel, card_filter, sum_range_succ]
      ring

omit [Fintype G] [DecidableEq G] in
/-- H ⊔ zpowers ρ is zpowers ρ * H when one of the two is normal. -/
theorem coe_sup_zpowers (H : Subgroup G) (ρ : G) (hN : (Subgroup.zpowers ρ).Normal ∨ H.Normal) :
    ((H ⊔ Subgroup.zpowers ρ : Subgroup G) : Set G) = (Subgroup.zpowers ρ : Set G) * (H : Set G) := by
  rw [sup_comm]
  rcases hN with hN | hN
  · exact Subgroup.normal_mul _ _
  · exact Subgroup.mul_normal _ _

omit [DecidableEq G] in
/-- **Distinct cosets.** If g i H = ρ^i H for every i, and zpowers ρ or H is normal,
then with q the index of H in H ⊔ zpowers ρ the cosets g i H, i < q, are distinct;
q is the least positive power of ρ in H. -/
theorem cosets_distinct (H : Subgroup G) (ρ : G) (hN : (Subgroup.zpowers ρ).Normal ∨ H.Normal)
    (g : ℕ → G) (hg : ∀ i, (ρ ^ i)⁻¹ * g i ∈ H) :
    ∃ q, q * Nat.card H = Nat.card (H ⊔ Subgroup.zpowers ρ : Subgroup G) ∧
      (∀ i, g i ∈ H ⊔ Subgroup.zpowers ρ) ∧
      (∀ i < q, ∀ j < q, (g i)⁻¹ * g j ∈ H → i = j) ∧
      ρ ^ q ∈ H ∧ (∀ i, 0 < i → i < q → ρ ^ i ∉ H) := by
  classical
  have hex : ∃ e, 0 < e ∧ ρ ^ e ∈ H :=
    ⟨orderOf ρ, orderOf_pos ρ, by rw [pow_orderOf_eq_one]; exact one_mem _⟩
  set e := Nat.find hex with hedef
  have he : 0 < e ∧ ρ ^ e ∈ H := Nat.find_spec hex
  have hmin : ∀ i, 0 < i → i < e → ρ ^ i ∉ H := fun i hi hie h =>
    Nat.find_min hex hie ⟨hi, h⟩
  have hlt : ∀ i j, i < j → j < e → (ρ ^ i)⁻¹ * ρ ^ j ∉ H := by
    intro i j hij hje h
    have : (ρ ^ i)⁻¹ * ρ ^ j = ρ ^ (j - i) := by
      rw [inv_mul_eq_iff_eq_mul, ← pow_add, Nat.add_sub_cancel' hij.le]
    rw [this] at h
    exact hmin (j - i) (by omega) (by omega) h
  have key : ∀ i < e, ∀ j < e, (ρ ^ i)⁻¹ * ρ ^ j ∈ H → i = j := by
    intro i hi j hj h
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact absurd h (hlt i j hij hj)
    · rfl
    · have h' := H.inv_mem h
      rw [mul_inv_rev, inv_inv] at h'
      exact absurd h' (hlt j i hij hi)
  have hH' : ∀ i, ∀ h ∈ H, ρ ^ i * h ∈ H ⊔ Subgroup.zpowers ρ := fun i h hh =>
    Subgroup.mul_mem _ (Subgroup.mem_sup_right (Subgroup.npow_mem_zpowers ρ i))
      (Subgroup.mem_sup_left hh)
  -- the elements of H ⊔ zpowers ρ are the ρ ^ i * h, i < e
  let φ : Fin e × H → (H ⊔ Subgroup.zpowers ρ : Subgroup G) :=
    fun x => ⟨ρ ^ (x.1 : ℕ) * x.2, hH' _ _ x.2.2⟩
  have hφ : Function.Bijective φ := by
    constructor
    · rintro ⟨i, h⟩ ⟨j, h'⟩ hij
      simp only [φ, Subtype.mk.injEq] at hij
      have hm : (ρ ^ (i : ℕ))⁻¹ * ρ ^ (j : ℕ) ∈ H := by
        have : (ρ ^ (i : ℕ))⁻¹ * ρ ^ (j : ℕ) = (h : G) * (h' : G)⁻¹ := by
          rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hij, mul_assoc, mul_inv_cancel, mul_one]
        rw [this]; exact H.mul_mem h.2 (H.inv_mem h'.2)
      have hij' := key _ i.2 _ j.2 hm
      have : i = j := Fin.ext hij'
      subst this
      rw [mul_right_inj] at hij
      rw [Subtype.ext hij]
    · rintro ⟨x, hx⟩
      have hx' : x ∈ (Subgroup.zpowers ρ : Set G) * (H : Set G) := by
        rw [← coe_sup_zpowers H ρ hN]; exact hx
      obtain ⟨z, hz, h, hh, rfl⟩ := Set.mem_mul.1 hx'
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
      have hepos : (0 : ℤ) < e := by exact_mod_cast he.1
      set i := (k % (e : ℤ)).toNat with hi
      have hi0 : ((i : ℕ) : ℤ) = k % e := Int.toNat_of_nonneg (Int.emod_nonneg _ hepos.ne')
      have hie : i < e := by
        have := Int.emod_lt_of_pos k hepos
        omega
      refine ⟨(⟨i, hie⟩, ⟨(ρ ^ e) ^ (k / (e : ℤ)) * h, H.mul_mem (H.zpow_mem he.2 _) hh⟩), ?_⟩
      simp only [φ, Subtype.mk.injEq]
      rw [← mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add, hi0]
      congr 2
      have := Int.emod_add_mul_ediv k e
      linarith
  refine ⟨e, ?_, fun i => ?_, ?_, he.2, hmin⟩
  · rw [← Nat.card_congr (Equiv.ofBijective φ hφ), Nat.card_prod, Nat.card_eq_fintype_card (α := Fin e),
      Fintype.card_fin]
  · have := hH' i _ (hg i)
    rwa [mul_inv_cancel_left] at this
  · intro i hi j hj hgij
    apply key i hi j hj
    have : (ρ ^ i)⁻¹ * ρ ^ j =
        ((ρ ^ i)⁻¹ * g i) * ((g i)⁻¹ * g j) * ((ρ ^ j)⁻¹ * g j)⁻¹ := by group
    rw [this]
    exact H.mul_mem (H.mul_mem (hg i) hgij) (H.inv_mem (hg j))

/-! ### Nested coset paths along an ordering of colours -/

theorem greedy_snoc {𝕜 ι : Type*} [DecidableEq ι] [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (f : Finset ι → 𝕜) (l : List ι) (a : ι) :
    BasePolytope.greedy f (l ++ [a]) =
      BasePolytope.greedy f l + Pi.single a (f (l.toFinset ∪ {a}) - f l.toFinset) := by
  rw [BasePolytope.greedy_append]
  simp [BasePolytope.greedy, BasePolytope.contract]

/-- The colours: pairwise equal or disjoint. -/
def Colours (C : Finset (Finset G)) : Prop := ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → Disjoint c c'

/-- A nested coset path for the ordering `σ` of colours of `C`: a coset path of the subgroup
the colours generate, using each colour as often as the greedy vertex of the rank says,
scaled by the share of the group it covers. -/
structure Nested (Γ : Set G) (C : Finset (Finset G)) (σ : List (Finset G)) (p : ℕ → G) :
    Prop where
  path : IsCosetPath Γ (gen σ.toFinset) p
  count : ∀ c ∈ C, (cnt c p (Nat.card (gen σ.toFinset) - 1) : ℚ) * Fintype.card G =
    Nat.card (gen σ.toFinset) * BasePolytope.greedy rank σ c

theorem nested_nil (Γ : Set G) (C : Finset (Finset G)) :
    Nested Γ C [] (fun _ => 1) := by
  have h1 : Nat.card (gen ((∅ : Finset (Finset G)))) = 1 := by
    rw [gen_empty, Subgroup.card_bot]
  refine ⟨⟨rfl, fun i hi => ?_, fun i hi => ?_, fun i hi j hj _ => ?_⟩, fun c _ => ?_⟩
  · simp only [List.toFinset_nil, h1] at hi; omega
  · simp only [List.toFinset_nil, h1] at hi
    exact one_mem _
  · simp only [List.toFinset_nil, h1] at hi hj; omega
  · simp [cnt, BasePolytope.greedy, h1]

/-- **One more colour.** If the copies of a nested path along translates `t i` of the colour
`c` make a coset path of the larger subgroup, it is the nested path of the longer ordering. -/
theorem nested_snoc {Γ : Set G} {C : Finset (Finset G)} (hC : Colours C) {σ : List (Finset G)}
    {c : Finset G} (hc : c ∈ C) (hcσ : c ∉ σ) {p : ℕ → G}
    (hN : Nested Γ C σ p) {q : ℕ} (hq0 : 0 < q) {t : ℕ → G} (ht : ∀ i, t i ∈ c)
    (hq : q * Nat.card (gen σ.toFinset) = Nat.card (gen (σ ++ [c]).toFinset))
    (hpath : IsCosetPath Γ (gen (σ ++ [c]).toFinset)
      (ext (Nat.card (gen σ.toFinset)) (tr (p (Nat.card (gen σ.toFinset) - 1)) t) p)) :
    Nested Γ C (σ ++ [c])
      (ext (Nat.card (gen σ.toFinset)) (tr (p (Nat.card (gen σ.toFinset) - 1)) t) p) := by
  refine ⟨hpath, fun c' hc' => ?_⟩
  set L := Nat.card (gen σ.toFinset) with hL
  have hLpos : 0 < L := Nat.card_pos
  rw [← hq, cnt_ext c' hN.path.zero t hLpos q hq0, greedy_snoc]
  have hold := hN.count c' hc'
  have hgσc : BasePolytope.greedy rank σ c = 0 := BasePolytope.greedy_apply_of_notMem _ hcσ
  have htoF : (σ ++ [c]).toFinset = σ.toFinset ∪ {c} := by
    rw [List.toFinset_append]; simp
  have hrank : rank (σ.toFinset ∪ {c}) - rank σ.toFinset =
      (Fintype.card G : ℚ) / L - Fintype.card G / (q * L) := by
    simp only [rank]
    rw [← htoF, ← hq, hL]
    push_cast
    ring
  by_cases hcc : c' = c
  · subst hcc
    have hfilt : ((range (q - 1)).filter fun i => t i ∈ c') = range (q - 1) :=
      filter_true_of_mem fun i _ => ht i
    rw [hfilt, card_range, Pi.add_apply, Pi.single_eq_same, hgσc, hrank]
    rw [hgσc, mul_zero] at hold
    have hcnt0 : (cnt c' p (L - 1) : ℚ) = 0 := by
      have hG : (0 : ℚ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
      have := hold
      rw [mul_eq_zero] at this
      rcases this with h | h
      · exact h
      · exact absurd h hG.ne'
    push_cast
    rw [Nat.cast_sub (by omega), hcnt0]
    have hLq : (0 : ℚ) < L := by exact_mod_cast hLpos
    have hqq : (0 : ℚ) < q := by exact_mod_cast hq0
    field_simp
    ring
  · have hdisj := hC c' hc' c hc hcc
    have hfilt : ((range (q - 1)).filter fun i => t i ∈ c') = ∅ :=
      filter_false_of_mem fun i _ h => disjoint_left.1 hdisj h (ht i)
    rw [hfilt, card_empty, add_zero, Pi.add_apply, Pi.single_eq_of_ne hcc, add_zero]
    push_cast
    rw [mul_assoc, hold]
    ring

end FairCayley
