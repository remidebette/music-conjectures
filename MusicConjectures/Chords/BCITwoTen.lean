module

public import MusicConjectures.Chords.BCIConstantCounts
public import MusicConjectures.Chords.BCIFourPQ
public import KnownResultsPaperLib.Combinatorics.Additive.CyclicDifferenceSetsTwo
public import Mathlib.GroupTheory.GroupAction.CardCommute

/-!
# The note clock of 210 notes is BCI

`isBCI_210`: two chords on `210 = 2 * 3 * 5 * 7` notes with the same web are affine images of each
other, with no hypothesis. This is the last number up to 300 for which it was open here. The cyclic
step is not proved for every group on 210 or on 30 points; it is proved here for the groups of webs,
on the notes (`webStep_210`) and on the 30 classes of 7 notes (`webStepOn_210`).

Let `K` be a group of symmetries of the web of `A`, seen on the notes, that holds the translation
`r` by 1 and a second full cycle `c'`. Take the smallest parts of a partition that `K` keeps, of `d`
notes. If `d` is not a prime, `K` is 2-transitive on one part, by the theorem of Burnside and Schur.

* `d = 210`: `A` is a difference set, and there are only trivial ones.
* `d` = 30, 70, 105: 7, 3 or 2 large parts (`affineEquiv_of_largeParts`).
* `d` = 7, 14, 21, 35, 42: the step is made on one part after the other.
* `d` = 5, 6, 10, 15: the step is made on the parts, then inside parts of `7 d` notes.
* `d` = 2, 3: the same if `K` is not primitive on the 105 or 70 parts. If it is, it is
  2-transitive on them: `affineEquiv_or_constCounts`.

`affineEquiv_or_constCounts`: `N` parts of `q` notes, `(N, q)` = (105, 2), (70, 3), (30, 7), and a
group 2-transitive on them. All the parts but at most one have the same number `s` of notes of `A`
(`BCIPieceSizes.lean`). For `s` = 0 or `q`, `A` and `B` are affine images. If not, a subgroup that
commutes with the translation by `N` is 2-transitive on the parts (`BCIPartKernel.lean`). It keeps a
graph with one neighbour in each other part, which gives `q` large parts
(`BCISectionGraph.lean`, `BCISectionCases.lean`), unless the interval counts do not depend on the
part (`BCIConstantCounts.lean`). This is impossible for `q` = 2 and 3; for `q = 7` it gives the step
on the 30 parts, as the elements of order 5 of the group fix no part.
-/

@[expose] public section

namespace OrbitCover

open Finset ZMod MulAction Equiv.Perm
open scoped Pointwise

namespace Squarefree

/-! ### Groups on the parts -/

section Parts

variable {n N : ℕ} [NeZero n] {A B : Finset (ZMod n)} {K : Subgroup (Equiv.Perm (ZMod n))}

theorem addRight_mem_of_one_mem (hr : Equiv.addRight (1 : ZMod n) ∈ K) (t : ZMod n) :
    Equiv.addRight t ∈ K := by
  have h1 := pow_mem hr t.val
  rwa [show (Equiv.addRight (1 : ZMod n)) ^ t.val = Equiv.addRight t from Equiv.ext fun x => by
    rw [addRight_one_pow, nsmul_one, ZMod.natCast_zmod_val]; rfl] at h1

/-- The group that `K` induces on the classes modulo `N`. -/
abbrev partGroup (K : Subgroup (Equiv.Perm (ZMod n))) (N : ℕ) :
    Subgroup (Equiv.Perm (Quotient (SameCycle.setoid (Equiv.addRight (1 : ZMod n) ^ N)))) :=
  (K.subgroupOf (orbKeep (Equiv.addRight (1 : ZMod n) ^ N))).map
    (orbMap (Equiv.addRight (1 : ZMod n) ^ N))

theorem mem_partGroup (hN : N ∣ n) (hr : Equiv.addRight 1 ∈ K)
    (hH : K ≤ orbKeep (Equiv.addRight (1 : ZMod n) ^ N)) : ∃ z ∈ partGroup K N, IsFullCycle N z :=
  ⟨orbMap _ ⟨_, hH hr⟩, Subgroup.mem_map_of_mem _
    (show (⟨_, hH hr⟩ : orbKeep (Equiv.addRight (1 : ZMod n) ^ N)) ∈ K.subgroupOf _ from hr),
    (isFullCycle_addRight_one n).quotient hN (fun _ _ => Iff.rfl) (hH hr)⟩

theorem isPretransitive_partGroup (hN : N ∣ n) (hr : Equiv.addRight 1 ∈ K)
    (hH : K ≤ orbKeep (Equiv.addRight (1 : ZMod n) ^ N)) : IsPretransitive (partGroup K N)
      (Quotient (SameCycle.setoid (Equiv.addRight (1 : ZMod n) ^ N))) := by
  obtain ⟨z, hz, hf⟩ := mem_partGroup hN hr hH
  refine ⟨fun x y => ?_⟩
  obtain ⟨k, hk⟩ := hf.trans x y
  exact ⟨⟨_, zpow_mem hz k⟩, hk⟩

/-- A group that is primitive on `N` parts, `N` not a prime, is 2-transitive on them. -/
theorem twoTransParts_of_isPreprimitive (hN : N ∣ n) (h1 : 1 < N) (hNp : ¬ N.Prime)
    (hK : K ≤ (webGroup (A : Set (ZMod n))).map (MonoidHom.fst _ _)) (hr : Equiv.addRight 1 ∈ K)
    (hH : K ≤ orbKeep (Equiv.addRight (1 : ZMod n) ^ N))
    (hP : IsPreprimitive (partGroup K N)
      (Quotient (SameCycle.setoid (Equiv.addRight (1 : ZMod n) ^ N)))) :
    TwoTransParts (ZMod.castHom hN (ZMod N)) A
      (webGroup (A : Set (ZMod n)) ⊓ K.comap (MonoidHom.fst _ _)) := by
  have horb : ∀ {x y}, (Equiv.addRight (1 : ZMod n) ^ N).SameCycle x y ↔
      ZMod.castHom hN (ZMod N) x = ZMod.castHom hN (ZMod N) y := sameCycle_addRight_pow_iff hN
  obtain ⟨z, hz, hf⟩ := mem_partGroup hN hr hH
  have h3 := two_pretransitive_of_isFullCycle hf hz h1 hNp
  rw [is_two_pretransitive_iff] at h3
  refine ⟨inf_le_left, fun t => ⟨addRight_mem_webGroup _ t, addRight_mem_of_one_mem hr t⟩,
    fun g hg x y => by rw [← horb, ← horb]; exact hH hg.2 x y, fun p q p' q' h4 h5 => ?_⟩
  obtain ⟨⟨_, ⟨g, hg, rfl⟩⟩, h6, h7⟩ := h3 (a := Quotient.mk _ p) (b := Quotient.mk _ q)
    (c := Quotient.mk _ p') (d := Quotient.mk _ q') (fun h => h4 (horb.1 (mk_eq_mk.1 h)))
    fun h => h5 (horb.1 (mk_eq_mk.1 h))
  obtain ⟨w, hw, h8⟩ := hK hg
  have h8 : w.1 = g.1 := h8
  exact ⟨w, ⟨hw, by change w.1 ∈ K; rw [h8]; exact hg⟩, by rw [h8]; exact horb.1 (mk_eq_mk.1 h6),
    by rw [h8]; exact horb.1 (mk_eq_mk.1 h7)⟩

end Parts

/-- **Small parts.** Two chords with isomorphic webs, and a group of symmetries that is 2-transitive
on 105 pairs, 70 triples or 30 blocks of 7 notes: the chords are affine images of each other, or the
interval counts do not depend on the part. -/
theorem affineEquiv_or_constCounts {n N q : ℕ} [NeZero n] [NeZero N] {π : ZMod n →+* ZMod N}
    {A B : Finset (ZMod n)} {G : Subgroup (Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n))}
    (hNq : LargeParts q N) (hn : n = N * q) (hA : chordPer (A : Set (ZMod n)) = ⊥)
    (hB : chordPer (B : Set (ZMod n)) = ⊥) {a b : Equiv.Perm (ZMod n)}
    (hab : WebIso (A : Set (ZMod n)) B a b) (ha : ∀ x y, π x = π y ↔ π (a x) = π (a y))
    (hG : TwoTransParts π A G) (hc : a⁻¹ * Equiv.addRight 1 * a ∈ G.map (MonoidHom.fst _ _)) :
    AffineEquiv A B ∨ ConstCounts π A ∧ ∃ s, 0 < s ∧ s < q ∧
      (∃ r₀, ∀ r, r ≠ r₀ → pieceCard π A r = s) ∧ ∃ C, TwoTransParts π A C ∧
        (∀ w ∈ C, ∀ x, w.1 (x + N) = w.1 x + N) ∧
          ∀ g ∈ G, ∃ w ∈ C, ∀ x, π (w.1 x) = π ((g ^ (q - 1)).1 x) := by
  have hq : q.Prime := by rcases hNq with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have hcop : N.Coprime q := by
    rcases hNq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hcop' : (q - 1).Coprime (N - 1) := by
    rcases hNq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hN : q + 2 < N := by rcases hNq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hD : OnlyTrivialDifferenceSets N := by
    rcases hNq with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · convert onlyTrivialDifferenceSets_105
    · convert onlyTrivialDifferenceSets_70
    · convert onlyTrivialDifferenceSets_of_prime (n := 30) (by norm_num)
  obtain ⟨s, hsq, r₀, hs⟩ := exists_pieceCard_eq hn hq.pos hN hD hG.le hG.cls hG.two
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · exact .inl (affineEquiv_of_pieceCard_eq_zero hn hcop hq hA hab ha hs)
  rcases hsq.eq_or_lt with rfl | hsq
  · exact .inl (affineEquiv_of_pieceCard_eq hn hcop hq hA hab ha hs)
  obtain ⟨d, hd, hd1⟩ := hc
  have hd1 : d.1 = a⁻¹ * Equiv.addRight 1 * a := hd1
  have hdf : IsFullCycle n d.1 := by
    rw [hd1]; simpa using (isFullCycle_addRight_one n).conj_by a⁻¹
  obtain ⟨C, hCG, hC, hcomm, ⟨g, hg, hgd⟩, hpow⟩ :=
    hG.exists_commuting hn hcop hq (by omega) hcop' hA hs0 hsq hs hd hdf
  by_cases hconst : ConstCounts π A
  · exact .inr ⟨hconst, s, hs0, hsq, ⟨r₀, hs⟩, C, hC, hcomm, hpow⟩
  left
  simp only [ConstCounts, not_forall] at hconst
  obtain ⟨d₀, v₀, hd₀, hv₀, hne⟩ := hconst
  obtain ⟨S, hS⟩ := exists_isSection hC hn hcop hq hcomm hd₀ hv₀ hne
  obtain ⟨S, hS, h0⟩ : ∃ S', IsSection π C S' ∧
      ∀ d ∈ S', ∀ v, π v = 0 → v ≠ 0 → sectionCount S' (d + v) = 0 := by
    rcases hNq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hS.count_eq_zero_pairs hC hn hcomm
    · exact ⟨S, hS, hS.count_eq_zero_seventy hC hn hcomm⟩
    · exact ⟨S, hS, hS.count_eq_zero_thirty hC hn hcomm⟩
  refine hS.affineEquiv hC hn hcop hNq h0 hA hB (hab.mul_inv (hG.le hg)) ⟨_, hgd, ?_⟩
  change g.1 * d.1 * g.1⁻¹ = _
  rw [hd1]
  simp [mul_assoc]

/-! ### The step from elements without fixed points -/

/-- **The step for a group whose elements of `ℓ`-power order fix no point**, for `N` not a multiple
of `ℓ ^ 2`: a Sylow `ℓ`-subgroup has order `ℓ`. -/
theorem stepIn_of_semiregular {N : ℕ} {Y : Type*} [Finite Y] {H : Subgroup (Equiv.Perm Y)}
    (hN : ∀ ℓ, IsMaxPrime ℓ N → ¬ ℓ * ℓ ∣ N)
    (hfree : ∀ ℓ, IsMaxPrime ℓ N → ∀ g ∈ H, ∀ k, g ^ ℓ ^ k = 1 → ∀ x, g x = x → g = 1) :
    StepIn N H := by
  classical
  intro c hc c' hc' h h' ℓ hℓ
  have : Fact ℓ.Prime := ⟨hℓ.prime⟩
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨1, one_mem _, fun x => (hY.false x).elim⟩
  obtain ⟨y₀⟩ := id hY
  have hM : N / ℓ * ℓ = N := Nat.div_mul_cancel hℓ.dvd
  have hM0 : N / ℓ ≠ 0 := fun h0 => by
    have := h.pos
    rw [← hM, h0, zero_mul] at this
    exact lt_irrefl _ this
  have hone : ∀ {d : Equiv.Perm Y}, IsFullCycle N d → (d ^ (N / ℓ)) ^ ℓ ^ 1 = 1 := fun hd => by
    rw [pow_one, ← pow_mul, hM, hd.pow_eq_one]
  have hord : ∀ {d : Equiv.Perm Y}, IsFullCycle N d → orderOf (d ^ (N / ℓ)) = ℓ := fun hd => by
    refine orderOf_eq_prime (by simpa using hone hd) fun h1 => ?_
    have h2 := (hd.free y₀ (N / ℓ)).1 (by rw [h1]; rfl)
    have h3 := Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) h2
    have := hℓ.prime.two_le
    have := Nat.pos_of_ne_zero hM0
    nlinarith
  obtain ⟨Q, hQ, hu, g, hg, hu'⟩ := exists_isPGroup_conj_mem (pow_mem hc (N / ℓ))
    (pow_mem hc' (N / ℓ)) (hone h) (hone h')
  rw [← conj_pow] at hu'
  -- the group `R` has `ℓ` elements
  let R := Q ⊓ H
  have hR : IsPGroup ℓ R := hQ.to_le inf_le_left
  have := Fintype.ofFinite Y
  have := Fintype.ofFinite R
  have hstab : ∀ y : Y, stabilizer R y = ⊥ := fun y => by
    rw [eq_bot_iff]
    intro w hw
    obtain ⟨k, hk⟩ := hR w
    exact Subtype.ext (hfree ℓ hℓ w.1 w.2.2 k (congrArg Subtype.val hk) y hw)
  have hcard : Nat.card R ∣ N := by
    have h1 := card_eq_sum_card_group_div_card_stabilizer R Y
    have h2 : ∀ ω : Quotient (orbitRel R Y),
        Fintype.card R / Fintype.card (stabilizer R ω.out) = Fintype.card R := fun ω => by
      rw [← Nat.card_eq_fintype_card (α := stabilizer R ω.out), hstab, Subgroup.card_bot,
        Nat.div_one]
    rw [sum_congr rfl fun ω _ => h2 ω, sum_const, smul_eq_mul, ← Nat.card_eq_fintype_card,
      h.card_eq, ← Nat.card_eq_fintype_card] at h1
    exact ⟨_, h1.trans (mul_comm _ _)⟩
  have hle : Nat.card R ≤ ℓ := by
    obtain ⟨k, hk⟩ := hR.exists_card_eq
    rw [hk]
    have : k < 2 := by
      by_contra! h2
      exact hN ℓ hℓ (((pow_two ℓ) ▸ pow_dvd_pow ℓ h2).trans (hk ▸ hcard))
    calc ℓ ^ k ≤ ℓ ^ 1 := Nat.pow_le_pow_right hℓ.prime.pos (by omega)
      _ = ℓ := pow_one ℓ
  have hz : ∀ {d : Equiv.Perm Y}, IsFullCycle N d → d ^ (N / ℓ) ∈ R →
      Subgroup.zpowers (d ^ (N / ℓ)) = R := fun hd hdR =>
    Subgroup.eq_of_le_of_card_ge ((Subgroup.zpowers_le).2 hdR)
      (by rw [Nat.card_zpowers, hord hd]; exact hle)
  have h1 := (hz h ⟨hu, pow_mem hc _⟩).trans
    (hz (h'.conj_by g) ⟨hu', pow_mem (conj_mem_of_mem hg hc') _⟩).symm
  have key : ∀ (f : Equiv.Perm Y) x y, f.SameCycle x y ↔ ∃ g ∈ Subgroup.zpowers f, g x = y :=
    fun f x y => ⟨fun ⟨j, hj⟩ => ⟨_, ⟨j, rfl⟩, hj⟩, fun ⟨_, ⟨j, rfl⟩, hj⟩ => ⟨j, hj⟩⟩
  exact ⟨g, hg, fun x y => by rw [key, key, h1]⟩

/-! ### The step on the 30 parts -/

/-- **The step on 30 blocks of 7 notes**, for equal interval counts. -/
theorem ConstCounts.stepIn_partGroup {n : ℕ} [NeZero n] {A : Finset (ZMod n)}
    {K : Subgroup (Equiv.Perm (ZMod n))} (hn : n = 30 * 7) (h30 : 30 ∣ n)
    (h : ConstCounts (ZMod.castHom h30 (ZMod 30)) A) (hA : chordPer (A : Set (ZMod n)) = ⊥)
    (hK : K ≤ (webGroup (A : Set (ZMod n))).map (MonoidHom.fst _ _))
    {s : ℕ} (hs0 : 0 < s) (hsq : s < 7) {r₀ : ZMod 30}
    (hs : ∀ r, r ≠ r₀ → pieceCard (ZMod.castHom h30 (ZMod 30)) A r = s)
    {C : Subgroup (Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n))}
    (hC : TwoTransParts (ZMod.castHom h30 (ZMod 30)) A C)
    (hcomm : ∀ w ∈ C, ∀ x, w.1 (x + (30 : ℕ)) = w.1 x + (30 : ℕ))
    (hpow : ∀ g ∈ webGroup (A : Set (ZMod n)) ⊓ K.comap (MonoidHom.fst _ _), ∃ w ∈ C, ∀ x,
      ZMod.castHom h30 (ZMod 30) (w.1 x) = ZMod.castHom h30 (ZMod 30) ((g ^ (7 - 1)).1 x)) :
    StepIn 30 (partGroup K 30) := by
  have hmax : ∀ ℓ, IsMaxPrime ℓ 30 → ℓ = 5 := fun ℓ hℓ => by
    have h1 := hℓ.le 5 (by norm_num) (by norm_num)
    have h2 := Nat.le_of_dvd (by norm_num) hℓ.dvd
    have h3 := hℓ.prime
    have h4 := hℓ.dvd
    interval_cases ℓ <;> first | rfl | (exfalso; revert h4; decide) | (exfalso; revert h3; norm_num)
  set π := ZMod.castHom h30 (ZMod 30) with hπ
  have horb : ∀ {x y}, (Equiv.addRight (1 : ZMod n) ^ 30).SameCycle x y ↔ π x = π y :=
    sameCycle_addRight_pow_iff h30
  refine stepIn_of_semiregular (fun ℓ hℓ => by rw [hmax ℓ hℓ]; norm_num) fun ℓ hℓ => ?_
  obtain rfl := hmax ℓ hℓ
  rintro _ ⟨g, hg, rfl⟩ k hk x hx
  obtain ⟨x, rfl⟩ := Quotient.exists_rep x
  obtain ⟨w, hw, hwg⟩ := hK (show g.1 ∈ K from hg)
  have hwg : w.1 = g.1 := hwg
  have hwK : w.1 ∈ K := by rw [hwg]; exact hg
  -- on the parts
  have hG : ∀ (j : ℕ) y, (orbMap (Equiv.addRight (1 : ZMod n) ^ 30) g ^ j) (Quotient.mk _ y) =
      Quotient.mk _ ((w.1 ^ j) y) := fun j y => by
    rw [← map_pow, orbMap_mk, hwg]; rfl
  obtain ⟨v, hv, hvw⟩ := hpow w ⟨hw, hwK⟩
  have hvw : ∀ y, π (v.1 y) = π ((w.1 ^ 6) y) := hvw
  have hcls : ∀ {f : Equiv.Perm (ZMod n)}, f ∈ K → f ∈ orbKeep (Equiv.addRight (1 : ZMod n) ^ 30) →
      ∀ y z, π y = π z → π (f y) = π (f z) := fun _ hf y z h1 => horb.1 ((hf y z).1 (horb.2 h1))
  have hwo : w.1 ∈ orbKeep (Equiv.addRight (1 : ZMod n) ^ 30) := by rw [hwg]; exact g.2
  have hvj : ∀ (j : ℕ) y, π ((v.1 ^ j) y) = π ((w.1 ^ (6 * j)) y) := fun j => by
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro y
      rw [pow_succ', Equiv.Perm.mul_apply, hvw, Nat.mul_succ, add_comm, pow_add,
        Equiv.Perm.mul_apply]
      exact hcls (pow_mem hwK 6) (pow_mem hwo 6) _ _ (ih y)
  have hwk : ∀ (i : ℕ) y, π ((w.1 ^ (5 ^ k * i)) y) = π y := fun i => by
    have h1 : ∀ y, π ((w.1 ^ 5 ^ k) y) = π y := fun y => by
      refine (horb.1 (mk_eq_mk.1 ?_)).symm
      rw [← hG, hk]; rfl
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro y
      rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, ih, h1]
  -- a power of `v` of order a power of 5, that acts on the parts as `v` does
  have hv7 : (v.1 ^ (5 ^ k)) ^ 7 = 1 := by
    have hq : Nat.Prime 7 := by norm_num
    have hNq : Nat.Coprime 30 7 := by norm_num
    let ρ : ZMod n →+* ZMod 7 := ZMod.castHom ⟨30, by rw [hn]⟩ _
    refine Equiv.ext fun y => ?_
    set f := v ^ (5 ^ k) with hf
    have hfC : f ∈ C := pow_mem hv _
    have hf1 : v.1 ^ (5 ^ k) = f.1 := rfl
    rw [hf1]
    set t := f.1 y - y with ht
    have ht0 : π t = 0 := by
      rw [ht, map_sub, ← hf1, hvj, mul_comm, hwk, sub_self]
    have h1 : ∀ j : ℕ, (f.1 ^ j) y = y + j • t := fun j => by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, apply_add_of_commute hn hNq hq (hcomm f hfC)
          (by rw [map_nsmul, ht0, smul_zero]), succ_nsmul, ht]
        ring
    rw [h1, Equiv.Perm.one_apply, add_eq_left]
    refine eq_of_coords hn hNq (π := π) (ρ := ρ) (by rw [map_nsmul, ht0, smul_zero, map_zero]) ?_
    rw [map_nsmul, nsmul_eq_mul, map_zero]
    exact zero_mul _
  obtain ⟨i, hi⟩ : ∃ i, 7 * i ≡ 1 [MOD 5 ^ k] := by
    obtain ⟨i, hi⟩ := Nat.exists_mul_mod_eq_of_coprime 1
      (Nat.Coprime.pow_right k (by norm_num : Nat.Coprime 7 5)) (pow_ne_zero k (by norm_num))
    exact ⟨i, hi.2⟩
  have h6x : ∀ j : ℕ, π ((w.1 ^ j) x) = π x := fun j => by
    refine (horb.1 (mk_eq_mk.1 ?_)).symm
    rw [← hG]
    exact (pow_apply_eq_self_of_apply_eq_self hx j).symm
  have hred : ∀ j y, π ((w.1 ^ j) y) = π ((w.1 ^ (j % 5 ^ k)) y) := fun j y => by
    conv_lhs => rw [← Nat.div_add_mod j (5 ^ k), pow_add, Equiv.Perm.mul_apply, hwk]
  have hall := h.fixes_all hC hn hcomm hA hs0 hsq hs (w := v ^ (7 * i)) (pow_mem hv _) (k := k)
    (by
      change (v.1 ^ (7 * i)) ^ 5 ^ k = 1
      rw [← pow_mul, show 7 * i * 5 ^ k = 5 ^ k * 7 * i by ring, pow_mul, pow_mul, hv7, one_pow])
    (x₀ := x) (by
      change π ((v.1 ^ (7 * i)) x) = π x
      rw [hvj, h6x])
  have h6 : ∀ y, π ((w.1 ^ 6) y) = π y := fun y => by
    have h1 : π ((v.1 ^ (7 * i)) y) = π y := hall y
    rw [hvj, hred] at h1
    rw [hred, ← h1]
    congr 3
    exact ((hi.mul_left 6).trans (by rw [mul_one])).symm
  have h1 : orbMap (Equiv.addRight (1 : ZMod n) ^ 30) g ^ 6 = 1 := Equiv.ext fun y => by
    obtain ⟨y, rfl⟩ := Quotient.exists_rep y
    rw [hG]
    exact mk_eq_mk.2 (horb.2 (h6 y))
  have h2 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one hk)
  rw [(Nat.Coprime.pow_right k (by norm_num : Nat.Coprime 6 5)).gcd_eq_one, Nat.dvd_one,
    orderOf_eq_one_iff] at h2
  exact h2

/-! ### The two steps -/

private theorem lt_five_of_dvd_six (e : ℕ) (h : e ∣ 6) (h1 : e ≠ 6) : e < 5 := by
  have := Nat.le_of_dvd (by norm_num) h
  interval_cases e <;> revert h h1 <;> decide

private theorem lt_seven_of_dvd_ten (e : ℕ) (h : e ∣ 10) (h1 : e ≠ 10) : e < 7 := by
  have := Nat.le_of_dvd (by norm_num) h
  interval_cases e <;> revert h h1 <;> decide

private theorem isMaxPrime_seven : IsMaxPrime 7 210 := ⟨by norm_num, by norm_num, fun q hq hd => by
  rw [show 210 = 2 * 3 * 5 * 7 by norm_num, Nat.Prime.dvd_mul hq, Nat.Prime.dvd_mul hq,
    Nat.Prime.dvd_mul hq] at hd
  rcases hd with ((h | h) | h) | h <;> have := Nat.le_of_dvd (by norm_num) h <;> omega⟩

private theorem isMaxPrime_five : IsMaxPrime 5 30 := ⟨by norm_num, by norm_num, fun q hq hd => by
  rw [show 30 = 2 * 3 * 5 by norm_num, Nat.Prime.dvd_mul hq, Nat.Prime.dvd_mul hq] at hd
  rcases hd with (h | h) | h <;> have := Nat.le_of_dvd (by norm_num) h <;> omega⟩

private theorem blockStep_five_six : BlockStep 5 6 :=
  blockStep_of_lt_two_mul Nat.prime_five (by norm_num) (by norm_num) (by decide +kernel)

private theorem blockStep_seven_ten : BlockStep 7 10 :=
  blockStep_of_lt_two_mul Nat.prime_seven (by norm_num) (by norm_num) (by decide +kernel)

/-- **The step on the 30 classes of 7 notes.** -/
theorem webStepOn_210 : WebStepOn 210 30 := by
  intro A B a b hA hB hab
  refine or_iff_not_imp_left.2 fun hne K hK hr hc hH => ?_
  have h30 : 30 ∣ 210 := by norm_num
  have := isPretransitive_partGroup h30 hr hH
  by_cases hP : IsPreprimitive (partGroup K 30)
      (Quotient (SameCycle.setoid (Equiv.addRight (1 : ZMod 210) ^ 30)))
  · have hG := twoTransParts_of_isPreprimitive h30 (by norm_num) (by norm_num) hK hr hH hP
    obtain ⟨w, hw, hwc⟩ := hK hc
    rcases affineEquiv_or_constCounts (.inr (.inr ⟨rfl, rfl⟩)) rfl hA hB hab
      (castHom_eq_iff_of_mem_orbKeep h30 (hH hc)) hG
      ⟨w, ⟨hw, by change w.1 ∈ K; rw [show w.1 = _ from hwc]; exact hc⟩, hwc⟩ with
      h | ⟨h, s, hs0, hsq, ⟨r₀, hs⟩, C, hC, hcomm, hpow⟩
    · exact (hne h).elim
    · exact h.stepIn_partGroup rfl h30 hA hK hs0 hsq hs hC hcomm hpow
  · obtain ⟨E, hE, hE1, hE2⟩ := exists_setoid_of_not_isPreprimitive hP
    exact stepIn_of_blocks (k := 6) isMaxPrime_five lt_five_of_dvd_six (by norm_num)
      blockStep_five_six E hE hE1 hE2

/-- **The step on 210 notes.** -/
theorem webStep_210 : WebStep 210 := by
  intro A B a b hA hB hab
  refine or_iff_not_imp_left.2 fun hne K hK hr hc ℓ hℓ => ?_
  have hmax := isMaxPrime_seven
  obtain rfl : ℓ = 7 := le_antisymm (hmax.le _ hℓ.prime hℓ.dvd) (hℓ.le _ hmax.prime hmax.dvd)
  have h7 : Nat.Prime 7 := hmax.prime
  set r := Equiv.addRight (1 : ZMod 210) with hr'
  set c' := a⁻¹ * r * a with hc'
  have hf : IsFullCycle 210 r := isFullCycle_addRight_one 210
  have hf' : IsFullCycle 210 c' := by simpa [hc'] using hf.conj_by a⁻¹
  have : Fact (1 < 210) := ⟨by norm_num⟩
  obtain ⟨M, d, hMd, hd1, hH, hs, S, h0S, hS, hprim, z, hz⟩ :=
    exists_minimal_blocks hf hf' hr hc (by norm_num) (0 : ZMod 210)
  have h2 : ¬ d.Prime → TransAtZero K M := fun hd p p' hp hp' h3 h4 =>
    exists_apply_eq_of_isPreprimitive hprim hz hd1 hd h0S ((hS _).1 hp) ((hS _).1 hp') h3 h4
  -- the step inside the parts
  have inside : ∀ {c'' M e}, IsFullCycle 210 c'' → c'' ∈ K → M * (7 * e) = 210 → e < 7 →
      (∀ x y, (r ^ M).SameCycle x y ↔ (c'' ^ M).SameCycle x y) → Aligned K r c'' (210 / 7) :=
    fun {c'' M e} h'' hc'' hd he hs => exists_step_partwise hf h'' hr hc'' hd
      (by rintro rfl; omega) (cyclicStep_mul_of_lt h7 he) hs
      (hmax.of_dvd (hd ▸ dvd_mul_left _ _) (dvd_mul_right _ _))
  -- the step on the parts, then inside the new ones
  have above : ∀ {M'}, M = 7 * M' → StepIn M (partGroup K M) →
      ∃ g ∈ K, ∀ x y, (r ^ M').SameCycle x y ↔ ((g * c' * g⁻¹) ^ M').SameCycle x y := by
    rintro M' rfl h3
    have := exists_step_quotient hf hf' hr hc ⟨d, hMd.symm⟩ h3 hs hH
      (hmax.of_dvd ⟨d, hMd.symm⟩ (dvd_mul_right _ _))
    rwa [Nat.mul_div_cancel_left _ h7.pos] at this
  have small : ∀ {M'}, M = 7 * M' → M' * (7 * d) = 210 → d < 7 → StepIn M (partGroup K M) →
      Aligned K r c' (210 / 7) := fun h hMd2 hd h3 => by
    obtain ⟨g, hg, h4⟩ := above h h3
    exact (inside (hf'.conj_by g) (conj_mem_of_mem hg hc) hMd2 hd h4).of_conj hg
  -- blocks of 10 or 15 notes
  have mid : ∀ {M'}, M = 7 * M' → M' * (7 * d) = 210 → M' < 7 → 0 < M' →
      (∀ e, e ∣ d → e ≠ d → e < 7) → ¬ 7 ∣ d → BlockStep 7 d → Aligned K r c' (210 / 7) := by
    rintro M' rfl hMd2 hM' hM0 h3 h4 h5
    obtain ⟨g, hg, h6⟩ := above rfl (cyclicStep_mul_of_lt h7 hM' _ _)
    exact (exists_step_partwise_of_blocks (hmax.of_dvd (hMd2 ▸ dvd_mul_left _ _)
      (dvd_mul_right _ _)) h3 h4 h5 hd1 hf (hf'.conj_by g) hr (conj_mem_of_mem hg hc) hMd2 hM0.ne'
      hH h6).of_conj hg
  -- pairs and triples
  have pairs : ∀ {k}, M = 7 * k → LargeParts d M → (∀ e, e ∣ k → e ≠ k → e < 7) → ¬ 7 ∣ k →
      BlockStep 7 k → d ≠ 7 → StepIn M (partGroup K M) := by
    intro k hk hd h3 h4 h5 hd7
    have hM : M ∣ 210 := ⟨d, hMd.symm⟩
    have := isPretransitive_partGroup hM hr hH
    have : NeZero M := ⟨by rintro rfl; omega⟩
    have hd' : M = 105 ∧ d = 2 ∨ M = 70 ∧ d = 3 := by
      rcases hd with h | h | h <;> omega
    by_cases hP : IsPreprimitive (partGroup K M) (Quotient (SameCycle.setoid (r ^ M)))
    · refine (hne ?_).elim
      have hG := twoTransParts_of_isPreprimitive hM (by omega)
        (by rcases hd' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num) hK hr hH hP
      obtain ⟨w, hw, hwc⟩ := hK hc
      rcases affineEquiv_or_constCounts hd hMd.symm hA hB hab
        (castHom_eq_iff_of_mem_orbKeep hM (hH hc)) hG
        ⟨w, ⟨hw, by change w.1 ∈ K; rw [show w.1 = _ from hwc]; exact hc⟩, hwc⟩ with
        h | ⟨h, s, hs0, hsq, ⟨r₀, hs⟩, -⟩
      · exact h
      · exact (h.false_of_two_or_three hd' hMd.symm hs0 hsq hs).elim
    · obtain ⟨E, hE, hE1, hE2⟩ := exists_setoid_of_not_isPreprimitive hP
      subst hk
      exact stepIn_of_blocks (hmax.of_dvd hM (dvd_mul_right _ _)) h3 h4 h5 E hE hE1 hE2
  have large : LargeParts M d → ¬ d.Prime → AffineEquiv A B := fun hM hd =>
    affineEquiv_of_largeParts hM hMd.symm hA hB hab hK hr hc hH (h2 hd)
  -- the sizes of the parts
  have hd : d ∈ Nat.divisors 210 := Nat.mem_divisors.2 ⟨⟨M, by rw [← hMd, mul_comm]⟩, by norm_num⟩
  rw [show Nat.divisors 210 = {1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210} by
    decide +kernel] at hd
  simp only [mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · omega
  · obtain rfl : M = 105 := by omega
    exact small (M' := 15) rfl rfl (by norm_num) (pairs (k := 15) rfl (.inl ⟨rfl, rfl⟩)
      lt_seven_of_dvd_fifteen (by norm_num) blockStep_seven_fifteen (by norm_num))
  · obtain rfl : M = 70 := by omega
    exact small (M' := 10) rfl rfl (by norm_num) (pairs (k := 10) rfl (.inr (.inl ⟨rfl, rfl⟩))
      lt_seven_of_dvd_ten (by norm_num) blockStep_seven_ten (by norm_num))
  · obtain rfl : M = 42 := by omega
    exact small (M' := 6) rfl rfl (by norm_num)
      (cyclicStep_mul_of_lt h7 (by norm_num : 6 < 7) _ _)
  · obtain rfl : M = 35 := by omega
    exact small (M' := 5) rfl rfl (by norm_num)
      (cyclicStep_mul_of_lt h7 (by norm_num : 5 < 7) _ _)
  · exact inside (e := 1) hf' hc hMd (by norm_num) hs
  · obtain rfl : M = 21 := by omega
    exact mid (M' := 3) rfl rfl (by norm_num) (by norm_num) lt_seven_of_dvd_ten (by norm_num)
      blockStep_seven_ten
  · exact inside (e := 2) hf' hc hMd (by norm_num) hs
  · obtain rfl : M = 14 := by omega
    exact mid (M' := 2) rfl rfl (by norm_num) (by norm_num) lt_seven_of_dvd_fifteen (by norm_num)
      blockStep_seven_fifteen
  · exact inside (e := 3) hf' hc hMd (by norm_num) hs
  · obtain rfl : M = 7 := by omega
    exact (hne (large (.inr (.inr ⟨rfl, rfl⟩)) (by norm_num))).elim
  · exact inside (e := 5) hf' hc hMd (by norm_num) hs
  · exact inside (e := 6) hf' hc hMd (by norm_num) hs
  · obtain rfl : M = 3 := by omega
    exact (hne (large (.inr (.inl ⟨rfl, rfl⟩)) (by norm_num))).elim
  · obtain rfl : M = 2 := by omega
    exact (hne (large (.inl ⟨rfl, rfl⟩) (by norm_num))).elim
  · -- one part: a difference set
    obtain rfl : M = 1 := by omega
    refine (hne (affineEquiv_of_trivial hab ?_)).elim
    refine onlyTrivialDifferenceSets_210 A _ (diffCount A 1) ⟨ZMod.card 210, rfl, fun e he => ?_⟩
    obtain ⟨g, hg, h3, h4⟩ := h2 (by norm_num) e 1 (by rw [pow_one]; exact hf.trans _ _)
      (by rw [pow_one]; exact hf.trans _ _) he (by decide)
    obtain ⟨w, hw, rfl⟩ := hK hg
    have h5 := WebIso.diffCount_eq hw 0 e
    have h3 : w.1 0 = 0 := h3
    have h4 : w.1 e = 1 := h4
    rwa [h3, h4, sub_zero, sub_zero] at h5

end Squarefree

open OrbitCover.Squarefree

private theorem cyclicStep_of_dvd_thirty {d : ℕ} (hd : d ∣ 30) (h : d ≠ 30) : CyclicStep d := by
  have h1 : d ∣ 6 ∨ d ∣ 10 ∨ d ∣ 15 := by
    have := Nat.le_of_dvd (by norm_num) hd
    interval_cases d <;> revert hd h <;> decide
  rcases h1 with h1 | h1 | h1
  · exact (separatedPrimes_mul (p := 2) (q := 3) (by norm_num) (by norm_num)
      (by norm_num)).cyclicStep h1
  · exact (separatedPrimes_mul (p := 2) (q := 5) (by norm_num) (by norm_num)
      (by norm_num)).cyclicStep h1
  · exact (separatedPrimes_mul (p := 3) (q := 5) (by norm_num) (by norm_num)
      (by norm_num)).cyclicStep h1

/-- **The note clock of 210 notes is BCI.** -/
theorem isBCI_210 : IsBCI 210 := by
  have h7 : Nat.Prime 7 := by norm_num
  have hsplit : ∀ {d}, d ∣ 210 → ¬ 7 ∣ d → d ∣ 30 := fun {d} hd h =>
    ((Nat.Prime.coprime_iff_not_dvd h7).2 h).symm.dvd_of_dvd_mul_left (m := 7) (n := 30) hd
  refine isBCI_of_lowerWebStep ?_ (fun d hd ℓ e hℓ he => ?_) fun d _ hd => ?_
  · exact almostSquarefree_of_dvd (k := 105) (by decide) (by decide +kernel) (by norm_num)
  · have : NeZero d := ⟨by rintro rfl; norm_num at hd⟩
    have h1 : e * ℓ ∣ 210 := he.trans hd
    have h2 : ¬ 7 ∣ e := fun h => by
      obtain rfl : ℓ = 7 := le_antisymm
        (isMaxPrime_seven.le ℓ hℓ.prime ((dvd_mul_left _ e).trans h1)) (hℓ.le 7 h7 (h.mul_right ℓ))
      have h3 : 7 * 7 ∣ 210 := (mul_dvd_mul_right h 7).trans h1
      revert h3; decide
    have h3 := hsplit ((dvd_mul_right e ℓ).trans h1) h2
    by_cases h4 : e = 30
    · subst h4
      obtain rfl : ℓ = 7 := by
        have h5 : ℓ ∣ 7 := Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 30) h1
        exact (Nat.prime_dvd_prime_iff_eq hℓ.prime h7).1 h5
      obtain rfl : d = 210 := Nat.dvd_antisymm hd he
      exact webStepOn_210
    · exact (cyclicStep_of_dvd_thirty h3 h4).webStepOn
  · by_cases h : 7 ∣ d
    · obtain ⟨e, rfl⟩ := h
      have h3 : e ∣ 30 := Nat.dvd_of_mul_dvd_mul_left h7.pos (show 7 * e ∣ 7 * 30 from hd)
      have hm := isMaxPrime_seven.of_dvd hd (dvd_mul_right 7 e)
      have h4 : e < 7 ∨ e = 10 ∨ e = 15 ∨ e = 30 := by
        have := Nat.le_of_dvd (by norm_num) h3
        clear hd hm
        interval_cases e <;> revert h3 <;> decide
      rcases h4 with h4 | rfl | rfl | rfl
      · exact (cyclicStep_mul_of_lt h7 h4).webStep
      · exact webStep_of_blockStep hm lt_seven_of_dvd_ten (by norm_num) (by norm_num)
          blockStep_seven_ten onlyTrivialDifferenceSets_70.affine
      · exact webStep_of_blockStep hm lt_seven_of_dvd_fifteen (by norm_num) (by norm_num)
          blockStep_seven_fifteen onlyTrivialDifferenceSets_105.affine
      · exact webStep_210
    · have h3 := hsplit hd h
      by_cases h4 : d = 30
      · subst h4
        exact webStep_of_blockStep (ℓ := 5) (m := 6) isMaxPrime_five lt_five_of_dvd_six
          (by norm_num) (by norm_num) blockStep_five_six
          (onlyTrivialDifferenceSets_of_prime (by norm_num)).affine
      · exact (cyclicStep_of_dvd_thirty h3 h4).webStep

end OrbitCover
