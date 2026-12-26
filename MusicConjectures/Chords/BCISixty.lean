module

public import MusicConjectures.Chords.BCIConferenceSixty
public import MusicConjectures.Chords.BCIMarkedAffine
public import MusicConjectures.Chords.BCINumbers

/-!
# The note clock of 60 notes is BCI

`isBCI_60`: two chords on 60 notes with the same web are affine images of each other, with no
hypothesis. The cyclic step on 60 points is not proved for every group; it is proved here for the
groups of webs (`webStep_sixty`), or the two chords are treated directly.

Let `K` be a group of symmetries of the web of `A`, seen on the notes, that holds the translation
`r` by 1 and a second full cycle `c'`. Take the smallest parts of a partition that `K` keeps, of
`d` notes (`exists_minimal_blocks`). If `d` is not a prime, `K` is 2-transitive on one part, by the
theorem of Burnside and Schur.

* `d = 60`: `A` is a difference set, and 59 is prime.
* `d = 5, 10, 15, 20`: the step is made on one part after the other; `d = 3, 4, 6`: it is made on
  the 20, 15 or 10 parts first.
* `d = 2`: if `K` is not primitive on the 30 parts, the same; if it is, it is 2-transitive, and `A`
  is a half chord (`BCINotePairs.lean`, `BCIConferenceSixty.lean`).
* `d = 12, 30`: `BCIMarkedAffine.lean`.

The proof on paper is in `notes/problems/bci-cyclic-step.md`, section 8.
-/

@[expose] public section

namespace OrbitCover

open Finset ZMod MulAction Equiv.Perm
open scoped Pointwise

namespace Squarefree

/-! ### Groups that keep a partition -/

/-- A primitive group on a part `B`, whose size `d` is not a prime, with a full cycle: the elements
that fix a point `x` of `B` carry each other point of `B` to each other one. -/
theorem exists_apply_eq_of_isPreprimitive {X : Type*} [Finite X] {H : Subgroup (Equiv.Perm X)}
    {B : Set X} (hB : IsPreprimitive (stabilizer H B) B) {z : stabilizer H B} {d : ℕ}
    (hz : IsFullCycle d (toPerm z : Equiv.Perm B)) (h1 : 1 < d) (hd : ¬ d.Prime) {x p p' : X}
    (hx : x ∈ B) (hp : p ∈ B) (hp' : p' ∈ B) (hpx : p ≠ x) (hpx' : p' ≠ x) :
    ∃ g ∈ H, g x = x ∧ g p = p' := by
  let L := (toPermHom (stabilizer H B) B).range
  let φ : stabilizer H B → L := fun g => ⟨toPermHom _ _ g, g, rfl⟩
  have : IsPreprimitive L B :=
    IsPreprimitive.of_surjective (φ := φ) (f := ⟨id, fun _ _ => rfl⟩) Function.surjective_id
  have : Nonempty B := ⟨⟨x, hx⟩⟩
  have h2 := two_pretransitive_of_isFullCycle (H := L) hz ⟨z, rfl⟩ h1 hd
  rw [is_two_pretransitive_iff] at h2
  obtain ⟨⟨_, g, rfl⟩, h3, h4⟩ := h2 (a := ⟨x, hx⟩) (b := ⟨p, hp⟩) (c := ⟨x, hx⟩) (d := ⟨p', hp'⟩)
    (fun h => hpx (congrArg Subtype.val h).symm) fun h => hpx' (congrArg Subtype.val h).symm
  exact ⟨g.1.1, g.1.2, congrArg Subtype.val h3, congrArg Subtype.val h4⟩

theorem isMaxPrime_sixty : IsMaxPrime 5 60 := ⟨Nat.prime_five, by norm_num, fun q hq hd => by
  have h1 : q ∣ 5 * 12 := hd
  rcases (Nat.Prime.dvd_mul hq).1 h1 with h | h
  · exact Nat.le_of_dvd (by norm_num) h
  · rcases (Nat.Prime.dvd_mul hq).1 (show q ∣ 4 * 3 from h) with h | h
    · exact (Nat.le_of_dvd (by norm_num) h).trans (by norm_num)
    · exact (Nat.le_of_dvd (by norm_num) h).trans (by norm_num)⟩

theorem blockStep_five_six : BlockStep 5 6 :=
  blockStep_of_lt_two_mul Nat.prime_five (by norm_num) (by norm_num)
    (by rw [isPrimePow_nat_iff_bounded]; decide)

/-- The step on 30 points for a group that keeps a partition. -/
theorem stepIn_thirty {X : Type} [Finite X] {H : Subgroup (Equiv.Perm X)} (E : Setoid X)
    (hE : ∀ g ∈ H, ∀ x y, E x y ↔ E (g x) (g y)) (hE1 : ∃ x y, x ≠ y ∧ E x y)
    (hE2 : ∃ x y, ¬ E x y) : StepIn 30 H := by
  intro c hc c' hc' h h' ℓ hℓ
  have hm : IsMaxPrime 5 30 := isMaxPrime_sixty.of_dvd (by norm_num) (by norm_num)
  obtain rfl : ℓ = 5 := le_antisymm (hm.le _ hℓ.prime hℓ.dvd) (hℓ.le _ hm.prime hm.dvd)
  exact exists_step_of_blocks (m := 6) Nat.prime_five
    (fun _ => lt_of_dvd_of_lt_two_mul (by norm_num) (by norm_num)) (by norm_num)
    blockStep_five_six h h' hc hc' E hE hE1 hE2

/-! ### 60 notes -/

/-- **The step for the webs on 60 notes.** -/
theorem webStep_sixty : WebStep 60 := by
  intro A B a b hA hB hab
  refine or_iff_not_imp_left.2 fun hne K hK hr hc ℓ hℓ => ?_
  obtain rfl : ℓ = 5 := le_antisymm (isMaxPrime_sixty.le _ hℓ.prime hℓ.dvd)
    (hℓ.le _ Nat.prime_five (by norm_num))
  have h1 : ¬ (#A ≤ 1 ∨ 60 - 1 ≤ #A) := fun h => hne (affineEquiv_of_trivial hab h)
  have : Fact (1 < 60) := ⟨by norm_num⟩
  set r := Equiv.addRight (1 : ZMod 60) with hr'
  set c' := a⁻¹ * r * a with hc'
  have hf : IsFullCycle 60 r := isFullCycle_addRight_one 60
  have hf' : IsFullCycle 60 c' := by simpa [hc'] using hf.conj_by a⁻¹
  obtain ⟨M, d, hMd, hd1, hH, hs, S, h0S, hS, hprim, z, hz⟩ :=
    exists_minimal_blocks hf hf' hr hc (by norm_num) (0 : ZMod 60)
  have h2 : ¬ d.Prime → ∀ p p', (r ^ M).SameCycle 0 p → (r ^ M).SameCycle 0 p' → p ≠ 0 →
      p' ≠ 0 → ∃ g ∈ K, g 0 = 0 ∧ g p = p' := fun hd p p' hp hp' h3 h4 =>
    exists_apply_eq_of_isPreprimitive hprim hz hd1 hd h0S ((hS _).1 hp) ((hS _).1 hp') h3 h4
  -- the step inside the parts
  have inside : ∀ {c'' M d}, IsFullCycle 60 c'' → c'' ∈ K → M * d = 60 → CyclicStep d → 5 ∣ d →
      (∀ x y, (r ^ M).SameCycle x y ↔ (c'' ^ M).SameCycle x y) → Aligned K r c'' (60 / 5) :=
    fun {c'' M d} h'' hc'' hd h3 h5 hs => exists_step_partwise hf h'' hr hc'' hd
      (by rintro rfl; omega) h3 hs (isMaxPrime_sixty.of_dvd (hd ▸ dvd_mul_left _ _) h5)
  -- the step on the parts
  have above : ∀ {M'}, M = 5 * M' →
      StepIn M ((K.subgroupOf (orbKeep (r ^ M))).map (orbMap (r ^ M))) →
      ∃ g ∈ K, ∀ x y, (r ^ M').SameCycle x y ↔ ((g * c' * g⁻¹) ^ M').SameCycle x y := by
    rintro M' rfl h3
    have := exists_step_quotient hf hf' hr hc ⟨d, hMd.symm⟩ h3 hs hH
      (isMaxPrime_sixty.of_dvd ⟨d, hMd.symm⟩ (dvd_mul_right _ _))
    rwa [Nat.mul_div_cancel_left _ (by norm_num)] at this
  have hstep : ∀ e, e < 5 → CyclicStep (5 * e) := fun e => cyclicStep_mul_of_lt Nat.prime_five
  have hdd : d ∈ Nat.divisors 60 := Nat.mem_divisors.2 ⟨⟨M, by rw [← hMd, mul_comm]⟩, by norm_num⟩
  have hdiv : Nat.divisors 60 = {1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60} := by decide +kernel
  rw [hdiv] at hdd
  simp only [mem_insert, mem_singleton] at hdd
  rcases hdd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · -- pairs of notes
    obtain rfl : M = 30 := by omega
    set Q := (K.subgroupOf (orbKeep (r ^ 30))).map (orbMap (r ^ 30)) with hQ
    have hQr := hf.quotient (M := 30) (by norm_num) (a := r ^ 30) (fun _ _ => Iff.rfl) (hH hr)
    have hrQ : orbMap (r ^ 30) ⟨r, hH hr⟩ ∈ Q :=
      Subgroup.mem_map_of_mem _ (show (⟨r, hH hr⟩ : orbKeep (r ^ 30)) ∈ K.subgroupOf _ from hr)
    have : IsPretransitive Q (Quotient (SameCycle.setoid (r ^ 30))) := ⟨fun x y => by
      obtain ⟨k, hk⟩ := hQr.trans x y
      exact ⟨⟨_, zpow_mem hrQ k⟩, hk⟩⟩
    by_cases hP : IsPreprimitive Q (Quotient (SameCycle.setoid (r ^ 30)))
    · refine (hne ?_).elim
      have h3 := two_pretransitive_of_isFullCycle hQr hrQ (by norm_num) (by norm_num)
      rw [is_two_pretransitive_iff] at h3
      have horb : ∀ {x y}, (r ^ 30).SameCycle x y ↔ mod30 x = mod30 y :=
        sameCycle_addRight_pow_iff (by norm_num)
      have ha : ∀ x y, mod30 x = mod30 y ↔ mod30 (a x) = mod30 (a y) := fun x y => by
        rw [← horb, ← horb, hs, hc', sameCycle_inv_conj_pow]
      let G := webGroup (A : Set (ZMod 60)) ⊓ K.comap (MonoidHom.fst _ _)
      obtain ⟨s, hs⟩ := exists_isHalfChord (G := G) pairMap_mod30 (by norm_num) (by norm_num)
        (by norm_num) (onlyTrivialDifferenceSets_of_prime (by norm_num)) ⟨15, by decide +kernel⟩
        (A := A) inf_le_left (fun g hg x y => by rw [← horb, ← horb]; exact hH hg.2 x y)
        (fun p q p' q' h4 h5 => by
          obtain ⟨⟨_, ⟨g, hg, rfl⟩⟩, h6, h7⟩ := h3 (a := Quotient.mk _ p) (b := Quotient.mk _ q)
            (c := Quotient.mk _ p') (d := Quotient.mk _ q') (fun h => h4 (horb.1 (mk_eq_mk.1 h)))
            fun h => h5 (horb.1 (mk_eq_mk.1 h))
          obtain ⟨w, hw, h8⟩ := hK hg
          have h8 : w.1 = g.1 := h8
          exact ⟨w, ⟨hw, by change w.1 ∈ K; rw [h8]; exact hg⟩,
            by rw [h8]; exact horb.1 (mk_eq_mk.1 h6), by rw [h8]; exact horb.1 (mk_eq_mk.1 h7)⟩)
        (fun h => by
          have h4 : (30 : ZMod 60) ∈ chordPer (A : Set (ZMod 60)) := fun x => (h x).symm
          rw [hA, AddSubgroup.mem_bot] at h4
          exact absurd h4 (by decide)) (by omega) (by omega)
      obtain ⟨s', hs'⟩ := hs.of_web pairMap_mod30 hab ha
      exact affineEquiv_of_isHalfChord hs hs' (card_eq_of_webIso hab)
    · obtain ⟨E, hE, hE1, hE2⟩ := exists_setoid_of_not_isPreprimitive hP
      obtain ⟨g, hg, h3⟩ := above (M' := 6) rfl (stepIn_thirty E hE hE1 hE2)
      exact (inside (hf'.conj_by g) (conj_mem_of_mem hg hc) (M := 6) (d := 5 * 2) (by norm_num)
        (hstep 2 (by norm_num)) (by norm_num) h3).of_conj hg
  · obtain rfl : M = 20 := by omega
    obtain ⟨g, hg, h3⟩ := above (M' := 4) rfl (hstep 4 (by norm_num) _ _)
    exact (inside (hf'.conj_by g) (conj_mem_of_mem hg hc) (M := 4) (d := 5 * 3) (by norm_num)
      (hstep 3 (by norm_num)) (by norm_num) h3).of_conj hg
  · obtain rfl : M = 15 := by omega
    obtain ⟨g, hg, h3⟩ := above (M' := 3) rfl (hstep 3 (by norm_num) _ _)
    exact (inside (hf'.conj_by g) (conj_mem_of_mem hg hc) (M := 3) (d := 5 * 4) (by norm_num)
      (hstep 4 (by norm_num)) (by norm_num) h3).of_conj hg
  · exact inside hf' hc hMd (hstep 1 (by norm_num)) (by norm_num) hs
  · -- parts of 6 notes: 10 parts, then two parts of 30 notes, in blocks of 6
    obtain rfl : M = 10 := by omega
    obtain ⟨g, hg, h3⟩ := above (M' := 2) rfl (hstep 2 (by norm_num) _ _)
    refine (exists_step_partwise_of_stepOn hf (hf'.conj_by g) hr (conj_mem_of_mem hg hc) (M := 2)
      (d := 30) (by norm_num) (by norm_num) (fun t L hL hLk => ?_) h3
      (isMaxPrime_sixty.of_dvd (by norm_num) (by norm_num))).of_conj hg
    have hkeep : ∀ g ∈ L, ∀ x, (r ^ 2).SameCycle t (g x) ↔ (r ^ 2).SameCycle t x := fun g hg x =>
      ⟨fun h1 => h1.trans (hLk g hg x).symm, fun h1 => h1.trans (hLk g hg x)⟩
    refine stepOn_of_stepIn hkeep fun L' hL' hk => ?_
    have h4 : ∀ k : ℕ, (r ^ 10).SameCycle t ((r ^ k) t) ↔ 10 ∣ k := fun k => by
      have := sameCycle_pow_zpow_apply hf.free (M := 10) (by norm_num) t k
      rwa [zpow_natCast, Int.natCast_dvd_natCast] at this
    have h5 : ∀ k : ℕ, (r ^ 2).SameCycle t ((r ^ (2 * k)) t) := fun k => ⟨k, by
      rw [pow_mul, zpow_natCast]⟩
    refine stepIn_thirty ((SameCycle.setoid (r ^ 10)).comap Subtype.val) ?_
      ⟨⟨t, .refl _ _⟩, ⟨_, h5 5⟩, fun h => ?_, (h4 10).2 dvd_rfl⟩
      ⟨⟨t, .refl _ _⟩, ⟨_, h5 1⟩, fun h => absurd ((h4 2).1 h) (by norm_num)⟩
    · rintro _ ⟨g, -, rfl⟩ x y
      exact hH (hL (hL' g.2)) x.1 y.1
    · have := (hf.free t 10).1 (congrArg Subtype.val h).symm
      norm_num at this
  · exact inside hf' hc hMd (hstep 2 (by norm_num)) (by norm_num) hs
  · obtain rfl : M = 5 := by omega
    rcases affineEquiv_or_le_orbKeep (q := 11) (by norm_num) Nat.prime_five (by norm_num)
      (by norm_num) unitOnClasses_five hA hab hK hc hH (h2 (by norm_num)) with h | ⟨-, h⟩
    · exact (hne h).elim
    · exact ⟨1, one_mem _, fun x y => by
        simpa using hf.sameCycle_pow_iff hf' (M := 12) (by norm_num) (h hc) x y⟩
  · exact inside hf' hc hMd (hstep 3 (by norm_num)) (by norm_num) hs
  · exact inside hf' hc hMd (hstep 4 (by norm_num)) (by norm_num) hs
  · obtain rfl : M = 2 := by omega
    rcases affineEquiv_or_le_orbKeep (q := 29) (by norm_num) Nat.prime_two (by norm_num)
      (by norm_num) unitOnClasses_two hA hab hK hc hH (h2 (by norm_num)) with h | ⟨h, -⟩
    · exact (hne h).elim
    · exact absurd (by norm_num) h
  · -- one part: a difference set
    obtain rfl : M = 1 := by omega
    refine (h1 (onlyTrivialDifferenceSets_of_prime (n := 60) (by norm_num) A _ (diffCount A 1)
      ⟨ZMod.card 60, rfl, fun e he => ?_⟩)).elim
    obtain ⟨g, hg, h3, h4⟩ := h2 (by norm_num) e 1 (by rw [pow_one]; exact hf.trans _ _)
      (by rw [pow_one]; exact hf.trans _ _) he (by decide)
    obtain ⟨w, hw, rfl⟩ := hK hg
    have h5 := WebIso.diffCount_eq hw 0 e
    have h3 : w.1 0 = 0 := h3
    have h4 : w.1 e = 1 := h4
    rwa [h3, h4, sub_zero, sub_zero] at h5

end Squarefree

open OrbitCover.Squarefree

/-- **The note clock of 60 notes is BCI.** -/
theorem isBCI_60 : IsBCI 60 := by
  have h12 : ∀ d, d ∣ 12 → CyclicStep d := fun d => cyclicStep_of_dvd_twelve
  have hlt : ∀ e, e < 5 → CyclicStep (5 * e) := fun e => cyclicStep_mul_of_lt Nat.prime_five
  have hdiv : Nat.divisors 60 = {1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60} := by decide +kernel
  refine isBCI_of_webStep
    (almostSquarefree_of_dvd (k := 15) (by decide) (by decide +kernel) (by norm_num))
    (fun ℓ d hℓ hd => h12 d ?_) fun d _ hd => ?_
  · -- 5 does not divide `d`
    have h5 : ¬ 5 ∣ d := fun h5 => by
      have h1 : 5 ≤ ℓ := hℓ.le 5 Nat.prime_five (h5.mul_right ℓ)
      have h2 : ℓ ≤ 5 := isMaxPrime_sixty.le ℓ hℓ.prime ((dvd_mul_left ℓ d).trans hd)
      obtain rfl : ℓ = 5 := le_antisymm h2 h1
      exact absurd ((Nat.mul_dvd_mul_right h5 5).trans hd) (by norm_num)
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 h5).symm.dvd_of_dvd_mul_left
      (((dvd_mul_right d ℓ).trans hd).trans (by norm_num : 60 ∣ 5 * 12))
  · have hdd := Nat.mem_divisors.2 ⟨hd, by norm_num⟩
    rw [hdiv] at hdd
    simp only [mem_insert, mem_singleton] at hdd
    rcases hdd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h12 1 (by norm_num)).webStep
    · exact (h12 2 (by norm_num)).webStep
    · exact (h12 3 (by norm_num)).webStep
    · exact (h12 4 (by norm_num)).webStep
    · exact (hlt 1 (by norm_num)).webStep
    · exact (h12 6 (by norm_num)).webStep
    · exact (hlt 2 (by norm_num)).webStep
    · exact (h12 12 (by norm_num)).webStep
    · exact (hlt 3 (by norm_num)).webStep
    · exact (hlt 4 (by norm_num)).webStep
    · exact webStep_of_blockStep (ℓ := 5) (m := 6) (isMaxPrime_sixty.of_dvd (by norm_num)
        (by norm_num)) (fun _ => lt_of_dvd_of_lt_two_mul (by norm_num) (by norm_num)) (by norm_num)
        (by norm_num) blockStep_five_six
        (onlyTrivialDifferenceSets_of_prime (by norm_num))
    · exact webStep_sixty

end OrbitCover
