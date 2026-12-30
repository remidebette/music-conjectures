module

public import MusicConjectures.Chords.BCIConferenceSixty
public import MusicConjectures.Chords.BCINumbers
public import MusicConjectures.Chords.BCITwoParts

/-!
# The note clocks of 60 and 140 notes are BCI

`isBCI_60`, `isBCI_140`: two chords on `60 = 4 * 3 * 5` or `140 = 4 * 5 * 7` notes with the same web
are affine images of each other, with no hypothesis. The cyclic step on 60 or 140 points is not
proved for every group; it is proved here for the groups of webs (`webStep_of_fourPQ`), or the two
chords are treated directly.

Let `n = 2 k ℓ`, `k` = 6, `ℓ` = 5 or `k` = 10, `ℓ` = 7 (`FourPQ`). Let `K` be a group of symmetries
of the web of `A`, seen on the notes, that holds the translation `r` by 1 and a second full cycle
`c'`. Take the smallest parts of a partition that `K` keeps, of `d` notes (`exists_minimal_blocks`).
If `d` is not a prime, `K` is 2-transitive on one part, by the theorem of Burnside and Schur.

* `d = n`: `A` is a difference set, and `n - 1` is prime.
* `d = ℓ e`, `e < ℓ`: the step is made on one part after the other; `d` not a multiple of `ℓ`,
  `2 < d < 2 k`: it is made on the parts first.
* `d = 2`: if `K` is not primitive on the `k ℓ` parts, the same; if it is, it is 2-transitive, and
  `A` is a half chord (`BCINotePairs.lean`). For 140 notes there is none, as 69 is not a sum of two
  squares; for 60 notes see `BCIConferenceSixty.lean`.
* `d = 2 k`: `BCIMarkedAffine.lean`; `d = k ℓ`: `BCITwoParts.lean`.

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

/-- The step on `ℓ k` points for a group that keeps a partition. -/
theorem stepIn_of_blocks {ℓ k : ℕ} (hmax : IsMaxPrime ℓ (ℓ * k)) (hk : ∀ e, e ∣ k → e ≠ k → e < ℓ)
    (hℓk : ¬ ℓ ∣ k) (hB : BlockStep ℓ k) {X : Type} [Finite X] {H : Subgroup (Equiv.Perm X)}
    (E : Setoid X) (hE : ∀ g ∈ H, ∀ x y, E x y ↔ E (g x) (g y)) (hE1 : ∃ x y, x ≠ y ∧ E x y)
    (hE2 : ∃ x y, ¬ E x y) : StepIn (ℓ * k) H := by
  intro c hc c' hc' h h' ℓ' hℓ'
  obtain rfl : ℓ' = ℓ := le_antisymm (hmax.le _ hℓ'.prime hℓ'.dvd) (hℓ'.le _ hmax.prime hmax.dvd)
  rw [Nat.mul_div_cancel_left _ hmax.prime.pos]
  exact exists_step_of_blocks hmax.prime hk hℓk hB h h' hc hc' E hE hE1 hE2

/-- The step inside the `M` parts of `ℓ k` points, for a group that keeps the blocks of `k`
points. -/
theorem exists_step_partwise_of_blocks {n ℓ k M : ℕ} (hmax : IsMaxPrime ℓ (ℓ * k))
    (hk : ∀ e, e ∣ k → e ≠ k → e < ℓ) (hℓk : ¬ ℓ ∣ k) (hB : BlockStep ℓ k) (hk1 : 1 < k)
    {X : Type} [Finite X] {K : Subgroup (Equiv.Perm X)} {c c' : Equiv.Perm X}
    (hf : IsFullCycle n c) (hf' : IsFullCycle n c') (hc : c ∈ K) (hc' : c' ∈ K)
    (hn : M * (ℓ * k) = n) (hM : M ≠ 0) (hH : K ≤ orbKeep (c ^ (ℓ * M)))
    (hs : ∀ x y, (c ^ M).SameCycle x y ↔ (c' ^ M).SameCycle x y) : Aligned K c c' (n / ℓ) := by
  have hℓ1 := hmax.prime.one_lt
  have hM0 := Nat.pos_of_ne_zero hM
  refine exists_step_partwise_of_stepOn hf hf' hc hc' hn hM (fun t L hL hLk => ?_) hs hmax
  have hkeep : ∀ g ∈ L, ∀ x, (c ^ M).SameCycle t (g x) ↔ (c ^ M).SameCycle t x := fun g hg x =>
    ⟨fun h1 => h1.trans (hLk g hg x).symm, fun h1 => h1.trans (hLk g hg x)⟩
  refine stepOn_of_stepIn hkeep fun L' hL' hk' => ?_
  have h4 : ∀ m : ℕ, (c ^ (ℓ * M)).SameCycle t ((c ^ m) t) ↔ ℓ * M ∣ m := fun m => by
    have := sameCycle_pow_zpow_apply hf.free (M := ℓ * M) ⟨k, by rw [← hn]; ring⟩ t m
    rwa [zpow_natCast, Int.natCast_dvd_natCast] at this
  have h5 : ∀ m : ℕ, (c ^ M).SameCycle t ((c ^ (M * m)) t) := fun m => ⟨m, by
    rw [pow_mul, zpow_natCast]⟩
  refine stepIn_of_blocks hmax hk hℓk hB ((SameCycle.setoid (c ^ (ℓ * M))).comap Subtype.val) ?_
    ⟨⟨t, .refl _ _⟩, ⟨_, h5 ℓ⟩, fun h => ?_, (h4 _).2 (by rw [mul_comm])⟩
    ⟨⟨t, .refl _ _⟩, ⟨_, h5 1⟩, fun h => ?_⟩
  · rintro _ ⟨g, -, rfl⟩ x y
    exact hH (hL (hL' g.2)) x.1 y.1
  · have h6 := (hf.free t _).1 (congrArg Subtype.val h).symm
    rw [← hn] at h6
    have h7 := Nat.le_of_dvd hmax.prime.pos (Nat.dvd_of_mul_dvd_mul_left hM0 h6)
    nlinarith
  · have := Nat.le_of_dvd (by omega) ((h4 _).1 h)
    nlinarith

/-- What the proof uses of `n = 2 k ℓ`, that is of `4 p ℓ` with `k = 2 p`. -/
structure FourPQ (n k ℓ : ℕ) [NeZero n] [NeZero (ℓ * k)] : Prop where
  eq : n = ℓ * (2 * k)
  prime : ℓ.Prime
  two_lt : 2 < ℓ
  mod : k % 4 = 2
  dvd : ∀ e, e ∣ 2 * k → e < ℓ ∨ e = k ∨ e = 2 * k
  step : BlockStep ℓ k
  prime' : (2 * k - 1).Prime
  lt : ℓ < 2 * k - 1
  trivial : OnlyTrivialDifferenceSets n
  trivial' : OnlyTrivialDifferenceSets (ℓ * k)
  arith : ∀ s ≤ ℓ * k, ℓ * k ∣ 2 * (s * s) → ℓ * k - 1 ∣ 2 * (s * (s - 1)) → s = 0 ∨ s = ℓ * k

namespace FourPQ

variable {n k ℓ : ℕ} [NeZero n] [NeZero (ℓ * k)] (hn : FourPQ n k ℓ)
include hn

theorem not_dvd : ¬ ℓ ∣ 2 * k := fun h => by
  have h1 := hn.mod
  have h2 := hn.lt
  rcases hn.dvd ℓ h with h | h | h
  · exact lt_irrefl _ h
  · rcases hn.prime.eq_two_or_odd with h3 | h3
    · exact hn.two_lt.ne' h3
    · omega
  · omega

theorem lt_of_dvd {e : ℕ} (he : e ∣ k) (hek : e ≠ k) : e < ℓ := by
  have h1 := hn.mod
  have := Nat.le_of_dvd (by omega) he
  rcases hn.dvd e (he.mul_left 2) with h | h | h <;> omega

theorem isMaxPrime : IsMaxPrime ℓ n := ⟨hn.prime, hn.eq ▸ dvd_mul_right _ _, fun q hq hd => by
  rw [hn.eq] at hd
  have h1 := hn.mod
  have h2 := hn.two_lt
  rcases (Nat.Prime.dvd_mul hq).1 hd with h | h
  · exact Nat.le_of_dvd hn.prime.pos h
  rcases (Nat.Prime.dvd_mul hq).1 h with h | h
  · exact (Nat.le_of_dvd two_pos h).trans h2.le
  · refine (hn.lt_of_dvd h ?_).le
    rintro rfl
    rcases hq.eq_two_or_odd with h3 | h3
    · subst h3
      have := hn.lt
      omega
    · omega⟩

/-- The step on `k ℓ` points for a group that keeps a partition. -/
theorem stepIn {X : Type} [Finite X] {H : Subgroup (Equiv.Perm X)} (E : Setoid X)
    (hE : ∀ g ∈ H, ∀ x y, E x y ↔ E (g x) (g y)) (hE1 : ∃ x y, x ≠ y ∧ E x y)
    (hE2 : ∃ x y, ¬ E x y) : StepIn (ℓ * k) H :=
  stepIn_of_blocks
    (hn.isMaxPrime.of_dvd (hn.eq ▸ Nat.mul_dvd_mul_left ℓ (dvd_mul_left k 2)) (dvd_mul_right _ _))
    (fun _ => hn.lt_of_dvd) (fun h => hn.not_dvd (h.mul_left 2)) hn.step E hE hE1 hE2

end FourPQ

/-! ### The step for the groups of webs -/

/-- The pairs `{x, x + w}` of `ZMod (2 w)`. -/
theorem pairMap_castHom {n w : ℕ} (hn : n = 2 * w) (hw : 0 < w) (hd : w ∣ n) :
    PairMap (ZMod.castHom hd (ZMod w)) (w : ZMod n) where
  ker x := by
    have : NeZero n := ⟨by omega⟩
    have h0 : ∀ m : ℕ, m < n → ((m : ZMod n) = 0 ↔ m = 0) := fun m hm => by
      rw [ZMod.natCast_eq_zero_iff]
      exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h hm, fun h => h ▸ dvd_zero n⟩
    have hx := ZMod.val_lt x
    rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff, h0 _ hx,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega)]
    constructor
    · rintro ⟨c, hc⟩
      have : c < 2 := by by_contra! h; have := Nat.mul_le_mul_left w h; omega
      interval_cases c <;> omega
    · rintro (h | h) <;> simp [h]
  ne h := by
    have := Nat.le_of_dvd hw ((ZMod.natCast_eq_zero_iff _ _).1 h)
    omega

/-- **The step for the webs on `n = 2 k ℓ` notes**, given the case of the half chords. -/
theorem webStep_of_fourPQ {n k ℓ : ℕ} [NeZero n] [NeZero (ℓ * k)] (hn : FourPQ n k ℓ)
    (hd : ℓ * k ∣ n)
    (hhalf : ∀ (A B : Finset (ZMod n)) (s s' : ZMod n),
      IsHalfChord (ZMod.castHom hd (ZMod (ℓ * k))) ((ℓ * k : ℕ) : ZMod n) A s →
      IsHalfChord (ZMod.castHom hd (ZMod (ℓ * k))) ((ℓ * k : ℕ) : ZMod n) B s' → #A = #B →
        AffineEquiv A B) : WebStep n := by
  intro A B a b hA hB hab
  refine or_iff_not_imp_left.2 fun hne K hK hr hc ℓ' hℓ' => ?_
  have hmax := hn.isMaxPrime
  obtain rfl : ℓ' = ℓ := le_antisymm (hmax.le _ hℓ'.prime hℓ'.dvd) (hℓ'.le _ hmax.prime hmax.dvd)
  have h1 : ¬ (#A ≤ 1 ∨ n - 1 ≤ #A) := fun h => hne (affineEquiv_of_trivial hab h)
  have hk4 := hn.mod
  have hℓ2 := hn.two_lt
  have hn0 := hn.eq
  have hℓ0 := hn.prime.pos
  have hw0 : 0 < ℓ' * k := Nat.mul_pos hℓ0 (by omega)
  have hnw : n = 2 * (ℓ' * k) := by rw [hn0]; ring
  have hw2 : 2 < ℓ' * k := by have := Nat.mul_le_mul hℓ2 (show 2 ≤ k by omega); omega
  have : Fact (1 < n) := ⟨by omega⟩
  set r := Equiv.addRight (1 : ZMod n) with hr'
  set c' := a⁻¹ * r * a with hc'
  have hf : IsFullCycle n r := isFullCycle_addRight_one n
  have hf' : IsFullCycle n c' := by simpa [hc'] using hf.conj_by a⁻¹
  obtain ⟨M, d, hMd, hd1, hH, hs, S, h0S, hS, hprim, z, hz⟩ :=
    exists_minimal_blocks hf hf' hr hc (NeZero.ne n) (0 : ZMod n)
  have h2 : ¬ d.Prime → ∀ p p', (r ^ M).SameCycle 0 p → (r ^ M).SameCycle 0 p' → p ≠ 0 →
      p' ≠ 0 → ∃ g ∈ K, g 0 = 0 ∧ g p = p' := fun hd p p' hp hp' h3 h4 =>
    exists_apply_eq_of_isPreprimitive hprim hz hd1 hd h0S ((hS _).1 hp) ((hS _).1 hp') h3 h4
  -- the step inside the parts
  have inside : ∀ {c'' M e}, IsFullCycle n c'' → c'' ∈ K → M * (ℓ' * e) = n → e < ℓ' →
      (∀ x y, (r ^ M).SameCycle x y ↔ (c'' ^ M).SameCycle x y) → Aligned K r c'' (n / ℓ') :=
    fun {c'' M e} h'' hc'' hd he hs => exists_step_partwise hf h'' hr hc'' hd
      (by rintro rfl; omega) (cyclicStep_mul_of_lt hn.prime he) hs
      (hmax.of_dvd (hd ▸ dvd_mul_left _ _) (dvd_mul_right _ _))
  -- the step on the parts
  have above : ∀ {M'}, M = ℓ' * M' →
      StepIn M ((K.subgroupOf (orbKeep (r ^ M))).map (orbMap (r ^ M))) →
      ∃ g ∈ K, ∀ x y, (r ^ M').SameCycle x y ↔ ((g * c' * g⁻¹) ^ M').SameCycle x y := by
    rintro M' rfl h3
    have := exists_step_quotient hf hf' hr hc ⟨d, hMd.symm⟩ h3 hs hH
      (hmax.of_dvd ⟨d, hMd.symm⟩ (dvd_mul_right _ _))
    rwa [Nat.mul_div_cancel_left _ hℓ0] at this
  by_cases hℓd : ℓ' ∣ d
  · obtain ⟨e, rfl⟩ := hℓd
    have hMe : M * e = 2 * k := Nat.eq_of_mul_eq_mul_left hℓ0 (by rw [← hn0, ← hMd]; ring)
    rcases hn.dvd e ⟨M, by rw [← hMe, mul_comm]⟩ with he | rfl | rfl
    · exact inside hf' hc hMd he hs
    · -- two parts
      obtain rfl : M = 2 := Nat.eq_of_mul_eq_mul_right (by omega) hMe
      have h3 : 2 ∣ ℓ' * e := Dvd.dvd.mul_left (by omega) _
      exact (hne (affineEquiv_of_halves hnw hw2 h3 hn.trivial' hn.arith hA hab hK hc hH
        (h2 (Nat.not_prime_mul hn.prime.ne_one (by omega))))).elim
    · -- one part: a difference set
      obtain rfl : M = 1 := Nat.eq_of_mul_eq_mul_right (by omega) (hMe.trans (one_mul _).symm)
      refine (h1 (hn.trivial A _ (diffCount A 1) ⟨ZMod.card n, rfl, fun e he => ?_⟩)).elim
      obtain ⟨g, hg, h3, h4⟩ := h2 (Nat.not_prime_mul hn.prime.ne_one (by omega)) e 1
        (by rw [pow_one]; exact hf.trans _ _) (by rw [pow_one]; exact hf.trans _ _) he one_ne_zero
      obtain ⟨w, hw, rfl⟩ := hK hg
      have h5 := WebIso.diffCount_eq hw 0 e
      have h3 : w.1 0 = 0 := h3
      have h4 : w.1 e = 1 := h4
      rwa [h3, h4, sub_zero, sub_zero] at h5
  obtain ⟨M', rfl⟩ : ℓ' ∣ M :=
    ((Nat.Prime.dvd_mul hn.prime).1 (hMd ▸ hmax.dvd : ℓ' ∣ M * d)).resolve_right hℓd
  have hMd' : M' * d = 2 * k := Nat.eq_of_mul_eq_mul_left hℓ0 (by rw [← hn0, ← hMd]; ring)
  have hMd2 : M' * (ℓ' * d) = n := by rw [← hMd]; ring
  rcases hn.dvd d ⟨M', by rw [← hMd', mul_comm]⟩ with hdℓ | rfl | rfl
  · -- the step on the parts, then inside the new ones
    suffices h : StepIn (ℓ' * M') ((K.subgroupOf (orbKeep (r ^ (ℓ' * M')))).map
        (orbMap (r ^ (ℓ' * M')))) by
      obtain ⟨g, hg, h3⟩ := above rfl h
      exact (inside (hf'.conj_by g) (conj_mem_of_mem hg hc) hMd2 hdℓ h3).of_conj hg
    rcases hn.dvd M' ⟨d, hMd'.symm⟩ with hM | rfl | rfl
    · exact cyclicStep_mul_of_lt hn.prime hM _ _
    · -- pairs of notes
      obtain rfl : d = 2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < M') (by rw [hMd', mul_comm])
      set w := ℓ' * M' with hw
      set Q := (K.subgroupOf (orbKeep (r ^ w))).map (orbMap (r ^ w)) with hQ
      have hQr := hf.quotient hd (a := r ^ w) (fun _ _ => Iff.rfl) (hH hr)
      have hrQ : orbMap (r ^ w) ⟨r, hH hr⟩ ∈ Q :=
        Subgroup.mem_map_of_mem _ (show (⟨r, hH hr⟩ : orbKeep (r ^ w)) ∈ K.subgroupOf _ from hr)
      have : IsPretransitive Q (Quotient (SameCycle.setoid (r ^ w))) := ⟨fun x y => by
        obtain ⟨k, hk⟩ := hQr.trans x y
        exact ⟨⟨_, zpow_mem hrQ k⟩, hk⟩⟩
      by_cases hP : IsPreprimitive Q (Quotient (SameCycle.setoid (r ^ w)))
      · refine (hne ?_).elim
        have hw4 : w % 4 = 2 := by
          rcases hn.prime.eq_two_or_odd with h3 | h3
          · omega
          · rw [hw, Nat.mul_mod, hk4]
            have : ℓ' % 4 = 1 ∨ ℓ' % 4 = 3 := by omega
            rcases this with h4 | h4 <;> rw [h4]
        have h3 := two_pretransitive_of_isFullCycle hQr hrQ (by omega)
          (Nat.not_prime_mul hn.prime.ne_one (by omega))
        rw [is_two_pretransitive_iff] at h3
        have hπ := pairMap_castHom hnw hw0 hd
        set π := ZMod.castHom hd (ZMod w)
        have horb : ∀ {x y}, (r ^ w).SameCycle x y ↔ π x = π y := sameCycle_addRight_pow_iff hd
        have ha := castHom_eq_iff_of_mem_orbKeep hd (hH hc)
        let G := webGroup (A : Set (ZMod n)) ⊓ K.comap (MonoidHom.fst _ _)
        have ht : ∃ t : ZMod n, π t ≠ 0 ∧ t + (w : ZMod n) = -t := by
          have e : ((w / 2 : ℕ) : ZMod n) + ((w / 2 : ℕ) : ZMod n) = (w : ZMod n) := by
            rw [← Nat.cast_add]; congr 1; omega
          refine ⟨(w / 2 : ℕ), fun h => ?_, ?_⟩
          · rw [map_natCast, ZMod.natCast_eq_zero_iff] at h
            have := Nat.le_of_dvd (by omega) h
            omega
          · rw [eq_neg_iff_add_eq_zero, add_right_comm, e, hπ.add_self]
        obtain ⟨s, hs⟩ := exists_isHalfChord (G := G) hπ hw4 hw2 hnw hn.trivial' ht (A := A)
          inf_le_left (fun g hg x y => by rw [← horb, ← horb]; exact hH hg.2 x y)
          (fun p q p' q' h4 h5 => by
            obtain ⟨⟨_, ⟨g, hg, rfl⟩⟩, h6, h7⟩ := h3 (a := Quotient.mk _ p) (b := Quotient.mk _ q)
              (c := Quotient.mk _ p') (d := Quotient.mk _ q') (fun h => h4 (horb.1 (mk_eq_mk.1 h)))
              fun h => h5 (horb.1 (mk_eq_mk.1 h))
            obtain ⟨w, hw, h8⟩ := hK hg
            have h8 : w.1 = g.1 := h8
            exact ⟨w, ⟨hw, by change w.1 ∈ K; rw [h8]; exact hg⟩,
              by rw [h8]; exact horb.1 (mk_eq_mk.1 h6), by rw [h8]; exact horb.1 (mk_eq_mk.1 h7)⟩)
          (fun h => by
            have h4 : (w : ZMod n) ∈ chordPer (A : Set (ZMod n)) := fun x => (h x).symm
            rw [hA, AddSubgroup.mem_bot] at h4
            exact hπ.ne h4) (by omega) (by omega)
        obtain ⟨s', hs'⟩ := hs.of_web hπ hab ha
        exact hhalf A B s s' hs hs' (card_eq_of_webIso hab)
      · obtain ⟨E, hE, hE1, hE2⟩ := exists_setoid_of_not_isPreprimitive hP
        exact hn.stepIn E hE hE1 hE2
    · nlinarith
  · -- `2 ℓ` parts, then two parts of `k ℓ` notes, in blocks of `k`
    obtain rfl : M' = 2 := Nat.eq_of_mul_eq_mul_right (by omega) hMd'
    obtain ⟨g, hg, h3⟩ := above rfl (cyclicStep_mul_of_lt hn.prime hℓ2 _ _)
    exact (exists_step_partwise_of_blocks (hmax.of_dvd (hMd2 ▸ dvd_mul_left _ _)
      (dvd_mul_right _ _)) (fun _ => hn.lt_of_dvd) (fun h => hn.not_dvd (h.mul_left 2)) hn.step
      (by omega) hf (hf'.conj_by g) hr (conj_mem_of_mem hg hc) hMd2 two_ne_zero hH h3).of_conj hg
  · -- `ℓ` parts
    obtain rfl : M' = 1 := Nat.eq_of_mul_eq_mul_right (by omega) (hMd'.trans (one_mul _).symm)
    rw [mul_one] at *
    have hq : 2 * k - 1 + 1 = 2 * k := by omega
    rcases affineEquiv_or_le_orbKeep (by rw [hq, hn0]) hn.prime hn.prime' hn.lt hA hab hK hc hH
      (h2 (Nat.not_prime_mul (by norm_num) (by omega))) with h | ⟨-, h⟩
    · exact (hne h).elim
    · rw [hq] at h
      refine ⟨1, one_mem _, fun x y => ?_⟩
      rw [Nat.div_eq_of_eq_mul_right hℓ0 hn0, one_mul, inv_one, mul_one]
      exact hf.sameCycle_pow_iff hf' ⟨ℓ', by rw [hn0, mul_comm]⟩ (h hc) x y

/-- **BCI for `n = 2 k ℓ` notes**, given the case of the half chords. -/
theorem isBCI_of_fourPQ {n k ℓ : ℕ} [NeZero n] [NeZero (ℓ * k)] (hn : FourPQ n k ℓ)
    (hs : SeparatedPrimes (2 * k)) (h5 : 5 ≤ ℓ) (hd : ℓ * k ∣ n)
    (hhalf : ∀ (A B : Finset (ZMod n)) (s s' : ZMod n),
      IsHalfChord (ZMod.castHom hd (ZMod (ℓ * k))) ((ℓ * k : ℕ) : ZMod n) A s →
      IsHalfChord (ZMod.castHom hd (ZMod (ℓ * k))) ((ℓ * k : ℕ) : ZMod n) B s' → #A = #B →
        AffineEquiv A B) : IsBCI n := by
  have hmax := hn.isMaxPrime
  have hℓ0 := hn.prime.pos
  have hk4 := hn.mod
  have low : ∀ d, d ∣ n → ¬ ℓ ∣ d → CyclicStep d := fun d hd hℓd => hs.cyclicStep
    (((Nat.Prime.coprime_iff_not_dvd hn.prime).2 hℓd).symm.dvd_of_dvd_mul_left (hn.eq ▸ hd))
  refine isBCI_of_webStep ?_ (fun q d hq hdq => low d ((dvd_mul_right _ _).trans hdq) fun h => ?_)
    fun d _ hd' => ?_
  · rw [hn.eq, mul_comm]
    exact hs.almost.mul_prime hn.prime hn.two_lt.ne' hn.not_dvd
  · -- `ℓ` does not divide `d`
    obtain rfl : q = ℓ := le_antisymm (hmax.le q hq.prime ((dvd_mul_left q d).trans hdq))
      (hq.le ℓ hn.prime (h.mul_right q))
    rw [hn.eq, mul_comm d] at hdq
    exact hn.not_dvd (h.trans (Nat.dvd_of_mul_dvd_mul_left hℓ0 hdq))
  · by_cases hℓd : ℓ ∣ d
    · obtain ⟨e, rfl⟩ := hℓd
      rcases hn.dvd e (Nat.dvd_of_mul_dvd_mul_left hℓ0 (hn.eq ▸ hd')) with he | rfl | rfl
      · exact (cyclicStep_mul_of_lt hn.prime he).webStep
      · exact webStep_of_blockStep (hmax.of_dvd hd (dvd_mul_right _ _)) (fun _ => hn.lt_of_dvd)
          (by omega) (fun h => hn.not_dvd (h.mul_left 2)) hn.step hn.trivial'.affine
      · obtain rfl := hn.eq
        exact webStep_of_fourPQ hn hd hhalf
    · exact (low d hd' hℓd).webStep

/-! ### The two numbers -/

theorem fourPQ_sixty : FourPQ 60 6 5 where
  eq := rfl
  prime := Nat.prime_five
  two_lt := by norm_num
  mod := rfl
  dvd e he := by
    have := Nat.le_of_dvd (by norm_num) he
    interval_cases e <;> revert he <;> decide
  step := blockStep_of_lt_two_mul Nat.prime_five (by norm_num) (by norm_num) (by decide +kernel)
  prime' := by norm_num
  lt := by norm_num
  trivial := onlyTrivialDifferenceSets_of_prime (by norm_num)
  trivial' := onlyTrivialDifferenceSets_of_prime (by norm_num)
  arith := by decide +kernel

theorem fourPQ_140 : FourPQ 140 10 7 where
  eq := rfl
  prime := Nat.prime_seven
  two_lt := by norm_num
  mod := rfl
  dvd e he := by
    have := Nat.le_of_dvd (by norm_num) he
    interval_cases e <;> revert he <;> decide
  step := blockStep_of_lt_two_mul Nat.prime_seven (by norm_num) (by norm_num) (by decide +kernel)
  prime' := by norm_num
  lt := by norm_num
  trivial := onlyTrivialDifferenceSets_of_prime (by norm_num)
  trivial' := onlyTrivialDifferenceSets_70
  arith := by decide +kernel

end Squarefree

open OrbitCover.Squarefree

/-- **The note clock of 60 notes is BCI.** -/
theorem isBCI_60 : IsBCI 60 :=
  isBCI_of_fourPQ fourPQ_sixty (separatedPrimes_of_dvd_twelve dvd_rfl) le_rfl (by norm_num)
    fun _ _ _ _ hA hB hAB => affineEquiv_of_isHalfChord hA hB hAB

/-- **The note clock of 140 notes is BCI.** There are no half chords, as 69 is not a sum of two
squares. -/
theorem isBCI_140 : IsBCI 140 :=
  isBCI_of_fourPQ fourPQ_140 ((separatedPrimes_of_dvd_twelve (n := 4) (by norm_num)).mul_prime
    Nat.prime_five le_rfl (by norm_num)) (by norm_num) (by norm_num) fun _ _ _ _ hA _ _ => by
    obtain ⟨s, t, h⟩ := hA.exists_sq_add_sq (pairMap_castHom rfl (by norm_num) (by norm_num))
      rfl rfl
    have h1 : ((s : ZMod 9) ^ 2 + (t : ZMod 9) ^ 2) = 6 := by
      have := congrArg (Int.cast : ℤ → ZMod 9) h
      push_cast at this
      rw [this]; decide
    generalize (s : ZMod 9) = x at h1
    generalize (t : ZMod 9) = y at h1
    exact absurd h1 (by revert x y; decide)

end OrbitCover
