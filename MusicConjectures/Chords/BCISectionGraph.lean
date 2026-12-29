module

public import MusicConjectures.Chords.BCIPartKernel

/-!
# Webs 2-transitive on small parts: a graph with one neighbour in each other part

Let `n = N q`, `q` a prime that does not divide `N`, and `C` a group of symmetries of the web of a
chord `A` on `n` notes that is 2-transitive on the `N` classes modulo `N` (`TwoTransParts`) and
whose elements commute with the translation by `N`. Suppose that, for one interval `d` that is not a
multiple of `N`, the intervals `d + v`, `v` a multiple of `N`, do not all occur the same number of
times in `A`.

* `exists_isSection`: there is a set `S` of intervals with one element in each class other than that
  of 0, with `-S = S`, and such that `C` keeps the graph `y - x ∈ S`.
* `IsSection.common_eq`: two notes at the interval `d + v`, `d ∈ S`, have a number of common
  neighbours `sectionCount` that depends on `v` only.
* `IsSection.mem_iff_of_count_eq_zero`: if this number is 0 for all `v ≠ 0`, then `S` and 0 are the
  multiples of `q`. So `C` keeps the `q` classes modulo `q`, and is 2-transitive on each: `C` has
  `q` large parts (`BCILargeSystem.lean`), and two chords with isomorphic webs are affine images of
  each other (`IsSection.affineEquiv`).
* `IsSection.exists_conv_self`: the sums of a character of order `q` over `S` in each class give a
  function `T` on `ZMod N` whose convolution square is `(N - 1) δ₀ + l T`.
-/

@[expose] public section

open Finset ZMod

namespace OrbitCover.Squarefree

variable {n N q : ℕ} [NeZero n] {π : ZMod n →+* ZMod N} {A : Finset (ZMod n)}
  {C : Subgroup (Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n))}

/-- `S` has one element in each class modulo `N` other than that of 0, `-S = S`, and `C` keeps the
relation `y - x ∈ S`. -/
structure IsSection (π : ZMod n →+* ZMod N)
    (C : Subgroup (Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n))) (S : Finset (ZMod n)) : Prop where
  ne : ∀ d ∈ S, π d ≠ 0
  exists_mem : ∀ r, r ≠ 0 → ∃ d ∈ S, π d = r
  eq : ∀ d ∈ S, ∀ d' ∈ S, π d = π d' → d = d'
  neg : ∀ d ∈ S, -d ∈ S
  keep : ∀ w ∈ C, ∀ x y, y - x ∈ S ↔ w.1 y - w.1 x ∈ S

/-- An element that commutes with the translation by `N` commutes with those by its multiples. -/
theorem apply_add_of_commute (hn : n = N * q) (hNq : N.Coprime q) (hq : q.Prime)
    {w : Equiv.Perm (ZMod n)} (hw : ∀ x, w (x + N) = w x + N) {v : ZMod n} (hv : π v = 0)
    (x : ZMod n) : w (x + v) = w x + v := by
  have hN0 : (N : ZMod n) ≠ 0 := fun h => by
    have h0 := NeZero.pos n
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero (by rintro rfl; omega))
      ((ZMod.natCast_eq_zero_iff _ _).1 h)
    have := hq.two_le
    have : N ≠ 0 := by rintro rfl; omega
    rw [hn] at h1
    nlinarith [Nat.pos_of_ne_zero this]
  obtain ⟨k, rfl⟩ := exists_nsmul_of_map_eq_zero hn hNq hq (δ := (N : ZMod n))
    (by rw [map_natCast, ZMod.natCast_self]) hN0 hv
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, ← add_assoc, hw, ih (by simp), add_assoc]

/-- **The section.** -/
theorem exists_isSection [NeZero N] (hC : TwoTransParts π A C) (hn : n = N * q)
    (hNq : N.Coprime q) (hq : q.Prime) (hcomm : ∀ w ∈ C, ∀ x, w.1 (x + N) = w.1 x + N)
    {d₀ v₀ : ZMod n} (hd₀ : π d₀ ≠ 0) (hv₀ : π v₀ = 0)
    (hne : diffCount A (d₀ + v₀) ≠ diffCount A d₀) : ∃ S, IsSection π C S := by
  classical
  have hcm : ∀ w ∈ C, ∀ {v}, π v = 0 → ∀ x, w.1 (x + v) = w.1 x + v := fun w hw _ hv =>
    apply_add_of_commute hn hNq hq (hcomm w hw) hv
  have hsurj := ZMod.ringHom_surjective π
  -- the counts from `d₀` have no period
  have hper : ∀ δ, π δ = 0 → (∀ v, π v = 0 → diffCount A (d₀ + (v + δ)) = diffCount A (d₀ + v)) →
      δ = 0 := by
    intro δ hδ h
    by_contra h0
    refine hne (forall_of_period hn hNq hq (S := fun x => diffCount A x = diffCount A d₀) hδ h0
      (r := π d₀) (fun x hx h1 => ?_) rfl (by rw [map_add, hv₀, add_zero]) rfl)
    have h2 := h (x - d₀) (by rw [map_sub, hx, sub_self])
    rw [add_sub_cancel, show d₀ + (x - d₀ + δ) = x + δ by ring] at h2
    exact h2.trans h1
  let T : ZMod n → Prop := fun d => π d ≠ 0 ∧
    ∀ v, π v = 0 → diffCount A (d + v) = diffCount A (d₀ + v)
  have hT : ∀ r, r ≠ 0 → ∃ d, T d ∧ π d = r := fun r hr => by
    obtain ⟨x, rfl⟩ := hsurj r
    obtain ⟨g, hg, h0, h1⟩ := hC.two 0 d₀ 0 x (by rw [map_zero]; exact hd₀.symm)
      (by rw [map_zero]; exact hr.symm)
    have h2 : π (g.1 d₀ - g.1 0) = π x := by rw [map_sub, h0, h1, map_zero, sub_zero]
    refine ⟨g.1 d₀ - g.1 0, ⟨by rwa [h2], fun v hv => ?_⟩, h2⟩
    have h3 := WebIso.diffCount_eq (hC.le hg) 0 (d₀ + v)
    rw [sub_zero, hcm g hg hv] at h3
    rw [h3]
    congr 1; ring
  have hTe : ∀ d d', T d → T d' → π d = π d' → d = d' := fun d d' h h' hdd => by
    refine sub_eq_zero.1 (hper _ (by rw [map_sub, hdd, sub_self]) fun v hv => ?_)
    rw [← h'.2 _ (by rw [map_add, map_sub, hdd, hv, sub_self, add_zero]), ← h.2 v hv]
    congr 1; ring
  have hTkeep : ∀ w ∈ C, ∀ x y, T (y - x) ↔ T (w.1 y - w.1 x) := fun w hw x y => by
    have h1 : ∀ v, π v = 0 → diffCount A (y - x + v) = diffCount A (w.1 y - w.1 x + v) :=
      fun v hv => by
        have h2 := WebIso.diffCount_eq (hC.le hw) x (y + v)
        rw [hcm w hw hv] at h2
        rw [show y - x + v = y + v - x by ring, h2]
        congr 1; ring
    refine and_congr ?_ (forall₂_congr fun v hv => by rw [h1 v hv])
    rw [map_sub, map_sub, sub_ne_zero, sub_ne_zero, ne_eq, ne_eq, hC.cls w hw]
  -- the opposite intervals
  obtain ⟨e, he, heπ⟩ := hT (-π d₀) (neg_ne_zero.2 hd₀)
  set κ := e + d₀ with hκ
  have hκ0 : π κ = 0 := by rw [hκ, map_add, heπ, neg_add_cancel]
  have hF : ∀ v, π v = 0 → diffCount A (d₀ + v) = diffCount A (d₀ + (-κ - v)) := fun v hv => by
    rw [← he.2 v hv, ← diffCount_neg]
    congr 1
    rw [hκ]; ring
  have hTneg : ∀ d, T d → T (-d + κ) := fun d hd => by
    refine ⟨by rw [map_add, hκ0, add_zero, map_neg]; exact neg_ne_zero.2 hd.1, fun v hv => ?_⟩
    rw [hF v hv, ← hd.2 _ (by rw [map_sub, map_neg, hκ0, hv, neg_zero, sub_zero]),
      ← diffCount_neg]
    congr 1; ring
  obtain ⟨h, hh0, hh⟩ : ∃ h, π h = 0 ∧ h + h = κ := by
    have hqv : ∀ v, π v = 0 → q • v = 0 := fun v hv => by
      let ρ : ZMod n →+* ZMod q := ZMod.castHom ⟨N, by rw [hn, mul_comm]⟩ _
      refine eq_of_coords hn hNq (π := π) (ρ := ρ) ?_ ?_
      · rw [map_nsmul, hv, smul_zero, map_zero]
      · rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
    rcases hq.eq_two_or_odd' with rfl | ⟨m, hm⟩
    · refine ⟨0, map_zero π, ?_⟩
      rw [add_zero]
      symm
      refine hper κ hκ0 fun v hv => ?_
      rw [hF v hv]
      congr 2
      have h1 := hqv (v + κ) (by rw [map_add, hv, hκ0, add_zero])
      rw [two_nsmul] at h1
      linear_combination h1
    · refine ⟨(m + 1) • κ, by rw [map_nsmul, hκ0, smul_zero], ?_⟩
      rw [← add_smul, show m + 1 + (m + 1) = q + 1 by omega, succ_nsmul, hqv κ hκ0, zero_add]
  have hπh : ∀ d, π (d + h) = π d := fun d => by rw [map_add, hh0, add_zero]
  refine ⟨univ.filter fun d => T (d + h), ⟨fun d hd => ?_, fun r hr => ?_, fun d hd d' hd' h1 => ?_,
    fun d hd => ?_, fun w hw x y => ?_⟩⟩
  · rw [← hπh]
    exact (mem_filter.1 hd).2.1
  · obtain ⟨d, hd, hdr⟩ := hT r hr
    refine ⟨d - h, by simpa using hd, by rw [map_sub, hh0, sub_zero, hdr]⟩
  · exact add_right_cancel (hTe _ _ (mem_filter.1 hd).2 (mem_filter.1 hd').2
      (by rw [hπh, hπh, h1]))
  · have h1 := hTneg _ (mem_filter.1 hd).2
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rwa [← hh, show -(d + h) + (h + h) = -d + h by ring] at h1
  · simp only [mem_filter, mem_univ, true_and]
    have h1 := hTkeep w hw x (y + h)
    rw [hcm w hw hh0] at h1
    rwa [show y + h - x = y - x + h by ring, show w.1 y + h - w.1 x = w.1 y - w.1 x + h by ring]
      at h1

/-! ### Common neighbours -/

/-- The number of common neighbours of two notes at the interval `d`. -/
def sectionCount (S : Finset (ZMod n)) (d : ZMod n) : ℕ := #{z | z ∈ S ∧ d - z ∈ S}

namespace IsSection

variable {S : Finset (ZMod n)} (hS : IsSection π C S)
include hS

theorem common_eq (hC : TwoTransParts π A C) (hn : n = N * q) (hNq : N.Coprime q) (hq : q.Prime)
    (hcomm : ∀ w ∈ C, ∀ x, w.1 (x + N) = w.1 x + N) {d d' v : ZMod n} (hd : d ∈ S) (hd' : d' ∈ S)
    (hv : π v = 0) : sectionCount S (d + v) = sectionCount S (d' + v) := by
  obtain ⟨g, hg, h0, h1⟩ := hC.two 0 d 0 d' (by rw [map_zero]; exact (hS.ne d hd).symm)
    (by rw [map_zero]; exact (hS.ne d' hd').symm)
  have h2 : g.1 d = d' + g.1 0 := by
    rw [← sub_eq_iff_eq_add]
    refine hS.eq _ ((hS.keep g hg 0 d).1 (by rwa [sub_zero])) _ hd' ?_
    rw [map_sub, h0, h1, map_zero, sub_zero]
  refine card_equiv (g.1.trans (Equiv.subRight (g.1 0))) fun z => ?_
  simp only [mem_filter, mem_univ, true_and, Equiv.trans_apply, Equiv.subRight_apply]
  have h3 := hS.keep g hg 0 z
  have h4 := hS.keep g hg z (d + v)
  rw [sub_zero] at h3
  rw [apply_add_of_commute hn hNq hq (hcomm g hg) hv, h2] at h4
  rw [h3, h4]
  refine and_congr_right fun _ => iff_of_eq ?_
  congr 1; ring

theorem count_neg (d : ZMod n) : sectionCount S (-d) = sectionCount S d := by
  refine card_equiv (Equiv.neg _) fun z => ?_
  simp only [mem_filter, mem_univ, true_and, Equiv.neg_apply]
  have h1 : ∀ x, x ∈ S ↔ -x ∈ S := fun x => ⟨hS.neg x, fun h => by simpa using hS.neg _ h⟩
  rw [h1 z, h1 (-d - z)]
  refine and_congr_right fun _ => iff_of_eq ?_
  congr 1; ring

/-! ### The first case -/

/-- If two notes at the interval `d + v` have no common neighbour for `v ≠ 0`, then `S` and 0 are
the multiples of `q`. -/
theorem mem_iff_of_count_eq_zero (hn : n = N * q) (hNq : N.Coprime q)
    (h0 : ∀ d ∈ S, ∀ v, π v = 0 → v ≠ 0 → sectionCount S (d + v) = 0) (ρ : ZMod n →+* ZMod q)
    (x : ZMod n) : ρ x = 0 ↔ x = 0 ∨ x ∈ S := by
  have hadd : ∀ d ∈ S, ∀ d', (d' = 0 ∨ d' ∈ S) → d' + d = 0 ∨ d' + d ∈ S := by
    rintro d hd d' (rfl | hd')
    · exact .inr (by rwa [zero_add])
    by_cases h : π (d' + d) = 0
    · left
      have h1 := hS.eq _ (hS.neg d hd) d' hd' (by
        rw [map_neg, neg_eq_iff_add_eq_zero, add_comm, ← map_add, h])
      rw [← h1, neg_add_cancel]
    · obtain ⟨e, he, hee⟩ := hS.exists_mem _ h
      right
      by_contra h2
      have h3 := h0 e he (d' + d - e) (by rw [map_sub, hee, sub_self]) fun h3 =>
        h2 (by rwa [sub_eq_zero.1 h3])
      rw [add_sub_cancel, sectionCount, card_eq_zero] at h3
      exact notMem_empty d (h3 ▸ by simp [hd, hd'])
  have key : ∀ d ∈ S, ρ d = 0 := fun d hd => by
    have h1 : ∀ k : ℕ, k • d = 0 ∨ k • d ∈ S := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [succ_nsmul]; exact hadd d hd _ ih
    have h2 : N • d = 0 := (h1 N).resolve_right fun h => hS.ne _ h (by
      rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul])
    have h3 := congrArg ρ h2
    rw [map_nsmul, map_zero, nsmul_eq_mul] at h3
    exact ((ZMod.isUnit_iff_coprime N q).2 hNq).mul_right_eq_zero.1 h3
  constructor
  · intro h
    by_cases h1 : π x = 0
    · exact .inl (eq_of_coords hn hNq (π := π) (ρ := ρ) (by rw [h1, map_zero])
        (by rw [h, map_zero]))
    · obtain ⟨d, hd, hdx⟩ := hS.exists_mem _ h1
      exact .inr (eq_of_coords hn hNq (π := π) (ρ := ρ) hdx (by rw [h, key d hd]) ▸ hd)
  · rintro (rfl | h)
    · exact map_zero ρ
    · exact key x h

/-- **The large parts.** -/
theorem affineEquiv (hC : TwoTransParts π A C) (hn : n = N * q) (hNq : N.Coprime q)
    (hM : LargeParts q N)
    (h0 : ∀ d ∈ S, ∀ v, π v = 0 → v ≠ 0 → sectionCount S (d + v) = 0) {B : Finset (ZMod n)}
    (hA : chordPer (A : Set (ZMod n)) = ⊥) (hB : chordPer (B : Set (ZMod n)) = ⊥)
    {a b : Equiv.Perm (ZMod n)} (hab : WebIso (A : Set (ZMod n)) B a b)
    (hc : a⁻¹ * Equiv.addRight 1 * a ∈ C.map (MonoidHom.fst _ _)) : AffineEquiv A B := by
  have hqn : q ∣ n := ⟨N, by rw [hn, mul_comm]⟩
  have key := hS.mem_iff_of_count_eq_zero hn hNq h0 (ZMod.castHom hqn _)
  have hrel : ∀ x y, (Equiv.addRight (1 : ZMod n) ^ q).SameCycle x y ↔ y - x = 0 ∨ y - x ∈ S :=
    fun x y => by rw [sameCycle_addRight_pow_iff hqn, ← key, map_sub, sub_eq_zero, eq_comm]
  refine affineEquiv_of_largeParts hM (hn.trans (mul_comm _ _)) hA hB hab
    (K := C.map (MonoidHom.fst _ _)) (Subgroup.map_mono hC.le) ⟨_, hC.shift 1, rfl⟩ hc ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩ x y
    rw [hrel, hrel, hS.keep w hw]
    refine or_congr_left ?_
    rw [sub_eq_zero, sub_eq_zero]
    exact w.1.injective.eq_iff.symm
  · intro p p' hp hp' hp0 hp0'
    rw [hrel, sub_zero] at hp hp'
    replace hp := hp.resolve_left hp0
    replace hp' := hp'.resolve_left hp0'
    obtain ⟨g, hg, h1, h2⟩ := hC.two 0 p 0 p' (by rw [map_zero]; exact (hS.ne _ hp).symm)
      (by rw [map_zero]; exact (hS.ne _ hp').symm)
    refine ⟨_, ⟨(Equiv.addRight (-g.1 0), Equiv.addRight (-g.1 0)) * g,
      mul_mem (hC.shift _) hg, rfl⟩, add_neg_cancel _, ?_⟩
    change g.1 p + -g.1 0 = p'
    rw [← sub_eq_add_neg]
    refine hS.eq _ ((hS.keep g hg 0 p).1 (by rwa [sub_zero])) _ hp' ?_
    rw [map_sub, h1, h2, map_zero, sub_zero]

/-! ### The convolution square -/

/-- **The function on the classes.** Let `χ` be a character of `ZMod q`. The value `T r` is `χ` at
the element of `S` in the class `r`, 0 for `r = 0`. -/
theorem exists_conv_self [NeZero N] [NeZero q] (hC : TwoTransParts π A C) (hn : n = N * q)
    (hNq : N.Coprime q) (hq : q.Prime) (hcomm : ∀ w ∈ C, ∀ x, w.1 (x + N) = w.1 x + N)
    (ρ : ZMod n →+* ZMod q) {F : Type*} [CommRing F] (χ : AddChar (ZMod q) F) {e : ZMod q → ZMod n}
    (he1 : ∀ t, π (e t) = 0) (he2 : ∀ t, ρ (e t) = t) {d₀ : ZMod n} (hd₀ : d₀ ∈ S) :
    ∃ T : ZMod N → F, T 0 = 0 ∧ (∀ d ∈ S, T (π d) = χ (ρ d)) ∧
      ∀ r, ∑ x, T x * T (r - x) = (if r = 0 then ((N - 1 : ℕ) : F) else 0) +
        (∑ t, (sectionCount S (d₀ + e t) : F) * χ t) * T r := by
  classical
  let θ : ZMod n → F := fun z => if z ∈ S then χ (ρ z) else 0
  let T : ZMod N → F := fun r => ∑ z with π z = r, θ z
  have hT0 : T 0 = 0 := sum_eq_zero fun z hz => by
    simp only [θ]
    rw [ite_eq_right]
    exact fun h => hS.ne z h (mem_filter.1 hz).2
  have hTd : ∀ d ∈ S, T (π d) = χ (ρ d) := fun d hd => by
    simp only [T]
    rw [sum_eq_single d]
    · simp only [θ]; rw [ite_eq_left hd]
    · intro z hz hzd
      simp only [θ]
      rw [ite_eq_right]
      exact fun h => hzd (hS.eq z h d hd (mem_filter.1 hz).2)
    · intro h; simp at h
  refine ⟨T, hT0, hTd, fun r => ?_⟩
  -- the sums over the notes
  have h1 : ∑ x, T x * T (r - x) = ∑ y with π y = r, χ (ρ y) * sectionCount S y := by
    have h2 : ∀ z, ∑ z' with π z' = r - π z, θ z' = ∑ y with π y = r, θ (y - z) := fun z => by
      refine sum_equiv (Equiv.addRight z) (fun z' => ?_) fun z' _ => ?_
      · simp [eq_sub_iff_add_eq]
      · simp
    have h3 : ∑ x, T x * T (r - x) = ∑ z, θ z * ∑ y with π y = r, θ (y - z) := by
      rw [← sum_fiberwise univ π]
      refine sum_congr rfl fun x _ => ?_
      simp only [T]
      rw [sum_mul]
      refine sum_congr rfl fun z hz => ?_
      rw [← h2, (mem_filter.1 hz).2]
    rw [h3]
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sectionCount, card_filter, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    simp only [θ]
    by_cases hz : z ∈ S <;> by_cases hyz : y - z ∈ S <;> simp [hz, hyz]
    rw [← AddChar.map_add_eq_mul]
    simp
  rw [h1]
  by_cases hr : r = 0
  · subst hr
    rw [ite_eq_left rfl, hT0, mul_zero, add_zero, sum_eq_single 0]
    · rw [map_zero, AddChar.map_zero_eq_one, one_mul]
      congr 1
      have h2 : univ.filter (fun z : ZMod n => z ∈ S ∧ 0 - z ∈ S) = S := by
        ext z
        simp only [mem_filter, mem_univ, true_and, zero_sub]
        exact ⟨fun h => h.1, fun h => ⟨h, hS.neg z h⟩⟩
      rw [sectionCount, h2, ← ZMod.card N, ← card_univ, ← card_erase_of_mem (mem_univ 0)]
      refine card_bij (fun d _ => π d) (fun d hd => by simpa using hS.ne d hd)
        (fun d hd d' hd' h => hS.eq d hd d' hd' h) fun r hr => ?_
      obtain ⟨d, hd, h⟩ := hS.exists_mem r (mem_erase.1 hr).1
      exact ⟨d, hd, h⟩
    · intro y hy hy0
      have h2 : sectionCount S y = 0 := by
        rw [sectionCount, card_eq_zero, filter_eq_empty_iff]
        rintro z - ⟨h3, h4⟩
        refine hy0 ?_
        have h5 := hS.eq _ (hS.neg z h3) _ h4 (by
          rw [map_neg, map_sub, (mem_filter.1 hy).2, zero_sub])
        linear_combination -h5
      rw [h2, Nat.cast_zero, mul_zero]
    · intro h; simp at h
  · obtain ⟨d, hd, rfl⟩ := hS.exists_mem r hr
    rw [ite_eq_right hr, zero_add, hTd d hd, sum_mul]
    symm
    refine sum_bij (fun t _ => d + e t) (fun t _ => by simp [he1]) (fun t _ t' _ h => ?_)
      (fun y hy => ⟨ρ (y - d), mem_univ _, ?_⟩) fun t _ => ?_
    · rw [← he2 t, add_left_cancel h, he2]
    · refine eq_of_coords hn hNq (π := π) (ρ := ρ) ?_ ?_
      · rw [map_add, he1, add_zero, (mem_filter.1 hy).2]
      · rw [map_add, he2, map_sub, add_sub_cancel]
    · rw [hS.common_eq hC hn hNq hq hcomm hd₀ hd (he1 t), map_add, he2, AddChar.map_add_eq_mul]
      ring

/-- The numbers of common neighbours have the sum `N - 2`. -/
theorem sum_count [NeZero N] [NeZero q] (hn : n = N * q) (hNq : N.Coprime q)
    (ρ : ZMod n →+* ZMod q) {e : ZMod q → ZMod n}
    (he1 : ∀ t, π (e t) = 0) (he2 : ∀ t, ρ (e t) = t) {d₀ : ZMod n} (hd₀ : d₀ ∈ S) :
    ∑ t, sectionCount S (d₀ + e t) = N - 2 := by
  classical
  have h1 : #(S.erase d₀) = N - 2 := by
    have h2 : #S = N - 1 := by
      rw [← ZMod.card N, ← card_univ, ← card_erase_of_mem (mem_univ 0)]
      refine card_bij (fun d _ => π d) (fun d hd => by simpa using hS.ne d hd)
        (fun d hd d' hd' h => hS.eq d hd d' hd' h) fun r hr => ?_
      obtain ⟨d, hd, h⟩ := hS.exists_mem r (mem_erase.1 hr).1
      exact ⟨d, hd, h⟩
    rw [card_erase_of_mem hd₀, h2]; omega
  -- the note `z ≠ d₀` of `S` is counted once
  have h2 : ∀ z ∈ S.erase d₀, ∃ t, d₀ + e t - z ∈ S := fun z hz => by
    rw [mem_erase] at hz
    obtain ⟨d, hd, h⟩ := hS.exists_mem (π (d₀ - z)) fun h => hz.1
      (hS.eq _ hz.2 _ hd₀ (by rw [map_sub, sub_eq_zero] at h; exact h.symm))
    refine ⟨ρ (d + z - d₀), ?_⟩
    rwa [show d₀ + e (ρ (d + z - d₀)) - z = d from
      eq_of_coords hn hNq (π := π) (ρ := ρ) (by
        rw [map_sub, map_add, he1, add_zero, ← map_sub, h]) (by
        rw [map_sub, map_add, he2, map_sub, map_add]; ring)]
  rw [← h1, card_eq_sum_card_fiberwise (f := fun z => if h : ∃ t, d₀ + e t - z ∈ S then h.choose
    else 0) (t := univ) fun _ _ => by simp]
  refine sum_congr rfl fun t _ => ?_
  rw [sectionCount]
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and, mem_erase]
  have huniq : ∀ t t', d₀ + e t - z ∈ S → d₀ + e t' - z ∈ S → t = t' := fun t t' h h' => by
    have h3 := hS.eq _ h _ h' (by simp [he1])
    have h4 : e t = e t' := by linear_combination h3
    rw [← he2 t, h4, he2]
  constructor
  · rintro ⟨hz, hzt⟩
    refine ⟨⟨?_, hz⟩, ?_⟩
    · rintro rfl
      refine hS.ne _ hzt ?_
      rw [add_sub_cancel_left, he1]
    · have h3 : ∃ t, d₀ + e t - z ∈ S := ⟨t, hzt⟩
      rw [dite_eq_left h3]
      exact huniq _ _ h3.choose_spec hzt
  · rintro ⟨hz, h3⟩
    have h4 := h2 z (mem_erase.2 hz)
    rw [dite_eq_left h4] at h3
    exact ⟨hz.2, h3 ▸ h4.choose_spec⟩

end IsSection

end OrbitCover.Squarefree
