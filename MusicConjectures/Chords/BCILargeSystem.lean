module

public import MusicConjectures.Chords.BCIEqualPieces
public import MusicConjectures.Chords.BCIOfCyclicStep

/-!
# On 210 notes, webs with two, three or seven large parts

Let `A` and `B` be two chords without period on 210 notes, with isomorphic webs, and `K` a group of
symmetries of the web of `A` that holds the translation by 1 and its copy by the isomorphism. If `K`
keeps the classes modulo `M` = 2, 3 or 7, and if its elements that fix 0 carry each other note of
the class of 0 to each other one, *then `A` and `B` are affine images of each other*
(`affineEquiv_of_largeParts`).

Both chords are typed (`IsTyped`): for `M` = 2, 3 by `isTyped_of_two_or_three`, for `M` = 7 by
`piece_cases` and `nsmul_sub_eq_zero`, as 29 is a prime. Two typed chords with isomorphic webs are
affine images of each other (`affineEquiv_of_isTyped`).
-/

@[expose] public section

open Finset ZMod

namespace OrbitCover.Squarefree

/-- A symmetry of the web of a chord without period is known by its action on the notes. -/
theorem snd_eq_of_fst_eq {G : Type*} [AddCommGroup G] {A : Set G} (hA : chordPer A = ⊥)
    {g h : Equiv.Perm G × Equiv.Perm G} (hg : g ∈ webGroup A) (hh : h ∈ webGroup A)
    (h1 : g.1 = h.1) : g.2 = h.2 := by
  ext z
  have h2 : g.2 z - h.2 z ∈ chordPer A := fun x => by
    have h3 := hg (g.1.symm (h.2 z - x)) z
    have h4 := hh (g.1.symm (h.2 z - x)) z
    rw [Equiv.apply_symm_apply] at h3
    rw [← h1, Equiv.apply_symm_apply, sub_sub_cancel] at h4
    rw [← h4, h3]
    congr! 1
    abel
  rw [hA, AddSubgroup.mem_bot, sub_eq_zero] at h2
  exact h2

/-- `M` large parts of `j` notes, on 210 notes. -/
def LargeParts (M j : ℕ) : Prop := M = 2 ∧ j = 105 ∨ M = 3 ∧ j = 70 ∨ M = 7 ∧ j = 30

/-- The elements of `K` that fix 0 carry each other note of the class of 0 modulo `M` to each other
one. -/
def TransAtZero {n : ℕ} (K : Subgroup (Equiv.Perm (ZMod n))) (M : ℕ) : Prop :=
  ∀ p p', (Equiv.addRight (1 : ZMod n) ^ M).SameCycle 0 p →
    (Equiv.addRight (1 : ZMod n) ^ M).SameCycle 0 p' → p ≠ 0 → p' ≠ 0 →
      ∃ g ∈ K, g 0 = 0 ∧ g p = p'

variable {n M j : ℕ} [NeZero n] {A B : Finset (ZMod n)} {K : Subgroup (Equiv.Perm (ZMod n))}

theorem isTyped_of_largeParts (hM : LargeParts M j) (hn : n = M * j) (hMn : M ∣ n)
    (hA : chordPer (A : Set (ZMod n)) = ⊥)
    (hK : K ≤ (webGroup (A : Set (ZMod n))).map (MonoidHom.fst _ _))
    (hr : Equiv.addRight 1 ∈ K) (hH : K ≤ orbKeep (Equiv.addRight (1 : ZMod n) ^ M))
    (h2 : TransAtZero K M) : IsTyped (ZMod.castHom hMn (ZMod M)) A := by
  obtain ⟨G, hG, -, hKG, hcls, h2'⟩ := exists_partGroup hMn hK hH h2
  have hT : ∀ t : ZMod n, (Equiv.addRight t, Equiv.addRight t) ∈ G := fun t => by
    have h3 : Equiv.addRight t ∈ K := by
      have := pow_mem hr t.val
      convert this using 1
      ext x
      rw [addRight_one_pow, nsmul_one, ZMod.natCast_zmod_val]; rfl
    obtain ⟨w, hw, hw1⟩ := hKG _ h3
    have h4 := snd_eq_of_fst_eq hA (hG hw) (addRight_mem_webGroup _ t) hw1
    convert hw
    · exact hw1.symm
    · exact h4.symm
  rcases hM with h | h | ⟨rfl, rfl⟩
  · have : NeZero M := ⟨by omega⟩
    have : NeZero j := ⟨by omega⟩
    exact isTyped_of_two_or_three (.inl h) hn hG hT hcls h2' hA
  · have : NeZero M := ⟨by omega⟩
    have : NeZero j := ⟨by omega⟩
    exact isTyped_of_two_or_three (.inr h) hn hG hT hcls h2' hA
  · have h29 : Nat.Prime 29 := by norm_num
    have hcard : #(cls0 (ZMod.castHom hMn (ZMod 7))) = 29 + 1 := card_class hn 0
    exact isTyped_of_marked hn (by norm_num)
      (fun r => piece_cases h29 (by norm_num) hcard hG hcls h2' r)
      fun v v' hv hv' => nsmul_sub_eq_zero h29 (by norm_num) hcard hG hcls h2' hv hv'

/-- **Two, three or seven large parts.** -/
theorem affineEquiv_of_largeParts (hM : LargeParts M j) (hn : n = M * j)
    (hA : chordPer (A : Set (ZMod n)) = ⊥) (hB : chordPer (B : Set (ZMod n)) = ⊥)
    {a b : Equiv.Perm (ZMod n)} (hab : WebIso (A : Set (ZMod n)) B a b)
    (hK : K ≤ (webGroup (A : Set (ZMod n))).map (MonoidHom.fst _ _))
    (hr : Equiv.addRight 1 ∈ K) (hc : a⁻¹ * Equiv.addRight 1 * a ∈ K)
    (hH : K ≤ orbKeep (Equiv.addRight (1 : ZMod n) ^ M)) (h2 : TransAtZero K M) :
    AffineEquiv A B := by
  have hMn : M ∣ n := ⟨j, hn⟩
  have hcl := castHom_eq_iff_of_mem_orbKeep hMn (hH hc)
  have hcl' : ∀ x y, (Equiv.addRight (1 : ZMod n) ^ M).SameCycle x y ↔
      (Equiv.addRight (1 : ZMod n) ^ M).SameCycle (a x) (a y) := fun x y => by
    rw [sameCycle_addRight_pow_iff hMn, sameCycle_addRight_pow_iff hMn, hcl]
  have hMj : M.Coprime j ∧ 3 ≤ j ∧ M.Prime := by
    rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have : NeZero M := ⟨hMj.2.2.ne_zero⟩
  have hinv : ∀ x, a (a⁻¹ x) = x := a.apply_symm_apply
  have hinvb : ∀ x, b (b⁻¹ x) = x := b.apply_symm_apply
  refine affineEquiv_of_isTyped hn hMj.1 hMj.2.1 hMj.2.2
    (isTyped_of_largeParts hM hn hMn hA hK hr hH h2)
    (isTyped_of_largeParts (K := K.map (MulAut.conj a).toMonoidHom) hM hn hMn hB ?_ ?_ ?_ ?_)
    hA hB hab hcl
  · rintro _ ⟨k, hk, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hK hk
    refine ⟨(a, b) * w * (a, b)⁻¹, fun y z => ?_, rfl⟩
    have h3 := hw (a⁻¹ y) (b⁻¹ z)
    have h4 := hab (a⁻¹ y) (b⁻¹ z)
    have h5 := hab (w.1 (a⁻¹ y)) (w.2 (b⁻¹ z))
    rw [hinv, hinvb] at h4
    rw [← h4, h3, h5]
    rfl
  · exact ⟨_, hc, by simp [mul_assoc]⟩
  · rintro _ ⟨k, hk, rfl⟩ x y
    have h3 := hcl' (a⁻¹ x) (a⁻¹ y)
    rw [hinv, hinv] at h3
    rw [← h3, hH hk, hcl']
    rfl
  · intro p p' h h' hp hp'
    set x0 := a⁻¹ 0 with hx0
    have hax : a x0 = 0 := a.apply_symm_apply 0
    have h3 : ∀ {p}, (Equiv.addRight (1 : ZMod n) ^ M).SameCycle 0 p → p ≠ 0 →
        (Equiv.addRight (1 : ZMod n) ^ M).SameCycle 0 (a⁻¹ p - x0) ∧ a⁻¹ p - x0 ≠ 0 := by
      intro p h hp
      refine ⟨?_, fun h4 => hp ?_⟩
      · have h5 := (hcl' x0 (a⁻¹ p)).2 (by rwa [hax, hinv])
        rw [sameCycle_addRight_pow_iff hMn] at h5 ⊢
        rw [map_sub, h5, sub_self, map_zero]
      · rw [← hax, ← sub_eq_zero.1 h4, hinv]
    have hT : ∀ t : ZMod n, Equiv.addRight t ∈ K := fun t => by
      have := pow_mem hr t.val
      convert this using 1
      ext x
      rw [addRight_one_pow, nsmul_one, ZMod.natCast_zmod_val]; rfl
    obtain ⟨g, hg, h0, h1⟩ := h2 _ _ (h3 h hp).1 (h3 h' hp').1 (h3 h hp).2 (h3 h' hp').2
    refine ⟨_, ⟨Equiv.addRight x0 * g * Equiv.addRight (-x0),
      mul_mem (mul_mem (hT _) hg) (hT _), rfl⟩, ?_, ?_⟩
    · change a (g (a⁻¹ 0 + -x0) + x0) = 0
      rw [← hx0, add_neg_cancel, h0, zero_add, hax]
    · change a (g (a⁻¹ p + -x0) + x0) = p'
      rw [← sub_eq_add_neg, h1, sub_add_cancel, hinv]

end OrbitCover.Squarefree
