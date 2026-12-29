module

public import MusicConjectures.Chords.BCITypedChords
public import KnownResultsPaperLib.Combinatorics.Additive.CyclicDifferenceSetsTwo

/-!
# Groups of webs with a few large parts: general lemmas

Let `n = M j` with `M` prime to `j`, and let `G` be a group of symmetries of the web of a chord `A`
that keeps the classes of notes modulo `M`. Suppose that the elements of `G` that fix the note 0
carry each other note of the class of 0 to each other one.

* `card_piece_le_or_le`: the part, in one class, of a set of differences that such elements keep is
  a difference set of `ZMod j` after a translation. If `ZMod j` has only the trivial ones, that part
  has at most one element, or all but at most one.
* `nsmul_eq_zero_of_fixed`: if every element that fixes 0 and keeps each class fixes `δ`, then
  `M δ = 0`.
* `exists_mem_of_sq_mem`: in a group transitive on an odd number of points, a subgroup that holds
  all the squares is transitive.
-/

@[expose] public section

open Finset

namespace OrbitCover.Squarefree

/-! ### Squares -/

/-- Let `N` be a normal subgroup of a finite group `H` that acts, and `S` a set that `H` keeps and
on which it is transitive. If the index of `N` is prime to the size of `S`, so is `N`. -/
theorem exists_mem_of_coprime_index {H X : Type*} [Group H] [Finite H] [MulAction H X]
    (N : Subgroup H) [N.Normal] {S : Finset X} (hcop : N.index.Coprime #S)
    (hstab : ∀ g : H, ∀ x ∈ S, g • x ∈ S) (htr : ∀ x ∈ S, ∀ y ∈ S, ∃ g : H, g • x = y) :
    ∀ x ∈ S, ∀ y ∈ S, ∃ g ∈ N, g • x = y := by
  intro x hx y hy
  have horb : Nat.card (MulAction.orbit H x) = #S := by
    have : (MulAction.orbit H x : Set X) = S := by
      ext z
      exact ⟨fun ⟨g, h⟩ => h ▸ hstab g x hx, fun hz => htr x hx z hz⟩
    rw [this]; simp
  have hsup : N ⊔ MulAction.stabilizer H x = ⊤ := by
    rw [← Subgroup.index_eq_one]
    refine Nat.dvd_one.1 (hcop ▸ Nat.dvd_gcd (Subgroup.index_dvd_of_le le_sup_left) ?_)
    rw [← horb, Nat.card_coe_set_eq, ← MulAction.index_stabilizer]
    exact Subgroup.index_dvd_of_le le_sup_right
  obtain ⟨g, rfl⟩ := htr x hx y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 (hsup ▸ Subgroup.mem_top g)
  exact ⟨a, ha, by rw [mul_smul, show b • x = x from hb]⟩

/-- Let `H` be a subgroup of a finite group that acts, and `N` a subgroup that holds the squares of
the elements of `H`. If `H` keeps a set `S` of odd size and is transitive on it, so is `N`. -/
theorem exists_mem_of_sq_mem {Γ X : Type*} [Group Γ] [Finite Γ] [MulAction Γ X] {H N : Subgroup Γ}
    (hsq : ∀ g ∈ H, g * g ∈ N) {S : Finset X} (hS : Odd #S)
    (hstab : ∀ g ∈ H, ∀ x ∈ S, g • x ∈ S)
    (htr : ∀ x ∈ S, ∀ y ∈ S, ∃ g ∈ H, g • x = y) :
    ∀ x ∈ S, ∀ y ∈ S, ∃ g ∈ N, g • x = y := by
  intro x hx y hy
  -- `N` is normal in `H`, of index a power of 2
  let N' : Subgroup H := N.subgroupOf H
  have hsq' : ∀ g : H, g * g ∈ N' := fun g => hsq g.1 g.2
  have hnorm : N'.Normal := ⟨fun a ha g => by
    have e : g * a * g⁻¹ = (g * a) * (g * a) * (a⁻¹ * (g⁻¹ * g⁻¹)) := by group
    rw [e]
    exact mul_mem (hsq' _) (mul_mem (inv_mem ha) (hsq' _))⟩
  have h2 : IsPGroup 2 (H ⧸ N') := fun q => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨1, by
      rw [pow_one, pow_two, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]; exact hsq' g⟩
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := 2)).1 h2
  obtain ⟨g, hg, h⟩ := exists_mem_of_coprime_index N' (S := S) (by
      rw [show N'.index = 2 ^ k from hk]
      exact Nat.Coprime.pow_left _ ((Nat.coprime_two_left).2 hS))
    (fun g => hstab g.1 g.2) (fun x hx y hy => by
      obtain ⟨g, hg, h⟩ := htr x hx y hy
      exact ⟨⟨g, hg⟩, h⟩) x hx y hy
  exact ⟨g.1, hg, h⟩

/-! ### Pieces that are difference sets -/

variable {n M j : ℕ} [NeZero n] {π : ZMod n →+* ZMod M}

/-- **A piece of a set of differences is a difference set.** Let `S` be a set of differences and `r`
a class modulo `M`. Suppose that for any two notes `p`, `p'` other than 0 in the class of 0, some
pair of permutations keeps the relation `z - y ∈ S` and the class `r` of `z`, fixes 0 and carries
`p` to `p'`. Then `S` has at most one element in the class `r`, or all but at most one, if the only
difference sets on `j` notes are the trivial ones. -/
theorem card_piece_le_or_le [NeZero j] (hn : n = M * j) (hMj : M.Coprime j)
    (hD : ZMod.OnlyTrivialDifferenceSets j) {S : Finset (ZMod n)} {r : ZMod M}
    (h : ∀ p p' : ZMod n, π p = 0 → π p' = 0 → p ≠ 0 → p' ≠ 0 →
      ∃ g : Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n), (∀ y z, z - y ∈ S ↔ g.2 z - g.1 y ∈ S) ∧
        (∀ z, π z = r ↔ π (g.2 z) = r) ∧ g.1 0 = 0 ∧ g.1 p = p') :
    pieceCard π S r ≤ 1 ∨ j - 1 ≤ pieceCard π S r := by
  classical
  let φ : ZMod n ≃+* ZMod M × ZMod j :=
    (ZMod.ringEquivCongr hn).trans (ZMod.chineseRemainder hMj)
  have hπ : ∀ x, π x = (φ x).1 := fun x => by
    have := Subsingleton.elim π ((RingHom.fst _ _).comp φ.toRingHom)
    exact DFunLike.congr_fun this x
  let D : Finset (ZMod j) := {y | φ.symm (r, y) ∈ S}
  have hcard : #D = pieceCard π S r := by
    refine card_bij (fun y _ => φ.symm (r, y)) ?_ ?_ ?_
    · intro y hy
      simp only [D, mem_filter, mem_univ, true_and] at hy ⊢
      exact ⟨by rw [hπ, φ.apply_symm_apply], hy⟩
    · intro y _ y' _ h
      exact congrArg Prod.snd (φ.symm.injective h)
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      have e : φ.symm (r, (φ x).2) = x := by
        rw [RingEquiv.symm_apply_eq, ← hx.1, hπ]
      exact ⟨(φ x).2, by simp only [D, mem_filter, mem_univ, true_and]; rw [e]; exact hx.2, e⟩
  -- the interval counts of `D`
  have hcount : ∀ d, diffCount D d = #{z | π z = r ∧ z ∈ S ∧ z - φ.symm (0, d) ∈ S} := fun d => by
    have h1 := card_blocks D 0 d
    rw [sub_zero] at h1
    rw [← h1]
    refine card_bij (fun y _ => φ.symm (r, y)) ?_ ?_ ?_
    · intro y hy
      simp only [D, mem_filter, mem_univ, true_and, sub_zero] at hy ⊢
      exact ⟨by rw [hπ, φ.apply_symm_apply], hy.1, by
        rw [← map_sub, Prod.mk_sub_mk, sub_zero]; exact hy.2⟩
    · intro y _ y' _ h
      exact congrArg Prod.snd (φ.symm.injective h)
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      have e : φ.symm (r, (φ x).2) = x := by
        rw [RingEquiv.symm_apply_eq, ← hx.1, hπ]
      refine ⟨(φ x).2, ?_, e⟩
      simp only [D, mem_filter, mem_univ, true_and, sub_zero]
      refine ⟨by rw [e]; exact hx.2.1, ?_⟩
      rw [show ((r, (φ x).2 - d) : ZMod M × ZMod j) = (r, (φ x).2) - (0, d) by simp, map_sub, e]
      exact hx.2.2
  have hconst : ∀ d d', d ≠ 0 → d' ≠ 0 → diffCount D d = diffCount D d' := fun d d' hd hd' => by
    have h0 : ∀ d : ZMod j, π (φ.symm (0, d)) = 0 := fun d => by rw [hπ, φ.apply_symm_apply]
    have h1 : ∀ d : ZMod j, d ≠ 0 → φ.symm (0, d) ≠ 0 := fun d hd h => hd (by
      have := congrArg Prod.snd ((RingEquiv.symm_apply_eq φ).1 h)
      simpa using this)
    obtain ⟨g, hg, hgr, hg0, hgp⟩ := h _ _ (h0 d) (h0 d') (h1 d hd) (h1 d' hd')
    rw [hcount, hcount]
    refine card_equiv g.2 fun z => ?_
    simp only [mem_filter, mem_univ, true_and]
    refine and_congr (hgr z) (and_congr ?_ ?_)
    · have := hg 0 z
      rwa [sub_zero, hg0, sub_zero] at this
    · have := hg (φ.symm (0, d)) z
      rwa [hgp] at this
  have hDS : ∃ l, D.IsDifferenceSet j #D l := by
    by_cases h1 : ∃ d : ZMod j, d ≠ 0
    · obtain ⟨d, hd⟩ := h1
      exact ⟨diffCount D d, ZMod.card j, rfl, fun e he => hconst e d he hd⟩
    · push Not at h1
      exact ⟨0, ZMod.card j, rfl, fun e he => (he (h1 e)).elim⟩
  obtain ⟨l, hl⟩ := hDS
  rw [← hcard]
  exact hD D _ l hl

/-- A piece with at most one note, or all but at most one, is full, empty or marked. -/
theorem piece_full_or_empty_or_marked (hn : n = M * j) [NeZero M] {A : Finset (ZMod n)}
    {r : ZMod M} (h : pieceCard π A r ≤ 1 ∨ j - 1 ≤ pieceCard π A r) :
    (∀ u, π u = r → u ∈ A) ∨ (∀ u, π u = r → u ∉ A) ∨ ∃ v, π v = r ∧ Marked π A v := by
  classical
  have h1 : #{u | π u = r ∧ u ∉ A} + pieceCard π A r = j := by
    rw [← card_class (π := π) hn r, pieceCard, ← filter_filter, ← filter_filter, add_comm]
    exact card_filter_add_card_filter_not _
  have key : ∀ P : ZMod n → Prop, [DecidablePred P] → #{u | π u = r ∧ P u} ≤ 1 →
      (∀ u, π u = r → ¬ P u) ∨ ∃ v, π v = r ∧ ∀ u, π u = r → (P u ↔ u = v) := by
    intro P _ hP
    by_cases h0 : ∃ v, π v = r ∧ P v
    · obtain ⟨v, hv, hPv⟩ := h0
      refine .inr ⟨v, hv, fun u hu => ⟨fun h2 => ?_, fun h2 => h2 ▸ hPv⟩⟩
      exact card_le_one.1 hP u (by simp [hu, h2]) v (by simp [hv, hPv])
    · exact .inl fun u hu h2 => h0 ⟨u, hu, h2⟩
  rcases h with h | h
  · rcases key (· ∈ A) h with h2 | ⟨v, hv, h2⟩
    · exact .inr (.inl h2)
    · exact .inr (.inr ⟨v, hv, .inl fun u hu => h2 u (hu.trans hv)⟩)
  · rcases key (· ∉ A) (by omega) with h2 | ⟨v, hv, h2⟩
    · exact .inl fun u hu => not_not.1 (h2 u hu)
    · refine .inr (.inr ⟨v, hv, .inr fun u hu => ?_⟩)
      rw [← not_iff_not, not_not]
      exact h2 u (hu.trans hv)

/-! ### Fixed differences -/

omit [NeZero n] in
/-- **A difference fixed by the stabiliser of 0 is killed by `M`.** `N` is a set of permutations
stable by the translations. -/
theorem nsmul_eq_zero_of_fixed {N : Set (Equiv.Perm (ZMod n))}
    (hN : ∀ g ∈ N, ∀ t, Equiv.addRight (-t) * g * Equiv.addRight t ∈ N)
    (htr : ∀ p p', π p = 0 → π p' = 0 → p ≠ 0 → p' ≠ 0 → ∃ g ∈ N, g 0 = 0 ∧ g p = p')
    (h2 : ∀ p : ZMod n, ∃ p', π p' = 0 ∧ p' ≠ 0 ∧ p' ≠ p) {δ : ZMod n}
    (hδ : ∀ g ∈ N, g 0 = 0 → g δ = δ) : M • δ = 0 := by
  have h1 : ∀ k : ℕ, ∀ g ∈ N, g 0 = 0 → g (k • δ) = k • δ := by
    intro k
    induction k with
    | zero => intro g _ h0; simpa using h0
    | succ k ih =>
      intro g hg h0
      have h3 := ih g hg h0
      have h4 := hδ _ (hN g hg (k • δ)) (by
        change g (0 + k • δ) + -(k • δ) = 0
        rw [zero_add, h3, add_neg_cancel])
      simp only [Equiv.Perm.mul_apply, Equiv.coe_addRight, ← sub_eq_add_neg] at h4
      rw [sub_eq_iff_eq_add] at h4
      rw [succ_nsmul', h4]
  by_contra hne
  have h0 : π (M • δ) = 0 := by rw [map_nsmul]; simp
  obtain ⟨p', hp', hp0, hpne⟩ := h2 (M • δ)
  obtain ⟨g, hg, hg0, hgp⟩ := htr _ _ h0 hp' hne hp0
  exact hpne (hgp ▸ (h1 M g hg hg0))

/-! ### Pieces of different sizes -/

section Different

variable {A : Finset (ZMod n)} {G : Subgroup (Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n))}

theorem perm_two_eq_of_zero : ∀ α : Equiv.Perm (ZMod 2), α 0 = 0 → ∀ r, α r = r := by decide

theorem perm_three_sq_eq_of_zero : ∀ α : Equiv.Perm (ZMod 3), α 0 = 0 → ∀ r, α (α r) = r := by
  decide

/-- On two classes, a permutation that keeps a function that is not constant is the identity. -/
theorem perm_two_eq {C : Type*} (β : Equiv.Perm (ZMod 2)) {f : ZMod 2 → C}
    (hf : ∀ r, f (β r) = f r) (hne : ¬ ∀ r, f r = f 0) (r : ZMod 2) : β r = r := by
  have key : ∀ β : Equiv.Perm (ZMod 2), (∀ r, β r = r) ∨ β 0 = 1 := by decide
  refine (key β).resolve_right (fun h => hne fun r => ?_) r
  have h1 := hf 0
  rw [h] at h1
  fin_cases r
  · rfl
  · exact h1

/-- On three classes, the square of a permutation that keeps a function that is not constant is the
identity. -/
theorem perm_three_sq_eq {C : Type*} (β : Equiv.Perm (ZMod 3)) {f : ZMod 3 → C}
    (hf : ∀ r, f (β r) = f r) (hne : ¬ ∀ r, f r = f 0) (r : ZMod 3) : β (β r) = r := by
  have key : ∀ β : Equiv.Perm (ZMod 3), (∀ r, β (β r) = r) ∨ (β 0 = 1 ∧ β 1 = 2) ∨
      (β 0 = 2 ∧ β 2 = 1) := by decide
  refine (key β).resolve_right (fun h => hne fun r => ?_) r
  have h0 := hf 0
  have h1 := hf 1
  have h2 := hf 2
  rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [h3] at h0; rw [h4] at h1
    fin_cases r
    exacts [rfl, h0, h1.trans h0]
  · rw [h3] at h0; rw [h4] at h2
    fin_cases r
    exacts [rfl, h2.trans h0, h0]

/-- The elements of `G` that keep each class of notes and each class of lines. -/
def classKernel (π : ZMod n →+* ZMod M)
    (G : Subgroup (Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n))) :
    Subgroup (Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n)) where
  carrier := {g | g ∈ G ∧ (∀ x, π (g.1 x) = π x) ∧ ∀ z, π (g.2 z) = π z}
  one_mem' := ⟨one_mem _, fun _ => rfl, fun _ => rfl⟩
  mul_mem' := fun {g h} hg hh => ⟨mul_mem hg.1 hh.1, fun x => (hg.2.1 _).trans (hh.2.1 x),
    fun x => (hg.2.2 _).trans (hh.2.2 x)⟩
  inv_mem' := fun {g} hg => ⟨inv_mem hg.1, fun x => by simpa using (hg.2.1 (g.1⁻¹ x)).symm,
    fun x => by simpa using (hg.2.2 (g.2⁻¹ x)).symm⟩

omit [NeZero n] in
theorem mem_classKernel {g : Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n)} :
    g ∈ classKernel π G ↔ g ∈ G ∧ (∀ x, π (g.1 x) = π x) ∧ ∀ z, π (g.2 z) = π z := Iff.rfl

/-- **From the kernel on the classes to a typed chord.** Suppose that the elements of `G` that keep
each class of notes and of lines, and fix 0, carry each other note of the class of 0 to each other
one. If there are only trivial difference sets on `j` notes, the chord is typed. -/
theorem isTyped_of_classKernel [NeZero j] (hn : n = M * j) (hMj : M.Coprime j) [NeZero M]
    (hj : 3 ≤ j) (hD : ZMod.OnlyTrivialDifferenceSets j) (hG : G ≤ webGroup (A : Set (ZMod n)))
    (hT : ∀ t : ZMod n, (Equiv.addRight t, Equiv.addRight t) ∈ G)
    (h2 : ∀ p p', π p = 0 → π p' = 0 → p ≠ 0 → p' ≠ 0 →
      ∃ g ∈ classKernel π G, g.1 0 = 0 ∧ g.1 p = p') : IsTyped π A := by
  classical
  have hc : 2 < #(cls0 π) := by
    have := card_class (π := π) hn 0
    rw [cls0, this]; omega
  refine isTyped_of_marked hn hMj (fun r => ?_) fun v v' hv hv' => ?_
  · refine piece_full_or_empty_or_marked hn
      (card_piece_le_or_le hn hMj hD fun p p' h h' hp hp' => ?_)
    obtain ⟨g, hg, h0, h1⟩ := h2 p p' h h' hp hp'
    exact ⟨g, fun y z => hG hg.1 y z, fun z => by rw [hg.2.2], h0, h1⟩
  · refine nsmul_eq_zero_of_fixed (π := π) (N := {a | ∃ g ∈ classKernel π G, g.1 = a}) ?_ ?_ ?_ ?_
    · rintro _ ⟨g, hg, rfl⟩ t
      refine ⟨(Equiv.addRight (-t), Equiv.addRight (-t)) * g * (Equiv.addRight t, Equiv.addRight t),
        ⟨mul_mem (mul_mem (hT _) hg.1) (hT _), fun x => ?_, fun x => ?_⟩, rfl⟩
      · change π (g.1 (x + t) + -t) = π x
        rw [map_add, hg.2.1, ← map_add, add_neg_cancel_right]
      · change π (g.2 (x + t) + -t) = π x
        rw [map_add, hg.2.2, ← map_add, add_neg_cancel_right]
    · intro p p' h h' hp hp'
      obtain ⟨g, hg, h0, h1⟩ := h2 p p' h h' hp hp'
      exact ⟨g.1, ⟨g, hg, rfl⟩, h0, h1⟩
    · intro p
      by_contra! hcon
      have h3 : cls0 π ⊆ {0, p} := fun x hx => by
        rw [mem_insert, mem_singleton]
        by_cases h0 : x = 0
        · exact .inl h0
        · exact .inr (hcon x (mem_cls0.1 hx) h0)
      exact absurd ((card_le_card h3).trans card_le_two) (by omega)
    · rintro _ ⟨g, hg, rfl⟩ h0
      have hw : ∀ y z, z - y ∈ A ↔ g.2 z - g.1 y ∈ A := hG hg.1
      have hk : ∀ x y, π x = π y ↔ π (g.1 x) = π (g.1 y) := fun x y => by rw [hg.2.1, hg.2.1]
      have h3 : g.2 v = v := by
        have h4 : Marked π A (g.2 v - g.1 0) := marked_sub_of hw hk (by simpa using hv)
        rw [h0, sub_zero] at h4
        exact h4.eq hc hv (hg.2.2 v)
      have h4 : Marked π A (g.2 v - g.1 (v - v')) := marked_sub_of hw hk (by
        rwa [sub_sub_cancel])
      have h5 := h4.eq hc hv' (by rw [map_sub, hg.2.2, hg.2.1, map_sub, sub_sub_cancel])
      rw [h3] at h5
      linear_combination -h5

/-- If `j - 1` is odd, and the squares of the elements of `G` that fix 0 are in `K`, then `K` also
carries each other note of the class of 0 to each other one. -/
theorem exists_mem_of_sq [NeZero M] (hn : n = M * j) (hodd : Odd (j - 1))
    {G K : Subgroup (Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n))}
    (hcls : ∀ g ∈ G, ∀ x y, π x = π y ↔ π (g.1 x) = π (g.1 y))
    (h2 : ∀ p p', π p = 0 → π p' = 0 → p ≠ 0 → p' ≠ 0 → ∃ g ∈ G, g.1 0 = 0 ∧ g.1 p = p')
    (hK : ∀ g ∈ G, g.1 0 = 0 → g * g ∈ K) {p p' : ZMod n} (h : π p = 0) (h' : π p' = 0)
    (hp : p ≠ 0) (hp' : p' ≠ 0) : ∃ g ∈ K, g.1 0 = 0 ∧ g.1 p = p' := by
  classical
  let _ : MulAction (Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n)) (ZMod n) :=
    MulAction.compHom _ (MonoidHom.fst _ _)
  have hsmul : ∀ (g : Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n)) (x : ZMod n),
    g • x = g.1 x := fun _ _ => rfl
  let S0 : Subgroup (Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n)) :=
    MulAction.stabilizer _ (0 : ZMod n)
  have hS0 : ∀ g, g ∈ S0 ↔ g.1 0 = 0 := fun g => Iff.rfl
  obtain ⟨g, hg, h1⟩ := exists_mem_of_sq_mem (H := G ⊓ S0) (N := K ⊓ S0)
    (S := (cls0 π).erase 0) (fun g hg => ⟨hK g hg.1 ((hS0 g).1 hg.2), mul_mem hg.2 hg.2⟩)
    (by
      rw [card_erase_of_mem (mem_cls0.2 (map_zero π)), cls0, card_class hn]
      exact hodd)
    (fun g hg x hx => by
      have h0 := (hS0 g).1 hg.2
      rw [mem_erase, mem_cls0] at hx ⊢
      rw [hsmul]
      refine ⟨fun h => hx.1 (g.1.injective (h.trans h0.symm)), ?_⟩
      rw [(hcls g hg.1 x 0).1 (by rw [hx.2, map_zero]), h0, map_zero])
    (fun x hx y hy => by
      rw [mem_erase, mem_cls0] at hx hy
      obtain ⟨g, hg, h0, h1⟩ := h2 x y hx.2 hy.2 hx.1 hy.1
      exact ⟨g, ⟨hg, h0⟩, h1⟩)
    p (by rw [mem_erase, mem_cls0]; exact ⟨hp, h⟩) p'
    (by rw [mem_erase, mem_cls0]; exact ⟨hp', h'⟩)
  exact ⟨g, hg.1, hg.2, h1⟩

/-- **Two or three classes, with pieces of different sizes.** For three classes, `j - 1` is odd: the
squares of the elements that fix 0 keep each class. -/
theorem isTyped_of_pieceCard_ne [NeZero j] (hM : M = 2 ∨ M = 3 ∧ Odd (j - 1)) (hn : n = M * j)
    (hMj : M.Coprime j) (hj : 3 ≤ j)
    (hD : ZMod.OnlyTrivialDifferenceSets j) (hG : G ≤ webGroup (A : Set (ZMod n)))
    (hT : ∀ t : ZMod n, (Equiv.addRight t, Equiv.addRight t) ∈ G)
    (hcls : ∀ g ∈ G, ∀ x y, π x = π y ↔ π (g.1 x) = π (g.1 y))
    (h2 : ∀ p p', π p = 0 → π p' = 0 → p ≠ 0 → p' ≠ 0 → ∃ g ∈ G, g.1 0 = 0 ∧ g.1 p = p')
    (hne : ¬ ∀ r, pieceCard π A r = pieceCard π A 0) : IsTyped π A := by
  classical
  have hMp : M.Prime := by rcases hM with rfl | ⟨rfl, -⟩ <;> norm_num
  have : Fact M.Prime := ⟨hMp⟩
  have hsurj : Function.Surjective π := ZMod.ringHom_surjective π
  have hper : ∀ p, (∀ r, pieceCard π A (r + p) = pieceCard π A r) → p = 0 := fun p hp => by
    by_contra hp0
    refine hne fun r => ?_
    have h1 : ∀ k : ℕ, pieceCard π A (k * p) = pieceCard π A 0 := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, hp, ih]
    have := h1 (r * p⁻¹).val
    rwa [ZMod.natCast_zmod_val, inv_mul_cancel_right₀ hp0] at this
  -- the permutations of the classes
  have hperm : ∀ g ∈ G, g.1 0 = 0 → ∃ α β : Equiv.Perm (ZMod M), (∀ x, α (π x) = π (g.1 x)) ∧
      (∀ z, β (π z) = π (g.2 z)) ∧ α 0 = 0 ∧ ∀ r, pieceCard π A (β r) = pieceCard π A r := by
    intro g hg h0
    have hcard := pieceCard_eq_of_webIso (π := π) (hG hg) (hcls g hg)
    obtain ⟨α, hα⟩ := exists_classPerm (π := π) g.1 fun x y h => (hcls g hg x y).1 h
    obtain ⟨β, hβ⟩ := exists_linePerm (π := π) hper hcard
    refine ⟨α, β, hα, hβ, by rw [← map_zero π, hα, h0], fun r => ?_⟩
    obtain ⟨z, rfl⟩ := hsurj r
    have := hcard 0 z
    rwa [h0, map_zero, sub_zero, sub_zero, ← hβ] at this
  refine isTyped_of_classKernel hn hMj hj hD hG hT fun p p' h h' hp hp' => ?_
  rcases hM with rfl | ⟨rfl, hodd⟩
  · obtain ⟨g, hg, h0, h1⟩ := h2 p p' h h' hp hp'
    obtain ⟨α, β, hα, hβ, hα0, hβf⟩ := hperm g hg h0
    refine ⟨g, ⟨hg, fun x => ?_, fun z => ?_⟩, h0, h1⟩
    · rw [← hα, perm_two_eq_of_zero α hα0]
    · rw [← hβ, perm_two_eq β hβf hne]
  · refine exists_mem_of_sq hn hodd hcls h2 (fun g hg h0 => ?_) h h' hp hp'
    obtain ⟨α, β, hα, hβ, hα0, hβf⟩ := hperm g hg h0
    refine ⟨mul_mem hg hg, fun x => ?_, fun z => ?_⟩
    · change π (g.1 (g.1 x)) = π x
      rw [← hα, ← hα, perm_three_sq_eq_of_zero α hα0]
    · change π (g.2 (g.2 z)) = π z
      rw [← hβ, ← hβ, perm_three_sq_eq β hβf hne]

end Different

end OrbitCover.Squarefree
