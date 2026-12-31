module

public import Mathlib.GroupTheory.Perm.List
public import MusicConjectures.Paths.BackbiteTileRows

/-!
# The tiles of a settled closed row that do not hang together

Read a settled closed row in one direction: `σ v` is the note after `v` (`IsRow.exists_next`). If
two tiles are not joined by a chain of tiles that alternate, there is a stretch of the row that holds
both edges of each tile it touches (`IsRow.exists_gap`): a gap between two neighbouring edges of the
tiles joined to the first one. So these tiles have at most two notes in common with the others.

This is the first half of step 3 of "All closed rows are linked, for two odd steps" in
`notes/problems/arxiv-2610.05068.md`.
-/

@[expose] public section

namespace Backbite.Tiles

open List SimpleGraph

variable {V T : Type*} {C : T → Bool → Bool → V}

theorem formPerm_of_ends [DecidableEq V] {l : List V} (h : l.Nodup) {a b : V}
    (ha : l.head? = some a) (hb : l.getLast? = some b) : l.formPerm b = a := by
  obtain ⟨l, rfl⟩ := head?_eq_some_iff.mp ha
  rw [getLast?_eq_getLast_of_ne_nil (cons_ne_nil _ _)] at hb
  rw [← Option.some.inj hb]
  exact formPerm_apply_getLast a l

/-- **The next note** of a settled closed row, read in one direction. The two edges of a tile are
passed the same way exactly when the tile is free. -/
theorem IsRow.exists_next [DecidableEq T] (hB : IsBoard C) {l : List V} (hl : IsRow C l) :
    ∃ σ : Equiv.Perm V, (∀ v, (edges C).Adj v (σ v)) ∧ (∀ v, σ (σ v) ≠ v) ∧
      (∀ v w, ∃ k : ℕ, (σ ^ k) v = w) ∧ ∀ S, Sides C S → ∀ t, ∃ m m',
        σ (C t (!m) false) = C t m false ∧ σ (C t m' true) = C t (!m') true ∧
          (alt C S t t = 1 ↔ m' = !m) := by
  classical
  have hD := hl.isLoop hB
  have h3 := hD.three_le hl.1
  have hn := hl.1.1
  refine ⟨l.formPerm, fun v => ?_, fun v => ?_, fun v w => ?_, fun S hS t => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := getElem_of_mem (hl.1.2.1 v)
    by_cases h : i + 1 < l.length
    · rw [formPerm_apply_lt_getElem l hn i h]
      exact isChain_iff_getElem.mp hl.1.2.2 i h
    · obtain ⟨a, b, ha, hb, hab⟩ := hl.2
      have e : l[i] = b := by
        rw [getLast?_eq_getElem?, show l.length - 1 = i by omega, getElem?_eq_getElem hi] at hb
        exact Option.some.inj hb
      rw [e, formPerm_of_ends hn ha hb]
      exact hab.symm
  · obtain ⟨i, hi, rfl⟩ := getElem_of_mem (hl.1.2.1 v)
    rw [formPerm_apply_getElem l hn i hi, formPerm_apply_getElem l hn _ _, Ne,
      hn.getElem_inj_iff]
    by_cases h : i + 1 < l.length
    · rw [Nat.mod_eq_of_lt h]
      by_cases h' : i + 1 + 1 < l.length
      · rw [Nat.mod_eq_of_lt h']; omega
      · rw [show i + 1 + 1 = l.length by omega, Nat.mod_self]; omega
    · rw [show i + 1 = l.length by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; omega
  · obtain ⟨i, hi, rfl⟩ := getElem_of_mem (hl.1.2.1 v)
    obtain ⟨j, hj, rfl⟩ := getElem_of_mem (hl.1.2.1 w)
    refine ⟨l.length - i + j, ?_⟩
    rw [formPerm_pow_apply_getElem l hn _ i hi]
    congr 1
    rw [show i + (l.length - i + j) = j + l.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj]
  · obtain ⟨X, Y, m, m', h1, h2, h4, h5, h6, h7⟩ := hl.exists_cut hB t
    have hX : X ≠ [] := by rintro rfl; simp at h4
    have hY : Y ≠ [] := by rintro rfl; simp at h5
    refine ⟨m, m', ?_, ?_, alt_cut hB hD hS h1 h4 h5 h6 h7⟩
    · rw [formPerm_eq_of_isRotated hn h2]
      exact formPerm_of_ends h1.1 (by rwa [head?_append_of_ne_nil _ hX])
        (by rwa [getLast?_append_of_ne_nil _ hY])
    · have h8 : l ~r Y ++ X := h2.trans isRotated_append
      rw [formPerm_eq_of_isRotated hn h8]
      exact formPerm_of_ends (h8.nodup_iff.mp hn) (by rwa [head?_append_of_ne_nil _ hY])
        (by rwa [getLast?_append_of_ne_nil _ hX])

/-- If the tile `w` alternates with none of the tiles `t`, `u`, and these two alternate, they lie on
the same side of `w`. -/
theorem Sides.same_side [DecidableEq T] {S : T → V → ZMod 2} (h : Sides C S) {t u w : T}
    (ht : t ≠ w) (hu : u ≠ w) (hwt : alt C S w t = 0) (hwu : alt C S w u = 0)
    (htw : alt C S t w = 0) (htu : alt C S t u = 1) (m k m' k' : Bool) :
    S w (C t m k) = S w (C u m' k') := by
  -- the four corners of a tile that does not alternate are on one side
  have four : ∀ {x y : T}, y ≠ x → alt C S x y = 0 → ∀ m k, S x (C y m k) = S x (C y false false) :=
    fun {x y} hxy h0 m k => by
      have h1 := h.eq_of_ne hxy false
      have h2 := h.eq_of_ne hxy true
      have h3 := eq_of_add h0
      cases m <;> cases k <;> simp_all
  rw [four ht hwt, four hu hwu m' k']
  by_contra hne
  have hone : S w (C u false false) + S w (C t false false) = 1 :=
    (zero_or_one _).resolve_left fun h0 => hne (eq_of_add h0).symm
  have key := h.one (fun v => (S w v + S w (C t false false)) *
    (S t v + S t (C w false false))) fun x k => by
      by_cases hx : x = w
      · subst hx
        have hxt : x ≠ t := fun e => ht e.symm
        simp only [four hxt htw _ k, add_self, mul_zero]
      · by_cases hx' : x = t
        · subst hx'
          simp only [four ht hwt _ k, add_self, zero_mul]
        · simp only [h.eq_of_ne hx k, h.eq_of_ne hx' k]
  have z : ∀ v, (S w v + S w (C t false false)) * (S t v + S t (C w false false)) = 0 := fun v => by
    have := key v (C w false false)
    rwa [add_self, mul_zero] at this
  have z1 := z (C u false false)
  have z2 := z (C u false true)
  rw [four hu hwu false true] at z2
  rw [hone, one_mul] at z1 z2
  unfold alt at htu
  rw [eq_of_add z1, eq_of_add z2, add_self] at htu
  exact zero_ne_one htu

/-- **A gap.** If two tiles are not joined by a chain of tiles that alternate, there is a set `Q` of
tiles, not empty and not all, that has at most two notes in common with the other tiles. -/
theorem IsRow.exists_gap [Fintype T] [Fintype V] [DecidableEq T] (hB : IsBoard C) {l : List V}
    (hl : IsRow C l) {S : T → V → ZMod 2} (hS : Sides C S) {r s : T}
    (hrs : ¬Relation.ReflTransGen (fun x y => alt C S x y = 1) r s) :
    ∃ Q : T → Prop, (∃ t, Q t) ∧ (∃ t, ¬Q t) ∧ ∃ g h, ∀ t t' m k m' k',
      C t m k = C t' m' k' → Q t → ¬Q t' → C t m k = g ∨ C t m k = h := by
  classical
  have hD := hl.isLoop hB
  have comm := hS.alt_comm hB.paired
  obtain ⟨σ, s1, s2, s3, -⟩ := hl.exists_next hB
  -- `R`: the tiles joined to `r`
  let R : T → Prop := Relation.ReflTransGen (fun x y => alt C S x y = 1) r
  have hR : ∀ t, R t → ∀ w, ¬R w → alt C S t w = 0 := fun t ht w hw =>
    (zero_or_one _).resolve_right fun h => hw (ht.tail h)
  -- all its notes are on one side of another tile
  have side : ∀ w, ¬R w → ∀ t, R t → ∀ m k, S w (C t m k) = S w (C r false false) := by
    intro w hw t ht
    have hrw : r ≠ w := fun e => hw (e ▸ .refl)
    induction ht with
    | refl =>
      intro m k
      have h1 := hS.eq_of_ne hrw false
      have h2 := hS.eq_of_ne hrw true
      have h3 := eq_of_add ((comm w r).trans (hR r .refl w hw))
      cases m <;> cases k <;> simp_all
    | @tail t u ht h ih =>
      intro m k
      have hu : R u := ht.tail h
      rw [← ih false false]
      exact (hS.same_side (by rintro rfl; exact hw ht) (by rintro rfl; exact hw hu)
        ((comm _ _).trans (hR t ht w hw)) ((comm _ _).trans (hR u hu w hw)) (hR t ht w hw) h
        _ _ _ _).symm
  -- the tile of the edge after `v`
  have ht : ∀ v, ∃ t m k, v = C t m k ∧ σ v = C t (!m) k := fun v => (s1 v).2
  choose τ mm kk τ1 τ2 using ht
  have uniq : ∀ v t m k, v = C t m k → σ v = C t (!m) k → t = τ v := fun v t m k h h' =>
    hB.once (h.symm.trans (τ1 v)) (h'.symm.trans (τ2 v))
  have pass_inj : ∀ v v', τ v = τ v' → kk v = kk v' → v = v' := fun v v' h h' => by
    have e1 := τ1 v; have e2 := τ2 v; have e3 := τ1 v'; have e4 := τ2 v'
    rw [← h, ← h'] at e3 e4
    by_cases hm : mm v = mm v'
    · rw [e1, e3, hm]
    · have hm' : mm v' = !mm v := Bool.eq_not_of_ne fun h => hm h.symm
      rw [hm'] at e3 e4
      exact (s2 v (by rw [e2, ← e3, e4, Bool.not_not, ← e1])).elim
  -- each edge of a tile is passed
  have pass : ∀ t k, ∃ v m, v = C t m k ∧ σ v = C t (!m) k := fun t k => by
    have h1 := s1 (C t false k)
    have h2 := s1 (σ.symm (C t false k))
    rw [Equiv.apply_symm_apply] at h2
    rcases hD.eq_or_eq h1 h2.symm (fun e => s2 (σ.symm (C t false k)) (by
      rw [Equiv.apply_symm_apply, e])) (hB.adj t false k) with h | h
    · exact ⟨_, false, rfl, h.symm⟩
    · exact ⟨C t true k, true, rfl, by
        rw [show C t true k = σ.symm (C t false k) from h, Equiv.apply_symm_apply]; rfl⟩
  -- the first note of a gap
  obtain ⟨g, g1, g2⟩ : ∃ g, R (τ (σ.symm g)) ∧ ¬R (τ g) := by
    by_contra! hc
    obtain ⟨v, m, h1, h2⟩ := pass r false
    obtain ⟨w, m', h3, h4⟩ := pass s false
    obtain ⟨k, hk⟩ := s3 v w
    have : ∀ k : ℕ, R (τ ((σ ^ k) v)) := by
      intro k
      induction k with
      | zero => rw [pow_zero, Equiv.Perm.one_apply, ← uniq v r m false h1 h2]
      | succ k ih => exact hc _ (by
          rwa [pow_succ', Equiv.Perm.mul_apply, Equiv.symm_apply_apply])
    refine hrs ?_
    have h5 := this k
    rwa [hk, ← uniq w s m' false h3 h4] at h5
  -- the gap ends
  have hend : ∃ j : ℕ, R (τ ((σ ^ j) g)) := by
    obtain ⟨k, hk⟩ := s3 g (σ.symm g)
    exact ⟨k, by rwa [hk]⟩
  let j := Nat.find hend
  have j1 : R (τ ((σ ^ j) g)) := Nat.find_spec hend
  have j2 : ∀ i < j, ¬R (τ ((σ ^ i) g)) := fun i hi => Nat.find_min hend hi
  have j0 : 0 < j := Nat.pos_of_ne_zero fun h => g2 (by simpa [h] using j1)
  have next : ∀ i, σ ((σ ^ i) g) = (σ ^ (i + 1)) g := fun i => by
    rw [pow_succ', Equiv.Perm.mul_apply]
  have inj : ∀ i i', i < i' → i' < j → (σ ^ i) g ≠ (σ ^ i') g := by
    intro i i' h h' e
    refine j2 (j - (i' - i)) (by omega) ?_
    rw [show j - (i' - i) = (j - i') + i by omega, pow_add, Equiv.Perm.mul_apply, e,
      ← Equiv.Perm.mul_apply, ← pow_add, show j - i' + i' = j by omega]
    exact j1
  let Q : T → Prop := fun t => ∃ i < j, τ ((σ ^ i) g) = t
  -- `S w` at the two ends of the gap
  have ends : ∀ w, ¬R w → S w g = S w ((σ ^ j) g) := fun w hw => by
    rw [show g = C (τ (σ.symm g)) (!mm (σ.symm g)) (kk (σ.symm g)) by
      rw [← τ2, Equiv.apply_symm_apply], side w hw _ g1]
    rw [← show g = C (τ (σ.symm g)) (!mm (σ.symm g)) (kk (σ.symm g)) by
      rw [← τ2, Equiv.apply_symm_apply], τ1 ((σ ^ j) g), side w hw _ j1]
  -- both edges of a tile of `Q` are in the gap
  have both : ∀ w, Q w → ∀ v, τ v = w → ∃ i < j, (σ ^ i) g = v := by
    rintro w ⟨i, hi, rfl⟩ v hv
    by_contra hc
    push Not at hc
    have step : ∀ i' < j, i' ≠ i → S (τ ((σ ^ i) g)) ((σ ^ i') g) =
        S (τ ((σ ^ i) g)) ((σ ^ (i' + 1)) g) := by
      intro i' hi' hne
      have hτ : τ ((σ ^ i') g) ≠ τ ((σ ^ i) g) := by
        intro e
        -- a tile is passed twice only
        have k1 : kk ((σ ^ i) g) ≠ kk v := fun h => hc i hi (pass_inj _ _ hv.symm h)
        have k2 : kk ((σ ^ i') g) ≠ kk v := fun h => hc i' hi' (pass_inj _ _ (e.trans hv.symm) h)
        have k3 : kk ((σ ^ i') g) ≠ kk ((σ ^ i) g) := fun h => by
          have h1 := pass_inj _ _ e h
          rcases lt_or_gt_of_ne hne with h2 | h2
          · exact inj i' i h2 hi h1
          · exact inj i i' h2 hi' h1.symm
        revert k1 k2 k3
        cases kk v <;> cases kk ((σ ^ i) g) <;> cases kk ((σ ^ i') g) <;> simp
      have h1 := hS.side (τ ((σ ^ i) g)) (τ ((σ ^ i') g)) (kk ((σ ^ i') g))
      rw [ite_eq_right hτ] at h1
      have h2 := τ1 ((σ ^ i') g)
      have h3 := τ2 ((σ ^ i') g)
      rw [next] at h3
      rw [h3]
      conv_lhs => rw [h2]
      cases hm : mm ((σ ^ i') g)
      · exact eq_of_add h1
      · exact (eq_of_add h1).symm
    have low : ∀ i' ≤ i, S (τ ((σ ^ i) g)) g = S (τ ((σ ^ i) g)) ((σ ^ i') g) := by
      intro i'
      induction i' with
      | zero => exact fun _ => rfl
      | succ i' ih => exact fun h => (ih (by omega)).trans (step i' (by omega) (by omega))
    have high : ∀ d, i + 1 + d ≤ j → S (τ ((σ ^ i) g)) ((σ ^ (i + 1)) g) =
        S (τ ((σ ^ i) g)) ((σ ^ (i + 1 + d)) g) := by
      intro d
      induction d with
      | zero => exact fun _ => rfl
      | succ d ih => exact fun h => (ih (by omega)).trans (step _ (by omega) (by omega))
    have h1 := low i le_rfl
    have h2 := high (j - (i + 1)) (by omega)
    rw [show i + 1 + (j - (i + 1)) = j by omega, ← ends _ (j2 i hi), h1] at h2
    have h3 := hS.side (τ ((σ ^ i) g)) (τ ((σ ^ i) g)) (kk ((σ ^ i) g))
    rw [ite_eq_left rfl] at h3
    have h4 := τ2 ((σ ^ i) g)
    rw [next] at h4
    have h5 : S (τ ((σ ^ i) g)) (C (τ ((σ ^ i) g)) (mm ((σ ^ i) g)) (kk ((σ ^ i) g))) =
        S (τ ((σ ^ i) g)) (C (τ ((σ ^ i) g)) (!mm ((σ ^ i) g)) (kk ((σ ^ i) g))) := by
      rw [← τ1, ← h4, h2]
    have h6 : S (τ ((σ ^ i) g)) (C (τ ((σ ^ i) g)) false (kk ((σ ^ i) g))) =
        S (τ ((σ ^ i) g)) (C (τ ((σ ^ i) g)) true (kk ((σ ^ i) g))) := by
      cases hm : mm ((σ ^ i) g) <;> rw [hm] at h5
      · exact h5
      · exact h5.symm
    rw [h6, add_self] at h3
    exact zero_ne_one h3
  -- the two tiles of a note
  have two : ∀ v t m k, v = C t m k → t = τ v ∨ t = τ (σ.symm v) := by
    intro v t m k h
    have e2 := τ2 (σ.symm v)
    rw [Equiv.apply_symm_apply] at e2
    have hne : τ v ≠ τ (σ.symm v) := fun e => by
      have e1 := τ1 v
      rw [e] at e1
      obtain ⟨h1, h2⟩ := hB.inj (e1.symm.trans e2)
      have e3 := τ2 v
      rw [e, h1, h2, Bool.not_not, ← τ1] at e3
      exact s2 (σ.symm v) (by rw [Equiv.apply_symm_apply, e3])
    obtain ⟨u, u', _, _, _, _, -, -, -, hu⟩ := hB.two v
    have a1 := hu _ _ _ h.symm
    have a2 := hu _ _ _ (τ1 v).symm
    have a3 := hu _ _ _ e2.symm
    rcases a1 with ⟨a1, -⟩ | ⟨a1, -⟩ <;> rcases a2 with ⟨a2, -⟩ | ⟨a2, -⟩ <;>
      rcases a3 with ⟨a3, -⟩ | ⟨a3, -⟩ <;>
      first
        | exact Or.inl (a1.trans a2.symm)
        | exact Or.inr (a1.trans a3.symm)
        | exact (hne (a2.trans a3.symm)).elim
  refine ⟨Q, ⟨_, 0, j0, rfl⟩, ⟨r, fun ⟨i, hi, h⟩ => j2 i hi (h ▸ .refl)⟩, g, (σ ^ j) g, ?_⟩
  intro t t' m k m' k' he hQ hQ'
  obtain ⟨v, m₁, h1, h2⟩ := pass t k
  obtain ⟨i, hi, rfl⟩ := both t hQ v (uniq v t m₁ k h1 h2).symm
  rw [next] at h2
  by_cases hm : m = m₁
  · rw [hm, ← h1] at he ⊢
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact Or.inl rfl
    · refine (hQ' ?_).elim
      rcases two _ _ _ _ he with h | h
      · exact ⟨i, hi, h.symm⟩
      · refine ⟨i - 1, by omega, ?_⟩
        rw [h]
        congr 1
        rw [Equiv.eq_symm_apply, next, Nat.sub_add_cancel h0]
  · obtain rfl : m = !m₁ := Bool.eq_not_of_ne hm
    rw [← h2] at he ⊢
    by_cases h0 : i + 1 = j
    · exact Or.inr (by rw [h0])
    · refine (hQ' ?_).elim
      rcases two _ _ _ _ he with h | h
      · exact ⟨i + 1, by omega, h.symm⟩
      · refine ⟨i, hi, ?_⟩
        rw [h]
        congr 1
        rw [Equiv.eq_symm_apply, next]

end Backbite.Tiles
