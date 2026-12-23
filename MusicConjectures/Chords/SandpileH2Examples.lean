module

public import MusicConjectures.Chords.SandpileH2

/-!
# Conjecture H₂ on two small groups: a check of the statement

`sandpile_h2` and `sandpile_h2_of_level` at two groups, against
`python scripts/sandpile.py --abelian` (exact 3-adic Smith normal forms of the graphs):

* `Z/3 × Z/3` with `g = (1, 0)`, `h = (0, 1)`: the script gives triads `(3, 2, 2, 1, 1)` and
  notes `(3, 2, 1, 1, 1)`. Here `n = 2`, and a tail with parts at least 1 and below `n − 1 = 1`
  is empty, so the theorem gives exactly these types (`h2_three_three`).
* `Z/9 × Z/3` with `g = (2, 1)`, `h = (1, 0)`, a non-standard pair: the script gives triads
  `(4, 3, 3, 2, 2)` and notes `(4, 3, 2, 2, 2)`, each followed by six 1's. The lattice of this
  pair is `π³O` itself (`ker_pairHom_nine_three`), so `m = n = 3` and the tail is
  `torusTail 3`, six 1's (`h2_nine_three`).

Ours.
-/

@[expose] public section

open AddCommGroup

namespace Sandpile

open CurveRing

theorem closure_pair_eq_top_of_forall {P : Type*} [AddCommGroup P] {g h : P}
    (H : ∀ x : P, ∃ a c : ℕ, x = a • g + c • h) : AddSubgroup.closure {g, h} = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨a, c, rfl⟩ := H x
  exact AddSubgroup.add_mem _
    (AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp)) a)
    (AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp)) c)

theorem not_isAddCyclic_of_nsmul {P : Type*} [AddCommGroup P] [Finite P] {e : ℕ}
    (he : ∀ x : P, e • x = 0) (hlt : e < Nat.card P) (he0 : 0 < e) : ¬ IsAddCyclic P := by
  intro hc
  have h1 := IsAddCyclic.exponent_eq_card (α := P)
  have h2 : AddMonoid.exponent P ∣ e := AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero he
  have := Nat.le_of_dvd he0 h2
  omega

/-- **`Z/3 × Z/3`**: triads `(3, 2, 2, 1, 1)`, notes `(3, 2, 1, 1, 1)`, and the notes' group
embeds in the triads' with index 3. -/
theorem h2_three_three :
    (∀ j, Nat.card (AddSubgroup.torsionBy (Matrix.intCriticalGroup
        (lapTriad (3 : ℤ) (biadj ![0, ((1 : ZMod 3), (0 : ZMod 3)), (0, 1)]))) ((3 ^ j : ℕ) : ℤ)) =
      typeCount 3 {3, 2, 2, 1, 1} j) ∧
    (∀ j, Nat.card (AddSubgroup.torsionBy (Matrix.intCriticalGroup
        (lapNote ![0, ((1 : ZMod 3), (0 : ZMod 3)), (0, 1)])) ((3 ^ j : ℕ) : ℤ)) =
      typeCount 3 {3, 2, 1, 1, 1} j) := by
  have hP : Nat.card (ZMod 3 × ZMod 3) = 3 ^ 2 := by simp
  have hcyc : ¬ IsAddCyclic (ZMod 3 × ZMod 3) :=
    not_isAddCyclic_of_nsmul (e := 3) (by decide) (by simp) (by norm_num)
  have hgh : AddSubgroup.closure {((1 : ZMod 3), (0 : ZMod 3)), (0, 1)} = ⊤ :=
    closure_pair_eq_top_of_forall fun x => ⟨x.1.val, x.2.val, by
      ext <;> simp⟩
  obtain ⟨t, ht, hG, hH, -⟩ := sandpile_h2 hP hcyc hgh
  have ht0 : t = 0 := Multiset.eq_zero_of_forall_notMem fun x hx => by
    have := ht x hx; omega
  subst ht0
  exact ⟨fun j => by rw [hG j]; rfl, fun j => by rw [hH j]; rfl⟩

/-- The lattice of `g = (2, 1)`, `h = (1, 0)` in `Z/9 × Z/3` is `π³O`. -/
theorem ker_pairHom_nine_three :
    (pairHom ((2 : ZMod 9), (1 : ZMod 3)) (1, 0)).ker ≤ level 3 ∧
      ∃ x ∈ (pairHom ((2 : ZMod 9), (1 : ZMod 3)) (1, 0)).ker, x ∉ level (3 + 1) := by
  constructor
  · intro x hx
    rw [AddMonoidHom.mem_ker, pairHom_apply] at hx
    have h1 : ((2 * x.1 + x.2 : ℤ) : ZMod 9) = 0 := by
      have := congrArg Prod.fst hx; simp at this; push_cast; linear_combination this
    have h2 : ((x.1 : ℤ) : ZMod 3) = 0 := by
      have := congrArg Prod.snd hx; simpa using this
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).1 h1
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h2
    refine mem_level_iff.2 ⟨(a - 2 * c, c), ?_⟩
    show mulPi (mulPi (mulPi _)) = x
    push_cast at ha hc
    ext <;> simp <;> linarith
  · refine ⟨mulPiPow 3 (1, 0), ?_, ?_⟩
    · rw [AddMonoidHom.mem_ker, pairHom_apply]
      show (3 : ℤ) • (((2 : ZMod 9), (1 : ZMod 3))) + (-6 : ℤ) • ((1 : ZMod 9), (0 : ZMod 3)) = 0
      decide
    · rw [mulPiPow_mem_level_succ_iff, mem_level_one_iff]
      decide

/-- **`Z/9 × Z/3` at a non-standard pair**: triads `(4, 3, 3, 2, 2)` and notes `(4, 3, 2, 2, 2)`,
each followed by six 1's, and the embedding of index 3. -/
theorem h2_nine_three :
    (∀ j, Nat.card (AddSubgroup.torsionBy (Matrix.intCriticalGroup
        (lapTriad (3 : ℤ) (biadj ![0, ((2 : ZMod 9), (1 : ZMod 3)), (1, 0)]))) ((3 ^ j : ℕ) : ℤ)) =
      typeCount 3 ({4, 3, 3, 2, 2} + Multiset.replicate 6 1) j) ∧
    (∀ j, Nat.card (AddSubgroup.torsionBy (Matrix.intCriticalGroup
        (lapNote ![0, ((2 : ZMod 9), (1 : ZMod 3)), (1, 0)])) ((3 ^ j : ℕ) : ℤ)) =
      typeCount 3 ({4, 3, 2, 2, 2} + Multiset.replicate 6 1) j) ∧
    ∃ f : Matrix.intCriticalGroup (lapNote ![0, ((2 : ZMod 9), (1 : ZMod 3)), (1, 0)]) →+
        Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj ![0, ((2 : ZMod 9), (1 : ZMod 3)), (1, 0)])),
      Function.Injective f ∧ Nat.card (Matrix.intCriticalGroup
        (lapTriad (3 : ℤ) (biadj ![0, ((2 : ZMod 9), (1 : ZMod 3)), (1, 0)])) ⧸ f.range) = 3 := by
  have hP : Nat.card (ZMod 9 × ZMod 3) = 3 ^ 3 := by simp
  have hgh : AddSubgroup.closure {((2 : ZMod 9), (1 : ZMod 3)), (1, 0)} = ⊤ :=
    closure_pair_eq_top_of_forall fun x =>
      ⟨x.2.val, (x.1 - 2 * (x.2.val : ZMod 9)).val, by
        ext
        · simp; ring
        · simp⟩
  obtain ⟨hLm, hx⟩ := ker_pairHom_nine_three
  obtain ⟨-, hG, hH, hf⟩ := sandpile_h2_of_level hP hgh (m := 3) (by norm_num) hLm hx
  have ht : (torusTail 3).map (· + (3 - 3)) = Multiset.replicate 6 1 := by
    simp [torusTail, Nat.even_iff]
  rw [ht] at hG hH
  exact ⟨fun j => by rw [hG j]; rfl, fun j => by rw [hH j]; rfl, hf⟩

end Sandpile
