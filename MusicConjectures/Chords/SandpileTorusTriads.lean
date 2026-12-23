module

public import MusicConjectures.Chords.SandpileTorusColon
public import MusicConjectures.Chords.SandpileTriadCount

/-!
# H₂, the torus types of the triads, and H₂ for the triads

Rows T4 and T5 of `notes/problems/sandpile-h2-lean.md`, for the triads (`N = M`, `n₀ = v`).

* **One step raises the type** (`card_torsionBy_of_step`): a group onto another with kernel
  its 3-torsion, with `|λ| + N` parts when the other has type `λ`, has type `λ + 1` followed by
  `N` parts 1 (`typeCount_raise_succ`, from `card_torsionBy_mul_of_ker_eq`).
* **The torus tails** follow the same rule from one level to the next: every part raised by
  one and `2(d_(a+1) − d_a)` parts 1 added (`torusTail_succ`).
* **The base** (T4, `card_torsionBy_quot_v_level_one`): `ℤ²/πO` is the note clock of 3 notes
  (`toZModThree`, `ker_toZModThree`), where the triads' sandpile group has 3-part `(2, 1, 1)`
  (`card_torsionBy_lapTriad_three_pow`, Theorem H's count for the triads); by G5 so has
  `Q_1(M)`.
* **The induction** (T5, `card_torsionBy_quot_v_level`): with T3 (the step's kernel is the
  3-torsion) and T2 (`2d_a − 1` parts), `Q_a(M)` has the torus type
  `triadHead a + torusTail a` at every level `a ≥ 2` (`notes/problems/sandpile-h2-torus.md`,
  Result).
* **H₂ for the triads** (`sandpile_h2_triads_of_valuation`): G5 without its last hypothesis.

Ours (elementary).
-/

@[expose] public section

open AddCommGroup AddSubgroup

namespace Sandpile

theorem typeCount_add (p : ℕ) (l l' : Multiset ℕ) (j : ℕ) :
    typeCount p (l + l') j = typeCount p l j * typeCount p l' j := by
  unfold typeCount
  rw [Multiset.map_add, Multiset.sum_add, pow_add]

theorem typeCount_zero (p : ℕ) (l : Multiset ℕ) : typeCount p l 0 = 1 := by
  unfold typeCount
  simp

/-- Raising a type by one and adding `N` parts 1. -/
theorem typeCount_raise_succ (p : ℕ) (l : Multiset ℕ) (N j : ℕ) :
    typeCount p (l.map (· + 1) + Multiset.replicate N 1) (j + 1) =
      p ^ (Multiset.card l + N) * typeCount p l j := by
  rw [typeCount_add, typeCount_map_add, Nat.add_sub_cancel, min_eq_right (by omega), pow_one]
  have : typeCount p (Multiset.replicate N 1) (j + 1) = p ^ N := by
    unfold typeCount
    rw [Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul, min_eq_left (by omega),
      mul_one]
  rw [this, pow_add]; ring

/-- **One step raises the type**: if `G → H` is onto with kernel `G[3]`, `G` has
`|λ| + N` parts and `H` the counts of `λ`, then `G` has the counts of `λ` raised by one with
`N` parts 1 added. -/
theorem card_torsionBy_of_step {G H : Type*} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (hf : Function.Surjective f) (hker : f.ker = torsionBy G ((3 : ℕ) : ℤ)) {l : Multiset ℕ}
    {N : ℕ} (h3 : Nat.card (torsionBy G ((3 : ℕ) : ℤ)) = 3 ^ (Multiset.card l + N))
    (hH : ∀ j, Nat.card (torsionBy H ((3 ^ j : ℕ) : ℤ)) = typeCount 3 l j) (j : ℕ) :
    Nat.card (torsionBy G ((3 ^ j : ℕ) : ℤ)) =
      typeCount 3 (l.map (· + 1) + Multiset.replicate N 1) j := by
  cases j with
  | zero => rw [typeCount_zero, pow_zero]; exact card_torsionBy_one G
  | succ j =>
    rw [pow_succ', card_torsionBy_mul_of_ker_eq f hf hker, h3, hH, typeCount_raise_succ]

theorem map_finsetSum_add_one {ι : Type*} (s : Finset ι) (f : ι → Multiset ℕ) :
    (∑ i ∈ s, f i).map (· + 1) = ∑ i ∈ s, (f i).map (· + 1) := by
  rw [← Multiset.coe_mapAddMonoidHom, map_sum]

/-- **The torus tails along the levels**: from `a` to `a + 1`, every part is raised by one and
`2(d_(a+1) − d_a)` parts 1 are added. -/
theorem torusTail_succ {a : ℕ} (ha : 2 ≤ a) :
    torusTail (a + 1) = (torusTail a).map (· + 1) +
      Multiset.replicate (2 * (branchOrder (a + 1) - branchOrder a)) 1 := by
  rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h₁ : (k + k + 1) / 2 = k := by omega
    have h₂ : (k + k) / 2 = k := by omega
    have hd : branchOrder (k + k + 1) - branchOrder (k + k) = 3 ^ k := by
      unfold branchOrder
      simp only [Nat.even_add_one, show Even (k + k) from ⟨k, rfl⟩, not_true_eq_false,
        ↓reduceIte, h₁, h₂]
      omega
    have hodd : ¬Even (k + k + 1) := Nat.not_even_iff_odd.2 ⟨k, by ring⟩
    simp only [torusTail, h₁, h₂, hd, hodd, show Even (k + k) from ⟨k, rfl⟩, ↓reduceIte,
      add_zero, map_finsetSum_add_one]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    have := (Finset.mem_Ico.1 hl).2
    rw [Multiset.map_add, Multiset.map_replicate, Multiset.map_replicate]
    congr 2 <;> omega
  · have h₁ : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h₂ : (2 * k + 1) / 2 = k := by omega
    have hk : 1 ≤ k := by omega
    have hd : branchOrder (2 * k + 1 + 1) - branchOrder (2 * k + 1) = 3 ^ k := by
      unfold branchOrder
      have hodd : ¬Even (2 * k + 1) := Nat.not_even_iff_odd.2 ⟨k, rfl⟩
      have heven : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
      simp only [hodd, heven, ↓reduceIte, h₁, h₂, pow_succ]
      omega
    have hodd : ¬Even (2 * k + 1) := Nat.not_even_iff_odd.2 ⟨k, rfl⟩
    have heven : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
    simp only [torusTail, h₁, h₂, hd, hodd, heven, ↓reduceIte, add_zero, Multiset.map_add,
      map_finsetSum_add_one, Multiset.map_replicate]
    rw [Finset.sum_Ico_succ_top hk]
    have hsum : ∑ l ∈ Finset.Ico 1 k, (Multiset.replicate (2 * 3 ^ l) (2 * k + 1 + 1 - 2 * l) +
        Multiset.replicate (2 * 3 ^ l) (2 * k + 1 + 1 - 2 * l - 1)) =
        ∑ l ∈ Finset.Ico 1 k, (Multiset.replicate (2 * 3 ^ l) (2 * k + 1 - 2 * l) +
          Multiset.replicate (2 * 3 ^ l) (2 * k + 1 - 2 * l - 1)).map (· + 1) := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have := (Finset.mem_Ico.1 hl).2
      rw [Multiset.map_add, Multiset.map_replicate, Multiset.map_replicate]
      congr 2 <;> omega
    rw [hsum, show 2 * k + 1 + 1 - 2 * k = 2 by omega]
    simp only [Multiset.map_add, Multiset.map_replicate, show (2 : ℕ) - 1 = 1 from rfl,
      show (1 : ℕ) + 1 = 2 from rfl]
    abel

namespace CurveRing

/-- `ℤ² → ℤ/3`, `(x, y) ↦ x + 2y`: its kernel is the level `πO`. -/
def toZModThree : ℤ × ℤ →+ ZMod 3 where
  toFun e := ((e.1 + 2 * e.2 : ℤ) : ZMod 3)
  map_zero' := by simp
  map_add' a b := by simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring

theorem toZModThree_apply (e : ℤ × ℤ) : toZModThree e = ((e.1 + 2 * e.2 : ℤ) : ZMod 3) := rfl

theorem toZModThree_surjective : Function.Surjective toZModThree := by
  intro x
  refine ⟨((x.val : ℤ), 0), ?_⟩
  simp [toZModThree_apply]

theorem ker_toZModThree : toZModThree.ker = level 1 := by
  rw [level_succ_eq 0]
  apply le_antisymm
  · rintro ⟨x, y⟩ h
    rw [AddMonoidHom.mem_ker, toZModThree_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    obtain ⟨k, hk⟩ := h
    refine mem_closure_pair_of_eq (-y) k ?_
    simp only [mulPiPow, AddMonoidHom.id_apply]
    ext
    · simp; omega
    · simp
  · rw [AddSubgroup.closure_le]
    intro e he
    rcases he with rfl | rfl
    · simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, toZModThree_apply, mulPiPow,
        AddMonoidHom.id_apply]
      decide
    · simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, toZModThree_apply, mulPiPow,
        AddMonoidHom.id_apply]
      decide

/-- **T4, the base**: at the level `πO` the triads' quotient has type `(2, 1, 1)`: the triad
graph on the note clock of 3 notes (`card_torsionBy_lapTriad_three_pow`). -/
theorem card_torsionBy_quot_v_level_one (j : ℕ) :
    Nat.card (AddSubgroup.torsionBy (Quot v (level 1)) ((3 ^ j : ℕ) : ℤ)) =
      typeCount 3 {2, 1, 1} j := by
  have hL : ∀ x : ℤ × ℤ, 3 ^ 1 • x ∈ toZModThree.ker := by
    intro x
    rw [AddMonoidHom.mem_ker, map_nsmul, pow_one, toZModThree_apply]
    rw [nsmul_eq_mul, Nat.cast_ofNat, show (3 : ZMod 3) = 0 from rfl, zero_mul]
  have h := card_torsionBy_lapTriad_eq_quot toZModThree_surjective hL j
  rw [ker_toZModThree] at h
  rw [← h]
  have hc := card_torsionBy_lapTriad_three_pow 0 1 2 rfl rfl j
  have hoffs : (fun i => toZModThree (offs i)) =
      ![0, ((1 : ℕ) : ZMod (3 ^ (0 + 1))), ((2 : ℕ) : ZMod (3 ^ (0 + 1)))] := by
    funext i
    fin_cases i <;> rfl
  rw [hoffs]
  refine hc.trans ?_
  simp [typeCount, add_assoc]

/-- **T5 for the triads**: at the level `π^a O`, `a ≥ 2`, the triads' quotient has the torus
type, `triadHead a + torusTail a`, by induction from the base along the level steps (T1–T3). -/
theorem card_torsionBy_quot_v_level {a : ℕ} (ha : 2 ≤ a) (j : ℕ) :
    Nat.card (AddSubgroup.torsionBy (Quot v (level a)) ((3 ^ j : ℕ) : ℤ)) =
      typeCount 3 (triadHead a + torusTail a) j := by
  have step := fun (b : ℕ) (hb : 1 ≤ b) (l : Multiset ℕ) (N : ℕ) =>
    card_torsionBy_of_step (l := l) (N := N) _ (AddSubgroup.quotientMap_surjective _) (ker_quotientMap_level_v hb)
  have h3 (b : ℕ) : Nat.card (AddSubgroup.torsionBy (Quot v (level b)) ((3 : ℕ) : ℤ)) =
      3 ^ (2 * branchOrder b - 1) := by
    rw [← card_torsionBy_three_quot_v b, pow_one]
  induction a, ha using Nat.le_induction generalizing j with
  | base =>
    have e := step 1 le_rfl {2, 1, 1} 2
      (by rw [h3]; simp [branchOrder]) card_torsionBy_quot_v_level_one j
    rw [e]
    simp only [triadHead, torusTail]
    congr 1
  | succ a ha ih =>
    have hd := branchOrder_le_succ a
    have hp := branchOrder_pos a
    have e := step a (by omega) (triadHead a + torusTail a)
      (2 * (branchOrder (a + 1) - branchOrder a))
      (by rw [h3, card_triadHead_add_torusTail ha]; congr 1; omega) ih j
    rw [e, torusTail_succ ha, Multiset.map_add, triadHead_map_add (by omega), add_assoc]

variable {P : Type*} [AddCommGroup P] [Fintype P] [DecidableEq P]

/-- **H₂ for the triads**: for `P = ℤ²/L` with `L` of valuation `m ≥ 2` and
`3^k = [π^m O : L]`, the 3-part of the triads' sandpile group on `P` has type
`(n + 1, n, n, n − 1, n − 1)` with `n = m + k`, followed by a tail as H₂ asks. -/
theorem sandpile_h2_triads_of_valuation {π : ℤ × ℤ →+ P} (hπ : Function.Surjective π) {m k : ℕ}
    (hm : 2 ≤ m) (hLm : π.ker ≤ level m) (hk : π.ker.relIndex (level m) = 3 ^ k)
    (hx : ∃ x ∈ π.ker, x ∉ level (m + 1)) :
    ∃ t, IsH2Tail (m + k) t ∧ ∀ j,
      Nat.card (AddSubgroup.torsionBy
        (Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj fun i => π (offs i))))
        ((3 ^ j : ℕ) : ℤ)) = typeCount 3 (triadHead (m + k) + t) j :=
  sandpile_h2_triads hπ hm hLm hk hx (card_torsionBy_quot_v_level hm)

end CurveRing

end Sandpile
