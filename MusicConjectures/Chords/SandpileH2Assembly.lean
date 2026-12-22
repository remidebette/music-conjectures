module

public import MusicConjectures.Chords.SandpileCurveChain
public import MusicConjectures.Chords.SandpileCurveGraphs

/-!
# H₂: the sandpile groups on `ℤ²/L` and the curve's quotients

Row G5 of `notes/problems/sandpile-h2-lean.md`, the assembly. For a finite abelian group `P`,
a surjection `π : ℤ² → P` with `3^n ℤ² ⊂ L = ker π`, and the note or triad graph on `P` with
offsets `0, π(1, 0), π(0, 1)`:

* the elements of the sandpile group killed by `3^j` are as many as those of `Q_L(𝔸)` (notes)
  or `Q_L(M)` (triads) (`card_torsionBy_lapNote_eq_quot`, `card_torsionBy_lapTriad_eq_quot`).
  Both counts, times `3^j`, are indices: G1 (`SandpileGroupGraphs.lean`) on the graph side, G2
  (`card_torsionBy_quot_mul_eq_index`) on the curve's side, and G4
  (`SandpileCurveGraphs.lean`) makes the two indices equal; G2's finiteness comes from the graph
  side, which is finite modulo `3^J` (`finite_graphQ`).
* With the chain of index-3 steps (F, `SandpileCurveChain.lean`): when `L` has valuation
  `m ≥ 2` and `[π^m O : L] = 3^k`, the torus types at `π^m O` give H₂'s shape for the sandpile
  groups on `P` (`sandpile_h2_triads`, `sandpile_h2_notes`). The torus types at `π^m O` are the
  last hypothesis left.

Ours (elementary).
-/

@[expose] public section

open AddCommGroup AddSubgroup
open scoped Matrix

namespace Sandpile

theorem finite_graphQ {V : Type*} [Fintype V] (M : Matrix V V ℤ) (q : ℕ) [NeZero q] :
    Finite (GraphQ M q) := by
  have hq : (0 : ℤ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  refine Finite.of_surjective (fun f : V → Fin q => ((fun v => ((f v : ℕ) : ℤ)) : GraphQ M q)) ?_
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H g =>
    refine ⟨fun v => ⟨(g v % q).toNat, ?_⟩, ?_⟩
    · have h1 := Int.emod_lt_of_pos (g v) hq
      have h2 := Int.emod_nonneg (g v) hq.ne'
      omega
    · refine (QuotientAddGroup.eq.2 (mem_sup_right (mem_nsmulSubgroup_iff.2 ⟨fun v => g v / q, ?_⟩)))
      ext v
      have h2 := Int.emod_nonneg (g v) hq.ne'
      have h3 := Int.mul_ediv_add_emod (g v) q
      simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, nsmul_eq_mul, Int.toNat_of_nonneg h2]
      linarith

theorem index_graphSub_ne_zero {V : Type*} [Fintype V] (M : Matrix V V ℤ) (q : ℕ) [NeZero q] :
    (graphSub M q).index ≠ 0 := by
  have := finite_graphQ M q
  exact index_ne_zero_of_finite

namespace CurveRing

variable {P : Type*} [AddCommGroup P] [Fintype P] [DecidableEq P]

omit [Fintype P] [DecidableEq P] in
theorem closure_offs_eq_top {π : ℤ × ℤ →+ P} (hπ : Function.Surjective π) :
    closure {π (offs 1) - π (offs 0), π (offs 2) - π (offs 0)} = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  obtain ⟨⟨a, b⟩, rfl⟩ := hπ y
  have : ((a, b) : ℤ × ℤ) = a • ((1 : ℤ), (0 : ℤ)) + b • ((0 : ℤ), (1 : ℤ)) := by
    ext <;> simp
  rw [this, map_add, map_zsmul, map_zsmul]
  refine add_mem (zsmul_mem (subset_closure ?_) _) (zsmul_mem (subset_closure ?_) _) <;>
    simp [offs]

/-- `3^a ℤ² ⊂ π^a O`. -/
theorem three_pow_smul_mem_level (a : ℕ) (x : ℤ × ℤ) : 3 ^ a • x ∈ level a := by
  induction a with
  | zero => exact mem_level_iff.2 ⟨x, by simp [mulPiPow]⟩
  | succ a ih =>
    rw [pow_succ', mul_nsmul']
    exact three_smul_mem_level_succ ih

omit [Fintype P] [DecidableEq P] in
theorem three_pow_smul_mem_ker {m k : ℕ} {L : AddSubgroup (ℤ × ℤ)}
    (hk : L.relIndex (level m) = 3 ^ k) (x : ℤ × ℤ) : 3 ^ (m + k) • x ∈ L := by
  have := AddSubgroup.nsmul_relIndex_mem L (three_pow_smul_mem_level m x)
  rw [hk, ← mul_nsmul, ← pow_add] at this
  exact this

omit [DecidableEq P] in
theorem index_ker_ne_zero {π : ℤ × ℤ →+ P} (hπ : Function.Surjective π) : π.ker.index ≠ 0 := by
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hπ, card_top]
  exact Nat.card_pos.ne'

/-- **G5, the notes**: the elements of the notes' sandpile group on `P` killed by `3^j` are
as many as those of `Q_L(𝔸)`, `L = ker π`. -/
theorem card_torsionBy_lapNote_eq_quot {π : ℤ × ℤ →+ P} (hπ : Function.Surjective π) {n : ℕ}
    (hL : ∀ x : ℤ × ℤ, 3 ^ n • x ∈ π.ker) (j : ℕ) :
    Nat.card (torsionBy (Matrix.intCriticalGroup (lapNote fun i => π (offs i))) ((3 ^ j : ℕ) : ℤ)) =
      Nat.card (torsionBy (Quot 1 π.ker) ((3 ^ j : ℕ) : ℤ)) := by
  have hk : ((0 : ℤ), (3 : ℤ) ^ n) ∈ π.ker := by
    have := hL (0, 1); simpa using this
  have hG := fun J => index_graphSub_lapNote π.ker π hπ rfl hk J
  have h1 := card_torsionBy_lapNote_mul_eq_index (fun i => π (offs i)) (closure_offs_eq_top hπ)
    (3 ^ j)
  have h2 := card_torsionBy_quot_mul_eq_index (Or.inl rfl) hL
    (fun J => hG J ▸ index_graphSub_ne_zero _ _) j
  have h3 := hG j
  change _ = (graphSub _ _).index at h1
  exact Nat.eq_of_mul_eq_mul_right (by positivity) (h1.trans (h3.trans h2.symm))

/-- **G5, the triads**. -/
theorem card_torsionBy_lapTriad_eq_quot {π : ℤ × ℤ →+ P} (hπ : Function.Surjective π) {n : ℕ}
    (hL : ∀ x : ℤ × ℤ, 3 ^ n • x ∈ π.ker) (j : ℕ) :
    Nat.card (torsionBy (Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj fun i => π (offs i))))
        ((3 ^ j : ℕ) : ℤ)) =
      Nat.card (torsionBy (Quot v π.ker) ((3 ^ j : ℕ) : ℤ)) := by
  have hk : ((0 : ℤ), (3 : ℤ) ^ n) ∈ π.ker := by
    have := hL (0, 1); simpa using this
  have hG := fun J => index_graphSub_lapTriad π.ker π hπ rfl hk J
  have h1 := card_torsionBy_lapTriad_mul_eq_index (fun i => π (offs i)) (closure_offs_eq_top hπ)
    (3 ^ j)
  have h2 := card_torsionBy_quot_mul_eq_index (Or.inr rfl) hL
    (fun J => hG J ▸ index_graphSub_ne_zero _ _) j
  have h3 := hG j
  change _ = (graphSub _ _).index at h1
  exact Nat.eq_of_mul_eq_mul_right (by positivity) (h1.trans (h3.trans h2.symm))

/-- **H₂ for the triads, given the torus level**: for `P = ℤ²/L` with `L` of valuation `m ≥ 2`
and `3^k = [π^m O : L]`, if the triads' quotient at `π^m O` has the torus type, the 3-part of
the triads' sandpile group on `P` has H₂'s shape. -/
theorem sandpile_h2_triads {π : ℤ × ℤ →+ P} (hπ : Function.Surjective π) {m k : ℕ} (hm : 2 ≤ m)
    (hLm : π.ker ≤ level m) (hk : π.ker.relIndex (level m) = 3 ^ k)
    (hx : ∃ x ∈ π.ker, x ∉ level (m + 1))
    (h0 : ∀ j, Nat.card (torsionBy (Quot v (level m)) ((3 ^ j : ℕ) : ℤ)) =
      typeCount 3 (triadHead m + torusTail m) j) :
    ∃ t, IsH2Tail (m + k) t ∧ ∀ j,
      Nat.card (torsionBy (Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj fun i => π (offs i))))
        ((3 ^ j : ℕ) : ℤ)) = typeCount 3 (triadHead (m + k) + t) j := by
  obtain ⟨t, ht, hc⟩ := card_torsionBy_quot_triads hm hLm hk (index_ker_ne_zero hπ) hx h0
  exact ⟨t, ht, fun j => (card_torsionBy_lapTriad_eq_quot hπ (three_pow_smul_mem_ker hk) j).trans
    (hc j)⟩

/-- **H₂ for the notes, given the torus level**. -/
theorem sandpile_h2_notes {π : ℤ × ℤ →+ P} (hπ : Function.Surjective π) {m k : ℕ} (hm : 2 ≤ m)
    (hLm : π.ker ≤ level m) (hk : π.ker.relIndex (level m) = 3 ^ k)
    (hx : ∃ x ∈ π.ker, x ∉ level (m + 1))
    (h0 : ∀ j, Nat.card (torsionBy (Quot 1 (level m)) ((3 ^ j : ℕ) : ℤ)) =
      typeCount 3 (noteHead m + torusTail m) j) :
    ∃ t, IsH2Tail (m + k) t ∧ ∀ j,
      Nat.card (torsionBy (Matrix.intCriticalGroup (lapNote fun i => π (offs i)))
        ((3 ^ j : ℕ) : ℤ)) = typeCount 3 (noteHead (m + k) + t) j := by
  obtain ⟨t, ht, hc⟩ := card_torsionBy_quot_notes hm hLm hk (index_ker_ne_zero hπ) hx h0
  exact ⟨t, ht, fun j => (card_torsionBy_lapNote_eq_quot hπ (three_pow_smul_mem_ker hk) j).trans
    (hc j)⟩

end CurveRing

end Sandpile
