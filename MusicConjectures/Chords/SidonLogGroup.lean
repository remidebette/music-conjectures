module

public import MusicConjectures.Chords.SidonLog
public import Mathlib.Algebra.Group.Basic

/-!
# A logarithm above the cube root, in every finite group

`SidonLog.lean` treats abelian groups. Here the group need not be abelian: a finite set `S` of a
group is a **Sidon set** (of the first kind, in the sense of Babai and Sós:
`Finset.IsMulBabaiSosSidon`) when `a * b = c * d` with `a, b, c, d ∈ S` forces
`(a, b) = (c, d)`, or `(a, b) = (d, c)`, or `a = b` and `c = d`. In an abelian group written
additively this is `Finset.IsBabaiSosSidon`.

Given the same statement on sparse hypergraphs as in `SidonLog.lean`, `Finset.SparseLinearIndep`,
every finite group of order `n` has such a set of at least `c (n log n) ^ (1/3)` elements. The
proof is the one of the abelian case; only the counts change, by constants.

* `Finset.exists_avoiding_of_sample`, `Finset.exists_avoiding_mul_log_le`: the part of the
  argument that does not see the group. Four families of sets of 3, 4, 5 and 6 elements of a
  finite type with `n` elements are given, with at most `3 n ^ 2`, `3 n ^ 3`, `576 n ^ 3` and
  `1296 n ^ 4` sets; in a set containing no set of the last two families, two sets of 4 elements
  of the second family have at most one common element. Then some set of at least
  `c / 18 * (n log n) ^ (1/3)` elements contains no set of the first two families.
* `Finset.mulSidonEdges`, `Finset.mulSidonTriples`: what a Sidon set must avoid. An edge is a set
  of four distinct elements `a, b, c, d` with `a * b = c * d`; a bad triple is a set of three
  distinct elements `a, c, d` with `a * a = c * d`, or `a, b, c` with `a * b = c * a`. The second
  kind of triple does not exist in an abelian group. `Finset.isMulBabaiSosSidon_of_avoiding`: a
  set containing none is a Sidon set.
* `Finset.mem_mulSidonQuads`: an edge through three elements is one of at most 81 sets, since the
  fourth element is `q * r * p⁻¹`, `p⁻¹ * q * r` or `p * q * r⁻¹` for three of them
  `p, q, r`.
* `Finset.exists_isMulBabaiSosSidon_mul_log_le`: for a group of order `n ≥ (max 8 t₀) ^ 60`, a
  Sidon set `S` with `c / 18 * (n log n) ^ (1/3) ≤ |S|`.

## Sources

* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114: Definition 1.2, p. 102 (Sidon sets of the first kind, in any
  group), and Theorem 4.2, p. 105 (about `n ^ (1/3)` elements in every group of order `n`).
* M. Ajtai, J. Komlós, E. Szemerédi, *A dense infinite Sidon sequence*, European J. Combin. 2
  (1981), 1–11: Theorem, p. 1 (the statement for the integers, and the idea of the proof).
* `notes/problems/green31-above-cube-root.md`, theorem 3 (the proof on paper).
-/

@[expose] public section

namespace Finset

universe u

section Def

variable {G : Type*} [Mul G]

/-- A finite set `A` of a group is a **Sidon set of the first kind in the sense of Babai and
Sós** when `a * b = c * d` with `a, b, c, d ∈ A` forces `(a, b) = (c, d)`, or `(a, b) = (d, c)`,
or `a = b` and `c = d`. -/
def IsMulBabaiSosSidon (A : Finset G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a * b = c * d →
    a = c ∧ b = d ∨ a = d ∧ b = c ∨ a = b ∧ c = d

end Def

section Sets

variable {V : Type*}

private lemma sum_pow_card_le {F : Finset (Finset V)} {k : ℕ} {a : ℝ} (hk : ∀ A ∈ F, #A = k)
    (hN : (#F : ℝ) ≤ a) {q : ℝ} (hq0 : 0 ≤ q) : ∑ A ∈ F, q ^ #A ≤ a * q ^ k := by
  have h1 : ∑ A ∈ F, q ^ #A = ∑ _A ∈ F, q ^ k :=
    Finset.sum_congr rfl fun A hA => by rw [hk A hA]
  rw [h1, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hN (pow_nonneg hq0 k)

variable [DecidableEq V]

private lemma sum_union_le_add {F₁ F₂ : Finset (Finset V)} {q : ℝ} (hq0 : 0 ≤ q) :
    ∑ A ∈ F₁ ∪ F₂, q ^ #A ≤ ∑ A ∈ F₁, q ^ #A + ∑ A ∈ F₂, q ^ #A := by
  have h := Finset.sum_union_inter (s₁ := F₁) (s₂ := F₂) (f := fun A : Finset V => q ^ #A)
  have h0 : 0 ≤ ∑ A ∈ F₁ ∩ F₂, q ^ #A := Finset.sum_nonneg fun A _ => pow_nonneg hq0 _
  linarith

private lemma card_four {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : #({a, b, c, d} : Finset V) = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]

/-- Four names for the elements of a set of four elements are distinct. -/
private lemma ne_of_card_four {a b c d : V} (h : #({a, b, c, d} : Finset V) = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have key : ∀ x y z : V,
      (∀ v, v = a ∨ v = b ∨ v = c ∨ v = d → v = x ∨ v = y ∨ v = z) → False :=
      fun x y z hS => by
    have hsub : ({a, b, c, d} : Finset V) ⊆ {x, y, z} := fun v hv => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      exact hS v hv
    have h1 := Finset.card_le_card hsub
    have h2 : #({x, y, z} : Finset V) ≤ 3 := Finset.card_le_three
    omega
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · refine key b c d fun v hv => ?_
    rcases hv with hv | hv | hv | hv
    · exact Or.inl (hv.trans e)
    · exact Or.inl hv
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr hv)
  · refine key b c d fun v hv => ?_
    rcases hv with hv | hv | hv | hv
    · exact Or.inr (Or.inl (hv.trans e))
    · exact Or.inl hv
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr hv)
  · refine key b c d fun v hv => ?_
    rcases hv with hv | hv | hv | hv
    · exact Or.inr (Or.inr (hv.trans e))
    · exact Or.inl hv
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr hv)
  · refine key a c d fun v hv => ?_
    rcases hv with hv | hv | hv | hv
    · exact Or.inl hv
    · exact Or.inr (Or.inl (hv.trans e))
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr hv)
  · refine key a c d fun v hv => ?_
    rcases hv with hv | hv | hv | hv
    · exact Or.inl hv
    · exact Or.inr (Or.inr (hv.trans e))
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr hv)
  · refine key a b d fun v hv => ?_
    rcases hv with hv | hv | hv | hv
    · exact Or.inl hv
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr (hv.trans e))
    · exact Or.inr (Or.inr hv)

end Sets

section Sample

variable {V : Type u} [DecidableEq V] [Fintype V]

/-- **The sampling argument for a given rate, without the group.** Let `T`, `E`, `F₅`, `F₆` be
families of sets of 3, 4, 5 and 6 elements of a finite type with `n` elements, with at most
`aT`, `aE`, `a5`, `a6` sets, such that in a set containing no set of `F₅` or `F₆` two sets of
`E` have at most one common element. Let `q` be a rate in `(0, 1]` and `t ≥ max t₀ 1` with
`aT q ^ 3 + a5 q ^ 5 + a6 q ^ 6 ≤ q n / 4` and `aE q ^ 4 ≤ (q n / 4) t ^ 3`. Given the
hypothesis on sparse hypergraphs, some set of at least `c ((q n / 2) / t) (log t) ^ (1/3)`
elements contains no set of `T` or `E`. -/
theorem exists_avoiding_of_sample {c t₀ : ℝ} (h : SparseLinearIndep.{u} c t₀) (hc : 0 ≤ c)
    (T E F₅ F₆ : Finset (Finset V)) (hT : ∀ A ∈ T, #A = 3) (hE : ∀ e ∈ E, #e = 4)
    (h5 : ∀ A ∈ F₅, #A = 5) (h6 : ∀ A ∈ F₆, #A = 6)
    (hlin : ∀ X : Finset V, (∀ A ∈ F₅, ¬ A ⊆ X) → (∀ A ∈ F₆, ¬ A ⊆ X) →
      ∀ e ∈ E, ∀ f ∈ E, e ⊆ X → f ⊆ X → e ≠ f → #(e ∩ f) ≤ 1)
    {aT aE a5 a6 : ℝ} (hNT : (#T : ℝ) ≤ aT) (hNE : (#E : ℝ) ≤ aE)
    (hN5 : (#F₅ : ℝ) ≤ a5) (hN6 : (#F₆ : ℝ) ≤ a6) {q t : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (ht : t₀ ≤ t) (ht1 : 1 ≤ t)
    (hobst : aT * q ^ 3 + a5 * q ^ 5 + a6 * q ^ 6 ≤ q * (Fintype.card V : ℝ) / 4)
    (hedge : aE * q ^ 4 ≤ q * (Fintype.card V : ℝ) / 4 * t ^ 3) :
    ∃ I : Finset V, (∀ A ∈ T, ¬ A ⊆ I) ∧ (∀ e ∈ E, ¬ e ⊆ I) ∧
      c * (q * (Fintype.card V : ℝ) / 2 / t) * Real.log t ^ (1 / 3 : ℝ) ≤ #I := by
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht1
  have ht3 : 0 < t ^ 3 := pow_pos ht0 3
  -- the families
  have hTne : ∀ A ∈ T, A.Nonempty := fun A hA =>
    Finset.card_pos.mp (by rw [hT A hA]; norm_num)
  have h5ne : ∀ A ∈ F₅, A.Nonempty := fun A hA =>
    Finset.card_pos.mp (by rw [h5 A hA]; norm_num)
  have h6ne : ∀ A ∈ F₆, A.Nonempty := fun A hA =>
    Finset.card_pos.mp (by rw [h6 A hA]; norm_num)
  have hFne : ∀ A ∈ T ∪ F₅ ∪ F₆, A.Nonempty := fun A hA => by
    rcases Finset.mem_union.mp hA with hA | hA
    · rcases Finset.mem_union.mp hA with hA | hA
      · exact hTne A hA
      · exact h5ne A hA
    · exact h6ne A hA
  obtain ⟨X, hXF, hX⟩ := exists_subset_avoiding (T ∪ F₅ ∪ F₆) E hFne hq0.le hq1
    (inv_nonneg.mpr ht3.le)
  -- the averages
  have hsT : ∑ A ∈ T, q ^ #A ≤ aT * q ^ 3 := sum_pow_card_le hT hNT hq0.le
  have hs5 : ∑ A ∈ F₅, q ^ #A ≤ a5 * q ^ 5 := sum_pow_card_le h5 hN5 hq0.le
  have hs6 : ∑ A ∈ F₆, q ^ #A ≤ a6 * q ^ 6 := sum_pow_card_le h6 hN6 hq0.le
  have hsE : ∑ e ∈ E, q ^ #e ≤ aE * q ^ 4 := sum_pow_card_le hE hNE hq0.le
  have hsF : ∑ A ∈ T ∪ F₅ ∪ F₆, q ^ #A ≤ q * (Fintype.card V : ℝ) / 4 := by
    have h1 := sum_union_le_add (F₁ := T ∪ F₅) (F₂ := F₆) hq0.le
    have h2 := sum_union_le_add (F₁ := T) (F₂ := F₅) hq0.le
    linarith
  have hsE' : (∑ e ∈ E, q ^ #e) * (t ^ 3)⁻¹ ≤ q * (Fintype.card V : ℝ) / 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ ht3]
    linarith
  -- the sample
  have hM0 : (0 : ℝ) ≤ (#(E.filter (· ⊆ X)) : ℝ) := Nat.cast_nonneg _
  have hNge : q * (Fintype.card V : ℝ) / 2 ≤ (#X : ℝ) := by
    have hMt : 0 ≤ (#(E.filter (· ⊆ X)) : ℝ) * (t ^ 3)⁻¹ :=
      mul_nonneg hM0 (inv_nonneg.mpr ht3.le)
    linarith
  have hMle : (#(E.filter (· ⊆ X)) : ℝ) ≤ (#X : ℝ) * t ^ 3 := by
    have hqn : 0 ≤ q * (Fintype.card V : ℝ) := mul_nonneg hq0.le (Nat.cast_nonneg _)
    have h1 : (#(E.filter (· ⊆ X)) : ℝ) * (t ^ 3)⁻¹ ≤ (#X : ℝ) := by linarith
    have h2 : (#(E.filter (· ⊆ X)) : ℝ) * (t ^ 3)⁻¹ * t ^ 3 ≤ (#X : ℝ) * t ^ 3 :=
      mul_le_mul_of_nonneg_right h1 ht3.le
    rwa [mul_assoc, inv_mul_cancel₀ ht3.ne', mul_one] at h2
  -- the hypergraph inside the sample
  have hX5 : ∀ A ∈ F₅, ¬ A ⊆ X := fun A hA =>
    hXF A (Finset.mem_union_left _ (Finset.mem_union_right _ hA))
  have hX6 : ∀ A ∈ F₆, ¬ A ⊆ X := fun A hA => hXF A (Finset.mem_union_right _ hA)
  have hXT : ∀ A ∈ T, ¬ A ⊆ X := fun A hA =>
    hXF A (Finset.mem_union_left _ (Finset.mem_union_left _ hA))
  obtain ⟨I, hIX, hIE, hI⟩ := h V X (E.filter (· ⊆ X)) t ht
    (fun e he => ⟨hE e (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩)
    (fun e he f hf hne => hlin X hX5 hX6 e (Finset.mem_filter.mp he).1 f
      (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2 hne)
    hMle
  refine ⟨I, fun A hA hsub => hXT A hA (hsub.trans hIX),
    fun e he hsub => hIE e (Finset.mem_filter.mpr ⟨he, hsub.trans hIX⟩) hsub, le_trans ?_ hI⟩
  have hL : 0 ≤ Real.log t ^ (1 / 3 : ℝ) := Real.rpow_nonneg (Real.log_nonneg ht1) _
  have hdiv : q * (Fintype.card V : ℝ) / 2 / t ≤ (#X : ℝ) / t :=
    div_le_div_of_nonneg_right hNge ht0.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv hc) hL

/-- **The sampling argument, without the group.** Let `T`, `E`, `F₅`, `F₆` be families of sets
of 3, 4, 5 and 6 elements of a finite type with `n ≥ (max 8 t₀) ^ 60` elements, with at most
`3 n ^ 2`, `3 n ^ 3`, `576 n ^ 3` and `1296 n ^ 4` sets, such that in a set containing no set of
`F₅` or `F₆` two sets of `E` have at most one common element. Given the hypothesis on sparse
hypergraphs, some set of at least `c / 18 * (n log n) ^ (1/3)` elements contains no set of `T`
or `E`. The proof samples at the rate `n ^ (-37/60)`. -/
theorem exists_avoiding_mul_log_le {c t₀ : ℝ} (h : SparseLinearIndep.{u} c t₀) (hc : 0 ≤ c)
    (T E F₅ F₆ : Finset (Finset V)) (hT : ∀ A ∈ T, #A = 3) (hE : ∀ e ∈ E, #e = 4)
    (h5 : ∀ A ∈ F₅, #A = 5) (h6 : ∀ A ∈ F₆, #A = 6)
    (hlin : ∀ X : Finset V, (∀ A ∈ F₅, ¬ A ⊆ X) → (∀ A ∈ F₆, ¬ A ⊆ X) →
      ∀ e ∈ E, ∀ f ∈ E, e ⊆ X → f ⊆ X → e ≠ f → #(e ∩ f) ≤ 1)
    (hNT : #T ≤ 3 * Fintype.card V ^ 2) (hNE : #E ≤ 3 * Fintype.card V ^ 3)
    (hN5 : #F₅ ≤ 576 * Fintype.card V ^ 3) (hN6 : #F₆ ≤ 1296 * Fintype.card V ^ 4)
    (hn : max 8 t₀ ^ 60 ≤ (Fintype.card V : ℝ)) :
    ∃ I : Finset V, (∀ A ∈ T, ¬ A ⊆ I) ∧ (∀ e ∈ E, ¬ e ⊆ I) ∧
      c / 18 * ((Fintype.card V : ℝ) * Real.log (Fintype.card V)) ^ (1 / 3 : ℝ) ≤ #I := by
  have hNT' : (#T : ℝ) ≤ 3 * (Fintype.card V : ℝ) ^ 2 := by exact_mod_cast hNT
  have hNE' : (#E : ℝ) ≤ 3 * (Fintype.card V : ℝ) ^ 3 := by exact_mod_cast hNE
  have hN5' : (#F₅ : ℝ) ≤ 576 * (Fintype.card V : ℝ) ^ 3 := by exact_mod_cast hN5
  have hN6' : (#F₆ : ℝ) ≤ 1296 * (Fintype.card V : ℝ) ^ 4 := by exact_mod_cast hN6
  set n : ℝ := (Fintype.card V : ℝ)
  have h8 : (8 : ℝ) ≤ max 8 t₀ := le_max_left _ _
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  -- `m` is the 60th root of `n`
  set m : ℝ := n ^ (((60 : ℕ) : ℝ)⁻¹)
  have hm0 : 0 ≤ m := Real.rpow_nonneg hn0 _
  have hmn : m ^ 60 = n := Real.rpow_inv_natCast_pow hn0 (by norm_num)
  have hmax : max 8 t₀ ≤ m := by
    by_contra hlt
    have hlt' : m < max 8 t₀ := lt_of_not_ge hlt
    have : m ^ 60 < max 8 t₀ ^ 60 := pow_lt_pow_left₀ hlt' hm0 (by norm_num)
    linarith
  have hm8 : (8 : ℝ) ≤ m := h8.trans hmax
  have hmpos : 0 < m := by linarith
  have hm1 : (1 : ℝ) ≤ m := by linarith
  -- the rate and the degree bound
  set q : ℝ := (m ^ 37)⁻¹
  have hqm : q * m ^ 37 = 1 := inv_mul_cancel₀ (pow_pos hmpos 37).ne'
  have hq0 : 0 < q := inv_pos.mpr (pow_pos hmpos 37)
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm1)
  have ht1 : (1 : ℝ) ≤ 3 * m ^ 3 := by nlinarith [one_le_pow₀ (n := 3) hm1]
  have ht : t₀ ≤ 3 * m ^ 3 := by
    have h1 : m ≤ m ^ 3 := le_self_pow₀ hm1 (by norm_num)
    have h2 : t₀ ≤ m := (le_max_right _ _).trans hmax
    linarith
  -- the powers of `m`
  have e1 : n ^ 2 * q ^ 3 = m ^ 9 := by
    calc n ^ 2 * q ^ 3 = m ^ 9 * (q * m ^ 37) ^ 3 := by rw [← hmn]; ring
      _ = m ^ 9 := by rw [hqm]; ring
  have e2 : n ^ 3 * q ^ 5 * m ^ 5 = 1 := by
    calc n ^ 3 * q ^ 5 * m ^ 5 = (q * m ^ 37) ^ 5 := by rw [← hmn]; ring
      _ = 1 := by rw [hqm]; ring
  have e3 : n ^ 4 * q ^ 6 = m ^ 18 := by
    calc n ^ 4 * q ^ 6 = m ^ 18 * (q * m ^ 37) ^ 6 := by rw [← hmn]; ring
      _ = m ^ 18 := by rw [hqm]; ring
  have e4 : q * n = m ^ 23 := by
    calc q * n = m ^ 23 * (q * m ^ 37) := by rw [← hmn]; ring
      _ = m ^ 23 := by rw [hqm]; ring
  have e5 : n ^ 3 * q ^ 4 = m ^ 32 := by
    calc n ^ 3 * q ^ 4 = m ^ 32 * (q * m ^ 37) ^ 4 := by rw [← hmn]; ring
      _ = m ^ 32 := by rw [hqm]; ring
  have hp5 : (32768 : ℝ) ≤ m ^ 5 := by
    calc (32768 : ℝ) = 8 ^ 5 := by norm_num
      _ ≤ m ^ 5 := pow_le_pow_left₀ (by norm_num) hm8 5
  have hp18 : (1 : ℝ) ≤ m ^ 18 := one_le_pow₀ hm1
  have hp9 : m ^ 9 ≤ m ^ 18 := pow_le_pow_right₀ hm1 (by norm_num)
  have e2' : n ^ 3 * q ^ 5 ≤ 1 := by
    have h0 : 0 ≤ n ^ 3 * q ^ 5 := by positivity
    have h1 := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ m ^ 5) h0
    linarith
  have hobst : 3 * n ^ 2 * q ^ 3 + 576 * n ^ 3 * q ^ 5 + 1296 * n ^ 4 * q ^ 6 ≤ q * n / 4 := by
    have h23 : m ^ 18 * 32768 ≤ m ^ 23 := by
      have := mul_le_mul_of_nonneg_left hp5 (by positivity : (0 : ℝ) ≤ m ^ 18)
      calc m ^ 18 * 32768 ≤ m ^ 18 * m ^ 5 := this
        _ = m ^ 23 := by ring
    have a0 : 3 * n ^ 2 * q ^ 3 = 3 * (n ^ 2 * q ^ 3) := by ring
    have a1 : 576 * n ^ 3 * q ^ 5 = 576 * (n ^ 3 * q ^ 5) := by ring
    have a2 : 1296 * n ^ 4 * q ^ 6 = 1296 * (n ^ 4 * q ^ 6) := by ring
    rw [a0, a1, a2, e1, e3, e4]
    linarith
  have hedge : 3 * n ^ 3 * q ^ 4 ≤ q * n / 4 * (3 * m ^ 3) ^ 3 := by
    have a1 : 3 * n ^ 3 * q ^ 4 = 3 * (n ^ 3 * q ^ 4) := by ring
    have a2 : m ^ 23 / 4 * (3 * m ^ 3) ^ 3 = 27 / 4 * m ^ 32 := by ring
    rw [a1, e5, e4, a2]
    linarith [pow_pos hmpos 32]
  obtain ⟨S, hST, hSE, hbound⟩ := exists_avoiding_of_sample h hc T E F₅ F₆ hT hE h5 h6 hlin
    hNT' hNE' hN5' hN6' hq0 hq1 ht ht1 hobst hedge
  -- the size
  have hlogt : 0 ≤ Real.log (3 * m ^ 3) := Real.log_nonneg ht1
  have hlogn : Real.log n = 60 * Real.log m := by
    rw [← hmn, Real.log_pow]
    norm_num
  have hlogm : 3 * Real.log m ≤ Real.log (3 * m ^ 3) := by
    have h1 : Real.log (m ^ 3) = 3 * Real.log m := by
      rw [Real.log_pow]
      norm_num
    rw [← h1]
    exact Real.log_le_log (pow_pos hmpos 3) (by linarith [pow_pos hmpos 3])
  have hbase : n * Real.log n ≤ (m ^ 20 * 3) ^ 3 * Real.log (3 * m ^ 3) := by
    have h1 : n * Real.log n = m ^ 60 * (20 * (3 * Real.log m)) := by
      rw [hlogn, hmn]
      ring
    have h2 : (m ^ 20 * 3) ^ 3 * Real.log (3 * m ^ 3) = m ^ 60 * (27 * Real.log (3 * m ^ 3)) := by
      ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hm0 60)
  have hnlog : 0 ≤ n * Real.log n := by
    rw [hlogn]
    exact mul_nonneg hn0 (by linarith [Real.log_nonneg hm1])
  have hroot : (n * Real.log n) ^ (1 / 3 : ℝ) ≤
      m ^ 20 * 3 * Real.log (3 * m ^ 3) ^ (1 / 3 : ℝ) := by
    have h1 : (n * Real.log n) ^ (1 / 3 : ℝ) ≤
        ((m ^ 20 * 3) ^ 3 * Real.log (3 * m ^ 3)) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow hnlog hbase (by norm_num)
    have h20 : 0 ≤ m ^ 20 * 3 := mul_nonneg (pow_nonneg hm0 20) (by norm_num)
    have h3 : (1 / 3 : ℝ) = (((3 : ℕ) : ℝ))⁻¹ := by norm_num
    have h2 : ((m ^ 20 * 3) ^ 3 * Real.log (3 * m ^ 3)) ^ (1 / 3 : ℝ) =
        m ^ 20 * 3 * Real.log (3 * m ^ 3) ^ (1 / 3 : ℝ) := by
      rw [Real.mul_rpow (pow_nonneg h20 3) hlogt, h3,
        Real.pow_rpow_inv_natCast h20 (by norm_num)]
    exact h1.trans (le_of_eq h2)
  have hfinal : c * (q * n / 2 / (3 * m ^ 3)) * Real.log (3 * m ^ 3) ^ (1 / 3 : ℝ) =
      c / 18 * (m ^ 20 * 3 * Real.log (3 * m ^ 3) ^ (1 / 3 : ℝ)) := by
    have h3 : m ^ 23 / 2 / (3 * m ^ 3) = m ^ 20 / 6 := by
      rw [div_div, div_eq_div_iff (mul_pos two_pos (mul_pos three_pos (pow_pos hmpos 3))).ne'
        (by norm_num)]
      ring
    rw [e4, h3]
    ring
  have hkey : c / 18 * (n * Real.log n) ^ (1 / 3 : ℝ) ≤
      c * (q * n / 2 / (3 * m ^ 3)) * Real.log (3 * m ^ 3) ^ (1 / 3 : ℝ) := by
    rw [hfinal]
    exact mul_le_mul_of_nonneg_left hroot (div_nonneg hc (by norm_num))
  exact ⟨S, hST, hSE, hkey.trans hbound⟩

end Sample

section Group

variable {G : Type u} [Group G] [DecidableEq G]

/-- The sets of four elements through the three elements of `T` that can be edges: the fourth
element is `q * r * p⁻¹`, `p⁻¹ * q * r` or `p * q * r⁻¹` for three elements `p, q, r` of
`T`. -/
def mulSidonQuads (T : Finset G) : Finset (Finset G) :=
  (T ×ˢ T ×ˢ T).biUnion fun p =>
    {insert (p.2.1 * p.2.2 * p.1⁻¹) T, insert (p.1⁻¹ * p.2.1 * p.2.2) T,
      insert (p.1 * p.2.1 * p.2.2⁻¹) T}

lemma card_mulSidonQuads_le {T : Finset G} (hT : #T ≤ 3) : #(mulSidonQuads T) ≤ 81 := by
  refine (Finset.card_biUnion_le_card_mul _ _ 3 fun p _ => Finset.card_le_three).trans ?_
  rw [Finset.card_product, Finset.card_product]
  have h := Nat.mul_le_mul hT (Nat.mul_le_mul hT hT)
  exact le_trans (Nat.mul_le_mul_right 3 h) (by norm_num)

variable [Fintype G]

variable (G) in
/-- The **edges**: sets of four elements `a, b, c, d` with `a * b = c * d`, the last one written
`c⁻¹ * a * b`. -/
def mulSidonEdges : Finset (Finset G) :=
  ((univ : Finset (G × G × G)).image fun p =>
    ({p.1, p.2.1, p.2.2, p.2.2⁻¹ * p.1 * p.2.1} : Finset G)).filter fun e => #e = 4

lemma mem_mulSidonEdges {e : Finset G} :
    e ∈ mulSidonEdges G ↔ #e = 4 ∧ ∃ a b c : G, e = {a, b, c, c⁻¹ * a * b} := by
  unfold mulSidonEdges
  constructor
  · intro h
    obtain ⟨himg, h4⟩ := Finset.mem_filter.mp h
    obtain ⟨p, -, hp⟩ := Finset.mem_image.mp himg
    exact ⟨h4, p.1, p.2.1, p.2.2, hp.symm⟩
  · rintro ⟨h4, a, b, c, he⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(a, b, c), mem_univ _, he.symm⟩, h4⟩

variable (G) in
/-- The **bad triples**: sets of three elements `a, c, d` with `a * a = c * d`, and sets of three
elements `a, b, c` with `a * b = c * a`. -/
def mulSidonTriples : Finset (Finset G) :=
  (((univ : Finset (G × G)).image fun p => ({p.1, p.2, p.2⁻¹ * p.1 * p.1} : Finset G)) ∪
    ((univ : Finset (G × G)).image fun p => ({p.1, p.2, p.1 * p.2 * p.1⁻¹} : Finset G))).filter
    fun A => #A = 3

/-- An edge through the three elements of `T` is one of the sets of `mulSidonQuads T`. -/
theorem mem_mulSidonQuads {e : Finset G} (he : e ∈ mulSidonEdges G) {T : Finset G} (hT : T ⊆ e)
    (hT3 : #T = 3) : e ∈ mulSidonQuads T := by
  obtain ⟨h4, a, b, c, he'⟩ := mem_mulSidonEdges.mp he
  obtain ⟨d, hd⟩ : ∃ d : G, d = c⁻¹ * a * b := ⟨_, rfl⟩
  rw [← hd] at he'
  have hrel : a * b = c * d := by rw [hd, mul_assoc, mul_inv_cancel_left]
  have h4' : #({a, b, c, d} : Finset G) = 4 := by rw [← he']; exact h4
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := ne_of_card_four h4'
  obtain ⟨x, -, hxe⟩ : ∃ x ∉ T, insert x T = e :=
    Finset.exists_eq_insert_iff.mpr ⟨hT, by rw [hT3, h4]⟩
  have hmemT : ∀ v : G, v ∈ e → v ≠ x → v ∈ T := fun v hv hvx => by
    rw [← hxe] at hv
    exact (Finset.mem_insert.mp hv).resolve_left hvx
  have hae : a ∈ e := by rw [he']; simp
  have hbe : b ∈ e := by rw [he']; simp
  have hce : c ∈ e := by rw [he']; simp
  have hde : d ∈ e := by rw [he']; simp
  have hx : x = a ∨ x = b ∨ x = c ∨ x = d := by
    have hxe' : x ∈ e := by rw [← hxe]; exact Finset.mem_insert_self _ _
    rw [he'] at hxe'
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hxe'
  unfold mulSidonQuads
  rw [Finset.mem_biUnion]
  rcases hx with hx | hx | hx | hx
  · have ha' : a = c * d * b⁻¹ := by rw [← hrel]; exact (mul_inv_cancel_right a b).symm
    have hE : e = insert (c * d * b⁻¹) T := by rw [← hxe, hx, ← ha']
    exact ⟨(b, c, d), Finset.mem_product.mpr ⟨hmemT b hbe fun h => hab (h.trans hx).symm,
      Finset.mem_product.mpr ⟨hmemT c hce fun h => hac (h.trans hx).symm,
        hmemT d hde fun h => had (h.trans hx).symm⟩⟩, Finset.mem_insert.mpr (Or.inl hE)⟩
  · have hb' : b = a⁻¹ * c * d := by
      rw [mul_assoc, ← hrel]
      exact (inv_mul_cancel_left a b).symm
    have hE : e = insert (a⁻¹ * c * d) T := by rw [← hxe, hx, ← hb']
    exact ⟨(a, c, d), Finset.mem_product.mpr ⟨hmemT a hae fun h => hab (h.trans hx),
      Finset.mem_product.mpr ⟨hmemT c hce fun h => hbc (h.trans hx).symm,
        hmemT d hde fun h => hbd (h.trans hx).symm⟩⟩,
      Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl hE)))⟩
  · have hc' : c = a * b * d⁻¹ := by rw [hrel]; exact (mul_inv_cancel_right c d).symm
    have hE : e = insert (a * b * d⁻¹) T := by rw [← hxe, hx, ← hc']
    exact ⟨(a, b, d), Finset.mem_product.mpr ⟨hmemT a hae fun h => hac (h.trans hx),
      Finset.mem_product.mpr ⟨hmemT b hbe fun h => hbc (h.trans hx),
        hmemT d hde fun h => hcd (h.trans hx).symm⟩⟩,
      Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
        (Or.inr (Finset.mem_singleton.mpr hE))))⟩
  · have hE : e = insert (c⁻¹ * a * b) T := by rw [← hxe, hx, ← hd]
    exact ⟨(c, a, b), Finset.mem_product.mpr ⟨hmemT c hce fun h => hcd (h.trans hx),
      Finset.mem_product.mpr ⟨hmemT a hae fun h => had (h.trans hx),
        hmemT b hbe fun h => hbd (h.trans hx)⟩⟩,
      Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl hE)))⟩

/-- A set that contains no bad triple and no edge is a Sidon set of the first kind in the sense
of Babai and Sós. -/
theorem isMulBabaiSosSidon_of_avoiding {S : Finset G} (hT : ∀ A ∈ mulSidonTriples G, ¬ A ⊆ S)
    (hE : ∀ e ∈ mulSidonEdges G, ¬ e ⊆ S) : S.IsMulBabaiSosSidon := by
  intro a ha b hb c hc d hd h
  by_cases hac : a = c
  · have h' : a * b = a * d := by rw [h, hac]
    exact Or.inl ⟨hac, mul_left_cancel h'⟩
  by_cases hbd : b = d
  · have h' : a * b = c * b := by rw [h, ← hbd]
    exact Or.inl ⟨mul_right_cancel h', hbd⟩
  by_cases had : a = d
  · by_cases hbc : b = c
    · exact Or.inr (Or.inl ⟨had, hbc⟩)
    · exfalso
      have hab : a ≠ b := fun h1 => hbd (h1.symm.trans had)
      have h' : a * b = c * a := by rw [h, ← had]
      have hc' : c = a * b * a⁻¹ := by rw [h']; exact (mul_inv_cancel_right c a).symm
      have hsub : ({a, b, a * b * a⁻¹} : Finset G) ⊆ S := by
        rw [← hc']
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hv | hv | hv <;> rw [hv] <;> assumption
      refine hT _ (Finset.mem_filter.mpr ⟨Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(a, b), mem_univ _, rfl⟩), ?_⟩) hsub
      rw [← hc']
      exact Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
  by_cases hbc : b = c
  · exfalso
    have hab : a ≠ b := fun h1 => hac (h1.trans hbc)
    have h' : a * b = b * d := by rw [h, ← hbc]
    have ha' : a = b * d * b⁻¹ := by rw [← h']; exact (mul_inv_cancel_right a b).symm
    have hsub : ({b, d, b * d * b⁻¹} : Finset G) ⊆ S := by
      rw [← ha']
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hv | hv | hv <;> rw [hv] <;> assumption
    refine hT _ (Finset.mem_filter.mpr ⟨Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(b, d), mem_univ _, rfl⟩), ?_⟩) hsub
    rw [← ha']
    exact Finset.card_eq_three.mpr ⟨b, d, a, hbd, fun h1 => hab h1.symm,
      fun h1 => had h1.symm, rfl⟩
  by_cases hab : a = b
  · by_cases hcd : c = d
    · exact Or.inr (Or.inr ⟨hab, hcd⟩)
    · exfalso
      have h' : a * a = c * d := by rw [← h, ← hab]
      have hd' : d = c⁻¹ * a * a := by
        rw [mul_assoc, h']
        exact (inv_mul_cancel_left c d).symm
      have hsub : ({a, c, c⁻¹ * a * a} : Finset G) ⊆ S := by
        rw [← hd']
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hv | hv | hv <;> rw [hv] <;> assumption
      refine hT _ (Finset.mem_filter.mpr ⟨Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(a, c), mem_univ _, rfl⟩), ?_⟩) hsub
      rw [← hd']
      exact Finset.card_eq_three.mpr ⟨a, c, d, hac, had, hcd, rfl⟩
  · by_cases hcd : c = d
    · exfalso
      have h' : c * c = a * b := by rw [h, ← hcd]
      have hb' : b = a⁻¹ * c * c := by
        rw [mul_assoc, h']
        exact (inv_mul_cancel_left a b).symm
      have hsub : ({c, a, a⁻¹ * c * c} : Finset G) ⊆ S := by
        rw [← hb']
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hv | hv | hv <;> rw [hv] <;> assumption
      refine hT _ (Finset.mem_filter.mpr ⟨Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(c, a), mem_univ _, rfl⟩), ?_⟩) hsub
      rw [← hb']
      exact Finset.card_eq_three.mpr ⟨c, a, b, fun h1 => hac h1.symm, fun h1 => hbc h1.symm,
        hab, rfl⟩
    · exfalso
      have hd' : d = c⁻¹ * a * b := by
        rw [mul_assoc, h]
        exact (inv_mul_cancel_left c d).symm
      have hsub : ({a, b, c, c⁻¹ * a * b} : Finset G) ⊆ S := by
        rw [← hd']
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hv | hv | hv | hv <;> rw [hv] <;> assumption
      refine hE _ (mem_mulSidonEdges.mpr ⟨?_, a, b, c, rfl⟩) hsub
      rw [← hd']
      exact card_four hab hac had hbc hbd hcd

lemma card_mulSidonTriples_le : #(mulSidonTriples G) ≤ 2 * Fintype.card G ^ 2 := by
  have h : ∀ f : G × G → Finset G,
      #((univ : Finset (G × G)).image f) ≤ Fintype.card G ^ 2 := fun f =>
    Finset.card_image_le.trans (le_of_eq (by rw [Finset.card_univ, Fintype.card_prod, sq]))
  refine (Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans ?_)
  exact (Nat.add_le_add (h _) (h _)).trans (le_of_eq (two_mul _).symm)

lemma card_mulSidonEdges_le : #(mulSidonEdges G) ≤ Fintype.card G ^ 3 := by
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (le_of_eq ?_))
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod]
  ring

variable (G) in
/-- Unions of two edges with three common elements, among which those with five elements. -/
def mulSidonFive : Finset (Finset G) :=
  ((mulSidonEdges G).biUnion fun e =>
    (e.powersetCard 3).biUnion fun T => (mulSidonQuads T).image fun f => e ∪ f).filter
    fun A => #A = 5

variable (G) in
/-- Unions of two edges with two common elements, among which those with six elements. -/
def mulSidonSix : Finset (Finset G) :=
  ((mulSidonEdges G).biUnion fun e =>
    (e ×ˢ e ×ˢ (univ : Finset G)).biUnion fun p =>
      (mulSidonQuads {p.1, p.2.1, p.2.2}).image fun f => e ∪ f).filter
    fun A => #A = 6

lemma card_mulSidonFive_le : #(mulSidonFive G) ≤ 324 * Fintype.card G ^ 3 := by
  have h1 : #(mulSidonFive G) ≤ #(mulSidonEdges G) * 324 := by
    refine (Finset.card_filter_le _ _).trans
      (Finset.card_biUnion_le_card_mul _ _ 324 fun e he => ?_)
    have h4 := (mem_mulSidonEdges.mp he).1
    have h43 : #(e.powersetCard 3) = Nat.choose 4 3 := by rw [Finset.card_powersetCard, h4]
    have hch : Nat.choose 4 3 = 4 := by decide
    refine (Finset.card_biUnion_le_card_mul _ _ 81 fun T hT =>
      Finset.card_image_le.trans
        (card_mulSidonQuads_le (le_of_eq (Finset.mem_powersetCard.mp hT).2))).trans
      (le_of_eq ?_)
    rw [h43, hch]
  have h2 := card_mulSidonEdges_le (G := G)
  calc #(mulSidonFive G) ≤ #(mulSidonEdges G) * 324 := h1
    _ ≤ Fintype.card G ^ 3 * 324 := Nat.mul_le_mul_right _ h2
    _ = 324 * Fintype.card G ^ 3 := by ring

lemma card_mulSidonSix_le : #(mulSidonSix G) ≤ 1296 * Fintype.card G ^ 4 := by
  have h1 : #(mulSidonSix G) ≤ #(mulSidonEdges G) * (1296 * Fintype.card G) := by
    refine (Finset.card_filter_le _ _).trans
      (Finset.card_biUnion_le_card_mul _ _ (1296 * Fintype.card G) fun e he => ?_)
    have h4 := (mem_mulSidonEdges.mp he).1
    have h16 : #(e ×ˢ e ×ˢ (univ : Finset G)) = 16 * Fintype.card G := by
      rw [Finset.card_product, Finset.card_product, h4, Finset.card_univ]
      ring
    refine (Finset.card_biUnion_le_card_mul _ _ 81 fun p _ =>
      Finset.card_image_le.trans (card_mulSidonQuads_le Finset.card_le_three)).trans
      (le_of_eq ?_)
    rw [h16]
    ring
  have h2 := card_mulSidonEdges_le (G := G)
  calc #(mulSidonSix G) ≤ #(mulSidonEdges G) * (1296 * Fintype.card G) := h1
    _ ≤ Fintype.card G ^ 3 * (1296 * Fintype.card G) := Nat.mul_le_mul_right _ h2
    _ = 1296 * Fintype.card G ^ 4 := by ring

/-- In a set that contains no union of two edges with five or six elements, two edges have at
most one common element. -/
theorem card_inter_le_one_of_mulAvoiding {X : Finset G}
    (h5 : ∀ A ∈ mulSidonFive G, ¬ A ⊆ X) (h6 : ∀ A ∈ mulSidonSix G, ¬ A ⊆ X)
    {e f : Finset G} (he : e ∈ mulSidonEdges G) (hf : f ∈ mulSidonEdges G) (heX : e ⊆ X)
    (hfX : f ⊆ X) (hne : e ≠ f) : #(e ∩ f) ≤ 1 := by
  by_contra hlt
  have h4e := (mem_mulSidonEdges.mp he).1
  have h4f := (mem_mulSidonEdges.mp hf).1
  have hU := Finset.card_union_add_card_inter e f
  have h3 : #(e ∩ f) ≤ 3 := by
    by_contra h
    have h1 : e ∩ f = e := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h2 : e ∩ f = f := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (h1.symm.trans h2)
  have hsub : e ∪ f ⊆ X := Finset.union_subset heX hfX
  rcases (by omega : #(e ∩ f) = 3 ∨ #(e ∩ f) = 2) with hI | hI
  · have hQ := mem_mulSidonQuads hf Finset.inter_subset_right hI
    exact h5 (e ∪ f) (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨e, he,
      Finset.mem_biUnion.mpr ⟨e ∩ f,
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hI⟩,
        Finset.mem_image.mpr ⟨f, hQ, rfl⟩⟩⟩, by omega⟩) hsub
  · obtain ⟨a, b, hab, hI'⟩ := Finset.card_eq_two.mp hI
    have ha : a ∈ e ∩ f := by rw [hI']; simp
    have hb : b ∈ e ∩ f := by rw [hI']; simp
    rw [Finset.mem_inter] at ha hb
    have h2 : #((f.erase a).erase b) = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb.2⟩),
        Finset.card_erase_of_mem ha.2, h4f]
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < #((f.erase a).erase b))
    rw [Finset.mem_erase, Finset.mem_erase] at hc
    have hac : a ≠ c := fun h => hc.2.1 h.symm
    have hbc : b ≠ c := fun h => hc.1 h.symm
    have hT3 : #({a, b, c} : Finset G) = 3 :=
      Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
    have hTf : ({a, b, c} : Finset G) ⊆ f := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hv | hv | hv <;> rw [hv]
      exacts [ha.2, hb.2, hc.2.2]
    have hQ := mem_mulSidonQuads hf hTf hT3
    refine h6 (e ∪ f) (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨e, he,
      Finset.mem_biUnion.mpr ⟨(a, b, c), ?_, Finset.mem_image.mpr ⟨f, hQ, rfl⟩⟩⟩,
      by omega⟩) hsub
    exact Finset.mem_product.mpr ⟨ha.1, Finset.mem_product.mpr ⟨hb.1, mem_univ _⟩⟩

/-- **A logarithm above the cube root in every finite group, given the theorem on sparse
hypergraphs.** If the hypothesis `SparseLinearIndep c t₀` holds with `c ≥ 0`, every finite group
of order `n ≥ (max 8 t₀) ^ 60` has a Sidon set `S` of the first kind in the sense of Babai and
Sós with `c / 18 * (n log n) ^ (1/3) ≤ |S|`. -/
theorem exists_isMulBabaiSosSidon_mul_log_le {c t₀ : ℝ} (h : SparseLinearIndep.{u} c t₀)
    (hc : 0 ≤ c) (hn : max 8 t₀ ^ 60 ≤ (Fintype.card G : ℝ)) :
    ∃ S : Finset G, S.IsMulBabaiSosSidon ∧
      c / 18 * ((Fintype.card G : ℝ) * Real.log (Fintype.card G)) ^ (1 / 3 : ℝ) ≤ #S := by
  obtain ⟨I, hIT, hIE, hI⟩ := exists_avoiding_mul_log_le h hc (mulSidonTriples G)
    (mulSidonEdges G) (mulSidonFive G) (mulSidonSix G)
    (fun A hA => (Finset.mem_filter.mp hA).2) (fun e he => (mem_mulSidonEdges.mp he).1)
    (fun A hA => (Finset.mem_filter.mp hA).2) (fun A hA => (Finset.mem_filter.mp hA).2)
    (fun X h5 h6 e he f hf heX hfX hne =>
      card_inter_le_one_of_mulAvoiding h5 h6 he hf heX hfX hne)
    (card_mulSidonTriples_le.trans (Nat.mul_le_mul_right _ (by norm_num)))
    (card_mulSidonEdges_le.trans
      ((le_of_eq (one_mul _).symm).trans (Nat.mul_le_mul_right _ (by norm_num))))
    (card_mulSidonFive_le.trans (Nat.mul_le_mul_right _ (by norm_num)))
    card_mulSidonSix_le hn
  exact ⟨I, isMulBabaiSosSidon_of_avoiding hIT hIE, hI⟩

end Group

end Finset
