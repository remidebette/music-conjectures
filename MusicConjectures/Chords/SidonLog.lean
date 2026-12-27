module

public import KnownResults.Combinatorics.Additive.BabaiSosSidon
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import PaperLib.Combinatorics.Hypergraph.Uniform

/-!
# A logarithm above the cube root, given a theorem on sparse hypergraphs

Every finite abelian group of order `n` has a Sidon set (a chord in which no interval occurs
twice; here in the sense of Babai and Sós, `Finset.IsBabaiSosSidon`) of about `n ^ (1/3)`
elements. This file proves that it has one of at least `c (n log n) ^ (1/3)` elements, **given**
one statement that is not proved here: a lower bound for the *independent sets* (sets of vertices
containing no edge) of a hypergraph with edges of 4 vertices, any two of them with at most one
common vertex, and few edges. That statement, `Finset.SparseLinearIndep`, is a hypothesis of the
theorems below, never an axiom.

* `Finset.SparseLinearIndep c t₀`: the hypothesis. In a hypergraph on `N` vertices with edges of
  4 vertices, two edges meeting in at most one vertex, and at most `N t ^ 3` edges, `t ≥ t₀`,
  there is an independent set of at least `c (N / t) (log t) ^ (1/3)` vertices.
* `Finset.exists_subset_avoiding`: the sampling step, for any two families of sets. A random
  subset, minus one element of each set of the first family that it contains, is on average
  large and contains few sets of the second family.
* `Finset.sidonEdges`, `Finset.sidonTriples`: what a Sidon set must avoid, four distinct elements
  that split into two pairs with the same sum, and three distinct elements `a, c, d` with
  `a + a = c + d`. `Finset.isBabaiSosSidon_of_avoiding`: a set containing none is a Sidon set.
* `Finset.mem_sidonQuads`: an edge through three elements is one of three sets, so three elements
  lie in at most three edges. The counts follow: `Finset.card_sidonTriples_le`,
  `Finset.card_sidonEdges_le`, `Finset.card_sidonFive_le`, `Finset.card_sidonSix_le`.
* `Finset.exists_isBabaiSosSidon_of_sample`: the theorem for a sampling rate `q` and a degree
  bound `t` that satisfy two inequalities.
* `Finset.exists_isBabaiSosSidon_mul_log_le`: for a group of order `n ≥ (max 5 t₀) ^ 60`, a Sidon
  set `S` with `c / 18 * (n log n) ^ (1/3) ≤ |S|`.

Nothing is used of the group beyond the counts: not its exponent, not its number of factors.

## The hypothesis

`SparseLinearIndep` bounds the number of edges, that is the average degree. The theorem of Duke,
Lefmann and Rödl bounds the largest degree by `t ^ 3`: that form is `Finset.SparseLinearIndepDeg`.
`Finset.SparseLinearIndepDeg.sparseLinearIndep` deduces the first from the second, by keeping the
half of the vertices that lie in the fewest edges, and
`Finset.exists_isBabaiSosSidon_mul_log_le_of_deg` is the theorem given the second, with
`c / 72`.

## Sources

* `notes/problems/green31-above-cube-root.md`, theorem 3 (the proof on paper).
* M. Ajtai, J. Komlós, E. Szemerédi, *A dense infinite Sidon sequence*, European J. Combin. 2
  (1981), 1–11: Theorem, p. 1 (the statement for the integers, and the idea of the proof).
* R. A. Duke, H. Lefmann, V. Rödl, *On uncrowded hypergraphs*, Random Structures Algorithms 6
  (1995), 209–212: Theorem 2, p. 210 (the hypothesis, with the largest degree).
* The weights of a random subset and their sums are PaperLib's,
  `TauCeti.UniformHypergraph.bernoulliWeight` and `sum_bernoulliWeight_superset`
  (`PaperLib/Combinatorics/Hypergraph/Uniform.lean`, AI-written and agent-reviewed).
-/

@[expose] public section

open TauCeti.UniformHypergraph

namespace Finset

universe u

/-- **The hypothesis on sparse hypergraphs.** For every hypergraph with vertex set `X`, whose
edges have 4 vertices, any two of them at most one common vertex, and with at most
`|X| * t ^ 3` edges for some `t ≥ t₀`, there is a set `I ⊆ X` containing no edge with
`c * (|X| / t) * (log t) ^ (1/3) ≤ |I|`. -/
def SparseLinearIndep (c t₀ : ℝ) : Prop :=
  ∀ (V : Type u) [DecidableEq V] (X : Finset V) (E : Finset (Finset V)) (t : ℝ), t₀ ≤ t →
    (∀ e ∈ E, #e = 4 ∧ e ⊆ X) → (∀ e ∈ E, ∀ f ∈ E, e ≠ f → #(e ∩ f) ≤ 1) →
    (#E : ℝ) ≤ #X * t ^ 3 →
    ∃ I : Finset V, I ⊆ X ∧ (∀ e ∈ E, ¬ e ⊆ I) ∧
      c * ((#X : ℝ) / t) * Real.log t ^ (1 / 3 : ℝ) ≤ #I

/-- **The theorem on sparse hypergraphs, with the largest degree** (Duke, Lefmann and Rödl,
Theorem 2, p. 210, for edges of 4 vertices). For every hypergraph with vertex set `X`, whose
edges have 4 vertices, any two of them at most one common vertex, and in which every vertex lies
in at most `t ^ 3` edges for some `t ≥ t₀`, there is a set `I ⊆ X` containing no edge with
`c * (|X| / t) * (log t) ^ (1/3) ≤ |I|`. -/
def SparseLinearIndepDeg (c t₀ : ℝ) : Prop :=
  ∀ (V : Type u) [DecidableEq V] (X : Finset V) (E : Finset (Finset V)) (t : ℝ), t₀ ≤ t →
    (∀ e ∈ E, #e = 4 ∧ e ⊆ X) → (∀ e ∈ E, ∀ f ∈ E, e ≠ f → #(e ∩ f) ≤ 1) →
    (∀ v ∈ X, (#(E.filter (v ∈ ·)) : ℝ) ≤ t ^ 3) →
    ∃ I : Finset V, I ⊆ X ∧ (∀ e ∈ E, ¬ e ⊆ I) ∧
      c * ((#X : ℝ) / t) * Real.log t ^ (1 / 3 : ℝ) ≤ #I

section Degree

variable {V : Type u} [DecidableEq V]

/-- The degrees of a hypergraph with edges of 4 vertices add up to 4 times its number of
edges. -/
private lemma sum_card_filter_mem (X : Finset V) (E : Finset (Finset V))
    (hE : ∀ e ∈ E, #e = 4 ∧ e ⊆ X) : ∑ v ∈ X, #(E.filter (v ∈ ·)) = 4 * #E := by
  have h1 : ∑ v ∈ X, #(E.filter (v ∈ ·)) = ∑ e ∈ E, #(X.filter (· ∈ e)) := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [h1, Finset.sum_const_nat (m := 4), mul_comm]
  intro e he
  have h2 : X.filter (· ∈ e) = e := by
    ext v
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(hE e he).2 h, h⟩⟩
  rw [h2]
  exact (hE e he).1

/-- **From the largest degree to the number of edges.** A hypergraph with at most `|X| * t ^ 3`
edges of 4 vertices has at least half of its vertices in at most `(2 t) ^ 3` edges each: the
theorem with the largest degree, applied to these vertices and the edges among them, gives the
form with the number of edges, with a quarter of the constant. -/
theorem SparseLinearIndepDeg.sparseLinearIndep {c t₀ : ℝ} (h : SparseLinearIndepDeg.{u} c t₀)
    (hc : 0 ≤ c) (ht₀ : 1 ≤ t₀) : SparseLinearIndep.{u} (c / 4) t₀ := by
  intro V _ X E t ht hE hlin hcard
  have ht1 : 1 ≤ t := ht₀.trans ht
  have ht0 : 0 < t := by linarith
  have h2t : 0 < 2 * t := by linarith
  -- the vertices of small degree, and the others
  obtain ⟨X', hX'⟩ : ∃ X' : Finset V,
      X' = X.filter (fun v => (#(E.filter (v ∈ ·)) : ℝ) ≤ (2 * t) ^ 3) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset V,
      B = X.filter (fun v => ¬ (#(E.filter (v ∈ ·)) : ℝ) ≤ (2 * t) ^ 3) := ⟨_, rfl⟩
  have hX'X : X' ⊆ X := by
    rw [hX']
    exact Finset.filter_subset _ _
  have hsplit : #X' + #B = #X := by
    rw [hX', hB]
    exact Finset.card_filter_add_card_filter_not _
  have hsum : (∑ v ∈ X, (#(E.filter (v ∈ ·)) : ℝ)) = 4 * (#E : ℝ) := by
    have h1 := sum_card_filter_mem X E hE
    have h2 : ((∑ v ∈ X, #(E.filter (v ∈ ·)) : ℕ) : ℝ) = ((4 * #E : ℕ) : ℝ) := by rw [h1]
    push_cast at h2
    exact h2
  have hBsum : (#B : ℝ) * (2 * t) ^ 3 ≤ ∑ v ∈ X, (#(E.filter (v ∈ ·)) : ℝ) := by
    calc (#B : ℝ) * (2 * t) ^ 3 = ∑ _v ∈ B, (2 * t) ^ 3 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ B, (#(E.filter (v ∈ ·)) : ℝ) := by
          refine Finset.sum_le_sum fun v hv => ?_
          rw [hB] at hv
          exact le_of_lt (not_le.mp (Finset.mem_filter.mp hv).2)
      _ ≤ ∑ v ∈ X, (#(E.filter (v ∈ ·)) : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.cast_nonneg _
          rw [hB]
          exact Finset.filter_subset _ _
  have hB2 : (#B : ℝ) ≤ #X / 2 := by
    have h8 : (2 * t) ^ 3 = 8 * t ^ 3 := by ring
    rw [hsum, h8] at hBsum
    have h1 : (#B : ℝ) * (8 * t ^ 3) ≤ (#X / 2 : ℝ) * (8 * t ^ 3) := by linarith
    exact le_of_mul_le_mul_right h1 (by positivity : (0 : ℝ) < 8 * t ^ 3)
  have hX'2 : (#X : ℝ) / 2 ≤ #X' := by
    have h1 : ((#X' + #B : ℕ) : ℝ) = (#X : ℝ) := by rw [hsplit]
    rw [Nat.cast_add] at h1
    linarith
  -- the theorem with the largest degree, on these vertices
  obtain ⟨I, hIX', hind, hI⟩ := h V X' (E.filter (· ⊆ X')) (2 * t) (by linarith)
    (fun e he => ⟨(hE e (Finset.mem_filter.mp he).1).1, (Finset.mem_filter.mp he).2⟩)
    (fun e he f hf hef => hlin e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1 hef)
    (fun v hv => by
      have h1 : #((E.filter (· ⊆ X')).filter (v ∈ ·)) ≤ #(E.filter (v ∈ ·)) :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      have h2 : (#(E.filter (v ∈ ·)) : ℝ) ≤ (2 * t) ^ 3 := by
        rw [hX'] at hv
        exact (Finset.mem_filter.mp hv).2
      exact (Nat.cast_le.mpr h1).trans h2)
  refine ⟨I, hIX'.trans hX'X, fun e he hsub =>
    hind e (Finset.mem_filter.mpr ⟨he, hsub.trans hIX'⟩) hsub, ?_⟩
  have hL0 : 0 ≤ Real.log t ^ (1 / 3 : ℝ) := Real.rpow_nonneg (Real.log_nonneg ht1) _
  have hLL : Real.log t ^ (1 / 3 : ℝ) ≤ Real.log (2 * t) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (Real.log_nonneg ht1)
      ((Real.log_le_log_iff ht0 h2t).mpr (by linarith)) (by norm_num)
  have hdiv : (#X : ℝ) / 2 / (2 * t) ≤ (#X' : ℝ) / (2 * t) :=
    div_le_div_of_nonneg_right hX'2 h2t.le
  have hn : 0 ≤ c * ((#X' : ℝ) / (2 * t)) :=
    mul_nonneg hc (div_nonneg (Nat.cast_nonneg _) h2t.le)
  calc c / 4 * ((#X : ℝ) / t) * Real.log t ^ (1 / 3 : ℝ)
      = c * ((#X : ℝ) / 2 / (2 * t)) * Real.log t ^ (1 / 3 : ℝ) := by ring
    _ ≤ c * ((#X' : ℝ) / (2 * t)) * Real.log t ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv hc) hL0
    _ ≤ c * ((#X' : ℝ) / (2 * t)) * Real.log (2 * t) ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hLL hn
    _ ≤ #I := hI

end Degree

section Sampling

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The average, over a random subset `Q`, of the number of sets of a family that `Q` contains. -/
private lemma sum_bernoulliWeight_mul_card_filter (F : Finset (Finset V)) (q : ℝ) :
    (∑ Q : Finset V, bernoulliWeight q Q * (#(F.filter (· ⊆ Q)) : ℝ)) = ∑ A ∈ F, q ^ #A := by
  have h1 : ∀ Q : Finset V,
      (#(F.filter (· ⊆ Q)) : ℝ) = ∑ A ∈ F, if A ⊆ Q then (1 : ℝ) else 0 := fun Q => by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← sum_bernoulliWeight_superset A q, Finset.sum_filter]
  refine Finset.sum_congr rfl fun Q _ => ?_
  split_ifs <;> simp

/-- Some subset does at least as well as the average. -/
private lemma exists_le_of_bernoulliWeight {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (f : Finset V → ℝ) : ∃ Q₀ : Finset V, (∑ Q : Finset V, bernoulliWeight q Q * f Q) ≤ f Q₀ := by
  obtain ⟨Q₀, -, hmax⟩ := Finset.exists_max_image (univ : Finset (Finset V)) f ⟨∅, mem_univ _⟩
  refine ⟨Q₀, ?_⟩
  calc (∑ Q : Finset V, bernoulliWeight q Q * f Q)
      ≤ ∑ Q : Finset V, bernoulliWeight q Q * f Q₀ :=
        Finset.sum_le_sum fun Q _ =>
          mul_le_mul_of_nonneg_left (hmax Q (mem_univ Q)) (bernoulliWeight_nonneg hq0 hq1 Q)
    _ = f Q₀ := by rw [← Finset.sum_mul, sum_bernoulliWeight_eq_one, one_mul]

/-- **The sampling step.** Let `F` be a family of nonempty sets to avoid and `E` a family of sets
to keep few. For a rate `q` in `[0, 1]` and a weight `w ≥ 0` there is a set `X` containing no set
of `F` with
`q |V| - ∑ A ∈ F, q ^ |A| - w ∑ e ∈ E, q ^ |e| ≤ |X| - w * (number of sets of E inside X)`. -/
theorem exists_subset_avoiding (F E : Finset (Finset V)) (hF : ∀ A ∈ F, A.Nonempty) {q w : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hw : 0 ≤ w) :
    ∃ X : Finset V, (∀ A ∈ F, ¬ A ⊆ X) ∧
      q * (Fintype.card V : ℝ) - ∑ A ∈ F, q ^ #A - (∑ e ∈ E, q ^ #e) * w ≤
        (#X : ℝ) - (#(E.filter (· ⊆ X)) : ℝ) * w := by
  obtain ⟨Q₀, hQ₀⟩ := exists_le_of_bernoulliWeight hq0 hq1 fun Q : Finset V =>
    (#Q : ℝ) - (#(F.filter (· ⊆ Q)) : ℝ) - (#(E.filter (· ⊆ Q)) : ℝ) * w
  have hexp : (∑ Q : Finset V, bernoulliWeight q Q *
      ((#Q : ℝ) - (#(F.filter (· ⊆ Q)) : ℝ) - (#(E.filter (· ⊆ Q)) : ℝ) * w)) =
      q * (Fintype.card V : ℝ) - ∑ A ∈ F, q ^ #A - (∑ e ∈ E, q ^ #e) * w := by
    have h2 : ∀ Q : Finset V, bernoulliWeight q Q *
        ((#Q : ℝ) - (#(F.filter (· ⊆ Q)) : ℝ) - (#(E.filter (· ⊆ Q)) : ℝ) * w) =
        bernoulliWeight q Q * (#Q : ℝ) - bernoulliWeight q Q * (#(F.filter (· ⊆ Q)) : ℝ) -
          bernoulliWeight q Q * (#(E.filter (· ⊆ Q)) : ℝ) * w := fun Q => by ring
    simp_rw [h2]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_bernoulliWeight_mul_card, sum_bernoulliWeight_mul_card_filter,
      sum_bernoulliWeight_mul_card_filter]
  have hQ₀' : q * (Fintype.card V : ℝ) - ∑ A ∈ F, q ^ #A - (∑ e ∈ E, q ^ #e) * w ≤
      (#Q₀ : ℝ) - (#(F.filter (· ⊆ Q₀)) : ℝ) - (#(E.filter (· ⊆ Q₀)) : ℝ) * w :=
    le_of_eq_of_le hexp.symm hQ₀
  -- one element of each set of `F` inside `Q₀`
  let g : Finset V → Finset V := fun A => if h : A.Nonempty then {h.choose} else ∅
  have hg : ∀ A, #(g A) ≤ 1 := fun A => by
    dsimp only [g]
    split_ifs <;> simp
  let D : Finset V := (F.filter (· ⊆ Q₀)).biUnion g
  have hD : #D ≤ #(F.filter (· ⊆ Q₀)) :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun A _ => hg A).trans (by simp))
  refine ⟨Q₀ \ D, fun A hA hsub => ?_, ?_⟩
  · have hAQ : A ⊆ Q₀ := hsub.trans Finset.sdiff_subset
    have hne : A.Nonempty := hF A hA
    have hmem : hne.choose ∈ D := by
      refine Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hAQ⟩, ?_⟩
      simp only [g, hne, ↓reduceDIte, Finset.mem_singleton]
    exact (Finset.mem_sdiff.mp (hsub hne.choose_spec)).2 hmem
  · have h1 := Finset.le_card_sdiff D Q₀
    have h2 : #Q₀ ≤ #(Q₀ \ D) + #(F.filter (· ⊆ Q₀)) := by omega
    have h3 : (#Q₀ : ℝ) ≤ (#(Q₀ \ D) : ℝ) + (#(F.filter (· ⊆ Q₀)) : ℝ) := by exact_mod_cast h2
    have h4 : #(E.filter (· ⊆ Q₀ \ D)) ≤ #(E.filter (· ⊆ Q₀)) :=
      Finset.card_le_card fun e he => by
        rw [Finset.mem_filter] at he ⊢
        exact ⟨he.1, he.2.trans Finset.sdiff_subset⟩
    have h5 : (#(E.filter (· ⊆ Q₀ \ D)) : ℝ) * w ≤ (#(E.filter (· ⊆ Q₀)) : ℝ) * w :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h4) hw
    linarith

end Sampling

section Sets

variable {V : Type*}

private lemma sum_pow_card_le {F : Finset (Finset V)} {k N : ℕ} (hk : ∀ A ∈ F, #A = k)
    (hN : #F ≤ N) {q : ℝ} (hq0 : 0 ≤ q) : ∑ A ∈ F, q ^ #A ≤ (N : ℝ) * q ^ k := by
  have h1 : ∑ A ∈ F, q ^ #A = ∑ _A ∈ F, q ^ k :=
    Finset.sum_congr rfl fun A hA => by rw [hk A hA]
  rw [h1, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (pow_nonneg hq0 k)

variable [DecidableEq V]

private lemma sum_union_le_add {F₁ F₂ : Finset (Finset V)} {q : ℝ} (hq0 : 0 ≤ q) :
    ∑ A ∈ F₁ ∪ F₂, q ^ #A ≤ ∑ A ∈ F₁, q ^ #A + ∑ A ∈ F₂, q ^ #A := by
  have h := Finset.sum_union_inter (s₁ := F₁) (s₂ := F₂) (f := fun A : Finset V => q ^ #A)
  have h0 : 0 ≤ ∑ A ∈ F₁ ∩ F₂, q ^ #A := Finset.sum_nonneg fun A _ => pow_nonneg hq0 _
  linarith

private lemma card_four {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : #({a, b, c, d} : Finset V) = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]

/-- A set of four elements with three of them named. -/
private lemma eq_insert_of_card_four {e : Finset V} (h4 : #e = 4) {a b c : V} (ha : a ∈ e)
    (hb : b ∈ e) (hc : c ∈ e) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ e = {a, b, c, d} := by
  have hb' : b ∈ e.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hc' : c ∈ (e.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, hc⟩⟩
  have h1 : #(((e.erase a).erase b).erase c) = 1 := by
    rw [Finset.card_erase_of_mem hc', Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha,
      h4]
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp h1
  have hx : ∀ x, (x ≠ c ∧ x ≠ b ∧ x ≠ a ∧ x ∈ e) ↔ x = d := fun x => by
    have := Finset.ext_iff.mp hd x
    simpa only [Finset.mem_erase, Finset.mem_singleton] using this
  have hdd := (hx d).mpr rfl
  refine ⟨d, hdd.2.2.1, hdd.2.1, hdd.1, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hxe
    by_cases h1 : x = a
    · exact Or.inl h1
    by_cases h2 : x = b
    · exact Or.inr (Or.inl h2)
    by_cases h3 : x = c
    · exact Or.inr (Or.inr (Or.inl h3))
    exact Or.inr (Or.inr (Or.inr ((hx x).mp ⟨h3, h2, h1, hxe⟩)))
  · rintro (h | h | h | h) <;> rw [h]
    exacts [ha, hb, hc, hdd.2.2.2]

end Sets

section Group

variable {G : Type u} [AddCommGroup G]

private lemma eq_of_add_self {p r s : G} (hs : p + p = s) (h : s = p + r) : p = r :=
  add_left_cancel (hs.trans h)

private lemma eq_sub_of_eq_add {p r d : G} (h : p = r + d) : d = p - r := by
  rw [h]
  abel

/-- Among four elements, a pair whose double sum is the sum of all four gives the fourth element
from the other three. -/
private lemma fourth_of_pair (a b c d : G) {x y : G} (hxy : x ≠ y)
    (hx : x = a ∨ x = b ∨ x = c ∨ x = d) (hy : y = a ∨ y = b ∨ y = c ∨ y = d)
    (hs : x + y + (x + y) = a + b + c + d) :
    d = a + b - c ∨ d = a + c - b ∨ d = b + c - a := by
  rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
    rw [hx, hy] at hs hxy
  · exact absurd rfl hxy
  · have h' : a + b = c + d := eq_of_add_self hs (by abel)
    exact Or.inl (eq_sub_of_eq_add h')
  · have h' : a + c = b + d := eq_of_add_self hs (by abel)
    exact Or.inr (Or.inl (eq_sub_of_eq_add h'))
  · have h' : a + d = b + c := eq_of_add_self hs (by abel)
    exact Or.inr (Or.inr (eq_sub_of_eq_add h'.symm))
  · have h' : b + a = c + d := eq_of_add_self hs (by abel)
    exact Or.inl (eq_sub_of_eq_add ((add_comm a b).trans h'))
  · exact absurd rfl hxy
  · have h' : b + c = a + d := eq_of_add_self hs (by abel)
    exact Or.inr (Or.inr (eq_sub_of_eq_add h'))
  · have h' : b + d = a + c := eq_of_add_self hs (by abel)
    exact Or.inr (Or.inl (eq_sub_of_eq_add h'.symm))
  · have h' : c + a = b + d := eq_of_add_self hs (by abel)
    exact Or.inr (Or.inl (eq_sub_of_eq_add ((add_comm a c).trans h')))
  · have h' : c + b = a + d := eq_of_add_self hs (by abel)
    exact Or.inr (Or.inr (eq_sub_of_eq_add ((add_comm b c).trans h')))
  · exact absurd rfl hxy
  · have h' : c + d = a + b := eq_of_add_self hs (by abel)
    exact Or.inl (eq_sub_of_eq_add h'.symm)
  · have h' : d + a = b + c := eq_of_add_self hs (by abel)
    exact Or.inr (Or.inr (eq_sub_of_eq_add (h'.symm.trans (add_comm d a))))
  · have h' : d + b = a + c := eq_of_add_self hs (by abel)
    exact Or.inr (Or.inl (eq_sub_of_eq_add (h'.symm.trans (add_comm d b))))
  · have h' : d + c = a + b := eq_of_add_self hs (by abel)
    exact Or.inl (eq_sub_of_eq_add (h'.symm.trans (add_comm d c)))
  · exact absurd rfl hxy

variable [DecidableEq G]

/-- The three sets of four elements through `a, b, c` that can be edges. -/
def sidonQuads (a b c : G) : Finset (Finset G) :=
  {{a, b, c, a + b - c}, {a, b, c, a + c - b}, {a, b, c, b + c - a}}

lemma card_sidonQuads_le (a b c : G) : #(sidonQuads a b c) ≤ 3 :=
  Finset.card_le_three

private lemma sum_four {a b c d : G} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : ∑ v ∈ ({a, b, c, d} : Finset G), v = a + b + c + d := by
  rw [Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_pair hcd]
  abel

variable [Fintype G]

variable (G) in
/-- The **edges**: sets of four elements holding a pair whose sum is the sum of the other pair
(said without naming the other pair: twice the sum of the pair is the sum of the four). -/
def sidonEdges : Finset (Finset G) :=
  ((univ : Finset G).powersetCard 4).filter fun e =>
    ∃ x ∈ e, ∃ y ∈ e, x ≠ y ∧ x + y + (x + y) = ∑ v ∈ e, v

lemma mem_sidonEdges {e : Finset G} :
    e ∈ sidonEdges G ↔ #e = 4 ∧ ∃ x ∈ e, ∃ y ∈ e, x ≠ y ∧ x + y + (x + y) = ∑ v ∈ e, v := by
  simp only [sidonEdges, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]

variable (G) in
/-- The **bad triples**: sets of three elements `a, c, d` with `a + a = c + d`. -/
def sidonTriples : Finset (Finset G) :=
  ((univ : Finset (G × G)).image fun p => ({p.1, p.2, p.1 + p.1 - p.2} : Finset G)).filter
    fun A => #A = 3

/-- An edge through three elements is one of three sets. -/
theorem mem_sidonQuads {e : Finset G} (he : e ∈ sidonEdges G) {a b c : G} (ha : a ∈ e)
    (hb : b ∈ e) (hc : c ∈ e) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    e ∈ sidonQuads a b c := by
  obtain ⟨h4, x, hx, y, hy, hxy, hs⟩ := mem_sidonEdges.mp he
  obtain ⟨d, hda, hdb, hdc, hed⟩ := eq_insert_of_card_four h4 ha hb hc hab hac hbc
  rw [hed] at hx hy hs
  rw [sum_four hab hac hda.symm hbc hdb.symm hdc.symm] at hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  simp only [sidonQuads, Finset.mem_insert, Finset.mem_singleton]
  rw [hed]
  rcases fourth_of_pair a b c d hxy hx hy hs with h | h | h
  · exact Or.inl (by rw [← h])
  · exact Or.inr (Or.inl (by rw [← h]))
  · exact Or.inr (Or.inr (by rw [← h]))

/-- A set that contains no bad triple and no edge is a Sidon set in the sense of Babai and
Sós. -/
theorem isBabaiSosSidon_of_avoiding {S : Finset G} (hT : ∀ A ∈ sidonTriples G, ¬ A ⊆ S)
    (hE : ∀ e ∈ sidonEdges G, ¬ e ⊆ S) : S.IsBabaiSosSidon := by
  intro a ha b hb c hc d hd h
  by_cases hac : a = c
  · have h' : a + b = a + d := by rw [h, hac]
    exact Or.inl ⟨hac, add_left_cancel h'⟩
  by_cases had : a = d
  · refine Or.inr (Or.inl ⟨had, ?_⟩)
    have h' : a + b = a + c := by rw [h, add_comm c d, ← had]
    exact add_left_cancel h'
  by_cases hbc : b = c
  · refine Or.inr (Or.inl ⟨?_, hbc⟩)
    have h' : a + b = d + b := by rw [h, add_comm c d, ← hbc]
    exact add_right_cancel h'
  by_cases hbd : b = d
  · refine Or.inl ⟨?_, hbd⟩
    have h' : a + b = c + b := by rw [h, ← hbd]
    exact add_right_cancel h'
  by_cases hab : a = b
  · by_cases hcd : c = d
    · exact Or.inr (Or.inr ⟨hab, hcd⟩)
    · exfalso
      have h' : a + a = c + d := by rw [← h, ← hab]
      have hd' : d = a + a - c := eq_sub_of_eq_add h'
      have hsub : ({a, c, a + a - c} : Finset G) ⊆ S := by
        rw [← hd']
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hv | hv | hv <;> rw [hv] <;> assumption
      refine hT _ (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(a, c), mem_univ _, rfl⟩, ?_⟩) hsub
      rw [← hd']
      exact Finset.card_eq_three.mpr ⟨a, c, d, hac, had, hcd, rfl⟩
  · by_cases hcd : c = d
    · exfalso
      have h' : c + c = a + b := by rw [h, ← hcd]
      have hb' : b = c + c - a := eq_sub_of_eq_add h'
      have hsub : ({c, a, c + c - a} : Finset G) ⊆ S := by
        rw [← hb']
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hv | hv | hv <;> rw [hv] <;> assumption
      refine hT _ (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(c, a), mem_univ _, rfl⟩, ?_⟩) hsub
      rw [← hb']
      exact Finset.card_eq_three.mpr ⟨c, a, b, fun h => hac h.symm, fun h => hbc h.symm, hab, rfl⟩
    · exfalso
      have hsub : ({a, b, c, d} : Finset G) ⊆ S := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hv | hv | hv | hv <;> rw [hv] <;> assumption
      refine hE _ (mem_sidonEdges.mpr ⟨card_four hab hac had hbc hbd hcd, a, by simp, b, by simp,
        hab, ?_⟩) hsub
      rw [sum_four hab hac had hbc hbd hcd, add_assoc (a + b) c d, ← h]

lemma card_sidonTriples_le : #(sidonTriples G) ≤ Fintype.card G ^ 2 := by
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (le_of_eq ?_))
  rw [Finset.card_univ, Fintype.card_prod, sq]

lemma card_sidonEdges_le : #(sidonEdges G) ≤ 3 * Fintype.card G ^ 3 := by
  have hsub : sidonEdges G ⊆
      (univ : Finset (G × G × G)).biUnion fun p => sidonQuads p.1 p.2.1 p.2.2 := by
    intro e he
    have h4 := (mem_sidonEdges.mp he).1
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp (by omega : 2 < #e)
    exact Finset.mem_biUnion.mpr ⟨(a, b, c), mem_univ _, mem_sidonQuads he ha hb hc hab hac hbc⟩
  refine (Finset.card_le_card hsub).trans
    ((Finset.card_biUnion_le_card_mul _ _ 3 fun p _ => card_sidonQuads_le _ _ _).trans
      (le_of_eq ?_))
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod]
  ring

variable (G) in
/-- Unions of two edges with three common elements, among which those with five elements. -/
def sidonFive : Finset (Finset G) :=
  ((sidonEdges G).biUnion fun e =>
    (e ×ˢ e ×ˢ e).biUnion fun p => (sidonQuads p.1 p.2.1 p.2.2).image fun f => e ∪ f).filter
    fun A => #A = 5

variable (G) in
/-- Unions of two edges with two common elements, among which those with six elements. -/
def sidonSix : Finset (Finset G) :=
  ((sidonEdges G).biUnion fun e =>
    (e ×ˢ e ×ˢ (univ : Finset G)).biUnion fun p =>
      (sidonQuads p.1 p.2.1 p.2.2).image fun f => e ∪ f).filter
    fun A => #A = 6

lemma card_sidonFive_le : #(sidonFive G) ≤ 576 * Fintype.card G ^ 3 := by
  have h1 : #(sidonFive G) ≤ #(sidonEdges G) * 192 := by
    refine (Finset.card_filter_le _ _).trans
      (Finset.card_biUnion_le_card_mul _ _ 192 fun e he => ?_)
    have h4 := (mem_sidonEdges.mp he).1
    have h64 : #(e ×ˢ e ×ˢ e) = 64 := by rw [Finset.card_product, Finset.card_product, h4]
    refine (Finset.card_biUnion_le_card_mul _ _ 3 fun p _ =>
      Finset.card_image_le.trans (card_sidonQuads_le _ _ _)).trans (le_of_eq ?_)
    rw [h64]
  have h2 := card_sidonEdges_le (G := G)
  calc #(sidonFive G) ≤ #(sidonEdges G) * 192 := h1
    _ ≤ 3 * Fintype.card G ^ 3 * 192 := Nat.mul_le_mul_right _ h2
    _ = 576 * Fintype.card G ^ 3 := by ring

lemma card_sidonSix_le : #(sidonSix G) ≤ 144 * Fintype.card G ^ 4 := by
  have h1 : #(sidonSix G) ≤ #(sidonEdges G) * (48 * Fintype.card G) := by
    refine (Finset.card_filter_le _ _).trans
      (Finset.card_biUnion_le_card_mul _ _ (48 * Fintype.card G) fun e he => ?_)
    have h4 := (mem_sidonEdges.mp he).1
    have h16 : #(e ×ˢ e ×ˢ (univ : Finset G)) = 16 * Fintype.card G := by
      rw [Finset.card_product, Finset.card_product, h4, Finset.card_univ]
      ring
    refine (Finset.card_biUnion_le_card_mul _ _ 3 fun p _ =>
      Finset.card_image_le.trans (card_sidonQuads_le _ _ _)).trans (le_of_eq ?_)
    rw [h16]
    ring
  have h2 := card_sidonEdges_le (G := G)
  calc #(sidonSix G) ≤ #(sidonEdges G) * (48 * Fintype.card G) := h1
    _ ≤ 3 * Fintype.card G ^ 3 * (48 * Fintype.card G) := Nat.mul_le_mul_right _ h2
    _ = 144 * Fintype.card G ^ 4 := by ring

/-- In a set that contains no union of two edges with five or six elements, two edges have at
most one common element. -/
theorem card_inter_le_one_of_avoiding {X : Finset G} (h5 : ∀ A ∈ sidonFive G, ¬ A ⊆ X)
    (h6 : ∀ A ∈ sidonSix G, ¬ A ⊆ X) {e f : Finset G} (he : e ∈ sidonEdges G)
    (hf : f ∈ sidonEdges G) (heX : e ⊆ X) (hfX : f ⊆ X) (hne : e ≠ f) : #(e ∩ f) ≤ 1 := by
  by_contra hlt
  have h4e := (mem_sidonEdges.mp he).1
  have h4f := (mem_sidonEdges.mp hf).1
  have hU := Finset.card_union_add_card_inter e f
  have h3 : #(e ∩ f) ≤ 3 := by
    by_contra h
    have h1 : e ∩ f = e := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h2 : e ∩ f = f := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (h1.symm.trans h2)
  have hsub : e ∪ f ⊆ X := Finset.union_subset heX hfX
  rcases (by omega : #(e ∩ f) = 3 ∨ #(e ∩ f) = 2) with hI | hI
  · obtain ⟨a, b, c, hab, hac, hbc, hI'⟩ := Finset.card_eq_three.mp hI
    have ha : a ∈ e ∩ f := by rw [hI']; simp
    have hb : b ∈ e ∩ f := by rw [hI']; simp
    have hc : c ∈ e ∩ f := by rw [hI']; simp
    rw [Finset.mem_inter] at ha hb hc
    have hQ := mem_sidonQuads hf ha.2 hb.2 hc.2 hab hac hbc
    refine h5 (e ∪ f) (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨e, he,
      Finset.mem_biUnion.mpr ⟨(a, b, c), ?_, Finset.mem_image.mpr ⟨f, hQ, rfl⟩⟩⟩, by omega⟩) hsub
    exact Finset.mem_product.mpr ⟨ha.1, Finset.mem_product.mpr ⟨hb.1, hc.1⟩⟩
  · obtain ⟨a, b, hab, hI'⟩ := Finset.card_eq_two.mp hI
    have ha : a ∈ e ∩ f := by rw [hI']; simp
    have hb : b ∈ e ∩ f := by rw [hI']; simp
    rw [Finset.mem_inter] at ha hb
    have h2 : #((f.erase a).erase b) = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb.2⟩),
        Finset.card_erase_of_mem ha.2, h4f]
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < #((f.erase a).erase b))
    rw [Finset.mem_erase, Finset.mem_erase] at hc
    have hQ := mem_sidonQuads hf ha.2 hb.2 hc.2.2 hab (fun h => hc.2.1 h.symm)
      (fun h => hc.1 h.symm)
    refine h6 (e ∪ f) (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨e, he,
      Finset.mem_biUnion.mpr ⟨(a, b, c), ?_, Finset.mem_image.mpr ⟨f, hQ, rfl⟩⟩⟩, by omega⟩) hsub
    exact Finset.mem_product.mpr ⟨ha.1, Finset.mem_product.mpr ⟨hb.1, mem_univ _⟩⟩

/-- **The theorem for a given sampling rate.** Let `n` be the order of `G`, `q` a rate in
`(0, 1]` and `t ≥ max t₀ 1` with
`n ^ 2 q ^ 3 + 576 n ^ 3 q ^ 5 + 144 n ^ 4 q ^ 6 ≤ q n / 4` (few bad triples and few pairs of
edges with two common elements, against a sample of `q n` elements) and
`3 n ^ 3 q ^ 4 ≤ (q n / 4) t ^ 3` (few edges). Given the hypothesis on sparse hypergraphs, `G`
has a Sidon set of at least `c ((q n / 2) / t) (log t) ^ (1/3)` elements. -/
theorem exists_isBabaiSosSidon_of_sample {c t₀ : ℝ} (h : SparseLinearIndep.{u} c t₀)
    (hc : 0 ≤ c) {q t : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (ht : t₀ ≤ t) (ht1 : 1 ≤ t)
    (hobst : (Fintype.card G : ℝ) ^ 2 * q ^ 3 + 576 * (Fintype.card G : ℝ) ^ 3 * q ^ 5 +
      144 * (Fintype.card G : ℝ) ^ 4 * q ^ 6 ≤ q * (Fintype.card G : ℝ) / 4)
    (hedge : 3 * (Fintype.card G : ℝ) ^ 3 * q ^ 4 ≤ q * (Fintype.card G : ℝ) / 4 * t ^ 3) :
    ∃ S : Finset G, S.IsBabaiSosSidon ∧
      c * (q * (Fintype.card G : ℝ) / 2 / t) * Real.log t ^ (1 / 3 : ℝ) ≤ #S := by
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht1
  have ht3 : 0 < t ^ 3 := pow_pos ht0 3
  -- the families
  have hTne : ∀ A ∈ sidonTriples G, A.Nonempty := fun A hA =>
    Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hA).2]; norm_num)
  have h5ne : ∀ A ∈ sidonFive G, A.Nonempty := fun A hA =>
    Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hA).2]; norm_num)
  have h6ne : ∀ A ∈ sidonSix G, A.Nonempty := fun A hA =>
    Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hA).2]; norm_num)
  have hFne : ∀ A ∈ sidonTriples G ∪ sidonFive G ∪ sidonSix G, A.Nonempty := fun A hA => by
    rcases Finset.mem_union.mp hA with hA | hA
    · rcases Finset.mem_union.mp hA with hA | hA
      · exact hTne A hA
      · exact h5ne A hA
    · exact h6ne A hA
  obtain ⟨X, hXF, hX⟩ := exists_subset_avoiding (sidonTriples G ∪ sidonFive G ∪ sidonSix G)
    (sidonEdges G) hFne hq0.le hq1 (inv_nonneg.mpr ht3.le)
  -- the averages
  have hsT : ∑ A ∈ sidonTriples G, q ^ #A ≤ ((Fintype.card G ^ 2 : ℕ) : ℝ) * q ^ 3 :=
    sum_pow_card_le (fun A hA => (Finset.mem_filter.mp hA).2) card_sidonTriples_le hq0.le
  have hs5 : ∑ A ∈ sidonFive G, q ^ #A ≤ ((576 * Fintype.card G ^ 3 : ℕ) : ℝ) * q ^ 5 :=
    sum_pow_card_le (fun A hA => (Finset.mem_filter.mp hA).2) card_sidonFive_le hq0.le
  have hs6 : ∑ A ∈ sidonSix G, q ^ #A ≤ ((144 * Fintype.card G ^ 4 : ℕ) : ℝ) * q ^ 6 :=
    sum_pow_card_le (fun A hA => (Finset.mem_filter.mp hA).2) card_sidonSix_le hq0.le
  have hsE : ∑ e ∈ sidonEdges G, q ^ #e ≤ ((3 * Fintype.card G ^ 3 : ℕ) : ℝ) * q ^ 4 :=
    sum_pow_card_le (fun e he => (mem_sidonEdges.mp he).1) card_sidonEdges_le hq0.le
  push_cast at hsT hs5 hs6 hsE
  have hsF : ∑ A ∈ sidonTriples G ∪ sidonFive G ∪ sidonSix G, q ^ #A ≤
      q * (Fintype.card G : ℝ) / 4 := by
    have h1 := sum_union_le_add (F₁ := sidonTriples G ∪ sidonFive G) (F₂ := sidonSix G) hq0.le
    have h2 := sum_union_le_add (F₁ := sidonTriples G) (F₂ := sidonFive G) hq0.le
    linarith
  have hsE' : (∑ e ∈ sidonEdges G, q ^ #e) * (t ^ 3)⁻¹ ≤ q * (Fintype.card G : ℝ) / 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ ht3]
    linarith
  -- the sample
  set N : ℝ := (#X : ℝ)
  set M : ℝ := (#((sidonEdges G).filter (· ⊆ X)) : ℝ)
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hMt : 0 ≤ M * (t ^ 3)⁻¹ := mul_nonneg hM0 (inv_nonneg.mpr ht3.le)
  have hNge : q * (Fintype.card G : ℝ) / 2 ≤ N := by linarith
  have hMle : M ≤ N * t ^ 3 := by
    have hqn : 0 ≤ q * (Fintype.card G : ℝ) := mul_nonneg hq0.le (Nat.cast_nonneg _)
    have h1 : M * (t ^ 3)⁻¹ ≤ N := by linarith
    have h2 : M * (t ^ 3)⁻¹ * t ^ 3 ≤ N * t ^ 3 := mul_le_mul_of_nonneg_right h1 ht3.le
    rwa [mul_assoc, inv_mul_cancel₀ ht3.ne', mul_one] at h2
  -- the hypergraph inside the sample
  have hX5 : ∀ A ∈ sidonFive G, ¬ A ⊆ X := fun A hA =>
    hXF A (Finset.mem_union_left _ (Finset.mem_union_right _ hA))
  have hX6 : ∀ A ∈ sidonSix G, ¬ A ⊆ X := fun A hA => hXF A (Finset.mem_union_right _ hA)
  have hXT : ∀ A ∈ sidonTriples G, ¬ A ⊆ X := fun A hA =>
    hXF A (Finset.mem_union_left _ (Finset.mem_union_left _ hA))
  obtain ⟨I, hIX, hIE, hI⟩ := h G X ((sidonEdges G).filter (· ⊆ X)) t ht
    (fun e he => ⟨(mem_sidonEdges.mp (Finset.mem_filter.mp he).1).1, (Finset.mem_filter.mp he).2⟩)
    (fun e he f hf hne => card_inter_le_one_of_avoiding hX5 hX6 (Finset.mem_filter.mp he).1
      (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2 hne)
    hMle
  refine ⟨I, isBabaiSosSidon_of_avoiding (fun A hA hsub => hXT A hA (hsub.trans hIX))
    (fun e he hsub => hIE e (Finset.mem_filter.mpr ⟨he, hsub.trans hIX⟩) hsub), le_trans ?_ hI⟩
  have hL : 0 ≤ Real.log t ^ (1 / 3 : ℝ) := Real.rpow_nonneg (Real.log_nonneg ht1) _
  have hdiv : q * (Fintype.card G : ℝ) / 2 / t ≤ N / t := by gcongr
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv hc) hL

/-- **A logarithm above the cube root, given the theorem on sparse hypergraphs.** If the
hypothesis `SparseLinearIndep c t₀` holds with `c ≥ 0`, every finite abelian group of order
`n ≥ (max 5 t₀) ^ 60` has a Sidon set `S` in the sense of Babai and Sós with
`c / 18 * (n log n) ^ (1/3) ≤ |S|`. The proof samples at the rate `n ^ (-37/60)`. -/
theorem exists_isBabaiSosSidon_mul_log_le {c t₀ : ℝ} (h : SparseLinearIndep.{u} c t₀)
    (hc : 0 ≤ c) (hn : max 5 t₀ ^ 60 ≤ (Fintype.card G : ℝ)) :
    ∃ S : Finset G, S.IsBabaiSosSidon ∧
      c / 18 * ((Fintype.card G : ℝ) * Real.log (Fintype.card G)) ^ (1 / 3 : ℝ) ≤ #S := by
  set n : ℝ := (Fintype.card G : ℝ)
  have h5 : (5 : ℝ) ≤ max 5 t₀ := le_max_left _ _
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  -- `m` is the 60th root of `n`
  set m : ℝ := n ^ (((60 : ℕ) : ℝ)⁻¹)
  have hm0 : 0 ≤ m := Real.rpow_nonneg hn0 _
  have hmn : m ^ 60 = n := Real.rpow_inv_natCast_pow hn0 (by norm_num)
  have hmax : max 5 t₀ ≤ m := by
    by_contra hlt
    have hlt' : m < max 5 t₀ := lt_of_not_ge hlt
    have : m ^ 60 < max 5 t₀ ^ 60 := pow_lt_pow_left₀ hlt' hm0 (by norm_num)
    linarith
  have hm5 : (5 : ℝ) ≤ m := h5.trans hmax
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
  have hp5 : (3125 : ℝ) ≤ m ^ 5 := by
    calc (3125 : ℝ) = 5 ^ 5 := by norm_num
      _ ≤ m ^ 5 := pow_le_pow_left₀ (by norm_num) hm5 5
  have hp18 : (1 : ℝ) ≤ m ^ 18 := one_le_pow₀ hm1
  have hp9 : m ^ 9 ≤ m ^ 18 := pow_le_pow_right₀ hm1 (by norm_num)
  have e2' : n ^ 3 * q ^ 5 ≤ 1 := by
    have h0 : 0 ≤ n ^ 3 * q ^ 5 := by positivity
    have h1 := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ m ^ 5) h0
    linarith
  have hobst : n ^ 2 * q ^ 3 + 576 * n ^ 3 * q ^ 5 + 144 * n ^ 4 * q ^ 6 ≤ q * n / 4 := by
    have h23 : m ^ 18 * 3125 ≤ m ^ 23 := by
      have := mul_le_mul_of_nonneg_left hp5 (by positivity : (0 : ℝ) ≤ m ^ 18)
      calc m ^ 18 * 3125 ≤ m ^ 18 * m ^ 5 := this
        _ = m ^ 23 := by ring
    have a1 : 576 * n ^ 3 * q ^ 5 = 576 * (n ^ 3 * q ^ 5) := by ring
    have a2 : 144 * n ^ 4 * q ^ 6 = 144 * (n ^ 4 * q ^ 6) := by ring
    rw [a1, a2, e1, e3, e4]
    linarith
  have hedge : 3 * n ^ 3 * q ^ 4 ≤ q * n / 4 * (3 * m ^ 3) ^ 3 := by
    have a1 : 3 * n ^ 3 * q ^ 4 = 3 * (n ^ 3 * q ^ 4) := by ring
    have a2 : m ^ 23 / 4 * (3 * m ^ 3) ^ 3 = 27 / 4 * m ^ 32 := by ring
    rw [a1, e5, e4, a2]
    linarith [pow_pos hmpos 32]
  obtain ⟨S, hS, hbound⟩ := exists_isBabaiSosSidon_of_sample h hc hq0 hq1 ht ht1 hobst hedge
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
  exact ⟨S, hS, hkey.trans hbound⟩

/-- **A logarithm above the cube root, given the theorem of Duke, Lefmann and Rödl.** If the
theorem with the largest degree, `SparseLinearIndepDeg c t₀`, holds with `c ≥ 0` and `t₀ ≥ 1`,
every finite abelian group of order `n ≥ (max 5 t₀) ^ 60` has a Sidon set `S` in the sense of
Babai and Sós with `c / 72 * (n log n) ^ (1/3) ≤ |S|`. -/
theorem exists_isBabaiSosSidon_mul_log_le_of_deg {c t₀ : ℝ} (h : SparseLinearIndepDeg.{u} c t₀)
    (hc : 0 ≤ c) (ht₀ : 1 ≤ t₀) (hn : max 5 t₀ ^ 60 ≤ (Fintype.card G : ℝ)) :
    ∃ S : Finset G, S.IsBabaiSosSidon ∧
      c / 72 * ((Fintype.card G : ℝ) * Real.log (Fintype.card G)) ^ (1 / 3 : ℝ) ≤ #S := by
  obtain ⟨S, hS, hb⟩ := exists_isBabaiSosSidon_mul_log_le (h.sparseLinearIndep hc ht₀)
    (div_nonneg hc (by norm_num)) hn
  have h72 : c / 72 = c / 4 / 18 := by ring
  rw [h72]
  exact ⟨S, hS, hb⟩

end Group

end Finset
