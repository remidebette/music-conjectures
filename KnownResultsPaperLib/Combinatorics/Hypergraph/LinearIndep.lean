module

public import KnownResultsPaperLib.Combinatorics.Hypergraph.LocallySparseIndep

/-!
# Independent sets of linear hypergraphs with edges of 4 vertices

A hypergraph with vertex set `X`, edges of 4 vertices, any two of them with at most one common
vertex, and at most `t³` edges through each vertex, `t ≥ 16⁴`, has an independent set of at
least `(1 / (2304 e)) * (|X| / t) * (log t) ^ (1/3)` vertices
(`SparseHypergraph.exists_subset_card_ge_of_linear`). This is Theorem 2 of Duke, Lefmann and
Rödl for edges of 4 vertices, with a constant.

The proof takes a random part of the vertices at the rate `1 / (2 s³)`, `s = t ^ (1/4)`: a
linear hypergraph with degrees at most `D` has at most `16 n D²` cycles of length 3, each on 9
vertices, so the part can be chosen with no such cycle, at least `n / (4 s³)` vertices and few
edges; after the vertices of degree more than `s³` are left out, the theorem for hypergraphs
with no 3-cycle (`IsLocallySparse.exists_indepSets_card_ge`) applies with `s` in place of `t`.

The theorems on a finite type are carried to a finite set of vertices in any type through the
subtype (`pull`).

## Sources

* R. Duke, H. Lefmann, V. Rödl, *On uncrowded hypergraphs*, Random Structures & Algorithms 6
  (1995), 209–212: Theorem 2, p. 210.
* J. Verstraëte, C. Wilson, *Independent sets in hypergraphs*, arXiv:2409.19908: the last step
  of the proof of Theorem 1, p. 9 (from no 3-cycle to linear, by a random part).
* `notes/problems/green31-hypergraph-theorem.md`, "The second sampling".
-/

@[expose] public section

open Finset

namespace SparseHypergraph

section Subtype

variable {V : Type*} [DecidableEq V] {X : Finset V} {E : Finset (Finset V)}

/-- The hypergraph on the subtype of the vertices in `X`. -/
def pull (X : Finset V) (E : Finset (Finset V)) : Finset (Finset X) :=
  E.image fun e => e.subtype (· ∈ X)

lemma mem_pull {e' : Finset X} : e' ∈ pull X E ↔ ∃ e ∈ E, e.subtype (· ∈ X) = e' :=
  Finset.mem_image

lemma card_subtype_of_subset {e : Finset V} (h : e ⊆ X) : #(e.subtype (· ∈ X)) = #e := by
  rw [Finset.card_subtype, Finset.filter_true_of_mem fun x hx => h hx]

lemma card_subtype_le (e : Finset V) : #(e.subtype (· ∈ X)) ≤ #e := by
  rw [Finset.card_subtype]
  exact Finset.card_filter_le _ _

lemma subtype_inter (e f : Finset V) :
    e.subtype (· ∈ X) ∩ f.subtype (· ∈ X) = (e ∩ f).subtype (· ∈ X) := by
  ext w
  simp only [Finset.mem_inter, Finset.mem_subtype]

lemma card_eq_of_mem_pull (h4 : ∀ e ∈ E, #e = 4) (hEX : ∀ e ∈ E, e ⊆ X) :
    ∀ e' ∈ pull X E, #e' = 4 := by
  intro e' he'
  obtain ⟨e, he, rfl⟩ := mem_pull.mp he'
  rw [card_subtype_of_subset (hEX e he)]
  exact h4 e he

lemma card_inter_le_of_mem_pull (hlin : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → #(e ∩ f) ≤ 1) :
    ∀ e' ∈ pull X E, ∀ f' ∈ pull X E, e' ≠ f' → #(e' ∩ f') ≤ 1 := by
  intro e' he' f' hf' hne
  obtain ⟨e, he, rfl⟩ := mem_pull.mp he'
  obtain ⟨f, hf, rfl⟩ := mem_pull.mp hf'
  have hef : e ≠ f := fun h => hne (by rw [h])
  rw [subtype_inter]
  exact (card_subtype_le _).trans (hlin e he f hf hef)

/-- The degrees do not grow. -/
lemma card_filter_pull_le (w : X) :
    #((pull X E).filter (w ∈ ·)) ≤ #(E.filter ((w : V) ∈ ·)) := by
  have hsub : (pull X E).filter (w ∈ ·) ⊆
      (E.filter ((w : V) ∈ ·)).image fun e => e.subtype (· ∈ X) := by
    intro e' he'
    rw [Finset.mem_filter] at he'
    obtain ⟨e, he, rfl⟩ := mem_pull.mp he'.1
    exact Finset.mem_image.mpr
      ⟨e, Finset.mem_filter.mpr ⟨he, Finset.mem_subtype.mp he'.2⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

lemma isLocallySparse_pull (hE : IsLocallySparse E) (hEX : ∀ e ∈ E, e ⊆ X) :
    IsLocallySparse (pull X E) where
  card_eq := card_eq_of_mem_pull hE.card_eq hEX
  inter_le := card_inter_le_of_mem_pull hE.inter_le
  no_cycle := by
    intro e' he' f' hf' g' hg' hef hfg hge a ha b hb c hc hab hbc hca
    obtain ⟨e, he, rfl⟩ := mem_pull.mp he'
    obtain ⟨f, hf, rfl⟩ := mem_pull.mp hf'
    obtain ⟨g, hg, rfl⟩ := mem_pull.mp hg'
    rw [Finset.mem_inter, Finset.mem_subtype, Finset.mem_subtype] at ha hb hc
    exact hE.no_cycle e he f hf g hg (fun h => hef (by rw [h])) (fun h => hfg (by rw [h]))
      (fun h => hge (by rw [h])) a (Finset.mem_inter.mpr ha) b (Finset.mem_inter.mpr hb)
      c (Finset.mem_inter.mpr hc) (fun h => hab (Subtype.ext h)) (fun h => hbc (Subtype.ext h))
      (fun h => hca (Subtype.ext h))

/-- An independent set of the hypergraph on the subtype gives one inside `X`, of the same
size. -/
lemma exists_subset_of_pull {r : ℝ} (h : ∃ I' ∈ indepSets (pull X E), r ≤ (#I' : ℝ)) :
    ∃ I : Finset V, I ⊆ X ∧ (∀ e ∈ E, ¬ e ⊆ I) ∧ r ≤ #I := by
  obtain ⟨I', hI', hr⟩ := h
  refine ⟨I'.image Subtype.val, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hx
    exact w.2
  · intro e he hsub
    refine mem_indepSets.mp hI' (e.subtype (· ∈ X)) (mem_pull.mpr ⟨e, he, rfl⟩) fun w hw => ?_
    obtain ⟨w', hw', hww⟩ := Finset.mem_image.mp (hsub (Finset.mem_subtype.mp hw))
    have hw'w : w' = w := Subtype.ext hww
    rw [← hw'w]
    exact hw'
  · rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact hr

/-- **Independent sets of a hypergraph with no 3-cycle, on a set of vertices.** A linear
hypergraph with vertex set `X`, edges of 4 vertices, no 3-cycle and at most `t ^ 3` edges
through each vertex, `t ≥ 16`, has an independent set `I ⊆ X` with
`(1 / (288 e)) * (|X| / t) * (log t) ^ (1/3) ≤ |I|`. -/
theorem IsLocallySparse.exists_subset_card_ge (hE : IsLocallySparse E) (X : Finset V)
    (hEX : ∀ e ∈ E, e ⊆ X) {t : ℝ} (ht : 16 ≤ t)
    (hdeg : ∀ v ∈ X, (#(E.filter (v ∈ ·)) : ℝ) ≤ t ^ 3) :
    ∃ I : Finset V, I ⊆ X ∧ (∀ e ∈ E, ¬ e ⊆ I) ∧
      1 / (288 * Real.exp 1) * ((#X : ℝ) / t) * Real.log t ^ (1 / 3 : ℝ) ≤ #I := by
  have hdeg' : ∀ w : X, (#((SparseHypergraph.pull X E).filter (w ∈ ·)) : ℝ) ≤ t ^ 3 :=
    fun w => (Nat.cast_le.mpr (card_filter_pull_le w)).trans (hdeg w w.2)
  obtain ⟨I', hI', hc⟩ := (isLocallySparse_pull hE hEX).exists_indepSets_card_ge ht hdeg'
  rw [Fintype.card_coe] at hc
  exact exists_subset_of_pull ⟨I', hI', hc⟩

end Subtype

section Triangles

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)}

/-- Three edges that form a cycle of length 3: they are different, and there are different
vertices `a ∈ e ∩ f`, `b ∈ f ∩ g`, `c ∈ g ∩ e`. -/
def IsTriangle (e f g : Finset V) : Prop :=
  e ≠ f ∧ f ≠ g ∧ g ≠ e ∧
    ∃ a ∈ e ∩ f, ∃ b ∈ f ∩ g, ∃ c ∈ g ∩ e, a ≠ b ∧ b ≠ c ∧ c ≠ a

open Classical in
/-- The vertex sets of the cycles of length 3. -/
noncomputable def triangleSets (E : Finset (Finset V)) : Finset (Finset V) :=
  ((E ×ˢ E ×ˢ E).filter fun p => IsTriangle p.1 p.2.1 p.2.2).image
    fun p => p.1 ∪ p.2.1 ∪ p.2.2

lemma mem_triangleSets {A : Finset V} : A ∈ triangleSets E ↔
    ∃ e ∈ E, ∃ f ∈ E, ∃ g ∈ E, IsTriangle e f g ∧ e ∪ f ∪ g = A := by
  classical
  unfold triangleSets
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product] at hp
    exact ⟨p.1, hp.1.1, p.2.1, hp.1.2.1, p.2.2, hp.1.2.2, hp.2, rfl⟩
  · rintro ⟨e, he, f, hf, g, hg, htri, rfl⟩
    exact Finset.mem_image.mpr ⟨(e, f, g), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨he, Finset.mem_product.mpr ⟨hf, hg⟩⟩, htri⟩, rfl⟩

/-- In a linear hypergraph, two edges with two common vertices are equal. -/
lemma eq_of_mem_of_card_inter_le (hlin : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → #(e ∩ f) ≤ 1)
    {e f : Finset V} (he : e ∈ E) (hf : f ∈ E) {x y : V} (hxy : x ≠ y) (hxe : x ∈ e)
    (hye : y ∈ e) (hxf : x ∈ f) (hyf : y ∈ f) : e = f := by
  by_contra hne
  have h1 := hlin e he f hf hne
  have h2 : #({x, y} : Finset V) ≤ #(e ∩ f) := Finset.card_le_card fun z hz => by
    rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hxe, hxf⟩
    · exact Finset.mem_inter.mpr ⟨hye, hyf⟩
  rw [Finset.card_pair hxy] at h2
  omega

/-- **A cycle of length 3 of a linear hypergraph with edges of 4 vertices has 9 vertices.** -/
theorem card_union_of_isTriangle (h4 : ∀ e ∈ E, #e = 4)
    (hlin : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → #(e ∩ f) ≤ 1) {e f g : Finset V} (he : e ∈ E)
    (hf : f ∈ E) (hg : g ∈ E) (h : IsTriangle e f g) : #(e ∪ f ∪ g) = 9 := by
  obtain ⟨hef, hfg, hge, a, ha, b, hb, c, hc, -, hbc, -⟩ := h
  have h1 : #(e ∩ f) = 1 :=
    le_antisymm (hlin e he f hf hef) (Finset.card_pos.mpr ⟨a, ha⟩)
  have h2 : #(f ∩ g) = 1 :=
    le_antisymm (hlin f hf g hg hfg) (Finset.card_pos.mpr ⟨b, hb⟩)
  have h3 : #(g ∩ e) = 1 :=
    le_antisymm (hlin g hg e he hge) (Finset.card_pos.mpr ⟨c, hc⟩)
  have h3' : #(e ∩ g) = 1 := by
    rw [Finset.inter_comm]
    exact h3
  have u1 := Finset.card_union_add_card_inter e f
  have u2 := Finset.card_union_add_card_inter (e ∪ f) g
  have u3 := Finset.card_union_add_card_inter (e ∩ g) (f ∩ g)
  have hempty : (e ∩ g) ∩ (f ∩ g) = ∅ := by
    refine Finset.not_nonempty_iff_eq_empty.mp fun ⟨x, hx⟩ => ?_
    rw [Finset.mem_inter] at hx
    have hxc : x = c := Finset.card_le_one.mp h3.le x
      (by rw [Finset.inter_comm]; exact hx.1) c hc
    have hxb : x = b := Finset.card_le_one.mp h2.le x hx.2 b hb
    exact hbc (hxb.symm.trans hxc)
  rw [Finset.union_inter_distrib_right] at u2
  rw [hempty, Finset.card_empty] at u3
  have e4 := h4 e he
  have f4 := h4 f hf
  have g4 := h4 g hg
  omega

/-- The sets `e ∪ f ∪ g` for the edges `g` through `b` and `c`. -/
def triangleCover₅ (E : Finset (Finset V)) (e f : Finset V) (c b : V) : Finset (Finset V) :=
  (E.filter fun g => b ∈ g ∧ c ∈ g).image fun g => e ∪ f ∪ g

/-- The sets `e ∪ f ∪ g` for `b ≠ c` in `f` and the edges `g` through `b` and `c`. -/
def triangleCover₄ (E : Finset (Finset V)) (e : Finset V) (c : V) (f : Finset V) :
    Finset (Finset V) :=
  (f.erase c).biUnion (triangleCover₅ E e f c)

/-- The same for all the edges `f` through `a`. -/
def triangleCover₃ (E : Finset (Finset V)) (e : Finset V) (a c : V) : Finset (Finset V) :=
  (E.filter (a ∈ ·)).biUnion (triangleCover₄ E e c)

/-- The same for all the vertices `c` of `e`. -/
def triangleCover₂ (E : Finset (Finset V)) (e : Finset V) (a : V) : Finset (Finset V) :=
  e.biUnion (triangleCover₃ E e a)

/-- The same for all the vertices `a` of `e`. -/
def triangleCover₁ (E : Finset (Finset V)) (e : Finset V) : Finset (Finset V) :=
  e.biUnion (triangleCover₂ E e)

/-- **The number of cycles of length 3.** In a linear hypergraph with edges of 4 vertices and
at most `D` edges through each vertex, the cycles of length 3 have at most `64 |E| D` vertex
sets. -/
theorem card_triangleSets_le (h4 : ∀ e ∈ E, #e = 4)
    (hlin : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → #(e ∩ f) ≤ 1) {D : ℕ}
    (hD : ∀ v : V, #(E.filter (v ∈ ·)) ≤ D) :
    #(triangleSets E) ≤ #E * (4 * (4 * (D * 4))) := by
  have hsub : triangleSets E ⊆ E.biUnion (triangleCover₁ E) := by
    intro A hA
    obtain ⟨e, he, f, hf, g, hg, ⟨-, -, -, a, ha, b, hb, c, hc, -, hbc, -⟩, rfl⟩ :=
      mem_triangleSets.mp hA
    rw [Finset.mem_inter] at ha hb hc
    refine Finset.mem_biUnion.mpr ⟨e, he, ?_⟩
    unfold triangleCover₁
    refine Finset.mem_biUnion.mpr ⟨a, ha.1, ?_⟩
    unfold triangleCover₂
    refine Finset.mem_biUnion.mpr ⟨c, hc.2, ?_⟩
    unfold triangleCover₃
    refine Finset.mem_biUnion.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, ha.2⟩, ?_⟩
    unfold triangleCover₄
    refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_erase.mpr ⟨hbc, hb.1⟩, ?_⟩
    unfold triangleCover₅
    exact Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨hg, hb.2, hc.1⟩, rfl⟩
  have L5 : ∀ (e f : Finset V) (c : V), ∀ b ∈ f.erase c, #(triangleCover₅ E e f c b) ≤ 1 := by
    intro e f c b hb
    unfold triangleCover₅
    refine Finset.card_image_le.trans (Finset.card_le_one.mpr fun g hg g' hg' => ?_)
    rw [Finset.mem_filter] at hg hg'
    exact eq_of_mem_of_card_inter_le hlin hg.1 hg'.1 (Finset.mem_erase.mp hb).1 hg.2.1 hg.2.2
      hg'.2.1 hg'.2.2
  have L4 : ∀ (e : Finset V) (c : V), ∀ f ∈ E, #(triangleCover₄ E e c f) ≤ 4 := by
    intro e c f hf
    unfold triangleCover₄
    have h1 := Finset.card_biUnion_le_card_mul (f.erase c) (triangleCover₅ E e f c) 1
      (L5 e f c)
    have h2 := Finset.card_erase_le (s := f) (a := c)
    have h3 := h4 f hf
    omega
  have L3 : ∀ (e : Finset V) (a c : V), #(triangleCover₃ E e a c) ≤ D * 4 := by
    intro e a c
    unfold triangleCover₃
    exact (Finset.card_biUnion_le_card_mul _ _ 4
      fun f hf => L4 e c f (Finset.mem_filter.mp hf).1).trans (Nat.mul_le_mul_right 4 (hD a))
  have L2 : ∀ e ∈ E, ∀ a : V, #(triangleCover₂ E e a) ≤ 4 * (D * 4) := by
    intro e he a
    unfold triangleCover₂
    have h1 := Finset.card_biUnion_le_card_mul e (triangleCover₃ E e a) (D * 4)
      fun c _ => L3 e a c
    rw [h4 e he] at h1
    exact h1
  have L1 : ∀ e ∈ E, #(triangleCover₁ E e) ≤ 4 * (4 * (D * 4)) := by
    intro e he
    unfold triangleCover₁
    have h1 := Finset.card_biUnion_le_card_mul e (triangleCover₂ E e) (4 * (D * 4))
      fun a _ => L2 e he a
    rw [h4 e he] at h1
    exact h1
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _ L1)

end Triangles

section Linear

variable {V : Type*} [Fintype V] [DecidableEq V] {E : Finset (Finset V)}

/-- **Independent sets of a linear hypergraph with edges of 4 vertices, on a finite type.** If
every vertex lies in at most `t ^ 3` edges, `t ≥ 16 ^ 4`, some independent set has at least
`(1 / (2304 e)) * (|V| / t) * (log t) ^ (1/3)` vertices. -/
theorem exists_indepSets_card_ge_of_linear (h4 : ∀ e ∈ E, #e = 4)
    (hlin : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → #(e ∩ f) ≤ 1) {t : ℝ} (ht : 65536 ≤ t)
    (hdeg : ∀ v : V, (#(E.filter (v ∈ ·)) : ℝ) ≤ t ^ 3) :
    ∃ I ∈ indepSets E,
      1 / (2304 * Real.exp 1) * ((Fintype.card V : ℝ) / t) * Real.log t ^ (1 / 3 : ℝ) ≤
        #I := by
  classical
  have ht0 : 0 < t := by linarith
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  -- `s` is the fourth root of `t`
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = t ^ (((4 : ℕ) : ℝ)⁻¹) := ⟨_, rfl⟩
  have hs4 : s ^ 4 = t := by
    rw [hs]
    exact Real.rpow_inv_natCast_pow ht0.le (by norm_num)
  have hs16 : 16 ≤ s := by
    have h16 : (16 : ℝ) ^ 4 ≤ t := by
      have : (16 : ℝ) ^ 4 = 65536 := by norm_num
      linarith
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 16 ^ 4) h16
      (by norm_num : (0 : ℝ) ≤ ((4 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by norm_num : (0 : ℝ) ≤ 16) (by norm_num), ← hs] at h
    exact h
  have hs0 : 0 < s := by linarith
  have hs3 : 0 < s ^ 3 := pow_pos hs0 3
  have hs3' : 1 ≤ s ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ s) 3
    rw [one_pow] at h
    exact h
  have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht0.le 3
  -- the rate `q` and the weight `w` of an edge
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 / (2 * s ^ 3) := ⟨_, rfl⟩
  have h2s : 0 < 2 * s ^ 3 := by linarith
  have hq0 : 0 < q := by
    rw [hq]
    exact div_pos one_pos h2s
  have hq1 : q ≤ 1 := by
    rw [hq, div_le_one h2s]
    linarith
  have hqs : q * (2 * s ^ 3) = 1 := by
    rw [hq, one_div, inv_mul_cancel₀ h2s.ne']
  have hqs3 : q * s ^ 3 = 1 / 2 := by linarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 8 / s ^ 3 := ⟨_, rfl⟩
  have hws : w * s ^ 3 = 8 := by
    rw [hw, div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hs3.ne', mul_one]
  have hw0 : 0 ≤ w := by
    rw [hw]
    exact (div_pos (by norm_num) hs3).le
  -- a part of the vertices with no cycle of length 3
  have hF9 : ∀ A ∈ triangleSets E, #A = 9 := by
    intro A hA
    obtain ⟨e, he, f, hf, g, hg, htri, rfl⟩ := mem_triangleSets.mp hA
    exact card_union_of_isTriangle h4 hlin he hf hg htri
  have hFne : ∀ A ∈ triangleSets E, A.Nonempty := fun A hA =>
    Finset.card_pos.mp (by rw [hF9 A hA]; norm_num)
  obtain ⟨X', hX'F, hX'⟩ := Finset.exists_subset_avoiding (triangleSets E) E hFne hq0.le hq1 hw0
  have hsumF : ∑ A ∈ triangleSets E, q ^ #A = #(triangleSets E) * q ^ 9 := by
    have h : ∀ A ∈ triangleSets E, q ^ #A = q ^ 9 := fun A hA => by rw [hF9 A hA]
    rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  have hsumE : ∑ e ∈ E, q ^ #e = #E * q ^ 4 := by
    have h : ∀ e ∈ E, q ^ #e = q ^ 4 := fun e he => by rw [h4 e he]
    rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  rw [hsumF, hsumE] at hX'
  -- the number of edges and of cycles
  have hE4 : 4 * (#E : ℝ) ≤ Fintype.card V * t ^ 3 := by
    have h1 : ((∑ v : V, #(E.filter (v ∈ ·)) : ℕ) : ℝ) = 4 * (#E : ℝ) := by
      rw [sum_card_filter_mem h4, Nat.cast_mul, Nat.cast_ofNat]
    rw [← h1, Nat.cast_sum]
    have h2 := Finset.sum_le_sum fun (v : V) (_ : v ∈ (Finset.univ : Finset V)) => hdeg v
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    exact h2
  have hD : ∀ v : V, #(E.filter (v ∈ ·)) ≤ ⌊t ^ 3⌋₊ := fun v => Nat.le_floor (hdeg v)
  have hFc : (#(triangleSets E) : ℝ) ≤ 16 * Fintype.card V * t ^ 6 := by
    have h1 : (#(triangleSets E) : ℝ) ≤ ((#E * (4 * (4 * (⌊t ^ 3⌋₊ * 4))) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (card_triangleSets_le h4 hlin hD)
    have h2 : ((⌊t ^ 3⌋₊ : ℕ) : ℝ) ≤ t ^ 3 := Nat.floor_le ht3
    have h3 : ((#E * (4 * (4 * (⌊t ^ 3⌋₊ * 4))) : ℕ) : ℝ) =
        16 * (4 * (#E : ℝ)) * ((⌊t ^ 3⌋₊ : ℕ) : ℝ) := by
      push_cast
      ring
    have h5 : 16 * (4 * (#E : ℝ)) * ((⌊t ^ 3⌋₊ : ℕ) : ℝ) ≤
        16 * (Fintype.card V * t ^ 3) * t ^ 3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hE4 (by norm_num)) h2 (Nat.cast_nonneg _)
        (mul_nonneg (by norm_num) (mul_nonneg hn0 ht3))
    have h6 : 16 * ((Fintype.card V : ℝ) * t ^ 3) * t ^ 3 = 16 * Fintype.card V * t ^ 6 := by
      ring
    linarith
  have hq9 : q ^ 9 * t ^ 6 = q / 256 := by
    rw [← hs4]
    calc q ^ 9 * (s ^ 4) ^ 6 = q * (q * s ^ 3) ^ 8 := by ring
      _ = q / 256 := by
        rw [hqs3]
        ring
  have hq4 : q ^ 4 * w * t ^ 3 = q := by
    rw [← hs4]
    calc q ^ 4 * w * (s ^ 4) ^ 3 = q * (q * s ^ 3) ^ 3 * (w * s ^ 3) := by ring
      _ = q := by
        rw [hqs3, hws]
        ring
  have hcyc : (#(triangleSets E) : ℝ) * q ^ 9 ≤ q * Fintype.card V / 16 := by
    have h1 := mul_le_mul_of_nonneg_right hFc (pow_nonneg hq0.le 9)
    have h2 : 16 * (Fintype.card V : ℝ) * t ^ 6 * q ^ 9 =
        16 * Fintype.card V * (q ^ 9 * t ^ 6) := by
      ring
    rw [h2, hq9] at h1
    linarith
  have hedge : (#E : ℝ) * q ^ 4 * w ≤ q * Fintype.card V / 4 := by
    have hqw : 0 ≤ q ^ 4 * w := mul_nonneg (pow_nonneg hq0.le 4) hw0
    have h1 := mul_le_mul_of_nonneg_right hE4 hqw
    have h2 : (Fintype.card V : ℝ) * t ^ 3 * (q ^ 4 * w) =
        Fintype.card V * (q ^ 4 * w * t ^ 3) := by
      ring
    rw [h2, hq4] at h1
    linarith
  have hqn : 0 ≤ q * (Fintype.card V : ℝ) := mul_nonneg hq0.le hn0
  -- the edges inside the part, and the vertices of small degree
  obtain ⟨E', hE'⟩ : ∃ E' : Finset (Finset V), E' = E.filter (· ⊆ X') := ⟨_, rfl⟩
  rw [← hE'] at hX'
  have hE'E : E' ⊆ E := by
    rw [hE']
    exact Finset.filter_subset _ _
  have hE'X : ∀ e ∈ E', e ⊆ X' := fun e he => by
    rw [hE'] at he
    exact (Finset.mem_filter.mp he).2
  have h4' : ∀ e ∈ E', #e = 4 := fun e he => h4 e (hE'E he)
  have hsplit := Finset.card_filter_add_card_filter_not (s := X')
    (fun v => (#(E'.filter (v ∈ ·)) : ℝ) ≤ s ^ 3)
  obtain ⟨X'', hX''⟩ : ∃ X'' : Finset V,
      X'' = X'.filter (fun v => (#(E'.filter (v ∈ ·)) : ℝ) ≤ s ^ 3) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset V,
      B = X'.filter (fun v => ¬ (#(E'.filter (v ∈ ·)) : ℝ) ≤ s ^ 3) := ⟨_, rfl⟩
  rw [← hX'', ← hB] at hsplit
  have hsplit' : (#X'' : ℝ) + #B = #X' := by exact_mod_cast hsplit
  have hBs : (#B : ℝ) * s ^ 3 ≤ 4 * (#E' : ℝ) := by
    have h1 : ∑ _v ∈ B, s ^ 3 ≤ ∑ v ∈ B, (#(E'.filter (v ∈ ·)) : ℝ) :=
      Finset.sum_le_sum fun v hv => by
        rw [hB, Finset.mem_filter] at hv
        exact (not_le.mp hv.2).le
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : ∑ v ∈ B, (#(E'.filter (v ∈ ·)) : ℝ) ≤ ∑ v : V, (#(E'.filter (v ∈ ·)) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
        fun _ _ _ => Nat.cast_nonneg _
    have h3 : (∑ v : V, (#(E'.filter (v ∈ ·)) : ℝ)) = 4 * (#E' : ℝ) := by
      have h := sum_card_filter_mem h4'
      have h' : ((∑ v : V, #(E'.filter (v ∈ ·)) : ℕ) : ℝ) = ((4 * #E' : ℕ) : ℝ) := by rw [h]
      rw [Nat.cast_sum] at h'
      rw [h', Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hBw : (#B : ℝ) ≤ #E' * w := by
    refine le_of_mul_le_mul_right ?_ hs3
    have h1 : (#E' : ℝ) * w * s ^ 3 = 8 * #E' := by
      rw [mul_assoc, hws]
      ring
    have h2 : (0 : ℝ) ≤ #E' := Nat.cast_nonneg _
    linarith
  have hXq : q * (Fintype.card V : ℝ) / 2 ≤ #X'' := by linarith
  -- the hypergraph on the vertices of small degree
  obtain ⟨E'', hE''⟩ : ∃ E'' : Finset (Finset V), E'' = E'.filter (· ⊆ X'') := ⟨_, rfl⟩
  have hE''E' : E'' ⊆ E' := by
    rw [hE'']
    exact Finset.filter_subset _ _
  have hE''X : ∀ e ∈ E'', e ⊆ X'' := fun e he => by
    rw [hE''] at he
    exact (Finset.mem_filter.mp he).2
  have hsparse : IsLocallySparse E'' :=
    { card_eq := fun e he => h4 e (hE'E (hE''E' he))
      inter_le := fun e he f hf hef => hlin e (hE'E (hE''E' he)) f (hE'E (hE''E' hf)) hef
      no_cycle := by
        intro e he f hf g hg hef hfg hge a ha b hb c hc hab hbc hca
        refine hX'F (e ∪ f ∪ g) (mem_triangleSets.mpr ⟨e, hE'E (hE''E' he), f,
          hE'E (hE''E' hf), g, hE'E (hE''E' hg),
          ⟨hef, hfg, hge, a, ha, b, hb, c, hc, hab, hbc, hca⟩, rfl⟩) ?_
        exact Finset.union_subset (Finset.union_subset (hE'X e (hE''E' he))
          (hE'X f (hE''E' hf))) (hE'X g (hE''E' hg)) }
  have hdeg'' : ∀ v ∈ X'', (#(E''.filter (v ∈ ·)) : ℝ) ≤ s ^ 3 := by
    intro v hv
    rw [hX'', Finset.mem_filter] at hv
    have h1 : #(E''.filter (v ∈ ·)) ≤ #(E'.filter (v ∈ ·)) :=
      Finset.card_le_card (Finset.filter_subset_filter _ hE''E')
    exact (Nat.cast_le.mpr h1).trans hv.2
  obtain ⟨I, hIX, hIind, hIcard⟩ := hsparse.exists_subset_card_ge X'' hE''X hs16 hdeg''
  have hX''X' : X'' ⊆ X' := by
    rw [hX'']
    exact Finset.filter_subset _ _
  refine ⟨I, mem_indepSets.mpr fun e he hsub => hIind e ?_ hsub, ?_⟩
  · rw [hE'', Finset.mem_filter, hE', Finset.mem_filter]
    exact ⟨⟨he, hsub.trans (hIX.trans hX''X')⟩, hsub.trans hIX⟩
  -- the size
  have hs1 : (1 : ℝ) ≤ s := by linarith
  have hlogs : 0 ≤ Real.log s := Real.log_nonneg hs1
  have hlt : Real.log t = 4 * Real.log s := by
    rw [← hs4, Real.log_pow]
    norm_num
  have h3 : (1 / 3 : ℝ) = (((3 : ℕ) : ℝ))⁻¹ := by norm_num
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.log t ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = Real.log s ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by
    rw [hy]
    exact Real.rpow_nonneg (by linarith) _
  have hy2z : y ≤ 2 * z := by
    have e : Real.log t = (2 : ℝ) ^ 3 * (Real.log s / 2) := by
      rw [hlt]
      ring
    rw [hy, hz, e, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2 ^ 3)
      (by linarith : 0 ≤ Real.log s / 2), h3,
      Real.pow_rpow_inv_natCast (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)) (by norm_num)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = s⁻¹ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by
    rw [hr]
    exact (inv_pos.mpr hs0).le
  have htr : t⁻¹ = r ^ 4 := by rw [hr, ← hs4, inv_pow]
  have hqr : q = 1 / 2 * r ^ 3 := by
    rw [hq, hr]
    ring
  rw [hqr] at hXq
  have hX2 : (Fintype.card V : ℝ) * r ^ 3 / 4 ≤ #X'' := by linarith
  have step1 := mul_le_mul_of_nonneg_right hX2 hr0
  have step2 := mul_le_mul step1 (by linarith : y / 2 ≤ z) (by linarith : 0 ≤ y / 2)
    (mul_nonneg (Nat.cast_nonneg #X'') hr0)
  have hc0 : (0 : ℝ) ≤ 1 / (288 * Real.exp 1) :=
    (div_pos one_pos (mul_pos (by norm_num) (Real.exp_pos 1))).le
  have step3 := mul_le_mul_of_nonneg_left step2 hc0
  rw [← hz] at hIcard
  rw [← hy]
  calc 1 / (2304 * Real.exp 1) * ((Fintype.card V : ℝ) / t) * y
      = 1 / (288 * Real.exp 1) * ((Fintype.card V : ℝ) * r ^ 3 / 4 * r * (y / 2)) := by
        rw [div_eq_mul_inv (Fintype.card V : ℝ) t, htr]
        ring
    _ ≤ 1 / (288 * Real.exp 1) * ((#X'' : ℝ) * r * z) := step3
    _ = 1 / (288 * Real.exp 1) * ((#X'' : ℝ) / s) * z := by
        rw [hr]
        ring
    _ ≤ #I := hIcard

end Linear

section LinearSubtype

variable {V : Type*} [DecidableEq V]

/-- **Independent sets of a linear hypergraph with edges of 4 vertices** (Duke, Lefmann and
Rödl, Theorem 2, p. 210, for edges of 4 vertices, with a constant). A hypergraph with vertex
set `X`, edges of 4 vertices, any two of them with at most one common vertex, and at most
`t ^ 3` edges through each vertex, `t ≥ 16 ^ 4`, has a set `I ⊆ X` containing no edge with
`(1 / (2304 e)) * (|X| / t) * (log t) ^ (1/3) ≤ |I|`. -/
theorem exists_subset_card_ge_of_linear (X : Finset V) (E : Finset (Finset V)) {t : ℝ}
    (ht : 65536 ≤ t) (hE : ∀ e ∈ E, #e = 4 ∧ e ⊆ X)
    (hlin : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → #(e ∩ f) ≤ 1)
    (hdeg : ∀ v ∈ X, (#(E.filter (v ∈ ·)) : ℝ) ≤ t ^ 3) :
    ∃ I : Finset V, I ⊆ X ∧ (∀ e ∈ E, ¬ e ⊆ I) ∧
      1 / (2304 * Real.exp 1) * ((#X : ℝ) / t) * Real.log t ^ (1 / 3 : ℝ) ≤ #I := by
  have hEX : ∀ e ∈ E, e ⊆ X := fun e he => (hE e he).2
  have hdeg' : ∀ w : X, (#((pull X E).filter (w ∈ ·)) : ℝ) ≤ t ^ 3 :=
    fun w => (Nat.cast_le.mpr (card_filter_pull_le w)).trans (hdeg w w.2)
  obtain ⟨I', hI', hc⟩ := exists_indepSets_card_ge_of_linear
    (card_eq_of_mem_pull (fun e he => (hE e he).1) hEX) (card_inter_le_of_mem_pull hlin) ht hdeg'
  rw [Fintype.card_coe] at hc
  exact exists_subset_of_pull ⟨I', hI', hc⟩

end LinearSubtype

end SparseHypergraph
