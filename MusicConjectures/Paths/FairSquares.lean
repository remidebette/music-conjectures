module

public import MusicConjectures.Paths.FairOrderPQCoords
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Trees of squares are Hamiltonian cycles

Gillibert's question (`notes/problems/gillibert-fair-traversal.md`, "Joins that need no count") for
the non-abelian groups of order `p q` and the generating set `{n, c}`, `n` in the normal subgroup of
order `p` and `c` outside it. In the coordinates of `FairOrderPQCoords.lean` the elements are the
pairs `(a, k)`, `a` modulo `p` and `k` modulo `q`; `c` joins `(a, k)` to `(a, k + 1)` and `n` joins
`(a, k)` to `(a + r ^ k, k)` (`coordGraph`). The cosets of `⟨c⟩` are `p` loops of length `q`.

A *square* of level `k` and base `b` has the four cosets `b`, `b + r ^ k`, `b + r ^ k + r ^ (k + 1)`,
`b + r ^ (k + 1)` (`corner`). It gives up the edge of `c` between the levels `k` and `k + 1` in each
of them and takes the four edges of `n` that join them in a ring at these two levels.

* `HasLoop T E`: a loop through the set `T` of vertices, each once, with the edges `E`. It can be
  opened at any of its edges (`HasLoop.exists_path`), and four loops without a common vertex, opened
  at one edge each, are joined in a ring into one (`HasLoop.join`).
* `IsSquareTree r D C s`: `D` is a set of cosets joined by `s` squares, put in one by one, each with
  its four cosets in four different pieces; `C` is the set of the edges of `c` given up. The only
  condition is that no edge of `c` is given up twice: an edge of `n` cannot be taken twice, as its
  two ends would already be in one piece.
* `IsSquareTree.hasLoop`: a tree of squares is one loop, with `4 s` edges of `n`.
* `IsSquareTree.exists_isHamiltonianCycle`: a tree of squares over all the cosets is a Hamiltonian
  cycle of `mulCayley {n, c}` with `4 s` edges of `n`.

Ours (no source): the statements and the proofs.
-/

@[expose] public section

namespace FairOrderPQ

open Finset SimpleGraph

/-! ### Loops and their joins -/

section Loops

variable {V : Type*} {Gr : SimpleGraph V}

/-- A walk through an edge is cut there in two. -/
theorem exists_eq_append_cons {u v x y : V} (P : Gr.Walk u v) (h : s(x, y) ∈ P.edges) :
    (∃ (A : Gr.Walk u x) (e : Gr.Adj x y) (B : Gr.Walk y v), P = A.append (.cons e B)) ∨
      ∃ (A : Gr.Walk u y) (e : Gr.Adj y x) (B : Gr.Walk x v), P = A.append (.cons e B) := by
  induction P with
  | nil => simp at h
  | cons e P ih =>
    rw [Walk.edges_cons, List.mem_cons] at h
    rcases h with h | h
    · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨.nil, e, P, rfl⟩
      · exact Or.inr ⟨.nil, e, P, rfl⟩
    · rcases ih h with ⟨A, e', B, rfl⟩ | ⟨A, e', B, rfl⟩
      · exact Or.inl ⟨.cons e A, e', B, rfl⟩
      · exact Or.inr ⟨.cons e A, e', B, rfl⟩

variable (Gr) in
/-- **A loop** through the vertices `T`, each once, with the edges `E`: a path through `T` and an
edge that joins its ends. -/
def HasLoop (T : Set V) (E : Multiset (Sym2 V)) : Prop :=
  ∃ (u v : V) (_ : Gr.Adj v u) (P : Gr.Walk u v), P.IsPath ∧ (∀ x, x ∈ P.support ↔ x ∈ T) ∧
    E = s(v, u) ::ₘ (P.edges : Multiset (Sym2 V))

/-- **A loop can be opened at each of its edges.** -/
theorem HasLoop.exists_path {T : Set V} {E : Multiset (Sym2 V)} (h : HasLoop Gr T E) {x y : V}
    (hxy : s(x, y) ∈ E) : ∃ P : Gr.Walk x y, P.IsPath ∧ (∀ z, z ∈ P.support ↔ z ∈ T) ∧
      E = s(x, y) ::ₘ (P.edges : Multiset (Sym2 V)) := by
  obtain ⟨u, v, e, P, hP, hT, rfl⟩ := h
  -- the loop cut at an edge of the path
  have key : ∀ {x y : V} (A : Gr.Walk u x) (e' : Gr.Adj x y) (B : Gr.Walk y v),
      P = A.append (.cons e' B) → ∃ P' : Gr.Walk y x, P'.IsPath ∧
        (∀ z, z ∈ P'.support ↔ z ∈ T) ∧ s(v, u) ::ₘ (P.edges : Multiset (Sym2 V)) =
          s(x, y) ::ₘ (P'.edges : Multiset (Sym2 V)) := by
    rintro x y A e' B rfl
    have h1 : (A.append (.cons e' B)).support = A.support ++ B.support := by
      rw [Walk.support_append, Walk.support_cons, List.tail_cons]
    have h2 : (B.append (.cons e A)).support = B.support ++ A.support := by
      rw [Walk.support_append, Walk.support_cons, List.tail_cons]
    refine ⟨B.append (.cons e A), .mk' ?_, fun z => ?_, ?_⟩
    · rw [h2, List.nodup_append_comm, ← h1]; exact hP.support_nodup
    · rw [← hT, h1, h2, List.mem_append, List.mem_append, or_comm]
    · simp only [Walk.edges_append, Walk.edges_cons, ← Multiset.coe_add, ← Multiset.cons_coe,
        Multiset.add_cons]
      rw [Multiset.cons_swap, add_comm]
  have hrev : ∀ {x y : V}, (∃ P' : Gr.Walk y x, P'.IsPath ∧ (∀ z, z ∈ P'.support ↔ z ∈ T) ∧
      s(v, u) ::ₘ (P.edges : Multiset (Sym2 V)) = s(x, y) ::ₘ (P'.edges : Multiset (Sym2 V))) →
      ∃ P' : Gr.Walk x y, P'.IsPath ∧ (∀ z, z ∈ P'.support ↔ z ∈ T) ∧
        s(v, u) ::ₘ (P.edges : Multiset (Sym2 V)) =
          s(x, y) ::ₘ (P'.edges : Multiset (Sym2 V)) := by
    rintro x y ⟨P', h1, h2, h3⟩
    refine ⟨P'.reverse, h1.reverse, fun z => ?_, ?_⟩
    · rw [Walk.support_reverse, List.mem_reverse, h2]
    · rw [h3, Walk.edges_reverse, Multiset.coe_reverse]
  rw [Multiset.mem_cons, Multiset.mem_coe] at hxy
  rcases hxy with hxy | hxy
  · rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hrev ⟨P, hP, hT, rfl⟩
    · exact ⟨P, hP, hT, by rw [Sym2.eq_swap]⟩
  · rcases exists_eq_append_cons P hxy with ⟨A, e', B, h⟩ | ⟨A, e', B, h⟩
    · exact hrev (key A e' B h)
    · obtain ⟨P', h1, h2, h3⟩ := key A e' B h
      exact ⟨P', h1, h2, h3.trans (by rw [Sym2.eq_swap])⟩

/-- **Four loops joined in a ring.** Four loops with no common vertex, each less one edge `x y`, and
four edges that join them one after the other, by the ends `x` and by the ends `y` in turn, make one
loop. -/
theorem HasLoop.join {T₀ T₁ T₂ T₃ : Set V} {E₀ E₁ E₂ E₃ : Multiset (Sym2 V)}
    {x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : V} (h₀ : HasLoop Gr T₀ (s(x₀, y₀) ::ₘ E₀))
    (h₁ : HasLoop Gr T₁ (s(x₁, y₁) ::ₘ E₁)) (h₂ : HasLoop Gr T₂ (s(x₂, y₂) ::ₘ E₂))
    (h₃ : HasLoop Gr T₃ (s(x₃, y₃) ::ₘ E₃)) (d₀₁ : Disjoint T₀ T₁) (d₀₂ : Disjoint T₀ T₂)
    (d₀₃ : Disjoint T₀ T₃) (d₁₂ : Disjoint T₁ T₂) (d₁₃ : Disjoint T₁ T₃) (d₂₃ : Disjoint T₂ T₃)
    (e₀ : Gr.Adj x₀ x₁) (e₁ : Gr.Adj y₁ y₂) (e₂ : Gr.Adj x₂ x₃) (e₃ : Gr.Adj y₃ y₀) :
    HasLoop Gr (T₀ ∪ T₁ ∪ T₂ ∪ T₃)
      (s(x₀, x₁) ::ₘ s(y₁, y₂) ::ₘ s(x₂, x₃) ::ₘ s(y₃, y₀) ::ₘ (E₀ + E₁ + E₂ + E₃)) := by
  obtain ⟨P₀, p₀, t₀, f₀⟩ := h₀.exists_path (Multiset.mem_cons_self _ _)
  obtain ⟨P₁, p₁, t₁, f₁⟩ := h₁.exists_path (Multiset.mem_cons_self _ _)
  obtain ⟨P₂, p₂, t₂, f₂⟩ := h₂.exists_path (Multiset.mem_cons_self _ _)
  obtain ⟨P₃, p₃, t₃, f₃⟩ := h₃.exists_path (Multiset.mem_cons_self _ _)
  rw [Multiset.cons_inj_right] at f₀ f₁ f₂ f₃
  subst f₀ f₁ f₂ f₃
  let P := P₀.reverse.append (.cons e₀ (P₁.append (.cons e₁ (P₂.reverse.append (.cons e₂ P₃)))))
  have hs : P.support =
      P₀.support.reverse ++ (P₁.support ++ (P₂.support.reverse ++ P₃.support)) := by
    simp only [P, Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_reverse]
  refine ⟨y₀, y₃, e₃, P, .mk' ?_, fun z => ?_, ?_⟩
  · rw [Set.disjoint_left] at d₀₁ d₀₂ d₀₃ d₁₂ d₁₃ d₂₃
    rw [hs]
    simp only [List.nodup_append', List.nodup_reverse, List.disjoint_left, List.mem_append,
      List.mem_reverse, t₀, t₁, t₂, t₃, not_or]
    exact ⟨p₀.support_nodup, ⟨p₁.support_nodup, ⟨p₂.support_nodup, p₃.support_nodup,
      fun z hz => d₂₃ hz⟩, fun z hz => ⟨d₁₂ hz, d₁₃ hz⟩⟩, fun z hz => ⟨d₀₁ hz, d₀₂ hz, d₀₃ hz⟩⟩
  · rw [hs]
    simp only [List.mem_append, List.mem_reverse, t₀, t₁, t₂, t₃, Set.mem_union, or_assoc]
  · simp only [P, Walk.edges_append, Walk.edges_cons, Walk.edges_reverse, ← Multiset.coe_add,
      ← Multiset.cons_coe, Multiset.coe_reverse, ← Multiset.singleton_add]
    abel

/-- A loop through all the vertices, three at least, is a Hamiltonian cycle. -/
theorem HasLoop.exists_isHamiltonianCycle [Fintype V] [DecidableEq V] {T : Set V}
    {E : Multiset (Sym2 V)} (h : HasLoop Gr T E) (hT : ∀ x, x ∈ T) (hV : 3 ≤ Fintype.card V) :
    ∃ (u : V) (P : Gr.Walk u u), P.IsHamiltonianCycle ∧ (P.edges : Multiset (Sym2 V)) = E := by
  obtain ⟨u, v, e, P, hP, hs, rfl⟩ := h
  have h1 : P.IsHamiltonian := hP.isHamiltonian_of_mem fun x => (hs x).2 (hT x)
  refine ⟨v, .cons e P, ?_, by rw [Walk.edges_cons, Multiset.cons_coe]⟩
  rw [Walk.isHamiltonianCycle_iff_isHamiltonian_tail_and_le_card, Nat.card_eq_fintype_card]
  refine ⟨?_, hV⟩
  simpa [Walk.IsHamiltonian] using h1

end Loops

/-! ### The graph in coordinates, and trees of squares -/

section Trees

variable {p q : ℕ}

/-- **The Cayley graph in coordinates**: `(a, k)` is joined to `(a, k + 1)` (an edge of `c`) and to
`(a + r ^ k, k)` (an edge of `n`). -/
def coordGraph (q : ℕ) (r : ZMod p) : SimpleGraph (ZMod p × ZMod q) :=
  .fromRel fun x y => (y.1 = x.1 ∧ y.2 = x.2 + 1) ∨ (y.1 = x.1 + r ^ x.2.val ∧ y.2 = x.2)

/-- The four cosets of the square of level `k` and base `b`, in order around it. -/
def corner (r : ZMod p) (b : ZMod p) (k : ZMod q) : Fin 4 → ZMod p :=
  ![b, b + r ^ k.val, b + r ^ k.val + r ^ (k + 1).val, b + r ^ (k + 1).val]

/-- **A tree of squares**: `D` is a set of cosets joined by `s` squares, and `C` the set of the edges
of `c` given up, `(a, k)` for the one from `(a, k)` to `(a, k + 1)`. One coset is a tree; a square
whose four cosets lie in four trees without a common coset, and are not cut yet at its level, joins
them into one. -/
inductive IsSquareTree (r : ZMod p) :
    Finset (ZMod p) → Finset (ZMod p × ZMod q) → ℕ → Prop
  | coset (a : ZMod p) : IsSquareTree r {a} ∅ 0
  | square (b : ZMod p) (k : ZMod q) (D : Fin 4 → Finset (ZMod p))
      (C : Fin 4 → Finset (ZMod p × ZMod q)) (s : Fin 4 → ℕ)
      (tree : ∀ i, IsSquareTree r (D i) (C i) (s i)) (mem : ∀ i, corner r b k i ∈ D i)
      (cut : ∀ i, (corner r b k i, k) ∉ C i) (disj : Pairwise fun i j => Disjoint (D i) (D j)) :
      IsSquareTree r (univ.biUnion D) (univ.biUnion C ∪ univ.image fun i => (corner r b k i, k))
        (∑ i, s i + 1)

/-- An edge between two cosets of `⟨c⟩`: an edge of `n`. -/
def IsAcross (e : Sym2 (ZMod p × ZMod q)) : Prop := ¬ (e.map Prod.fst).IsDiag

instance : DecidablePred (IsAcross (p := p) (q := q)) := fun _ => inferInstanceAs (Decidable (¬ _))

theorem isAcross_mk {x y : ZMod p × ZMod q} : IsAcross s(x, y) ↔ x.1 ≠ y.1 := by
  simp [IsAcross]

theorem coordGraph_adj_up (hq : 1 < q) (r a : ZMod p) (k : ZMod q) :
    (coordGraph q r).Adj (a, k) (a, k + 1) := by
  have : Fact (1 < q) := ⟨hq⟩
  rw [coordGraph, fromRel_adj]
  exact ⟨fun h => by simpa using congrArg Prod.snd h, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩

theorem coordGraph_adj_across {r : ZMod p} (hr : ∀ k, r ^ k ≠ 0) (a : ZMod p) (k : ZMod q) :
    (coordGraph q r).Adj (a, k) (a + r ^ k.val, k) := by
  rw [coordGraph, fromRel_adj]
  exact ⟨fun h => hr k.val (by simpa using congrArg Prod.fst h), Or.inl (Or.inr ⟨rfl, rfl⟩)⟩

/-- One coset of `⟨c⟩` is a loop, with all its edges of `c`. -/
theorem hasLoop_coset (hq : 1 < q) (r a : ZMod p) : ∃ E, HasLoop (coordGraph q r) {x | x.1 = a} E ∧
    (∀ k : ZMod q, s((a, k), (a, k + 1)) ∈ E) ∧ E.countP IsAcross = 0 := by
  have hne : NeZero q := ⟨by omega⟩
  let f : ℕ → ZMod p × ZMod q := fun i => (a, i)
  have hf : ∀ i, f (i + 1) = (a, (i : ZMod q) + 1) := fun i => by simp [f]
  have hadj : ∀ i < q - 1, (coordGraph q r).Adj (f i) (f (i + 1)) := fun i _ => by
    rw [hf]; exact coordGraph_adj_up hq r a i
  have hend : ((q - 1 : ℕ) : ZMod q) + 1 = 0 := by
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hq.le, ZMod.natCast_self]
  have hclose : f 0 = (a, ((q - 1 : ℕ) : ZMod q) + 1) := by simp [f, hend]
  have hsupp := FairCayley.support_walkUpTo f (q - 1) hadj
  have hedges := FairCayley.edges_walkUpTo f (q - 1) hadj
  rw [Nat.sub_add_cancel hq.le] at hsupp
  refine ⟨_, ⟨f 0, f (q - 1), ?_, FairCayley.walkUpTo f (q - 1) hadj, .mk' ?_, fun x => ?_, rfl⟩,
    fun k => ?_, ?_⟩
  · rw [hclose]; exact coordGraph_adj_up hq r a _
  · rw [hsupp]
    refine List.Nodup.map_on (fun i hi j hj h => ?_) List.nodup_range
    have h1 := congrArg Prod.snd h
    simp only [f] at h1
    rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (List.mem_range.1 hi),
      Nat.mod_eq_of_lt (List.mem_range.1 hj)] at h1
  · rw [hsupp, List.mem_map]
    constructor
    · rintro ⟨i, -, rfl⟩; rfl
    · intro hx
      exact ⟨x.2.val, List.mem_range.2 (ZMod.val_lt _), Prod.ext (Eq.symm hx) (by simp [f])⟩
  · rw [Multiset.mem_cons, Multiset.mem_coe, hedges, List.mem_map]
    have hk : ((k.val : ℕ) : ZMod q) = k := ZMod.natCast_zmod_val k
    by_cases h : k.val < q - 1
    · refine Or.inr ⟨k.val, List.mem_range.2 h, ?_⟩
      rw [hf]; simp only [f, hk]
    · have h1 : k.val = q - 1 := by have := ZMod.val_lt k; omega
      left
      rw [hclose, ← h1, hk]; simp only [f, hk]
  · rw [Multiset.countP_eq_zero]
    intro e he
    rw [Multiset.mem_cons, Multiset.mem_coe, hedges, List.mem_map] at he
    rcases he with rfl | ⟨i, -, rfl⟩ <;> simp [isAcross_mk, f]

/-- **A tree of squares is one loop**, through its cosets, with every edge of `c` it has not given
up and four edges of `n` for each square. -/
theorem IsSquareTree.hasLoop (hq : 2 < q) {r : ZMod p} (hr : ∀ k, r ^ k ≠ 0)
    {D : Finset (ZMod p)} {C : Finset (ZMod p × ZMod q)} {s : ℕ} (h : IsSquareTree r D C s) :
    ∃ E, HasLoop (coordGraph q r) {x | x.1 ∈ D} E ∧
      (∀ a ∈ D, ∀ k : ZMod q, (a, k) ∉ C → s((a, k), (a, k + 1)) ∈ E) ∧
        E.countP IsAcross = 4 * s := by
  induction h with
  | coset a =>
    obtain ⟨E, h1, h2, h3⟩ := hasLoop_coset (q := q) (by omega) r a
    refine ⟨E, by simpa using h1, fun b hb k _ => ?_, by simpa using h3⟩
    rw [mem_singleton.1 hb]; exact h2 k
  | square b k D C s _ mem cut disj ih =>
    choose E hE hup hcount using ih
    -- the edge given up in each piece
    have hcut := fun i => hup i _ (mem i) k (cut i)
    choose E' hE' using fun i => Multiset.exists_cons_of_mem (hcut i)
    have hd : ∀ i j, i ≠ j → Disjoint {x : ZMod p × ZMod q | x.1 ∈ D i} {x | x.1 ∈ D j} := by
      intro i j hij
      rw [Set.disjoint_left]
      exact fun x hx hx' => (disjoint_left.1 (disj hij)) hx hx'
    have hL := fun i => hE' i ▸ hE i
    have hne1 := hr k.val
    have hne2 := hr (k + 1).val
    have a0 := coordGraph_adj_across (q := q) hr b k
    have a1 := coordGraph_adj_across (q := q) hr (b + r ^ k.val) (k + 1)
    have a2 := (coordGraph_adj_across (q := q) hr (b + r ^ (k + 1).val) k).symm
    have a3 := (coordGraph_adj_across (q := q) hr b (k + 1)).symm
    rw [add_right_comm] at a2
    have hjoin := HasLoop.join (hL 0) (hL 1) (hL 2) (hL 3) (hd 0 1 (by decide))
      (hd 0 2 (by decide)) (hd 0 3 (by decide)) (hd 1 2 (by decide)) (hd 1 3 (by decide))
      (hd 2 3 (by decide)) a0 a1 a2 a3
    have hset : {x : ZMod p × ZMod q | x.1 ∈ D 0} ∪ {x | x.1 ∈ D 1} ∪ {x | x.1 ∈ D 2} ∪
        {x | x.1 ∈ D 3} = {x | x.1 ∈ univ.biUnion D} := by
      ext x
      simp [Fin.exists_fin_succ, or_assoc]
    rw [hset] at hjoin
    refine ⟨_, hjoin, fun a ha l hl => ?_, ?_⟩
    · obtain ⟨i, -, hi⟩ := mem_biUnion.1 ha
      simp only [mem_union, mem_biUnion, mem_image, mem_univ, true_and, not_or, not_exists] at hl
      have h1 := hup i a hi l (hl.1 i)
      rw [hE' i, Multiset.mem_cons] at h1
      have h2 : s((a, l), (a, l + 1)) ∈ E' i := by
        refine h1.resolve_left fun h3 => ?_
        rcases Sym2.eq_iff.1 h3 with ⟨h4, -⟩ | ⟨h4, h5⟩
        · exact hl.2 i h4.symm
        · have h6 := congrArg Prod.snd h4
          have h7 := congrArg Prod.snd h5
          simp only at h6 h7
          rw [h6, add_assoc, add_eq_left] at h7
          have h8 : ((2 : ℕ) : ZMod q) = 0 := by rw [← h7]; push_cast; ring
          exact absurd (Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff _ _).1 h8)) (by omega)
      simp only [Multiset.mem_cons, Multiset.mem_add]
      fin_cases i <;> simp_all
    · have hc : ∀ i, (E' i).countP IsAcross = 4 * s i := fun i => by
        rw [← hcount i, hE' i, Multiset.countP_cons_of_neg]
        simp [isAcross_mk]
      have b0 : IsAcross s((corner r b k 0, k), (corner r b k 1, k)) := by
        simpa [isAcross_mk, corner] using hne1
      have b1 : IsAcross s((corner r b k 1, k + 1), (corner r b k 2, k + 1)) := by
        simpa [isAcross_mk, corner] using hne2
      have b2 : IsAcross s((corner r b k 2, k), (corner r b k 3, k)) := by
        simpa [isAcross_mk, corner, add_right_comm b] using hne1
      have b3 : IsAcross s((corner r b k 3, k + 1), (corner r b k 0, k + 1)) := by
        simpa [isAcross_mk, corner] using hne2
      rw [Multiset.countP_cons_of_pos _ b0, Multiset.countP_cons_of_pos _ b1,
        Multiset.countP_cons_of_pos _ b2, Multiset.countP_cons_of_pos _ b3]
      simp only [Multiset.countP_add, hc, Fin.sum_univ_four]
      ring

end Trees

/-! ### In the group -/

section Group

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ}
  {φ : G →* Multiplicative (ZMod q)} [hq : Fact q.Prime]

/-- The Cayley graph of `{n, c}` read in coordinates. -/
def IsPQ.coordHom (h : IsPQ p q φ) (hp : p.Prime) {n c : G} (hn : φ n = 1) (hn1 : n ≠ 1)
    (hc : φ c ≠ 1) {r : ZMod p}
    (hconj : ∀ (i : ℕ) (y : ZMod p), c ^ i * zpw n y = zpw n (r ^ i * y) * c ^ i) :
    coordGraph q r →g mulCayley ({n, c} : Set G) where
  toFun x := pt n c x.1 x.2
  map_rel' {x y} hxy := by
    have hinj := (h.pt_bijective hp hn hn1 hc).1
    have key : ∀ x y : ZMod p × ZMod q,
        (y.1 = x.1 ∧ y.2 = x.2 + 1) ∨ (y.1 = x.1 + r ^ x.2.val ∧ y.2 = x.2) →
        (pt n c x.1 x.2)⁻¹ * pt n c y.1 y.2 ∈ ({n, c} : Set G) := by
      rintro ⟨a, k⟩ ⟨b, l⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp only at h1 h2 <;> subst h1 h2
      · rw [h.pt_inv_mul_pt hc, add_sub_cancel_left, zpw_one hq.1.one_lt]
        exact Or.inr rfl
      · rw [(h.pt_step hp hn hn1 hconj _ _).1]
        exact Or.inl rfl
    rw [coordGraph, fromRel_adj] at hxy
    rw [mulCayley_adj']
    refine ⟨fun e => hxy.1 (hinj e), ?_⟩
    rcases hxy.2 with h1 | h1
    · exact ⟨_, key x y h1, Or.inl (by group)⟩
    · exact ⟨_, key y x h1, Or.inr (by group)⟩

/-- **A tree of squares over all the cosets is a Hamiltonian cycle** of the Cayley graph of
`{n, c}`, with four edges of `n` for each square. -/
theorem IsSquareTree.exists_isHamiltonianCycle (h : IsPQ p q φ) (hp : p.Prime) (hq2 : q ≠ 2)
    {n c : G} (hn : φ n = 1) (hn1 : n ≠ 1) (hc : φ c ≠ 1) {r : ZMod p} (hrq : r ^ q = 1)
    (hconj : ∀ (i : ℕ) (y : ZMod p), c ^ i * zpw n y = zpw n (r ^ i * y) * c ^ i)
    {D : Finset (ZMod p)} {C : Finset (ZMod p × ZMod q)} {s : ℕ} (hT : IsSquareTree r D C s)
    (hD : ∀ a, a ∈ D) :
    ∃ (u : G) (P : (mulCayley ({n, c} : Set G)).Walk u u), P.IsHamiltonianCycle ∧
      P.edges.countP (fun e => ∃ g, e = s(g, g * n)) = 4 * s := by
  classical
  have hp' : Fact p.Prime := ⟨hp⟩
  have hq3 : 2 < q := lt_of_le_of_ne hq.1.two_le hq2.symm
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hq.1.ne_zero] at hrq
    exact zero_ne_one hrq
  obtain ⟨E, h1, -, h3⟩ := hT.hasLoop hq3 fun k => pow_ne_zero k hr0
  obtain ⟨u, P, hP, rfl⟩ := h1.exists_isHamiltonianCycle (fun x => hD x.1) (by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
    nlinarith [hp.two_le])
  have hbij := h.pt_bijective hp hn hn1 hc
  refine ⟨_, P.map (h.coordHom hp hn hn1 hc hconj), hP.map hbij, ?_⟩
  rw [← h3, Walk.edges_map, List.countP_map, Multiset.coe_countP]
  refine List.countP_congr fun e he => ?_
  have hadj := P.edges_subset_edgeSet he
  induction e using Sym2.ind with
  | _ x y =>
  -- an edge of the cycle is one of `n` exactly when it changes the coset
  have hstep : ∀ x : ZMod p × ZMod q, pt n c (x.1 + r ^ x.2.val) x.2 = pt n c x.1 x.2 * n :=
    fun x => inv_mul_eq_iff_eq_mul.1 (h.pt_step hp hn hn1 hconj x.1 x.2).1
  have key : ∀ x y : ZMod p × ZMod q, pt n c y.1 y.2 = pt n c x.1 x.2 * n → x.1 ≠ y.1 := by
    intro x y hxy
    have h5 := congrArg Prod.fst (hbij.1 (a₁ := y) (a₂ := (x.1 + r ^ x.2.val, x.2))
      (hxy.trans (hstep x).symm))
    rw [h5]
    simpa using pow_ne_zero x.2.val hr0
  have key' : ∀ x y : ZMod p × ZMod q,
      (y.1 = x.1 ∧ y.2 = x.2 + 1) ∨ (y.1 = x.1 + r ^ x.2.val ∧ y.2 = x.2) → x.1 ≠ y.1 →
        pt n c y.1 y.2 = pt n c x.1 x.2 * n := by
    rintro x y (⟨h4, -⟩ | ⟨h4, h5⟩) hne
    · exact absurd h4.symm hne
    · rw [h4, h5, hstep]
  simp only [Function.comp, decide_eq_true_eq, isAcross_mk]
  change (∃ g, s(pt n c x.1 x.2, pt n c y.1 y.2) = s(g, g * n)) ↔ _
  constructor
  · rintro ⟨g, hg⟩
    rcases Sym2.eq_iff.1 hg with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact key x y (by rw [h4, h5])
    · exact (key y x (by rw [h4, h5])).symm
  · intro hne
    rw [mem_edgeSet, coordGraph, fromRel_adj] at hadj
    rcases hadj.2 with h4 | h4
    · exact ⟨_, by rw [key' x y h4 hne]⟩
    · exact ⟨_, by rw [key' y x h4 hne.symm, Sym2.eq_swap]⟩

end Group

end FairOrderPQ
