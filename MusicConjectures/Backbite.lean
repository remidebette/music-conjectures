import Mathlib

/-!
# Hamiltonian paths and backbites

A **Hamiltonian path** of a graph visits every vertex once. A **backbite** changes one edge of it:
on the path `w₁ … wₙ`, when `w₁` is joined to `wₖ` (`k ≥ 3`) the edge `w₁wₖ` is added and the edge
`wₖ₋₁wₖ` removed, giving the path `wₖ₋₁ … w₁ wₖ … wₙ`. A path and its reverse are the same path,
so the move can be made at either end; `k = n` is allowed.

The move and the question whether backbites link all the Hamiltonian paths of a graph are those of
A. Kazazi, "Connectivity of the reconfiguration graph of Hamiltonian paths", arXiv:2610.05068
(2026): the move p. 1 and Observation 2.1 p. 3, Conjecture 7.8 p. 9. **Second hand**: the paper was
read by our bibliography search, not in this work, and its report gives these pages
(`notes/problems/arxiv-2610.05068.md`). The definitions are theirs; the Lean wording is ours.

Here a path is a list of vertices (`IsHamPath`), linked to the paths of Mathlib's walks by
`isHamPath_iff_walk`. `BackbiteAt G l l'`: `l'` is a backbite of `l` at its first vertex (with `j`
the position of `wₖ` counted from `0`, so `j = k - 1 ≥ 2`). `Move` adds the reversal, so a move
at the other end is a reversal then a backbite. `BackbiteLinked G`: any two Hamiltonian paths are
joined by moves (the reflexive-transitive closure). Moves keep a path Hamiltonian
(`IsHamPath.move`) and can be undone (`Linked.symm`), so this is the connectedness of the paper's
reconfiguration graph.

Also here: invariance under graph isomorphisms (`BackbiteLinked.iso`), and two open statements,
as definitions of propositions (not proved): our conjecture for vertex-transitive graphs
(`VertexTransitiveConjecture`, refuted in `MusicConjectures.BackbiteStuck`) and the paper's
Conjecture 7.8 (`KazaziConjecture`).
-/

namespace MusicConjectures.Backbite

open List

variable {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)

/-- A Hamiltonian path, as the list of its vertices: each vertex once, consecutive ones joined. -/
def IsHamPath (l : List V) : Prop :=
  l.Nodup ∧ (∀ v, v ∈ l) ∧ l.IsChain G.Adj

/-- A backbite at the first vertex (Kazazi, arXiv:2610.05068, p. 1 and Observation 2.1 p. 3,
second hand): the first vertex `l[0]` is joined to `l[j]` with `j ≥ 2`; the first `j` vertices
are reversed. -/
def BackbiteAt (l l' : List V) : Prop :=
  ∃ j, 2 ≤ j ∧ ∃ h : j < l.length,
    G.Adj (l[0]'(by omega)) l[j] ∧ l' = (l.take j).reverse ++ l.drop j

/-- One move: a backbite at the first vertex, or reading the path the other way. -/
def Move (l l' : List V) : Prop :=
  BackbiteAt G l l' ∨ l' = l.reverse

/-- Joined by moves. -/
def Linked : List V → List V → Prop :=
  Relation.ReflTransGen (Move G)

/-- **Backbites link all Hamiltonian paths** of `G`, a path and its reverse being one path
(Kazazi's question, arXiv:2610.05068; the Lean wording ours). -/
def BackbiteLinked : Prop :=
  ∀ l l', IsHamPath G l → IsHamPath G l' → Linked G l l'

variable {G H}

theorem IsHamPath.reverse {l : List V} (h : IsHamPath G l) : IsHamPath G l.reverse :=
  ⟨nodup_reverse.mpr h.1, fun v => mem_reverse.mpr (h.2.1 v), isChain_reverse.mpr
    (h.2.2.imp fun _ _ hab => hab.symm)⟩

theorem IsHamPath.backbite {l l' : List V} (hl : IsHamPath G l) (h : BackbiteAt G l l') :
    IsHamPath G l' := by
  obtain ⟨j, hj2, hj, hadj, rfl⟩ := h
  have hp : (l.take j).reverse ++ l.drop j ~ l := by
    calc _ ~ l.take j ++ l.drop j := (reverse_perm _).append_right _
      _ = l := take_append_drop j l
  refine ⟨hp.nodup_iff.mpr hl.1, fun v => hp.mem_iff.mpr (hl.2.1 v), ?_⟩
  rw [isChain_append]
  refine ⟨isChain_reverse.mpr ((hl.2.2.take j).imp fun _ _ hab => hab.symm), hl.2.2.drop j, ?_⟩
  intro x hx y hy
  rw [getLast?_reverse, head?_take, if_neg (by omega), head?_eq_getElem?,
    getElem?_eq_getElem (by omega), Option.mem_some_iff] at hx
  rw [head?_drop, getElem?_eq_getElem hj, Option.mem_some_iff] at hy
  rw [← hx, ← hy]
  exact hadj

theorem IsHamPath.move {l l' : List V} (hl : IsHamPath G l) (h : Move G l l') :
    IsHamPath G l' := by
  rcases h with h | rfl
  · exact hl.backbite h
  · exact hl.reverse

theorem Linked.isHamPath {l l' : List V} (h : Linked G l l') (hl : IsHamPath G l) :
    IsHamPath G l' := by
  induction h with
  | refl => exact hl
  | tail _ hm ih => exact ih.move hm

/-- A backbite is undone by a backbite at the same place. -/
theorem backbiteAt_symm {l l' : List V} (hl : IsHamPath G l) (h : BackbiteAt G l l') :
    BackbiteAt G l' l := by
  obtain ⟨j, hj2, hj, hadj, rfl⟩ := h
  have hlt : ((l.take j).reverse ++ l.drop j).length = l.length := by
    simp only [length_append, length_reverse, length_take, length_drop]; omega
  have htl : (l.take j).reverse.length = j := by simp; omega
  refine ⟨j, hj2, by omega, ?_, ?_⟩
  · have e0 : ((l.take j).reverse ++ l.drop j)[0]'(by omega) = l[j - 1] := by
      rw [getElem_append_left (by omega), getElem_reverse, getElem_take]
      congr 1; simp; omega
    have ej : ((l.take j).reverse ++ l.drop j)[j]'(by omega) = l[j] := by
      rw [getElem_append_right (by omega), getElem_drop]
      congr 1; omega
    rw [e0, ej]
    have := isChain_iff_getElem.mp hl.2.2 (j - 1) (by omega)
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using this
  · rw [take_left' htl, drop_left' htl, reverse_reverse, take_append_drop]

theorem move_symm {l l' : List V} (hl : IsHamPath G l) (h : Move G l l') : Move G l' l := by
  rcases h with h | rfl
  · exact Or.inl (backbiteAt_symm hl h)
  · exact Or.inr (reverse_reverse l).symm

/-- Moves between Hamiltonian paths go both ways. -/
theorem Linked.symm {l l' : List V} (h : Linked G l l') (hl : IsHamPath G l) : Linked G l' l := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hab hm ih =>
    exact Relation.ReflTransGen.head (move_symm (Linked.isHamPath hab hl) hm) ih

theorem Linked.trans {a b c : List V} (h₁ : Linked G a b) (h₂ : Linked G b c) : Linked G a c :=
  Relation.ReflTransGen.trans h₁ h₂

theorem Linked.reverse (l : List V) : Linked G l l.reverse :=
  Relation.ReflTransGen.single (Or.inr rfl)

/-! ### Maps and isomorphisms -/

theorem backbiteAt_map {f : V → W} (hf : ∀ x y, G.Adj x y → H.Adj (f x) (f y))
    {l l' : List V} (h : BackbiteAt G l l') : BackbiteAt H (l.map f) (l'.map f) := by
  obtain ⟨j, hj2, hj, hadj, rfl⟩ := h
  refine ⟨j, hj2, by simpa using hj, ?_, ?_⟩
  · simpa using hf _ _ hadj
  · simp [map_take, map_drop, map_reverse]

/-- A map keeping the edges keeps the moves. -/
theorem Linked.map {f : V → W} (hf : ∀ x y, G.Adj x y → H.Adj (f x) (f y)) {l l' : List V}
    (h : Linked G l l') : Linked H (l.map f) (l'.map f) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hm ih =>
    refine ih.tail ?_
    rcases hm with hm | rfl
    · exact Or.inl (backbiteAt_map hf hm)
    · exact Or.inr map_reverse

theorem IsHamPath.map {f : V → W} (hf : ∀ x y, G.Adj x y → H.Adj (f x) (f y))
    (hinj : Function.Injective f) (hsurj : Function.Surjective f) {l : List V}
    (h : IsHamPath G l) : IsHamPath H (l.map f) := by
  refine ⟨h.1.map hinj, fun w => ?_, ?_⟩
  · obtain ⟨v, rfl⟩ := hsurj w
    exact mem_map_of_mem (h.2.1 v)
  · exact isChain_map_of_isChain f (fun _ _ hab => hf _ _ hab) h.2.2

/-- **Invariance under isomorphism.** -/
theorem BackbiteLinked.iso (φ : G ≃g H) (h : BackbiteLinked G) : BackbiteLinked H := by
  intro l l' hl hl'
  have hsymm : ∀ x y, H.Adj x y → G.Adj (φ.symm x) (φ.symm y) := fun x y hxy =>
    φ.symm.map_adj_iff.mpr hxy
  have hφ : ∀ x y, G.Adj x y → H.Adj (φ x) (φ y) := fun x y hxy => φ.map_adj_iff.mpr hxy
  have key := (h _ _ (hl.map hsymm φ.symm.injective φ.symm.surjective)
    (hl'.map hsymm φ.symm.injective φ.symm.surjective)).map hφ
  simpa [map_map, Function.comp_def] using key

/-! ### Counting along an isomorphism -/

/-- A path whose two ends are joined: a Hamiltonian cycle with one edge left out. -/
def EndsJoined (G : SimpleGraph V) (l : List V) : Prop :=
  ∃ a b, l.head? = some a ∧ l.getLast? = some b ∧ G.Adj a b

/-- An isomorphism matches the Hamiltonian paths, and those with joined ends. -/
theorem card_hamPaths_iso (φ : G ≃g H) :
    Nat.card {l // IsHamPath G l} = Nat.card {l // IsHamPath H l} ∧
      Nat.card {l // IsHamPath G l ∧ EndsJoined G l} =
        Nat.card {l // IsHamPath H l ∧ EndsJoined H l} := by
  have hφ : ∀ x y, G.Adj x y → H.Adj (φ x) (φ y) := fun x y h => φ.map_adj_iff.mpr h
  have hψ : ∀ x y, H.Adj x y → G.Adj (φ.symm x) (φ.symm y) := fun x y h =>
    φ.symm.map_adj_iff.mpr h
  have h1 : ∀ l : List V, (l.map φ).map φ.symm = l := fun l => by simp [map_map, Function.comp_def]
  have h2 : ∀ l : List W, (l.map φ.symm).map φ = l := fun l => by
    simp [map_map, Function.comp_def]
  have hj : ∀ l : List V, EndsJoined G l → EndsJoined H (l.map φ) := by
    rintro l ⟨a, b, ha, hb, hab⟩
    exact ⟨φ a, φ b, by simp [head?_map, ha], by simp [getLast?_map, hb], hφ _ _ hab⟩
  have hj' : ∀ l : List W, EndsJoined H l → EndsJoined G (l.map φ.symm) := by
    rintro l ⟨a, b, ha, hb, hab⟩
    exact ⟨φ.symm a, φ.symm b, by simp [head?_map, ha], by simp [getLast?_map, hb], hψ _ _ hab⟩
  constructor
  · exact Nat.card_congr
      { toFun := fun x => ⟨x.1.map φ, x.2.map hφ φ.injective φ.surjective⟩
        invFun := fun y => ⟨y.1.map φ.symm, y.2.map hψ φ.symm.injective φ.symm.surjective⟩
        left_inv := fun x => Subtype.ext (h1 x.1)
        right_inv := fun y => Subtype.ext (h2 y.1) }
  · exact Nat.card_congr
      { toFun := fun x => ⟨x.1.map φ, x.2.1.map hφ φ.injective φ.surjective, hj _ x.2.2⟩
        invFun := fun y => ⟨y.1.map φ.symm, y.2.1.map hψ φ.symm.injective φ.symm.surjective,
          hj' _ y.2.2⟩
        left_inv := fun x => Subtype.ext (h1 x.1)
        right_inv := fun y => Subtype.ext (h2 y.1) }

/-- A path of at least two vertices is not its own reverse, so the Hamiltonian paths read both
ways are twice the paths. -/
theorem IsHamPath.reverse_ne {l : List V} (hl : IsHamPath G l) (h2 : 2 ≤ l.length) :
    l.reverse ≠ l := by
  intro h
  have h0 := congrArg (·[0]?) h
  simp only [getElem?_reverse (by omega : 0 < l.length)] at h0
  rw [getElem?_eq_getElem (by omega), getElem?_eq_getElem (by omega), Option.some.injEq] at h0
  have := (hl.1.getElem_inj_iff (i := l.length - 1 - 0) (j := 0)).mp h0
  omega

/-! ### Walks -/

theorem exists_walk_of_isChain :
    ∀ (a : V) (t : List V), (a :: t).IsChain G.Adj → ∃ b, ∃ p : G.Walk a b, p.support = a :: t
  | a, [], _ => ⟨a, .nil, rfl⟩
  | a, b :: t, h => by
    rw [isChain_cons_cons] at h
    obtain ⟨c, p, hp⟩ := exists_walk_of_isChain b t h.2
    exact ⟨c, .cons h.1 p, by simp [hp]⟩

/-- **The bridge to Mathlib's walks**: on a nonempty vertex type, a Hamiltonian path in the sense
here is the support of a Hamiltonian walk (`SimpleGraph.Walk.IsHamiltonian`). -/
theorem isHamPath_iff_walk [Nonempty V] [DecidableEq V] (l : List V) :
    IsHamPath G l ↔ ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian ∧ p.support = l := by
  constructor
  · rintro ⟨hnd, hmem, hch⟩
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨a, t, rfl⟩ := exists_cons_of_ne_nil (ne_nil_of_mem (hmem v))
    obtain ⟨b, p, hp⟩ := exists_walk_of_isChain a t hch
    refine ⟨a, b, p, fun x => ?_, hp⟩
    rw [hp]
    exact count_eq_one_of_mem hnd (hmem x)
  · rintro ⟨a, b, p, hp, rfl⟩
    exact ⟨hp.isPath.support_nodup, hp.mem_support, p.isChain_adj_support⟩

/-! ### Open statements (definitions of propositions; nothing here proves them) -/

/-- **A conjecture of ours, now known to fail** (`notes/problems/arxiv-2610.05068.md`): on a finite
connected graph whose automorphisms move any vertex to any other, backbites link all Hamiltonian
paths. It holds in the cases proved in `MusicConjectures.BackbiteTriads` and
`MusicConjectures.BackbiteNotes`. It fails on the cubic Cayley graph G_20 of P. Wu and Q. Peng
(Zenodo doi:10.5281/zenodo.24621623, 2026, second hand through our bibliography
search): a Hamiltonian path of it (ours, computed 2026-12-04, `scripts/backbite_stuck.py`) is not
linked to its translate by one layer. **Refuted**: `BackbiteStuck.not_vertexTransitiveConjecture`
proves its negation. -/
def VertexTransitiveConjecture : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.Connected →
    (∀ x y : V, ∃ φ : G ≃g G, φ x = y) → BackbiteLinked G

/-- **Kazazi's Conjecture 7.8** (arXiv:2610.05068, p. 9, second hand through our
bibliography search; unproved): when every vertex has at least half as many neighbours as there
are vertices, backbites link all Hamiltonian paths. The Lean wording is ours. -/
def KazaziConjecture : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, Fintype.card V ≤ 2 * G.degree v) → BackbiteLinked G

end MusicConjectures.Backbite
