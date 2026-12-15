module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Action.TypeTags
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring.Basic
public import MusicConjectures.Regions.FundamentalDomains
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Ring.RingNF

/-!
# Connected fundamental domains of a periodic graph (our own generalisation)

The square-grid case comes from MathOverflow question 92966 (D. Feldman, 2012),
https://mathoverflow.net/questions/92966, and its one answer (R. Bacher, 2012): see
`MusicConjectures.FundamentalDomains` and `notes/problems/mo-92966.md`. Widening it to other
graphs is this repository's own idea, not the source's.

Setting: a graph `G` on `V` and a group `Γ` acting on `V`. A fundamental domain is a set of
vertices holding exactly one vertex of each orbit (`IsFundamentalDomain`); a connected one is
moreover in one piece as an induced subgraph (`IsConnectedDomain`). One step (`Step`) either
moves the whole domain by an element of `Γ` or replaces one vertex by another; a swap alone
(`PureSwap`) is the second kind only. `AllLinked G Γ` says that any two connected fundamental
domains are joined by steps through connected fundamental domains.

On a note grid the cells may be square pads, hexagonal pads (the Tonnetz with steps 4 and 3
and its six neighbours), or the triangles of the Tonnetz joined by a side, whose 24 orbits on
the 12-note clock are the 24 major and minor triads.

What is proved here:

- moving a (connected) fundamental domain by `Γ` gives one, when `Γ` acts by automorphisms, and
  `Step` is symmetric between fundamental domains;
- **the bridge** (`swaps_of_allLinked`, `mo92966_of_allLinked`): for a subgroup `L` of finite
  index of `ℤⁿ` acting by translation on the square grid, the connected domains of this module
  are those of `MusicConjectures.FundamentalDomains`, and `AllLinked` gives the chains of
  `FundamentalDomains.Swap` that the statement kept for MathOverflow 92966 asks for;
- **swaps alone are not enough** (`not_pureSwap_column`): on the square grid of `ℤ²` with the
  points whose second coordinate is even, a connected domain is two cells one above the other,
  a swap keeps it in its column, and the next column is never reached;
- **the statement for any graph is false** (`not_allLinked_comb`, `not_general`): on a comb
  (an infinite path with one tooth on each vertex) with `ℤ` moving it two vertices along, the
  connected domains are two neighbouring vertices of the path with their teeth; no swap changes
  such a domain, and moving by `ℤ` keeps the parity of its first vertex. The graph is connected,
  the action free, with four orbits. Its folded graph (the orbits, joined when an edge of `G`
  joins them) has cut vertices. Restricting to Cayley graphs is not enough either: with a
  subgroup that is not normal it fails too (the free group example of
  `notes/problems/mo-92966.md`, `scripts/leaf_exchange.py --free`). The draft
  `notes/drafts/periodic-swaps.lean` therefore asks that the folded graph have no cut vertex,
  which holds for Cayley graphs with a normal subgroup (the square, hexagonal and triangle
  patterns among them). With that hypothesis the claim is proved in
  `FoldedGraph` (`allLinked_of_noCutOrbit`), and for the square grid of `ℤⁿ`
  in `MusicConjectures.GridSwaps` (`allLinked_grid`, `mo92966_main`).

Mathlib results relied on: `SimpleGraph.Connected.map`, `AddSubgroup.IsComplement.finite_left`
(on the grid a fundamental domain is a left complement of `L`), `Relation.ReflTransGen.lift`.
-/

@[expose] public section

namespace Regions.Periodic

open FundamentalDomains (grid grid_adj_add Swap image_add_eq_vadd isComplement_iff_existsUnique_sub_mem)
open Pointwise

section General

variable {V : Type*} (G : SimpleGraph V) (Γ : Type*) [Group Γ] [MulAction Γ V]

/-- A fundamental domain for the action of `Γ`: exactly one vertex in each orbit. -/
def IsFundamentalDomain (D : Set V) : Prop :=
  ∀ x : V, ∃! d : V, d ∈ D ∧ ∃ γ : Γ, γ • d = x

/-- A fundamental domain that is connected as a vertex-induced subgraph of `G`. -/
def IsConnectedDomain (D : Set V) : Prop :=
  IsFundamentalDomain Γ D ∧ (G.induce D).Connected

/-- One step: the domain moved by an element of `Γ`, or one vertex replaced by another. -/
def Step (D E : Set V) : Prop :=
  (∃ γ : Γ, E = (γ • ·) '' D) ∨ ∃ x ∈ D, ∃ y : V, E = insert y (D \ {x})

/-- A swap alone: one vertex replaced by another, the domain not moved. -/
def PureSwap (D E : Set V) : Prop :=
  ∃ x ∈ D, ∃ y : V, E = insert y (D \ {x})

/-- Any two connected fundamental domains are joined by steps through connected fundamental
domains. -/
def AllLinked : Prop :=
  ∀ D E : {D : Set V // IsConnectedDomain G Γ D},
    Relation.ReflTransGen (fun A B : {D : Set V // IsConnectedDomain G Γ D} => Step Γ A.1 B.1) D E

/-- `Γ` acts by automorphisms of `G`. -/
def ActsByAutomorphisms : Prop :=
  ∀ (γ : Γ) (x y : V), G.Adj x y → G.Adj (γ • x) (γ • y)

variable {G Γ}

/-- A fundamental domain moved by `γ` is a fundamental domain. -/
theorem IsFundamentalDomain.image_smul {D : Set V} (h : IsFundamentalDomain Γ D) (γ : Γ) :
    IsFundamentalDomain Γ ((γ • ·) '' D) := by
  intro x
  obtain ⟨d, ⟨hd, δ, hδ⟩, hu⟩ := h x
  refine ⟨γ • d, ⟨⟨d, hd, rfl⟩, δ * γ⁻¹, by rw [mul_smul, inv_smul_smul, hδ]⟩, ?_⟩
  rintro _ ⟨⟨e, he, rfl⟩, ε, hε⟩
  have : e = d := hu e ⟨he, ε * γ, by rw [mul_smul]; exact hε⟩
  rw [this]

/-- A connected set of vertices moved by `γ` is connected, when `Γ` acts by automorphisms. -/
theorem connected_image_smul (hG : ActsByAutomorphisms G Γ) {D : Set V}
    (h : (G.induce D).Connected) (γ : Γ) : (G.induce ((γ • ·) '' D)).Connected := by
  let f : G.induce D →g G.induce ((γ • ·) '' D) :=
    { toFun := fun x => ⟨γ • x.1, x.1, x.2, rfl⟩
      map_rel' := fun {x y} hxy => by
        simpa using hG γ x.1 y.1 (by simpa using hxy) }
  refine h.map f ?_
  rintro ⟨_, y, hy, rfl⟩
  exact ⟨⟨y, hy⟩, rfl⟩

/-- A connected fundamental domain moved by `γ` is one, when `Γ` acts by automorphisms. -/
theorem IsConnectedDomain.image_smul (hG : ActsByAutomorphisms G Γ) {D : Set V}
    (h : IsConnectedDomain G Γ D) (γ : Γ) : IsConnectedDomain G Γ ((γ • ·) '' D) :=
  ⟨h.1.image_smul γ, connected_image_smul hG h.2 γ⟩

/-- Two vertices of a fundamental domain in one orbit are equal. -/
theorem IsFundamentalDomain.eq_of_smul {D : Set V} (h : IsFundamentalDomain Γ D) {d e : V}
    (hd : d ∈ D) (he : e ∈ D) (γ : Γ) (hγ : γ • d = e) : d = e := by
  obtain ⟨c, -, hc⟩ := h e
  exact (hc d ⟨hd, γ, hγ⟩).trans (hc e ⟨he, 1, one_smul _ _⟩).symm

/-- `Step` is symmetric between fundamental domains. -/
theorem Step.symm {D E : Set V} (hD : IsFundamentalDomain Γ D) (hE : IsFundamentalDomain Γ E)
    (h : Step Γ D E) : Step Γ E D := by
  rcases h with ⟨γ, rfl⟩ | ⟨x, hx, y, rfl⟩
  · exact Or.inl ⟨γ⁻¹, by simp⟩
  · refine Or.inr ⟨y, Set.mem_insert _ _, x, ?_⟩
    by_cases hyx : y = x
    · subst hyx
      ext z
      by_cases hz : z = y <;> simp [hz, hx]
    · have hyD : y ∉ D := by
        intro hyD
        obtain ⟨d, ⟨hdE, γ, hγ⟩, -⟩ := hE x
        rcases hdE with rfl | ⟨hdD, hdx⟩
        · exact hyx (hD.eq_of_smul hyD hx γ hγ)
        · exact hdx (hD.eq_of_smul hdD hx γ hγ)
      ext z
      by_cases hz : z = x
      · simp [hz, hx]
      · by_cases hzy : z = y
        · subst hzy
          simp [hyD, hz]
        · simp [hz, hzy]

end General

/-! ## The bridge to the square grid of MathOverflow 92966 -/

section Grid

variable {n : ℕ} (L : AddSubgroup (Fin n → ℤ))

/-- `L` acts on `ℤⁿ` by translation (written multiplicatively, as `Multiplicative L`). -/
theorem smul_eq (γ : Multiplicative L) (x : Fin n → ℤ) :
    γ • x = ((Multiplicative.toAdd γ : L) : Fin n → ℤ) + x :=
  rfl

/-- A point reaches another by `L` exactly when their difference is in `L`. -/
theorem exists_smul_eq_iff (d x : Fin n → ℤ) :
    (∃ γ : Multiplicative L, γ • d = x) ↔ x - d ∈ L := by
  constructor
  · rintro ⟨γ, rfl⟩
    simp [smul_eq]
  · intro h
    exact ⟨Multiplicative.ofAdd ⟨x - d, h⟩, by simp⟩

/-- A fundamental domain for `L` acting by translation is a left complement of `L`
(`AddSubgroup.IsComplement`). -/
theorem isFundamentalDomain_iff_isComplement (S : Set (Fin n → ℤ)) :
    IsFundamentalDomain (Multiplicative L) S ↔ AddSubgroup.IsComplement S L := by
  simp only [IsFundamentalDomain, exists_smul_eq_iff, isComplement_iff_existsUnique_sub_mem]

/-- On a finite set, the fundamental domains of this module are those of
`MusicConjectures.FundamentalDomains`. -/
theorem isFundamentalDomain_iff (D : Finset (Fin n → ℤ)) :
    IsFundamentalDomain (Multiplicative L) (D : Set (Fin n → ℤ)) ↔
      FundamentalDomains.IsFundamentalDomain L D := by
  simp only [IsFundamentalDomain, FundamentalDomains.IsFundamentalDomain, Finset.mem_coe,
    exists_smul_eq_iff]

/-- On a finite set, the connected domains of this module on `grid n` are those of
`MusicConjectures.FundamentalDomains`. -/
theorem isConnectedDomain_iff (D : Finset (Fin n → ℤ)) :
    IsConnectedDomain (grid n) (Multiplicative L) (D : Set (Fin n → ℤ)) ↔
      FundamentalDomains.IsConnectedDomain L D := by
  rw [IsConnectedDomain, FundamentalDomains.IsConnectedDomain, isFundamentalDomain_iff]

/-- The grid's translations are automorphisms. -/
theorem actsByAutomorphisms_grid : ActsByAutomorphisms (grid n) (Multiplicative L) := by
  intro γ x y h
  simpa [smul_eq, add_comm] using grid_adj_add h ((Multiplicative.toAdd γ : L) : Fin n → ℤ)

variable {L}

/-- When `L` has finite index, a fundamental domain is finite (one point per class). -/
theorem IsFundamentalDomain.finite (hL : L.FiniteIndex) {S : Set (Fin n → ℤ)}
    (h : IsFundamentalDomain (Multiplicative L) S) : S.Finite :=
  ((isFundamentalDomain_iff_isComplement L S).mp h).finite_left

/-- A step between finite sets gives a `FundamentalDomains.Swap`: moving by `L` is a
translation, and replacing one point keeps all points but one. -/
theorem swap_of_step {A B : Finset (Fin n → ℤ)}
    (h : Step (Multiplicative L) (A : Set (Fin n → ℤ)) (B : Set (Fin n → ℤ))) : Swap A B := by
  rcases h with ⟨γ, hγ⟩ | ⟨x, hx, y, hB⟩
  · refine ⟨-((Multiplicative.toAdd γ : L) : Fin n → ℤ), ?_⟩
    have hsub : A ⊆ -((Multiplicative.toAdd γ : L) : Fin n → ℤ) +ᵥ B := fun z hz => by
      have : γ • z ∈ (B : Set (Fin n → ℤ)) := by rw [hγ]; exact ⟨z, hz, rfl⟩
      exact Finset.mem_neg_vadd_finset_iff.mpr this
    rw [image_add_eq_vadd, Finset.inter_eq_left.mpr hsub]
    omega
  · refine ⟨0, ?_⟩
    have hsub : A.erase x ⊆ A ∩ B := fun z hz => by
      obtain ⟨hzx, hzA⟩ := Finset.mem_erase.mp hz
      have : z ∈ (B : Set (Fin n → ℤ)) := by rw [hB]; exact Or.inr ⟨hzA, hzx⟩
      exact Finset.mem_inter.mpr ⟨hzA, this⟩
    rw [image_add_eq_vadd, zero_vadd]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hx] at h1
    have h2 : 0 < A.card := Finset.card_pos.mpr ⟨x, hx⟩
    omega

/-- **The bridge.** If the general claim holds for `L` acting on the square grid, then any two
connected fundamental domains of `MusicConjectures.FundamentalDomains` are joined by swaps
through connected fundamental domains, as the statement kept for MathOverflow 92966 asks. -/
theorem swaps_of_allLinked (hL : L.FiniteIndex) (h : AllLinked (grid n) (Multiplicative L)) :
    ∀ D E : {D : Finset (Fin n → ℤ) // FundamentalDomains.IsConnectedDomain L D},
      Relation.ReflTransGen
        (fun A B : {D : Finset (Fin n → ℤ) // FundamentalDomains.IsConnectedDomain L D} =>
          Swap A.1 B.1) D E := by
  intro D E
  let f : {S : Set (Fin n → ℤ) // IsConnectedDomain (grid n) (Multiplicative L) S} →
      {D : Finset (Fin n → ℤ) // FundamentalDomains.IsConnectedDomain L D} := fun S =>
    ⟨(S.2.1.finite hL).toFinset,
      (isConnectedDomain_iff L _).mp (by rw [Set.Finite.coe_toFinset]; exact S.2)⟩
  have hf : ∀ D : {D : Finset (Fin n → ℤ) // FundamentalDomains.IsConnectedDomain L D},
      f ⟨D.1, (isConnectedDomain_iff L _).mpr D.2⟩ = D := fun D =>
    Subtype.ext (by simp [f])
  have := Relation.ReflTransGen.lift
    (p := fun A B : {D : Finset (Fin n → ℤ) // FundamentalDomains.IsConnectedDomain L D} =>
      Swap A.1 B.1) f
    (fun A B hAB => swap_of_step (L := L) (A := (f A).1) (B := (f B).1)
      (by simp only [f, Set.Finite.coe_toFinset]; exact hAB))
    _ _ (h ⟨D.1, (isConnectedDomain_iff L _).mpr D.2⟩ ⟨E.1, (isConnectedDomain_iff L _).mpr E.2⟩)
  rwa [Function.onFun, hf, hf] at this

/-- The bridge for every `n` and `L`: the general claim on the square grids gives the statement
kept for MathOverflow 92966 (`notes/drafts/mo-92966.lean`). -/
theorem mo92966_of_allLinked
    (h : ∀ (n : ℕ) (L : AddSubgroup (Fin n → ℤ)), L.FiniteIndex →
      AllLinked (grid n) (Multiplicative L)) :
    ∀ (n : ℕ) (L : AddSubgroup (Fin n → ℤ)), L.FiniteIndex →
      ∀ D E : {D : Finset (Fin n → ℤ) // FundamentalDomains.IsConnectedDomain L D},
        Relation.ReflTransGen
          (fun A B : {D : Finset (Fin n → ℤ) // FundamentalDomains.IsConnectedDomain L D} =>
            Swap A.1 B.1) D E :=
  fun n L hL => swaps_of_allLinked hL (h n L hL)

end Grid


/-! ## Swaps alone are not enough: a domain kept in its column -/

section Column

/-- The points of `ℤ²` whose second coordinate is even: a subgroup of index 2. Its two classes
are the even and the odd rows. -/
def evenRows : AddSubgroup (Fin 2 → ℤ) where
  carrier := {p | Even (p 1)}
  add_mem' := fun {a b} ha hb => by
    show Even (a 1 + b 1)
    exact ha.add hb
  zero_mem' := by
    show Even (0 : ℤ)
    exact ⟨0, rfl⟩
  neg_mem' := fun {a} ha => by
    show Even (-a 1)
    exact ha.neg

theorem mem_evenRows {p : Fin 2 → ℤ} : p ∈ evenRows ↔ Even (p 1) :=
  Iff.rfl

/-- In a fundamental domain for `evenRows`, two cells joined by a side are one above the
other: they keep their first coordinate. -/
theorem column_eq_of_adj {D : Set (Fin 2 → ℤ)}
    (hD : IsFundamentalDomain (Multiplicative evenRows) D) {u v : D}
    (huv : ((grid 2).induce D).Adj u v) : u.1 0 = v.1 0 := by
  have h : (grid 2).Adj u.1 v.1 := by simpa using huv
  have hne : u.1 ≠ v.1 := h.ne
  -- two different cells of `D` are in different rows mod 2
  have key : ∀ x y : Fin 2 → ℤ, x ∈ D → y ∈ D → x ≠ y → ∀ i : Fin 2,
      y = x + Pi.single i 1 → x 0 = y 0 := by
    intro x y hx hy hxy i hi
    fin_cases i
    · exfalso
      apply hxy
      refine hD.eq_of_smul hx hy _ ((exists_smul_eq_iff evenRows x y).mpr ?_).choose_spec
      rw [mem_evenRows, hi]
      simp
    · rw [hi]
      simp
  simp only [grid, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact key u.1 v.1 u.2 v.2 hne i hi
  · exact (key v.1 u.1 v.2 u.2 hne.symm i hi).symm

/-- In a connected fundamental domain for `evenRows`, all cells have the same first
coordinate. -/
theorem column_eq {D : Set (Fin 2 → ℤ)}
    (hD : IsConnectedDomain (grid 2) (Multiplicative evenRows) D) {u v : Fin 2 → ℤ}
    (hu : u ∈ D) (hv : v ∈ D) : u 0 = v 0 := by
  obtain ⟨p⟩ := hD.2.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  have : ∀ (x y : D), ((grid 2).induce D).Walk x y → x.1 0 = y.1 0 := by
    intro x y w
    induction w with
    | nil => rfl
    | cons h _ ih => exact (column_eq_of_adj hD.1 h).trans ih
  exact this _ _ p

/-- The column `{(a, 0), (a, 1)}`. -/
def column (a : ℤ) : Set (Fin 2 → ℤ) :=
  {![a, 0], ![a, 1]}

theorem isConnectedDomain_column (a : ℤ) :
    IsConnectedDomain (grid 2) (Multiplicative evenRows) (column a) := by
  refine ⟨?_, ?_⟩
  · intro x
    simp only [exists_smul_eq_iff, mem_evenRows]
    rcases Int.even_or_odd (x 1) with hx | hx
    · refine ⟨![a, 0], ⟨Or.inl rfl, by simpa using hx⟩, ?_⟩
      rintro d ⟨rfl | rfl, hd⟩
      · rfl
      · exfalso
        simp only [Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at hd
        rw [Int.even_sub] at hd
        exact Int.not_even_one (hd.mp hx)
    · refine ⟨![a, 1], ⟨Or.inr rfl, ?_⟩, ?_⟩
      · simp only [Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [Int.even_sub]
        exact ⟨fun h => absurd h (Int.not_even_iff_odd.mpr hx), fun h => absurd h Int.not_even_one⟩
      · rintro d ⟨rfl | rfl, hd⟩
        · exfalso
          simp only [Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero] at hd
          exact Int.not_even_iff_odd.mpr hx hd
        · rfl
  · have hadj : (grid 2).Adj ![a, 0] ![a, 1] := by
      simp only [grid, SimpleGraph.fromRel_adj]
      refine ⟨by simp [funext_iff, Fin.forall_fin_two], Or.inl ⟨1, ?_⟩⟩
      ext i
      fin_cases i <;> simp
    rw [SimpleGraph.connected_iff]
    refine ⟨?_, ⟨⟨![a, 0], Or.inl rfl⟩⟩⟩
    have hr : ∀ w : column a, ((grid 2).induce (column a)).Reachable ⟨![a, 0], Or.inl rfl⟩ w := by
      rintro ⟨w, rfl | rfl⟩
      · rfl
      · exact SimpleGraph.Adj.reachable (by simpa using hadj)
    intro u v
    exact (hr u).symm.trans (hr v)

/-- A swap keeps a connected fundamental domain for `evenRows` in its column. -/
theorem column_of_pureSwap {A B : Set (Fin 2 → ℤ)}
    (hA : IsConnectedDomain (grid 2) (Multiplicative evenRows) A)
    (hB : IsConnectedDomain (grid 2) (Multiplicative evenRows) B) (h : PureSwap A B) {c : ℤ}
    (hc : ∀ p ∈ A, p 0 = c) : ∀ p ∈ B, p 0 = c := by
  obtain ⟨x, hx, y, rfl⟩ := h
  -- the cell of `A` in the other row than `x` stays in `B`
  obtain ⟨d, ⟨hd, γ, hγ⟩, -⟩ := hA.1 (x + Pi.single 1 1)
  have hdx : d ≠ x := by
    rintro rfl
    have := (exists_smul_eq_iff evenRows d (d + Pi.single 1 1)).mp ⟨γ, hγ⟩
    rw [mem_evenRows] at this
    simp at this
  have hdB : d ∈ insert y (A \ {x}) := Or.inr ⟨hd, hdx⟩
  intro p hp
  rw [column_eq hB hp hdB]
  exact hc d hd

/-- **Swaps alone are not enough.** On the square grid of `ℤ²` with `evenRows`, the column
`{(0, 0), (0, 1)}` does not reach the column `{(1, 0), (1, 1)}` by swaps through connected
fundamental domains: every domain met stays in the first column. A step by `evenRows` (one
column to the right) is needed. -/
theorem not_pureSwap_column :
    ¬ Relation.ReflTransGen
      (fun A B : {D : Set (Fin 2 → ℤ) // IsConnectedDomain (grid 2) (Multiplicative evenRows) D} =>
        PureSwap A.1 B.1)
      ⟨column 0, isConnectedDomain_column 0⟩ ⟨column 1, isConnectedDomain_column 1⟩ := by
  intro h
  have key : ∀ B : {D : Set (Fin 2 → ℤ) //
        IsConnectedDomain (grid 2) (Multiplicative evenRows) D},
      Relation.ReflTransGen
        (fun A B : {D : Set (Fin 2 → ℤ) //
          IsConnectedDomain (grid 2) (Multiplicative evenRows) D} => PureSwap A.1 B.1)
        ⟨column 0, isConnectedDomain_column 0⟩ B → ∀ p ∈ B.1, p 0 = 0 := by
    intro B hB
    induction hB with
    | refl =>
      rintro p (rfl | rfl) <;> rfl
    | @tail B C _ hBC ih => exact column_of_pureSwap B.2 C.2 hBC ih
  simpa using key _ h ![1, 0] (Or.inl rfl)

end Column


/-! ## The statement for any graph is false: a comb -/

section Comb

/-- A vertex of the comb, read as a ladder of four kinds over `ℤ`: kinds `0` and `1` make the
path (`(t, 0)` touches `(t, 1)` and `(t + 1, 1)`), kind `2` is the tooth of `(t, 1)` and kind
`3` the tooth of `(t, 0)`. -/
structure Comb where
  pos : ℤ
  kind : Fin 4
  deriving DecidableEq

/-- `ℤ` moves the comb along (two vertices of the path at a time). -/
instance : AddAction ℤ Comb where
  vadd t x := ⟨t + x.pos, x.kind⟩
  zero_vadd x := by cases x; simp [HVAdd.hVAdd]
  add_vadd a b x := by cases x; simp [HVAdd.hVAdd, add_assoc]

theorem comb_smul (γ : Multiplicative ℤ) (x : Comb) :
    γ • x = ⟨Multiplicative.toAdd γ + x.pos, x.kind⟩ :=
  rfl

/-- The edges of the comb, one way round. -/
def combRel (x y : Comb) : Prop :=
  (x.kind = 0 ∧ y.kind = 1 ∧ (y.pos = x.pos ∨ y.pos = x.pos + 1)) ∨
    (x.kind = 1 ∧ y.kind = 2 ∧ y.pos = x.pos) ∨ (x.kind = 0 ∧ y.kind = 3 ∧ y.pos = x.pos)

/-- The comb: an infinite path with one tooth on each of its vertices. -/
def comb : SimpleGraph Comb :=
  SimpleGraph.fromRel combRel

theorem comb_adj_01 (t : ℤ) : comb.Adj ⟨t, 0⟩ ⟨t, 1⟩ := by
  simp [comb, combRel]

theorem comb_adj_01' (t : ℤ) : comb.Adj ⟨t, 0⟩ ⟨t + 1, 1⟩ := by
  simp [comb, combRel]

theorem comb_adj_12 (t : ℤ) : comb.Adj ⟨t, 1⟩ ⟨t, 2⟩ := by
  simp [comb, combRel]

theorem comb_adj_03 (t : ℤ) : comb.Adj ⟨t, 0⟩ ⟨t, 3⟩ := by
  simp [comb, combRel]

/-- The only neighbour of the tooth `(t, 2)` is `(t, 1)`. -/
theorem comb_adj_two {x y : Comb} (h : comb.Adj y x) (hx : x.kind = 2) : y = ⟨x.pos, 1⟩ := by
  obtain ⟨p, k⟩ := y
  simp only [comb, combRel, SimpleGraph.fromRel_adj] at h
  rcases h with ⟨-, h | h⟩ <;> simp_all

/-- The only neighbour of the tooth `(t, 3)` is `(t, 0)`. -/
theorem comb_adj_three {x y : Comb} (h : comb.Adj y x) (hx : x.kind = 3) : y = ⟨x.pos, 0⟩ := by
  obtain ⟨p, k⟩ := y
  simp only [comb, combRel, SimpleGraph.fromRel_adj] at h
  rcases h with ⟨-, h | h⟩ <;> simp_all

theorem comb_connected : comb.Connected := by
  have h0 : ∀ t : ℤ, comb.Reachable ⟨0, 0⟩ ⟨t, 0⟩ := by
    intro t
    induction t using Int.induction_on with
    | zero => rfl
    | succ t ih =>
      exact ih.trans ((comb_adj_01' t).reachable.trans (comb_adj_01 (t + 1)).symm.reachable)
    | pred t ih =>
      refine ih.trans ?_
      have := (comb_adj_01' (-(t : ℤ) - 1)).reachable.trans
        (comb_adj_01 (-(t : ℤ) - 1 + 1)).symm.reachable
      simpa using this.symm
  have hall : ∀ x : Comb, comb.Reachable ⟨0, 0⟩ x := by
    rintro ⟨t, k⟩
    fin_cases k
    · exact h0 t
    · exact (h0 t).trans (comb_adj_01 t).reachable
    · exact (h0 t).trans ((comb_adj_01 t).reachable.trans (comb_adj_12 t).reachable)
    · exact (h0 t).trans (comb_adj_03 t).reachable
  rw [SimpleGraph.connected_iff]
  exact ⟨fun x y => (hall x).symm.trans (hall y), ⟨⟨0, 0⟩⟩⟩

theorem actsByAutomorphisms_comb : ActsByAutomorphisms comb (Multiplicative ℤ) := by
  intro γ x y h
  rw [comb, SimpleGraph.fromRel_adj] at h ⊢
  refine ⟨fun e => h.1 (by simpa using congrArg (γ⁻¹ • ·) e), ?_⟩
  have key : ∀ u v : Comb, combRel u v → combRel (γ • u) (γ • v) := by
    rintro ⟨p, k⟩ ⟨q, l⟩ huv
    simp only [combRel, comb_smul] at huv ⊢
    rcases huv with ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, h2, Or.inl (by rw [h3])⟩
    · exact Or.inl ⟨h1, h2, Or.inr (by rw [h3]; ring)⟩
    · exact Or.inr (Or.inl ⟨h1, h2, by rw [h3]⟩)
    · exact Or.inr (Or.inr ⟨h1, h2, by rw [h3]⟩)
  rcases h.2 with h' | h'
  exacts [Or.inl (key _ _ h'), Or.inr (key _ _ h')]

theorem comb_free (γ : Multiplicative ℤ) (x : Comb) (h : γ • x = x) : γ = 1 := by
  have hp : Multiplicative.toAdd γ + x.pos = x.pos := congrArg Comb.pos h
  have h0 : Multiplicative.toAdd γ = 0 := by omega
  simpa using h0

/-- The comb has four orbits, one per kind. -/
theorem comb_finite_orbits : Finite (MulAction.orbitRel.Quotient (Multiplicative ℤ) Comb) := by
  refine Finite.of_surjective (fun k : Fin 4 =>
    (Quotient.mk _ ⟨0, k⟩ : MulAction.orbitRel.Quotient (Multiplicative ℤ) Comb)) ?_
  intro q
  induction q using Quotient.inductionOn with
  | h x =>
    refine ⟨x.kind, Quotient.sound ?_⟩
    exact MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit_iff.mpr ⟨Multiplicative.ofAdd (-x.pos), by simp [comb_smul]⟩)

/-- Two vertices of a fundamental domain of the comb of one kind are equal. -/
theorem comb_eq_of_kind {D : Set Comb} (hD : IsFundamentalDomain (Multiplicative ℤ) D)
    {d e : Comb} (hd : d ∈ D) (he : e ∈ D) (hk : d.kind = e.kind) : d = e :=
  hD.eq_of_smul hd he (Multiplicative.ofAdd (e.pos - d.pos)) (by
    obtain ⟨p, k⟩ := d
    obtain ⟨q, l⟩ := e
    simp_all [comb_smul])

/-- A fundamental domain of the comb holds a vertex of each kind. -/
theorem comb_exists_kind {D : Set Comb} (hD : IsFundamentalDomain (Multiplicative ℤ) D)
    (k : Fin 4) : ∃ d ∈ D, d.kind = k := by
  obtain ⟨d, ⟨hd, γ, hγ⟩, -⟩ := hD ⟨0, k⟩
  exact ⟨d, hd, by simpa [comb_smul] using congrArg Comb.kind hγ⟩

/-- In a connected set of at least two vertices, every vertex has a neighbour in the set. -/
theorem exists_adj_of_connected {W : Type*} {H : SimpleGraph W} {D : Set W}
    (h : (H.induce D).Connected) {u v : W} (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) :
    ∃ w ∈ D, H.Adj w u :=
  have : Nontrivial D := ⟨⟨u, hu⟩, ⟨v, hv⟩, fun e => huv (congrArg Subtype.val e)⟩
  let ⟨w, hw⟩ := h.preconnected.exists_adj_of_nontrivial ⟨u, hu⟩
  ⟨w.1, w.2, (SimpleGraph.induce_adj.mp hw).symm⟩

/-- In a connected fundamental domain of the comb, a tooth comes with its vertex of the path. -/
theorem comb_tooth {D : Set Comb} (hD : IsConnectedDomain comb (Multiplicative ℤ) D) {x : Comb}
    (hx : x ∈ D) :
    (x.kind = 2 → (⟨x.pos, 1⟩ : Comb) ∈ D) ∧ (x.kind = 3 → (⟨x.pos, 0⟩ : Comb) ∈ D) := by
  obtain ⟨u, hu, hku⟩ := comb_exists_kind hD.1 0
  obtain ⟨v, hv, hkv⟩ := comb_exists_kind hD.1 1
  constructor
  · intro hk
    have hne : x ≠ u := fun e => by rw [e, hku] at hk; exact absurd hk (by decide)
    obtain ⟨w, hw, hwx⟩ := exists_adj_of_connected hD.2 hx hu hne
    rwa [← comb_adj_two hwx hk]
  · intro hk
    have hne : x ≠ v := fun e => by rw [e, hkv] at hk; exact absurd hk (by decide)
    obtain ⟨w, hw, hwx⟩ := exists_adj_of_connected hD.2 hx hv hne
    rwa [← comb_adj_three hwx hk]

/-- The invariant: the domain holds `(a, 0)` and `(a + δ, 1)` for some `a`. -/
def CombShape (δ : ℤ) (D : Set Comb) : Prop :=
  ∃ a : ℤ, (⟨a, 0⟩ : Comb) ∈ D ∧ (⟨a + δ, 1⟩ : Comb) ∈ D

/-- A step between connected fundamental domains of the comb keeps the shape. -/
theorem combShape_of_step {δ : ℤ} {A B : Set Comb}
    (hA : IsConnectedDomain comb (Multiplicative ℤ) A)
    (hB : IsConnectedDomain comb (Multiplicative ℤ) B) (h : Step (Multiplicative ℤ) A B)
    (hs : CombShape δ A) : CombShape δ B := by
  obtain ⟨a, h0, h1⟩ := hs
  rcases h with ⟨γ, rfl⟩ | ⟨x, hx, y, rfl⟩
  · refine ⟨Multiplicative.toAdd γ + a, ⟨_, h0, rfl⟩, ⟨_, h1, ?_⟩⟩
    simp [comb_smul, add_assoc]
  · -- the teeth of `(a, 0)` and `(a + δ, 1)` are in `A`
    obtain ⟨t2, ht2, hk2⟩ := comb_exists_kind hA.1 2
    obtain ⟨t3, ht3, hk3⟩ := comb_exists_kind hA.1 3
    have e2 : t2 = ⟨a + δ, 2⟩ := by
      have := comb_eq_of_kind hA.1 ((comb_tooth hA ht2).1 hk2) h1 rfl
      obtain ⟨p, k⟩ := t2
      simp_all
    have e3 : t3 = ⟨a, 3⟩ := by
      have := comb_eq_of_kind hA.1 ((comb_tooth hA ht3).2 hk3) h0 rfl
      obtain ⟨p, k⟩ := t3
      simp_all
    subst e2 e3
    have keep : ∀ z ∈ A, z ≠ x → z ∈ insert y (A \ {x}) := fun z hz hzx => Or.inr ⟨hz, hzx⟩
    refine ⟨a, ?_, ?_⟩
    · by_cases hx0 : x = ⟨a, 0⟩
      · have := (comb_tooth hB (keep _ ht3 (by rw [hx0]; simp))).2 rfl
        simpa using this
      · exact keep _ h0 (Ne.symm hx0)
    · by_cases hx1 : x = ⟨a + δ, 1⟩
      · have := (comb_tooth hB (keep _ ht2 (by rw [hx1]; simp))).1 rfl
        simpa using this
      · exact keep _ h1 (Ne.symm hx1)

/-- The domain `{(a, 0), (a + δ, 1), (a + δ, 2), (a, 3)}`, connected for `δ = 0` and `δ = 1`. -/
def combDomain (a δ : ℤ) : Set Comb :=
  {⟨a, 0⟩, ⟨a + δ, 1⟩, ⟨a + δ, 2⟩, ⟨a, 3⟩}

theorem isConnectedDomain_combDomain (a δ : ℤ) (hδ : δ = 0 ∨ δ = 1) :
    IsConnectedDomain comb (Multiplicative ℤ) (combDomain a δ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨t, k⟩
    have orbit : ∀ d : Comb, (∃ γ : Multiplicative ℤ, γ • d = ⟨t, k⟩) ↔ d.kind = k := by
      intro d
      constructor
      · rintro ⟨γ, hγ⟩
        simpa [comb_smul] using congrArg Comb.kind hγ
      · intro hk
        exact ⟨Multiplicative.ofAdd (t - d.pos), by simp [comb_smul, hk]⟩
    simp only [orbit]
    fin_cases k
    · refine ⟨⟨a, 0⟩, ⟨Or.inl rfl, rfl⟩, ?_⟩
      rintro d ⟨rfl | rfl | rfl | rfl, hk⟩ <;> simp_all
    · refine ⟨⟨a + δ, 1⟩, ⟨Or.inr (Or.inl rfl), rfl⟩, ?_⟩
      rintro d ⟨rfl | rfl | rfl | rfl, hk⟩ <;> simp_all
    · refine ⟨⟨a + δ, 2⟩, ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩, ?_⟩
      rintro d ⟨rfl | rfl | rfl | rfl, hk⟩ <;> simp_all
    · refine ⟨⟨a, 3⟩, ⟨Or.inr (Or.inr (Or.inr rfl)), rfl⟩, ?_⟩
      rintro d ⟨rfl | rfl | rfl | rfl, hk⟩ <;> simp_all
  · have h01 : comb.Adj ⟨a, 0⟩ ⟨a + δ, 1⟩ := by
      rcases hδ with rfl | rfl
      · simpa using comb_adj_01 a
      · exact comb_adj_01' a
    let c : combDomain a δ := ⟨⟨a, 0⟩, Or.inl rfl⟩
    let c1 : combDomain a δ := ⟨⟨a + δ, 1⟩, Or.inr (Or.inl rfl)⟩
    have r1 : (comb.induce (combDomain a δ)).Reachable c c1 :=
      SimpleGraph.Adj.reachable (by simpa [c, c1] using h01)
    have hr : ∀ w : combDomain a δ, (comb.induce (combDomain a δ)).Reachable c w := by
      rintro ⟨w, rfl | rfl | rfl | rfl⟩
      · rfl
      · exact r1
      · exact r1.trans (SimpleGraph.Adj.reachable (by simpa [c1] using comb_adj_12 (a + δ)))
      · exact SimpleGraph.Adj.reachable (by simpa [c] using comb_adj_03 a)
    rw [SimpleGraph.connected_iff]
    exact ⟨fun u v => (hr u).symm.trans (hr v), ⟨c⟩⟩

/-- **On the comb, steps do not link all connected fundamental domains**: the domain
`{(0, 0), (0, 1), (0, 2), (0, 3)}` (a vertex of the path, the next one and their teeth) does
not reach `{(0, 0), (1, 1), (1, 2), (0, 3)}`. -/
theorem not_allLinked_comb : ¬ AllLinked comb (Multiplicative ℤ) := by
  intro h
  have key : ∀ B : {D : Set Comb // IsConnectedDomain comb (Multiplicative ℤ) D},
      Relation.ReflTransGen
        (fun A B : {D : Set Comb // IsConnectedDomain comb (Multiplicative ℤ) D} =>
          Step (Multiplicative ℤ) A.1 B.1)
        ⟨combDomain 0 0, isConnectedDomain_combDomain 0 0 (Or.inl rfl)⟩ B →
        CombShape 0 B.1 := by
    intro B hB
    induction hB with
    | refl => exact ⟨0, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    | @tail B C _ hBC ih => exact combShape_of_step B.2 C.2 hBC ih
  obtain ⟨b, h0, h1⟩ := key _ (h ⟨combDomain 0 0, isConnectedDomain_combDomain 0 0 (Or.inl rfl)⟩
    ⟨combDomain 0 1, isConnectedDomain_combDomain 0 1 (Or.inr rfl)⟩)
  simp only [combDomain, Set.mem_insert_iff, Set.mem_singleton_iff, Comb.mk.injEq] at h0 h1
  simp_all

/-- **The draft's statement for any graph is false**, even for a connected graph with a free
action of `ℤ` with four orbits: the comb (`not_allLinked_comb`). -/
theorem not_general :
    ¬ ∀ (V Γ : Type) [Group Γ] [MulAction Γ V] (G : SimpleGraph V), G.Connected →
      ActsByAutomorphisms G Γ → (∀ (γ : Γ) (x : V), γ • x = x → γ = 1) →
      Finite (MulAction.orbitRel.Quotient Γ V) → AllLinked G Γ :=
  fun h => not_allLinked_comb (h Comb (Multiplicative ℤ) comb comb_connected
    actsByAutomorphisms_comb comb_free comb_finite_orbits)

end Comb

end Regions.Periodic
