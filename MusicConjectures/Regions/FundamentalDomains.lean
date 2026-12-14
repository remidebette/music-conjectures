module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.GroupTheory.Complement
public import Mathlib.Tactic.Abel

/-!
# Connected fundamental domains of a lattice of translations

Source: MathOverflow question 92966 (D. Feldman, 2012), https://mathoverflow.net/questions/92966,
and its one answer (R. Bacher, 2012); summary in our own words in `notes/problems/mo-92966.md`.

Take the square grid on `ℤⁿ` (two points touch when they differ by one along one coordinate) and a
subgroup `L` of finite index. A fundamental domain is a finite set holding exactly one point of
each class modulo `L`; the question asks how to count or list the connected ones up to
translation. Bacher's answer links two connected domains when, one of them translated, they share
all their points but one (`Swap`). Whether these links join all connected domains is the open
statement, kept with its `sorry` in `notes/drafts/mo-92966.lean`. This module has the
definitions, general facts about them (a fundamental domain has `L.index` points, `Swap` is
symmetric between sets of one size, translates of connected domains are connected domains), and
the statement proved for `n = 1` (`main_one`). The case `n = 2` on note grids is in
`MusicConjectures.NoteGrid` and `MusicConjectures.SevenNotes`.

Mathlib results relied on: `AddSubgroup.IsComplement` and its `ncard_left` (a fundamental
domain is a left complement of `L`), the pointwise translates `a +ᵥ S`,
`SimpleGraph.Iso.connected_iff`.

On a note grid (the Tonnetz, an isomorphic keyboard), `L` is the set of steps that come back to the
same pitch class, and a connected fundamental domain is a patch of pads with every pitch class
once.
-/

@[expose] public section

namespace MusicConjectures

/-- The Cayley graph of `ℤⁿ` for its standard free generators: two points are joined when they
differ by one step along one coordinate. -/
def grid (n : ℕ) : SimpleGraph (Fin n → ℤ) :=
  SimpleGraph.fromRel fun x y => ∃ i : Fin n, y = x + Pi.single i 1

/-- A fundamental domain for the translations by `L`: a finite set with exactly one point in
each class modulo `L`. -/
def IsFundamentalDomain {n : ℕ} (L : AddSubgroup (Fin n → ℤ)) (D : Finset (Fin n → ℤ)) : Prop :=
  ∀ x : Fin n → ℤ, ∃! d : Fin n → ℤ, d ∈ D ∧ x - d ∈ L

/-- A fundamental domain that is connected as a vertex-induced subgraph of the grid. -/
def IsConnectedDomain {n : ℕ} (L : AddSubgroup (Fin n → ℤ)) (D : Finset (Fin n → ℤ)) : Prop :=
  IsFundamentalDomain L D ∧ ((grid n).induce (D : Set (Fin n → ℤ))).Connected

/-- Bacher's adjacency, with translation: some translate of `E` shares with `D` all points but
at most one. -/
def Swap {n : ℕ} (D E : Finset (Fin n → ℤ)) : Prop :=
  ∃ a : Fin n → ℤ, D.card ≤ (D ∩ E.image (· + a)).card + 1

/-- Every set is in swap with itself (translate by `0`). -/
theorem swap_refl {n : ℕ} (D : Finset (Fin n → ℤ)) : Swap D D :=
  ⟨0, by simp⟩

open Pointwise

/-- The translate written in `Swap` (and in the draft statement), as Mathlib's pointwise `+ᵥ`. -/
theorem image_add_eq_vadd {n : ℕ} (S : Finset (Fin n → ℤ)) (a : Fin n → ℤ) :
    S.image (· + a) = a +ᵥ S := by
  simp only [Finset.vadd_finset_def, vadd_eq_add, add_comm]

/-- A translate of a fundamental domain is a fundamental domain. -/
theorem IsFundamentalDomain.vadd {n : ℕ} {L : AddSubgroup (Fin n → ℤ)}
    {D : Finset (Fin n → ℤ)} (h : IsFundamentalDomain L D) (a : Fin n → ℤ) :
    IsFundamentalDomain L (a +ᵥ D) := by
  intro x
  obtain ⟨d, ⟨hd, hxd⟩, hu⟩ := h (-a + x)
  refine ⟨a + d, ⟨Finset.vadd_mem_vadd_finset hd, by rwa [← sub_sub, sub_eq_neg_add x]⟩, ?_⟩
  rintro y ⟨hy, hxy⟩
  rw [← hu (-a + y) ⟨Finset.neg_vadd_mem_iff.mpr hy, by
    rwa [show -a + x - (-a + y) = x - y by abel]⟩,
    add_neg_cancel_left]

/-- Moving both ends of a grid edge by the same vector gives a grid edge. -/
theorem grid_adj_add {n : ℕ} {x y : Fin n → ℤ} (h : (grid n).Adj x y) (a : Fin n → ℤ) :
    (grid n).Adj (x + a) (y + a) := by
  simp only [grid, SimpleGraph.fromRel_adj, ne_eq, add_left_inj] at h ⊢
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inl ⟨i, by abel⟩
  · exact Or.inr ⟨i, by abel⟩

/-- A translation of the grid restricts to an isomorphism of induced subgraphs. -/
def vaddIso {n : ℕ} (a : Fin n → ℤ) (D : Set (Fin n → ℤ)) :
    (grid n).induce D ≃g (grid n).induce (a +ᵥ D) where
  toFun x := ⟨a + x.1, Set.vadd_mem_vadd_set x.2⟩
  invFun y := ⟨-a + y.1, Set.mem_vadd_set_iff_neg_vadd_mem.mp y.2⟩
  left_inv x := Subtype.ext (neg_add_cancel_left a x.1)
  right_inv y := Subtype.ext (add_neg_cancel_left a y.1)
  map_rel_iff' {x y} := by
    show (grid n).Adj (a + x.1) (a + y.1) ↔ (grid n).Adj x.1 y.1
    rw [add_comm a, add_comm a]
    exact ⟨fun h => by simpa using grid_adj_add h (-a), fun h => grid_adj_add h a⟩

/-- A translate of a connected fundamental domain is a connected fundamental domain. -/
theorem IsConnectedDomain.vadd {n : ℕ} {L : AddSubgroup (Fin n → ℤ)}
    {D : Finset (Fin n → ℤ)} (h : IsConnectedDomain L D) (a : Fin n → ℤ) :
    IsConnectedDomain L (a +ᵥ D) :=
  ⟨h.1.vadd a, by rw [Finset.coe_vadd_finset]; exact (vaddIso a _).connected_iff.mp h.2⟩

/-- Mathlib's complements: a set holds exactly one point of each class modulo `L` exactly when
it is a left complement of `L` (`AddSubgroup.IsComplement`: every point is `d + l` in one way). -/
theorem isComplement_iff_existsUnique_sub_mem {n : ℕ} {L : AddSubgroup (Fin n → ℤ)}
    {S : Set (Fin n → ℤ)} :
    AddSubgroup.IsComplement S L ↔ ∀ x, ∃! d, d ∈ S ∧ x - d ∈ L := by
  simp only [AddSubgroup.isComplement_iff_existsUnique_neg_add_mem, neg_add_eq_sub,
    SetLike.mem_coe]
  refine forall_congr' fun x => ⟨fun ⟨d, h, hu⟩ => ⟨d, ⟨d.2, h⟩, fun e he =>
    congrArg Subtype.val (hu ⟨e, he.1⟩ he.2)⟩, fun ⟨d, ⟨hd, h⟩, hu⟩ =>
    ⟨⟨d, hd⟩, h, fun e he => Subtype.ext (hu e ⟨e.2, he⟩)⟩⟩

/-- A fundamental domain is a left complement of `L` in Mathlib's sense. -/
theorem isFundamentalDomain_iff_isComplement {n : ℕ} {L : AddSubgroup (Fin n → ℤ)}
    {D : Finset (Fin n → ℤ)} :
    IsFundamentalDomain L D ↔ AddSubgroup.IsComplement (D : Set (Fin n → ℤ)) L :=
  isComplement_iff_existsUnique_sub_mem.symm

/-- A fundamental domain has one point per class modulo `L`, so as many points as `L` has
classes: its card is the index of `L` (Mathlib's `AddSubgroup.IsComplement.ncard_left`). No
finiteness is assumed: a finite fundamental domain forces the index to be finite. -/
theorem IsFundamentalDomain.card_eq_index {n : ℕ} {L : AddSubgroup (Fin n → ℤ)}
    {D : Finset (Fin n → ℤ)} (h : IsFundamentalDomain L D) : D.card = L.index := by
  rw [← Set.ncard_coe_finset]
  exact (isFundamentalDomain_iff_isComplement.mp h).ncard_left

/-- `Swap` is symmetric between sets of the same size: if a translate of `E` misses at most one
point of `D`, the opposite translate of `D` misses at most one point of `E`. -/
theorem swap_symm {n : ℕ} {D E : Finset (Fin n → ℤ)} (hDE : D.card = E.card) (h : Swap D E) :
    Swap E D := by
  obtain ⟨a, ha⟩ := h
  refine ⟨-a, ?_⟩
  rw [image_add_eq_vadd] at ha ⊢
  have := Finset.card_vadd_finset (-a) (D ∩ (a +ᵥ E))
  rw [Finset.vadd_finset_inter, neg_vadd_vadd, Finset.inter_comm] at this
  omega

/-- A translate of `D` is in swap with `D` (they share all their points). -/
theorem swap_vadd {n : ℕ} (D : Finset (Fin n → ℤ)) (a : Fin n → ℤ) : Swap (a +ᵥ D) D :=
  ⟨a, by rw [image_add_eq_vadd, Finset.inter_self]; omega⟩

/-- The multiples of 3 in `ℤ¹`: a note clock of three notes. -/
def threeL : AddSubgroup (Fin 1 → ℤ) := AddSubgroup.zmultiples fun _ => 3

/-- The three points `0, 1, 2` of `ℤ¹`. -/
def threeD : Finset (Fin 1 → ℤ) := {fun _ => 0, fun _ => 1, fun _ => 2}

/-- `{0, 1, 2}` is a fundamental domain for the multiples of 3. -/
theorem isFundamentalDomain_threeD : IsFundamentalDomain threeL threeD := by
  intro x
  refine ⟨fun _ => x 0 % 3, ⟨?_, ?_⟩, ?_⟩
  · have : x 0 % 3 = 0 ∨ x 0 % 3 = 1 ∨ x 0 % 3 = 2 := by omega
    simp only [threeD, Finset.mem_insert, Finset.mem_singleton]
    rcases this with h | h | h <;> simp [h]
  · rw [threeL, AddSubgroup.mem_zmultiples_iff]
    refine ⟨x 0 / 3, funext fun i => ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    omega
  · rintro d ⟨hd, hx⟩
    rw [threeL, AddSubgroup.mem_zmultiples_iff] at hx
    obtain ⟨k, hk⟩ := hx
    have hk0 := congrFun hk 0
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hk0
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp only [threeD, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> simp only at hk0 ⊢ <;> omega

/-- `{0, 1, 2}` is a connected fundamental domain for the multiples of 3: three neighbouring
notes on a note clock of three notes. -/
theorem isConnectedDomain_threeD : IsConnectedDomain threeL threeD := by
  refine ⟨isFundamentalDomain_threeD, ?_⟩
  have adj : ∀ a : ℤ, (grid 1).Adj (fun _ => a) (fun _ => a + 1) := by
    intro a
    simp only [grid, SimpleGraph.fromRel_adj]
    refine ⟨by simp [funext_iff], Or.inl ⟨0, ?_⟩⟩
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp
  have m0 : (fun _ => (0 : ℤ)) ∈ (threeD : Set (Fin 1 → ℤ)) := by simp [threeD]
  have m1 : (fun _ => (1 : ℤ)) ∈ (threeD : Set (Fin 1 → ℤ)) := by simp [threeD]
  have m2 : (fun _ => (2 : ℤ)) ∈ (threeD : Set (Fin 1 → ℤ)) := by simp [threeD]
  have r01 : ((grid 1).induce (threeD : Set (Fin 1 → ℤ))).Reachable ⟨_, m0⟩ ⟨_, m1⟩ :=
    SimpleGraph.Adj.reachable (by simpa using adj 0)
  have r12 : ((grid 1).induce (threeD : Set (Fin 1 → ℤ))).Reachable ⟨_, m1⟩ ⟨_, m2⟩ :=
    SimpleGraph.Adj.reachable (by simpa using adj 1)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨_, m0⟩, ?_⟩
  rintro ⟨w, hw⟩
  simp only [threeD, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl
  · rfl
  · exact r01
  · exact r01.trans r12

/-! ### One dimension: the conjecture holds

In `ℤ¹` a connected finite set is a run of consecutive integers, and two fundamental domains of
one subgroup have the same size (`IsFundamentalDomain.card_eq_index`), so any two connected
fundamental domains are translates of each other, hence in swap. -/

/-- A point of `ℤ¹` is the constant function of its one coordinate. -/
theorem eq_const_one (x : Fin 1 → ℤ) : x = fun _ => x 0 :=
  funext fun i => by rw [Subsingleton.elim i 0]

/-- An edge of the grid on `ℤ¹` changes the coordinate by one. -/
theorem grid_one_adj {x y : Fin 1 → ℤ} (h : (grid 1).Adj x y) :
    y 0 = x 0 + 1 ∨ x 0 = y 0 + 1 := by
  simp only [grid, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · left; rw [Subsingleton.elim i 0]; simp
  · right; rw [Subsingleton.elim i 0]; simp

/-- A connected set of `ℤ¹` has no gap: every integer between two of its points is in it. -/
theorem mem_of_connected_one {S : Finset (Fin 1 → ℤ)}
    (hS : ((grid 1).induce (S : Set (Fin 1 → ℤ))).Connected) {u v : Fin 1 → ℤ} (hu : u ∈ S)
    (hv : v ∈ S) {t : ℤ} (hut : u 0 ≤ t) (htv : t ≤ v 0) : (fun _ => t) ∈ S := by
  by_contra ht
  have hne : ∀ x ∈ S, x 0 ≠ t := fun x hx hxt => ht (by rw [← hxt, ← eq_const_one]; exact hx)
  have below : ∀ (x y : (S : Set (Fin 1 → ℤ))),
      ((grid 1).induce (S : Set (Fin 1 → ℤ))).Walk x y → x.1 0 < t → y.1 0 < t := by
    intro x y p
    induction p with
    | nil => exact id
    | @cons a b c hadj p ih =>
      intro hx
      apply ih
      have := grid_one_adj (by simpa using hadj)
      have := hne b.1 b.2
      omega
  obtain ⟨p⟩ := hS ⟨u, hu⟩ ⟨v, hv⟩
  have h1 : v 0 < t := below _ _ p (lt_of_le_of_ne hut (hne u hu))
  have := hne v hv
  omega

/-- A nonempty connected set of `ℤ¹` is the run of integers between its least and its greatest
point. -/
theorem exists_interval_of_connected_one {S : Finset (Fin 1 → ℤ)} (hne : S.Nonempty)
    (hS : ((grid 1).induce (S : Set (Fin 1 → ℤ))).Connected) :
    ∃ lo hi : ℤ, ∀ x, x ∈ S ↔ lo ≤ x 0 ∧ x 0 ≤ hi := by
  have hne' : (S.image (· 0)).Nonempty := hne.image _
  refine ⟨(S.image (· 0)).min' hne', (S.image (· 0)).max' hne', fun x => ⟨fun hx => ?_, ?_⟩⟩
  · exact ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx),
      Finset.le_max' _ _ (Finset.mem_image_of_mem (fun y : Fin 1 → ℤ => y 0) hx)⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨u, hu, hu0⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne')
    obtain ⟨v, hv, hv0⟩ := Finset.mem_image.mp (Finset.max'_mem _ hne')
    rw [eq_const_one x]
    exact mem_of_connected_one hS hu hv (by rw [hu0]; exact h1) (by rw [hv0]; exact h2)

/-- Two runs of integers of the same size are translates, hence in swap. -/
theorem swap_of_intervals {D E : Finset (Fin 1 → ℤ)} (hcard : D.card = E.card) {lD hD lE hE : ℤ}
    (hDc : ∀ x, x ∈ D ↔ lD ≤ x 0 ∧ x 0 ≤ hD) (hEc : ∀ x, x ∈ E ↔ lE ≤ x 0 ∧ x 0 ≤ hE) :
    Swap D E := by
  let a : Fin 1 → ℤ := fun _ => lD - lE
  have key : ∀ x, x ∈ a +ᵥ E ↔ lD ≤ x 0 ∧ x 0 ≤ hE + (lD - lE) := by
    intro x
    rw [← Finset.neg_vadd_mem_iff, hEc]
    simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply, a]
    omega
  have hcardE : (a +ᵥ E).card = E.card := Finset.card_vadd_finset a E
  have heq : D = a +ᵥ E := by
    rcases le_total hD (hE + (lD - lE)) with h | h
    · refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by omega)
      rw [hDc] at hx
      rw [key]
      omega
    · refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by omega)).symm
      rw [key] at hx
      rw [hDc]
      omega
  rw [heq]
  exact swap_vadd E a

/-- The conjecture of `notes/drafts/mo-92966.lean` (`main`) for `n = 1`, stated as `main` with
`n` replaced by `1`. Every subgroup of `ℤ` is the multiples of some `N`; the connected fundamental
domains are the runs of `N` consecutive integers, all translates of each other, so one swap joins
any two. Finite index is not even needed: a finite fundamental domain forces it. -/
theorem main_one : ∀ (L : AddSubgroup (Fin 1 → ℤ)), L.FiniteIndex →
    ∀ D E : {D : Finset (Fin 1 → ℤ) // IsConnectedDomain L D},
      Relation.ReflTransGen (fun A B : {D : Finset (Fin 1 → ℤ) // IsConnectedDomain L D} =>
        Swap A.1 B.1) D E := by
  intro L _ D E
  have nonempty : ∀ F : {D : Finset (Fin 1 → ℤ) // IsConnectedDomain L D}, F.1.Nonempty := by
    intro F
    obtain ⟨d, ⟨hd, -⟩, -⟩ := F.2.1 0
    exact ⟨d, hd⟩
  obtain ⟨lD, hD, hDc⟩ := exists_interval_of_connected_one (nonempty D) D.2.2
  obtain ⟨lE, hE, hEc⟩ := exists_interval_of_connected_one (nonempty E) E.2.2
  refine Relation.ReflTransGen.single (swap_of_intervals ?_ hDc hEc)
  rw [D.2.1.card_eq_index, E.2.1.card_eq_index]

end MusicConjectures
