module

public import KnownResults.Combinatorics.Graph.OreCrossing
public import MusicConjectures.Paths.Backbite
public import MusicConjectures.Paths.HexTours

/-!
# The crossing property of a graph

A **crossing** of a Hamiltonian path `w₁ … wₙ` is an index `i` (`1 ≤ i < n`) with `w₁` joined to
`wᵢ₊₁` and `wₙ` joined to `wᵢ` (`HasCrossing`, positions counted from `0`). A graph has the
**crossing property** when every Hamiltonian path of it has a crossing. Whether backbites then link
all Hamiltonian paths is the first of the "Two stronger statements" of
`notes/problems/arxiv-2610.05068.md`, asked in the folder `kazazi-backbite-conjecture` of
https://github.com/Estereg/math-results; it is open and nothing here proves it.

* `linked_front`, `linked_back`: a backbite at either end, written on blocks of the path.
* `linked_rot`: when the ends of a path are joined, two blocks may change places. So the paths left
  by deleting one edge of a Hamiltonian cycle are all linked.
* `hasCrossing_of_endsJoined`: joined ends are a crossing, at the last edge.
* `IsCrossing.linked`: from a path with a crossing, one backbite leads to one with joined ends.
* `backbiteLinked_iff_endsJoined`: **the reduction to cycles**.
* `crossingProperty_of_ore`, `crossingProperty_of_dirac`: **Ore's and Dirac's conditions give the
  crossing property**. Dirac's is the hypothesis of Kazazi's Conjecture 7.8 (`KazaziConjecture`).
* `crossingProperty_hexNotes`: the 12 notes on hexagonal pads have it, each note having six
  neighbours.

The definition is the test of `scripts/backbite_strong.cpp` (`propO`) and
`scripts/backbite_crossing.py`. A graph without a Hamiltonian path has the property vacuously. A
path of one vertex has no crossing, hence the hypothesis `Nontrivial V` below.

Sources. The two degree conditions are hypotheses of theorems on Hamiltonian cycles: O. Ore, "Note on
Hamilton circuits", Amer. Math. Monthly 67 (1960), Theorem 2, p. 55, and G. A. Dirac, "Some theorems
on abstract graphs", Proc. London Math. Soc. (3) 2 (1952), Theorem 3, p. 71 (every degree at least
`d > 1`, at most `2 * d` vertices, the graph connected; proved there without a count of crossings).
The count behind both statements here, with its source, is in
`KnownResults/Combinatorics/Graph/OreCrossing.lean`. Ours: the Lean wording, the reduction to cycles
and the hexagonal case.
-/

@[expose] public section

namespace Backbite

open List

variable {V : Type*} {G : SimpleGraph V}

/-- A nonempty list has a first element. -/
theorem exists_head {l : List V} (h : l ≠ []) : ∃ a, l.head? = some a :=
  Option.isSome_iff_exists.mp (isSome_head?.mpr h)

/-- A nonempty list has a last element. -/
theorem exists_last {l : List V} (h : l ≠ []) : ∃ a, l.getLast? = some a :=
  Option.isSome_iff_exists.mp (getLast?_isSome.mpr h)

theorem IsHamPath.length_eq {l m : List V} (hl : IsHamPath G l) (hm : IsHamPath G m) :
    l.length = m.length :=
  ((perm_ext_iff_of_nodup hl.1 hm.1).mpr fun v => by simp [hl.2.1 v, hm.2.1 v]).length_eq

/-! ### Moves on blocks -/

/-- A backbite at the first vertex, on blocks: the first block is turned when its first vertex is
joined to the first of the second block. -/
theorem linked_front {U W : List V} {u w : V} (hu : U.head? = some u) (hw : W.head? = some w)
    (h : G.Adj u w) : Linked G (U ++ W) (U.reverse ++ W) := by
  obtain ⟨U, rfl⟩ : ∃ U', U = u :: U' := by
    cases U <;> simp_all
  obtain ⟨W, rfl⟩ : ∃ W', W = w :: W' := by
    cases W <;> simp_all
  rcases U with _ | ⟨x, U⟩
  · exact Relation.ReflTransGen.refl
  · refine Relation.ReflTransGen.single (Or.inl ⟨(u :: x :: U).length, by simp, by simp, ?_, ?_⟩)
    · simpa [getElem_append_right] using h
    · rw [take_left' rfl, drop_left' rfl]

/-- The same at the last vertex. -/
theorem linked_back {U W : List V} {u w : V} (hu : U.getLast? = some u)
    (hw : W.getLast? = some w) (h : G.Adj w u) : Linked G (U ++ W) (U ++ W.reverse) := by
  have h1 := linked_front (G := G) (U := W.reverse) (W := U.reverse) (u := w) (w := u)
    (by simpa using hw) (by simpa using hu) h
  have h2 := ((Linked.reverse (G := G) (U ++ W)).trans (by simpa using h1)).trans
    (Linked.reverse _)
  simpa using h2

/-- **A closed path turns**: two blocks change places when the ends of the path are joined. So the
paths left by deleting one edge of a Hamiltonian cycle are all linked. The first vertex goes to the
end by a reversal and a backbite onto the last vertex; then again, until the first block is
exhausted. -/
theorem linked_rot : ∀ {U W : List V} {x y : V}, IsHamPath G (U ++ W) → (U ++ W).head? = some x →
    (U ++ W).getLast? = some y → G.Adj x y → Linked G (U ++ W) (W ++ U)
  | [], W, _, _, _, _, _, _ => by
    rw [nil_append, append_nil]; exact Relation.ReflTransGen.refl
  | a :: U, W, x, y, hl, hx, hy, h => by
    obtain rfl : a = x := by simpa using hx
    have hne : U ++ W ≠ [] := by
      intro h0
      obtain rfl : a = y := by simpa [h0] using hy
      exact h.ne rfl
    obtain ⟨b, hb⟩ := exists_head hne
    have hy' : (U ++ W).getLast? = some y := by
      obtain ⟨z, hz⟩ := exists_last hne
      simpa [getLast?_cons, hz] using hy
    have h1 : Linked G (a :: U ++ W) (U ++ (W ++ [a])) := (Linked.reverse _).trans (by
      simpa using linked_front (G := G) (U := (U ++ W).reverse) (W := [a]) (by simpa using hy') rfl
        h.symm)
    have hba : G.Adj b a := ((isChain_cons.mp hl.2.2).1 b hb).symm
    exact h1.trans (by
      simpa using linked_rot (U := U) (W := W ++ [a]) (x := b) (y := a) (h1.isHamPath hl)
        (by rw [← append_assoc, head?_append, hb]; rfl) (by simp [getLast?_append]) hba)

/-! ### Crossings -/

/-- The path `l` has a **crossing**: for some `i`, its first vertex is joined to `l[i + 1]` and its
last one to `l[i]`. -/
def HasCrossing (G : SimpleGraph V) (l : List V) : Prop :=
  ∃ i, ∃ h : i + 1 < l.length, G.Adj (l[0]'(by omega)) l[i + 1] ∧
    G.Adj (l[l.length - 1]'(by omega)) (l[i]'(by omega))

/-- The **crossing property**: every Hamiltonian path has a crossing. -/
def CrossingProperty (G : SimpleGraph V) : Prop :=
  ∀ l, IsHamPath G l → HasCrossing G l

theorem endsJoined_iff_getElem (l : List V) :
    EndsJoined G l ↔ ∃ h : 0 < l.length, G.Adj l[0] (l[l.length - 1]'(by omega)) := by
  rcases l with _ | ⟨a, l⟩
  · simp [EndsJoined]
  · simp [EndsJoined, getLast?_eq_getElem?]

/-- **Joined ends are a crossing**, at the last edge of the path. -/
theorem hasCrossing_of_endsJoined {l : List V} (hl : IsHamPath G l) (h : EndsJoined G l) :
    HasCrossing G l := by
  obtain ⟨h0, hadj⟩ := (endsJoined_iff_getElem l).mp h
  have h2 : 2 ≤ l.length := by
    by_contra hlt
    have h1 : l.length - 1 = 0 := by omega
    simp [h1] at hadj
  have hlast := isChain_iff_getElem.mp hl.2.2 (l.length - 2) (by omega)
  have e : l.length - 2 + 1 = l.length - 1 := by omega
  simp only [e] at hlast
  exact ⟨l.length - 2, by omega, by simpa only [e] using hadj, hlast.symm⟩

/-- The path `X ++ Y` has a crossing at the cut between `X` and `Y`: its first vertex is joined to the
first of `Y`, and its last one to the last of `X`. -/
def IsCrossing (G : SimpleGraph V) (X Y : List V) : Prop :=
  ∃ x x' y y', X.head? = some x ∧ X.getLast? = some x' ∧ Y.head? = some y ∧ Y.getLast? = some y' ∧
    G.Adj x y ∧ G.Adj y' x'

theorem isCrossing_take_drop {l : List V} {i : ℕ} (hi : i + 1 < l.length)
    (h1 : G.Adj (l[0]'(by omega)) l[i + 1])
    (h2 : G.Adj (l[l.length - 1]'(by omega)) (l[i]'(by omega))) :
    IsCrossing G (l.take (i + 1)) (l.drop (i + 1)) := by
  refine ⟨l[0], l[i], l[i + 1], l[l.length - 1], ?_, ?_, ?_, ?_, h1, h2⟩
  · rw [head?_take]; simp [head?_eq_getElem?, getElem?_eq_getElem (show 0 < l.length by omega)]
  · rw [getLast?_eq_getElem?, length_take, getElem?_take]
    have : min (i + 1) l.length - 1 = i := by omega
    simp [this, getElem?_eq_getElem (show i < l.length by omega)]
  · simp [head?_drop, getElem?_eq_getElem hi]
  · rw [getLast?_drop, ite_eq_right (by omega), getLast?_eq_getElem?, getElem?_eq_getElem]

/-- A crossing cuts the path in two blocks. -/
theorem HasCrossing.exists_cut {l : List V} (h : HasCrossing G l) :
    ∃ X Y, l = X ++ Y ∧ IsCrossing G X Y :=
  let ⟨i, hi, h1, h2⟩ := h
  ⟨_, _, (take_append_drop (i + 1) l).symm, isCrossing_take_drop hi h1 h2⟩

theorem IsCrossing.ne_nil {X Y : List V} (h : IsCrossing G X Y) : X ≠ [] ∧ Y ≠ [] := by
  obtain ⟨x, x', y, y', hx, -, hy, -⟩ := h
  constructor <;> rintro rfl <;> simp_all

/-- **From a crossing to a cycle**: one backbite leads to a path whose ends are joined. -/
theorem IsCrossing.linked {X Y : List V} (h : IsCrossing G X Y) :
    Linked G (X ++ Y) (X.reverse ++ Y) ∧ EndsJoined G (X.reverse ++ Y) := by
  obtain ⟨x, x', y, y', hx, hx', hy, hy', hxy, hyx⟩ := h
  exact ⟨linked_front hx hy hxy,
    x', y', by simp [head?_append, hx'], by simp [getLast?_append, hy'], hyx.symm⟩

/-- **The reduction to Hamiltonian cycles.** On a graph with the crossing property, backbites link
all Hamiltonian paths exactly when they link those whose ends are joined, the Hamiltonian cycles
with one edge left out. Only the direction from right to left uses the crossing property. -/
theorem backbiteLinked_iff_endsJoined (hG : CrossingProperty G) :
    BackbiteLinked G ↔ ∀ l l', IsHamPath G l → EndsJoined G l → IsHamPath G l' →
      EndsJoined G l' → Linked G l l' := by
  refine ⟨fun h l l' hl _ hl' _ => h l l' hl hl', fun h l l' hl hl' => ?_⟩
  obtain ⟨X, Y, rfl, hc⟩ := (hG l hl).exists_cut
  obtain ⟨X', Y', rfl, hc'⟩ := (hG l' hl').exists_cut
  exact (hc.linked.1.trans (h _ _ (hc.linked.1.isHamPath hl) hc.linked.2
    (hc'.linked.1.isHamPath hl') hc'.linked.2)).trans (hc'.linked.1.symm hl')

/-! ### Degree conditions -/

section Degrees

variable [Fintype V] [DecidableRel G.Adj]

/-- **A path whose ends have degrees adding up to at least the number of vertices has a
crossing** (Ore's count, `KnownResults/Combinatorics/Graph/OreCrossing.lean`). -/
theorem IsHamPath.hasCrossing_of_card_le {l : List V} (hl : IsHamPath G l) (h0 : 0 < l.length)
    (hdeg : Fintype.card V ≤ G.degree l[0] + G.degree (l[l.length - 1]'(by omega))) :
    HasCrossing G l := by
  classical
  have : Nonempty V := ⟨l[0]⟩
  obtain ⟨a, b, p, hp, rfl⟩ := (isHamPath_iff_walk l).mp hl
  have hget : ∀ i (hi : i < p.support.length), p.support[i] = p.getVert i := fun i hi =>
    (p.getVert_eq_support_getElem (by rw [p.length_support] at hi; omega)).symm
  have hlen := p.length_support
  have e1 : p.support.length - 1 = p.length := by omega
  have ha : p.support[0] = a := by rw [hget, p.getVert_zero]
  have hb : p.support[p.support.length - 1]'(by omega) = b := by
    simp only [hget, e1, p.getVert_length]
  rw [ha, hb] at hdeg
  obtain ⟨i, hi, hu, hv⟩ := hp.exists_adj_getVert_of_card_le_degree_add_degree hdeg
  refine ⟨i, by omega, ?_, ?_⟩
  · rwa [ha, hget]
  · rwa [hb, hget]

/-- **Ore's condition gives the crossing property.** Joined ends are a crossing by themselves;
otherwise the count applies. -/
theorem crossingProperty_of_ore [Nontrivial V]
    (h : ∀ u v, u ≠ v → ¬G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) :
    CrossingProperty G := by
  intro l hl
  have h2 : 2 ≤ l.length := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne V
    by_contra hlt
    obtain ⟨i, hi, rfl⟩ := getElem_of_mem (hl.2.1 x)
    obtain ⟨j, hj, rfl⟩ := getElem_of_mem (hl.2.1 y)
    exact hxy (by congr 1; omega)
  by_cases hadj : G.Adj (l[0]'(by omega)) (l[l.length - 1]'(by omega))
  · exact hasCrossing_of_endsJoined hl ((endsJoined_iff_getElem l).mpr ⟨by omega, hadj⟩)
  · refine hl.hasCrossing_of_card_le (by omega) (h _ _ (fun he => ?_) hadj)
    have := (hl.1.getElem_inj_iff).mp he
    omega

/-- **Dirac's condition gives the crossing property**: every vertex has at least half as many
neighbours as there are vertices. -/
theorem crossingProperty_of_dirac [Nontrivial V] (h : ∀ v, Fintype.card V ≤ 2 * G.degree v) :
    CrossingProperty G :=
  crossingProperty_of_ore fun u v _ _ => by have := h u; have := h v; omega

end Degrees

/-- Each of the 12 notes on hexagonal pads has six neighbours. -/
theorem degree_hexNotes : ∀ x, HexTours.hexNotes.degree x = 6 := by
  decide +kernel

/-- **The 12 notes on hexagonal pads have the crossing property**: six neighbours are half of the
12 notes. -/
theorem crossingProperty_hexNotes : CrossingProperty HexTours.hexNotes :=
  have : Nontrivial (ZMod 12) := ⟨0, 1, by decide⟩
  crossingProperty_of_dirac fun x => by rw [degree_hexNotes x, ZMod.card]

end Backbite
