module

public import KnownResults.Combinatorics.Graph.OreCrossing
public import MusicConjectures.Paths.Backbite
public import MusicConjectures.Paths.HexTours

/-!
# The crossing property of a graph

A **crossing** of a Hamiltonian path `w₁ … wₙ` is an index `i` (`1 ≤ i < n`) with `w₁` joined to
`wᵢ₊₁` and `wₙ` joined to `wᵢ`. A graph has the **crossing property** when every Hamiltonian path
of it has a crossing. This is the hypothesis of the first of the "Two stronger statements" of
`notes/problems/arxiv-2610.05068.md`, whether backbites then link all Hamiltonian paths, asked in
the folder `kazazi-backbite-conjecture` of https://github.com/Estereg/math-results; it is open and
nothing here proves it.

**Joined ends need no separate case.** When `w₁` and `wₙ` are joined, `i = n - 1` is a crossing:
`w₁` is joined to `wₙ`, and `wₙ` to `wₙ₋₁`, its neighbour on the path (`hasCrossing_of_endsJoined`).
The definition is the test of `scripts/backbite_strong.cpp` (`propO`) and
`scripts/backbite_crossing.py`, positions counted from `0`. The scripts set aside the graphs
without a Hamiltonian path; here they have the property vacuously. A path of one vertex has no
crossing, hence the hypothesis `Nontrivial V` below.

* `hasCrossing_iff`: a Hamiltonian path has a crossing exactly when its ends are joined or one
  backbite at its first vertex makes them so (the wording of the note).
* `linked_rotate`: on a path whose ends are joined, a Hamiltonian cycle with one edge left out,
  backbites reach every rotation of it. So the paths left by deleting one edge of a Hamiltonian
  cycle, read either way, are all linked (`linked_of_isRotated`, `linked_of_isRotated_reverse`).
* `backbiteLinked_iff_endsJoined`: **the reduction to cycles**. On a graph with the crossing
  property, backbites link all Hamiltonian paths exactly when they link those with joined ends.
* `crossingProperty_of_ore`: **Ore's condition gives the crossing property**: any two distinct
  non-adjacent vertices have degrees adding up to at least the number of vertices.
* `crossingProperty_of_dirac`: so does Dirac's, every degree at least half the number of vertices
  (the hypothesis of Kazazi's Conjecture 7.8, `KazaziConjecture`).
* `crossingProperty_hexNotes`: the 12 notes on hexagonal pads have it, each note having six
  neighbours. `scripts/backbite_crossing.py` finds the same on the 311 592 paths, by enumeration.

**What stays open** after the reduction: whether, on a graph with the crossing property, any two
Hamiltonian cycles are linked, that is, a path left by deleting one edge of the first and a path
left by deleting one edge of the second. Two cycles `C` and `C'` are linked in one step when some
Hamiltonian path is `C` minus two edges plus one, and also `C'` minus two edges plus one: it is
then one backbite away from a path of each. Nothing here proves that such steps join all the cycles.

Sources: O. Ore, "Note on Hamilton circuits", Amer. Math. Monthly 67 (1960), p. 55, for the
count (`KnownResults/Combinatorics/Graph/OreCrossing.lean`); G. A. Dirac, "Some theorems on
abstract graphs", Proc. London Math. Soc. (3) 2 (1952) 69–81, for the degree condition. Ours: the
Lean wording, the reduction to cycles and the hexagonal case.
-/

@[expose] public section

namespace Backbite

open List

variable {V : Type*} (G : SimpleGraph V)

/-- The path `l` has a **crossing**: for some `i`, its first vertex is joined to `l[i + 1]` and its
last one to `l[i]`. -/
def HasCrossing (l : List V) : Prop :=
  ∃ i, ∃ h : i + 1 < l.length, G.Adj (l[0]'(by omega)) l[i + 1] ∧
    G.Adj (l[l.length - 1]'(by omega)) (l[i]'(by omega))

/-- The **crossing property**: every Hamiltonian path has a crossing. -/
def CrossingProperty : Prop :=
  ∀ l, IsHamPath G l → HasCrossing G l

variable {G}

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

/-- **A crossing, in words**: the two ends are joined, or one backbite at the first vertex makes
them so. -/
theorem hasCrossing_iff {l : List V} (hl : IsHamPath G l) :
    HasCrossing G l ↔ EndsJoined G l ∨ ∃ l', BackbiteAt G l l' ∧ EndsJoined G l' := by
  -- The ends of the path after a backbite at position `j`.
  have key : ∀ j (h0 : 0 < j) (hj : j < l.length),
      EndsJoined G ((l.take j).reverse ++ l.drop j) ↔
        G.Adj (l[j - 1]'(by omega)) (l[l.length - 1]'(by omega)) := by
    intro j h0 hj
    have hlen : ((l.take j).reverse ++ l.drop j).length = l.length := by simp; omega
    have e0 : ((l.take j).reverse ++ l.drop j)[0]'(by omega) = l[j - 1] := by
      rw [getElem_append_left (by simp; omega), getElem_reverse, getElem_take]
      congr 1; simp; omega
    have e1 : ((l.take j).reverse ++ l.drop j)[l.length - 1]'(by omega) = l[l.length - 1] := by
      rw [getElem_append_right (by simp; omega), getElem_drop]
      congr 1; simp; omega
    rw [endsJoined_iff_getElem]
    simp only [hlen, e0, e1]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  constructor
  · rintro ⟨i, hi, hu, hv⟩
    obtain rfl | hi0 := Nat.eq_zero_or_pos i
    · exact Or.inl ((endsJoined_iff_getElem l).mpr ⟨by omega, hv.symm⟩)
    · exact Or.inr ⟨_, ⟨i + 1, by omega, hi, hu, rfl⟩,
        (key (i + 1) (by omega) hi).mpr (by simpa using hv.symm)⟩
  · rintro (h | ⟨_, ⟨j, hj2, hj, hadj, rfl⟩, h⟩)
    · exact hasCrossing_of_endsJoined hl h
    · have e : j - 1 + 1 = j := by omega
      exact ⟨j - 1, by omega, by simpa only [e] using hadj, ((key j (by omega) hj).mp h).symm⟩

/-! ### Reduction to Hamiltonian cycles -/

/-- **One step around the cycle**: when the ends are joined, moving the first vertex to the end is
a reversal then a backbite onto the last vertex, and the ends of the new path are joined. -/
theorem linked_rotate_one {l : List V} (hl : IsHamPath G l) (h : EndsJoined G l) :
    Linked G l (l.rotate 1) ∧ EndsJoined G (l.rotate 1) := by
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp [EndsJoined] at h
  · simp [EndsJoined] at h
  have hab : G.Adj a b := (isChain_cons_cons.mp hl.2.2).1
  have hrot : (a :: b :: t).rotate 1 = b :: t ++ [a] := by simp
  rw [hrot]
  refine ⟨?_, b, a, by simp, getLast?_concat, hab.symm⟩
  rcases t with _ | ⟨c, t⟩
  · exact Linked.reverse [a, b]
  · obtain ⟨x, y, hx, hy, hxy⟩ := h
    obtain rfl : a = x := by simpa using hx
    refine (Linked.reverse _).trans (Relation.ReflTransGen.single (Or.inl ?_))
    have hrev : (a :: b :: c :: t).reverse = (b :: c :: t).reverse ++ [a] := reverse_cons
    have hlen : (b :: c :: t).reverse.length = t.length + 2 := by simp
    have h0 : (a :: b :: c :: t).reverse[0]'(by simp) = y := by
      have := head?_reverse (l := a :: b :: c :: t)
      rw [hy, head?_eq_getElem?, getElem?_eq_getElem (by simp)] at this
      exact Option.some.inj this
    refine ⟨t.length + 2, by omega, by simp, ?_, ?_⟩
    · rw [h0]
      simpa [hrev, getElem_append_right] using hxy.symm
    · rw [hrev, take_left' hlen, drop_left' hlen, reverse_reverse]

/-- **Backbites turn a closed path**: on a Hamiltonian path whose ends are joined they reach every
rotation of it, again with joined ends. -/
theorem linked_rotate {l : List V} (hl : IsHamPath G l) (h : EndsJoined G l) (k : ℕ) :
    Linked G l (l.rotate k) ∧ EndsJoined G (l.rotate k) := by
  induction k with
  | zero => simpa using ⟨Relation.ReflTransGen.refl, h⟩
  | succ k ih =>
    have := linked_rotate_one (ih.1.isHamPath hl) ih.2
    rw [rotate_rotate] at this
    exact ⟨ih.1.trans this.1, this.2⟩

/-- Two paths left by deleting one edge of the same Hamiltonian cycle are linked. -/
theorem linked_of_isRotated {l l' : List V} (hl : IsHamPath G l) (h : EndsJoined G l)
    (hr : l ~r l') : Linked G l l' := by
  obtain ⟨k, rfl⟩ := hr
  exact (linked_rotate hl h k).1

/-- The same when the second path goes round the cycle the other way. -/
theorem linked_of_isRotated_reverse {l l' : List V} (hl : IsHamPath G l) (h : EndsJoined G l)
    (hr : l ~r l'.reverse) : Linked G l l' := by
  simpa using (linked_of_isRotated hl h hr).trans (Linked.reverse l'.reverse)

/-- **From a crossing to a cycle**: a Hamiltonian path with a crossing is linked to one whose ends
are joined (itself, or the path after one backbite). -/
theorem HasCrossing.exists_linked_endsJoined {l : List V} (hl : IsHamPath G l)
    (h : HasCrossing G l) : ∃ l', IsHamPath G l' ∧ EndsJoined G l' ∧ Linked G l l' := by
  rcases (hasCrossing_iff hl).mp h with h | ⟨l', hb, h⟩
  · exact ⟨l, hl, h, Relation.ReflTransGen.refl⟩
  · exact ⟨l', hl.backbite hb, h, Relation.ReflTransGen.single (Or.inl hb)⟩

/-- **The reduction to Hamiltonian cycles.** On a graph with the crossing property, backbites link
all Hamiltonian paths exactly when they link those whose ends are joined, the Hamiltonian cycles
with one edge left out. Only the direction from right to left uses the crossing property. On a
graph without a Hamiltonian path both sides hold, having nothing to link. -/
theorem backbiteLinked_iff_endsJoined (hG : CrossingProperty G) :
    BackbiteLinked G ↔ ∀ l l', IsHamPath G l → EndsJoined G l → IsHamPath G l' →
      EndsJoined G l' → Linked G l l' := by
  refine ⟨fun h l l' hl _ hl' _ => h l l' hl hl', fun h l l' hl hl' => ?_⟩
  obtain ⟨m, hm, hmj, hlm⟩ := (hG l hl).exists_linked_endsJoined hl
  obtain ⟨m', hm', hmj', hlm'⟩ := (hG l' hl').exists_linked_endsJoined hl'
  exact (hlm.trans (h m m' hm hmj hm' hmj')).trans (hlm'.symm hl')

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
