module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import TauCeti.Combinatorics.SimpleGraph.Transitive

/-!
# The arc-transitive cyclic Haar graphs of valency three

The *cyclic Haar graph* of a set `S` of degrees modulo `n` (`SimpleGraph.cyclicHaar S`) has two
copies of `ZMod n` as vertices, `x` in the first being joined to `y` in the second when `y - x ∈ S`.
It is a Cayley graph of the dihedral group of order `2 n`, for reflections only. A graph is
*arc-transitive* when its automorphisms carry any ordered pair of neighbours to any other.

**`SimpleGraph.isArcTransitive_cyclicHaar_iff`**: for distinct `a`, `b`, `c` whose differences
generate `ZMod n` (the graph is connected), the graph of `{a, b, c}` is arc-transitive if and only
if `a² + b² + c² = ab + bc + ca` modulo `n`, or `n` is 4 or 8 and the set is `{z, z + d, z + 3d}`.
In particular it never is for an even `n` other than 4 and 8
(`SimpleGraph.not_isArcTransitive_cyclicHaar_of_even`).

**Sources.** D. Marušič, T. Pisanski, "Symmetries of hexagonal molecular graphs on the torus",
Croat. Chem. Acta 73 (2000) 969–981, Theorem 1, pp. 974–975. Their list is: `K₃,₃` (`n = 3`), the
cube (`n = 4`), the Heawood graph (`n = 7`), the Möbius–Kantor graph (`n = 8`), and for `n ≥ 11` the
sets equivalent to `{0, 1, r + 1}` with `r² + r + 1 = 0`. The equation above gathers the last family
with `n = 3` and `n = 7`. They also find how many automorphisms each graph has, which is not done
here.

**The proof** follows theirs in outline. The edges are coloured by `a`, `b`, `c`. Each edge is on as
many rings of 4 as any other, and on as many rings of 6. For `n ≥ 5` the first count leaves no ring
of 4 of the form `x y x y`. The second leaves three possibilities: the relations of the Heawood
graph, which imply the equation; those of the Möbius–Kantor graph, which imply `n = 8`; or every
ring of 6 has the same colour on opposite edges (`CyclicHaar.rigid_or`). In the last case an
automorphism renames the colours in the same way everywhere (`CyclicHaar.rename_const`), so one that
fixes `0` multiplies the differences by a constant `r` (`CyclicHaar.exists_mul`); turning the three
neighbours of `0` then gives the equation. Conversely the equation gives such an `r`, and the two
exceptions have an explicit symmetry. The counts are finite checks on lists of colours.
-/

@[expose] public section

namespace SimpleGraph

/-- Arc-transitivity (Tau Ceti's `SimpleGraph.IsArcTransitive`) passes along an isomorphism. -/
theorem IsArcTransitive.of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : H.IsArcTransitive) (e : G ≃g H) : G.IsArcTransitive := by
  rw [isArcTransitive_iff] at h ⊢
  intro u v u' v' huv huv'
  obtain ⟨φ, h1, h2⟩ := h (e.map_rel_iff.mpr huv) (e.map_rel_iff.mpr huv')
  exact ⟨(e.trans φ).trans e.symm, by simp [RelIso.trans_apply, h1],
    by simp [RelIso.trans_apply, h2]⟩

variable {n : ℕ}

/-- The cyclic Haar graph of `S`: two copies of `ZMod n`, with `x` in the first joined to `y` in the
second when `y - x ∈ S`. -/
def cyclicHaar (S : Set (ZMod n)) : SimpleGraph (ZMod n ⊕ ZMod n) where
  Adj
    | .inl x, .inr y => y - x ∈ S
    | .inr y, .inl x => y - x ∈ S
    | _, _ => False
  symm := ⟨by rintro (x | x) (y | y) h <;> exact h⟩
  loopless := ⟨by rintro (x | x) h <;> exact h⟩

namespace CyclicHaar

/-! ### Symmetries -/

/-- The affine map `x ↦ d * x + z` carries the graph of `S` to the graph of its image. -/
def affineIso {S T : Set (ZMod n)} (d : (ZMod n)ˣ) (z a : ZMod n)
    (h : ∀ s, s ∈ S ↔ d * s + z ∈ T) : cyclicHaar S ≃g cyclicHaar T where
  toFun
    | .inl x => .inl (d * x + a)
    | .inr y => .inr (d * y + z + a)
  invFun
    | .inl x => .inl (↑d⁻¹ * (x - a))
    | .inr y => .inr (↑d⁻¹ * (y - z - a))
  left_inv := by rintro (x | x) <;> simp [add_sub_assoc]
  right_inv := by
    rintro (x | x) <;> simp only [Units.mul_inv_cancel_left] <;> ring_nf
  map_rel_iff' := by
    rintro (x | x) (y | y)
    · exact Iff.rfl
    · change d * y + z + a - (d * x + a) ∈ T ↔ y - x ∈ S
      rw [h]; ring_nf
    · change d * x + z + a - (d * y + a) ∈ T ↔ x - y ∈ S
      rw [h]; ring_nf
    · exact Iff.rfl

/-- The exchange of the two copies. -/
def swapIso (S : Set (ZMod n)) : cyclicHaar S ≃g cyclicHaar S where
  toFun
    | .inl x => .inr (-x)
    | .inr y => .inl (-y)
  invFun
    | .inl x => .inr (-x)
    | .inr y => .inl (-y)
  left_inv := by rintro (x | x) <;> simp
  right_inv := by rintro (x | x) <;> simp
  map_rel_iff' := by
    rintro (x | x) (y | y)
    · exact Iff.rfl
    · change -x - -y ∈ S ↔ y - x ∈ S
      ring_nf
    · change -y - -x ∈ S ↔ x - y ∈ S
      ring_nf
    · exact Iff.rfl

/-- It is enough to carry one neighbour of `0` to the others by symmetries that fix `0`. -/
theorem isArcTransitive_of_neighbours {S : Set (ZMod n)} (a : ZMod n)
    (first : ∀ s ∈ S, ∃ φ : cyclicHaar S ≃g cyclicHaar S,
      φ (.inl 0) = .inl 0 ∧ φ (.inr a) = .inr s) : (cyclicHaar S).IsArcTransitive := by
  have up : ∀ x y, y - x ∈ S → ∃ φ : cyclicHaar S ≃g cyclicHaar S,
      φ (.inl 0) = .inl x ∧ φ (.inr a) = .inr y := by
    intro x y hs
    obtain ⟨φ, h2, h3⟩ := first _ hs
    refine ⟨φ.trans (affineIso 1 0 x (by simp)), ?_, ?_⟩
    · rw [RelIso.trans_apply, h2]
      exact congrArg Sum.inl (by simp)
    · rw [RelIso.trans_apply, h3]
      exact congrArg Sum.inr (by simp)
  have all : ∀ u v, (cyclicHaar S).Adj u v → ∃ φ : cyclicHaar S ≃g cyclicHaar S,
      φ (.inl 0) = u ∧ φ (.inr a) = v := by
    rintro (x | x) (y | y) h
    · exact h.elim
    · exact up x y h
    · obtain ⟨φ, h2, h3⟩ := up (-x) (-y) (by
        rw [neg_sub_neg]
        exact h)
      refine ⟨φ.trans (swapIso _), ?_, ?_⟩
      · rw [RelIso.trans_apply, h2]
        exact congrArg Sum.inr (neg_neg x)
      · rw [RelIso.trans_apply, h3]
        exact congrArg Sum.inl (neg_neg y)
    · exact h.elim
  rw [isArcTransitive_iff]
  intro u v u' v' h h'
  obtain ⟨φ, h2, h3⟩ := all u v h
  obtain ⟨φ', h4, h5⟩ := all u' v' h'
  exact ⟨φ.symm.trans φ', by simp [RelIso.trans_apply, ← h2, h4],
    by simp [RelIso.trans_apply, ← h3, h5]⟩

/-- It is enough to turn the three neighbours of `0` by one symmetry. -/
theorem isArcTransitive_of_rotation {c : Fin 3 → ZMod n}
    (ψ : cyclicHaar (Set.range c) ≃g cyclicHaar (Set.range c)) (h0 : ψ (.inl 0) = .inl 0)
    (h1 : ∀ s, ψ (.inr (c s)) = .inr (c (s + 1))) :
    (cyclicHaar (Set.range c)).IsArcTransitive := by
  refine isArcTransitive_of_neighbours (c 0) ?_
  rintro _ ⟨s, rfl⟩
  fin_cases s
  · exact ⟨RelIso.refl _, rfl, rfl⟩
  · exact ⟨ψ, h0, h1 0⟩
  · exact ⟨ψ.trans ψ, by simp [RelIso.trans_apply, h0], by
      simp only [RelIso.trans_apply, h1]; rfl⟩

/-- The symmetry of the graph of `{0, 1, 3}` on 4 degrees (the cube) that turns the neighbours
of `0`. -/
theorem isArcTransitive_four :
    (cyclicHaar (Set.range (![0, 1, 3] : Fin 3 → ZMod 4))).IsArcTransitive := by
  let f : ZMod 4 ⊕ ZMod 4 → ZMod 4 ⊕ ZMod 4 := Sum.map ![0, 2, 3, 1] ![1, 3, 2, 0]
  have hf : ∀ s : Fin 3, f (.inr ((![0, 1, 3] : Fin 3 → ZMod 4) s)) =
      .inr ((![0, 1, 3] : Fin 3 → ZMod 4) (s + 1)) := by decide
  let g : ZMod 4 ⊕ ZMod 4 → ZMod 4 ⊕ ZMod 4 := Sum.map ![0, 3, 1, 2] ![3, 0, 2, 1]
  refine isArcTransitive_of_rotation ⟨⟨f, g, by decide, by decide⟩, ?_⟩ rfl hf
  rintro (x | x) (y | y)
  · exact Iff.rfl
  · change (∃ s, _) ↔ ∃ s, _
    revert x y; decide
  · change (∃ s, _) ↔ ∃ s, _
    revert x y; decide
  · exact Iff.rfl

/-- The same on 8 degrees (the Möbius–Kantor graph). -/
theorem isArcTransitive_eight :
    (cyclicHaar (Set.range (![0, 1, 3] : Fin 3 → ZMod 8))).IsArcTransitive := by
  let f : ZMod 8 ⊕ ZMod 8 → ZMod 8 ⊕ ZMod 8 :=
    Sum.map ![0, 2, 7, 5, 4, 6, 3, 1] ![1, 3, 2, 0, 5, 7, 6, 4]
  have hf : ∀ s : Fin 3, f (.inr ((![0, 1, 3] : Fin 3 → ZMod 8) s)) =
      .inr ((![0, 1, 3] : Fin 3 → ZMod 8) (s + 1)) := by decide
  let g : ZMod 8 ⊕ ZMod 8 → ZMod 8 ⊕ ZMod 8 :=
    Sum.map ![0, 7, 1, 6, 4, 3, 5, 2] ![3, 0, 2, 1, 7, 4, 6, 5]
  refine isArcTransitive_of_rotation ⟨⟨f, g, by decide, by decide⟩, ?_⟩ rfl hf
  rintro (x | x) (y | y)
  · exact Iff.rfl
  · change (∃ s, _) ↔ ∃ s, _
    revert x y; decide
  · change (∃ s, _) ↔ ∃ s, _
    revert x y; decide
  · exact Iff.rfl

/-! ### Walks and colours -/

/-- The neighbour of a vertex along the colour `s`. -/
def nb (c : Fin 3 → ZMod n) : ZMod n ⊕ ZMod n → Fin 3 → ZMod n ⊕ ZMod n
  | .inl x, s => .inr (x + c s)
  | .inr y, s => .inl (y - c s)

variable {c : Fin 3 → ZMod n}

theorem nb_nb (w : ZMod n ⊕ ZMod n) (s : Fin 3) : nb c (nb c w s) s = w := by
  rcases w with x | x <;> simp [nb]

theorem nb_injective (hc : Function.Injective c) (w : ZMod n ⊕ ZMod n) :
    Function.Injective (nb c w) := by
  intro s t h
  rcases w with x | x <;> simpa [nb, hc.eq_iff] using h

theorem adj_iff {u v : ZMod n ⊕ ZMod n} :
    (cyclicHaar (Set.range c)).Adj u v ↔ ∃ s, nb c u s = v := by
  rcases u with x | x <;> rcases v with y | y
  · simp [nb, cyclicHaar]
  · change (∃ s, c s = y - x) ↔ _
    simp [nb, eq_sub_iff_add_eq']
  · change (∃ s, c s = x - y) ↔ _
    simp only [nb, Sum.inl.injEq]
    exact exists_congr fun s => ⟨fun h => by rw [h]; ring, fun h => by rw [← h]; ring⟩
  · simp [nb, cyclicHaar]

/-- How an automorphism renames the colours at each vertex. -/
theorem exists_rename (hc : Function.Injective c)
    (φ : cyclicHaar (Set.range c) ≃g cyclicHaar (Set.range c)) :
    ∃ ρ : ZMod n ⊕ ZMod n → Fin 3 → Fin 3, (∀ w, Function.Injective (ρ w)) ∧
      (∀ w s, φ (nb c w s) = nb c (φ w) (ρ w s)) ∧ ∀ w s, ρ (nb c w s) s = ρ w s := by
  have h : ∀ w s, ∃ t, nb c (φ w) t = φ (nb c w s) := fun w s =>
    adj_iff.mp (φ.map_rel_iff.mpr (adj_iff.mpr ⟨s, rfl⟩))
  choose ρ hρ using h
  refine ⟨ρ, fun w s t hst => ?_, fun w s => (hρ w s).symm, fun w s => ?_⟩
  · exact nb_injective hc w (φ.injective (by rw [← hρ, ← hρ, hst]))
  · refine nb_injective hc (φ (nb c w s)) ?_
    rw [hρ, nb_nb, ← hρ w s, nb_nb]

/-- The end of the walk from `w` along a list of colours. -/
def walk (c : Fin 3 → ZMod n) (w : ZMod n ⊕ ZMod n) : List (Fin 3) → ZMod n ⊕ ZMod n
  | [] => w
  | s :: l => walk c (nb c w s) l

/-- The colours of the image of a walk. -/
def ren (c : Fin 3 → ZMod n) (ρ : ZMod n ⊕ ZMod n → Fin 3 → Fin 3) (w : ZMod n ⊕ ZMod n) :
    List (Fin 3) → List (Fin 3)
  | [] => []
  | s :: l => ρ w s :: ren c ρ (nb c w s) l

section Rename

variable {φ : cyclicHaar (Set.range c) ≃g cyclicHaar (Set.range c)}
  {ρ : ZMod n ⊕ ZMod n → Fin 3 → Fin 3}

theorem walk_ren (h2 : ∀ w s, φ (nb c w s) = nb c (φ w) (ρ w s)) (l : List (Fin 3)) :
    ∀ w, walk c (φ w) (ren c ρ w l) = φ (walk c w l) := by
  induction l with
  | nil => exact fun _ => rfl
  | cons s l ih => exact fun w => by rw [ren, walk, walk, ← h2, ih]

theorem ren_injective (h1 : ∀ w, Function.Injective (ρ w)) (l : List (Fin 3)) :
    ∀ w l', ren c ρ w l = ren c ρ w l' → l = l' := by
  induction l with
  | nil => rintro w (_ | ⟨s', l'⟩) h <;> simp_all [ren]
  | cons s l ih =>
    rintro w (_ | ⟨s', l'⟩) h
    · simp [ren] at h
    · simp only [ren, List.cons.injEq] at h
      obtain rfl := h1 w h.1
      rw [ih _ _ h.2]

theorem ren_append (l : List (Fin 3)) (s : Fin 3) :
    ∀ w, ren c ρ w (l ++ [s]) = ren c ρ w l ++ [ρ (walk c w l) s] := by
  induction l with
  | nil => exact fun _ => rfl
  | cons t l ih => exact fun w => by simp [ren, walk, ih]

theorem isChain_ren (h1 : ∀ w, Function.Injective (ρ w)) (h3 : ∀ w s, ρ (nb c w s) s = ρ w s)
    (l : List (Fin 3)) : ∀ w, l.IsChain (· ≠ ·) → (ren c ρ w l).IsChain (· ≠ ·) := by
  induction l with
  | nil => exact fun _ _ => List.isChain_nil
  | cons s l ih =>
    intro w h
    rcases l with _ | ⟨t, l⟩
    · exact List.isChain_singleton _
    · rw [List.isChain_cons_cons] at h
      have := ih (nb c w s) h.2
      rw [ren, ren, List.isChain_cons_cons]
      refine ⟨fun h4 => h.1 (h1 (nb c w s) ?_), this⟩
      rw [h3, h4]

/-- The image of a closed walk that never turns back is another one. -/
theorem closed_ren (h1 : ∀ w, Function.Injective (ρ w))
    (h2 : ∀ w s, φ (nb c w s) = nb c (φ w) (ρ w s)) (h3 : ∀ w s, ρ (nb c w s) s = ρ w s)
    {w : ZMod n ⊕ ZMod n} {s : Fin 3} {l : List (Fin 3)} (hl : (s :: l ++ [s]).IsChain (· ≠ ·))
    (hw : walk c w (s :: l) = w) :
    (ren c ρ w (s :: l) ++ [ρ w s]).IsChain (· ≠ ·) ∧
      walk c (φ w) (ren c ρ w (s :: l)) = φ w := by
  refine ⟨?_, by rw [walk_ren h2, hw]⟩
  have := isChain_ren h1 h3 _ w hl
  rwa [ren_append, hw] at this

end Rename

/-! ### Counting the short rings through an edge

Closed walks of 4 and of 6 steps that never turn back, with a given first colour. With
`p = c 1 - c 0` and `q = c 2 - c 0`, such a walk is closed when `m * p + k * q = 0`, where `(m, k)`
only depends on its colours; `table₄` and `table₆` list these pairs up to sign. -/

/-- The colours of the walks of 4 steps that start with `i` and never turn back. -/
def colours₄ (i : Fin 3) : Finset (Fin 3 × Fin 3 × Fin 3) :=
  {t | [i, t.1, t.2.1, t.2.2, i].IsChain (· ≠ ·)}

/-- The colours of the walks of 6 steps that start with `i` and never turn back. -/
def colours₆ (i : Fin 3) : Finset (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
  {t | [i, t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2, i].IsChain (· ≠ ·)}

/-- A pair or its opposite. -/
def norm (w : ℤ × ℤ) : ℤ × ℤ := if w.1 < 0 ∨ w.1 = 0 ∧ w.2 < 0 then (-w.1, -w.2) else w

/-- The pair of a colour. -/
def vec : Fin 3 → ℤ × ℤ := ![(0, 0), (1, 0), (0, 1)]

/-- The pair of a walk of 4 steps, up to sign. -/
def key₄ (i : Fin 3) (t : Fin 3 × Fin 3 × Fin 3) : ℤ × ℤ :=
  norm (vec i - vec t.1 + vec t.2.1 - vec t.2.2)

/-- The pair of a walk of 6 steps, up to sign. -/
def key₆ (i : Fin 3) (t : Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) : ℤ × ℤ :=
  norm (vec i - vec t.1 + vec t.2.1 - vec t.2.2.1 + vec t.2.2.2.1 - vec t.2.2.2.2)

/-- The pairs of the walks of 4 steps that start with a given colour. -/
def table₄ : Fin 3 → Multiset (ℤ × ℤ) :=
  ![{(0, 2), (1, -2), (1, 1), (1, 1), (2, -1), (2, 0)},
    {(1, -2), (1, 1), (2, -2), (2, -1), (2, -1), (2, 0)},
    {(0, 2), (1, -2), (1, -2), (1, 1), (2, -2), (2, -1)}]

/-- The pairs of the walks of 6 steps that start with a given colour. -/
def table₆ : Fin 3 → Multiset (ℤ × ℤ) :=
  ![{(0, 0), (0, 0), (0, 2), (0, 2), (0, 3), (1, -3), (1, -3), (1, 2), (1, 2), (1,
      2), (2, -3), (2, -2), (2, -2), (2, 0), (2, 0), (2, 1), (2, 1), (2, 1), (3, -2),
      (3, -1), (3, -1), (3, 0)},
    {(0, 0), (0, 0), (0, 2), (0, 2), (1, -3), (1, 2), (2, -3), (2, -3), (2, -2), (2,
      -2), (2, 0), (2, 0), (2, 1), (2, 1), (3, -3), (3, -2), (3, -2), (3, -2), (3, -1)
      , (3, -1), (3, -1), (3, 0)},
    {(0, 0), (0, 0), (0, 2), (0, 2), (0, 3), (1, -3), (1, -3), (1, -3), (1, 2), (1,
      2), (2, -3), (2, -3), (2, -3), (2, -2), (2, -2), (2, 0), (2, 0), (2, 1), (3, -3)
      , (3, -2), (3, -2), (3, -1)}]

theorem map_key₄ : ∀ i, (colours₄ i).val.map (key₄ i) = table₄ i := by decide +kernel

theorem map_key₆ : ∀ i, (colours₆ i).val.map (key₆ i) = table₆ i := by decide +kernel

/-- The combination `m * p + k * q`. -/
def comb (c : Fin 3 → ZMod n) (w : ℤ × ℤ) : ZMod n := w.1 * (c 1 - c 0) + w.2 * (c 2 - c 0)

theorem comb_norm (w : ℤ × ℤ) : comb c (norm w) = 0 ↔ comb c w = 0 := by
  unfold norm
  split_ifs
  · rw [show comb c (-w.1, -w.2) = -comb c w by simp only [comb]; push_cast; ring, neg_eq_zero]
  · exact Iff.rfl

theorem comb_add (v w : ℤ × ℤ) : comb c (v + w) = comb c v + comb c w := by
  simp only [comb, Prod.fst_add, Prod.snd_add]; push_cast; ring

theorem comb_sub (v w : ℤ × ℤ) : comb c (v - w) = comb c v - comb c w := by
  simp only [comb, Prod.fst_sub, Prod.snd_sub]; push_cast; ring

theorem comb_vec (i : Fin 3) : comb c (vec i) = c i - c 0 := by
  fin_cases i <;> simp [comb, vec]

theorem comb_key₄ (i : Fin 3) (t : Fin 3 × Fin 3 × Fin 3) :
    comb c (key₄ i t) = 0 ↔ c i - c t.1 + c t.2.1 - c t.2.2 = 0 := by
  rw [key₄, comb_norm]
  simp only [comb_add, comb_sub, comb_vec]
  ring_nf

theorem comb_key₆ (i : Fin 3) (t : Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) :
    comb c (key₆ i t) = 0 ↔
      c i - c t.1 + c t.2.1 - c t.2.2.1 + c t.2.2.2.1 - c t.2.2.2.2 = 0 := by
  rw [key₆, comb_norm]
  simp only [comb_add, comb_sub, comb_vec]
  ring_nf

/-- `1` when the pair gives a closed walk, `0` otherwise. -/
def ind (c : Fin 3 → ZMod n) (w : ℤ × ℤ) : ℕ := if comb c w = 0 then 1 else 0

theorem card_filter_eq {α : Type*} (A : Finset α) (κ : α → ℤ × ℤ) :
    (A.filter fun t => comb c (κ t) = 0).card = ((A.val.map κ).map (ind c)).sum := by
  rw [Finset.card_filter, Multiset.map_map]
  rfl

theorem walk₄ (w : ZMod n ⊕ ZMod n) (i j k l : Fin 3) :
    walk c w [i, j, k, l] = w ↔ c i - c j + c k - c l = 0 := by
  rcases w with x | x <;> simp only [walk, nb, Sum.inl.injEq, Sum.inr.injEq] <;>
    constructor <;> intro h <;> first | linear_combination h | linear_combination -h

theorem walk₆ (w : ZMod n ⊕ ZMod n) (i j k l m o : Fin 3) :
    walk c w [i, j, k, l, m, o] = w ↔ c i - c j + c k - c l + c m - c o = 0 := by
  rcases w with x | x <;> simp only [walk, nb, Sum.inl.injEq, Sum.inr.injEq] <;>
    constructor <;> intro h <;> first | linear_combination h | linear_combination -h

/-- In an arc-transitive graph there are as many rings of 4 through each edge. -/
theorem count₄_le (hc : Function.Injective c) (h : (cyclicHaar (Set.range c)).IsArcTransitive)
    (i j : Fin 3) : ((table₄ i).map (ind c)).sum ≤ ((table₄ j).map (ind c)).sum := by
  obtain ⟨φ, h0, hij⟩ := isArcTransitive_iff.mp h (adj_iff (u := .inl 0).mpr ⟨i, rfl⟩) (adj_iff.mpr ⟨j, rfl⟩)
  obtain ⟨ρ, h1, h2, h3⟩ := exists_rename hc φ
  have hρ : ρ (.inl 0) i = j := nb_injective hc (.inl 0) (by rw [← hij, h2, h0])
  rw [← map_key₄, ← map_key₄, ← card_filter_eq, ← card_filter_eq]
  refine Finset.card_le_card_of_injOn (fun t => (ρ (walk c (.inl 0) [i]) t.1,
    ρ (walk c (.inl 0) [i, t.1]) t.2.1, ρ (walk c (.inl 0) [i, t.1, t.2.1]) t.2.2)) ?_ ?_
  · intro t ht
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, comb_key₄, colours₄, Finset.mem_filter,
      Finset.mem_univ, true_and] at ht ⊢
    have := closed_ren (l := [t.1, t.2.1, t.2.2]) h1 h2 h3 ht.1
      ((walk₄ (.inl 0) _ _ _ _).mpr ht.2)
    rw [h0, hρ] at this
    refine ⟨?_, (walk₄ (.inl 0) _ _ _ _).mp (Eq.trans ?_ this.2)⟩
    · have h4 := this.1
      simp only [ren, hρ] at h4
      exact h4
    · simp only [ren, hρ]; rfl
  · intro t _ t' _ h4
    have := ren_injective (c := c) h1 [i, t.1, t.2.1, t.2.2] (.inl 0) [i, t'.1, t'.2.1, t'.2.2] (by
      simp only [Prod.mk.injEq] at h4
      simp only [ren, List.cons.injEq, true_and, and_true]
      exact h4)
    simp only [List.cons.injEq, true_and, and_true] at this
    exact Prod.ext this.1 (Prod.ext this.2.1 this.2.2)

/-- In an arc-transitive graph there are as many rings of 6 through each edge. -/
theorem count₆_le (hc : Function.Injective c) (h : (cyclicHaar (Set.range c)).IsArcTransitive)
    (i j : Fin 3) : ((table₆ i).map (ind c)).sum ≤ ((table₆ j).map (ind c)).sum := by
  obtain ⟨φ, h0, hij⟩ := isArcTransitive_iff.mp h (adj_iff (u := .inl 0).mpr ⟨i, rfl⟩) (adj_iff.mpr ⟨j, rfl⟩)
  obtain ⟨ρ, h1, h2, h3⟩ := exists_rename hc φ
  have hρ : ρ (.inl 0) i = j := nb_injective hc (.inl 0) (by rw [← hij, h2, h0])
  rw [← map_key₆, ← map_key₆, ← card_filter_eq, ← card_filter_eq]
  refine Finset.card_le_card_of_injOn (fun t => (ρ (walk c (.inl 0) [i]) t.1,
    ρ (walk c (.inl 0) [i, t.1]) t.2.1, ρ (walk c (.inl 0) [i, t.1, t.2.1]) t.2.2.1,
    ρ (walk c (.inl 0) [i, t.1, t.2.1, t.2.2.1]) t.2.2.2.1,
    ρ (walk c (.inl 0) [i, t.1, t.2.1, t.2.2.1, t.2.2.2.1]) t.2.2.2.2)) ?_ ?_
  · intro t ht
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, comb_key₆, colours₆, Finset.mem_filter,
      Finset.mem_univ, true_and] at ht ⊢
    have := closed_ren (l := [t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2]) h1 h2 h3 ht.1
      ((walk₆ (.inl 0) _ _ _ _ _ _).mpr ht.2)
    rw [h0, hρ] at this
    refine ⟨?_, (walk₆ (.inl 0) _ _ _ _ _ _).mp (Eq.trans ?_ this.2)⟩
    · have h4 := this.1
      simp only [ren, hρ] at h4
      exact h4
    · simp only [ren, hρ]; rfl
  · intro t _ t' _ h4
    have := ren_injective (c := c) h1 [i, t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2] (.inl 0)
      [i, t'.1, t'.2.1, t'.2.2.1, t'.2.2.2.1, t'.2.2.2.2] (by
      simp only [Prod.mk.injEq] at h4
      simp only [ren, List.cons.injEq, true_and, and_true]
      exact h4)
    simp only [List.cons.injEq, true_and, and_true] at this
    exact Prod.ext this.1 (Prod.ext this.2.1 (Prod.ext this.2.2.1
      (Prod.ext this.2.2.2.1 this.2.2.2.2)))

/-! ### The exceptional relations -/

/-- The two differences generate, so a number that kills both is a multiple of `n`. -/
theorem dvd_of_mul_eq_zero {p q u v : ZMod n} (h : u * p + v * q = 1) (m : ℕ)
    (hp : (m : ZMod n) * p = 0) (hq : (m : ZMod n) * q = 0) : n ∣ m := by
  rw [← ZMod.natCast_eq_zero_iff]
  linear_combination (-(m : ZMod n)) * h + u * hp + v * hq

theorem ind_le_one (w : ℤ × ℤ) : ind c w ≤ 1 := by unfold ind; split_ifs <;> omega

theorem comb_of_ind {w : ℤ × ℤ} (h : ind c w = 1) : comb c w = 0 := by
  unfold ind at h; split_ifs at h; assumption

/-- The pairs of the rings of 6 whose opposite steps do not all have the same colour. -/
def badKeys : List (ℤ × ℤ) :=
  [(2, 0), (0, 2), (2, -2), (3, 0), (0, 3), (3, -3), (2, 1), (1, 2), (3, -1), (3, -2), (1, -3),
    (2, -3)]

theorem key₆_cases : ∀ i, ∀ t ∈ colours₆ i, i = t.2.2.1 ∨ key₆ i t ∈ badKeys := by
  decide +kernel

/-- The arithmetic of the counts: when the weighted sums of the nine relations agree on the three
colours, the relations that hold are one of five combinations, or there are none. -/
theorem relations_cases {d₀ d₁ d₂ e₁ e₂ e₃ e₄ e₅ e₆ : ℕ} (he₁ : e₁ ≤ 1) (he₂ : e₂ ≤ 1)
    (he₃ : e₃ ≤ 1) (he₄ : e₄ ≤ 1) (he₅ : e₅ ≤ 1) (he₆ : e₆ ≤ 1) (hd₀ : d₀ ≤ 1) (hd₁ : d₁ ≤ 1)
    (hd₂ : d₂ ≤ 1)
    (h₁ : d₀ + d₁ + 3 * e₁ + 3 * e₂ + 2 * e₃ + e₄ + 2 * e₅ + e₆ =
      d₀ + d₂ + 2 * e₁ + e₂ + 3 * e₃ + 3 * e₄ + e₅ + 2 * e₆)
    (h₂ : d₀ + d₂ + 2 * e₁ + e₂ + 3 * e₃ + 3 * e₄ + e₅ + 2 * e₆ =
      d₁ + d₂ + e₁ + 2 * e₂ + e₃ + 2 * e₄ + 3 * e₅ + 3 * e₆)
    (y₃ : ¬ (d₁ = 1 ∧ d₂ = 1))
    (y₄ : ¬ (e₁ = 1 ∧ e₂ = 1)) (y₅ : ¬ (e₃ = 1 ∧ e₄ = 1)) (y₆ : ¬ (e₅ = 1 ∧ e₆ = 1)) :
    (e₁ = 1 ∧ e₄ = 1 ∧ e₅ = 1) ∨ (e₂ = 1 ∧ e₃ = 1 ∧ e₆ = 1) ∨ (e₂ = 1 ∧ e₄ = 1) ∨
      (e₃ = 1 ∧ e₅ = 1) ∨ (e₁ = 1 ∧ e₆ = 1) ∨
      (d₀ = 0 ∧ d₁ = 0 ∧ d₂ = 0 ∧ e₁ = 0 ∧ e₂ = 0 ∧ e₃ = 0 ∧ e₄ = 0 ∧ e₅ = 0 ∧ e₆ = 0) := by
  have g₁ : (e₁ = 0 ∧ e₂ = 0) ∨ (e₁ = 1 ∧ e₂ = 0) ∨ (e₁ = 0 ∧ e₂ = 1) := by omega
  have g₂ : (e₃ = 0 ∧ e₄ = 0) ∨ (e₃ = 1 ∧ e₄ = 0) ∨ (e₃ = 0 ∧ e₄ = 1) := by omega
  have g₃ : (e₅ = 0 ∧ e₆ = 0) ∨ (e₅ = 1 ∧ e₆ = 0) ∨ (e₅ = 0 ∧ e₆ = 1) := by omega
  clear he₁ he₂ he₃ he₄ he₅ he₆ y₄ y₅ y₆
  rcases g₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases g₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases g₃ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [one_ne_zero, zero_ne_one, and_true, and_false, or_false, false_or, or_true] <;> omega

/-- The relations that hold in an arc-transitive graph on at least 5 degrees. -/
theorem relations (hc : Function.Injective c) (h : (cyclicHaar (Set.range c)).IsArcTransitive)
    {u v : ZMod n} (hgen : u * (c 1 - c 0) + v * (c 2 - c 0) = 1) (hn : 5 ≤ n) :
    (ind c (2, 0) = 0 ∧ ind c (0, 2) = 0 ∧ ind c (2, -2) = 0) ∧
    ((ind c (2, 1) = 1 ∧ ind c (3, -2) = 1 ∧ ind c (1, -3) = 1) ∨
      (ind c (1, 2) = 1 ∧ ind c (3, -1) = 1 ∧ ind c (2, -3) = 1) ∨
      (ind c (1, 2) = 1 ∧ ind c (3, -2) = 1) ∨ (ind c (3, -1) = 1 ∧ ind c (1, -3) = 1) ∨
      (ind c (2, 1) = 1 ∧ ind c (2, -3) = 1) ∨
      (ind c (3, 0) = 0 ∧ ind c (0, 3) = 0 ∧ ind c (3, -3) = 0 ∧ ind c (2, 1) = 0 ∧
        ind c (1, 2) = 0 ∧ ind c (3, -1) = 0 ∧ ind c (3, -2) = 0 ∧ ind c (1, -3) = 0 ∧
        ind c (2, -3) = 0)) := by
  have hp : c 1 - c 0 ≠ 0 := sub_ne_zero.mpr (hc.ne (by decide))
  have hq : c 2 - c 0 ≠ 0 := sub_ne_zero.mpr (hc.ne (by decide))
  have hpq : c 1 - c 0 ≠ c 2 - c 0 := fun h => absurd (hc (sub_left_injective h)) (by decide)
  have a₁ := count₄_le hc h 0 1
  have a₂ := count₄_le hc h 1 2
  have a₃ := count₄_le hc h 2 0
  have b₁ := count₆_le hc h 0 1
  have b₂ := count₆_le hc h 1 2
  have b₃ := count₆_le hc h 2 0
  have hN := dvd_of_mul_eq_zero hgen
  have K : ∀ m k : ℤ, ind c (m, k) = 1 →
      (m : ZMod n) * (c 1 - c 0) + k * (c 2 - c 0) = 0 := fun m k => comb_of_ind
  have hle := ind_le_one (c := c)
  generalize c 1 - c 0 = p at hp hpq hN K
  generalize c 2 - c 0 = q at hq hpq hN K
  have small : ∀ m : ℕ, m < 5 → 0 < m → (m : ZMod n) * p = 0 → (m : ZMod n) * q = 0 → False :=
    fun m h1 h2 h3 h4 => by have := Nat.le_of_dvd h2 (hN m h3 h4); omega
  have i₀ := hle (1, 1); have i₁ := hle (2, -1); have i₂ := hle (1, -2)
  have j₀ := hle (2, -2); have j₁ := hle (0, 2); have j₂ := hle (2, 0)
  have d₀ := hle (3, 0); have d₁ := hle (0, 3); have d₂ := hle (3, -3)
  have e₁ := hle (2, 1); have e₂ := hle (1, 2); have e₃ := hle (3, -1)
  have e₄ := hle (3, -2); have e₅ := hle (1, -3); have e₆ := hle (2, -3)
  simp only [table₄, table₆, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton] at a₁ a₂ a₃ b₁ b₂ b₃
  -- rings of 4
  have x₁ : ¬ (ind c (1, 1) = 1 ∧ ind c (2, -1) = 1) := fun ⟨h1, h2⟩ => by
    have h1 := K _ _ h1; have h2 := K _ _ h2; push_cast at h1 h2
    exact small 3 (by omega) (by omega) (by push_cast; linear_combination h1 + h2)
      (by push_cast; linear_combination 2 * h1 - h2)
  have x₂ : ¬ (ind c (0, 2) = 1 ∧ ind c (2, 0) = 1) := fun ⟨h1, h2⟩ => by
    have h1 := K _ _ h1; have h2 := K _ _ h2; push_cast at h1 h2
    exact small 2 (by omega) (by omega) (by push_cast; linear_combination h2)
      (by push_cast; linear_combination h1)
  have x₃ : ¬ (ind c (1, 1) = 1 ∧ ind c (2, -2) = 1) := fun ⟨h1, h2⟩ => by
    have h1 := K _ _ h1; have h2 := K _ _ h2; push_cast at h1 h2
    exact small 4 (by omega) (by omega) (by push_cast; linear_combination 2 * h1 + h2)
      (by push_cast; linear_combination 2 * h1 - h2)
  have x₄ : ¬ (ind c (2, -1) = 1 ∧ ind c (0, 2) = 1) := fun ⟨h1, h2⟩ => by
    have h1 := K _ _ h1; have h2 := K _ _ h2; push_cast at h1 h2
    exact small 4 (by omega) (by omega) (by push_cast; linear_combination 2 * h1 + h2)
      (by push_cast; linear_combination 2 * h2)
  have x₅ : ¬ (ind c (1, -2) = 1 ∧ ind c (2, 0) = 1) := fun ⟨h1, h2⟩ => by
    have h1 := K _ _ h1; have h2 := K _ _ h2; push_cast at h1 h2
    exact small 4 (by omega) (by omega) (by push_cast; linear_combination 2 * h2)
      (by push_cast; linear_combination h2 - 2 * h1)
  obtain ⟨z₀, z₁, z₂⟩ : ind c (2, 0) = 0 ∧ ind c (0, 2) = 0 ∧ ind c (2, -2) = 0 := by omega
  -- rings of 6
  have y₃ : ¬ (ind c (0, 3) = 1 ∧ ind c (3, -3) = 1) := fun ⟨h1, h2⟩ => by
    have h1 := K _ _ h1; have h2 := K _ _ h2; push_cast at h1 h2
    exact small 3 (by omega) (by omega) (by push_cast; linear_combination h1 + h2)
      (by push_cast; linear_combination h1)
  have y₄ : ¬ (ind c (2, 1) = 1 ∧ ind c (1, 2) = 1) := fun ⟨h1, h2⟩ => by
    have h1 := K _ _ h1; have h2 := K _ _ h2; push_cast at h1 h2
    exact hpq (by linear_combination h1 - h2)
  have y₅ : ¬ (ind c (3, -1) = 1 ∧ ind c (3, -2) = 1) := fun ⟨h1, h2⟩ => by
    have h1 := K _ _ h1; have h2 := K _ _ h2; push_cast at h1 h2
    exact hq (by linear_combination h1 - h2)
  have y₆ : ¬ (ind c (1, -3) = 1 ∧ ind c (2, -3) = 1) := fun ⟨h1, h2⟩ => by
    have h1 := K _ _ h1; have h2 := K _ _ h2; push_cast at h1 h2
    exact hp (by linear_combination h2 - h1)
  exact ⟨⟨z₀, z₁, z₂⟩, relations_cases e₁ e₂ e₃ e₄ e₅ e₆ d₀ d₁ d₂ (by omega) (by omega)
    y₃ y₄ y₅ y₆⟩

/-- In an arc-transitive graph on at least 5 degrees, either opposite steps of every ring of 6 have
the same colour, or the chord is one of the exceptions. -/
theorem rigid_or (hc : Function.Injective c) (h : (cyclicHaar (Set.range c)).IsArcTransitive)
    {u v : ZMod n} (hgen : u * (c 1 - c 0) + v * (c 2 - c 0) = 1) (hn : 5 ≤ n) :
    (∀ i, ∀ t ∈ colours₆ i,
      c i - c t.1 + c t.2.1 - c t.2.2.1 + c t.2.2.2.1 - c t.2.2.2.2 = 0 → i = t.2.2.1) ∨
    (c 1 - c 0) ^ 2 - (c 1 - c 0) * (c 2 - c 0) + (c 2 - c 0) ^ 2 = 0 ∨
    n = 8 ∧ ∃ z d, Set.range c = {z, z + d, z + 3 * d} := by
  obtain ⟨⟨z₀, z₁, z₂⟩, split⟩ := relations hc h hgen hn
  have hset : Set.range c = {c 0, c 0 + (c 1 - c 0), c 0 + (c 2 - c 0)} := by
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  have hN := dvd_of_mul_eq_zero hgen
  have K : ∀ m k : ℤ, ind c (m, k) = 1 →
      (m : ZMod n) * (c 1 - c 0) + k * (c 2 - c 0) = 0 := fun m k => comb_of_ind
  rw [hset]
  generalize c 1 - c 0 = p at hN K ⊢
  generalize c 2 - c 0 = q at hN K ⊢
  have eight : (8 : ℕ) * p = 0 → (8 : ℕ) * q = 0 → n = 8 := fun h1 h2 => by
    have h3 := hN 8 h1 h2
    have h4 := Nat.le_of_dvd (by omega) h3
    interval_cases n <;> omega
  rcases split with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | hz
  · have h1 := K _ _ h1; have h2 := K _ _ h2; push_cast at h1 h2
    exact Or.inr (Or.inl (by linear_combination (q - p) * h1 + p * h2))
  · have h1 := K _ _ h1; have h2 := K _ _ h2; push_cast at h1 h2
    exact Or.inr (Or.inl (by linear_combination p * h1 - q * h2))
  · have h1 := K _ _ h1; have h2 := K _ _ h2; push_cast at h1 h2
    refine Or.inr (Or.inr ⟨eight (by push_cast; linear_combination 2 * h1 + 2 * h2)
      (by push_cast; linear_combination 3 * h1 - h2), c 0 + q, -q, ?_⟩)
    have e1 : c 0 + q + -q = c 0 := by ring
    have e2 : c 0 + q + 3 * -q = c 0 + p := by linear_combination -h1
    rw [e1, e2]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · have h1 := K _ _ h1; have h2 := K _ _ h2; push_cast at h1 h2
    refine Or.inr (Or.inr ⟨eight (by push_cast; linear_combination 3 * h1 - h2)
      (by push_cast; linear_combination h1 - 3 * h2), c 0, p, ?_⟩)
    rw [show c 0 + 3 * p = c 0 + q by linear_combination h1]
  · have h1 := K _ _ h1; have h2 := K _ _ h2; push_cast at h1 h2
    refine Or.inr (Or.inr ⟨eight (by push_cast; linear_combination 3 * h1 + h2)
      (by push_cast; linear_combination 2 * h1 - 2 * h2), c 0 + p, -p, ?_⟩)
    have e1 : c 0 + p + -p = c 0 := by ring
    have e2 : c 0 + p + 3 * -p = c 0 + q := by linear_combination -h1
    rw [e1, e2]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · refine Or.inl fun i t ht hcl => (key₆_cases i t ht).resolve_right fun hk => ?_
    have h1 : ind c (key₆ i t) = 1 := ite_eq_left ((comb_key₆ i t).mpr hcl)
    obtain ⟨w₀, w₁, w₂, w₃, w₄, w₅, w₆, w₇, w₈⟩ := hz
    simp only [badKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk <;>
      rw [hk] at h1 <;> omega

/-! ### The other chords -/

section Rigid

variable {φ : cyclicHaar (Set.range c) ≃g cyclicHaar (Set.range c)}
  {ρ : ZMod n ⊕ ZMod n → Fin 3 → Fin 3}

/-- When opposite steps of every ring of 6 have the same colour, an automorphism renames the
colours in the same way everywhere. -/
theorem rename_const (hrig : ∀ i, ∀ t ∈ colours₆ i,
      c i - c t.1 + c t.2.1 - c t.2.2.1 + c t.2.2.2.1 - c t.2.2.2.2 = 0 → i = t.2.2.1)
    (h1 : ∀ w, Function.Injective (ρ w))
    (h2 : ∀ w s, φ (nb c w s) = nb c (φ w) (ρ w s)) (h3 : ∀ w s, ρ (nb c w s) s = ρ w s)
    (w : ZMod n ⊕ ZMod n) (a : Fin 3) : ρ (nb c w a) = ρ w := by
  have ring6 : ∀ b d : Fin 3, a ≠ b → b ≠ d → d ≠ a → ρ (nb c w a) b = ρ (nb c w d) b := by
    intro b d hab hbd hda
    have hw : walk c (nb c w a) [b, d, a, b, d, a] = nb c w a := (walk₆ _ _ _ _ _ _ _).mpr (by ring)
    have := closed_ren (l := [d, a, b, d, a]) h1 h2 h3 (by simp [hab, hbd, hda]) hw
    simp only [ren, walk₆] at this
    have h4 := hrig _ (_, _, _, _, _) (by
      rw [colours₆, Finset.mem_filter]; exact ⟨Finset.mem_univ _, this.1⟩) this.2
    have h5 : nb c (nb c (nb c (nb c w a) b) d) a = nb c (nb c w d) b := by
      rcases w with x | x <;> simp only [nb] <;> congr 1 <;> ring
    simp only at h4
    rw [h4, h5, h3]
  have key : ∀ b d : Fin 3, a ≠ b → b ≠ d → d ≠ a → ρ (nb c w a) b = ρ w b := by
    intro b d hab hbd hda
    have n1 := (h1 (nb c w a)).ne hab
    have n2 := (h1 w).ne hab
    have n3 := (h1 w).ne hbd
    have n4 := (h1 w).ne hda
    have n5 := (h1 (nb c w d)).ne hbd
    rw [h3] at n1 n5
    rw [← ring6 b d hab hbd hda] at n5
    omega
  funext s
  rcases eq_or_ne a s with rfl | hs
  · exact h3 w a
  · obtain ⟨d, hd1, hd2⟩ : ∃ d : Fin 3, s ≠ d ∧ d ≠ a := by
      clear ring6 key
      revert a s; decide
    exact key s d hs hd1 hd2

/-- Such an automorphism, if it fixes `0`, acts on the differences as a multiplication. -/
theorem exists_mul (hρ : ∀ w s, ρ (nb c w s) = ρ w)
    (h2 : ∀ w s, φ (nb c w s) = nb c (φ w) (ρ w s)) (h0 : φ (.inl 0) = .inl 0)
    {u v : ZMod n} (hgen : u * (c 1 - c 0) + v * (c 2 - c 0) = 1) :
    ∃ r : ZMod n, r * (c 1 - c 0) = c (ρ (.inl 0) 1) - c (ρ (.inl 0) 0) ∧
      r * (c 2 - c 0) = c (ρ (.inl 0) 2) - c (ρ (.inl 0) 0) := by
  set π := ρ (.inl 0) with hπ
  let P : ZMod n → ZMod n → Prop := fun x y => φ (.inl x) = .inl y ∧ ρ (.inl x) = π
  have step : ∀ x y s t, P x y → P (x + (c s - c t)) (y + (c (π s) - c (π t))) := by
    rintro x y s t ⟨h4, h5⟩
    have h6 : (.inl (x + (c s - c t)) : ZMod n ⊕ ZMod n) = nb c (nb c (.inl x) s) t := by
      simp only [nb]; congr 1; ring
    refine ⟨?_, by rw [h6, hρ, hρ, h5]⟩
    rw [h6, h2, h2, hρ, h5, h4]
    simp only [nb]; congr 1; ring
  have mult : ∀ s t (m : ℤ) x y, P x y → P (x + m * (c s - c t)) (y + m * (c (π s) - c (π t))) := by
    intro s t m
    induction m using Int.induction_on with
    | zero => intro x y h; simpa using h
    | succ m ih =>
      intro x y h
      have := step _ _ s t (ih x y h)
      push_cast at this ⊢
      convert this using 1 <;> ring
    | pred m ih =>
      intro x y h
      have := step _ _ t s (ih x y h)
      push_cast at this ⊢
      convert this using 1 <;> ring
  have lin : ∀ a b : ℤ, P (a * (c 1 - c 0) + b * (c 2 - c 0))
      (a * (c (π 1) - c (π 0)) + b * (c (π 2) - c (π 0))) := fun a b => by
    have := mult 2 0 b _ _ (mult 1 0 a 0 0 ⟨h0, rfl⟩)
    simpa using this
  obtain ⟨U, rfl⟩ := ZMod.intCast_surjective u
  obtain ⟨V, rfl⟩ := ZMod.intCast_surjective v
  have all : ∀ a b : ℤ, (U * (c (π 1) - c (π 0)) + V * (c (π 2) - c (π 0))) *
      (a * (c 1 - c 0) + b * (c 2 - c 0)) =
      a * (c (π 1) - c (π 0)) + b * (c (π 2) - c (π 0)) := by
    intro a b
    obtain ⟨N, hN⟩ := ZMod.intCast_surjective (a * (c 1 - c 0) + b * (c 2 - c 0) : ZMod n)
    have e1 := (lin a b).1
    have e2 := (lin (N * U) (N * V)).1
    have e3 : ((N * U : ℤ) : ZMod n) * (c 1 - c 0) + ((N * V : ℤ) : ZMod n) * (c 2 - c 0) =
        a * (c 1 - c 0) + b * (c 2 - c 0) := by
      push_cast; linear_combination (N : ZMod n) * hgen + hN
    rw [e3, e1] at e2
    have e4 := Sum.inl_injective e2
    push_cast at e4
    rw [e4, ← hN]; ring
  refine ⟨U * (c (π 1) - c (π 0)) + V * (c (π 2) - c (π 0)), ?_, ?_⟩
  · simpa using all 1 0
  · simpa using all 0 1

end Rigid

/-- In such an arc-transitive graph the degrees satisfy the equation. -/
theorem eq_zero_of_rigid (hc : Function.Injective c)
    (h : (cyclicHaar (Set.range c)).IsArcTransitive)
    {u v : ZMod n} (hgen : u * (c 1 - c 0) + v * (c 2 - c 0) = 1)
    (hrig : ∀ i, ∀ t ∈ colours₆ i,
      c i - c t.1 + c t.2.1 - c t.2.2.1 + c t.2.2.2.1 - c t.2.2.2.2 = 0 → i = t.2.2.1) :
    (c 1 - c 0) ^ 2 - (c 1 - c 0) * (c 2 - c 0) + (c 2 - c 0) ^ 2 = 0 := by
  have key : ∀ j : Fin 3, ∃ (π : Fin 3 → Fin 3) (r : ZMod n), Function.Injective π ∧ π 0 = j ∧
      r * (c 1 - c 0) = c (π 1) - c (π 0) ∧ r * (c 2 - c 0) = c (π 2) - c (π 0) := by
    intro j
    obtain ⟨φ, h0, hj⟩ := isArcTransitive_iff.mp h (adj_iff (u := .inl 0).mpr ⟨0, rfl⟩) (adj_iff.mpr ⟨j, rfl⟩)
    obtain ⟨ρ, h1, h2, h3⟩ := exists_rename hc φ
    obtain ⟨r, hr⟩ := exists_mul (rename_const hrig h1 h2 h3) h2 h0 hgen
    exact ⟨ρ (.inl 0), r, h1 _, nb_injective hc (.inl 0) (by rw [← hj, h2, h0]), hr⟩
  obtain ⟨π, r, hπ, h0, h1, h2⟩ := key 1
  obtain ⟨π', r', hπ', h0', h1', h2'⟩ := key 2
  have s1 : ∀ π : Fin 3 → Fin 3, Function.Injective π → π 0 = 1 →
      (π 1 = 2 ∧ π 2 = 0) ∨ (π 1 = 0 ∧ π 2 = 2) := by decide
  have s2 : ∀ π : Fin 3 → Fin 3, Function.Injective π → π 0 = 2 →
      (π 1 = 0 ∧ π 2 = 1) ∨ (π 1 = 1 ∧ π 2 = 0) := by decide
  rw [h0] at h1 h2
  rw [h0'] at h1' h2'
  rcases s1 π hπ h0 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at h1 <;> rw [e2] at h2
  · linear_combination (c 1 - c 0) * h2 - (c 2 - c 0) * h1
  rcases s2 π' hπ' h0' with ⟨e1', e2'⟩ | ⟨e1', e2'⟩ <;> rw [e1'] at h1' <;> rw [e2'] at h2'
  · linear_combination (c 2 - c 0) * h1' - (c 1 - c 0) * h2'
  · have f1 : 2 * (c 2 - c 0) = c 1 - c 0 := by
      linear_combination r * h1' - r' * h1 + h1 - h2 + h1'
    have f2 : 2 * (c 1 - c 0) = c 2 - c 0 := by
      linear_combination r' * h2 - r * h2' + h2' - h1' + h2
    linear_combination (c 2 - c 1) * f1 + (c 2 - c 0) * f2

/-! ### Conversely -/

/-- The equation gives an affine map that turns the three degrees. -/
theorem exists_affine_of_eq_zero {u v : ZMod n}
    (hgen : u * (c 1 - c 0) + v * (c 2 - c 0) = 1)
    (h : (c 1 - c 0) ^ 2 - (c 1 - c 0) * (c 2 - c 0) + (c 2 - c 0) ^ 2 = 0) :
    ∃ (d : (ZMod n)ˣ) (z : ZMod n), ∀ s, d * c s + z = c (s + 1) := by
  -- `c 1 - c 0` is invertible
  obtain ⟨i, hi⟩ : ∃ i, i * (c 1 - c 0) = 1 :=
    ⟨u ^ 2 * (c 1 - c 0) + 2 * u * v * (c 2 - c 0) + v ^ 2 * (c 2 - c 1), by
      linear_combination (u * (c 1 - c 0) + v * (c 2 - c 0) + 1) * hgen - v ^ 2 * h⟩
  obtain ⟨r, hr⟩ : ∃ r, r = i * (c 2 - c 1) := ⟨_, rfl⟩
  have r1 : r * (c 1 - c 0) = c 2 - c 1 := by rw [hr]; linear_combination (c 2 - c 1) * hi
  have r2 : r * (c 2 - c 0) = c 0 - c 1 := by
    rw [hr]; linear_combination i * h - (c 1 - c 0) * hi
  have r3 : r * -(r + 1) = 1 := by
    linear_combination (r ^ 2 + r + 1) * hi - i * r * r1 - i * r2
  let d : (ZMod n)ˣ := ⟨r, -(r + 1), r3, by rw [mul_comm]; exact r3⟩
  refine ⟨d, c 1 - r * c 0, fun s => ?_⟩
  fin_cases s
  · change r * c 0 + (c 1 - r * c 0) = c 1
    ring
  · change r * c 1 + (c 1 - r * c 0) = c 2
    linear_combination r1
  · change r * c 2 + (c 1 - r * c 0) = c 0
    linear_combination r2

/-- The equation is enough. -/
theorem isArcTransitive_of_eq_zero {u v : ZMod n}
    (hgen : u * (c 1 - c 0) + v * (c 2 - c 0) = 1)
    (h : (c 1 - c 0) ^ 2 - (c 1 - c 0) * (c 2 - c 0) + (c 2 - c 0) ^ 2 = 0) :
    (cyclicHaar (Set.range c)).IsArcTransitive := by
  obtain ⟨d, z, hs⟩ := exists_affine_of_eq_zero hgen h
  refine isArcTransitive_of_rotation (affineIso d z 0 fun x => ?_) ?_ fun s => ?_
  · constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s + 1, (hs s).symm⟩
    · rintro ⟨s, hx⟩
      refine ⟨s - 1, d.isUnit.mul_left_cancel ?_⟩
      have := hs (s - 1)
      rw [sub_add_cancel, hx] at this
      exact add_right_cancel this
  · exact congrArg Sum.inl (by simp)
  · exact congrArg Sum.inr ((add_zero _).trans (hs s))

/-- The two exceptions are copies of the graphs of `{0, 1, 3}`. -/
theorem isArcTransitive_of_four_or_eight {u v : ZMod n}
    (hgen : u * (c 1 - c 0) + v * (c 2 - c 0) = 1) (hn : n = 4 ∨ n = 8)
    (h : ∃ z d, Set.range c = {z, z + d, z + 3 * d}) :
    (cyclicHaar (Set.range c)).IsArcTransitive := by
  obtain ⟨z, d, hzd⟩ := h
  -- `d` is invertible
  have hd : ∀ s, ∃ k, c s = z + k * d := fun s => by
    have : c s ∈ Set.range c := ⟨s, rfl⟩
    rw [hzd] at this
    rcases this with h | h | h
    · exact ⟨0, by rw [h]; ring⟩
    · exact ⟨1, by rw [h]; ring⟩
    · exact ⟨3, h⟩
  obtain ⟨k₀, h0⟩ := hd 0
  obtain ⟨k₁, h1⟩ := hd 1
  obtain ⟨k₂, h2⟩ := hd 2
  have hu : (u * (k₁ - k₀) + v * (k₂ - k₀)) * d = 1 := by
    rw [h0, h1, h2] at hgen; linear_combination hgen
  let D : (ZMod n)ˣ := ⟨d, _, (mul_comm _ _).trans hu, hu⟩
  have base : (cyclicHaar (Set.range (![0, 1, 3] : Fin 3 → ZMod n))).IsArcTransitive := by
    rcases hn with rfl | rfl
    · exact isArcTransitive_four
    · exact isArcTransitive_eight
  refine base.of_iso (affineIso D z 0 fun x => ?_).symm
  have hx : ∀ y, D * x + z = y ↔ (D : ZMod n) * x = y - z := fun y => eq_sub_iff_add_eq.symm
  have h3 : ∀ y, (D : ZMod n) * x = D * y ↔ x = y := fun y => D.isUnit.mul_right_inj
  rw [hzd]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hx]
  rw [show z - z = (D : ZMod n) * 0 by ring, show z + d - z = (D : ZMod n) * 1 by
    change _ = d * 1; ring, show z + 3 * d - z = (D : ZMod n) * 3 by change _ = d * 3; ring,
    h3, h3, h3]
  simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union,
    Set.mem_insert_iff, Set.mem_singleton_iff]

end CyclicHaar

open CyclicHaar in
/-- **The arc-transitive cyclic Haar graphs of valency three.** Let `a`, `b`, `c` be distinct
degrees modulo `n` whose differences generate `ZMod n` (the graph is connected). The graph of
`{a, b, c}` is arc-transitive if and only if `a² + b² + c² = ab + bc + ca` modulo `n`, or `n` is 4
or 8 and `{a, b, c}` is `{z, z + d, z + 3d}` for some `z` and `d`. -/
theorem isArcTransitive_cyclicHaar_iff [NeZero n] {a b c : ZMod n} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (hgen : AddSubgroup.closure {b - a, c - a} = ⊤) :
    (cyclicHaar {a, b, c}).IsArcTransitive ↔
      a ^ 2 + b ^ 2 + c ^ 2 = a * b + b * c + c * a ∨
      (n = 4 ∨ n = 8) ∧ ∃ z d, ({a, b, c} : Set (ZMod n)) = {z, z + d, z + 3 * d} := by
  obtain ⟨U, V, hUV⟩ := AddSubgroup.mem_closure_pair.mp
    (show (1 : ZMod n) ∈ AddSubgroup.closure {b - a, c - a} by rw [hgen]; trivial)
  have hS : ({a, b, c} : Set (ZMod n)) = Set.range ![a, b, c] := by
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
  have hinj : Function.Injective ![a, b, c] := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hab, hbc, hac, hab.symm, hbc.symm, hac.symm]
  have hg : (U : ZMod n) * (![a, b, c] 1 - ![a, b, c] 0) +
      (V : ZMod n) * (![a, b, c] 2 - ![a, b, c] 0) = 1 := by
    simpa [zsmul_eq_mul] using hUV
  have hf : a ^ 2 + b ^ 2 + c ^ 2 = a * b + b * c + c * a ↔
      (![a, b, c] 1 - ![a, b, c] 0) ^ 2 - (![a, b, c] 1 - ![a, b, c] 0) *
        (![a, b, c] 2 - ![a, b, c] 0) + (![a, b, c] 2 - ![a, b, c] 0) ^ 2 = 0 := by
    change _ ↔ (b - a) ^ 2 - (b - a) * (c - a) + (c - a) ^ 2 = 0
    constructor <;> intro h <;> linear_combination h
  rw [hf, hS]
  constructor
  · intro h
    rcases le_or_gt 5 n with hn | hn
    · rcases rigid_or hinj h hg hn with h1 | h1 | ⟨h1, h2⟩
      · exact Or.inl (eq_zero_of_rigid hinj h hg h1)
      · exact Or.inl h1
      · exact Or.inr ⟨Or.inr h1, h2⟩
    · rw [← hf, ← hS]
      have h0 := NeZero.ne n
      clear h hf hg hinj hS hUV hgen
      interval_cases n
      · exact absurd rfl h0
      · exact absurd (Subsingleton.elim a b) hab
      · exact absurd (show a = c by revert a b c; decide) hac
      · refine Or.inl ?_
        simp only [pow_two]
        revert a b c; decide
      · refine Or.inr ⟨Or.inl rfl, ?_⟩
        have : ∀ a b c : ZMod 4, a ≠ b → b ≠ c → a ≠ c → ∃ z d : ZMod 4,
            ({a, b, c} : Finset (ZMod 4)) = {z, z + d, z + 3 * d} := by decide
        obtain ⟨z, d, hzd⟩ := this a b c hab hbc hac
        exact ⟨z, d, by simpa using congrArg (fun s : Finset (ZMod 4) => (s : Set (ZMod 4))) hzd⟩
  · rintro (h | ⟨hn, h⟩)
    · exact isArcTransitive_of_eq_zero hg h
    · exact isArcTransitive_of_four_or_eight hg hn h

/-- For an even `n` other than 4 and 8 (12 and 24 for instance), no connected cyclic Haar graph of
valency three is arc-transitive. -/
theorem not_isArcTransitive_cyclicHaar_of_even [NeZero n] (hn : 2 ∣ n) (h4 : n ≠ 4) (h8 : n ≠ 8)
    {a b c : ZMod n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hgen : AddSubgroup.closure {b - a, c - a} = ⊤) :
    ¬ (cyclicHaar {a, b, c}).IsArcTransitive := by
  rw [isArcTransitive_cyclicHaar_iff hab hbc hac hgen]
  rintro (h | ⟨h | h, -⟩)
  · obtain ⟨U, V, hUV⟩ := AddSubgroup.mem_closure_pair.mp
      (show (1 : ZMod n) ∈ AddSubgroup.closure {b - a, c - a} by rw [hgen]; trivial)
    have h1 := congrArg (ZMod.castHom hn (ZMod 2)) h
    have h2 := congrArg (ZMod.castHom hn (ZMod 2)) hUV
    simp only [zsmul_eq_mul, map_add, map_mul, map_pow, map_sub, map_one, map_intCast] at h1 h2
    generalize ZMod.castHom hn (ZMod 2) a = x at h1 h2
    generalize ZMod.castHom hn (ZMod 2) b = y at h1 h2
    generalize ZMod.castHom hn (ZMod 2) c = z at h1 h2
    generalize (U : ZMod 2) = s at h2
    generalize (V : ZMod 2) = t at h2
    revert x y z s t; decide
  · exact h4 h
  · exact h8 h

end SimpleGraph
