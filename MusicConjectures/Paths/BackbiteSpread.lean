module

public import MusicConjectures.Paths.BackbiteJoints

/-!
# A weaker statement, proved: a crossing that leaves the common stretch whole

Do backbites link all Hamiltonian paths of a graph with the crossing property (every Hamiltonian path has
a crossing)? In general this is open. Here a stronger hypothesis gives a complete proof, for graphs of
any size.

Fix **one** Hamiltonian cycle `D`. A path that is not a path of `D` has stretches in common with it. A
crossing that does not cut such a stretch makes it longer (`IsLoop.grow_of_crossing`), so the only
obstacle is a path all of whose crossings cut its longest stretch.

* `SparesStretch G D l`: some path linked to `l` contains a longest stretch that `l` has in common with
  `D`, and has a crossing that leaves this stretch whole. (With no move at all this is a condition on
  the crossings of `l`; the path may also move first, as long as the stretch comes back.)
* `CrossingProperty.backbiteLinked_of_hub`: **if every Hamiltonian path has a crossing and, for one
  Hamiltonian cycle `D`, every path with at least seven steps out of `D` spares its stretch, then
  backbites link all Hamiltonian paths.** Up to six steps out of `D`, `BackbiteJoints` needs no such
  hypothesis.
* `backbiteLinked_of_far_crossings`: the same conclusion when every Hamiltonian path has two crossings,
  at places at least `n - 8` apart for `n` vertices (for `n = 9`: two crossings). For large `n` this
  is a strong hypothesis.
* `CrossingProperty.backbiteLinked_of_card_le_eight`: with at most eight vertices the crossing
  property is enough.

These theorems do not settle the question for the crossing property alone. The question is
A. Kazazi's (arXiv:2610.05068, 2026; `Backbite`), in the wide form of `BackbiteCrossing`; the theorems and proofs here are
ours.
-/

@[expose] public section

namespace Backbite

open List SimpleGraph

variable {V : Type*} {G D : SimpleGraph V}

/-- The path `l` has a crossing that leaves `T` whole: `T` is on one side of it. -/
def CrossesBeside (G : SimpleGraph V) (l T : List V) : Prop :=
  ∃ X Y, l = X ++ Y ∧ IsCrossing G X Y ∧ (T <:+: X ∨ T <:+: Y)

/-- For some longest stretch `T` that `l` has in common with `D`, a path linked to `l` contains `T` and
has a crossing that leaves it whole. -/
def SparesStretch (G D : SimpleGraph V) (l : List V) : Prop :=
  ∃ T, T <:+: l ∧ T.IsChain D.Adj ∧ T.length = longest D l ∧
    ∃ l', Linked G l l' ∧ CrossesBeside G l' T

/-! ### A stretch grows -/

/-- **A stretch of a path with joined ends grows**: open the closed path at the last vertex of the
stretch, and add the next edge of `D` by one backbite. -/
theorem IsLoop.grow_of_endsJoined (hD : IsLoop D) (hDG : D ≤ G) {U T W : List V}
    (hl : IsHamPath G (U ++ T ++ W)) (hj : EndsJoined G (U ++ T ++ W)) (hT : T ≠ [])
    (hc : T.IsChain D.Adj) (hne : W ++ U ≠ []) :
    ∃ l', Linked G (U ++ T ++ W) l' ∧ T.length < longest D l' := by
  obtain ⟨a, b, ha, hb, hab⟩ := hj
  have h1 : Linked G (U ++ T ++ W) (W ++ U ++ T) := by simpa using linked_rot hl ha hb hab
  have hnd := (h1.isHamPath hl).1
  obtain ⟨y, hy⟩ := exists_last hT
  obtain ⟨v, hv⟩ := exists_mem_of_ne_nil _ hne
  obtain ⟨w, hw, hyw⟩ := hD.exists_next hc (nodup_append.mp hnd).2.1 hy
    (fun h => (nodup_append.mp hnd).2.2 v hv v h rfl)
  obtain ⟨Q₁, Q₂, hQ⟩ := append_of_mem
    ((mem_append.mp ((h1.isHamPath hl).2.1 w)).resolve_right hw)
  rw [hQ] at h1
  have h2 := linked_back (G := G) (U := Q₁ ++ [w]) (W := Q₂ ++ T) (u := w) (w := y) (by simp)
    (by simp [getLast?_append, hy]) (hDG hyw)
  refine ⟨_, h1.trans (by simpa using h2), ?_⟩
  have hs : (w :: T.reverse).IsChain D.Adj := by
    refine isChain_cons.mpr ⟨fun z hz => ?_, isChain_reverse.mpr (hc.imp fun _ _ h => h.symm)⟩
    obtain rfl : y = z := by simpa [hy] using hz
    exact hyw.symm
  have := le_longest (l := Q₁ ++ (w :: (T.reverse ++ Q₂.reverse))) ⟨Q₁, Q₂.reverse, by simp⟩ hs
  simp only [length_cons, length_reverse] at this
  exact this

/-- **A stretch on one side of a crossing grows.** -/
theorem IsLoop.grow_of_crossing (hD : IsLoop D) (hDG : D ≤ G) {l T : List V} (hl : IsHamPath G l)
    (hT : T ≠ []) (hc : T.IsChain D.Adj) (h : CrossesBeside G l T) :
    ∃ l', Linked G l l' ∧ T.length < longest D l' := by
  obtain ⟨X, Y, rfl, hXY, h⟩ := h
  obtain ⟨hX, hY⟩ := hXY.ne_nil
  obtain ⟨hk, hj⟩ := hXY.linked
  have hl' := hk.isHamPath hl
  rcases h with ⟨A, B, rfl⟩ | ⟨A, B, rfl⟩
  · have e : (A ++ T ++ B).reverse ++ Y = B.reverse ++ T.reverse ++ (A.reverse ++ Y) := by simp
    rw [e] at hl' hj hk
    obtain ⟨l', h1, h2⟩ := hD.grow_of_endsJoined hDG hl' hj (by simpa using hT)
      (isChain_reverse.mpr (hc.imp fun _ _ h => h.symm)) (by simp [hY])
    exact ⟨l', hk.trans h1, by simpa using h2⟩
  · have e : X.reverse ++ (A ++ T ++ B) = (X.reverse ++ A) ++ T ++ B := by simp
    rw [e] at hl' hj hk
    obtain ⟨l', h1, h2⟩ := hD.grow_of_endsJoined hDG hl' hj hT hc (by simp [hX])
    exact ⟨l', hk.trans h1, h2⟩

/-! ### One Hamiltonian cycle as a hub -/

/-- **The weaker statement, for graphs of any size.** Let every Hamiltonian path of `G` have a crossing,
and let `D` be a loop in `G`. If every Hamiltonian path with at least seven joints relative to `D`
spares its stretch, backbites link all Hamiltonian paths of `G`. -/
theorem CrossingProperty.backbiteLinked_of_hub (hG : CrossingProperty G) (hD : IsLoop D)
    (hDG : D ≤ G) (h : ∀ l, IsHamPath G l → 7 ≤ joints D l → SparesStretch G D l) :
    BackbiteLinked G := by
  have key : ∀ l, IsHamPath G l → ∃ l', Linked G l l' ∧ joints D l' ≤ 6 := fun l hl =>
    exists_linked_of_longest (D := D) (Q := fun _ => True) (fun l hl _ => by
      rcases Nat.lt_or_ge 6 (joints D l) with h0 | h0
      · obtain ⟨T, -, hc, hT, l', h1, h2⟩ := h l hl h0
        have hT0 : T ≠ [] := by
          rintro rfl
          obtain ⟨a, l, rfl⟩ := exists_cons_of_ne_nil (l := l) (by rintro rfl; simp [joints] at h0)
          have := le_longest (D := D) (T := [a]) (l := a :: l) ⟨[], l, rfl⟩ (by simp)
          simp at hT this
          omega
        obtain ⟨l₂, h3, h4⟩ := hD.grow_of_crossing hDG (h1.isHamPath hl) hT0 hc h2
        exact ⟨l₂, h1.trans h3, Or.inr ⟨trivial, hT ▸ h4⟩⟩
      · exact ⟨l, .refl, Or.inl h0⟩) hl trivial
  intro l m hl hm
  obtain ⟨l', h1, h2⟩ := key l hl
  obtain ⟨m', h3, h4⟩ := key m hm
  obtain ⟨m₂, h5, h6⟩ := hG.loopsLinked_six D hD hDG m' (h3.isHamPath hm) h4
  have hm₂ := (h3.trans h5).isHamPath hm
  exact (h1.trans (hG.loopsLinked_six.linked hD hDG (h1.isHamPath hl) h2
    ⟨hm₂.1, hm₂.2.1, joints_eq_zero.mp h6⟩)).trans ((h3.trans h5).symm hm)

/-- The same with the hypothesis on every Hamiltonian cycle, so that none has to be given. -/
theorem CrossingProperty.backbiteLinked_of_spares (hG : CrossingProperty G)
    (h : ∀ D ≤ G, IsLoop D → ∀ l, IsHamPath G l → 7 ≤ joints D l → SparesStretch G D l) :
    BackbiteLinked G := by
  classical
  intro l l' hl hl'
  rcases Nat.lt_or_ge l.length 3 with h3 | h3
  · exact linked_of_length_le_two hl hl' (by omega)
  obtain ⟨X, Y, rfl, hc⟩ := (hG l hl).exists_cut
  have hm := hc.linked.1.isHamPath hl
  obtain ⟨D, hDG, hD, -, -⟩ := exists_isLoop hm hc.linked.2 (hl.length_eq hm ▸ h3)
  exact hG.backbiteLinked_of_hub hD hDG (h D hDG hD) _ l' hl hl'

/-! ### Two crossings far apart -/

/-- A path has at most as many joints as vertices out of a stretch of `D` that it contains. -/
theorem joints_add_length_le {l T : List V} (h : T <:+: l) (hc : T.IsChain D.Adj) :
    joints D l + T.length ≤ l.length := by
  have key : ∀ l : List V, joints D l + 1 ≤ l.length + if l = [] then 1 else 0 := by
    intro l
    induction l with
    | nil => simp [joints]
    | cons a l ih =>
      rcases l with _ | ⟨b, l⟩
      · simp [joints]
      · have h1 := off_le_one (D := D) a b
        simp only [joints, length_cons, reduceCtorEq, ite_false] at ih ⊢
        omega
  obtain ⟨U, W, rfl⟩ := h
  have h0 := joints_eq_zero.mpr hc
  have h1 := (joints_append_bounds (D := D) U T).2
  have h2 := (joints_append_bounds (D := D) (U ++ T) W).2
  have hU := key U
  have hW := key W
  rcases eq_or_ne U [] with rfl | hU0 <;> rcases eq_or_ne W [] with rfl | hW0 <;>
    simp_all [joints] <;> omega

/-- A crossing at the place `i` leaves a block whole when the block ends at `i` or before, or starts
after it. -/
theorem crossesBeside_of_getElem {L U T W : List V} {i : ℕ} (e : U ++ T ++ W = L)
    (hi : i + 1 < L.length) (h1 : G.Adj (L[0]'(by omega)) L[i + 1])
    (h2 : G.Adj (L[L.length - 1]'(by omega)) (L[i]'(by omega)))
    (h : i < U.length ∨ U.length + T.length ≤ i + 1) : CrossesBeside G L T := by
  refine ⟨_, _, (take_append_drop (i + 1) L).symm, isCrossing_take_drop hi h1 h2, ?_⟩
  subst e
  rcases h with h | h
  · right
    rw [append_assoc, drop_append_of_le_length (by omega)]
    exact ⟨U.drop (i + 1), W, by simp⟩
  · left
    rw [take_append, take_of_length_le (by simp; omega)]
    exact ⟨U, W.take (i + 1 - (U ++ T).length), rfl⟩

/-- **Two crossings far apart.** If every Hamiltonian path has crossings at two places `i` and `j` with
`j - i ≥ n - 8` (`n` the number of vertices), and `i < j`, backbites link all Hamiltonian paths. -/
theorem backbiteLinked_of_far_crossings
    (h : ∀ l, IsHamPath G l → ∃ i j, ∃ hj : j + 1 < l.length, ∃ hij : i ≤ j, l.length ≤ j - i + 8 ∧
      (G.Adj (l[0]'(by omega)) (l[i + 1]'(by omega)) ∧
        G.Adj (l[l.length - 1]'(by omega)) (l[i]'(by omega))) ∧
      G.Adj (l[0]'(by omega)) l[j + 1] ∧ G.Adj (l[l.length - 1]'(by omega)) (l[j]'(by omega))) :
    BackbiteLinked G := by
  have hG : CrossingProperty G := fun l hl => by
    obtain ⟨i, j, hj, -, -, -, h1, h2⟩ := h l hl
    exact ⟨j, hj, h1, h2⟩
  refine hG.backbiteLinked_of_spares fun D _ _ l hl h7 => ?_
  obtain ⟨T, hT, hc, hTl⟩ := exists_longest D l
  refine ⟨T, hT, hc, hTl, l, .refl, ?_⟩
  have hlen := joints_add_length_le hT hc
  obtain ⟨i, j, hj, hij, h8, ⟨h1, h2⟩, h3, h4⟩ := h l hl
  obtain ⟨U, W, e⟩ := hT
  have hle := congrArg length e
  simp only [length_append] at hle
  by_cases hi : i < U.length ∨ U.length + T.length ≤ i + 1
  · exact crossesBeside_of_getElem e (by omega) h1 h2 hi
  · exact crossesBeside_of_getElem e hj h3 h4 (by omega)

/-- **With at most eight vertices the crossing property is enough**: backbites link all Hamiltonian
paths. -/
theorem CrossingProperty.backbiteLinked_of_card_le_eight [Fintype V] (hG : CrossingProperty G)
    (h : Fintype.card V ≤ 8) : BackbiteLinked G := by
  refine backbiteLinked_of_far_crossings fun l hl => ?_
  obtain ⟨i, hi, h1, h2⟩ := hG l hl
  have := hl.1.length_le_card
  exact ⟨i, i, hi, le_rfl, by omega, ⟨h1, h2⟩, h1, h2⟩

end Backbite
