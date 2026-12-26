module

public import MusicConjectures.Paths.BackbiteGrow
public import MusicConjectures.Paths.BackbiteJoints

/-!
# A weaker statement, proved: a crossing that leaves the common stretch whole

Do backbites link all Hamiltonian paths of a graph with the crossing property (every Hamiltonian path has
a crossing)? In general this is open. Here a stronger hypothesis gives a complete proof, for graphs of
any size.

Fix **one** Hamiltonian cycle `D`. A path that is not a path of `D` has stretches in common with it. A crossing
that does not cut such a stretch makes it longer (`IsLoop.grow_of_crossing`), so the only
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
A. Kazazi's, "Connectivity of the reconfiguration graph of Hamiltonian paths", arXiv:2610.05068
(2026), in the wide form of `BackbiteCrossing`; the theorems and proofs here are ours.
-/

@[expose] public section

namespace Backbite

open List SimpleGraph

variable {V : Type*} {G D : SimpleGraph V}

/-- `T` is a longest stretch that `l` has in common with `D`. -/
def LongestStretch (D : SimpleGraph V) (l T : List V) : Prop :=
  T <:+: l ∧ T.IsChain D.Adj ∧ ∀ T', T' <:+: l → T'.IsChain D.Adj → T'.length ≤ T.length

/-- The path `l` has a crossing that leaves `T` whole: `l = X ++ Y`, the crossing is between `X` and
`Y`, and `T` is on one side. -/
def CrossesBeside (G : SimpleGraph V) (l T : List V) : Prop :=
  ∃ X Y x x' y y', l = X ++ Y ∧ X.head? = some x ∧ X.getLast? = some x' ∧ Y.head? = some y ∧
    Y.getLast? = some y' ∧ G.Adj x y ∧ G.Adj y' x' ∧ (T <:+: X ∨ T <:+: Y)

/-- For some longest stretch `T` that `l` has in common with `D`, a path linked to `l` contains `T` and
has a crossing that leaves it whole. -/
def SparesStretch (G D : SimpleGraph V) (l : List V) : Prop :=
  ∃ T, LongestStretch D l T ∧ ∃ l', Linked G l l' ∧ CrossesBeside G l' T

theorem exists_longestStretch (D : SimpleGraph V) (l : List V) : ∃ T, LongestStretch D l T := by
  have hb : ∀ k, (∃ T, T <:+: l ∧ T.IsChain D.Adj ∧ T.length = k) → k ≤ l.length := by
    rintro k ⟨T, h, -, rfl⟩
    exact h.length_le
  classical
  have h0 : ∃ T, T <:+: l ∧ T.IsChain D.Adj ∧ T.length = 0 := ⟨[], nil_infix, .nil, rfl⟩
  obtain ⟨T, h1, h2, h3⟩ := Nat.findGreatest_spec
    (P := fun k => ∃ T, T <:+: l ∧ T.IsChain D.Adj ∧ T.length = k) (Nat.zero_le l.length) h0
  exact ⟨T, h1, h2, fun T' h4 h5 => h3 ▸ Nat.le_findGreatest h4.length_le ⟨T', h4, h5, rfl⟩⟩

theorem LongestStretch.ne_nil {l T : List V} (h : LongestStretch D l T) (hl : l ≠ []) : T ≠ [] := by
  rintro rfl
  obtain ⟨a, l, rfl⟩ := exists_cons_of_ne_nil hl
  simpa using h.2.2 [a] ⟨[], l, rfl⟩ (by simp)

/-- A path has at most as many joints as vertices out of a stretch of `D` that it contains. -/
theorem joints_add_length_le {l T : List V} (h : T <:+: l) (hc : T.IsChain D.Adj) :
    joints D l + T.length ≤ l.length := by
  have key : ∀ l : List V, l ≠ [] → joints D l + 1 ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro _
      rcases l with _ | ⟨b, l⟩
      · simp [joints]
      · have := ih (by simp)
        have h1 : off D a b ≤ 1 := by unfold off; split <;> omega
        simp only [joints, length_cons] at this ⊢
        omega
  obtain ⟨U, W, rfl⟩ := h
  have h0 := joints_eq_zero.mpr hc
  have hU : joints D (U ++ T) ≤ U.length := by
    rcases eq_or_ne U [] with rfl | hU
    · simp [h0]
    · have := joints_append_le (D := D) U T
      have := key U hU
      omega
  have hW : joints D (U ++ T ++ W) ≤ joints D (U ++ T) + W.length := by
    rcases eq_or_ne W [] with rfl | hW
    · simp
    · have := joints_append_le (D := D) (U ++ T) W
      have := key W hW
      omega
  simp only [length_append]
  omega

/-- **One Hamiltonian cycle as a hub**: when a path with more than `k` joints always spares its
stretch, every path is linked to a path of the cycle. -/
theorem LoopsLinked.exists_linked_of_spares {k : ℕ} (hk : LoopsLinked G k) (hD : IsLoop D)
    (hDG : D ≤ G) (h : ∀ l, IsHamPath G l → k < joints D l → SparesStretch G D l) {l : List V}
    (hl : IsHamPath G l) : ∃ l', Linked G l l' ∧ joints D l' = 0 := by
  suffices H : ∀ n l' T, Linked G l l' → LongestStretch D l' T → l.length - T.length = n →
      ∃ l', Linked G l l' ∧ joints D l' = 0 by
    obtain ⟨T, hT⟩ := exists_longestStretch D l
    exact H _ l T .refl hT rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l' T hll hT hn
    have hl' := hll.isHamPath hl
    rcases Nat.lt_or_ge k (joints D l') with h0 | h0
    · obtain ⟨S, hS, m, hm, X, Y, x, x', y, y', rfl, hx, hx', hy, hy', hxy, hyx, hXY⟩ :=
        h l' hl' h0
      have hne : l' ≠ [] := by rintro rfl; simp [joints] at h0
      have hST : S.length = T.length :=
        le_antisymm (hT.2.2 S hS.1 hS.2.1) (hS.2.2 T hT.1 hT.2.1)
      obtain ⟨l₂, T₂, h1, h2, h3, h4, -⟩ := hD.grow_of_crossing hDG (hm.isHamPath hl') hx hx' hy hy'
        hxy hyx (hS.ne_nil hne) hS.2.1 hXY
      obtain ⟨T₃, hT₃⟩ := exists_longestStretch D l₂
      have h5 := hT₃.2.2 T₂ h2 h3
      have h6 := ((hll.trans hm).trans h1).isHamPath hl |>.length_eq hl
      have h7 := hT₃.1.length_le
      exact ih (l.length - T₃.length) (by omega) l₂ T₃ ((hll.trans hm).trans h1) hT₃ rfl
    · obtain ⟨l₂, h1, h2⟩ := hk D hD hDG l' hl' h0
      exact ⟨l₂, hll.trans h1, h2⟩

/-- **The weaker statement, for graphs of any size.** Let every Hamiltonian path of `G` have a crossing,
and let `m` be a Hamiltonian path with joined ends of a loop `D` in `G`. If every Hamiltonian path with at
least seven joints relative to `D` spares its stretch, backbites link all Hamiltonian paths of
`G`. -/
theorem CrossingProperty.backbiteLinked_of_hub (hG : CrossingProperty G) (hD : IsLoop D)
    (hDG : D ≤ G) {m : List V} (hm : IsHamPath D m) (hmj : EndsJoined D m)
    (h : ∀ l, IsHamPath G l → 7 ≤ joints D l → SparesStretch G D l) : BackbiteLinked G := by
  have key : ∀ l, IsHamPath G l → Linked G l m := by
    intro l hl
    obtain ⟨l', h1, h0⟩ := hG.loopsLinked_six.exists_linked_of_spares hD hDG h hl
    have hl' := h1.isHamPath hl
    have := hD.linked_of_isHamPath hDG ⟨hl'.1, hl'.2.1, joints_eq_zero.mp h0⟩ hm hmj
    exact h1.trans (this.symm ⟨hm.1, hm.2.1, hm.2.2.imp fun _ _ h => hDG h⟩)
  exact fun l l' hl hl' => (key l hl).trans ((key l' hl').symm hl')

/-- With at most two vertices, all Hamiltonian paths are linked. -/
theorem linked_of_length_le_two {l m : List V} (hl : IsHamPath G l) (hm : IsHamPath G m)
    (h : l.length ≤ 2) : Linked G l m := by
  have hlen := hl.length_eq hm
  have hp : l ~ m := (perm_ext_iff_of_nodup hl.1 hm.1).mpr fun v => by simp [hl.2.1 v, hm.2.1 v]
  match l, m, h, hlen with
  | [], [], _, _ => exact .refl
  | [a], [b], _, _ =>
    obtain rfl : a = b := by simpa using hp
    exact .refl
  | [a, b], [c, d], _, _ =>
    have h1 := hp.mem_iff (a := c)
    have h2 := hp.mem_iff (a := d)
    have h3 := hm.1
    simp only [mem_cons, not_mem_nil, or_false, true_or, or_true, iff_true, nodup_cons,
      not_false_eq_true, nodup_nil, and_self, and_true] at h1 h2 h3
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact absurd rfl h3
    · exact .refl
    · exact Linked.reverse (G := G) [_, _]
    · exact absurd rfl h3

/-- The same with the hypothesis on every Hamiltonian cycle, so that none has to be given. -/
theorem CrossingProperty.backbiteLinked_of_spares (hG : CrossingProperty G)
    (h : ∀ D ≤ G, IsLoop D → ∀ l, IsHamPath G l → 7 ≤ joints D l → SparesStretch G D l) :
    BackbiteLinked G := by
  classical
  intro l l' hl hl'
  rcases Nat.lt_or_ge l.length 3 with h3 | h3
  · exact linked_of_length_le_two hl hl' (by omega)
  obtain ⟨m, hm, hmj, -⟩ := (hG l hl).exists_linked_endsJoined hl
  obtain ⟨D, hDG, hD, -, hmD, hmjD⟩ := exists_isLoop hm hmj (hm.length_eq hl ▸ h3)
  exact hG.backbiteLinked_of_hub hD hDG hmD hmjD (h D hDG hD) l l' hl hl'

/-- A crossing at the place `i` leaves a block whole when the block ends at `i` or before, or starts
after it. -/
theorem crossesBeside_of_getElem {L U T W : List V} {i : ℕ} (e : U ++ T ++ W = L)
    (hi : i + 1 < L.length) (h1 : G.Adj (L[0]'(by omega)) L[i + 1])
    (h2 : G.Adj (L[L.length - 1]'(by omega)) (L[i]'(by omega)))
    (h : i < U.length ∨ U.length + T.length ≤ i + 1) : CrossesBeside G L T := by
  refine ⟨L.take (i + 1), L.drop (i + 1), L[0], L[i], L[i + 1], L[L.length - 1],
    (take_append_drop _ _).symm, ?_, ?_, ?_, ?_, h1, h2, ?_⟩
  · rw [head?_take]; simp [head?_eq_getElem?, getElem?_eq_getElem (show 0 < L.length by omega)]
  · rw [getLast?_eq_getElem?, length_take, getElem?_take]
    have : min (i + 1) L.length - 1 = i := by omega
    simp [this, getElem?_eq_getElem (show i < L.length by omega)]
  · simp [head?_drop, getElem?_eq_getElem hi]
  · rw [getLast?_drop, ite_eq_right (by omega), getLast?_eq_getElem?, getElem?_eq_getElem]
  · subst e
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
  obtain ⟨T, hT⟩ := exists_longestStretch D l
  refine ⟨T, hT, l, .refl, ?_⟩
  have hlen := joints_add_length_le hT.1 hT.2.1
  obtain ⟨i, j, hj, hij, h8, ⟨h1, h2⟩, h3, h4⟩ := h l hl
  obtain ⟨U, W, e⟩ := hT.1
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
