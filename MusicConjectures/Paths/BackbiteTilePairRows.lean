module

public import MusicConjectures.Paths.BackbiteLadder
public import MusicConjectures.Paths.BackbiteTileGaps
public import MusicConjectures.Paths.BackbiteTilePair
public import MusicConjectures.Paths.BackbiteTileWalk

/-!
# Any two settled closed rows are linked, on a board that no two notes cut

On a board of tiles (`IsBoard`), a closed row that passes each tile by two opposite sides is
settled. If no two notes cut the board (`NoGap`), **any two settled closed rows are linked by
backbites** (`linked_of_noGap`). To go from one to the other, take a tile in which they differ:

* if it is free, turn it (`IsRow.linked_turn`);
* if not, it alternates with another one in which they differ. If some tile of the board is free,
  turn both by turns of free tiles (`Sides.round`); the chain of tiles that this needs exists
  because no two notes cut the board (`IsRow.chain_of_noGap`);
* if no tile is free, turn both together. This is a chain of such pair turns for tiles that share a
  note (`Sides.pairTurns`), and each of these is a link (`IsRow.linked_pair`): after one backbite at
  the common note, the row has at most two edges that are not in the new closed row, and
  `loopsLinked_two` ends.

`linked_of_isRow` is the case where some tile is free on every settled closed row.
-/

@[expose] public section

namespace Backbite

open List SimpleGraph

variable {V T : Type*}

/-- Rows linked in a graph are linked in a larger one. -/
theorem Linked.mono {D G : SimpleGraph V} (h : D ≤ G) {l m : List V} (hl : Linked D l m) :
    Linked G l m := by
  have := hl.map (f := id) fun _ _ h' => h h'
  rwa [List.map_id, List.map_id] at this

namespace Tiles

variable {C : T → Bool → Bool → V} {D G : SimpleGraph V}

/-- The edges make a loop as soon as they have the functions `S`. -/
theorem Sides.isLoop [DecidableEq T] [Nonempty V] (hB : IsBoard C) {S : T → V → ZMod 2}
    (h : Sides C S) : IsLoop (edges C) := by
  classical
  refine ⟨⟨fun v w => ?_⟩, hB.ncard_neighborSet⟩
  have key := h.one (fun x => if (edges C).Reachable v x then 1 else 0) (fun u k => by
    have e : (edges C).Reachable v (C u false k) ↔ (edges C).Reachable v (C u true k) :=
      ⟨fun h' => h'.trans (hB.adj u false k).reachable,
        fun h' => h'.trans (hB.adj u false k).symm.reachable⟩
    simp only [e]) v w
  by_contra hn
  simp only [Reachable.refl, hn, ite_true, ite_false] at key
  exact one_ne_zero key

/-- A step of a path of `D` is an edge of `D`. -/
theorem adj_of_mem_steps {l : List V} (hc : l.IsChain D.Adj) {x y : V} (h : s(x, y) ∈ steps l) :
    D.Adj x y := by
  obtain ⟨X, Y, p, q, e, e'⟩ := exists_of_mem_steps h
  have h1 := isChain_iff_forall_rel_of_append_cons_cons.mp hc e
  rcases Sym2.eq_iff.mp e' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h1
  · exact h1.symm

/-! ### Opening a closed row at a corner -/

/-- A closed row `B ++ A`, with `A = s … v` and `B = w … r`, opened before `v`. -/
theorem exists_open_corner {A B : List V} {v w r s : V} (hs : A.head? = some s) (hv : A.getLast? = some v)
    (hw : B.head? = some w) (hr : B.getLast? = some r) (hsv : s ≠ v) (hwr : w ≠ r)
    (h : IsHamPath D (B ++ A)) (hvw : D.Adj v w) :
    ∃ P Q, IsHamPath D (v :: w :: (P ++ r :: s :: Q)) ∧
      Linked D (B ++ A) (v :: w :: (P ++ r :: s :: Q)) := by
  obtain ⟨A, rfl⟩ := getLast?_eq_some_iff.mp hv
  obtain ⟨Q, rfl⟩ : ∃ Q, A = s :: Q := by
    rcases A with _ | ⟨c, Q⟩
    · exact absurd (by simpa using hs.symm) hsv
    · obtain rfl : c = s := by simpa using hs
      exact ⟨Q, rfl⟩
  obtain ⟨P, rfl⟩ : ∃ P, B = w :: (P ++ [r]) := by
    obtain ⟨Z, rfl⟩ := getLast?_eq_some_iff.mp hr
    rcases Z with _ | ⟨c, P⟩
    · exact absurd (by simpa using hw.symm) hwr
    · obtain rfl : c = w := by simpa using hw
      exact ⟨P, rfl⟩
  have h1 := linked_rot (G := D) (U := w :: (P ++ [r]) ++ s :: Q) (W := [v]) (x := w) (y := v)
    (by simpa using h) (by simp) (by rw [getLast?_append]; rfl) hvw.symm
  have e1 : w :: (P ++ [r]) ++ s :: Q ++ [v] = w :: (P ++ [r]) ++ (s :: Q ++ [v]) :=
    append_assoc _ _ _
  have e2 : [v] ++ (w :: (P ++ [r]) ++ s :: Q) = v :: w :: (P ++ r :: s :: Q) := by simp
  rw [e1, e2] at h1
  exact ⟨P, Q, h1.isHamPath h, h1⟩

/-- **Open a settled closed row at a corner** of a tile that is not free: it reads `v w … r s …`,
the corners of the tile in this order round the tile. -/
theorem IsRow.exists_corner_first [DecidableEq T] (hB : IsBoard C) {S : T → V → ZMod 2}
    (hS : Sides C S) {t : T} (ht : alt C S t t = 0) (hG : edges C ≤ G) {l : List V}
    (hl : IsRow C l) (i k : Bool) :
    ∃ P Q, IsHamPath (edges C)
        (C t i k :: C t (!i) k :: (P ++ C t (!i) (!k) :: C t i (!k) :: Q)) ∧
      Linked G l (C t i k :: C t (!i) k :: (P ++ C t (!i) (!k) :: C t i (!k) :: Q)) := by
  obtain ⟨X, Y, m, m', h1, h2, h3, h4, h5, h6⟩ := hl.exists_cut hB t
  have hm : m' = m := by
    by_contra h
    have h7 := (alt_cut hB (hl.isLoop hB) hS h1 h3 h4 h5 h6).mpr (Bool.eq_not_of_ne h)
    exact zero_ne_one (ht.symm.trans h7)
  rw [hm] at h5 h6
  -- the two ways to put the stretches, each read in both directions
  have l1 : Linked (edges C) l (X ++ Y) := by
    obtain ⟨n, hn⟩ := h2
    rw [← hn]
    exact linked_rotate hl.1 hl.2 n
  have l2 : Linked (edges C) (X ++ Y) (Y ++ X) :=
    linked_rot h1 (by rw [head?_append, h3]; rfl) (by rw [getLast?_append, h4]; rfl)
      (hB.adj t m false)
  have h1' := l2.isHamPath h1
  have fin : ∀ A B : List V, Linked (edges C) l (B ++ A) → IsHamPath (edges C) (B ++ A) →
      A.head? = some (C t i (!k)) → A.getLast? = some (C t i k) →
      B.head? = some (C t (!i) k) → B.getLast? = some (C t (!i) (!k)) →
      ∃ P Q, IsHamPath (edges C)
          (C t i k :: C t (!i) k :: (P ++ C t (!i) (!k) :: C t i (!k) :: Q)) ∧
        Linked G l (C t i k :: C t (!i) k :: (P ++ C t (!i) (!k) :: C t i (!k) :: Q)) := by
    intro A B hl' hh a1 a2 b1 b2
    have ne : ∀ j j', j ≠ j' → ∀ i', C t i' j ≠ C t i' j' := fun j j' hj i' e =>
      hj (hB.inj e).2
    obtain ⟨P, Q, h7, h8⟩ := exists_open_corner a1 a2 b1 b2 (ne _ _ (by simp) _) (ne _ _ (by simp) _) hh
      (hB.adj t i k)
    exact ⟨P, Q, h7, (hl'.trans h8).mono hG⟩
  by_cases hi : i = m
  · subst hi
    cases k
    · refine fin X.reverse Y.reverse ?_ ?_ (by simp [h5]) (by simp [h3]) (by simp [h4])
        (by simp [h6])
      · rw [← reverse_append]; exact l1.trans (.reverse _)
      · rw [← reverse_append]; exact h1.reverse
    · exact fin X Y (l1.trans l2) h1' (by simp [h3]) (by simp [h5]) (by simp [h6]) (by simp [h4])
  · obtain rfl : i = !m := Bool.eq_not_of_ne hi
    cases k
    · exact fin Y X l1 h1 (by simp [h6]) (by simp [h4]) (by simp [h3]) (by simp [h5])
    · refine fin Y.reverse X.reverse ?_ ?_ (by simp [h4]) (by simp [h6]) (by simp [h5])
        (by simp [h3])
      · rw [← reverse_append]; exact (l1.trans l2).trans (.reverse _)
      · rw [← reverse_append]; exact h1'.reverse

/-! ### A pair turn of two tiles that share a note -/

/-- An edge of a tile does not depend on the end at which one starts. -/
theorem edge_eq (C : T → Bool → Bool → V) (t : T) (i i' j : Bool) :
    s(C t i j, C t (!i) j) = s(C t i' j, C t (!i') j) := by
  by_cases h : i = i'
  · rw [h]
  · rw [Bool.eq_not_of_ne h, Bool.not_not]
    exact Sym2.eq_swap

/-- Two tiles that share a note and alternate, neither of them free: **turning both is a link**. One
backbite at the common note leaves at most two edges out of the new closed row. -/
theorem IsRow.linked_pair [Fintype T] [Fintype V] [DecidableEq T] (hB : IsBoard C)
    {S : T → V → ZMod 2} (hS : Sides C S) {e f : T} (he : alt C S e e = 0) (hf : alt C S f f = 0)
    (hef : alt C S e f = 1) {m k m' k' : Bool} (hv : C e m k = C f m' k')
    (hG : ∀ M, edges (act M C) ≤ G) {l : List V} (hl : IsRow C l) :
    ∃ l', IsRow (act (both e f) C) l' ∧ Linked G l l' := by
  classical
  have hfe : alt C S f e = 1 := (hS.alt_comm hB.paired _ _).trans hef
  have hne : e ≠ f := by rintro rfl; rw [he] at hef; exact zero_ne_one hef
  have : Nonempty V := ⟨C e m k⟩
  have hB' := hB.act (both e f)
  have hG₀ : edges C ≤ G := by simpa only [act_none] using hG fun _ => false
  -- the new closed row
  have hD' := (hS.pair he hf hef hfe).isLoop hB'
  obtain ⟨l', hl'⟩ := hD'.exists_isHamPath
  refine ⟨l', ⟨hl', hD'.endsJoined hl'⟩, ?_⟩
  -- the old one, opened at the common note
  obtain ⟨P, Q, h1, h2⟩ := hl.exists_corner_first hB hS he hG₀ m k
  obtain ⟨U, hU⟩ : ∃ U, U = C e m k :: C e (!m) k :: (P ++ [C e (!m) (!k)]) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = C e m (!k) :: Q := ⟨_, rfl⟩
  have eL : C e m k :: C e (!m) k :: (P ++ C e (!m) (!k) :: C e m (!k) :: Q) = U ++ W := by
    simp [hU, hW]
  rw [eL] at h1 h2
  obtain ⟨cU, cW, -⟩ := isChain_append.mp h1.2.2
  obtain ⟨nU, -, hdis⟩ := nodup_append.mp h1.1
  have vU : C e m k ∈ U := by simp [hU]
  have rU : C e (!m) (!k) ∈ U := by simp [hU]
  have sW : C e m (!k) ∈ W := by simp [hW]
  -- the backbite
  have hvs : (edges (act (both e f) C)).Adj (C e m k) (C e m (!k)) := by
    simpa only [act_both_left hne] using hB'.adj e k m
  have h3 : Linked G (U ++ W) (U.reverse ++ W) :=
    linked_front (by rw [hU]; rfl) (by rw [hW]; rfl) (hG _ hvs)
  have h4 : IsHamPath G (U.reverse ++ W) :=
    h3.isHamPath ⟨h1.1, h1.2.1, h1.2.2.imp fun _ _ h => hG₀ h⟩
  refine h2.trans (h3.trans (loopsLinked_two.linked hD' (hG _) h4 ?_ hl'))
  -- an old edge out of the new closed row is one of two
  have main : ∀ Z, Z = U ∨ Z = W → ∀ x y, s(x, y) ∈ steps Z →
      ¬(edges (act (both e f) C)).Adj x y → s(x, y) = s(C e m k, C e (!m) k) ∨
        s(x, y) = s(C f m' (!k'), C f (!m') (!k')) := by
    intro Z hZ x y h hn
    have hc : Z.IsChain (edges C).Adj := by
      rcases hZ with hZ | hZ
      · rw [hZ]; exact cU
      · rw [hZ]; exact cW
    obtain ⟨hxy, u, i, j, rfl, rfl⟩ := adj_of_mem_steps hc h
    obtain ⟨z1, z2⟩ := mem_of_mem_steps h
    have ends : ∀ i', C u i' j ∈ Z := fun i' => by
      by_cases hi : i' = i
      · rw [hi]; exact z1
      · rw [Bool.eq_not_of_ne hi]; exact z2
    by_cases hue : u = e
    · rw [hue] at ends ⊢
      by_cases hj : j = k
      · rw [hj]; exact Or.inl (edge_eq C e i m k)
      · rw [Bool.eq_not_of_ne hj] at ends
        exfalso
        rcases hZ with hZ | hZ
        · exact hdis _ (hZ ▸ ends m) _ sW rfl
        · exact hdis _ rU _ (hZ ▸ ends (!m)) rfl
    by_cases huf : u = f
    · rw [huf] at h ends ⊢
      by_cases hj : j = k'
      · exfalso
        rw [hj] at h ends
        have v' : C e m k ∈ Z := by rw [hv]; exact ends m'
        rcases hZ with hZ | hZ
        · rw [edge_eq C f i m' k', ← hv, hZ, hU] at h
          rw [hU] at nU
          rcases next_or_prev (X := []) nU h with ⟨Y, e'⟩ | ⟨X, e'⟩
          · exact hne (hB.once hv (cons.inj e').1)
          · simp at e'
        · exact hdis _ vU _ (hZ ▸ v') rfl
      · rw [Bool.eq_not_of_ne hj]; exact Or.inr (edge_eq C f i m' (!k'))
    exact (hn ⟨hxy, u, i, j, (act_both_of_ne hue huf _ _).symm,
      (act_both_of_ne hue huf _ _).symm⟩).elim
  refine (joints_le_card (r := fun x y => s(x, y) ∈ steps (U.reverse ++ W))
    (isChain_of_steps fun _ _ h => h) h4.1
    (S := {s(C e m k, C e (!m) k), s(C f m' (!k'), C f (!m') (!k'))})
    fun x _ y _ hxy hn => ?_).trans Finset.card_le_two
  rw [Finset.mem_insert, Finset.mem_singleton]
  have eU : U.reverse = (C e (!m) k :: (P ++ [C e (!m) (!k)])).reverse ++ [C e m k] := by
    rw [hU, reverse_cons]
  have eUW : U.reverse ++ W =
      (C e (!m) k :: (P ++ [C e (!m) (!k)])).reverse ++ C e m k :: C e m (!k) :: Q := by
    rw [eU, hW, append_assoc, singleton_append]
  rw [eUW, mem_steps_append, ← eU, steps_reverse, ← hW] at hxy
  rcases hxy with h | h | h
  · exact main U (Or.inl rfl) x y h hn
  · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hn hvs).elim
    · exact (hn hvs.symm).elim
  · exact main W (Or.inr rfl) x y h hn

/-- Pair turns of tiles that share a note, one after the other, are links. -/
theorem IsRow.linked_pairTurns [Fintype T] [Fintype V] [DecidableEq T] {C' : T → Bool → Bool → V}
    (hB : IsBoard C) (hG : ∀ M, edges (act M C) ≤ G) (h : Relation.ReflTransGen PairTurn C C')
    {l : List V} (hl : IsRow C l) :
    (∃ M, C' = act M C) ∧ ∃ l', IsRow C' l' ∧ Linked G l l' := by
  induction h with
  | refl => exact ⟨⟨_, (act_none C).symm⟩, l, hl, .refl⟩
  | tail _ hs ih =>
    obtain ⟨⟨M, rfl⟩, l₁, h1, h2⟩ := ih
    obtain ⟨S, e, f, hS, h0, hef, ⟨m, k, m', k', hv⟩, rfl⟩ := hs
    obtain ⟨l₂, h3, h4⟩ := h1.linked_pair (hB.act M) hS (h0 e) (h0 f) hef hv
      (fun N => by rw [act_act]; exact hG _)
    exact ⟨⟨_, act_act _ _ _⟩, l₂, h3, h2.trans h4⟩

/-! ### Any two settled closed rows -/

/-- If no two notes cut the board, any two tiles are joined by a chain of tiles that alternate. -/
theorem IsRow.chain_of_noGap [Fintype T] [Fintype V] [DecidableEq T] (hB : IsBoard C)
    (hgap : NoGap C) {l : List V} (hl : IsRow C l) {S : T → V → ZMod 2} (hS : Sides C S) (r s : T) :
    Relation.ReflTransGen (fun x y => alt C S x y = 1) r s := by
  by_contra hrs
  obtain ⟨Q, h1, h2, g, g', h3⟩ := hl.exists_gap hB hS hrs
  obtain ⟨t, t', m, k, m', k', e, hQ, hQ', hg, hg'⟩ := hgap Q h1 h2 g g'
  exact (h3 t t' m k m' k' e hQ hQ').elim hg hg'

/-- **Any two settled closed rows are linked**, on a board that no two notes cut. -/
theorem linked_of_noGap [Fintype T] [Fintype V] [DecidableEq T] (hB : IsBoard C)
    (hG : ∀ M, edges (act M C) ≤ G) (hgap : NoGap C) {M N : T → Bool} {l m : List V}
    (hl : IsRow (act M C) l) (hm : IsRow (act N C) m) : Linked G l m := by
  induction hd : (Finset.univ.filter fun t => M t ≠ N t).card using Nat.strong_induction_on
    generalizing M l with
  | _ d ih =>
  by_cases h0 : M = N
  · subst h0; exact hl.linked (hB.act M) (hG M) hm
  have hBM := hB.act M
  have hGM : ∀ K, edges (act K (act M C)) ≤ G := fun K => by rw [act_act]; exact hG _
  obtain ⟨S, hS⟩ := hl.exists_sides hBM
  obtain ⟨S', hS'⟩ := hm.exists_sides (hB.act N)
  have back : act (fun t => N t ^^ M t) (act M C) = act N C := by
    rw [act_act]; congr 1; funext t; cases M t <;> cases N t <;> rfl
  -- a set of tiles in which the rows differ, turned by links
  suffices key : ∃ K : T → Bool, (∃ l', IsRow (act K (act M C)) l' ∧ Linked G l l') ∧
      (∀ t, K t = true → M t ≠ N t) ∧ ∃ t, K t = true by
    obtain ⟨K, ⟨l', h3, h4⟩, h2, t, ht⟩ := key
    rw [act_act] at h3
    refine h4.trans (ih _ ?_ h3 rfl)
    rw [← hd]
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun u hu => ?_) |>.mpr ⟨t, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      cases hK : K u
      · simpa [hK] using hu
      · exact h2 u hK
    · simpa using h2 t ht
    · have := h2 t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ht, not_not]
      cases h5 : M t <;> cases h6 : N t <;> simp_all
  have diff : ∀ {t}, (N t ^^ M t) = true ↔ M t ≠ N t := fun {t} => by
    cases M t <;> cases N t <;> simp
  by_cases hf : ∃ t, M t ≠ N t ∧ alt (act M C) S t t = 1
  · obtain ⟨t, h1, h2⟩ := hf
    refine ⟨single t, hl.linked_turn hBM hS h2 (hG M) (hGM _), fun u hu => ?_, t, by simp⟩
    obtain rfl : u = t := by simpa using hu
    exact h1
  have hf0 : ∀ t, M t ≠ N t → alt (act M C) S t t = 0 := fun t h =>
    (zero_or_one _).resolve_right fun h' => hf ⟨t, h, h'⟩
  obtain ⟨e, he⟩ := Function.ne_iff.mp h0
  obtain ⟨f, hf1, hef⟩ := hS.exists_alt (M := fun t => N t ^^ M t) (by rw [back]; exact hS'.one)
    (diff.mpr he)
  have hne : e ≠ f := by rintro rfl; rw [hf0 e he] at hef; exact zero_ne_one hef
  refine ⟨both e f, ?_, fun t ht => ?_, e, by simp [both, hne]⟩
  · by_cases hr : ∃ r, alt (act M C) S r r = 1
    · obtain ⟨r, hr⟩ := hr
      obtain ⟨k, hk⟩ := exists_lev (f := f) (hl.chain_of_noGap hBM (hgap.act M) hS e r)
      exact (hl.linked_turns hBM hGM (hS.round k hBM.paired (hf0 e he) (hf0 f (diff.mp hf1)) hef
        ⟨r, hk, hr⟩)).2
    · exact (hl.linked_pairTurns hBM hGM (hS.pairTurns hBM (hgap.act M)
        (fun u => (zero_or_one _).resolve_right fun h => hr ⟨u, h⟩) hef)).2
  · by_cases h1 : t = e
    · exact h1 ▸ he
    · have h2 : t = f := by simpa [both, h1] using ht
      exact h2 ▸ diff.mp hf1

end Tiles

end Backbite
