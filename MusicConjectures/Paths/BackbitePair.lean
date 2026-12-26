module

public import MusicConjectures.Paths.BackbiteNear

/-!
# A longest stretch common to two classes of paths

Are all Hamiltonian paths of a graph with the crossing property linked by backbites?
`BackbiteGrow` keeps one Hamiltonian cycle fixed and moves one path. Here **both paths move**: take
two paths `l` and `m`, all the paths linked to `l`, all those linked to `m`, and a longest block
of consecutive vertices that some path of the first kind has in common with some path of the second.
If `l` and `m` are not linked, this block is not the whole path, and it cannot be made longer.

* `Shared G l m T`: a path linked to `l` and a path linked to `m` both contain the block `T`.
* `Shared.grow_of_endsJoined`: a common block that lies on a path **with joined ends** on one side
  grows by one vertex.
* `Shared.grow_of_crossing`: so does one that lies on one side of a crossing. The only crossings
  that do not help at once are those that cut the block in two.
* `Shared.grow_of_prefix`: so does a block at the start of both paths, wherever the crossing is.
* `Extremal G l m T`: `l` and `m` are not linked, `T` is a longest common block and, among the pairs with
  a common block of that length, `l` and `m` share the most steps. `backbiteLinked_iff`: **all
  Hamiltonian paths are linked exactly when there is no extremal pair**.
* `Extremal.cut`: with the crossing property, every crossing of a path of an extremal pair cuts the
  common block.

Whether the crossing property excludes extremal pairs is open: nothing here proves it. The question
is A. Kazazi's, "Connectivity of the reconfiguration graph of Hamiltonian paths", arXiv:2610.05068
(2026), in the wide form of `BackbiteCrossing`; the theorems and proofs here are ours.
-/

@[expose] public section

namespace Backbite

open List SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A path linked to `l` and a path linked to `m` both contain the block `T`. -/
def Shared (G : SimpleGraph V) (l m T : List V) : Prop :=
  ∃ l' m', Linked G l l' ∧ Linked G m m' ∧ T <:+: l' ∧ T <:+: m'

theorem Shared.symm {l m T : List V} (h : Shared G l m T) : Shared G m l T := by
  obtain ⟨l', m', h1, h2, h3, h4⟩ := h
  exact ⟨m', l', h2, h1, h4, h3⟩

theorem Shared.reverse {l m T : List V} (h : Shared G l m T) : Shared G l m T.reverse := by
  obtain ⟨l', m', h1, h2, h3, h4⟩ := h
  exact ⟨l'.reverse, m'.reverse, h1.trans (Linked.reverse _), h2.trans (Linked.reverse _),
    reverse_infix.mpr h3, reverse_infix.mpr h4⟩

theorem Shared.of_linked {l l₁ m m₁ T : List V} (h1 : Linked G l l₁) (h2 : Linked G m m₁)
    (h : Shared G l₁ m₁ T) : Shared G l m T := by
  obtain ⟨l', m', h3, h4, h5, h6⟩ := h
  exact ⟨l', m', h1.trans h3, h2.trans h4, h5, h6⟩

/-- A common block one vertex longer than `T`. -/
def SharedPast (G : SimpleGraph V) (l m T : List V) : Prop :=
  ∃ T', T'.length = T.length + 1 ∧ Shared G l m T'

theorem SharedPast.of_linked {l l₁ m m₁ T : List V} (h1 : Linked G l l₁) (h2 : Linked G m m₁)
    (h : SharedPast G l₁ m₁ T) : SharedPast G l m T := by
  obtain ⟨T', h, h'⟩ := h
  exact ⟨T', h, h'.of_linked h1 h2⟩

/-- The next vertex of the second path, after the block, can be added on the closed path. -/
theorem Shared.next_of_endsJoined {U T W U' W' : List V} {v : V}
    (hl : IsHamPath G (U ++ (T ++ W))) (hj : EndsJoined G (U ++ (T ++ W))) (hT : T ≠ [])
    (hm : IsHamPath G (U' ++ (T ++ v :: W'))) :
    Shared G (U ++ (T ++ W)) (U' ++ (T ++ v :: W')) (T ++ [v]) := by
  obtain ⟨a, b, ha, hb, hab⟩ := hj
  have e : (U ++ T) ++ W = U ++ (T ++ W) := append_assoc ..
  have h1 : Linked G (U ++ (T ++ W)) (W ++ (U ++ T)) := by
    rw [← e] at hl ha hb ⊢
    exact linked_rot hl ha hb hab
  have h2 := h1.trans (Linked.reverse (G := G) (W ++ (U ++ T)))
  obtain ⟨X, y, rfl⟩ := (nil_or_snoc T).resolve_left hT
  have hyv : G.Adj y v := by
    have := hm.2.2
    simp only [append_assoc, cons_append, nil_append] at this
    exact (isChain_cons_cons.mp (isChain_append.mp (isChain_append.mp this).2.1).2.1).1
  have hvT : v ∉ X ++ [y] := by
    have := (nodup_append.mp (nodup_append.mp hm.1).2.1).2.2
    exact fun h => this v h v (by simp) rfl
  have hwm : v ∈ (W ++ U).reverse := by
    have := hl.2.1 v
    simp only [mem_append, mem_reverse] at this hvT ⊢
    tauto
  obtain ⟨Q₁, Q₂, hQ⟩ := append_of_mem hwm
  have e2 : (W ++ (U ++ (X ++ [y]))).reverse = ((X ++ [y]).reverse ++ Q₁) ++ v :: Q₂ := by
    rw [append_assoc, ← hQ]; simp
  rw [e2] at h2
  have h3 := linked_front (G := G) (U := (X ++ [y]).reverse ++ Q₁) (W := v :: Q₂) (u := y) (w := v)
    (by simp) rfl hyv
  exact ⟨_, _, h2.trans h3, Relation.ReflTransGen.refl, ⟨Q₁.reverse, Q₂, by simp⟩,
    ⟨U', W', by simp⟩⟩

/-- **A common block on a path with joined ends grows**, unless it is the whole path. -/
theorem Shared.grow_of_endsJoined {l m T : List V} (hl : IsHamPath G l) (hj : EndsJoined G l)
    (hm : IsHamPath G m) (hT : T ≠ []) (hTl : T <:+: l) (hTm : T <:+: m)
    (hne : T.length < m.length) : SharedPast G l m T := by
  obtain ⟨U, W, rfl⟩ := hTl
  obtain ⟨U', W', rfl⟩ := hTm
  rw [append_assoc] at hl hj ⊢
  rcases W' with _ | ⟨v, W'⟩
  · -- the block ends the second path: read everything backwards
    obtain ⟨Z, v, rfl⟩ := (nil_or_snoc U').resolve_left (by rintro rfl; simp at hne)
    have hl' := hl.reverse
    have hm' := hm.reverse
    have hj' : EndsJoined G (U ++ (T ++ W)).reverse := by
      obtain ⟨a, b, ha, hb, hab⟩ := hj
      exact ⟨b, a, by rwa [head?_reverse], by rwa [getLast?_reverse], hab.symm⟩
    have e1 : (U ++ (T ++ W)).reverse = W.reverse ++ (T.reverse ++ U.reverse) := by simp
    have e2 : (Z ++ [v] ++ T ++ []).reverse = [] ++ (T.reverse ++ v :: Z.reverse) := by simp
    have h := Shared.next_of_endsJoined (T := T.reverse) (e1 ▸ hl') (e1 ▸ hj') (by simpa using hT)
      (e2 ▸ hm')
    rw [← e1, ← e2] at h
    exact ⟨_, by simp, h.of_linked (Linked.reverse _) (Linked.reverse _)⟩
  · rw [append_assoc] at hm ⊢
    exact ⟨_, by simp, Shared.next_of_endsJoined hl hj hT hm⟩

/-- **A common block on one side of a crossing grows.** The first path is `X ++ Y`, and the crossing
is between `X` and `Y`. -/
theorem Shared.grow_of_crossing {X Y m T : List V} {x x' y y' : V}
    (hl : IsHamPath G (X ++ Y)) (hx : X.head? = some x) (hx' : X.getLast? = some x')
    (hy : Y.head? = some y) (hy' : Y.getLast? = some y') (hxy : G.Adj x y) (hyx : G.Adj y' x')
    (hm : IsHamPath G m) (hT : T ≠ []) (h : T <:+: X ∨ T <:+: Y) (hTm : T <:+: m)
    (hne : T.length < m.length) : SharedPast G (X ++ Y) m T := by
  have hk := linked_front (G := G) hx hy hxy
  have hl' := hk.isHamPath hl
  have hj : EndsJoined G (X.reverse ++ Y) :=
    ⟨x', y', by simp [head?_append, hx'], by simp [getLast?_append, hy'], hyx.symm⟩
  rcases h with h | h
  · obtain ⟨T', h1, h2⟩ := Shared.grow_of_endsJoined hl' hj hm.reverse (T := T.reverse)
      (by simpa using hT) ((reverse_infix.mpr h).trans (prefix_append _ _).isInfix)
      (reverse_infix.mpr hTm) (by simpa using hne)
    exact ⟨T', by simpa using h1, h2.of_linked hk (Linked.reverse _)⟩
  · exact (Shared.grow_of_endsJoined hl' hj hm hT (h.trans (suffix_append _ _).isInfix) hTm
      hne).of_linked hk Relation.ReflTransGen.refl

/-- **A block at the start of both paths grows** as soon as one of them has a crossing. A crossing
that cuts the block gives the same backbite on both paths, after which the first one has joined
ends. -/
theorem Shared.grow_of_prefix {T W W' : List V} (hl : IsHamPath G (T ++ W))
    (hc : HasCrossing G (T ++ W)) (hm : IsHamPath G (T ++ W')) (hT : T ≠ []) (hW : W' ≠ []) :
    SharedPast G (T ++ W) (T ++ W') T := by
  have hne : T.length < (T ++ W').length := by
    have := length_pos_iff.mpr hW
    simp; omega
  obtain ⟨X, Y, x, x', y, y', e, hx, hx', hy, hy', hxy, hyx⟩ := hc.exists_blocks
  have hX : X ≠ [] := by rintro rfl; simp at hx
  rcases append_eq_append_iff.mp e with ⟨Z, rfl, rfl⟩ | ⟨Z, rfl, rfl⟩
  · -- the crossing is after the block
    rw [e] at hl ⊢
    exact Shared.grow_of_crossing hl hx hx' hy hy' hxy hyx hm hT
      (Or.inl (prefix_append _ _).isInfix) (prefix_append _ _).isInfix hne
  · rcases eq_or_ne Z [] with rfl | hZ
    · simp only [append_nil, nil_append] at *
      exact Shared.grow_of_crossing hl hx hx' hy hy' hxy hyx hm hT
        (Or.inl (infix_refl _)) (prefix_append _ _).isInfix hne
    · -- the crossing cuts the block
      obtain ⟨z, Z', rfl⟩ := exists_cons_of_ne_nil hZ
      obtain rfl : z = y := by simpa using hy
      have h1 := linked_front (G := G) hx (W := z :: Z' ++ W) rfl hxy
      have h2 := linked_front (G := G) hx (W := z :: Z' ++ W') rfl hxy
      rw [← append_assoc] at h1 h2
      have hj : EndsJoined G (X.reverse ++ (z :: Z' ++ W)) :=
        ⟨x', y', by simp [head?_append, hx'], by rw [getLast?_append, hy']; rfl, hyx.symm⟩
      obtain ⟨T', h3, h4⟩ := Shared.grow_of_endsJoined (T := X.reverse ++ z :: Z')
        (h1.isHamPath hl) hj (h2.isHamPath hm) (by simp) ⟨[], W, by simp⟩ ⟨[], W', by simp⟩
        (by simpa using hne)
      exact ⟨T', by simpa using h3, h4.of_linked h1 h2⟩

/-! ### Extremal pairs -/

/-- The steps of a list, as a graph: `a` and `b` are consecutive in `m`, in one order or the other. -/
def steps (m : List V) : SimpleGraph V :=
  SimpleGraph.fromRel fun a b => [a, b] <:+: m

/-- A counterexample taken as tight as possible: `l` and `m` are Hamiltonian paths not linked, with a
common block `T`; no path linked to `l` has a longer block in common with a path linked to `m`; and
none of those with a common block as long shares more steps (`joints (steps m) l` counts the steps of
`l` that are not steps of `m`). -/
structure Extremal (G : SimpleGraph V) (l m T : List V) : Prop where
  left : IsHamPath G l
  right : IsHamPath G m
  not_linked : ¬Linked G l m
  infix_left : T <:+: l
  infix_right : T <:+: m
  length_le : ∀ T', Shared G l m T' → T'.length ≤ T.length
  joints_le : ∀ l' m' T', Linked G l l' → Linked G m m' → T' <:+: l' → T' <:+: m' →
    T'.length = T.length → joints (steps m) l ≤ joints (steps m') l'

theorem IsHamPath.length_eq {l m : List V} (hl : IsHamPath G l) (hm : IsHamPath G m) :
    l.length = m.length :=
  ((perm_ext_iff_of_nodup hl.1 hm.1).mpr fun v => by simp [hl.2.1 v, hm.2.1 v]).length_eq

/-- Two paths that are not linked give an extremal pair in the same two classes. -/
theorem exists_extremal {l m : List V} (hl : IsHamPath G l) (hm : IsHamPath G m)
    (h : ¬Linked G l m) : ∃ l' m' T, Linked G l l' ∧ Linked G m m' ∧ Extremal G l' m' T := by
  let S : Set (List V × List V × List V) :=
    {p | Linked G l p.1 ∧ Linked G m p.2.1 ∧ p.2.2 <:+: p.1 ∧ p.2.2 <:+: p.2.1}
  let f : List V × List V × List V → ℕ ×ₗ ℕ := fun p =>
    toLex (l.length - p.2.2.length, joints (steps p.2.1) p.1)
  have hS : S.Nonempty := ⟨(l, m, []), .refl, .refl, nil_infix, nil_infix⟩
  have hwf : WellFounded (InvImage (· < ·) f) := InvImage.wf f wellFounded_lt
  obtain ⟨⟨l', m', T⟩, ⟨h1, h2, h3, h4⟩, hmin⟩ := hwf.has_min S hS
  have hl' := h1.isHamPath hl
  have hm' := h2.isHamPath hm
  have hlen := hl'.length_eq hl
  refine ⟨l', m', T, h1, h2, hl', hm', fun h5 => h ((h1.trans h5).trans (h2.symm hm)), h3, h4,
    ?_, ?_⟩
  · rintro T' ⟨l₁, m₁, h5, h6, h7, h8⟩
    by_contra hlt
    have h9 := h7.length_le
    have h10 := ((h1.trans h5).isHamPath hl).length_eq hl
    refine hmin (l₁, m₁, T') ⟨h1.trans h5, h2.trans h6, h7, h8⟩ (Prod.Lex.toLex_lt_toLex.mpr
      (Or.inl ?_))
    change l.length - T'.length < l.length - T.length
    omega
  · intro l₁ m₁ T' h5 h6 h7 h8 h9
    by_contra hlt
    refine hmin (l₁, m₁, T') ⟨h1.trans h5, h2.trans h6, h7, h8⟩ (Prod.Lex.toLex_lt_toLex.mpr
      (Or.inr ⟨?_, not_le.mp hlt⟩))
    change l.length - T'.length = l.length - T.length
    rw [h9]

/-- **All Hamiltonian paths are linked exactly when no pair is extremal.** -/
theorem backbiteLinked_iff : BackbiteLinked G ↔ ∀ l m T, ¬Extremal G l m T := by
  refine ⟨fun h l m T e => e.not_linked (h l m e.left e.right), fun h l m hl hm => ?_⟩
  by_contra hlm
  obtain ⟨l', m', T, -, -, e⟩ := exists_extremal hl hm hlm
  exact h _ _ _ e

namespace Extremal

theorem not_sharedPast {l m T : List V} (e : Extremal G l m T) : ¬SharedPast G l m T := by
  rintro ⟨T', h, h'⟩
  have := e.length_le T' h'
  omega

theorem length_lt {l m T : List V} (e : Extremal G l m T) : T.length < m.length := by
  refine lt_of_le_of_ne e.infix_right.length_le fun h => e.not_linked ?_
  have h1 := e.infix_right.sublist.eq_of_length h
  have h2 := e.infix_left.sublist.eq_of_length (h.trans (e.right.length_eq e.left))
  exact h1 ▸ h2 ▸ Relation.ReflTransGen.refl

theorem ne_nil {l m T : List V} (e : Extremal G l m T) : T ≠ [] := by
  rintro rfl
  obtain ⟨v, hv⟩ := exists_mem_of_length_pos (length_pos_iff.mpr (by
    have := e.length_lt; rintro rfl; simp at this) : 0 < m.length)
  obtain ⟨A, B, hA⟩ := append_of_mem hv
  obtain ⟨A', B', hB⟩ := append_of_mem (e.left.2.1 v)
  have := e.length_le [v] ⟨l, m, .refl, .refl, ⟨A', B', by simp [hB]⟩, ⟨A, B, by simp [hA]⟩⟩
  simp at this

/-- Another path of the first class can take the place of `l`, when it contains the block and shares
at least as many steps with `m`. -/
theorem linked_left {l l' m T : List V} (e : Extremal G l m T) (h : Linked G l l')
    (hT : T <:+: l') (hj : joints (steps m) l' ≤ joints (steps m) l) : Extremal G l' m T where
  left := h.isHamPath e.left
  right := e.right
  not_linked h' := e.not_linked (h.trans h')
  infix_left := hT
  infix_right := e.infix_right
  length_le T' h' := e.length_le T' (h'.of_linked h .refl)
  joints_le l₁ m₁ T' h1 h2 h3 h4 h5 := hj.trans (e.joints_le l₁ m₁ T' (h.trans h1) h2 h3 h4 h5)

/-- **No path that contains the block has joined ends.** -/
theorem not_endsJoined {l l' m T : List V} (e : Extremal G l m T) (h : Linked G l l')
    (hT : T <:+: l') : ¬EndsJoined G l' := fun hj =>
  e.not_sharedPast ((Shared.grow_of_endsJoined (h.isHamPath e.left) hj e.right e.ne_nil hT
    e.infix_right e.length_lt).of_linked h .refl)

/-- **Every crossing cuts the block**: for each path linked to `l` that contains `T`, and each of its
crossings, between `X` and `Y`, the block has vertices on both sides. -/
theorem cut {l m T X Y : List V} {x x' y y' : V} (e : Extremal G l m T) (h : Linked G l (X ++ Y))
    (hT : T <:+: X ++ Y) (hx : X.head? = some x) (hx' : X.getLast? = some x')
    (hy : Y.head? = some y) (hy' : Y.getLast? = some y') (hxy : G.Adj x y) (hyx : G.Adj y' x') :
    ∃ U T₁ T₂ W, X = U ++ T₁ ∧ Y = T₂ ++ W ∧ T = T₁ ++ T₂ ∧ T₁ ≠ [] ∧ T₂ ≠ [] := by
  have key : ¬(T <:+: X ∨ T <:+: Y) := fun h' =>
    e.not_sharedPast ((Shared.grow_of_crossing (h.isHamPath e.left) hx hx' hy hy' hxy hyx e.right
      e.ne_nil h' e.infix_right e.length_lt).of_linked h .refl)
  rcases infix_append_iff.mp hT with h1 | h1 | ⟨T₁, T₂, rfl, ⟨U, rfl⟩, ⟨W, rfl⟩⟩
  · exact absurd (Or.inl h1) key
  · exact absurd (Or.inr h1) key
  · refine ⟨U, T₁, T₂, W, rfl, rfl, rfl, ?_, ?_⟩
    · rintro rfl
      exact key (Or.inr (by simpa using (prefix_append T₂ W).isInfix))
    · rintro rfl
      exact key (Or.inl (by simpa using (suffix_append U T₁).isInfix))

/-- **The two paths do not start with the block** both, once the first one has a crossing. -/
theorem not_prefix {l m T : List V} (e : Extremal G l m T) (hc : HasCrossing G l) :
    ¬(T <+: l ∧ T <+: m) := by
  rintro ⟨⟨W, rfl⟩, ⟨W', rfl⟩⟩
  refine e.not_sharedPast (Shared.grow_of_prefix e.left hc e.right e.ne_nil ?_)
  rintro rfl
  simpa using e.length_lt

end Extremal

end Backbite
