module

public import MusicConjectures.Regions.FoldedGraph

/-!
# The converse of `allLinked_of_treeLike` fails for domains

`allLinked_of_treeLike` (`MusicConjectures.FoldedGraph`): when `Γ` acts on `G` by automorphisms,
freely, with finitely many orbits, and the folded graph is tree-like, any two connected
fundamental domains are linked by steps. For the spanning trees of the folded graph and their
leaf exchanges the tree-like condition is also necessary (`treeLike_iff_linked`,
`MusicConjectures.TreeLikeNecessity`). For the domains it is not: `allLinked_not_treeLike`.

The example (ours): the **ladder** on four rows `0, 1, 2, 3` over `ℤ`, where `(t, i)` touches
`(t, i + 1)` and `(t + 1, i + 1)`, with `ℤ` moving it along. The folded graph is the path of the
four rows with every edge doubled: rows `1` and `2` are cut vertices and the block `{1, 2}` holds
both, so it is not tree-like (`not_treeLike_ladder`). Yet all its connected domains are linked
(`allLinked_ladder`). A domain holds one vertex `(h i, i)` in each row, and it is connected
exactly when each `h (i + 1) - h i` is `0` or `1` (`exists_dom`, `isConnectedDomain_dom`): eight
domains up to the action. A swap can then move a cut row: from heights `(a, a, b, c)` the row 1
can go to `b` when row 0 stays in reach, which a spanning tree cannot do (a cut vertex is never
a leaf). Six swaps and a move bring any domain to the flat one.

Found and checked by `scripts/domain_converse.py --example path-equal` (8 domains, one group);
with the voltages `0, 1`, `0, 2`, `0, 4` on the three doubled edges instead, the same path gives
two groups (`--example path-generic`), as the free group example of `scripts/leaf_exchange.py`.
So whether the domains are all linked depends on more than the folded graph.
-/

@[expose] public section

namespace MusicConjectures.DomainConverse

open MusicConjectures.Periodic MusicConjectures.LeafExchange

/-- A vertex of the ladder: a level over `ℤ` and one of four rows. -/
structure Ladder where
  pos : ℤ
  row : Fin 4
  deriving DecidableEq

/-- `ℤ` moves the ladder along. -/
instance : AddAction ℤ Ladder where
  vadd t x := ⟨t + x.pos, x.row⟩
  zero_vadd x := by cases x; simp [HVAdd.hVAdd]
  add_vadd a b x := by cases x; simp [HVAdd.hVAdd, add_assoc]

theorem ladder_smul (γ : Multiplicative ℤ) (x : Ladder) :
    γ • x = ⟨Multiplicative.toAdd γ + x.pos, x.row⟩ :=
  rfl

/-- The edges of the ladder, one way round: from a row to the next, at the same level or one
up. -/
def ladderRel (x y : Ladder) : Prop :=
  x.row.val + 1 = y.row.val ∧ (y.pos = x.pos ∨ y.pos = x.pos + 1)

/-- The ladder. -/
def ladder : SimpleGraph Ladder :=
  SimpleGraph.fromRel ladderRel

theorem ladder_adj {x y : Ladder} (hr : x.row.val + 1 = y.row.val)
    (hp : y.pos = x.pos ∨ y.pos = x.pos + 1) : ladder.Adj x y := by
  simp only [ladder, SimpleGraph.fromRel_adj]
  refine ⟨fun e => ?_, Or.inl ⟨hr, hp⟩⟩
  rw [e] at hr
  omega

/-- The rows of two neighbours differ by one, and so do their levels at most. -/
theorem ladder_adj_iff {x y : Ladder} :
    ladder.Adj x y ↔ ladderRel x y ∨ ladderRel y x := by
  simp only [ladder, SimpleGraph.fromRel_adj, and_iff_right_iff_imp]
  rintro (⟨h, -⟩ | ⟨h, -⟩) e <;> rw [e] at h <;> omega

theorem actsByAutomorphisms_ladder : ActsByAutomorphisms ladder (Multiplicative ℤ) := by
  intro γ x y h
  rw [ladder_adj_iff] at h ⊢
  simp only [ladderRel, ladder_smul] at h ⊢
  omega

theorem ladder_free (γ : Multiplicative ℤ) (x : Ladder) (h : γ • x = x) : γ = 1 := by
  have hp : Multiplicative.toAdd γ + x.pos = x.pos := congrArg Ladder.pos h
  have h0 : Multiplicative.toAdd γ = 0 := by omega
  simpa using h0

theorem ladder_connected : ladder.Connected := by
  have up : ∀ (t : ℤ) (i : Fin 4), ladder.Reachable ⟨t, i⟩ ⟨t + 1, i⟩ := by
    intro t i
    fin_cases i
    · exact (ladder_adj (x := ⟨t, 0⟩) (y := ⟨t + 1, 1⟩) rfl (Or.inr rfl)).reachable.trans
        (ladder_adj (x := ⟨t + 1, 0⟩) (y := ⟨t + 1, 1⟩) rfl (Or.inl rfl)).symm.reachable
    · exact (ladder_adj (x := ⟨t, 1⟩) (y := ⟨t + 1, 2⟩) rfl (Or.inr rfl)).reachable.trans
        (ladder_adj (x := ⟨t + 1, 1⟩) (y := ⟨t + 1, 2⟩) rfl (Or.inl rfl)).symm.reachable
    · exact (ladder_adj (x := ⟨t, 2⟩) (y := ⟨t + 1, 3⟩) rfl (Or.inr rfl)).reachable.trans
        (ladder_adj (x := ⟨t + 1, 2⟩) (y := ⟨t + 1, 3⟩) rfl (Or.inl rfl)).symm.reachable
    · exact (ladder_adj (x := ⟨t, 2⟩) (y := ⟨t, 3⟩) rfl (Or.inl rfl)).symm.reachable.trans
        (ladder_adj (x := ⟨t, 2⟩) (y := ⟨t + 1, 3⟩) rfl (Or.inr rfl)).reachable
  have row0 : ∀ i : Fin 4, ladder.Reachable ⟨0, 0⟩ ⟨0, i⟩ := by
    have a01 := (ladder_adj (x := ⟨0, 0⟩) (y := ⟨0, 1⟩) rfl (Or.inl rfl)).reachable
    have a12 := (ladder_adj (x := ⟨0, 1⟩) (y := ⟨0, 2⟩) rfl (Or.inl rfl)).reachable
    have a23 := (ladder_adj (x := ⟨0, 2⟩) (y := ⟨0, 3⟩) rfl (Or.inl rfl)).reachable
    intro i
    fin_cases i
    exacts [.rfl, a01, a01.trans a12, a01.trans (a12.trans a23)]
  have hall : ∀ x : Ladder, ladder.Reachable ⟨0, 0⟩ x := by
    rintro ⟨t, i⟩
    refine (row0 i).trans ?_
    induction t using Int.induction_on with
    | zero => rfl
    | succ t ih => exact ih.trans (up t i)
    | pred t ih =>
      refine ih.trans ?_
      have := up (-(t : ℤ) - 1) i
      simpa using this.symm
  rw [SimpleGraph.connected_iff]
  exact ⟨fun x y => (hall x).symm.trans (hall y), ⟨⟨0, 0⟩⟩⟩

/-! ## The orbits: one per row -/

/-- The orbit of the row `i`. -/
def o (i : Fin 4) : Orb Ladder (Multiplicative ℤ) :=
  orb (Multiplicative ℤ) (⟨0, i⟩ : Ladder)

theorem orb_eq (x : Ladder) : orb (Multiplicative ℤ) x = o x.row := by
  rw [o, orb_eq_iff']
  refine ⟨Multiplicative.ofAdd x.pos, ?_⟩
  rw [ladder_smul]
  cases x
  simp

theorem o_injective : Function.Injective o := by
  intro i j h
  obtain ⟨γ, hγ⟩ := orb_eq_iff'.mp h
  exact (congrArg Ladder.row hγ).symm

theorem ladder_finite_orbits : Finite (Orb Ladder (Multiplicative ℤ)) := by
  refine Finite.of_surjective o fun q => ?_
  induction q using Quotient.inductionOn with
  | h x => exact ⟨x.row, (orb_eq x).symm⟩

/-! ## The domains -/

/-- The domain with the height `h i` in the row `i`. -/
def dom (h : Fin 4 → ℤ) : Set Ladder :=
  Set.range fun i => (⟨h i, i⟩ : Ladder)

/-- From each row to the next, the height stays or goes one up. -/
def OK (h : Fin 4 → ℤ) : Prop :=
  (h 1 = h 0 ∨ h 1 = h 0 + 1) ∧ (h 2 = h 1 ∨ h 2 = h 1 + 1) ∧ (h 3 = h 2 ∨ h 3 = h 2 + 1)

theorem isFundamentalDomain_dom (h : Fin 4 → ℤ) :
    Periodic.IsFundamentalDomain (Multiplicative ℤ) (dom h) := by
  rintro ⟨p, k⟩
  refine ⟨⟨h k, k⟩, ⟨⟨k, rfl⟩, Multiplicative.ofAdd (p - h k), by simp [ladder_smul]⟩, ?_⟩
  rintro d ⟨⟨j, rfl⟩, γ, hγ⟩
  have : j = k := congrArg Ladder.row hγ
  subst this
  rfl

theorem isConnectedDomain_dom {h : Fin 4 → ℤ} (hok : OK h) :
    Periodic.IsConnectedDomain ladder (Multiplicative ℤ) (dom h) := by
  refine ⟨isFundamentalDomain_dom h, ?_⟩
  let v : Fin 4 → dom h := fun i => ⟨⟨h i, i⟩, i, rfl⟩
  have adj : ∀ i j : Fin 4, i.val + 1 = j.val → (h j = h i ∨ h j = h i + 1) →
      (ladder.induce (dom h)).Reachable (v i) (v j) := fun i j hr hp =>
    (SimpleGraph.induce_adj.mpr (ladder_adj hr hp)).reachable
  obtain ⟨h1, h2, h3⟩ := hok
  have r : ∀ i, (ladder.induce (dom h)).Reachable (v 0) (v i) := by
    have a01 := adj 0 1 rfl h1
    have a12 := adj 1 2 rfl h2
    have a23 := adj 2 3 rfl h3
    intro i
    fin_cases i
    exacts [.rfl, a01, a01.trans a12, a01.trans (a12.trans a23)]
  have hall : ∀ x : dom h, (ladder.induce (dom h)).Reachable (v 0) x := by
    rintro ⟨_, i, rfl⟩
    exact r i
  rw [SimpleGraph.connected_iff]
  exact ⟨fun x y => (hall x).symm.trans (hall y), ⟨v 0⟩⟩

/-- A fundamental domain holds exactly one vertex in each row. -/
theorem exists_row {D : Set Ladder} (hD : Periodic.IsFundamentalDomain (Multiplicative ℤ) D)
    (k : Fin 4) :
    ∃ d ∈ D, d.row = k := by
  obtain ⟨d, ⟨hd, γ, hγ⟩, -⟩ := hD ⟨0, k⟩
  exact ⟨d, hd, by simpa [ladder_smul] using congrArg Ladder.row hγ⟩

theorem eq_of_row {D : Set Ladder} (hD : Periodic.IsFundamentalDomain (Multiplicative ℤ) D)
    {d e : Ladder} (hd : d ∈ D) (he : e ∈ D) (hk : d.row = e.row) : d = e :=
  hD.eq_of_smul hd he (Multiplicative.ofAdd (e.pos - d.pos)) (by
    obtain ⟨p, k⟩ := d
    obtain ⟨q, l⟩ := e
    simp_all [ladder_smul])

/-- Every connected domain is one of the `dom h` with `OK h`. -/
theorem exists_dom {D : Set Ladder} (hD : Periodic.IsConnectedDomain ladder (Multiplicative ℤ) D) :
    ∃ h, D = dom h ∧ OK h := by
  choose r hrD hrk using exists_row hD.1
  have hv : ∀ k, r k = ⟨(r k).pos, k⟩ := fun k => by
    have := hrk k
    cases h : r k with
    | mk p j => rw [h] at this; simp only at this; rw [this]
  refine ⟨fun k => (r k).pos, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      refine ⟨x.row, ?_⟩
      show (⟨(r x.row).pos, x.row⟩ : Ladder) = x
      rw [← hv x.row]
      exact eq_of_row hD.1 (hrD x.row) hx (hrk x.row)
    · rintro ⟨k, rfl⟩
      show (⟨(r k).pos, k⟩ : Ladder) ∈ D
      rw [← hv k]
      exact hrD k
  · -- a walk in `D` from row 0 to row 3 crosses from rows `≤ i` to rows `> i`
    have cross : ∀ i : Fin 4, i.val < 3 → ∃ j : Fin 4, i.val + 1 = j.val ∧
        ((r j).pos = (r i).pos ∨ (r j).pos = (r i).pos + 1) := by
      intro i hi
      have hc := hD.2.preconnected ⟨r 0, hrD 0⟩ ⟨r 3, hrD 3⟩
      obtain ⟨p⟩ := hc
      obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {x | x.1.row.val ≤ i.val}
        (by simp [hrk]) (by simp [hrk]; omega)
      have hadj := SimpleGraph.induce_adj.mp d.adj
      simp only [Set.mem_ofPred_eq, not_le] at hd1 hd2
      rw [ladder_adj_iff] at hadj
      rcases hadj with ⟨hr, hp⟩ | ⟨hr, -⟩
      · have e1 : d.fst.1 = r i :=
          eq_of_row hD.1 d.fst.2 (hrD i) (by rw [hrk]; ext; omega)
        have e2 : d.snd.1 = r ⟨i.val + 1, by omega⟩ :=
          eq_of_row hD.1 d.snd.2 (hrD _) (by rw [hrk]; ext; simp; omega)
        exact ⟨⟨i.val + 1, by omega⟩, rfl, by rw [← e1, ← e2]; exact hp⟩
      · omega
    obtain ⟨j0, hj0, h0⟩ := cross 0 (by decide)
    obtain ⟨j1, hj1, h1⟩ := cross 1 (by decide)
    obtain ⟨j2, hj2, h2⟩ := cross 2 (by decide)
    have e0 : j0 = 1 := Fin.ext (by simpa using hj0.symm)
    have e1 : j1 = 2 := Fin.ext (by simpa using hj1.symm)
    have e2 : j2 = 3 := Fin.ext (by simpa using hj2.symm)
    subst e0 e1 e2
    exact ⟨h0, h1, h2⟩

/-! ## All domains are linked -/

/-- The connected domains, as the vertices of the graph of steps. -/
abbrev CD := {D : Set Ladder // Periodic.IsConnectedDomain ladder (Multiplicative ℤ) D}

/-- One step between connected domains. -/
def R (A B : CD) : Prop := Step (Multiplicative ℤ) A.1 B.1

theorem R_symm {A B : CD} (h : R A B) : R B A := Step.symm A.2.1 B.2.1 h

theorem rtg_symm {A B : CD} (h : Relation.ReflTransGen R A B) : Relation.ReflTransGen R B A := by
  induction h with
  | refl => rfl
  | tail _ hab ih => exact .head (R_symm hab) ih

/-- The connected domain of the heights `h`. -/
def cd (h : Fin 4 → ℤ) (hok : OK h) : CD := ⟨dom h, isConnectedDomain_dom hok⟩

/-- Changing the height of one row is a swap. -/
theorem R_swap {g g' : Fin 4 → ℤ} (k : Fin 4) (hg : OK g) (hg' : OK g')
    (heq : ∀ j, j ≠ k → g' j = g j) : R (cd g hg) (cd g' hg') := by
  refine Or.inr ⟨⟨g k, k⟩, ⟨k, rfl⟩, ⟨g' k, k⟩, ?_⟩
  ext ⟨p, j⟩
  simp only [cd, dom, Set.mem_range, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
    Ladder.mk.injEq]
  by_cases hj : j = k
  · subst hj
    constructor
    · rintro ⟨i, hi, rfl⟩; exact Or.inl ⟨hi.symm, rfl⟩
    · rintro (⟨rfl, -⟩ | ⟨⟨i, hi, rfl⟩, hne⟩)
      · exact ⟨j, rfl, rfl⟩
      · exact absurd ⟨hi.symm, rfl⟩ hne
  · constructor
    · rintro ⟨i, hi, rfl⟩
      exact Or.inr ⟨⟨i, by rw [← heq i hj, hi], rfl⟩, fun h => hj h.2⟩
    · rintro (⟨-, h⟩ | ⟨⟨i, hi, rfl⟩, -⟩)
      · exact absurd h hj
      · exact ⟨i, by rw [heq i hj, hi], rfl⟩

/-- Moving the domain by `t` raises every height by `t`. -/
theorem R_move {g : Fin 4 → ℤ} (t : ℤ) (hg : OK g) (hg' : OK fun i => t + g i) :
    R (cd g hg) (cd (fun i => t + g i) hg') := by
  refine Or.inl ⟨Multiplicative.ofAdd t, ?_⟩
  ext x
  simp only [cd, dom, Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨⟨g i, i⟩, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩

/-- Six swaps and a move take any connected domain to the flat one. -/
theorem to_flat {h : Fin 4 → ℤ} (hok : OK h) :
    Relation.ReflTransGen R (cd h hok) (cd 0 (by simp [OK])) := by
  obtain ⟨h1, h2, h3⟩ := hok
  have ok : ∀ a b c d : ℤ, (b = a ∨ b = a + 1) → (c = b ∨ c = b + 1) → (d = c ∨ d = c + 1) →
      OK ![a, b, c, d] := fun a b c d h1 h2 h3 => ⟨h1, h2, h3⟩
  have eh : h = ![h 0, h 1, h 2, h 3] := by ext i; fin_cases i <;> rfl
  have s : ∀ (g g' : Fin 4 → ℤ) (hg : OK g) (hg' : OK g') (k : Fin 4),
      (∀ j, j ≠ k → g' j = g j) → Relation.ReflTransGen R (cd g' hg') (cd 0 (by simp [OK])) →
      Relation.ReflTransGen R (cd g hg) (cd 0 (by simp [OK])) :=
    fun g g' hg hg' k heq hrest => Relation.ReflTransGen.head (R_swap k hg hg' heq) hrest
  have hok : OK ![h 0, h 1, h 2, h 3] := ⟨h1, h2, h3⟩
  have fin : Relation.ReflTransGen R (cd ![h 3, h 3, h 3, h 3] (ok _ _ _ _ (Or.inl rfl)
      (Or.inl rfl) (Or.inl rfl))) (cd 0 (by simp [OK])) := by
    have hm := R_move (g := ![h 3, h 3, h 3, h 3]) (-h 3)
      (ok _ _ _ _ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)) (by simp [OK])
    have e : cd (fun i => -h 3 + ![h 3, h 3, h 3, h 3] i) (by simp [OK]) = cd 0 (by simp [OK]) :=
      Subtype.ext (congrArg dom (by ext i; fin_cases i <;> simp))
    rw [e] at hm
    exact Relation.ReflTransGen.single hm
  have key : Relation.ReflTransGen R (cd ![h 0, h 1, h 2, h 3] hok) (cd 0 (by simp [OK])) := by
    refine s _ ![h 1, h 1, h 2, h 3] _ (ok _ _ _ _ (Or.inl rfl) h2 h3) 0
      (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) ?_
    refine s _ ![h 1, h 2, h 2, h 3] _ (ok _ _ _ _ (by omega) (Or.inl rfl) h3) 1
      (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) ?_
    refine s _ ![h 2, h 2, h 2, h 3] _ (ok _ _ _ _ (Or.inl rfl) (Or.inl rfl) h3) 0
      (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) ?_
    refine s _ ![h 2, h 2, h 3, h 3] _ (ok _ _ _ _ (Or.inl rfl) h3 (Or.inl rfl)) 2
      (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) ?_
    refine s _ ![h 2, h 3, h 3, h 3] _ (ok _ _ _ _ h3 (Or.inl rfl) (Or.inl rfl)) 1
      (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) ?_
    refine s _ ![h 3, h 3, h 3, h 3] _ (ok _ _ _ _ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)) 0
      (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) fin
  have : cd h ⟨h1, h2, h3⟩ = cd ![h 0, h 1, h 2, h 3] hok := by
    simp only [cd, Subtype.mk.injEq]
    exact congrArg dom eh
  rw [this]
  exact key

/-- **All connected domains of the ladder are linked by steps.** -/
theorem allLinked_ladder : AllLinked ladder (Multiplicative ℤ) := by
  intro D E
  obtain ⟨g, hgD, hg⟩ := exists_dom D.2
  obtain ⟨g', hgE, hg'⟩ := exists_dom E.2
  have eD : D = cd g hg := Subtype.ext hgD
  have eE : E = cd g' hg' := Subtype.ext hgE
  rw [eD, eE]
  exact (to_flat hg).trans (rtg_symm (to_flat hg'))

/-! ## The folded graph is not tree-like -/

/-- A folded edge joins the orbits of two neighbouring rows. -/
theorem fends_rows (f : FEdge ladder (Multiplicative ℤ)) :
    ∃ i j : Fin 4, i.val + 1 = j.val ∧ (fends f = s(o i, o j)) := by
  obtain ⟨z, hz, -⟩ := f
  induction z using Sym2.ind with
  | h x y =>
    rw [SimpleGraph.mem_edgeSet, ladder_adj_iff] at hz
    simp only [fends, Sym2.map_mk, orb_eq]
    rcases hz with ⟨hr, -⟩ | ⟨hr, -⟩
    · exact ⟨x.row, y.row, hr, rfl⟩
    · exact ⟨y.row, x.row, hr, Sym2.eq_swap⟩

/-- The folded edge of the ladder edge from `x` to `y`. -/
def fe (x y : Ladder) (h : ladder.Adj x y) : FEdge ladder (Multiplicative ℤ) :=
  ⟨s(x, y), h, by
    rw [Sym2.map_mk, Sym2.mk_isDiag_iff, orb_eq, orb_eq]
    intro e
    have := o_injective e
    rw [ladder_adj_iff] at h
    rcases h with ⟨hr, -⟩ | ⟨hr, -⟩ <;> rw [this] at hr <;> omega⟩

theorem fends_fe (x y : Ladder) (h : ladder.Adj x y) : fends (fe x y h) = s(o x.row, o y.row) := by
  simp [fends, fe, orb_eq]

/-- **The folded graph of the ladder is not tree-like**: the row `1` is a cut vertex, two edges
join it to the piece of the rows `2` and `3`, and that piece with it has the cut vertex `2`. -/
theorem not_treeLike_ladder :
    ¬ TreeLike (fends : FEdge ladder (Multiplicative ℤ) → Sym2 (Orb Ladder (Multiplicative ℤ))) :=
    by
  intro htl
  have ne : ∀ i j : Fin 4, i ≠ j → o i ≠ o j := fun i j h e => h (o_injective e)
  have rows : ∀ (f : FEdge ladder (Multiplicative ℤ)) a b, fends f = s(a, b) →
      ∃ i j : Fin 4, a = o i ∧ b = o j ∧
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
    intro f a b hf
    obtain ⟨i, j, hij, he⟩ := fends_rows f
    rw [he, Sym2.eq_iff] at hf
    rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨i, j, rfl, rfl, Or.inl hij⟩
    · exact ⟨j, i, rfl, rfl, Or.inr hij⟩
  let K : Set (Orb Ladder (Multiplicative ℤ)) := {o 2, o 3}
  have hcK : o 1 ∉ K := by
    simp only [K, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨ne 1 2 (by decide), ne 1 3 (by decide)⟩
  have hout : (insert (o 1) K)ᶜ.Nonempty := ⟨o 0, by
    simp only [K, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨ne 0 1 (by decide), ne 0 2 (by decide), ne 0 3 (by decide)⟩⟩
  have hclosed : Closed (fends : FEdge ladder (Multiplicative ℤ) → _) {o 1} K := by
    intro f a b hf ha
    obtain ⟨i, j, rfl, rfl, hij⟩ := rows f a b hf
    simp only [K, Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
    rcases ha with ha | ha <;> have := o_injective ha <;> subst this <;> fin_cases j <;>
      simp_all
  have hpiece : ∀ X ⊆ K, X.Nonempty → (K \ X).Nonempty →
      ¬ Closed (fends : FEdge ladder (Multiplicative ℤ) → _) {o 1} X := by
    intro X hX ⟨a, ha⟩ ⟨b, hbK, hbX⟩ hc
    have e23 := fends_fe ⟨0, 2⟩ ⟨0, 3⟩ (ladder_adj rfl (Or.inl rfl))
    have haK := hX ha
    simp only [K, Set.mem_insert_iff, Set.mem_singleton_iff] at haK hbK
    have hb1 : b ≠ o 1 := by
      rintro rfl
      rcases hbK with h | h <;> exact ne _ _ (by decide) (h.symm.trans rfl) |>.elim
    rcases haK with rfl | rfl <;> rcases hbK with rfl | rfl
    · exact hbX ha
    · rcases hc _ _ _ e23 ha with h | h
      · exact hbX h
      · exact hb1 h
    · rcases hc _ _ _ (e23.trans Sym2.eq_swap) ha with h | h
      · exact hbX h
      · exact hb1 h
    · exact hbX ha
  rcases htl (o 1) K hcK ⟨o 2, by simp [K]⟩ hout hclosed hpiece with ⟨f, hf⟩ | htc
  · -- two different edges join the row `1` to the piece
    let e1 := fe ⟨0, 1⟩ ⟨0, 2⟩ (ladder_adj rfl (Or.inl rfl))
    let e2 := fe ⟨0, 1⟩ ⟨1, 2⟩ (ladder_adj rfl (Or.inr rfl))
    have m : ∀ e : FEdge ladder (Multiplicative ℤ), fends e = s(o 1, o 2) →
        (o 1 ∈ fends e ∧ ∃ k ∈ K, k ∈ fends e) := fun e he => by
      rw [he]; exact ⟨Sym2.mem_mk_left _ _, o 2, by simp [K], Sym2.mem_mk_right _ _⟩
    have h1 := (hf e1).mp (m e1 (fends_fe _ _ _))
    have h2 := (hf e2).mp (m e2 (fends_fe _ _ _))
    have : e1.1 = e2.1 := congrArg Subtype.val (h1.trans h2.symm)
    simp [e1, e2, fe] at this
  · -- removing the row `2` cuts the row `1` from the row `3`
    have := htc.2 (o 2) (by simp [K]) {o 1} (by simp) (by
      simp only [Set.disjoint_singleton]; exact ne 1 2 (by decide)) (by simp)
      ⟨o 3, by
        simp only [K, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
        exact ⟨by simp, fun h => by rcases h with h | h <;> exact ne _ _ (by decide) h⟩⟩
    apply this
    intro f a b hf ha
    obtain ⟨i, j, rfl, rfl, hij⟩ := rows f a b hf
    simp only [Set.mem_singleton_iff] at ha
    have := o_injective ha
    subst this
    simp only [K, Set.mem_union, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_insert_iff,
      not_or]
    fin_cases j <;> simp_all

/-- **The converse of `allLinked_of_treeLike` is false.** The ladder: `ℤ` acts by automorphisms,
freely, with four orbits, on a connected graph; the folded graph is not tree-like, and yet any
two connected fundamental domains are linked by steps. -/
theorem allLinked_not_treeLike :
    ActsByAutomorphisms ladder (Multiplicative ℤ) ∧
    (∀ (γ : Multiplicative ℤ) (x : Ladder), γ • x = x → γ = 1) ∧
    Finite (Orb Ladder (Multiplicative ℤ)) ∧ ladder.Connected ∧
    ¬ TreeLike (fends : FEdge ladder (Multiplicative ℤ) → Sym2 (Orb Ladder (Multiplicative ℤ))) ∧
    AllLinked ladder (Multiplicative ℤ) :=
  ⟨actsByAutomorphisms_ladder, ladder_free, ladder_finite_orbits, ladder_connected,
    not_treeLike_ladder, allLinked_ladder⟩

end MusicConjectures.DomainConverse
