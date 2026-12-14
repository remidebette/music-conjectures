module

public import MusicConjectures.Regions.FoldedGraph
public import TauCeti.Combinatorics.Graph.Serre.OfSimpleGraph
public import TauCeti.Combinatorics.Graph.Serre.Quotient
import all TauCeti.Combinatorics.Graph.Serre.Basic
import all TauCeti.Combinatorics.Graph.Serre.Quotient

/-!
# The folded graph and Tau Ceti's quotient graph `Γ\G`

`MusicConjectures.FoldedGraph` builds the folded graph of a graph `G` under a group `Γ` by hand:
the orbits as vertices (`Orb`), and as edges the edges of `G` whose ends are in two different
orbits (`FEdge`), with the pair of orbits of the ends as ends (`fends`). Its docstring compares
it with Serre's quotient graph `Γ\G` (J.-P. Serre, *Trees*, Springer, 1980, ch. I, §3.1, p. 25).
Here that comparison is proved against Tau Ceti's quotient, `TauCeti.SerreGraph.quotient`, of the
Serre graph `G.toSerreGraph` of `G` (its darts as directed edges).

The two are **not isomorphic** in general, for two reasons, and this file proves that these are
the only differences:

* the quotient keeps one dart per orbit of darts, while the folded graph keeps every edge of `G`:
  two folded edges have darts with the same image (up to reversal) exactly when one is a move of
  the other by `Γ` (`exists_smul_iff`);
* the quotient keeps the darts with both ends in one orbit, as loops, while the folded graph
  drops them: a folded edge never gives a loop (`src_ne_tgt`), and every dart of the quotient that
  is not a loop is the image of a dart of a folded edge (`exists_fEdge`).

On vertices the two agree (`orbEquiv`), and the ends agree: the ends of a folded edge, carried by
`orbEquiv`, are the source and target of the image of either of its darts (`fends_map_orbEquiv`).
So the folded graph is the quotient graph with its loops removed and each of its geometric edges
unfolded into the edges of `G` above it. For spanning trees, which hold no loop and no two parallel
edges, this changes nothing; a transfer of `exists_treeOfReps` from Tau Ceti's Serre lifting
(`TauCeti.SerreGraph.treeOfRepresentatives`) would also need a dictionary between our
`IsSTree fends` and Tau Ceti's `SpanningTree`, not written here.

Tau Ceti's quotient needs an action without inversions (no element sends a dart to its reverse).
For a free action of a group without elements of order 2, such as the translations of a note
lattice (a free abelian group), it holds (`noInversion`).

The action of `Γ` on `G.toSerreGraph` is `serreAction`, built from `ActsByAutomorphisms`.
Tau Ceti statements used (`TauCeti/Combinatorics/Graph/Serre/Quotient.lean`, at the pin of
PaperLib v4.36.0): `quotient`, `quotientMap`, `quotientMap_mapE_eq_iff`,
`quotientMap_mapE_surjective`, `Hom.map_src`, `Hom.map_tgt`, `Hom.map_rev`; and
`SimpleGraph.toSerreGraph` (`Serre/Basic.lean`).
-/

@[expose] public section

namespace MusicConjectures.Periodic

open TauCeti TauCeti.SerreGraph SimpleGraph

universe uV uΓ

variable {V : Type uV} {G : SimpleGraph V} {Γ : Type uΓ} [Group Γ] [MulAction Γ V]

/-! ### `Γ` acting on the Serre graph of `G` -/

/-- A dart of `G` moved by `γ`. -/
def dartSMul (hG : ActsByAutomorphisms G Γ) (γ : Γ) (d : G.Dart) : G.Dart :=
  ⟨(γ • d.fst, γ • d.snd), hG γ _ _ d.adj⟩

variable (hG : ActsByAutomorphisms G Γ)

@[simp] theorem dartSMul_fst (γ : Γ) (d : G.Dart) : (dartSMul hG γ d).fst = γ • d.fst := rfl

@[simp] theorem dartSMul_snd (γ : Γ) (d : G.Dart) : (dartSMul hG γ d).snd = γ • d.snd := rfl

theorem dartSMul_one (d : G.Dart) : dartSMul hG 1 d = d :=
  Dart.ext _ _ (Prod.ext (one_smul Γ _) (one_smul Γ _))

theorem dartSMul_mul (γ δ : Γ) (d : G.Dart) :
    dartSMul hG (γ * δ) d = dartSMul hG γ (dartSMul hG δ d) :=
  Dart.ext _ _ (Prod.ext (mul_smul γ δ _) (mul_smul γ δ _))

theorem dartSMul_symm (γ : Γ) (d : G.Dart) : dartSMul hG γ d.symm = (dartSMul hG γ d).symm :=
  Dart.ext _ _ rfl

theorem dartSMul_edge (γ : Γ) (d : G.Dart) :
    (dartSMul hG γ d).edge = d.edge.map (γ • ·) := by
  change s(γ • d.fst, γ • d.snd) = (s(d.fst, d.snd)).map (γ • ·)
  rw [Sym2.map_mk]

/-- `γ` as an automorphism of the Serre graph of `G`. -/
def autOf (γ : Γ) : G.toSerreGraph.Aut where
  equivV := MulAction.toPerm γ
  equivE :=
    { toFun := dartSMul hG γ
      invFun := dartSMul hG γ⁻¹
      left_inv := fun d => by
        simp only [← dartSMul_mul, inv_mul_cancel, dartSMul_one]
      right_inv := fun d => by
        simp only [← dartSMul_mul, mul_inv_cancel, dartSMul_one] }
  map_src _ := rfl
  map_rev d := dartSMul_symm hG γ d

/-- The action of `Γ` on the Serre graph of `G`, by automorphisms. -/
def serreAction : Γ →* G.toSerreGraph.Aut where
  toFun := autOf hG
  map_one' := Iso.ext (fun v => one_smul Γ v) (fun d => dartSMul_one hG d)
  map_mul' γ δ := Iso.ext (fun v => mul_smul γ δ v) (fun d => dartSMul_mul hG γ δ d)

theorem serreAction_smul_dart (γ : Γ) (d : G.Dart) :
    (serreAction hG γ • (show G.toSerreGraph.E from d)) = dartSMul hG γ d := rfl

/-- **No inversions** for a free action of a group with no element of order 2: a move that
reversed a dart `(x, y)` would swap `x` and `y`, so its square would fix `x`. -/
theorem noInversion [IsCancelSMul Γ V] (h2 : ∀ γ : Γ, γ * γ = 1 → γ = 1) (γ : Γ)
    (e : G.toSerreGraph.E) : serreAction hG γ • e ≠ G.toSerreGraph.rev e := by
  intro h
  have h' : dartSMul hG γ e = e.symm := h
  have h1 : γ • e.fst = e.snd := congrArg (fun d : G.Dart => d.fst) h'
  have h2' : γ • e.snd = e.fst := congrArg (fun d : G.Dart => d.snd) h'
  have hγ : γ * γ = 1 :=
    IsCancelSMul.eq_one_of_smul (x := e.fst) (by rw [mul_smul, h1, h2'])
  rw [h2 γ hγ, one_smul] at h1
  exact e.adj.ne h1

end MusicConjectures.Periodic

end

/-! ### The bridge

Not exposed: these definitions unfold Tau Ceti's `quotient`, which is not exposed, so their bodies
stay private to this file (`import all`). -/

public section

namespace MusicConjectures.Periodic

open TauCeti TauCeti.SerreGraph SimpleGraph

universe uV uΓ

variable {V : Type uV} {G : SimpleGraph V} {Γ : Type uΓ} [Group Γ] [MulAction Γ V]
variable (hG : ActsByAutomorphisms G Γ)

variable (hinv : ∀ (γ : Γ) (e : G.toSerreGraph.E), serreAction hG γ • e ≠ G.toSerreGraph.rev e)

/-- The quotient graph `Γ\G`, Tau Ceti's. -/
abbrev serreQuotient : SerreGraph := G.toSerreGraph.quotient (serreAction hG) hinv

/-- The projection of the darts of `G` onto the darts of the quotient. -/
abbrev qE (d : G.Dart) : (serreQuotient hG hinv).E :=
  (G.toSerreGraph.quotientMap (serreAction hG) hinv).mapE d

/-- **The vertices agree**: the orbits of `Γ` are the vertices of the quotient graph. -/
def orbEquiv : Orb V Γ ≃ (serreQuotient hG hinv).V :=
  Quotient.congr (Equiv.refl V) fun _ _ => Iff.rfl

theorem orbEquiv_orb (x : V) :
    orbEquiv hG hinv (orb Γ x) = (G.toSerreGraph.quotientMap (serreAction hG) hinv).mapV x := by
  rfl

theorem src_qE (d : G.Dart) :
    (serreQuotient hG hinv).src (qE hG hinv d) = orbEquiv hG hinv (orb Γ d.fst) := by
  rw [Hom.map_src]
  rfl

theorem tgt_qE (d : G.Dart) :
    (serreQuotient hG hinv).tgt (qE hG hinv d) = orbEquiv hG hinv (orb Γ d.snd) := by
  rw [Hom.map_tgt]
  rfl

theorem rev_qE (d : G.Dart) :
    (serreQuotient hG hinv).rev (qE hG hinv d) = qE hG hinv d.symm :=
  ((G.toSerreGraph.quotientMap (serreAction hG) hinv).map_rev d).symm

/-- Two darts have the same image in the quotient exactly when one is a move of the other. -/
theorem qE_eq_iff {d e : G.Dart} : qE hG hinv d = qE hG hinv e ↔ ∃ γ : Γ, dartSMul hG γ d = e :=
  quotientMap_mapE_eq_iff

/-- Every folded edge is the edge of a dart of `G`. -/
theorem FEdge.exists_dart (f : FEdge G Γ) : ∃ d : G.Dart, d.edge = f.1 := by
  obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep f.1
  have hadj : G.Adj x y := by
    have := f.2.1
    rw [← hxy] at this
    exact this
  exact ⟨⟨(x, y), hadj⟩, hxy⟩

/-- **The ends agree**: the ends of a folded edge, as vertices of the quotient, are the source
and the target of the image of a dart of it. -/
theorem fends_map_orbEquiv (f : FEdge G Γ) {d : G.Dart} (hd : d.edge = f.1) :
    (fends f).map (orbEquiv hG hinv) =
      s((serreQuotient hG hinv).src (qE hG hinv d),
        (serreQuotient hG hinv).tgt (qE hG hinv d)) := by
  rw [src_qE, tgt_qE, fends, ← hd, Dart.edge, Sym2.map_mk, Sym2.map_mk]

/-- **A folded edge never gives a loop** of the quotient. -/
theorem src_ne_tgt (f : FEdge G Γ) {d : G.Dart} (hd : d.edge = f.1) :
    (serreQuotient hG hinv).src (qE hG hinv d) ≠ (serreQuotient hG hinv).tgt (qE hG hinv d) := by
  rw [src_qE, tgt_qE]
  intro h
  apply f.2.2
  rw [← hd, Dart.edge, Sym2.map_mk, Sym2.mk_isDiag_iff]
  exact (orbEquiv hG hinv).injective h

/-- **Every dart of the quotient that is not a loop comes from a folded edge.** -/
theorem exists_fEdge (y : (serreQuotient hG hinv).E)
    (hy : (serreQuotient hG hinv).src y ≠ (serreQuotient hG hinv).tgt y) :
    ∃ (f : FEdge G Γ) (d : G.Dart), d.edge = f.1 ∧ qE hG hinv d = y := by
  obtain ⟨d, rfl⟩ := quotientMap_mapE_surjective G.toSerreGraph (serreAction hG) hinv y
  refine ⟨⟨d.edge, d.edge_mem, fun h => hy ?_⟩, d, rfl, rfl⟩
  rw [Dart.edge, Sym2.map_mk, Sym2.mk_isDiag_iff] at h
  change (serreQuotient hG hinv).src (qE hG hinv d) = (serreQuotient hG hinv).tgt (qE hG hinv d)
  rw [src_qE, tgt_qE, h]

/-- **Folded edges over one geometric edge of the quotient are moves of each other**: two folded
edges have darts with the same image in the quotient, up to reversal, exactly when one is a move
of the other by `Γ`. -/
theorem exists_smul_iff (f g : FEdge G Γ) {d e : G.Dart} (hd : d.edge = f.1) (he : e.edge = g.1) :
    (∃ γ : Γ, g.1 = f.1.map (γ • ·)) ↔
      qE hG hinv e = qE hG hinv d ∨ qE hG hinv e = (serreQuotient hG hinv).rev (qE hG hinv d) := by
  rw [rev_qE, eq_comm (a := qE hG hinv e), eq_comm (a := qE hG hinv e), qE_eq_iff, qE_eq_iff]
  constructor
  · rintro ⟨γ, hγ⟩
    rw [← hd, ← he, ← dartSMul_edge hG γ d, dart_edge_eq_iff] at hγ
    rcases hγ with h | h
    · exact Or.inl ⟨γ, h.symm⟩
    · exact Or.inr ⟨γ, by rw [dartSMul_symm, h]⟩
  · rintro (⟨γ, hγ⟩ | ⟨γ, hγ⟩)
    · exact ⟨γ, by rw [← hd, ← he, ← dartSMul_edge hG γ d, hγ]⟩
    · refine ⟨γ, ?_⟩
      rw [← hd, ← he, ← dartSMul_edge hG γ d, ← hγ, dartSMul_symm, Dart.edge_symm]

end MusicConjectures.Periodic

end
