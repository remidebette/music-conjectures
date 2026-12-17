module

public import MusicConjectures.Paths.FairDihedral
public import MusicConjectures.Paths.FairMoves

/-!
# The graphs of moves are dihedral Cayley graphs

`fair_moves` (`FairMoves.lean`) again, now as a corollary of `fair_dihedral`: the graph joining
the major triad on `a` to the minor triads on `a + x`, `x ∈ S`, is the Cayley graph of
`DihedralGroup n` for the reflections `sr (−x)`, by `(a, major) ↦ r a`, `(b, minor) ↦ sr (−b)`
(`movesIso`); it is connected exactly when those reflections generate the group, which follows
from the differences of `S` generating the note clock (`closure_moves`).

Ours (no source): the statements in Lean and the proofs.
-/

@[expose] public section

namespace FairDihedral

open DihedralGroup Finset

variable {n : ℕ} [NeZero n]

/-- Major triad on `a` to the rotation `r a`, minor triad on `b` to the reflection `sr (−b)`:
`FairClock.triadEquiv` after negating the root. -/
def triadEquiv : ZMod n × Bool ≃ DihedralGroup n :=
  (Equiv.prodCongr (Equiv.neg (ZMod n)) (Equiv.refl Bool)).trans FairClock.triadEquiv

omit [NeZero n] in
@[simp] theorem triadEquiv_major (a : ZMod n) : triadEquiv (a, false) = r a := by
  simp [triadEquiv]

omit [NeZero n] in
@[simp] theorem triadEquiv_minor (b : ZMod n) : triadEquiv (b, true) = sr (-b) := by
  simp [triadEquiv]

/-- The reflections of a set of moves. -/
def moveRefl (S : Finset (ZMod n)) : Finset (DihedralGroup n) := S.image fun x => sr (-x)

omit [NeZero n] in
theorem mem_moveRefl {S : Finset (ZMod n)} {g : DihedralGroup n} :
    g ∈ moveRefl S ↔ ∃ x ∈ S, sr (-x) = g := by
  simp [moveRefl]

omit [NeZero n] in
/-- In a Cayley graph for involutions, `u` and `v` are adjacent when `u⁻¹ v` is a generator. -/
theorem adj_moveRefl {S : Finset (ZMod n)} {u v : DihedralGroup n} :
    (SimpleGraph.mulCayley (moveRefl S : Set (DihedralGroup n))).Adj u v ↔
      u ≠ v ∧ u⁻¹ * v ∈ moveRefl S := by
  rw [SimpleGraph.mulCayley_adj']
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨_, h, Or.inl (by group)⟩⟩
  rintro ⟨g, hg, h | h⟩
  · rw [← h, inv_mul_cancel_left]; exact hg
  · obtain ⟨x, -, rfl⟩ := mem_moveRefl.1 hg
    have hinv : (sr (-x))⁻¹ = sr (-x) := inv_sr _
    have : u⁻¹ * v = sr (-x) := by rw [h, mul_inv_rev, hinv, mul_assoc, inv_mul_cancel, mul_one]
    rw [this]; exact hg

/-- **The graph of moves is a dihedral Cayley graph.** -/
def movesIso (S : Finset (ZMod n)) :
    FairMoves.graph S ≃g SimpleGraph.mulCayley (moveRefl S : Set (DihedralGroup n)) where
  toEquiv := triadEquiv
  map_rel_iff' := by
    rintro ⟨a, _ | _⟩ ⟨b, _ | _⟩ <;>
      simp only [adj_moveRefl, FairMoves.graph, SimpleGraph.fromRel_adj, FairMoves.rel,
        triadEquiv_major, triadEquiv_minor, inv_r, inv_sr, r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr,
        mem_moveRefl, ne_eq, Prod.mk.injEq, reduceCtorEq, and_false, false_and, or_false,
        false_or, and_true, true_and, not_false_eq_true, Bool.false_eq_true, sr.injEq,
        exists_false]
    · constructor
      · rintro ⟨x, hx, hxb⟩
        have : x = b - a := by linear_combination -hxb
        rw [← this]; exact hx
      · intro h; exact ⟨b - a, h, by ring⟩
    · constructor
      · rintro ⟨x, hx, hxb⟩
        have : x = a - b := by linear_combination -hxb
        rw [← this]; exact hx
      · intro h; exact ⟨a - b, h, by ring⟩

omit [NeZero n] in
/-- **The reflections of the moves generate the dihedral group** when the differences of the
moves generate the note clock. -/
theorem closure_moves {S : Finset (ZMod n)} (hS : S.Nonempty)
    (hconn : AddSubgroup.closure (Set.image2 (· - ·) (S : Set (ZMod n)) S) = ⊤) :
    Subgroup.closure (moveRefl S : Set (DihedralGroup n)) = ⊤ := by
  set T := Subgroup.closure (moveRefl S : Set (DihedralGroup n))
  let K : AddSubgroup (ZMod n) :=
    { carrier := {d | r d ∈ T}
      add_mem' := fun {a b} ha hb => by
        show r (a + b) ∈ T
        rw [← r_mul_r]; exact T.mul_mem ha hb
      zero_mem' := by show r 0 ∈ T; rw [← one_def]; exact T.one_mem
      neg_mem' := fun {a} ha => by
        show r (-a) ∈ T
        rw [← inv_r]; exact T.inv_mem ha }
  have hK : AddSubgroup.closure (Set.image2 (· - ·) (S : Set (ZMod n)) S) ≤ K := by
    rw [AddSubgroup.closure_le]
    rintro d ⟨x, hx, y, hy, rfl⟩
    show r (x - y) ∈ T
    have h1 : sr (-x) ∈ T := Subgroup.subset_closure (mem_moveRefl.2 ⟨x, hx, rfl⟩)
    have h2 : sr (-y) ∈ T := Subgroup.subset_closure (mem_moveRefl.2 ⟨y, hy, rfl⟩)
    have := T.mul_mem h1 h2
    rwa [sr_mul_sr, show -y - -x = x - y by ring] at this
  rw [hconn] at hK
  have hr : ∀ a, r a ∈ T := fun a => hK (AddSubgroup.mem_top a)
  obtain ⟨x0, hx0⟩ := hS
  rw [eq_top_iff]
  rintro (a | b) -
  · exact hr a
  · have h1 : sr (-x0) ∈ T := Subgroup.subset_closure (mem_moveRefl.2 ⟨x0, hx0, rfl⟩)
    have := T.mul_mem (hr (-x0 - b)) h1
    rwa [r_mul_sr, show -x0 - (-x0 - b) = b by ring] at this

/-- **`fair_moves` from `fair_dihedral`**: the same statement, through `movesIso`. -/
theorem fair_moves' {S : Finset (ZMod n)} (hS : S.Nonempty)
    (hconn : AddSubgroup.closure (Set.image2 (· - ·) (S : Set (ZMod n)) S) = ⊤) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → ZMod n × Bool)
      (P : ∀ i, (FairMoves.graph S).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (FairMoves.graph S).edgeSet,
          (Finset.univ.filter fun i => e ∈ (P i).edges).card = k := by
  obtain ⟨r', k, hr, hk, a, b, P, hH, hcnt⟩ := fair_dihedral (moveRefl S) (closure_moves hS hconn)
  set ψ := movesIso S with hψ
  refine ⟨r', k, hr, hk, fun i => ψ.symm (a i), fun i => ψ.symm (b i),
    fun i => (P i).map ψ.symm.toHom, fun i => ?_, fun e he => ?_⟩
  · exact (hH i).map ψ.symm.bijective
  · have he' : Sym2.map ψ e ∈ (SimpleGraph.mulCayley (moveRefl S : Set (DihedralGroup n))).edgeSet :=
      (SimpleGraph.Iso.map_mem_edgeSet_iff ψ).2 he
    rw [← hcnt _ he']
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, SimpleGraph.Walk.edges_map]
    rw [List.mem_map]
    constructor
    · rintro ⟨e', he'', rfl⟩
      have : Sym2.map ψ (Sym2.map ψ.symm.toHom e') = e' := by
        induction e' using Sym2.ind with
        | _ x y => simp
      rwa [this]
    · intro h
      refine ⟨_, h, ?_⟩
      induction e using Sym2.ind with
      | _ x y => simp

end FairDihedral
