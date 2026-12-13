module

public import MusicConjectures.Paths.BackbiteTriads

/-!
# The 24 triads under P, L, R: a fair list of Hamiltonian paths

Gillibert's fair traversal question (Left to Solve `gillibert-fair-traversal`; L. Gillibert,
"The Fair Traversal Conjecture", note of 17 November 2026, 2 pages): does every connected
vertex-transitive graph have a nonempty list of Hamiltonian paths, repetitions allowed, using
every edge equally often? See `notes/problems/gillibert-fair-traversal.md`.

**Theorem** (`fair_plr`): yes for the graph of the 24 major and minor triads joined by P, L and R
(`MusicConjectures.BackbiteTriads.plr`), in the shape of the site's Lean target: 72 Hamiltonian
paths using each of the 36 edges exactly 46 times.

Proof: a checked certificate. Three Hamiltonian paths (`baseA`, `baseB`, `baseC`, written on the
`Fin 24` numbering of `MusicConjectures.BackbiteTriads.enc`: vertex `r` the major triad on `r`,
`12 + r` the minor one), using P, L, R respectively 7, 8, 8 / 8, 7, 8 / 8, 8, 7 times, each taken
with its 24 images under the 12 transpositions and the 12 inversions (`sym`). The kernel checks
(`decide +kernel`, no `native_decide`) that each list is a walk of `plr` through every triad once,
and that every edge lies on exactly 46 of the 72 walks. The three paths were found for this
certificate; the general construction (snakes through rings, for every note clock) is in the note
and in `scripts/fair_traversal.py`, not in Lean.

Ours (no source): the statement for this graph and its proof.
-/

@[expose] public section

namespace MusicConjectures.FairTriads

open MusicConjectures.BackbiteTriads

variable {V : Type*} {G : SimpleGraph V}

/-- The walk along a list, if consecutive entries are adjacent: from `u` through `l`. -/
def walkOf (G : SimpleGraph V) [DecidableRel G.Adj] : (u : V) → List V → Option (Σ v, G.Walk u v)
  | u, [] => some ⟨u, .nil⟩
  | u, v :: l =>
    if h : G.Adj u v then (walkOf G v l).map fun p => ⟨p.1, .cons h p.2⟩ else none

/-- The consecutive pairs of a list. -/
def steps : List V → List (V × V)
  | [] => []
  | [_] => []
  | u :: v :: l => (u, v) :: steps (v :: l)

theorem walkOf_spec [DecidableRel G.Adj] :
    ∀ (u : V) (l : List V) (p : Σ v, G.Walk u v), walkOf G u l = some p →
      p.2.support = u :: l ∧ p.2.edges = (steps (u :: l)).map fun q => s(q.1, q.2)
  | u, [], p, h => by
    simp only [walkOf, Option.some.injEq] at h; subst h; simp [steps]
  | u, v :: l, p, h => by
    unfold walkOf at h
    split_ifs at h with hadj
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h1, h2⟩ := walkOf_spec v l q hq
    simp [h1, h2, steps]

/-- The 12 transpositions (`g < 12`) and 12 inversions of the triads, which keep P, L, R. -/
def sym (g : Fin 24) (x : ZMod 12 × Bool) : ZMod 12 × Bool :=
  if g.val < 12 then (x.1 + (g.val : ZMod 12), x.2) else ((g.val : ZMod 12) - x.1, !x.2)

/-- Three Hamiltonian paths on the `Fin 24` numbering (P, L, R used 7, 8, 8 times). -/
def baseA : List (Fin 24) :=
  [0, 12, 8, 17, 5, 21, 9, 18, 6, 22, 1, 13, 4, 20, 11, 15, 3, 19, 10, 14, 2, 23, 7, 16]

/-- P, L, R used 8, 7, 8 times. -/
def baseB : List (Fin 24) :=
  [0, 12, 8, 17, 5, 21, 9, 18, 6, 22, 1, 13, 4, 16, 7, 23, 2, 14, 10, 19, 3, 15, 11, 20]

/-- P, L, R used 8, 8, 7 times. -/
def baseC : List (Fin 24) :=
  [0, 12, 3, 15, 11, 23, 2, 18, 6, 22, 1, 17, 8, 20, 4, 16, 7, 19, 10, 14, 5, 21, 9, 13]

/-- The 72 lists: path `i` is base `i / 24` moved by the symmetry `i % 24`. -/
def lists (i : Fin 72) : List (ZMod 12 × Bool) :=
  let b := if i.val < 24 then baseA else if i.val < 48 then baseB else baseC
  b.map fun j => sym ⟨i.val % 24, Nat.mod_lt _ (by omega)⟩ (enc j)

/-- The first triad of path `i`. -/
def start (i : Fin 72) : ZMod 12 × Bool := (lists i).headD (0, false)

theorem isSome_walkOf : ∀ i, (walkOf plr (start i) (lists i).tail).isSome := by
  decide +kernel

/-- Path `i` as a walk of `plr`. -/
def walk (i : Fin 72) : Σ v, plr.Walk (start i) v :=
  (walkOf plr (start i) (lists i).tail).get (isSome_walkOf i)

theorem walk_spec (i : Fin 72) :
    (walk i).2.support = lists i ∧
      (walk i).2.edges = (steps (lists i)).map fun q => s(q.1, q.2) := by
  have hl : start i :: (lists i).tail = lists i := by
    revert i; decide +kernel
  rw [← hl]
  exact walkOf_spec _ _ _ (Option.some_get _).symm

theorem count_lists : ∀ i a, @List.count _ instBEqOfDecidableEq a (lists i) = 1 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem count_steps : ∀ x y, plrRel x y →
    (Finset.univ.filter fun i : Fin 72 =>
      (x, y) ∈ steps (lists i) ∨ (y, x) ∈ steps (lists i)).card = 46 := by
  decide +kernel

/-- **The 24 triads under P, L, R are fair**: 72 Hamiltonian paths of `plr` that use every
edge exactly 46 times, in the shape of the site's target for `gillibert-fair-traversal`. -/
theorem fair_plr :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → ZMod 12 × Bool) (P : ∀ i, plr.Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ plr.edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k := by
  refine ⟨72, 46, by norm_num, by norm_num, start, fun i => (walk i).1, fun i => (walk i).2,
    fun i a => by
      show @List.count _ instBEqOfDecidableEq a (walk i).2.support = 1
      rw [(walk_spec i).1]; exact count_lists i a,
    ?_⟩
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
  have key : ∀ i, s(x, y) ∈ (walk i).2.edges ↔
      (x, y) ∈ steps (lists i) ∨ (y, x) ∈ steps (lists i) := by
    intro i
    rw [(walk_spec i).2, List.mem_map]
    constructor
    · rintro ⟨⟨u, v⟩, hq, he⟩
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hq
      · exact Or.inr hq
    · rintro (h | h)
      · exact ⟨_, h, rfl⟩
      · exact ⟨_, h, Sym2.eq_swap⟩
  simp only [key]
  rw [SimpleGraph.mem_edgeSet] at he
  rcases he.2 with h | h
  · exact count_steps x y h
  · rw [← count_steps y x h]
    congr 1; ext i; simp only [Finset.mem_filter]; tauto

end MusicConjectures.FairTriads
