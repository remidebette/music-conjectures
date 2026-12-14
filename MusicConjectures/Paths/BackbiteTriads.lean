module

public import MusicConjectures.Paths.BackbiteTriadsData

/-!
# The 24 triads under P, L, R: backbites link all Hamiltonian paths

The graph: the 24 major and minor triads of the 12-note clock, `(r, false)` the major triad on
the root `r` and `(r, true)` the minor one, the major triad on `r` joined to the minor triads on
`r` (P), `r + 4` (L) and `r + 9` (R) (`plr`). It is the folded graph of the triangles of the
Tonnetz (`MusicConjectures.PadsAndTriads`, `triads`, whose 24 orbits on twelve notes are counted
by `card_orbits_tonnetz`); the match with that graph is not proved here.

**Theorem A** (`backbiteLinked_plr`): backbites (Kazazi, arXiv:2610.05068, p. 1 and Observation
2.1 p. 3; `MusicConjectures.Backbite`) link all Hamiltonian paths of `plr`: every
progression through the 24 triads, each once and each move a P, L or R, reaches every other one
by backbites. Not covered by the paper's theorem (its spanning squared path), as noted in
`notes/problems/arxiv-2610.05068.md`.

Proof: the certificate of `MusicConjectures.BackbiteTriadsData` (printed by
`scripts/backbite_cert.py triads`) checked by the kernel (`decide +kernel`, no `native_decide`)
through `MusicConjectures.BackbiteCheck.linked_of_cert`, on a copy of the graph on `Fin 24`
(vertex `r` the major triad on `r`, `12 + r` the minor one) moved back by an isomorphism. The
symmetries used are the 12 transpositions and the 12 inversions; there are 470 Hamiltonian paths
ending at the major triad on 0, linked by a tree of depth 11.

Also the counts (`card_hamPaths_plr`, `card_endsJoined_plr`): 5640 Hamiltonian paths (11280 lists,
each path read both ways), of which 1488 have their two ends joined; those are the 62 Hamiltonian
cycles with one of their 24 edges left out, which is said here but not proved (the count of
cycles itself is not a theorem). The counts go from the 470 listed paths by the symmetries
(`BackbiteCheck.card_hamPaths`). They agree with `scripts/backbite.py --cycles`.

Ours (no source): the statement in Lean and the proof.
-/

@[expose] public section

namespace MusicConjectures.BackbiteTriads

open MusicConjectures.Backbite MusicConjectures.BackbiteCheck
  MusicConjectures.BackbiteTriadsData List

/-- The sides of the triad graph, from a major triad to a minor one: P, L, R. -/
def plrRel (x y : ZMod 12 × Bool) : Prop :=
  x.2 = false ∧ y.2 = true ∧ (y.1 = x.1 ∨ y.1 = x.1 + 4 ∨ y.1 = x.1 + 9)

instance : DecidableRel plrRel := fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- **The 24 major and minor triads joined by P, L and R.** -/
def plr : SimpleGraph (ZMod 12 × Bool) :=
  SimpleGraph.fromRel plrRel

instance : DecidableRel plr.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The vertex `i` of the copy: the major triad on `i` for `i < 12`, the minor one on `i - 12`. -/
def enc (i : Fin 24) : ZMod 12 × Bool :=
  ((i.val % 12 : ℕ), decide (12 ≤ i.val))

/-- Back to the copy. -/
def dec (x : ZMod 12 × Bool) : Fin 24 :=
  ⟨x.1.val + if x.2 then 12 else 0, by
    have := ZMod.val_lt x.1; split <;> omega⟩

/-- The numbering of the triads. -/
def encEquiv : Fin 24 ≃ ZMod 12 × Bool where
  toFun := enc
  invFun := dec
  left_inv := by intro i; revert i; decide
  right_inv := by intro x; revert x; decide

/-- The copy on `Fin 24`. -/
def plr24 : SimpleGraph (Fin 24) :=
  plr.comap encEquiv

theorem adj_plr24 : ∀ x y, plr24.Adj x y ↔ y ∈ adjOf cert x := by
  intro x y
  rw [plr24, SimpleGraph.comap_adj]
  revert x y
  decide +kernel

set_option maxRecDepth 100000 in
theorem lev_plr24 : lev (adjOf cert) 0 (24 - 1) = cert.paths := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem check_plr24 : check cert 0 = true := by
  decide +kernel

/-- **Theorem A: backbites link all Hamiltonian paths of the 24 triads under P, L, R.** -/
theorem backbiteLinked_plr : BackbiteLinked plr :=
  (linked_of_cert adj_plr24 lev_plr24 check_plr24).iso (SimpleGraph.Iso.comap encEquiv plr)


set_option maxRecDepth 100000 in
theorem nodup_paths_plr : cert.paths.Nodup := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem length_paths_plr : cert.paths.length = 470 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem length_closed_plr : (cert.paths.filter fun l => closedB cert l = true).length =
    124 := by
  decide +kernel

/-- **The count of Hamiltonian paths**: 11280 as lists, each path read both ways
(`IsHamPath.reverse_ne`), so 5640 paths. -/
theorem card_hamPaths_plr : Nat.card {l // IsHamPath plr l} = 2 * 5640 := by
  rw [← (card_hamPaths_iso (SimpleGraph.Iso.comap encEquiv plr)).1]
  have := card_hamPaths adj_plr24 lev_plr24 check_plr24 nodup_paths_plr (fun _ => True)
    (fun _ _ _ => Iff.rfl)
  simp only [decide_true, filter_true, length_paths_plr] at this
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun l =>
    (Iff.of_eq (and_true (IsHamPath plr24 l))).symm)).trans ?_
  exact this.trans (by norm_num)

/-- **Paths whose ends are joined**: 2976 as lists, so 1488 paths, which are the
62 Hamiltonian cycles with one of their 24 edges left out (that last step is not proved
here). -/
theorem card_endsJoined_plr :
    Nat.card {l // IsHamPath plr l ∧ EndsJoined plr l} = 2 * 1488 := by
  rw [← (card_hamPaths_iso (SimpleGraph.Iso.comap encEquiv plr)).2]
  have := card_hamPaths adj_plr24 lev_plr24 check_plr24 nodup_paths_plr
    (fun l => closedB cert l = true) (closedB_map adj_plr24 check_plr24)
  rw [length_closed_plr] at this
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun l =>
    and_congr_right' (closedB_iff (G := plr24) adj_plr24 l).symm)).trans ?_
  exact this.trans (by norm_num)

end MusicConjectures.BackbiteTriads
