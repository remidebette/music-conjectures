module

public import MusicConjectures.Paths.FairClock
public import MusicConjectures.Paths.BackbiteTriads
public import MusicConjectures.Paths.Cayley
public import KnownResults.Combinatorics.Graph.DihedralHamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Connected triad graphs are Hamiltonian

The triad graphs of `FairClock` (on the note clock `ZMod n`, move `i` joins the major
triad on `r` to the minor triad on `r + c i`) are bicirculants with no edge inside either half,
cyclic Haar graphs: the question of Left to Solve `arxiv-2504.16205` (every connected bicirculant
but a few exceptions is Hamiltonian; `notes/problems/arxiv-2504.16205.md`) asks for a Hamiltonian
cycle in each of them.

**`triad_isHamiltonian`**: if the differences of the offsets generate the note clock
(`a (c 1 - c 0) + b (c 2 - c 0) = 1`, which is when the graph is connected), the graph is
Hamiltonian (Mathlib's `SimpleGraph.IsHamiltonian`). The three reflections then generate the
dihedral group (`closure_triadGens`), and every connected cubic Cayley graph of a dihedral group
is Hamiltonian by B. Alspach and C.-Q. Zhang, "Hamilton cycles in cubic Cayley graphs on dihedral
groups", *Ars Combinatoria* 28 (1989), 101–108, Theorem 3.1 (p. 105) (cited also in
S. Bonvicini, T. Pisanski, and A. Žitnik, "All generalized rose window graphs are hamiltonian",
[arXiv:2504.16205](https://arxiv.org/abs/2504.16205) (v3), Conjecture 1 & p. 2), formalized in
`KnownResults.Combinatorics.Graph.DihedralHamiltonian` and bridged here as
`triad_isHamiltonian_of_closure` and `triad_isHamiltonian_of_connected`. Two offsets differing by
a unit is one case; the 30-note graph of offsets 0, 2, 5 (found by
`scripts/bicirculant_cycles.py`) is connected with no two offsets differing by a unit.

**`plr_isHamiltonian`**: on 12 notes, P, L and R (`plr_eq_triad`: the offsets 0, 4, 9). The count
of the cycles, 62 (found by computer by G. Albini and S. Antonini, MCM 2009, CCIS 38, p. 5), is
`NeoRiemannian.card_isHamiltonianCycle_plrGraph` in `KnownResults`.

**Cayley graphs of dihedral groups** (`triadIso`): every triad graph is Mathlib's Cayley graph
`SimpleGraph.mulCayley` of `DihedralGroup n` for the three reflections `sr (c i)`, the major triad
on `r` read as the rotation `r (-r)` and the minor triad on `r` as the reflection `sr r` (so that
`r (-a) * sr (c i) = sr (a + c i)`). Through it, PaperLib's Cayley graph theorems
(`Cayley`) give: a triad graph is vertex-transitive (`vertexTransitive_triad`),
and connected exactly when its three reflections generate the dihedral group
(`connected_triad_iff`). For P, L, R (`plrIso`, the reflections `sr 0`, `sr 4`, `sr 9` of
`DihedralGroup 12`): vertex-transitive (`vertexTransitive_plr`), and the three reflections
generate the dihedral group of order 24 (`closure_plr`).

Ours (no source): the bridge from Alspach–Zhang (`closure_triadGens`,
`triad_isHamiltonian_of_connected`, `triad_isHamiltonian`).
-/

@[expose] public section

namespace TriadCycles

open FairClock SimpleGraph

variable {n : ℕ} [NeZero n]

/-- P, L, R are the moves of offsets `0, 4, 9`. -/
theorem plr_eq_triad : BackbiteTriads.plr = triad ![0, 4, 9] := by
  ext x y
  simp only [BackbiteTriads.plr, triad, fromRel_adj, BackbiteTriads.plrRel, rel,
    Fin.exists_fin_succ, Fin.exists_fin_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero,
    or_false]

/-! ### Triad graphs as Cayley graphs of dihedral groups -/

section Dihedral

open DihedralGroup

/-! The triads as the dihedral group are `FairClock.triadEquiv`: the major triad on `a` is the
rotation `r (-a)`, the minor triad on `a` the reflection `sr a`. -/

/-- The three reflections `sr (c i)`. -/
def triadGens (c : Fin 3 → ZMod n) : Set (DihedralGroup n) :=
  Set.range fun i => sr (c i)

/-- **A triad graph is the Cayley graph of the dihedral group by three reflections**
(Mathlib's `SimpleGraph.mulCayley`). -/
def triadIso (c : Fin 3 → ZMod n) : triad c ≃g mulCayley (triadGens c) where
  toEquiv := triadEquiv
  map_rel_iff' := by
    rintro ⟨a, _ | _⟩ ⟨b, _ | _⟩ <;>
      simp [triadEquiv, triad, rel, mulCayley_adj, triadGens, eq_sub_iff_add_eq, add_comm,
        eq_comm]
    all_goals exact fun i h => ⟨i, by rw [h]; ring⟩

omit [NeZero n] in
/-- **Every triad graph is vertex-transitive** (PaperLib's left translations). -/
theorem vertexTransitive_triad (c : Fin 3 → ZMod n) (x y : ZMod n × Bool) :
    ∃ φ : triad c ≃g triad c, φ x = y :=
  SimpleGraph.Iso.vertexTransitive_of_mulCayley (triadIso c) x y

omit [NeZero n] in
/-- **A triad graph is connected exactly when its three reflections generate the dihedral
group** (PaperLib's `SimpleGraph.connected_mulCayley_iff_closure_eq_top`). -/
theorem connected_triad_iff (c : Fin 3 → ZMod n) :
    (triad c).Connected ↔ Subgroup.closure (triadGens c) = ⊤ :=
  SimpleGraph.Iso.connected_iff_closure_eq_top (triadIso c)

theorem triadGens_plr : triadGens (n := 12) ![0, 4, 9] = {sr 0, sr 4, sr 9} := by
  ext g
  simp [triadGens, Fin.exists_fin_succ, eq_comm]

/-- **The 24 triads under P, L, R: the Cayley graph of `DihedralGroup 12` by `sr 0`, `sr 4`,
`sr 9`.** -/
def plrIso : BackbiteTriads.plr ≃g mulCayley ({sr 0, sr 4, sr 9} : Set (DihedralGroup 12)) :=
  plr_eq_triad ▸ triadGens_plr ▸ triadIso _

/-- **P, L, R: any triad is taken to any other by a symmetry of the graph.** -/
theorem vertexTransitive_plr (x y : ZMod 12 × Bool) :
    ∃ φ : BackbiteTriads.plr ≃g BackbiteTriads.plr, φ x = y :=
  SimpleGraph.Iso.vertexTransitive_of_mulCayley plrIso x y

/-- **Every triad graph (`2 ≤ n`) whose three reflections generate `DihedralGroup n` is
Hamiltonian**, by Theorem 3.1 of Alspach and Zhang (1989). -/
theorem triad_isHamiltonian_of_closure (hn : 2 ≤ n) (c : Fin 3 → ZMod n)
    (hgen : Subgroup.closure (triadGens c) = ⊤) : (triad c).IsHamiltonian := by
  have hgens : triadGens c = {sr (c 0), sr (c 1), sr (c 2)} := by
    ext g
    simp [triadGens, Fin.exists_fin_succ, eq_comm]
  have hH : (mulCayley (triadGens c)).IsHamiltonian :=
    hgens.symm ▸ DihedralGroup.isHamiltonian_mulCayley_three_reflections hn c (hgens ▸ hgen)
  obtain ⟨u, p, hp⟩ := hH (by rw [DihedralGroup.card]; omega)
  exact (hp.map (f := (triadIso c).symm.toHom) (triadIso c).symm.bijective).isHamiltonian

/-- **Every connected triad graph (`2 ≤ n`) is Hamiltonian**, by Theorem 3.1 of Alspach and
Zhang (1989). -/
theorem triad_isHamiltonian_of_connected (hn : 2 ≤ n) (c : Fin 3 → ZMod n)
    (hconn : (triad c).Connected) : (triad c).IsHamiltonian :=
  triad_isHamiltonian_of_closure hn c ((connected_triad_iff c).mp hconn)

/-- **The three reflections generate the dihedral group when the differences of the offsets
generate the note clock** (`a (c 1 - c 0) + b (c 2 - c 0) = 1`, the hypothesis of
`FairClock.fair_triad`): `sr x * sr y = r (y - x)`, so the rotations by the differences are in
the subgroup, hence the rotation by `1`, every rotation, and every reflection `r (c 0 - k) * sr (c 0)`. -/
theorem closure_triadGens (c : Fin 3 → ZMod n)
    (hconn : ∃ a b : ZMod n, a * (c 1 - c 0) + b * (c 2 - c 0) = 1) :
    Subgroup.closure (triadGens c) = ⊤ := by
  set T := Subgroup.closure (triadGens c)
  let K : AddSubgroup (ZMod n) :=
    { carrier := {d | r d ∈ T}
      add_mem' := fun {a b} ha hb => by
        show r (a + b) ∈ T
        rw [← r_mul_r]; exact T.mul_mem ha hb
      zero_mem' := by show r 0 ∈ T; rw [← one_def]; exact T.one_mem
      neg_mem' := fun {a} ha => by
        show r (-a) ∈ T
        rw [← inv_r]; exact T.inv_mem ha }
  have hsr : ∀ i, sr (c i) ∈ T := fun i => Subgroup.subset_closure ⟨i, rfl⟩
  have hd : ∀ i, c i - c 0 ∈ K := fun i => by
    show r (c i - c 0) ∈ T
    rw [← sr_mul_sr]; exact T.mul_mem (hsr 0) (hsr i)
  have hmul : ∀ (a : ZMod n) {d}, d ∈ K → a * d ∈ K := fun a d hd => by
    rw [← ZMod.natCast_zmod_val a, ← nsmul_eq_mul]; exact K.nsmul_mem hd _
  have hall : ∀ k : ZMod n, k ∈ K := by
    obtain ⟨a, b, hab⟩ := hconn
    have h1 : (1 : ZMod n) ∈ K := hab ▸ K.add_mem (hmul a (hd 1)) (hmul b (hd 2))
    intro k
    simpa using hmul k h1
  rw [eq_top_iff]
  rintro (k | k) -
  · exact hall k
  · have : r (c 0 - k) * sr (c 0) = sr k := by simp
    rw [← this]; exact T.mul_mem (hall _) (hsr 0)

/-- **A triad graph is Hamiltonian when the differences of its offsets generate the note
clock**: `closure_triadGens` and Alspach–Zhang. This covers two offsets differing by a unit
(`a = u⁻¹`, `b = 0`), and also the 30-note graph of offsets `0, 2, 5`, where no two differ by a
unit (`5 - 2 - 2 = 1`). -/
theorem triad_isHamiltonian (hn : 2 ≤ n) (c : Fin 3 → ZMod n)
    (hconn : ∃ a b : ZMod n, a * (c 1 - c 0) + b * (c 2 - c 0) = 1) :
    (triad c).IsHamiltonian :=
  triad_isHamiltonian_of_closure hn c (closure_triadGens c hconn)

/-- **The 24 triads under P, L, R are Hamiltonian**: `9 - 4 - 4 = 1`. -/
theorem plr_isHamiltonian : BackbiteTriads.plr.IsHamiltonian := by
  rw [plr_eq_triad]
  exact triad_isHamiltonian (by norm_num) _ ⟨-2, 1, by decide⟩

/-- **The three reflections of P, L, R generate the dihedral group of order 24.** -/
theorem closure_plr : Subgroup.closure ({sr 0, sr 4, sr 9} : Set (DihedralGroup 12)) = ⊤ :=
  triadGens_plr ▸ closure_triadGens _ ⟨-2, 1, by decide⟩

end Dihedral

end TriadCycles
