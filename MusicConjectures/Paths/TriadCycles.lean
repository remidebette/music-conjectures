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
# Triad graphs with a ring round the whole note clock are Hamiltonian

The triad graphs of `MusicConjectures.FairClock` (on the note clock `ZMod n`, move `i` joins the major
triad on `r` to the minor triad on `r + c i`) are bicirculants with no edge inside either half,
cyclic Haar graphs: the question of Left to Solve `arxiv-2504.16205` (every connected bicirculant
but a few exceptions is Hamiltonian; `notes/problems/arxiv-2504.16205.md`) asks for a Hamiltonian
cycle in each of them.

**`triad_isHamiltonian`**: if two of the three moves differ by a unit of the note clock
(`c y - c z` invertible in `ZMod n`), the graph is Hamiltonian (Mathlib's
`SimpleGraph.IsHamiltonian`). The two moves, alternated, go round a ring through all `2n` triads
and close it: the ring is the snake of `MusicConjectures.FairClock` when it has a single ring
(`snake_isHamiltonian` gives the path, the last triad is joined to the first by the move `z`), and
Mathlib's `SimpleGraph.Walk.IsHamiltonian.isHamiltonian_of_adj` closes it.

**`plr_isHamiltonian`**: on 12 notes, P, L and R: L and R differ by 5, a unit, so L, R, L, R, ...
goes through the 24 triads (the cycle of fifths, read on the triads). The count of the cycles,
62 (found by computer by G. Albini and S. Antonini, MCM 2009, CCIS 38, p. 5), is
`MusicConjectures.BackbiteCycles.card_hamCycles_plr`.

**Cayley graphs of dihedral groups** (`triadIso`): every triad graph is Mathlib's Cayley graph
`SimpleGraph.mulCayley` of `DihedralGroup n` for the three reflections `sr (c i)`, the major triad
on `r` read as the rotation `r (-r)` and the minor triad on `r` as the reflection `sr r` (so that
`r (-a) * sr (c i) = sr (a + c i)`). Through it, PaperLib's Cayley graph theorems
(`MusicConjectures.Cayley`) give: a triad graph is vertex-transitive (`vertexTransitive_triad`),
and connected exactly when its three reflections generate the dihedral group
(`connected_triad_iff`). For P, L, R (`plrIso`, the reflections `sr 0`, `sr 4`, `sr 9` of
`DihedralGroup 12`): vertex-transitive (`vertexTransitive_plr`), and since the graph is
Hamiltonian, the three reflections generate the dihedral group of order 24 (`closure_plr`).

When no two moves differ by a unit (the first connected one is on 30 notes, offsets 0, 2, 5,
found by `scripts/bicirculant_cycles.py`), every connected triad graph (`2 ≤ n`) is still
Hamiltonian by B. Alspach and C.-Q. Zhang, "Hamilton cycles in cubic Cayley graphs on dihedral
groups", *Ars Combinatoria* 28 (1989), 101–108, Theorem 3.1 (p. 105) (cited also in
S. Bonvicini, T. Pisanski, and A. Žitnik, "All generalized rose window graphs are hamiltonian",
[arXiv:2504.16205](https://arxiv.org/abs/2504.16205) (v3), Conjecture 1 & p. 2), formalized in
`KnownResults.Combinatorics.Graph.DihedralHamiltonian` and bridged here as
`triad_isHamiltonian_of_closure`, `triad_isHamiltonian_of_connected`, and the 30-note theorem
`triad_thirty_isHamiltonian`.

Ours (no source): the unit-difference Hamiltonian cycles (`triad_isHamiltonian`) and the bridge
from Alspach–Zhang (`triad_isHamiltonian_of_connected`, `triad_thirty_isHamiltonian`).
-/

@[expose] public section

namespace MusicConjectures.TriadCycles

open MusicConjectures.FairClock SimpleGraph

variable {n : ℕ} [NeZero n]

/-- A unit of the note clock goes round the whole note clock. -/
theorem addOrderOf_of_isUnit {s : ZMod n} (hs : IsUnit s) : addOrderOf s = n := by
  obtain ⟨u, rfl⟩ := hs
  apply Nat.dvd_antisymm
  · have := addOrderOf_dvd_card (x := (u : ZMod n))
    rwa [ZMod.card] at this
  · have h1 : (addOrderOf (u : ZMod n) : ZMod n) * (u : ZMod n) = 0 := by
      rw [← nsmul_eq_mul]; exact addOrderOf_nsmul_eq_zero _
    have h2 : (addOrderOf (u : ZMod n) : ZMod n) = 0 := by
      have := congrArg (· * ((u⁻¹ : (ZMod n)ˣ) : ZMod n)) h1
      simpa [mul_assoc] using this
    exact (ZMod.natCast_eq_zero_iff _ _).mp h2

theorem length_snakeWalk (c : Fin 3 → ZMod n) (y z w : Fin 3) :
    ∀ N, (snakeWalk c y z w N).length = N
  | 0 => rfl
  | N + 1 => by simp [snakeWalk, length_snakeWalk c y z w N]

/-- **A triad graph is Hamiltonian when two of its moves differ by a unit of the note clock.** -/
theorem triad_isHamiltonian (c : Fin 3 → ZMod n) (hn : 2 ≤ n) (y z : Fin 3)
    (hs : IsUnit (c y - c z)) : (triad c).IsHamiltonian := by
  have hm : mOf c y z = n := addOrderOf_of_isUnit hs
  obtain ⟨u, hu⟩ := hs
  have hp := snake_isHamiltonian c y z y
    ⟨((u⁻¹ : (ZMod n)ˣ) : ZMod n), 0, by simp [sOf, ← hu]⟩
  refine hp.isHamiltonian_of_adj ?_ (by rw [length_snakeWalk]; omega)
  -- The first triad of the ring is the minor triad on `0`; the last, the major triad on
  -- `-(n - 1) s - c y = s - c y = -c z`, joined to it by the move `z`.
  have h0 : snake c y z y 0 = (0, true) := by simp [snake]
  have hlast : snake c y z y (2 * n - 1) =
      ((((n - 1 : ℕ) : ZMod n)) * -(c y - c z) - c y, false) := by
    have hk : (2 * n - 1) / (2 * mOf c y z) = 0 := by rw [hm]; exact Nat.div_eq_of_lt (by omega)
    have hj : (2 * n - 1) % (2 * mOf c y z) / 2 = n - 1 := by
      rw [hm, Nat.mod_eq_of_lt (by omega)]; omega
    have hodd : ¬ (2 * n - 1) % 2 = 0 := by omega
    simp only [snake, hk, hj, hodd, ↓reduceIte, Nat.cast_zero, zero_mul, zero_sub, sOf]
    congr 1
    ring
  rw [h0, hlast, triad, fromRel_adj]
  refine ⟨by simp, Or.inr ⟨rfl, rfl, z, ?_⟩⟩
  have hc : ((n - 1 : ℕ) : ZMod n) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [hc]
  ring

/-- P, L, R are the moves of offsets `0, 4, 9`. -/
theorem plr_eq_triad : BackbiteTriads.plr = triad ![0, 4, 9] := by
  ext x y
  simp only [BackbiteTriads.plr, triad, fromRel_adj, BackbiteTriads.plrRel, rel,
    Fin.exists_fin_succ, Fin.exists_fin_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    add_zero]
  revert x y
  decide

/-- **The 24 triads under P, L, R are Hamiltonian**: L and R differ by `5`, a unit mod 12. -/
theorem plr_isHamiltonian : BackbiteTriads.plr.IsHamiltonian := by
  rw [plr_eq_triad]
  refine triad_isHamiltonian _ (by norm_num) 1 2 ⟨⟨7, 7, by decide, by decide⟩, by decide⟩

/-! ### Triad graphs as Cayley graphs of dihedral groups -/

section Dihedral

open DihedralGroup

/-- The triads as the dihedral group: the major triad on `a` is the rotation `r (-a)`, the minor
triad on `a` the reflection `sr a`. -/
def triadEquiv : ZMod n × Bool ≃ DihedralGroup n where
  toFun x := match x with
    | (a, false) => r (-a)
    | (a, true) => sr a
  invFun g := match g with
    | r i => (-i, false)
    | sr i => (i, true)
  left_inv := by rintro ⟨a, _ | _⟩ <;> simp
  right_inv := by rintro (i | i) <;> simp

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
  Cayley.vertexTransitive_of_iso (triadIso c) x y

omit [NeZero n] in
/-- **A triad graph is connected exactly when its three reflections generate the dihedral
group** (PaperLib's `SimpleGraph.connected_mulCayley_iff_closure_eq_top`). -/
theorem connected_triad_iff (c : Fin 3 → ZMod n) :
    (triad c).Connected ↔ Subgroup.closure (triadGens c) = ⊤ :=
  Cayley.connected_iff_of_iso (triadIso c)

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
  Cayley.vertexTransitive_of_iso plrIso x y

/-- **The three reflections of P, L, R generate the dihedral group of order 24**: the graph is
connected (it is Hamiltonian, `plr_isHamiltonian`). -/
theorem closure_plr : Subgroup.closure ({sr 0, sr 4, sr 9} : Set (DihedralGroup 12)) = ⊤ :=
  (Cayley.connected_iff_of_iso plrIso).mp plr_isHamiltonian.connected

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

/-- **The 30-note non-unit triad graph (offsets `0, 2, 5`) is Hamiltonian**: the reflections
`sr 0`, `sr 2`, `sr 5` generate `DihedralGroup 30` (since `5 - 2 - 2 = 1`), so Alspach–Zhang
gives a Hamiltonian cycle even though no two offsets differ by a unit of `ZMod 30`. -/
theorem triad_thirty_isHamiltonian : (FairClock.triad (n := 30) ![0, 2, 5]).IsHamiltonian := by
  refine triad_isHamiltonian_of_closure (by omega) ![0, 2, 5] ?_
  rw [eq_top_iff]
  intro g _
  have h0 : sr (0 : ZMod 30) ∈ Subgroup.closure (triadGens (n := 30) ![0, 2, 5]) :=
    Subgroup.subset_closure ⟨0, rfl⟩
  have h2 : sr (2 : ZMod 30) ∈ Subgroup.closure (triadGens (n := 30) ![0, 2, 5]) :=
    Subgroup.subset_closure ⟨1, rfl⟩
  have h5 : sr (5 : ZMod 30) ∈ Subgroup.closure (triadGens (n := 30) ![0, 2, 5]) :=
    Subgroup.subset_closure ⟨2, rfl⟩
  have hr2 : r (2 : ZMod 30) ∈ Subgroup.closure (triadGens (n := 30) ![0, 2, 5]) := by
    simpa using Subgroup.mul_mem _ h0 h2
  have hr5 : r (5 : ZMod 30) ∈ Subgroup.closure (triadGens (n := 30) ![0, 2, 5]) := by
    simpa using Subgroup.mul_mem _ h0 h5
  have hr1 : r (1 : ZMod 30) ∈ Subgroup.closure (triadGens (n := 30) ![0, 2, 5]) := by
    have hpow : r (5 : ZMod 30) * (r (2 : ZMod 30))⁻¹ * (r (2 : ZMod 30))⁻¹ = r (1 : ZMod 30) := by
      simp [r.injEq]; ring
    rw [← hpow]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hr5 (Subgroup.inv_mem _ hr2))
      (Subgroup.inv_mem _ hr2)
  have hr_all : ∀ k : ZMod 30, r k ∈ Subgroup.closure (triadGens (n := 30) ![0, 2, 5]) := by
    intro k
    have hk : (r (1 : ZMod 30)) ^ k.val = r k := by simp [r_pow]
    rw [← hk]
    exact Subgroup.pow_mem _ hr1 k.val
  rcases g with k | k
  · exact hr_all k
  · have hsr : r (-k) * sr (0 : ZMod 30) = sr k := by simp
    rw [← hsr]
    exact Subgroup.mul_mem _ (hr_all (-k)) h0

end Dihedral

end MusicConjectures.TriadCycles
