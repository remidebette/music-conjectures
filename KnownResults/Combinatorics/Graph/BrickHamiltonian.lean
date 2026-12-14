module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Hamiltonian cycles in brick-product / honeycomb toroidal graphs

A **brick-product graph** (or **honeycomb toroidal graph**) `B(d, m, q)` (`1 ≤ d`, `1 ≤ m`,
`q : ZMod m`) has `2 * d * m` vertices `(k, j, b) : Fin d × ZMod m × Bool` representing `d`
alternating rings of length `2 * m`: `b = false` is a forward vertex `M(k, j)` and `b = true` is a
backward vertex `U(k, j)`. Each vertex has three colored half-edges `0, 1, 2` given by the
involution `BrickHamiltonian.brickStep d m q`:

* color `0` joins `M(k, j)` and `U(k, j)`;
* color `1` joins `U(k, j)` and `M(k, j + 1)`;
* color `2` joins `U(k, j)` and `M(k + 1, j)` for `k + 1 < d`, and wraps `U(d - 1, j)` to
  `M(0, j + q)` at `k = d - 1`.

As proved constructively in `BrickHamiltonian.exists_brickCycle`, every `B(d, m, q)` admits a
Hamiltonian cycle `BrickCycle d m q` (viewed as a cyclic chain of `(vertex, exitColor)` pairs) that
uses at least one wrap-around color-`2` edge (`hasWrap`), and at least one color-`1` edge
whenever `2 ≤ d` (`hasColor1`). The proof handles:

* `m = 1` directly;
* `d` even by `r` uniform passes through `d / 2` forward-shifted rings and `d / 2`
  backward-shifted rings;
* `d = 1`, `2 ≤ m` directly for `q = 0`, `q = 1`, `Coprime m q.val`, and by dualizing `B(1, m, q)`
  to `B(g, m / g, u⁻¹)` when `g = gcd(m, q.val)` satisfies `2 ≤ g < m`;
* `d = d₀ + 2` odd (`1 ≤ d₀`, `2 ≤ m`) by inserting two new rings (`F`-ring `d₀` and `B`-ring
  `d₀ + 1`) along the cyclic arcs between wrap-around rungs of a cycle in `B(d₀, m, q - 1)`,
  following Alspach's honeycomb toroidal induction.

This module is pure Mathlib (no `PaperLib` or `MusicConjectures` dependencies) and is used in
`KnownResults.Combinatorics.Graph.DihedralHamiltonian` to prove Alspach–Zhang (1989) Theorem 3.1.

## Sources

* B. Alspach and C.-Q. Zhang, "Hamilton cycles in cubic Cayley graphs on dihedral groups",
  *Ars Combinatoria* 28 (1989), 101–108, Theorem 3.1 (p. 105).
* B. Alspach, "Honeycomb toroidal graphs", *Bull. Inst. Combin. Appl.* 91 (2021), 19–35
  ([arXiv:2007.05133](https://arxiv.org/abs/2007.05133)), §2 (the brick-product / honeycomb
  toroidal graph framing `B(d, m, q)`).

Ours: the constructive cyclic-chain representation `BrickCycle` with `hasWrap` / `hasColor1`
invariants and the pure-Mathlib inductive proof `exists_brickCycle`.

## Lean: what exists

* Mathlib provides `SimpleGraph.IsHamiltonian` (`Mathlib/Combinatorics/SimpleGraph/Hamiltonian.lean`),
  without brick-product / honeycomb toroidal graphs or dihedral Cayley Hamiltonicity; Tau Ceti
  has neither.
* PaperLib (Google DeepMind's `formal-papers` v4.36.0, AI-written and agent-reviewed, not
  importable from `KnownResults`) proves Marušič's theorem for finite abelian Cayley graphs only
  (`PaperLib/Combinatorics/SimpleGraph/CayleyHamiltonian.lean`), not dihedral groups.
-/

@[expose] public section

namespace BrickHamiltonian

/-! ### Vertices, brick steps, and cyclic chains -/

/-- Vertices of the brick-product graph `B(d, m, q)`: ring `k : Fin d`, position `j : ZMod m`,
and half `b : Bool` (`false` for `M`, `true` for `U`). -/
abbrev BrickVertex (d m : ℕ) : Type := Fin d × ZMod m × Bool

/-- The three colored involutive adjacency steps on `BrickVertex d m` with wrap shift `q`. -/
def brickStep (d m : ℕ) [NeZero d] [NeZero m] (q : ZMod m)
    (v : BrickVertex d m) (c : Fin 3) : BrickVertex d m :=
  match c, v with
  | 0, (k, j, b) => (k, j, !b)
  | 1, (k, j, true) => (k, j + 1, false)
  | 1, (k, j, false) => (k, j - 1, true)
  | 2, (k, j, true) =>
    if h : k.val + 1 < d then (⟨k.val + 1, h⟩, j, false)
    else (⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, j + q, false)
  | 2, (k, j, false) =>
    if h : 0 < k.val then (⟨k.val - 1, by omega⟩, j, true)
    else (⟨d - 1, by have := Nat.pos_of_ne_zero (NeZero.ne d); omega⟩, j - q, true)

theorem brickStep_snd_snd (d m : ℕ) [NeZero d] [NeZero m] (q : ZMod m)
    (v : BrickVertex d m) (c : Fin 3) : (brickStep d m q v c).2.2 = !v.2.2 := by
  rcases v with ⟨k, j, _ | _⟩ <;> fin_cases c <;> simp [brickStep] <;> split_ifs <;> rfl

theorem brickStep_involutive (d m : ℕ) [NeZero d] [NeZero m] (q : ZMod m)
    (v : BrickVertex d m) (c : Fin 3) : brickStep d m q (brickStep d m q v c) c = v := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  rcases v with ⟨k, j, b⟩
  fin_cases c
  · cases b <;> simp [brickStep]
  · cases b <;> simp [brickStep]
  · cases b
    · simp only [brickStep]
      by_cases hk : 0 < k.val
      · have hk1 : k.val - 1 + 1 < d := by omega
        simp [hk, Nat.sub_add_cancel hk]
      · have hk0 : k.val = 0 := by omega
        have hd1 : ¬ (d - 1) + 1 < d := by omega
        simp [hd1, Fin.ext_iff, hk0]
    · simp only [brickStep]
      by_cases hk : k.val + 1 < d
      · have hk0 : 0 < k.val + 1 := by omega
        simp [hk, hk0]
      · have hkd : k.val = d - 1 := by omega
        have hdk : ¬ d - 1 + 1 < d := by omega
        simp [hkd, hdk, Fin.ext_iff]

/-- An entry `(v, c)` is a wrap-around rung of `B(d, m, q)` if `c = 2` and it crosses between
ring `d - 1` (`U`) and ring `0` (`M`). -/
def isWrap (d : ℕ) {m : ℕ} (e : BrickVertex d m × Fin 3) : Prop :=
  e.2 = 2 ∧ ((e.1.1.val = d - 1 ∧ e.1.2.2 = true) ∨ (e.1.1.val = 0 ∧ e.1.2.2 = false))

instance instDecidablePredIsWrap (d m : ℕ) : DecidablePred (isWrap d (m := m)) := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _))

/-- A cyclic brick chain is a list of `(vertex, exitColor)` pairs where each entry steps along
its `exitColor` to the next entry's vertex (wrapping from the last entry to the first). -/
def IsCyclicBrickChain (d m : ℕ) [NeZero d] [NeZero m] (q : ZMod m)
    (L : List (BrickVertex d m × Fin 3)) : Prop :=
  ∀ p ∈ L.zip (L.rotate 1), p.2.1 = brickStep d m q p.1.1 p.1.2

/-- A Hamiltonian cycle in `B(d, m, q)` using at least one wrap-around rung (and at least one
color-`1` edge when `2 ≤ d`). -/
structure BrickCycle (d m : ℕ) [NeZero d] [NeZero m] (q : ZMod m) where
  entries : List (BrickVertex d m × Fin 3)
  nodup : (entries.map Prod.fst).Nodup
  length_eq : entries.length = 2 * d * m
  chain : IsCyclicBrickChain d m q entries
  hasWrap : ∃ e ∈ entries, isWrap d e
  hasColor1 : 2 ≤ d → ∃ e ∈ entries, e.2 = 1

/-! ### Generic cyclic chain and list helpers -/

section ChainHelpers

theorem mem_zip_rotate_iff_exists_getElem {α : Type*} {L : List α} {p : α × α} :
    p ∈ L.zip (L.rotate 1) ↔
      ∃ (i : ℕ) (hi : i < L.length),
        p = (L[i]'hi, L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hil : i < L.length := by
      simpa [List.length_zip, List.length_rotate] using hi
    refine ⟨i, hil, ?_⟩
    simp [List.getElem_zip, List.getElem_rotate]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, by simp [List.length_zip, List.length_rotate, hi], ?_⟩
    simp [List.getElem_zip, List.getElem_rotate]

theorem isCyclicBrickChain_of_forall_getElem {d m : ℕ} [NeZero d] [NeZero m] {q : ZMod m}
    {L : List (BrickVertex d m × Fin 3)}
    (h : ∀ (i : ℕ) (hi : i < L.length),
      (L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))).1 =
        brickStep d m q (L[i]'hi).1 (L[i]'hi).2) :
    IsCyclicBrickChain d m q L := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := mem_zip_rotate_iff_exists_getElem.mp hp
  exact h i hi

/-- Internal chain condition along a segment (consecutive entries only). -/
def IsBrickSeg {d m : ℕ} [NeZero d] [NeZero m] (q : ZMod m)
    (seg : List (BrickVertex d m × Fin 3)) : Prop :=
  seg.IsChain fun a b => b.1 = brickStep d m q a.1 a.2

theorem isBrickSeg_of_forall_getElem {d m : ℕ} [NeZero d] [NeZero m] {q : ZMod m}
    {seg : List (BrickVertex d m × Fin 3)}
    (h : ∀ (i : ℕ) (hi : i + 1 < seg.length),
      (seg[i + 1]'hi).1 = brickStep d m q (seg[i]'(by omega)).1 (seg[i]'(by omega)).2) :
    IsBrickSeg q seg :=
  List.isChain_iff_getElem.mpr h

theorem isCyclicBrickChain_iff_isBrickSeg_and_last {d m : ℕ} [NeZero d] [NeZero m] {q : ZMod m}
    {L : List (BrickVertex d m × Fin 3)} (hL : L ≠ []) :
    IsCyclicBrickChain d m q L ↔
      IsBrickSeg q L ∧ (L.head hL).1 = brickStep d m q (L.getLast hL).1 (L.getLast hL).2 := by
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hL
  constructor
  · intro hc
    refine ⟨List.isChain_iff_getElem.mpr fun i hi => ?_, ?_⟩
    · have := hc _ (mem_zip_rotate_iff_exists_getElem.mpr ⟨i, by omega, rfl⟩)
      simpa [Nat.mod_eq_of_lt hi] using this
    · have := hc _ (mem_zip_rotate_iff_exists_getElem.mpr ⟨L.length - 1, by omega, rfl⟩)
      have hm : ((L.length - 1) + 1) % L.length = 0 := by
        rw [Nat.sub_add_cancel hpos, Nat.mod_self]
      simpa [hm, List.head_eq_getElem_zero, List.getLast_eq_getElem] using this
  · rintro ⟨hseg, hlast⟩ p hp
    obtain ⟨i, hi, rfl⟩ := mem_zip_rotate_iff_exists_getElem.mp hp
    by_cases hi1 : i + 1 < L.length
    · have hc := (List.isChain_iff_getElem.mp hseg) i hi1
      simpa [Nat.mod_eq_of_lt hi1] using hc
    · have hieq : i = L.length - 1 := by omega
      subst hieq
      have hm : ((L.length - 1) + 1) % L.length = 0 := by
        rw [Nat.sub_add_cancel hpos, Nat.mod_self]
      simpa [hm, List.head_eq_getElem_zero, List.getLast_eq_getElem] using hlast

/-- Expanding each entry of a cyclic chain into a nonempty brick segment whose endpoints match
produces a cyclic brick chain. -/
theorem isCyclicBrickChain_flatMap {α : Type*} {d m : ℕ} [NeZero d] [NeZero m] {q : ZMod m}
    (L : List α) (nextStart : α → BrickVertex d m)
    (f : α → List (BrickVertex d m × Fin 3))
    (hf_ne : ∀ a ∈ L, f a ≠ [])
    (hf_seg : ∀ a ∈ L, IsBrickSeg q (f a))
    (hf_head : ∀ a ∈ L, (ha : f a ≠ []) → ((f a).head ha).1 = nextStart a)
    (hf_step : ∀ p ∈ L.zip (L.rotate 1), ∀ ha : f p.1 ≠ [],
      nextStart p.2 = brickStep d m q ((f p.1).getLast ha).1 ((f p.1).getLast ha).2) :
    IsCyclicBrickChain d m q (L.flatMap f) := by
  by_cases hL : L = []
  · subst hL; simp [IsCyclicBrickChain]
  have hseg_append : ∀ (M : List α), (∀ a ∈ M, f a ≠ []) → (∀ a ∈ M, IsBrickSeg q (f a)) →
      (∀ i (hi : i + 1 < M.length),
        ∀ ha : f (M[i]'(by omega)) ≠ [],
        ∀ hb : f (M[i + 1]'hi) ≠ [],
          ((f (M[i + 1]'hi)).head hb).1 =
            brickStep d m q ((f (M[i]'(by omega))).getLast ha).1
              ((f (M[i]'(by omega))).getLast ha).2) →
      IsBrickSeg q (M.flatMap f) := by
    intro M
    induction M with
    | nil => intro _ _ _; simp [IsBrickSeg]
    | cons x xs ih =>
      intro hne hseg hlink
      simp only [List.flatMap_cons]
      have hx_ne : f x ≠ [] := hne x List.mem_cons_self
      have hx_seg : IsBrickSeg q (f x) := hseg x List.mem_cons_self
      cases xs with
      | nil => simpa using hx_seg
      | cons y ys =>
        have hxs_ne : (y :: ys).flatMap f ≠ [] := by
          simp only [List.flatMap_cons, ne_eq, List.append_eq_nil_iff, not_and]
          intro h0
          exact absurd h0 (hne y (by simp))
        have hy_ne : f y ≠ [] := hne y (by simp)
        have hxs_seg : IsBrickSeg q ((y :: ys).flatMap f) := by
          apply ih (fun a ha => hne a (by simp [ha])) (fun a ha => hseg a (by simp [ha]))
          intro i hi ha hb
          exact hlink (i + 1) (by simpa using hi) ha hb
        refine hx_seg.append hxs_seg ?_
        intro u hu v hv
        rw [List.getLast?_eq_some_getLast hx_ne, Option.mem_some_iff] at hu
        rw [List.head?_eq_some_head hxs_ne, Option.mem_some_iff] at hv
        have hhead : ((y :: ys).flatMap f).head hxs_ne = (f y).head hy_ne := by
          change (f y ++ ys.flatMap f).head _ = (f y).head hy_ne
          exact List.head_append_of_ne_nil hy_ne
        rw [← hu, ← hv, hhead]
        exact hlink 0 (by simp) hx_ne hy_ne
  have hFM_ne : L.flatMap f ≠ [] := by
    rcases L with _ | ⟨a, as⟩
    · exact absurd rfl hL
    · simp only [List.flatMap_cons, ne_eq, List.append_eq_nil_iff, not_and]
      intro h0
      exact absurd h0 (hf_ne a List.mem_cons_self)
  rw [isCyclicBrickChain_iff_isBrickSeg_and_last hFM_ne]
  refine ⟨hseg_append L hf_ne hf_seg ?_, ?_⟩
  · intro i hi ha hb
    have hmem : (L[i]'(by omega), L[i + 1]'hi) ∈ L.zip (L.rotate 1) := by
      rw [mem_zip_rotate_iff_exists_getElem]
      exact ⟨i, by omega, by simp [Nat.mod_eq_of_lt hi]⟩
    rw [hf_head _ (List.getElem_mem _) hb]
    exact hf_step _ hmem ha
  · obtain ⟨a, as, rfl⟩ : ∃ a as, L = a :: as := List.exists_cons_of_ne_nil hL
    have ha_ne : f a ≠ [] := hf_ne a List.mem_cons_self
    have hhead_fm : ((a :: as).flatMap f).head hFM_ne = (f a).head ha_ne := by
      simp only [List.flatMap_cons]
      exact List.head_append_of_ne_nil ha_ne
    have hlast_ne : f ((a :: as).getLast hL) ≠ [] := hf_ne _ (List.getLast_mem hL)
    have hlast_fm : ((a :: as).flatMap f).getLast hFM_ne =
        (f ((a :: as).getLast hL)).getLast hlast_ne := by
      have hfm : (a :: as).flatMap f = (a :: as).dropLast.flatMap f ++ f ((a :: as).getLast hL) := by
        conv_lhs => rw [← List.dropLast_append_getLast hL]
        simp [List.flatMap_append]
      exact (List.getLast_congr hFM_ne (List.append_ne_nil_of_right_ne_nil _ hlast_ne) hfm).trans
        (List.getLast_append_of_ne_nil _ hlast_ne)
    rw [hhead_fm, hlast_fm, hf_head a List.mem_cons_self ha_ne]
    have hmem : ((a :: as).getLast hL, (a :: as).head hL) ∈
        (a :: as).zip ((a :: as).rotate 1) := by
      rw [mem_zip_rotate_iff_exists_getElem]
      refine ⟨(a :: as).length - 1, by simp, ?_⟩
      simp [List.head_eq_getElem_zero, List.getLast_eq_getElem]
    simpa using hf_step _ hmem hlast_ne

/-- Reversing a brick segment `seg` starting at `seg.head.1` and ending at `target` produces a
brick segment starting at `target` and ending at `seg.head.1` with the same colors. -/
def revSeg {d m : ℕ} [NeZero d] [NeZero m] (q : ZMod m) :
    List (BrickVertex d m × Fin 3) → BrickVertex d m → List (BrickVertex d m × Fin 3)
  | [], _ => []
  | [e], v => [(v, e.2)]
  | e :: e' :: rest, v => revSeg q (e' :: rest) v ++ [(e'.1, e.2)]

theorem revSeg_ne_nil {d m : ℕ} [NeZero d] [NeZero m] (q : ZMod m)
    {seg : List (BrickVertex d m × Fin 3)} (hseg : seg ≠ []) (v : BrickVertex d m) :
    revSeg q seg v ≠ [] := by
  cases seg with
  | nil => exact absurd rfl hseg
  | cons _ rest =>
    cases rest with
    | nil => simp [revSeg]
    | cons _ _ => simp [revSeg]

theorem revSeg_length {d m : ℕ} [NeZero d] [NeZero m] (q : ZMod m)
    (seg : List (BrickVertex d m × Fin 3)) (v : BrickVertex d m) :
    (revSeg q seg v).length = seg.length := by
  match seg with
  | [] => simp [revSeg]
  | [_] => simp [revSeg]
  | e :: e' :: rest =>
    simp only [revSeg, List.length_append, List.length_cons, List.length_nil]
    rw [revSeg_length q (e' :: rest) v]
    simp

theorem revSeg_head {d m : ℕ} [NeZero d] [NeZero m] (q : ZMod m)
    (seg : List (BrickVertex d m × Fin 3)) (hseg : seg ≠ []) (v : BrickVertex d m) :
    ((revSeg q seg v).head (revSeg_ne_nil q hseg v)).1 = v := by
  match seg with
  | [] => exact absurd rfl hseg
  | [_] => simp [revSeg]
  | e :: e' :: rest =>
    simp only [revSeg]
    rw [List.head_append_of_ne_nil (revSeg_ne_nil q (by simp) v)]
    exact revSeg_head q (e' :: rest) (by simp) v

theorem revSeg_getLast_step {d m : ℕ} [NeZero d] [NeZero m] (q : ZMod m)
    (seg : List (BrickVertex d m × Fin 3)) (hseg : seg ≠ []) (v : BrickVertex d m)
    (hchain : IsBrickSeg q seg)
    (hstep : v = brickStep d m q (seg.getLast hseg).1 (seg.getLast hseg).2) :
    (seg.head hseg).1 =
      brickStep d m q ((revSeg q seg v).getLast (revSeg_ne_nil q hseg v)).1
        ((revSeg q seg v).getLast (revSeg_ne_nil q hseg v)).2 := by
  match seg with
  | [] => exact absurd rfl hseg
  | [e] =>
    simp only [List.head_cons, List.getLast_singleton] at hstep ⊢
    simp only [revSeg, List.getLast_singleton]
    rw [hstep, brickStep_involutive]
  | e :: e' :: rest =>
    simp only [revSeg, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast_singleton, List.head_cons]
    have hc := (List.isChain_cons_cons.mp hchain).1
    rw [hc, brickStep_involutive]

theorem isBrickSeg_revSeg {d m : ℕ} [NeZero d] [NeZero m] (q : ZMod m)
    (seg : List (BrickVertex d m × Fin 3)) (v : BrickVertex d m)
    (hchain : IsBrickSeg q seg)
    (hstep : ∀ hne : seg ≠ [], v = brickStep d m q (seg.getLast hne).1 (seg.getLast hne).2) :
    IsBrickSeg q (revSeg q seg v) := by
  match seg with
  | [] => simp [revSeg, IsBrickSeg]
  | [_] => simp [revSeg, IsBrickSeg]
  | e :: e' :: rest =>
    have hch := List.isChain_cons_cons.mp hchain
    have ih : IsBrickSeg q (revSeg q (e' :: rest) v) :=
      isBrickSeg_revSeg q (e' :: rest) v hch.2 (fun _ => hstep (by simp))
    simp only [revSeg]
    refine ih.append (List.isChain_singleton _) ?_
    intro u hu w hw
    have hne' : revSeg q (e' :: rest) v ≠ [] := revSeg_ne_nil q (by simp) v
    rw [List.getLast?_eq_some_getLast hne', Option.mem_some_iff] at hu
    simp only [List.head?_cons, Option.mem_some_iff] at hw
    rw [← hu, ← hw]
    exact revSeg_getLast_step q (e' :: rest) (by simp) v hch.2 (hstep (by simp))

theorem map_fst_revSeg_perm {d m : ℕ} [NeZero d] [NeZero m] (q : ZMod m)
    (seg : List (BrickVertex d m × Fin 3)) (hseg : seg ≠ []) (v : BrickVertex d m) :
    List.Perm ((revSeg q seg v).map Prod.fst) (v :: seg.tail.map Prod.fst) := by
  match seg with
  | [] => exact absurd rfl hseg
  | [_] => simp [revSeg]
  | e :: e' :: rest =>
    have ih := map_fst_revSeg_perm q (e' :: rest) (by simp) v
    simp only [revSeg, List.map_append, List.map_cons, List.map_nil, List.tail_cons]
    refine (List.Perm.append_right [e'.1] ih).trans ?_
    rw [List.cons_append]
    exact List.Perm.cons v (List.perm_append_singleton e'.1 (rest.map Prod.fst))

theorem exists_mem_color_revSeg_iff {d m : ℕ} [NeZero d] [NeZero m] (q : ZMod m)
    (seg : List (BrickVertex d m × Fin 3)) (v : BrickVertex d m) (c : Fin 3) :
    (∃ e ∈ revSeg q seg v, e.2 = c) ↔ (∃ e ∈ seg, e.2 = c) := by
  match seg with
  | [] => simp [revSeg]
  | [_] => simp [revSeg]
  | e :: e' :: rest =>
    have ih := exists_mem_color_revSeg_iff q (e' :: rest) v c
    simp only [revSeg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨x, hx | rfl, hxc⟩
      · obtain ⟨y, hy, rfl⟩ := ih.mp ⟨x, hx, hxc⟩
        exact ⟨y, Or.inr (List.mem_cons.mp hy), rfl⟩
      · exact ⟨e, Or.inl rfl, hxc⟩
    · rintro ⟨x, rfl | hx, hxc⟩
      · exact ⟨(e'.1, x.2), Or.inr rfl, hxc⟩
      · obtain ⟨y, hy, hyc⟩ := ih.mpr ⟨x, List.mem_cons.mpr hx, hxc⟩
        exact ⟨y, Or.inl hy, hyc⟩

/-- If a list `L` on a finite type covers every element and has length equal to `Fintype.card α`,
then `L.Nodup`. -/
theorem nodup_of_forall_mem_of_length_eq {α : Type*} [Fintype α] [DecidableEq α]
    {L : List α} (hmem : ∀ a : α, a ∈ L) (hlen : L.length = Fintype.card α) : L.Nodup := by
  change (L : Multiset α).Nodup
  rw [← Multiset.toFinset_card_eq_card_iff_nodup]
  apply le_antisymm L.toFinset_card_le
  have huniv : L.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun a =>
    List.mem_toFinset.mpr (hmem a)
  change L.length ≤ L.toFinset.card
  rw [huniv, Finset.card_univ, hlen]

end ChainHelpers

/-! ### Case 0: `m = 1` -/

section CaseZero

/-- Explicit Hamiltonian cycle in `B(d, 1, q)` (`1 ≤ d`). -/
def brickCycleMOne (d : ℕ) [NeZero d] (q : ZMod 1) : BrickCycle d 1 q where
  entries := (List.finRange d).flatMap fun k =>
    [((k, 0, false), if k.val = 0 then (1 : Fin 3) else 0), ((k, 0, true), 2)]
  nodup := by
    have hmap : ((List.finRange d).flatMap fun k : Fin d =>
        [((k, (0 : ZMod 1), false), if k.val = 0 then (1 : Fin 3) else 0),
         ((k, 0, true), 2)]).map Prod.fst =
        (List.finRange d).flatMap fun k : Fin d => [(k, (0 : ZMod 1), false), (k, 0, true)] := by
      simp [List.map_flatMap]
    rw [hmap, List.nodup_flatMap]
    refine ⟨fun k _ => by simp, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij x hx hy
    simp only [List.length_finRange] at hi hj
    simp only [List.getElem_finRange, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with hy | hy
    · exact absurd (congrArg (Fin.val ∘ Prod.fst) hy) (by simp; omega)
    · simp at hy
    · simp at hy
    · exact absurd (congrArg (Fin.val ∘ Prod.fst) hy) (by simp; omega)
  length_eq := by
    simp [List.length_flatMap, List.map_const', mul_comm]
  chain := by
    let f : Fin d → List (BrickVertex d 1 × Fin 3) := fun k =>
      [((k, 0, false), if k.val = 0 then (1 : Fin 3) else 0), ((k, 0, true), 2)]
    have hlast_f : ∀ (k : Fin d) (hk : f k ≠ []), (f k).getLast hk = ((k, 0, true), 2) :=
      fun _ _ => rfl
    refine isCyclicBrickChain_flatMap (List.finRange d) (fun k => (k, 0, false)) f
      (fun k _ => by simp [f]) (fun k _ => ?_) (fun k _ _ => rfl)
      (fun p hp ha => ?_)
    · dsimp only [IsBrickSeg, f]
      rw [List.isChain_cons_cons]
      refine ⟨?_, List.isChain_singleton _⟩
      by_cases hk0 : k.val = 0 <;> simp [hk0, brickStep, Subsingleton.elim (0 - 1 : ZMod 1) 0]
    · obtain ⟨i, hi, hp_eq⟩ := mem_zip_rotate_iff_exists_getElem.mp hp
      simp only [List.length_finRange] at hi
      have hp1 : p.1 = ⟨i, hi⟩ := by simpa using congrArg Prod.fst hp_eq
      have hp2 : p.2 = ⟨(i + 1) % d, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne d))⟩ := by
        simpa using congrArg Prod.snd hp_eq
      rw [hlast_f p.1 ha, hp1, hp2]
      simp only [brickStep]
      by_cases hi1 : i + 1 < d
      · simp [hi1, Nat.mod_eq_of_lt hi1]
      · have hid : i = d - 1 := by omega
        have hm : (i + 1) % d = 0 := by
          rw [hid, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne d)), Nat.mod_self]
        simp [hi1, hm, Subsingleton.elim (0 + q : ZMod 1) 0]
  hasWrap := by
    have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    refine ⟨((⟨d - 1, by omega⟩, 0, true), 2), ?_, rfl, Or.inl ⟨rfl, rfl⟩⟩
    rw [List.mem_flatMap]
    exact ⟨⟨d - 1, by omega⟩, List.mem_finRange _, by simp⟩
  hasColor1 := by
    intro _
    have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    refine ⟨((⟨0, hd⟩, 0, false), 1), ?_, rfl⟩
    rw [List.mem_flatMap]
    exact ⟨⟨0, hd⟩, List.mem_finRange _, by simp⟩

end CaseZero

/-! ### Case 1: `d` even (`d = 2 * k`, `1 ≤ k`) -/

section CaseEven

theorem zmod_eq_zero_of_abs_lt {m g : ℕ} (hgm : g ∣ m) (a : ℤ)
    (b : ℤ) (hb : b.natAbs < g) (heq : ((a : ZMod m) * (g : ZMod m)) = (b : ZMod m)) :
    b = 0 := by
  have hg : 0 < g := by omega
  have hsub : ((a * (g : ℤ) - b : ℤ) : ZMod m) = 0 := by
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_eq_zero]
    exact heq
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
  obtain ⟨k, hk⟩ := hsub
  obtain ⟨r, rfl⟩ := hgm
  have hgb : (g : ℤ) ∣ b := by
    refine ⟨a - k * (r : ℤ), ?_⟩
    have : (a * (g : ℤ) - b) = (g : ℤ) * (k * (r : ℤ)) := by
      rw [hk]; push_cast; ring
    linarith
  obtain ⟨q, rfl⟩ := hgb
  have hq : q.natAbs * g < g := by
    rwa [Int.natAbs_mul, Int.natAbs_natCast, mul_comm] at hb
  have hq0 : q.natAbs = 0 := by
    rcases Nat.eq_zero_or_pos q.natAbs with h0 | hpos
    · exact h0
    · exfalso
      have : g ≤ q.natAbs * g := Nat.le_mul_of_pos_left g hpos
      omega
  have hq0' : q = 0 := Int.natAbs_eq_zero.mp hq0
  simp [hq0']

private theorem nat_div_mod_four (b c q r₁ r₂ r₃ n : ℕ) (hb : 0 < b) (hc : 0 < c)
    (hr₁ : r₁ < b) (hr₂ : r₂ < c) (hr₃ : r₃ < 2)
    (hn : n = ((q * c + r₂) * b + r₁) * 2 + r₃) :
    n % 2 = r₃ ∧ (n / 2) % b = r₁ ∧ ((n / 2) / b) % c = r₂ ∧ ((n / 2) / b) / c = q := by
  have h1 : n / 2 = (q * c + r₂) * b + r₁ := by omega
  have h2 : n % 2 = r₃ := by omega
  have h3 : (n / 2) % b = r₁ := by
    rw [h1, mul_comm _ b, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁]
  have h4 : (n / 2) / b = q * c + r₂ := by
    rw [h1, mul_comm _ b, Nat.mul_add_div hb, Nat.div_eq_of_lt hr₁, add_zero]
  have h5 : ((n / 2) / b) % c = r₂ := by
    rw [h4, mul_comm q c, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₂]
  have h6 : ((n / 2) / b) / c = q := by
    rw [h4, mul_comm q c, Nat.mul_add_div hc, Nat.div_eq_of_lt hr₂, add_zero]
  exact ⟨h2, h3, h5, h6⟩

theorem eq_of_nat_mul_u_g_eq_zero {m r g u a b : ℕ} (hg : 0 < g) (hrg : r * g = m)
    (hcop : Nat.Coprime r u) (ha : a < r) (hb : b < r)
    (heq : (a : ZMod m) * ((u : ZMod m) * (g : ZMod m)) =
      (b : ZMod m) * ((u : ZMod m) * (g : ZMod m))) : a = b := by
  have cancel_le : ∀ {x y : ℕ}, x ≤ y → x < r → y < r →
      (x : ZMod m) * ((u : ZMod m) * (g : ZMod m)) =
      (y : ZMod m) * ((u : ZMod m) * (g : ZMod m)) → x = y := by
    intro x y hxy _ hy hmul
    have hz : (((y - x) * u * g : ℕ) : ZMod m) = 0 := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hxy]
      linear_combination -hmul
    rw [ZMod.natCast_eq_zero_iff] at hz
    have hdvd : r * g ∣ (y - x) * u * g := hrg ▸ hz
    have hdu : r ∣ (y - x) * u := Nat.dvd_of_mul_dvd_mul_right hg hdvd
    have hdr : r ∣ y - x := hcop.dvd_of_dvd_mul_right hdu
    have hsub0 : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdr (by omega)
    omega
  rcases le_total a b with hab | hba
  · exact cancel_le hab ha hb heq
  · exact (cancel_le hba hb ha heq.symm).symm

/-- Position coordinate helper for Case 1 (`d = 2 * k`). -/
def evenPos (k m g : ℕ) (s : ZMod m) (p i t : ℕ) (b : Bool) : ZMod m :=
  let j0 : ZMod m := (p : ZMod m) * s
  if i < k then
    j0 + (i : ZMod m) * ((g : ZMod m) - 1) + (t : ZMod m)
  else
    let jBase : ZMod m := j0 + (k : ZMod m) * ((g : ZMod m) - 1) - ((i - k : ℕ) : ZMod m) * (g : ZMod m)
    if b then jBase - (t : ZMod m) - 1 else jBase - (t : ZMod m)

/-- Exit color helper for Case 1 (`d = 2 * k`). -/
def evenColor (k g i t : ℕ) (b : Bool) : Fin 3 :=
  if i < k then if b then (if t + 1 < g then 1 else 2) else 0
  else if b then (if t + 1 < g then 0 else 2) else 1

/-- Entry helper for Case 1 (`d = 2 * k`, `k ≥ 1`). -/
def evenEntry (k m g : ℕ) (s : ZMod m) (p i t : ℕ) (b : Bool) (hi : i < 2 * k) :
    BrickVertex (2 * k) m × Fin 3 :=
  ((⟨i, hi⟩, evenPos k m g s p i t b, b), evenColor k g i t b)

theorem evenEntry_decode_inj (k m g r u : ℕ) (hk : 0 < k) (hg : 0 < g) (_hr : 0 < r)
    (hrg : r * g = m) (hcop : Nat.Coprime r u) (s : ZMod m) (hs : ((u * g : ℕ) : ZMod m) = s) :
    Function.Injective fun idx : Fin (r * (2 * k) * (2 * g)) =>
      (evenEntry k m g s ((idx.val / 2 / g) / (2 * k)) ((idx.val / 2 / g) % (2 * k))
        ((idx.val / 2) % g) (decide (idx.val % 2 = 1)) (Nat.mod_lt _ (by omega))).1 := by
  intro idx₁ idx₂ heq
  set idx1_1 := idx₁.val / 2
  set idx1_2 := idx₂.val / 2
  set idx2_1 := idx1_1 / g
  set idx2_2 := idx1_2 / g
  set i₁ := idx2_1 % (2 * k)
  set i₂ := idx2_2 % (2 * k)
  set p₁ := idx2_1 / (2 * k)
  set p₂ := idx2_2 / (2 * k)
  set t₁ := idx1_1 % g
  set t₂ := idx1_2 % g
  set b₁ := decide (idx₁.val % 2 = 1)
  set b₂ := decide (idx₂.val % 2 = 1)
  have hb_eq : b₁ = b₂ := congrArg (Prod.snd ∘ Prod.snd) heq
  have hi_eq : i₁ = i₂ := congrArg (Fin.val ∘ Prod.fst) heq
  have hj_eq : evenPos k m g s p₁ i₁ t₁ b₁ = evenPos k m g s p₂ i₂ t₂ b₂ :=
    congrArg (Prod.fst ∘ Prod.snd) heq
  rw [hi_eq, hb_eq] at hj_eq
  have hp1_lt : p₁ < r := by
    have h1 : idx1_1 < r * (2 * k) * g := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith [idx₁.isLt]
    have h2 : idx2_1 < r * (2 * k) := by
      rw [Nat.div_lt_iff_lt_mul hg]; exact h1
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm (2 * k) r])
  have hp2_lt : p₂ < r := by
    have h1 : idx1_2 < r * (2 * k) * g := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith [idx₂.isLt]
    have h2 : idx2_2 < r * (2 * k) := by
      rw [Nat.div_lt_iff_lt_mul hg]; exact h1
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm (2 * k) r])
  have ht1_lt : t₁ < g := Nat.mod_lt _ hg
  have ht2_lt : t₂ < g := Nat.mod_lt _ hg
  have hgm : g ∣ m := ⟨r, by rw [← hrg, mul_comm]⟩
  have hs' : s = (u : ZMod m) * (g : ZMod m) := by simpa [Nat.cast_mul] using hs.symm
  have hpt : p₁ = p₂ ∧ t₁ = t₂ := by
    have hp1s : (((p₁ : ℤ) * (u : ℤ) : ℤ) : ZMod m) * (g : ZMod m) = (p₁ : ZMod m) * s := by
      rw [hs']; simp [mul_assoc]
    have hp2s : (((p₂ : ℤ) * (u : ℤ) : ℤ) : ZMod m) * (g : ZMod m) = (p₂ : ZMod m) * s := by
      rw [hs']; simp [mul_assoc]
    by_cases hik : i₂ < k
    · simp only [evenPos, hik, ↓reduceIte] at hj_eq
      have hdiff : ((((p₁ : ℤ) - (p₂ : ℤ)) * (u : ℤ) : ℤ) : ZMod m) * (g : ZMod m) =
          (((t₂ : ℤ) - (t₁ : ℤ) : ℤ) : ZMod m) := by
        have hsum : (p₁ : ZMod m) * s + (t₁ : ZMod m) = (p₂ : ZMod m) * s + (t₂ : ZMod m) := by
          linear_combination hj_eq
        rw [← hp1s, ← hp2s] at hsum
        push_cast at hsum ⊢
        linear_combination hsum
      have ht_eq0 : (t₂ : ℤ) - (t₁ : ℤ) = 0 :=
        zmod_eq_zero_of_abs_lt hgm ((p₁ - p₂) * u) _ (by omega) hdiff
      have ht_eq : t₁ = t₂ := by omega
      have hmul_eq : (p₁ : ZMod m) * ((u : ZMod m) * (g : ZMod m)) =
          (p₂ : ZMod m) * ((u : ZMod m) * (g : ZMod m)) := by
        rw [← hs']
        have ht' : (t₁ : ZMod m) = (t₂ : ZMod m) := by rw [ht_eq]
        linear_combination hj_eq - ht'
      exact ⟨eq_of_nat_mul_u_g_eq_zero hg hrg hcop hp1_lt hp2_lt hmul_eq, ht_eq⟩
    · simp only [evenPos, hik, ↓reduceIte] at hj_eq
      have hsub : ((p₁ : ZMod m) * s - (t₁ : ZMod m)) = ((p₂ : ZMod m) * s - (t₂ : ZMod m)) := by
        by_cases hb2 : b₂ = true
        · simp only [hb2, ↓reduceIte] at hj_eq; linear_combination hj_eq
        · have hb2' : b₂ = false := Bool.eq_false_iff.mpr hb2
          simp only [hb2', Bool.false_eq_true, ↓reduceIte] at hj_eq; linear_combination hj_eq
      have hdiff : ((((p₁ : ℤ) - (p₂ : ℤ)) * (u : ℤ) : ℤ) : ZMod m) * (g : ZMod m) =
          (((t₁ : ℤ) - (t₂ : ℤ) : ℤ) : ZMod m) := by
        have hsum := hsub
        rw [← hp1s, ← hp2s] at hsum
        push_cast at hsum ⊢
        linear_combination hsum
      have ht_eq0 : (t₁ : ℤ) - (t₂ : ℤ) = 0 :=
        zmod_eq_zero_of_abs_lt hgm ((p₁ - p₂) * u) _ (by omega) hdiff
      have ht_eq : t₁ = t₂ := by omega
      have hmul_eq : (p₁ : ZMod m) * ((u : ZMod m) * (g : ZMod m)) =
          (p₂ : ZMod m) * ((u : ZMod m) * (g : ZMod m)) := by
        rw [← hs']
        have ht' : (t₁ : ZMod m) = (t₂ : ZMod m) := by rw [ht_eq]
        linear_combination hsub + ht'
      exact ⟨eq_of_nat_mul_u_g_eq_zero hg hrg hcop hp1_lt hp2_lt hmul_eq, ht_eq⟩
  have hmod2 : idx₁.val % 2 = idx₂.val % 2 := by
    rcases Nat.mod_two_eq_zero_or_one idx₁.val with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one idx₂.val with h' | h' <;> simp_all [b₁, b₂]
  have hdiv2 : idx2_1 = idx2_2 := by
    rw [← Nat.div_add_mod idx2_1 (2 * k), ← Nat.div_add_mod idx2_2 (2 * k)]
    change (2 * k) * p₁ + i₁ = (2 * k) * p₂ + i₂
    rw [hpt.1, hi_eq]
  have hdiv1 : idx1_1 = idx1_2 := by
    rw [← Nat.div_add_mod idx1_1 g, ← Nat.div_add_mod idx1_2 g]
    change g * idx2_1 + t₁ = g * idx2_2 + t₂
    rw [hdiv2, hpt.2]
  apply Fin.ext
  rw [← Nat.div_add_mod idx₁.val 2, ← Nat.div_add_mod idx₂.val 2]
  change 2 * idx1_1 + idx₁.val % 2 = 2 * idx1_2 + idx₂.val % 2
  rw [hdiv1, hmod2]

private theorem evenEntry_step_end_F {k m g : ℕ} [NeZero k] [NeZero m] (q : ZMod m)
    {p i t : ℕ} (hik : i < k) (hi1 : i + 1 < 2 * k) (ht : t + 1 = g) :
    (evenEntry k m g (q - (k : ZMod m)) p (i + 1) 0 false hi1).1 =
      brickStep (2 * k) m q (evenEntry k m g (q - (k : ZMod m)) p i t true (by omega)).1
        (evenEntry k m g (q - (k : ZMod m)) p i t true (by omega)).2 := by
  have hntg : ¬ t + 1 < g := by omega
  have hgt : (t : ZMod m) + 1 = (g : ZMod m) := by
    rw [← Nat.cast_one (R := ZMod m), ← Nat.cast_add, ht]
  by_cases hi1k : i + 1 < k
  · simp only [evenEntry, evenPos, evenColor, hik, hi1k, hntg, ↓reduceIte, brickStep, hi1,
      ↓reduceDIte, Prod.mk.injEq, true_and, and_true]
    push_cast; linear_combination -hgt
  · have hik_eq : i + 1 = k := by omega
    simp only [evenEntry, evenPos, evenColor, hik, hi1k, hntg, ↓reduceIte, brickStep, hi1,
      ↓reduceDIte, Bool.false_eq_true, Prod.mk.injEq, true_and, and_true]
    have hi_cast : (i : ZMod m) + 1 = (k : ZMod m) := by
      rw [← Nat.cast_one (R := ZMod m), ← Nat.cast_add, hik_eq]
    have hik_sub : i + 1 - k = 0 := by omega
    rw [hik_sub, Nat.cast_zero, zero_mul, sub_zero]
    linear_combination -hgt - ((g : ZMod m) - 1) * hi_cast

private theorem evenEntry_step_end_B {k m g : ℕ} [NeZero k] [NeZero m] (q : ZMod m)
    {p i t : ℕ} (hik : ¬ i < k) (hi : i < 2 * k) (hi1 : i + 1 < 2 * k) (ht : t + 1 = g) :
    (evenEntry k m g (q - (k : ZMod m)) p (i + 1) 0 false hi1).1 =
      brickStep (2 * k) m q (evenEntry k m g (q - (k : ZMod m)) p i t true hi).1
        (evenEntry k m g (q - (k : ZMod m)) p i t true hi).2 := by
  have hntg : ¬ t + 1 < g := by omega
  have hgt : (t : ZMod m) + 1 = (g : ZMod m) := by
    rw [← Nat.cast_one (R := ZMod m), ← Nat.cast_add, ht]
  have hi1_nlt : ¬ i + 1 < k := by omega
  simp only [evenEntry, evenPos, evenColor, hik, hi1_nlt, hntg, ↓reduceIte, brickStep, hi1,
    ↓reduceDIte, Bool.false_eq_true, Prod.mk.injEq, true_and, and_true]
  have hsub : ((i + 1 - k : ℕ) : ZMod m) = ((i - k : ℕ) : ZMod m) + 1 := by
    have : i + 1 - k = (i - k) + 1 := by omega
    rw [this, Nat.cast_add, Nat.cast_one]
  rw [hsub]
  linear_combination hgt

private theorem evenEntry_step_wrap {k m g r : ℕ} [NeZero k] [NeZero m] (q : ZMod m)
    (hrs : (r : ZMod m) * (q - (k : ZMod m)) = 0)
    {p i t : ℕ} (hi : i = 2 * k - 1) (ht : t + 1 = g) (hp : p < r) :
    let p' := if p + 1 < r then p + 1 else 0
    (evenEntry k m g (q - (k : ZMod m)) p' 0 0 false (by have := Nat.pos_of_ne_zero (NeZero.ne k); omega)).1 =
      brickStep (2 * k) m q
        (evenEntry k m g (q - (k : ZMod m)) p i t true (by have := Nat.pos_of_ne_zero (NeZero.ne k); omega)).1
        (evenEntry k m g (q - (k : ZMod m)) p i t true (by have := Nat.pos_of_ne_zero (NeZero.ne k); omega)).2 := by
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hi_nlt : ¬ i < k := by omega
  have hntg : ¬ t + 1 < g := by omega
  have hni1 : ¬ i + 1 < 2 * k := by omega
  have hgt : (t : ZMod m) + 1 = (g : ZMod m) := by
    rw [← Nat.cast_one (R := ZMod m), ← Nat.cast_add, ht]
  have hsub : ((i - k : ℕ) : ZMod m) + 1 = (k : ZMod m) := by
    have : (i - k) + 1 = k := by omega
    rw [← Nat.cast_one (R := ZMod m), ← Nat.cast_add, this]
  dsimp only
  split_ifs with hpr
  · simp only [evenEntry, evenPos, evenColor, hk_pos, hi_nlt, hntg, hni1, ↓reduceIte,
      ↓reduceDIte, brickStep, Prod.mk.injEq, true_and, and_true]
    push_cast; linear_combination hgt + (g : ZMod m) * hsub
  · have hp_eq : p + 1 = r := by omega
    have hp1s : ((p : ZMod m) + 1) * (q - (k : ZMod m)) = 0 := by
      have : ((p + 1 : ℕ) : ZMod m) = (r : ZMod m) := by rw [hp_eq]
      rw [← Nat.cast_one (R := ZMod m), ← Nat.cast_add, this, hrs]
    simp only [evenEntry, evenPos, evenColor, hk_pos, hi_nlt, hntg, hni1, ↓reduceIte,
      ↓reduceDIte, brickStep, Prod.mk.injEq, true_and, and_true]
    push_cast; linear_combination -hp1s + hgt + (g : ZMod m) * hsub

/-- Explicit Hamiltonian cycle in `B(2 * k, m, q)` (`1 ≤ k`, `1 ≤ m`). -/
def brickCycleEven (k m : ℕ) [NeZero k] [NeZero m] (q : ZMod m) :
    BrickCycle (2 * k) m q :=
  let s : ZMod m := q - (k : ZMod m)
  let g : ℕ := if s.val = 0 then m else Nat.gcd m s.val
  let r : ℕ := m / g
  let u : ℕ := s.val / g
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hg_pos : 0 < g := by
    dsimp [g]; split_ifs with hs0
    · exact hm_pos
    · exact Nat.gcd_pos_of_pos_left s.val hm_pos
  have hgm : g ∣ m := by
    dsimp [g]; split_ifs
    · exact dvd_refl m
    · exact Nat.gcd_dvd_left m s.val
  have hgs : g ∣ s.val := by
    dsimp [g]; split_ifs with hs0
    · simp [hs0]
    · exact Nat.gcd_dvd_right m s.val
  have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd hm_pos hgm) hg_pos
  have hrg : r * g = m := Nat.div_mul_cancel hgm
  have hug : u * g = s.val := Nat.div_mul_cancel hgs
  have hcop : Nat.Coprime r u := by
    dsimp [r, u, g]
    split_ifs with hs0
    · simp [Nat.div_self hm_pos, hs0]
    · have hg0 : 0 < Nat.gcd m s.val := Nat.gcd_pos_of_pos_left s.val hm_pos
      exact Nat.coprime_div_gcd_div_gcd hg0
  have hs_eq : ((u * g : ℕ) : ZMod m) = s := by
    rw [hug, ZMod.natCast_zmod_val]
  let N := r * (2 * k) * (2 * g)
  have hN : N = 2 * (2 * k) * m := by
    dsimp [N]
    calc r * (2 * k) * (2 * g) = 2 * (2 * k) * (r * g) := by ring
      _ = 2 * (2 * k) * m := by rw [hrg]
  let f : Fin N → BrickVertex (2 * k) m × Fin 3 := fun idx =>
    evenEntry k m g s ((idx.val / 2 / g) / (2 * k)) ((idx.val / 2 / g) % (2 * k))
      ((idx.val / 2) % g) (decide (idx.val % 2 = 1)) (Nat.mod_lt _ (by omega))
  { entries := List.ofFn f
    nodup := by
      rw [List.map_ofFn, List.nodup_ofFn]
      exact evenEntry_decode_inj k m g r u hk_pos hg_pos hr_pos hrg hcop s hs_eq
    length_eq := by simp [hN]
    chain := by
      refine isCyclicBrickChain_of_forall_getElem fun n hn => ?_
      simp only [List.length_ofFn, List.getElem_ofFn] at hn ⊢
      set n' := (n + 1) % N
      set idx1 := n / 2
      set idx2 := idx1 / g
      set i := idx2 % (2 * k)
      set p := idx2 / (2 * k)
      set t := idx1 % g
      have ht_lt : t < g := Nat.mod_lt _ hg_pos
      have hi_lt : i < 2 * k := Nat.mod_lt _ (by omega)
      have hN_mul : N = (r * (2 * k) * g) * 2 := by dsimp [N]; ring
      have hn_mul : n < (r * (2 * k) * g) * 2 := hN_mul ▸ hn
      have h1_lt : idx1 < r * (2 * k) * g := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hn_mul
      have h2_lt : idx2 < r * (2 * k) := by
        rw [Nat.div_lt_iff_lt_mul hg_pos]; exact h1_lt
      have hp_lt : p < r := Nat.div_lt_of_lt_mul (by rwa [mul_comm (2 * k) r])
      have hdiv_g : idx1 = idx2 * g + t := by
        have := Nat.div_add_mod idx1 g; rw [mul_comm] at this; exact this.symm
      have hdiv_k : idx2 = p * (2 * k) + i := by
        have := Nat.div_add_mod idx2 (2 * k); rw [mul_comm] at this; exact this.symm
      have hn_eq : n = ((p * (2 * k) + i) * g + t) * 2 + n % 2 := by
        rw [← hdiv_k, ← hdiv_g]; have := Nat.div_add_mod n 2; omega
      change (f ⟨n', Nat.mod_lt _ (by positivity)⟩).1 =
        brickStep (2 * k) m q (f ⟨n, hn⟩).1 (f ⟨n, hn⟩).2
      dsimp only [f]
      change (evenEntry k m g s (n' / 2 / g / (2 * k)) (n' / 2 / g % (2 * k)) (n' / 2 % g)
          (decide (n' % 2 = 1)) _).1 =
        brickStep (2 * k) m q (evenEntry k m g s p i t (decide (n % 2 = 1)) hi_lt).1
          (evenEntry k m g s p i t (decide (n % 2 = 1)) hi_lt).2
      rcases Nat.mod_two_eq_zero_or_one n with hb0 | hb1
      · have hn'_eq : n' = ((p * (2 * k) + i) * g + t) * 2 + 1 := by
          have hlt : n + 1 < N := by omega
          rw [show n' = n + 1 from Nat.mod_eq_of_lt hlt]; omega
        obtain ⟨hm, ht', hi', hp'⟩ := nat_div_mod_four g (2 * k) p t i 1 n' hg_pos (by omega)
          ht_lt hi_lt (by omega) hn'_eq
        simp only [hb0, hm, decide_true, ht', hi', hp']
        by_cases hik : i < k
        · simp [evenEntry, evenPos, evenColor, hik, brickStep]
        · simp [evenEntry, evenPos, evenColor, hik, brickStep]
      · by_cases htg : t + 1 < g
        · have hn'_eq : n' = ((p * (2 * k) + i) * g + (t + 1)) * 2 + 0 := by
            have hlt_idx : (p * (2 * k) + i) * g + (t + 1) < r * (2 * k) * g := by
              rw [← hdiv_k]
              calc idx2 * g + (t + 1) < idx2 * g + g := by omega
                _ = (idx2 + 1) * g := by ring
                _ ≤ (r * (2 * k)) * g := Nat.mul_le_mul_right g h2_lt
            have hlt : n + 1 < N := by rw [hn_eq, hb1, hN_mul]; omega
            rw [show n' = n + 1 from Nat.mod_eq_of_lt hlt]; omega
          obtain ⟨hm, ht', hi', hp'⟩ := nat_div_mod_four g (2 * k) p (t + 1) i 0 n' hg_pos
            (by omega) htg hi_lt (by omega) hn'_eq
          simp only [hb1, decide_true, hm, ht', hi', hp']
          by_cases hik : i < k
          · simp only [evenEntry, evenPos, evenColor, hik, ↓reduceIte, htg, brickStep]
            refine Prod.ext rfl (Prod.ext ?_ rfl)
            push_cast; ring
          · simp only [evenEntry, evenPos, evenColor, hik, ↓reduceIte, htg, brickStep]
            refine Prod.ext rfl (Prod.ext ?_ rfl)
            push_cast; ring
        · have ht_eq : t + 1 = g := by omega
          by_cases hik1 : i + 1 < 2 * k
          · have hn_step : n + 1 = ((p * (2 * k) + (i + 1)) * g + 0) * 2 + 0 := by
              calc n + 1 = ((p * (2 * k) + i) * g + t) * 2 + 1 + 1 := by rw [hn_eq, hb1]
                _ = ((p * (2 * k) + i) * g + (t + 1)) * 2 := by ring
                _ = ((p * (2 * k) + i) * g + g) * 2 := by rw [ht_eq]
                _ = ((p * (2 * k) + (i + 1)) * g + 0) * 2 + 0 := by ring
            have hn'_eq : n' = ((p * (2 * k) + (i + 1)) * g + 0) * 2 + 0 := by
              have hlt : n + 1 < N := by
                have hpi : p * (2 * k) + (i + 1) < r * (2 * k) := by
                  calc p * (2 * k) + (i + 1) < p * (2 * k) + 2 * k := by omega
                    _ = (p + 1) * (2 * k) := by ring
                    _ ≤ r * (2 * k) := Nat.mul_le_mul_right (2 * k) hp_lt
                have hg1 : (p * (2 * k) + (i + 1)) * g < r * (2 * k) * g :=
                  Nat.mul_lt_mul_of_pos_right hpi hg_pos
                rw [hn_step, hN_mul]; omega
              rw [show n' = n + 1 from Nat.mod_eq_of_lt hlt]
              exact hn_step
            obtain ⟨hm, ht', hi', hp'⟩ := nat_div_mod_four g (2 * k) p 0 (i + 1) 0 n' hg_pos
              (by omega) hg_pos hik1 (by omega) hn'_eq
            simp only [hb1, decide_true, hm, ht', hi', hp']
            by_cases hik : i < k
            · exact evenEntry_step_end_F q hik hik1 ht_eq
            · exact evenEntry_step_end_B q hik hi_lt hik1 ht_eq
          · have hi_eq : i = 2 * k - 1 := by omega
            have hrs : ((r : ZMod m) * s) = 0 := by
              rw [← hs_eq]
              calc (r : ZMod m) * ((u * g : ℕ) : ZMod m)
                  = ((r * g : ℕ) : ZMod m) * (u : ZMod m) := by push_cast; ring
                _ = 0 := by rw [hrg, ZMod.natCast_self, zero_mul]
            by_cases hpr : p + 1 < r
            · have hn_step : n + 1 = (((p + 1) * (2 * k) + 0) * g + 0) * 2 + 0 := by
                have h2 : p * (2 * k) + (2 * k - 1) + 1 = (p + 1) * (2 * k) := by
                  calc p * (2 * k) + (2 * k - 1) + 1 = p * (2 * k) + 2 * k := by omega
                    _ = (p + 1) * (2 * k) := by ring
                calc n + 1 = ((p * (2 * k) + (2 * k - 1)) * g + (g - 1)) * 2 + 1 + 1 := by
                      rw [hn_eq, hb1, hi_eq, show t = g - 1 by omega]
                  _ = ((p * (2 * k) + (2 * k - 1)) * g + ((g - 1) + 1)) * 2 := by ring
                  _ = ((p * (2 * k) + (2 * k - 1)) * g + g) * 2 := by
                      rw [show (g - 1) + 1 = g by omega]
                  _ = ((p * (2 * k) + (2 * k - 1) + 1) * g) * 2 := by ring
                  _ = (((p + 1) * (2 * k) + 0) * g + 0) * 2 + 0 := by rw [h2]; ring
              have hn'_eq : n' = (((p + 1) * (2 * k) + 0) * g + 0) * 2 + 0 := by
                have hlt : n + 1 < N := by
                  have hmul : (p + 1) * (2 * k) < r * (2 * k) :=
                    Nat.mul_lt_mul_of_pos_right hpr (by omega)
                  have hg1 : (p + 1) * (2 * k) * g < r * (2 * k) * g :=
                    Nat.mul_lt_mul_of_pos_right hmul hg_pos
                  rw [hn_step, hN_mul]
                  simp only [add_zero]
                  exact Nat.mul_lt_mul_of_pos_right hg1 (by omega)
                rw [show n' = n + 1 from Nat.mod_eq_of_lt hlt]
                exact hn_step
              obtain ⟨hm, ht', hi', hp'⟩ := nat_div_mod_four g (2 * k) (p + 1) 0 0 0 n' hg_pos
                (by omega) hg_pos (by omega) (by omega) hn'_eq
              simp only [hb1, decide_true, hm, ht', hi', hp']
              simpa [hpr] using evenEntry_step_wrap q hrs hi_eq ht_eq hp_lt
            · have hp_eq : p = r - 1 := by omega
              have hn_eq_N : n + 1 = N := by
                have h2 : p * (2 * k) + (2 * k - 1) + 1 = p * (2 * k) + 2 * k := by omega
                have h3 : p * (2 * k) + 2 * k = r * (2 * k) := by
                  rw [hp_eq]
                  have h4 : (r - 1) * (2 * k) + 2 * k = ((r - 1) + 1) * (2 * k) := by ring
                  rwa [Nat.sub_add_cancel hr_pos] at h4
                calc n + 1 = ((p * (2 * k) + (2 * k - 1)) * g + (g - 1)) * 2 + 1 + 1 := by
                      rw [hn_eq, hb1, hi_eq, show t = g - 1 by omega]
                  _ = ((p * (2 * k) + (2 * k - 1)) * g + ((g - 1) + 1)) * 2 := by ring
                  _ = ((p * (2 * k) + (2 * k - 1)) * g + g) * 2 := by
                      rw [show (g - 1) + 1 = g by omega]
                  _ = ((p * (2 * k) + (2 * k - 1) + 1) * g) * 2 := by ring
                  _ = ((p * (2 * k) + 2 * k) * g) * 2 := by rw [h2]
                  _ = ((r * (2 * k)) * g) * 2 := by rw [h3]
                  _ = N := hN_mul.symm
              have hn'_eq : n' = ((0 * (2 * k) + 0) * g + 0) * 2 + 0 := by simp [n', hn_eq_N]
              obtain ⟨hm, ht', hi', hp'⟩ := nat_div_mod_four g (2 * k) 0 0 0 0 n' hg_pos
                (by omega) hg_pos (by omega) (by omega) hn'_eq
              simp only [hb1, decide_true, hm, ht', hi', hp']
              simpa [hpr] using evenEntry_step_wrap q hrs hi_eq ht_eq hp_lt
    hasWrap := by
      set n0 := 2 * k * (2 * g) - 1
      have hpos0 : 0 < 2 * k * (2 * g) := by positivity
      have hn0_lt : n0 < N := by
        have hle : 2 * k * (2 * g) ≤ r * (2 * k) * (2 * g) := by
          rw [mul_assoc r (2 * k) (2 * g)]
          exact Nat.le_mul_of_pos_left _ hr_pos
        dsimp [n0, N]; omega
      have hn0_eq : n0 = ((0 * (2 * k) + (2 * k - 1)) * g + (g - 1)) * 2 + 1 := by
        have hmul : 2 * k * (2 * g) = ((2 * k - 1) * g + (g - 1)) * 2 + 2 := by
          have : 2 * k = (2 * k - 1) + 1 := by omega
          have : g = (g - 1) + 1 := by omega
          nlinarith
        dsimp [n0]
        rw [hmul, show ((2 * k - 1) * g + (g - 1)) * 2 + 2 =
          (((0 * (2 * k) + (2 * k - 1)) * g + (g - 1)) * 2 + 1) + 1 by ring, Nat.add_sub_cancel]
      obtain ⟨hm, ht', hi', hp'⟩ := nat_div_mod_four g (2 * k) 0 (g - 1) (2 * k - 1) 1 n0 hg_pos
        (by omega) (by omega) (by omega) (by omega) hn0_eq
      refine ⟨f ⟨n0, hn0_lt⟩, List.mem_ofFn.mpr ⟨_, rfl⟩, ?_⟩
      have hnot_lt_k : ¬ (2 * k - 1) < k := by omega
      have hnot_lt_g : ¬ (g - 1) + 1 < g := by omega
      dsimp only [f, evenEntry, evenColor, isWrap]
      simp [hm, ht', hi', hnot_lt_k, hnot_lt_g]
    hasColor1 := by
      intro _
      set n1 := k * (2 * g)
      have hn1_lt : n1 < N := by
        have hle1 : k * (2 * g) < 2 * k * (2 * g) := by
          have : 0 < 2 * g := by positivity
          nlinarith [hk_pos]
        have hle2 : 2 * k * (2 * g) ≤ r * (2 * k) * (2 * g) := by
          rw [mul_assoc r (2 * k) (2 * g)]
          exact Nat.le_mul_of_pos_left _ hr_pos
        dsimp [n1, N]; omega
      have hn1_eq : n1 = ((0 * (2 * k) + k) * g + 0) * 2 + 0 := by dsimp [n1]; ring
      obtain ⟨hm, ht', hi', hp'⟩ := nat_div_mod_four g (2 * k) 0 0 k 0 n1 hg_pos (by omega)
        hg_pos (by omega) (by omega) hn1_eq
      refine ⟨f ⟨n1, hn1_lt⟩, List.mem_ofFn.mpr ⟨_, rfl⟩, ?_⟩
      have hnot_lt_k : ¬ k < k := Nat.lt_irrefl k
      have hdec : decide (n1 % 2 = 1) = false := by simp [hm]
      dsimp only [f, evenEntry, evenColor]
      simp only [hi', hdec, hnot_lt_k, ↓reduceIte, Bool.false_eq_true] }

end CaseEven

/-! ### Case 2: `d = d₀ + 2` (`1 ≤ d₀`, `2 ≤ m`) via cyclic arc expansion -/

section CaseStepTwo

/-- First position step `L > 0` after `x` that lands back in `S`. -/
noncomputable def arcLen {m : ℕ} [NeZero m] (S : Finset (ZMod m)) {x : ZMod m} (hx : x ∈ S) : ℕ :=
  by
    classical
    exact Nat.find (⟨m, Nat.pos_of_ne_zero (NeZero.ne m), by simpa using hx⟩ :
      ∃ L : ℕ, 0 < L ∧ x + (L : ZMod m) ∈ S)

theorem arcLen_pos {m : ℕ} [NeZero m] (S : Finset (ZMod m)) {x : ZMod m} (hx : x ∈ S) :
    0 < arcLen S hx := by
  classical
  exact (Nat.find_spec (⟨m, Nat.pos_of_ne_zero (NeZero.ne m), by simpa using hx⟩ :
    ∃ L : ℕ, 0 < L ∧ x + (L : ZMod m) ∈ S)).1

theorem arcLen_le {m : ℕ} [NeZero m] (S : Finset (ZMod m)) {x : ZMod m} (hx : x ∈ S) :
    arcLen S hx ≤ m := by
  classical
  exact Nat.find_min' (⟨m, Nat.pos_of_ne_zero (NeZero.ne m), by simpa using hx⟩ :
    ∃ L : ℕ, 0 < L ∧ x + (L : ZMod m) ∈ S) ⟨Nat.pos_of_ne_zero (NeZero.ne m), by simpa using hx⟩

theorem add_arcLen_mem {m : ℕ} [NeZero m] (S : Finset (ZMod m)) {x : ZMod m} (hx : x ∈ S) :
    x + (arcLen S hx : ZMod m) ∈ S := by
  classical
  exact (Nat.find_spec (⟨m, Nat.pos_of_ne_zero (NeZero.ne m), by simpa using hx⟩ :
    ∃ L : ℕ, 0 < L ∧ x + (L : ZMod m) ∈ S)).2

theorem not_mem_of_lt_arcLen {m : ℕ} [NeZero m] (S : Finset (ZMod m)) {x : ZMod m} (hx : x ∈ S)
    {t : ℕ} (ht0 : 0 < t) (ht : t < arcLen S hx) : x + (t : ZMod m) ∉ S := by
  classical
  intro hmem
  exact absurd ht (not_lt.mpr (Nat.find_min' (⟨m, Nat.pos_of_ne_zero (NeZero.ne m),
    by simpa using hx⟩ : ∃ L : ℕ, 0 < L ∧ x + (L : ZMod m) ∈ S) ⟨ht0, hmem⟩))

theorem existsUnique_arc {m : ℕ} [NeZero m] (S : Finset (ZMod m)) (hS : S.Nonempty) (y : ZMod m) :
    ∃! p : (Σ x : {x // x ∈ S}, Fin (arcLen S x.2)), (p.1.1 : ZMod m) + (p.2.1 : ZMod m) = y := by
  classical
  obtain ⟨x0, hx0⟩ := hS
  have hex : ∃ t : ℕ, y - (t : ZMod m) ∈ S :=
    ⟨(y - x0).val, by rw [ZMod.natCast_zmod_val]; simpa [sub_sub_cancel] using hx0⟩
  let t := Nat.find hex
  have ht_mem : y - (t : ZMod m) ∈ S := Nat.find_spec hex
  let x := y - (t : ZMod m)
  have ht_lt : t < arcLen S ht_mem := by
    by_contra hge
    have hle : arcLen S ht_mem ≤ t := not_lt.mp hge
    have hpos : 0 < arcLen S ht_mem := arcLen_pos S ht_mem
    have hlt : t - arcLen S ht_mem < t := Nat.sub_lt_of_pos_le hpos hle
    have hmem : y - ((t - arcLen S ht_mem : ℕ) : ZMod m) ∈ S := by
      have hc : ((t - arcLen S ht_mem : ℕ) : ZMod m) = (t : ZMod m) - (arcLen S ht_mem : ZMod m) := by
        rw [Nat.cast_sub hle]
      rw [hc]
      convert add_arcLen_mem S ht_mem using 1
      ring
    exact Nat.find_min hex hlt hmem
  refine ⟨⟨⟨x, ht_mem⟩, ⟨t, ht_lt⟩⟩, by dsimp [x]; ring, ?_⟩
  rintro ⟨⟨x₁, hx₁⟩, ⟨t₁, ht₁⟩⟩ hEq
  have hcheck : ∀ (a b : ZMod m) (ha : a ∈ S) (hb : b ∈ S) (u v : ℕ)
      (hu : u < arcLen S ha) (hv : v < arcLen S hb),
      u ≤ v → a + (u : ZMod m) = b + (v : ZMod m) → a = b ∧ u = v := by
    intro a b ha hb u v _ hv huv hsum
    by_cases heqv : u = v
    · subst heqv
      exact ⟨add_right_cancel hsum, rfl⟩
    · have hpos : 0 < v - u := by omega
      have hlt : v - u < arcLen S hb := by omega
      have ha_eq : b + ((v - u : ℕ) : ZMod m) = a := by
        rw [Nat.cast_sub huv]
        linear_combination -hsum
      exact absurd (ha_eq ▸ ha) (not_mem_of_lt_arcLen S hb hpos hlt)
  have hsum : x₁ + (t₁ : ZMod m) = x + (t : ZMod m) := by
    dsimp [x]; linear_combination hEq
  rcases le_total t₁ t with h12 | h21
  · obtain ⟨hx, ht⟩ := hcheck x₁ x hx₁ ht_mem t₁ t ht₁ ht_lt h12 hsum
    subst hx ht; rfl
  · obtain ⟨hx, ht⟩ := hcheck x x₁ ht_mem hx₁ t t₁ ht_lt ht₁ h21 hsum.symm
    subst hx ht; rfl

/-- Equivalence between cyclic arc offsets `(x, t)` and `ZMod m`. -/
noncomputable def arcEquiv {m : ℕ} [NeZero m] (S : Finset (ZMod m)) (hS : S.Nonempty) :
    (Σ x : {x // x ∈ S}, Fin (arcLen S x.2)) ≃ ZMod m :=
  Equiv.ofBijective (fun p => p.1.1 + (p.2.1 : ZMod m))
    ((Function.bijective_iff_existsUnique _).mpr (existsUnique_arc S hS))

theorem sum_arcLen {m : ℕ} [NeZero m] (S : Finset (ZMod m)) (hS : S.Nonempty) :
    ∑ x : {x // x ∈ S}, arcLen S x.2 = m := by
  have h := Fintype.card_congr (arcEquiv S hS)
  simpa [Fintype.card_sigma, ZMod.card] using h

/-- Embedding of `BrickVertex d₀ m` into `BrickVertex (d₀ + 2) m`. -/
def embedVertex {d₀ m : ℕ} (v : BrickVertex d₀ m) : BrickVertex (d₀ + 2) m :=
  (⟨v.1.val, by omega⟩, v.2.1, v.2.2)

theorem embedVertex_inj {d₀ m : ℕ} : Function.Injective (embedVertex (d₀ := d₀) (m := m)) := by
  intro ⟨⟨k₁, _⟩, j₁, b₁⟩ ⟨⟨k₂, _⟩, j₂, b₂⟩ h
  simp only [embedVertex, Prod.mk.injEq, Fin.ext_iff] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

/-- Forward wrap vertex on `B(d₀, m, q - 1)`. -/
def fwdWrap (d₀ m : ℕ) [NeZero d₀] [NeZero m] (x : ZMod m) : BrickVertex d₀ m × Fin 3 :=
  ((⟨d₀ - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne d₀)) zero_lt_one⟩, x, true), 2)

/-- Reverse wrap vertex on `B(d₀, m, q - 1)`. -/
def revWrap (d₀ m : ℕ) [NeZero d₀] [NeZero m] (q x : ZMod m) : BrickVertex d₀ m × Fin 3 :=
  ((⟨0, Nat.pos_of_ne_zero (NeZero.ne d₀)⟩, x + (q - 1), false), 2)

theorem isWrap_iff_fwd_or_rev {d₀ m : ℕ} [NeZero d₀] [NeZero m] (q : ZMod m)
    (e : BrickVertex d₀ m × Fin 3) :
    isWrap d₀ e ↔ ∃ x, e = fwdWrap d₀ m x ∨ e = revWrap d₀ m q x := by
  rcases e with ⟨⟨k, j, b⟩, c⟩
  constructor
  · rintro ⟨hc, ⟨hk, hb⟩ | ⟨hk, hb⟩⟩
    · refine ⟨j, Or.inl ?_⟩
      subst hc hb
      refine Prod.ext (Prod.ext (Fin.ext ?_) rfl) rfl
      simpa [fwdWrap] using hk
    · refine ⟨j - (q - 1), Or.inr ?_⟩
      subst hc hb
      refine Prod.ext (Prod.ext (Fin.ext ?_) (by simp [revWrap])) rfl
      simpa [revWrap] using hk
  · rintro ⟨x, h | h⟩ <;> rw [h]
    · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩

theorem embed_brickStep_of_not_isWrap {d₀ m : ℕ} [NeZero d₀] [NeZero m] (q : ZMod m)
    {v : BrickVertex d₀ m} {c : Fin 3} (hnw : ¬ isWrap d₀ (v, c)) :
    embedVertex (brickStep d₀ m (q - 1) v c) = brickStep (d₀ + 2) m q (embedVertex v) c := by
  rcases v with ⟨k, j, b⟩
  fin_cases c
  · cases b <;> rfl
  · cases b <;> rfl
  · dsimp only [isWrap] at hnw
    have hk_lt := k.isLt
    cases b
    · have hk : 0 < k.val := by
        by_contra h0
        exact hnw ⟨rfl, Or.inr ⟨by omega, rfl⟩⟩
      simp [brickStep, embedVertex, hk]
    · have hk : k.val + 1 < d₀ := by
        by_contra h0
        exact hnw ⟨rfl, Or.inl ⟨by omega, rfl⟩⟩
      have hk' : k.val + 1 < d₀ + 2 := by omega
      simp [brickStep, embedVertex, hk, hk']

/-- Ring-`d₀` forward path segment of length `2 * L`. -/
def fRingSeg (d₀ m : ℕ) (x : ZMod m) (L : ℕ) : List (BrickVertex (d₀ + 2) m × Fin 3) :=
  List.ofFn fun idx : Fin (2 * L) =>
    let t := idx.val / 2
    let b := decide (idx.val % 2 = 1)
    let c : Fin 3 := if b then (if t + 1 < L then 1 else 2) else 0
    ((⟨d₀, by omega⟩, x + (t : ZMod m), b), c)

/-- Ring-`d₀ + 1` backward path segment of length `2 * L`. -/
def bRingSeg (d₀ m : ℕ) (x : ZMod m) (L : ℕ) : List (BrickVertex (d₀ + 2) m × Fin 3) :=
  List.ofFn fun idx : Fin (2 * L) =>
    let t := idx.val / 2
    let b := decide (idx.val % 2 = 1)
    let jBase := x + ((L - 1 - t : ℕ) : ZMod m)
    let j := if b then jBase - 1 else jBase
    let c : Fin 3 := if b then (if t + 1 < L then 0 else 2) else 1
    ((⟨d₀ + 1, by omega⟩, j, b), c)

/-- Full forward arc expansion segment of length `1 + 4 * L` in `B(d₀ + 2, m, q)`. -/
def fwdSeg (d₀ m : ℕ) (x : ZMod m) (L : ℕ) : List (BrickVertex (d₀ + 2) m × Fin 3) :=
  [((⟨d₀ - 1, by omega⟩, x, true), 2)] ++ fRingSeg d₀ m x L ++ bRingSeg d₀ m x L

theorem fwdSeg_length (d₀ m : ℕ) (x : ZMod m) (L : ℕ) :
    (fwdSeg d₀ m x L).length = 1 + 4 * L := by
  simp [fwdSeg, fRingSeg, bRingSeg]; ring

theorem fwdSeg_ne_nil (d₀ m : ℕ) (x : ZMod m) (L : ℕ) : fwdSeg d₀ m x L ≠ [] := by
  simp [fwdSeg]

theorem fwdSeg_head (d₀ m : ℕ) (x : ZMod m) (L : ℕ) :
    ((fwdSeg d₀ m x L).head (fwdSeg_ne_nil d₀ m x L)).1 = (⟨d₀ - 1, by omega⟩, x, true) := by
  simp [fwdSeg]

theorem isBrickSeg_fRingSeg {d₀ m : ℕ} [NeZero m] (q x : ZMod m) {L : ℕ} :
    IsBrickSeg (d := d₀ + 2) q (fRingSeg d₀ m x L) := by
  refine isBrickSeg_of_forall_getElem fun i hi => ?_
  simp only [fRingSeg, List.length_ofFn] at hi
  simp only [fRingSeg, List.getElem_ofFn]
  set t := i / 2
  rcases Nat.mod_two_eq_zero_or_one i with hb0 | hb1
  · have hdiv : (i + 1) / 2 = t := by omega
    have hmod : (i + 1) % 2 = 1 := by omega
    simp [hb0, hdiv, hmod, brickStep]
  · have hdiv : (i + 1) / 2 = t + 1 := by omega
    have hmod : (i + 1) % 2 = 0 := by omega
    have htL : t + 1 < L := by omega
    simp [hb1, hdiv, hmod, htL, brickStep, Nat.cast_add, add_assoc]

theorem isBrickSeg_bRingSeg {d₀ m : ℕ} [NeZero m] (q x : ZMod m) {L : ℕ} :
    IsBrickSeg (d := d₀ + 2) q (bRingSeg d₀ m x L) := by
  refine isBrickSeg_of_forall_getElem fun i hi => ?_
  simp only [bRingSeg, List.length_ofFn] at hi
  simp only [bRingSeg, List.getElem_ofFn]
  set t := i / 2
  rcases Nat.mod_two_eq_zero_or_one i with hb0 | hb1
  · have hdiv : (i + 1) / 2 = t := by omega
    have hmod : (i + 1) % 2 = 1 := by omega
    simp [hb0, hdiv, hmod, brickStep]
  · have hdiv : (i + 1) / 2 = t + 1 := by omega
    have hmod : (i + 1) % 2 = 0 := by omega
    have htL : t + 1 < L := by omega
    have hsub : (L - 1 - (t + 1) : ℕ) + 1 = L - 1 - t := by omega
    have hdec0 : decide (0 = 1) = false := rfl
    simp only [hb1, hdiv, hmod, htL, ↓reduceIte, decide_true, hdec0, Bool.false_eq_true,
      brickStep, Bool.not_true]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    have hcast : ((L - 1 - (t + 1) : ℕ) : ZMod m) = ((L - 1 - t : ℕ) : ZMod m) - 1 := by
      rw [← hsub, Nat.cast_add, Nat.cast_one]; ring
    rw [hcast]; ring

theorem isBrickSeg_fwdSeg {d₀ m : ℕ} [NeZero d₀] [NeZero m] (q x : ZMod m) {L : ℕ}
    (hL : 0 < L) : IsBrickSeg (d := d₀ + 2) q (fwdSeg d₀ m x L) := by
  have hd₀ : 0 < d₀ := Nat.pos_of_ne_zero (NeZero.ne d₀)
  have hf_ne : fRingSeg d₀ m x L ≠ [] := by simp [fRingSeg, List.ofFn_eq_nil_iff]; omega
  have hb_ne : bRingSeg d₀ m x L ≠ [] := by simp [bRingSeg, List.ofFn_eq_nil_iff]; omega
  have h12 : IsBrickSeg (d := d₀ + 2) q
      ([((⟨d₀ - 1, by omega⟩, x, true), 2)] ++ fRingSeg d₀ m x L) := by
    refine (List.isChain_singleton _).append (isBrickSeg_fRingSeg q x) ?_
    intro u hu v hv
    simp only [List.getLast?_singleton, Option.mem_some_iff] at hu
    rw [List.head?_eq_some_head hf_ne, Option.mem_some_iff] at hv
    have hhd : (fRingSeg d₀ m x L).head hf_ne = ((⟨d₀, by omega⟩, x, false), 0) := by
      simp [fRingSeg, List.head_ofFn]
    rw [← hu, ← hv, hhd]
    have hdk : (d₀ - 1) + 1 < d₀ + 2 := by omega
    simp [brickStep, Nat.sub_add_cancel hd₀]
  refine h12.append (isBrickSeg_bRingSeg q x) ?_
  intro u hu v hv
  have hne12 : ([(((⟨d₀ - 1, by omega⟩ : Fin (d₀ + 2)), x, true), 2)] ++ fRingSeg d₀ m x L) ≠ [] := by simp
  rw [List.getLast?_eq_some_getLast hne12, Option.mem_some_iff] at hu
  rw [List.head?_eq_some_head hb_ne, Option.mem_some_iff] at hv
  have hgl : ([(((⟨d₀ - 1, by omega⟩ : Fin (d₀ + 2)), x, true), 2)] ++ fRingSeg d₀ m x L).getLast hne12 =
      (fRingSeg d₀ m x L).getLast hf_ne := List.getLast_append_of_ne_nil _ hf_ne
  have hfl : (fRingSeg d₀ m x L).getLast hf_ne =
      ((⟨d₀, by omega⟩, x + ((L - 1 : ℕ) : ZMod m), true), 2) := by
    rw [List.getLast_eq_getElem]
    simp only [fRingSeg, List.length_ofFn, List.getElem_ofFn]
    have h1 : (2 * L - 1) / 2 = L - 1 := by omega
    have h2 : (2 * L - 1) % 2 = 1 := by omega
    have h3 : ¬ (L - 1) + 1 < L := by omega
    simp [h1, h2, h3]
  have hbh : (bRingSeg d₀ m x L).head hb_ne =
      ((⟨d₀ + 1, by omega⟩, x + ((L - 1 : ℕ) : ZMod m), false), 1) := by
    simp [bRingSeg, List.head_ofFn]
  rw [← hu, ← hv, hgl, hfl, hbh]
  simp [brickStep]

theorem fwdSeg_getLast_step {d₀ m : ℕ} [NeZero m] (q x : ZMod m) {L : ℕ} (hL : 0 < L) :
    (⟨0, by omega⟩, x + (q - 1), false) =
      brickStep (d₀ + 2) m q
        ((fwdSeg d₀ m x L).getLast (fwdSeg_ne_nil d₀ m x L)).1
        ((fwdSeg d₀ m x L).getLast (fwdSeg_ne_nil d₀ m x L)).2 := by
  have hb_ne : bRingSeg d₀ m x L ≠ [] := by simp [bRingSeg, List.ofFn_eq_nil_iff]; omega
  have hgl : (fwdSeg d₀ m x L).getLast (fwdSeg_ne_nil d₀ m x L) =
      (bRingSeg d₀ m x L).getLast hb_ne := by
    change (([(((⟨d₀ - 1, by omega⟩ : Fin (d₀ + 2)), x, true), 2)] ++ fRingSeg d₀ m x L) ++
      bRingSeg d₀ m x L).getLast (fwdSeg_ne_nil d₀ m x L) = _
    exact List.getLast_append_of_ne_nil _ hb_ne
  have hbl : (bRingSeg d₀ m x L).getLast hb_ne = ((⟨d₀ + 1, by omega⟩, x - 1, true), 2) := by
    rw [List.getLast_eq_getElem]
    simp only [bRingSeg, List.length_ofFn, List.getElem_ofFn]
    have h1 : (2 * L - 1) / 2 = L - 1 := by omega
    have h2 : (2 * L - 1) % 2 = 1 := by omega
    have h3 : ¬ (L - 1) + 1 < L := by omega
    simp [h1, h2, h3]
  rw [hgl, hbl]
  simp only [brickStep, show ¬ (d₀ + 1) + 1 < d₀ + 2 by omega, ↓reduceDIte]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  ring

theorem mem_fwdSeg_d0 {d₀ m : ℕ} [NeZero m] (x : ZMod m) {L : ℕ} (t : Fin L) (b : Bool) :
    (⟨d₀, by omega⟩, x + (t.val : ZMod m), b) ∈ (fwdSeg d₀ m x L).map Prod.fst := by
  rw [List.mem_map]
  refine ⟨((⟨d₀, by omega⟩, x + (t.val : ZMod m), b),
    if b then (if t.val + 1 < L then 1 else 2) else 0), ?_, rfl⟩
  simp only [fwdSeg, List.mem_append, fRingSeg, List.mem_ofFn]
  left; right
  let idx := 2 * t.val + if b then 1 else 0
  have hidx : idx < 2 * L := by
    dsimp [idx]; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  refine ⟨⟨idx, hidx⟩, ?_⟩
  cases b
  · have hdiv : idx / 2 = t.val := by dsimp [idx]; omega
    have hmod : idx % 2 = 0 := by dsimp [idx]; omega
    simp [hdiv, hmod]
  · have hdiv : idx / 2 = t.val := by dsimp [idx]; omega
    have hmod : idx % 2 = 1 := by dsimp [idx]; omega
    simp [hdiv, hmod]

theorem mem_fwdSeg_d0_succ_false {d₀ m : ℕ} [NeZero m] (x : ZMod m) {L : ℕ} (t : Fin L) :
    (⟨d₀ + 1, by omega⟩, x + (t.val : ZMod m), false) ∈ (fwdSeg d₀ m x L).map Prod.fst := by
  rw [List.mem_map]
  refine ⟨((⟨d₀ + 1, by omega⟩, x + (t.val : ZMod m), false), 1), ?_, rfl⟩
  simp only [fwdSeg, List.mem_append, bRingSeg, List.mem_ofFn]
  right
  let s := L - 1 - t.val
  let idx := 2 * s
  have hs_lt : s < L := by omega
  have hidx : idx < 2 * L := by omega
  refine ⟨⟨idx, hidx⟩, ?_⟩
  have hdiv : idx / 2 = s := by dsimp [idx]; omega
  have hmod : idx % 2 = 0 := by dsimp [idx]; omega
  have hss : L - 1 - s = t.val := by omega
  simp [hdiv, hmod, hss]

theorem mem_fwdSeg_d0_succ_true {d₀ m : ℕ} [NeZero m] (x : ZMod m) {L : ℕ} (t : Fin L) :
    (⟨d₀ + 1, by omega⟩, x + (t.val : ZMod m) - 1, true) ∈ (fwdSeg d₀ m x L).map Prod.fst := by
  rw [List.mem_map]
  let s := L - 1 - t.val
  refine ⟨((⟨d₀ + 1, by omega⟩, x + (t.val : ZMod m) - 1, true),
    if s + 1 < L then 0 else 2), ?_, rfl⟩
  simp only [fwdSeg, List.mem_append, bRingSeg, List.mem_ofFn]
  right
  let idx := 2 * s + 1
  have hs_lt : s < L := by omega
  have hidx : idx < 2 * L := by omega
  refine ⟨⟨idx, hidx⟩, ?_⟩
  have hdiv : idx / 2 = s := by dsimp [idx]; omega
  have hmod : idx % 2 = 1 := by dsimp [idx]; omega
  have hss : L - 1 - s = t.val := by omega
  simp [hdiv, hmod, hss]

theorem mem_fwdSeg_color1 {d₀ m : ℕ} (x : ZMod m) {L : ℕ} (hL : 0 < L) :
    ∃ e ∈ fwdSeg d₀ m x L, e.2 = 1 := by
  refine ⟨((⟨d₀ + 1, by omega⟩, x + ((L - 1 : ℕ) : ZMod m), false), 1), ?_, rfl⟩
  simp only [fwdSeg, List.mem_append, bRingSeg, List.mem_ofFn]
  right
  refine ⟨⟨0, by omega⟩, ?_⟩
  simp

theorem mem_fwdSeg_wrap {d₀ m : ℕ} [NeZero m] (x : ZMod m) {L : ℕ} (hL : 0 < L) :
    ∃ e ∈ fwdSeg d₀ m x L, isWrap (d₀ + 2) e := by
  refine ⟨((⟨d₀ + 1, by omega⟩, x - 1, true), 2), ?_, rfl, Or.inl ⟨by simp, rfl⟩⟩
  simp only [fwdSeg, List.mem_append, bRingSeg, List.mem_ofFn]
  right
  refine ⟨⟨2 * L - 1, by omega⟩, ?_⟩
  have h1 : (2 * L - 1) / 2 = L - 1 := by omega
  have h2 : (2 * L - 1) % 2 = 1 := by omega
  have h3 : ¬ (L - 1) + 1 < L := by omega
  simp [h1, h2, h3]

/-- Inductive `d₀ → d₀ + 2` ring-insertion step (`1 ≤ d₀`, `2 ≤ m`). -/
noncomputable def brickCycleStepTwo (d₀ m : ℕ) [NeZero d₀] [NeZero m]
    (hm : 2 ≤ m) (q : ZMod m) (C : BrickCycle d₀ m (q - 1)) :
    BrickCycle (d₀ + 2) m q := by
  classical
  have hd₀ : 0 < d₀ := Nat.pos_of_ne_zero (NeZero.ne d₀)
  let S : Finset (ZMod m) := Finset.univ.filter fun x =>
    fwdWrap d₀ m x ∈ C.entries ∨ revWrap d₀ m q x ∈ C.entries
  have hS : S.Nonempty := by
    obtain ⟨e, he, hw⟩ := C.hasWrap
    obtain ⟨x, rfl | rfl⟩ := (isWrap_iff_fwd_or_rev q e).mp hw
    · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl he⟩⟩
    · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr he⟩⟩
  have no_double : ∀ x : ZMod m, ¬ (fwdWrap d₀ m x ∈ C.entries ∧ revWrap d₀ m q x ∈ C.entries) := by
    intro x ⟨hf, hr⟩
    rw [List.mem_iff_getElem] at hf hr
    obtain ⟨i₁, hi₁, hfi⟩ := hf
    obtain ⟨i₂, hi₂, hri⟩ := hr
    have hL4 : 4 ≤ C.entries.length := by
      rw [C.length_eq]; nlinarith [hd₀, hm]
    have hnext₁ : (C.entries[(i₁ + 1) % C.entries.length]'(Nat.mod_lt _ (by omega))).1 =
        brickStep d₀ m (q - 1) (fwdWrap d₀ m x).1 2 := by
      have hc := C.chain _ (mem_zip_rotate_iff_exists_getElem.mpr ⟨i₁, hi₁, rfl⟩)
      simp only [hfi] at hc
      exact hc
    have hrev_step : brickStep d₀ m (q - 1) (fwdWrap d₀ m x).1 2 = (revWrap d₀ m q x).1 := by
      simp only [fwdWrap, revWrap, brickStep]
      have hnl : ¬ (d₀ - 1) + 1 < d₀ := by omega
      simp [hnl]
    have hstep₁ : (C.entries[(i₁ + 1) % C.entries.length]'(Nat.mod_lt _ (by omega))).1 =
        (C.entries[i₂]'hi₂).1 := by
      rw [hnext₁, hrev_step, hri]
    have hnd := (List.nodup_iff_injective_getElem.mp C.nodup)
    have hnd_idx : ∀ a b (ha : a < C.entries.length) (hb : b < C.entries.length),
        (C.entries[a]'ha).1 = (C.entries[b]'hb).1 → a = b := by
      intro a b ha hb hab
      have hlen_map : (C.entries.map Prod.fst).length = C.entries.length := List.length_map _
      have := hnd (a₁ := ⟨a, hlen_map ▸ ha⟩) (a₂ := ⟨b, hlen_map ▸ hb⟩)
        (by simpa [List.getElem_map] using hab)
      exact congrArg Fin.val this
    have hij₁ : (i₁ + 1) % C.entries.length = i₂ :=
      hnd_idx _ _ (Nat.mod_lt _ (by omega)) hi₂ hstep₁
    have hnext₂ : (C.entries[(i₂ + 1) % C.entries.length]'(Nat.mod_lt _ (by omega))).1 =
        brickStep d₀ m (q - 1) (revWrap d₀ m q x).1 2 := by
      have hc := C.chain _ (mem_zip_rotate_iff_exists_getElem.mpr ⟨i₂, hi₂, rfl⟩)
      simp only [hri] at hc
      exact hc
    have hfwd_step : brickStep d₀ m (q - 1) (revWrap d₀ m q x).1 2 = (fwdWrap d₀ m x).1 := by
      simp [fwdWrap, revWrap, brickStep]
    have hstep₂ : (C.entries[(i₂ + 1) % C.entries.length]'(Nat.mod_lt _ (by omega))).1 =
        (C.entries[i₁]'hi₁).1 := by
      rw [hnext₂, hfwd_step, hfi]
    have hij₂ : (i₂ + 1) % C.entries.length = i₁ :=
      hnd_idx _ _ (Nat.mod_lt _ (by omega)) hi₁ hstep₂
    have h2 : (i₁ + 2) % C.entries.length = i₁ := by
      calc (i₁ + 2) % C.entries.length
          = ((i₁ + 1) + 1) % C.entries.length := by ring_nf
        _ = ((i₁ + 1) % C.entries.length + 1 % C.entries.length) % C.entries.length :=
            Nat.add_mod _ _ _
        _ = (i₂ + 1) % C.entries.length := by
            rw [hij₁, Nat.mod_eq_of_lt (by omega : 1 < C.entries.length)]
        _ = i₁ := hij₂
    by_cases hlt : i₁ + 2 < C.entries.length
    · rw [Nat.mod_eq_of_lt hlt] at h2; omega
    · have hsub : i₁ + 2 - C.entries.length < C.entries.length := by omega
      have hmod : (i₁ + 2) % C.entries.length = i₁ + 2 - C.entries.length := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]
      rw [hmod] at h2; omega
  let expand : BrickVertex d₀ m × Fin 3 → List (BrickVertex (d₀ + 2) m × Fin 3) := fun e =>
    if hf : e.1.1.val = d₀ - 1 ∧ e.1.2.2 = true ∧ e.2 = 2 then
      let x := e.1.2.1
      if hx : x ∈ S then fwdSeg d₀ m x (arcLen S hx)
      else [(embedVertex e.1, e.2)]
    else if hr : e.1.1.val = 0 ∧ e.1.2.2 = false ∧ e.2 = 2 then
      let x := e.1.2.1 - (q - 1)
      if hx : x ∈ S then revSeg q (fwdSeg d₀ m x (arcLen S hx)) (embedVertex e.1)
      else [(embedVertex e.1, e.2)]
    else [(embedVertex e.1, e.2)]
  have hexpand_fwd : ∀ {x : ZMod m} (hx : x ∈ S),
      expand (fwdWrap d₀ m x) = fwdSeg d₀ m x (arcLen S hx) := by
    intro x hx
    dsimp only [expand, fwdWrap]
    split_ifs <;> simp_all
  have hexpand_rev : ∀ {x : ZMod m} (hx : x ∈ S),
      expand (revWrap d₀ m q x) =
        revSeg q (fwdSeg d₀ m x (arcLen S hx)) (⟨0, by omega⟩, x + (q - 1), false) := by
    intro x hx
    simp [expand, revWrap, hx, embedVertex]
  have hexpand_not_wrap : ∀ {e}, ¬ isWrap d₀ e → expand e = [(embedVertex e.1, e.2)] := by
    intro e hw
    have hf : ¬ (e.1.1.val = d₀ - 1 ∧ e.1.2.2 = true ∧ e.2 = 2) := fun h =>
      hw ⟨h.2.2, Or.inl ⟨h.1, h.2.1⟩⟩
    have hr : ¬ (e.1.1.val = 0 ∧ e.1.2.2 = false ∧ e.2 = 2) := fun h =>
      hw ⟨h.2.2, Or.inr ⟨h.1, h.2.1⟩⟩
    dsimp only [expand]
    simp only [hf, hr, ↓reduceDIte]
  have hexpand_ne : ∀ e ∈ C.entries, expand e ≠ [] := by
    intro e _
    dsimp only [expand]
    split_ifs <;> simp [fwdSeg_ne_nil, revSeg_ne_nil]
  have hexpand_head : ∀ e ∈ C.entries, ∀ he : expand e ≠ [],
      ((expand e).head he).1 = embedVertex e.1 := by
    intro e _ he
    dsimp only [expand] at he ⊢
    split_ifs with hf hx hr hx'
    · rw [fwdSeg_head]; ext <;> simp [embedVertex, hf.1, hf.2.1]
    · simp
    · rw [revSeg_head _ _ (fwdSeg_ne_nil _ _ _ _)]
    · simp
    · simp
  have hexpand_seg : ∀ e ∈ C.entries, IsBrickSeg q (expand e) := by
    intro e _
    dsimp only [expand]
    split_ifs with hf hx hr hx'
    · exact isBrickSeg_fwdSeg q e.1.2.1 (arcLen_pos S hx)
    · simp [IsBrickSeg]
    · refine isBrickSeg_revSeg q _ _ (isBrickSeg_fwdSeg q _ (arcLen_pos S hx')) (fun _ => ?_)
      have hgl := fwdSeg_getLast_step (d₀ := d₀) q (e.1.2.1 - (q - 1)) (arcLen_pos S hx')
      simpa [embedVertex, hr.1, hr.2.1, Fin.ext_iff] using hgl
    · simp [IsBrickSeg]
    · simp [IsBrickSeg]
  have hchain : IsCyclicBrickChain (d₀ + 2) m q (C.entries.flatMap expand) := by
    refine isCyclicBrickChain_flatMap C.entries (fun e => embedVertex e.1) expand
      hexpand_ne hexpand_seg hexpand_head ?_
    intro p hp ha
    have hp_step := C.chain p hp
    rw [hp_step]
    rcases p with ⟨e₁, e₂⟩
    dsimp only at ha ⊢
    have he₁_mem : e₁ ∈ C.entries := by
      obtain ⟨i, hi, hi_eq⟩ := mem_zip_rotate_iff_exists_getElem.mp hp
      have : e₁ = C.entries[i] := congrArg Prod.fst hi_eq
      rw [this]
      exact List.getElem_mem hi
    by_cases hw : isWrap d₀ e₁
    · obtain ⟨x, rfl | rfl⟩ := (isWrap_iff_fwd_or_rev q e₁).mp hw
      · have hx : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl he₁_mem⟩
        have heq : expand (fwdWrap d₀ m x) = fwdSeg d₀ m x (arcLen S hx) := hexpand_fwd hx
        have hgl : ((expand (fwdWrap d₀ m x)).getLast ha) =
            ((fwdSeg d₀ m x (arcLen S hx)).getLast (fwdSeg_ne_nil d₀ m x _)) :=
          List.getLast_congr _ _ heq
        rw [hgl, ← fwdSeg_getLast_step (d₀ := d₀) q x (arcLen_pos S hx)]
        simp only [fwdWrap, brickStep, embedVertex]
        have hnl : ¬ (d₀ - 1) + 1 < d₀ := by omega
        simp [hnl]
      · have hx : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr he₁_mem⟩
        have heq : expand (revWrap d₀ m q x) =
            revSeg q (fwdSeg d₀ m x (arcLen S hx)) (⟨0, by omega⟩, x + (q - 1), false) :=
          hexpand_rev hx
        have hne_r := revSeg_ne_nil q (fwdSeg_ne_nil d₀ m x (arcLen S hx))
          (⟨0, by omega⟩, x + (q - 1), false)
        have hgl_eq : (expand (revWrap d₀ m q x)).getLast ha =
            (revSeg q (fwdSeg d₀ m x (arcLen S hx))
              (⟨0, by omega⟩, x + (q - 1), false)).getLast hne_r :=
          List.getLast_congr _ _ heq
        have hstep := revSeg_getLast_step q (fwdSeg d₀ m x (arcLen S hx))
          (fwdSeg_ne_nil d₀ m x _) (⟨0, by omega⟩, x + (q - 1), false)
          (isBrickSeg_fwdSeg q x (arcLen_pos S hx))
          (fwdSeg_getLast_step (d₀ := d₀) q x (arcLen_pos S hx))
        rw [hgl_eq, ← hstep, fwdSeg_head]
        simp [revWrap, brickStep, embedVertex]
    · have hexp_e := hexpand_not_wrap hw
      have hgl : (expand e₁).getLast ha = (embedVertex e₁.1, e₁.2) := by
        have : (expand e₁).getLast ha = [(embedVertex e₁.1, e₁.2)].getLast (by simp) :=
          List.getLast_congr _ _ hexp_e
        simpa using this
      rw [hgl]
      exact embed_brickStep_of_not_isWrap q hw
  let arcLen' : ZMod m → ℕ := fun x => if hx : x ∈ S then arcLen S hx else 0
  have hex_len : ∀ e ∈ C.entries, (expand e).length =
      1 + ∑ x ∈ S, if (e = fwdWrap d₀ m x ∨ e = revWrap d₀ m q x) then 4 * arcLen' x else 0 := by
    intro e he
    by_cases hw : isWrap d₀ e
    · obtain ⟨x, rfl | rfl⟩ := (isWrap_iff_fwd_or_rev q e).mp hw
      · have hx : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl he⟩
        rw [hexpand_fwd hx, fwdSeg_length]
        have huniq : ∀ y ∈ S, (fwdWrap d₀ m x = fwdWrap d₀ m y ∨ fwdWrap d₀ m x = revWrap d₀ m q y) ↔
            y = x := by
          intro y _
          constructor
          · rintro (h | h)
            · exact (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.fst) h).symm
            · exact absurd (congrArg (Prod.snd ∘ Prod.snd ∘ Prod.fst) h) (by simp [fwdWrap, revWrap])
          · rintro rfl; exact Or.inl rfl
        have hsum : (∑ y ∈ S, if fwdWrap d₀ m x = fwdWrap d₀ m y ∨
            fwdWrap d₀ m x = revWrap d₀ m q y then 4 * arcLen' y else 0) =
            ∑ y ∈ S, if y = x then 4 * arcLen' y else 0 :=
          Finset.sum_congr rfl fun y hy => by simp [huniq y hy]
        rw [hsum, Finset.sum_ite_eq']
        simp [hx, arcLen']
      · have hx : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr he⟩
        rw [hexpand_rev hx, revSeg_length, fwdSeg_length]
        have huniq : ∀ y ∈ S, (revWrap d₀ m q x = fwdWrap d₀ m y ∨
            revWrap d₀ m q x = revWrap d₀ m q y) ↔ y = x := by
          intro y _
          constructor
          · rintro (h | h)
            · exact absurd (congrArg (Prod.snd ∘ Prod.snd ∘ Prod.fst) h) (by simp [fwdWrap, revWrap])
            · have := congrArg (Prod.fst ∘ Prod.snd ∘ Prod.fst) h
              simp [revWrap] at this
              exact this.symm
          · rintro rfl; exact Or.inr rfl
        have hsum : (∑ y ∈ S, if revWrap d₀ m q x = fwdWrap d₀ m y ∨
            revWrap d₀ m q x = revWrap d₀ m q y then 4 * arcLen' y else 0) =
            ∑ y ∈ S, if y = x then 4 * arcLen' y else 0 :=
          Finset.sum_congr rfl fun y hy => by simp [huniq y hy]
        rw [hsum, Finset.sum_ite_eq']
        simp [hx, arcLen']
    · rw [hexpand_not_wrap hw, List.length_singleton]
      have hzero : ∀ y ∈ S, ¬ (e = fwdWrap d₀ m y ∨ e = revWrap d₀ m q y) := by
        intro y _ h; exact hw ((isWrap_iff_fwd_or_rev q e).mpr ⟨y, h⟩)
      have hcongr : ∑ y ∈ S, (if e = fwdWrap d₀ m y ∨ e = revWrap d₀ m q y then 4 * arcLen' y else 0) =
          ∑ _y ∈ S, 0 :=
        Finset.sum_congr rfl fun y hy => by simp [hzero y hy]
      simp [hcongr]
  have hlen : (C.entries.flatMap expand).length = 2 * (d₀ + 2) * m := by
    rw [List.length_flatMap]
    have hmap_sum : (C.entries.map (fun e => (expand e).length)).sum =
        (C.entries.map fun e => 1 + ∑ x ∈ S,
          if e = fwdWrap d₀ m x ∨ e = revWrap d₀ m q x then 4 * arcLen' x else 0).sum := by
      congr 1; exact List.map_congr_left hex_len
    rw [hmap_sum]
    have hnd_e : C.entries.Nodup := C.nodup.of_map
    rw [← List.sum_toFinset _ hnd_e, Finset.sum_add_distrib]
    have hcard_e : ∑ _e ∈ C.entries.toFinset, 1 = 2 * d₀ * m := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, List.toFinset_card_of_nodup hnd_e, C.length_eq]
    rw [hcard_e, Finset.sum_comm]
    have hS_term : (∑ x ∈ S, ∑ e ∈ C.entries.toFinset,
        if e = fwdWrap d₀ m x ∨ e = revWrap d₀ m q x then 4 * arcLen' x else 0) =
        ∑ x ∈ S, 4 * arcLen' x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hmem_one : (fwdWrap d₀ m x ∈ C.entries.toFinset ∧ revWrap d₀ m q x ∉ C.entries.toFinset) ∨
          (revWrap d₀ m q x ∈ C.entries.toFinset ∧ fwdWrap d₀ m x ∉ C.entries.toFinset) := by
        simp only [List.mem_toFinset]
        have hndb := no_double x
        rcases (Finset.mem_filter.mp hx).2 with hf | hr
        · exact Or.inl ⟨hf, fun hr => hndb ⟨hf, hr⟩⟩
        · exact Or.inr ⟨hr, fun hf => hndb ⟨hf, hr⟩⟩
      rcases hmem_one with ⟨hf, hnr⟩ | ⟨hr, hnf⟩
      · have hcongr : ∀ e ∈ C.entries.toFinset,
            (if e = fwdWrap d₀ m x ∨ e = revWrap d₀ m q x then 4 * arcLen' x else 0) =
            (if e = fwdWrap d₀ m x then 4 * arcLen' x else 0) := by
          intro e he
          by_cases he1 : e = fwdWrap d₀ m x
          · simp [he1]
          · have he2 : e ≠ revWrap d₀ m q x := fun h => hnr (h ▸ he)
            simp [he1, he2]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
        simp [hf]
      · have hcongr : ∀ e ∈ C.entries.toFinset,
            (if e = fwdWrap d₀ m x ∨ e = revWrap d₀ m q x then 4 * arcLen' x else 0) =
            (if e = revWrap d₀ m q x then 4 * arcLen' x else 0) := by
          intro e he
          by_cases he2 : e = revWrap d₀ m q x
          · simp [he2]
          · have he1 : e ≠ fwdWrap d₀ m x := fun h => hnf (h ▸ he)
            simp [he1, he2]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
        simp [hr]
    rw [hS_term, ← Finset.mul_sum]
    have hsum_eq : ∑ x ∈ S, arcLen' x = m := by
      have h1 : ∑ x : {x // x ∈ S}, arcLen' x.1 = ∑ x ∈ S, arcLen' x := Finset.sum_coe_sort S arcLen'
      have h2 : ∑ x : {x // x ∈ S}, arcLen' x.1 = ∑ x : {x // x ∈ S}, arcLen S x.2 :=
        Finset.sum_congr rfl fun x _ => by simp [arcLen', x.2]
      rw [← h1, h2, sum_arcLen S hS]
    rw [hsum_eq]
    ring
  have hcov : ∀ v : BrickVertex (d₀ + 2) m, v ∈ (C.entries.flatMap expand).map Prod.fst := by
    intro ⟨k, y, b⟩
    by_cases hk : k.val < d₀
    · have hc_cov : ∀ u : BrickVertex d₀ m, u ∈ C.entries.map Prod.fst := by
        have hc_len : (C.entries.map Prod.fst).length = Fintype.card (BrickVertex d₀ m) := by
          simp [C.length_eq, ZMod.card]; ring
        intro u
        by_contra hnu
        have hsub : (C.entries.map Prod.fst).toFinset ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_univ _, fun h => hnu ?_⟩
          rw [← List.mem_toFinset, h]; exact Finset.mem_univ _
        have hlt := Finset.card_lt_card hsub
        rw [List.toFinset_card_of_nodup C.nodup, Finset.card_univ] at hlt
        omega
      obtain ⟨e, he, he_eq⟩ := List.mem_map.mp (hc_cov (⟨k.val, hk⟩, y, b))
      rw [List.mem_map]
      have hne := hexpand_ne e he
      refine ⟨(expand e).head hne, List.mem_flatMap.mpr ⟨e, he, List.head_mem hne⟩, ?_⟩
      rw [hexpand_head e he hne, he_eq]
      exact Prod.ext (Fin.ext rfl) rfl
    · have hk_cases : k.val = d₀ ∨ k.val = d₀ + 1 := by omega
      have harc_mem : ∀ (x : ZMod m) (hx : x ∈ S), ∀ u ∈ (fwdSeg d₀ m x (arcLen S hx)).map Prod.fst,
          u.1.val = d₀ ∨ u.1.val = d₀ + 1 → u ∈ (C.entries.flatMap expand).map Prod.fst := by
        intro x hx u hu hu_ring
        rw [List.mem_map] at hu ⊢
        rcases (Finset.mem_filter.mp hx).2 with hf | hr
        · obtain ⟨e0, he0, rfl⟩ := hu
          refine ⟨e0, List.mem_flatMap.mpr ⟨_, hf, ?_⟩, rfl⟩
          rwa [hexpand_fwd hx]
        · obtain ⟨e0, he0, he0_eq⟩ := hu
          have hne_f := fwdSeg_ne_nil d₀ m x (arcLen S hx)
          have hu_tail : u ∈ (fwdSeg d₀ m x (arcLen S hx)).tail.map Prod.fst := by
            have hcons : fwdSeg d₀ m x (arcLen S hx) =
                (fwdSeg d₀ m x (arcLen S hx)).head hne_f ::
                  (fwdSeg d₀ m x (arcLen S hx)).tail := (List.cons_head_tail hne_f).symm
            have he0_cases : e0 = (fwdSeg d₀ m x (arcLen S hx)).head hne_f ∨
                e0 ∈ (fwdSeg d₀ m x (arcLen S hx)).tail := by
              rw [hcons, List.mem_cons] at he0; exact he0
            rcases he0_cases with rfl | ht
            · have hhd_eq : (fwdSeg d₀ m x (arcLen S hx)).head hne_f =
                  ((⟨d₀ - 1, by omega⟩, x, true), 2) := by simp [fwdSeg]
              rw [hhd_eq] at he0_eq
              rw [← he0_eq] at hu_ring
              dsimp only at hu_ring
              omega
            · exact List.mem_map.mpr ⟨e0, ht, he0_eq⟩
          have hperm := map_fst_revSeg_perm q (fwdSeg d₀ m x (arcLen S hx)) hne_f
            (⟨0, by omega⟩, x + (q - 1), false)
          have hu_rev : u ∈ (revSeg q (fwdSeg d₀ m x (arcLen S hx))
              (⟨0, by omega⟩, x + (q - 1), false)).map Prod.fst :=
            hperm.mem_iff.mpr (List.mem_cons_of_mem _ hu_tail)
          obtain ⟨e1, he1, rfl⟩ := List.mem_map.mp hu_rev
          refine ⟨e1, List.mem_flatMap.mpr ⟨_, hr, ?_⟩, rfl⟩
          rwa [hexpand_rev hx]
      rcases hk_cases with hkd0 | hkd1
      · obtain ⟨⟨⟨x, hx⟩, t⟩, ht_eq, -⟩ := existsUnique_arc S hS y
        have hu_mem := mem_fwdSeg_d0 (d₀ := d₀) x t b
        have hu_target := harc_mem x hx _ hu_mem (Or.inl rfl)
        have hveq : (⟨d₀, by omega⟩, x + (t.val : ZMod m), b) = (k, y, b) :=
          Prod.ext (Fin.ext hkd0.symm) (Prod.ext ht_eq rfl)
        rwa [← hveq]
      · cases b
        · obtain ⟨⟨⟨x, hx⟩, t⟩, ht_eq, -⟩ := existsUnique_arc S hS y
          have hu_mem := mem_fwdSeg_d0_succ_false (d₀ := d₀) x t
          have hu_target := harc_mem x hx _ hu_mem (Or.inr rfl)
          have hveq : (⟨d₀ + 1, by omega⟩, x + (t.val : ZMod m), false) = (k, y, false) :=
            Prod.ext (Fin.ext hkd1.symm) (Prod.ext ht_eq rfl)
          rwa [← hveq]
        · obtain ⟨⟨⟨x, hx⟩, t⟩, ht_eq, -⟩ := existsUnique_arc S hS (y + 1)
          have hu_mem := mem_fwdSeg_d0_succ_true (d₀ := d₀) x t
          have hu_target := harc_mem x hx _ hu_mem (Or.inr rfl)
          have hveq : (⟨d₀ + 1, by omega⟩, x + (t.val : ZMod m) - 1, true) = (k, y, true) := by
            refine Prod.ext (Fin.ext hkd1.symm) (Prod.ext ?_ rfl)
            dsimp only at ht_eq
            linear_combination ht_eq
          rwa [← hveq]
  have hnodup : ((C.entries.flatMap expand).map Prod.fst).Nodup := by
    refine nodup_of_forall_mem_of_length_eq hcov ?_
    simp [hlen, ZMod.card]; ring
  have hwrap : ∃ e ∈ C.entries.flatMap expand, isWrap (d₀ + 2) e := by
    obtain ⟨x, hx⟩ := hS
    rcases (Finset.mem_filter.mp hx).2 with hf | hr
    · obtain ⟨e, he, hw⟩ := mem_fwdSeg_wrap (d₀ := d₀) x (arcLen_pos S hx)
      refine ⟨e, List.mem_flatMap.mpr ⟨_, hf, ?_⟩, hw⟩
      rwa [hexpand_fwd hx]
    · let seg := fwdSeg d₀ m x (arcLen S hx)
      have hne_f : seg ≠ [] := fwdSeg_ne_nil d₀ m x _
      have hgl_c : ((seg).getLast hne_f).2 = 2 := by
        have hb_ne : bRingSeg d₀ m x (arcLen S hx) ≠ [] := by
          simp [bRingSeg, List.ofFn_eq_nil_iff]; have := arcLen_pos S hx; omega
        have h1 : seg.getLast hne_f = (bRingSeg d₀ m x (arcLen S hx)).getLast hb_ne := by
          change (([(((⟨d₀ - 1, by omega⟩ : Fin (d₀ + 2)), x, true), 2)] ++ fRingSeg d₀ m x (arcLen S hx)) ++
            bRingSeg d₀ m x (arcLen S hx)).getLast hne_f = _
          exact List.getLast_append_of_ne_nil _ hb_ne
        rw [h1, List.getLast_eq_getElem]
        simp only [bRingSeg, List.length_ofFn, List.getElem_ofFn]
        have hpos := arcLen_pos S hx
        have hdiv : (2 * arcLen S hx - 1) / 2 = arcLen S hx - 1 := by omega
        have hmod : (2 * arcLen S hx - 1) % 2 = 1 := by omega
        have hnot : ¬ (arcLen S hx - 1) + 1 < arcLen S hx := by omega
        simp [hdiv, hmod, hnot]
      let rseg := revSeg q seg (⟨0, by omega⟩, x + (q - 1), false)
      have hne_r : rseg ≠ [] := revSeg_ne_nil q hne_f _
      have hrhead_mem : rseg.head hne_r ∈ expand (revWrap d₀ m q x) := by
        rw [hexpand_rev hx]; exact List.head_mem hne_r
      have hrhead_fst : (rseg.head hne_r).1 = (⟨0, by omega⟩, x + (q - 1), false) :=
        revSeg_head q seg hne_f _
      have hrhead_snd : (rseg.head hne_r).2 = 2 := by
        have hrev_head_snd : ∀ (s : List (BrickVertex (d₀ + 2) m × Fin 3)) (hs : s ≠ []) v,
            ((revSeg q s v).head (revSeg_ne_nil q hs v)).2 = (s.getLast hs).2 := by
          intro s
          induction s with
          | nil => intro hs; exact absurd rfl hs
          | cons a as ih =>
            intro _ v
            cases as with
            | nil => simp [revSeg]
            | cons a' as' =>
              simp only [revSeg]
              rw [List.head_append_of_ne_nil (revSeg_ne_nil q (by simp) v)]
              exact ih (by simp) v
        rw [hrev_head_snd seg hne_f _, hgl_c]
      refine ⟨rseg.head hne_r, List.mem_flatMap.mpr ⟨_, hr, hrhead_mem⟩, hrhead_snd, Or.inr ?_⟩
      simp [hrhead_fst]
  have hc1 : 2 ≤ d₀ + 2 → ∃ e ∈ C.entries.flatMap expand, e.2 = 1 := by
    intro _
    obtain ⟨x, hx⟩ := hS
    obtain ⟨e, he, hc⟩ := mem_fwdSeg_color1 (d₀ := d₀) x (arcLen_pos S hx)
    rcases (Finset.mem_filter.mp hx).2 with hf | hr
    · refine ⟨e, List.mem_flatMap.mpr ⟨_, hf, ?_⟩, hc⟩
      rwa [hexpand_fwd hx]
    · obtain ⟨e', he', hc'⟩ := (exists_mem_color_revSeg_iff q (fwdSeg d₀ m x (arcLen S hx))
        (⟨0, by omega⟩, x + (q - 1), false) 1).mpr ⟨e, he, hc⟩
      refine ⟨e', List.mem_flatMap.mpr ⟨_, hr, ?_⟩, hc'⟩
      rwa [hexpand_rev hx]
  exact
    { entries := C.entries.flatMap expand
      nodup := hnodup
      length_eq := hlen
      chain := hchain
      hasWrap := hwrap
      hasColor1 := hc1 }

end CaseStepTwo

/-! ### Case 3: `d = 1`, `2 ≤ m` -/

section CaseOne

/-- `B(1, m, 0)` for `2 ≤ m`. -/
def brickCycleOneZero (m : ℕ) [NeZero m] (hm : 2 ≤ m) : BrickCycle 1 m 0 :=
  let f : Fin (2 * m) → BrickVertex 1 m × Fin 3 := fun idx =>
    let t := idx.val / 2
    let b := decide (idx.val % 2 = 1)
    if b then ((0, -(t : ZMod m) - 1, true), if t + 1 < m then 0 else 2)
    else ((0, -(t : ZMod m), false), 1)
  { entries := List.ofFn f
    nodup := by
      rw [List.map_ofFn, List.nodup_ofFn]
      intro idx₁ idx₂ heq
      have hb : decide (idx₁.val % 2 = 1) = decide (idx₂.val % 2 = 1) := by
        have h := congrArg (Prod.snd ∘ Prod.snd) heq
        dsimp only [f] at h
        rcases Nat.mod_two_eq_zero_or_one idx₁.val with h1 | h1 <;>
          rcases Nat.mod_two_eq_zero_or_one idx₂.val with h2 | h2 <;> simp_all
      have ht_mod : idx₁.val / 2 = idx₂.val / 2 := by
        have hj := congrArg (Prod.fst ∘ Prod.snd) heq
        have hcast : ((idx₁.val / 2 : ℕ) : ZMod m) = ((idx₂.val / 2 : ℕ) : ZMod m) := by
          dsimp only [f] at hj
          rcases Nat.mod_two_eq_zero_or_one idx₁.val with h1 | h1 <;>
            rcases Nat.mod_two_eq_zero_or_one idx₂.val with h2 | h2 <;>
            simp_all
        have h1 : idx₁.val / 2 < m := by omega
        have h2 : idx₂.val / 2 < m := by omega
        have hv := congrArg ZMod.val hcast
        rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
      have hmod2 : idx₁.val % 2 = idx₂.val % 2 := by
        rcases Nat.mod_two_eq_zero_or_one idx₁.val with h | h <;>
          rcases Nat.mod_two_eq_zero_or_one idx₂.val with h' | h' <;> simp_all
      apply Fin.ext; omega
    length_eq := by simp
    chain := by
      refine isCyclicBrickChain_of_forall_getElem fun n hn => ?_
      simp only [List.length_ofFn, List.getElem_ofFn] at hn ⊢
      rcases Nat.mod_two_eq_zero_or_one n with hb0 | hb1
      · have hlt : n + 1 < 2 * m := by omega
        have hdiv : (n + 1) / 2 = n / 2 := by omega
        have hmod : (n + 1) % 2 = 1 := by omega
        simp [Nat.mod_eq_of_lt hlt, hb0, hdiv, hmod, f, brickStep]
      · by_cases htm : n / 2 + 1 < m
        · have hlt : n + 1 < 2 * m := by omega
          have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
          have hmod : (n + 1) % 2 = 0 := by omega
          simp [Nat.mod_eq_of_lt hlt, hb1, hdiv, hmod, htm, f, brickStep]
          ring
        · have ht_eq : n / 2 = m - 1 := by omega
          have hn_eq : n + 1 = 2 * m := by omega
          have hm0 : (n + 1) % (2 * m) = 0 := by simp [hn_eq]
          have hnot : ¬ m - 1 + 1 < m := by omega
          simp [hm0, hb1, ht_eq, hnot, f, brickStep]
          have hc : ((m - 1 : ℕ) : ZMod m) + 1 = 0 := by
            rw [← Nat.cast_one (R := ZMod m), ← Nat.cast_add, Nat.sub_add_cancel (by omega),
              ZMod.natCast_self]
          linear_combination hc
    hasWrap := by
      refine ⟨f ⟨2 * m - 1, by omega⟩, List.mem_ofFn.mpr ⟨_, rfl⟩, ?_⟩
      have h1 : (2 * m - 1) / 2 = m - 1 := by omega
      have h2 : (2 * m - 1) % 2 = 1 := by omega
      have h3 : ¬ (m - 1) + 1 < m := by omega
      simp [f, h1, h2, h3, isWrap]
    hasColor1 := by omega }

/-- `B(1, m, 1)` for `2 ≤ m`. -/
def brickCycleOneOne (m : ℕ) [NeZero m] (hm : 2 ≤ m) : BrickCycle 1 m 1 :=
  let f : Fin (2 * m) → BrickVertex 1 m × Fin 3 := fun idx =>
    let t := idx.val / 2
    let b := decide (idx.val % 2 = 1)
    ((0, 1 + (t : ZMod m), b), if b then (if t + 1 < m then 1 else 2) else 0)
  { entries := List.ofFn f
    nodup := by
      rw [List.map_ofFn, List.nodup_ofFn]
      intro idx₁ idx₂ heq
      have hb : decide (idx₁.val % 2 = 1) = decide (idx₂.val % 2 = 1) :=
        congrArg (Prod.snd ∘ Prod.snd) heq
      have ht : idx₁.val / 2 = idx₂.val / 2 := by
        have hj : (1 : ZMod m) + ((idx₁.val / 2 : ℕ) : ZMod m) =
            1 + ((idx₂.val / 2 : ℕ) : ZMod m) := congrArg (Prod.fst ∘ Prod.snd) heq
        have hcast : ((idx₁.val / 2 : ℕ) : ZMod m) = ((idx₂.val / 2 : ℕ) : ZMod m) := by
          linear_combination hj
        have hv := congrArg ZMod.val hcast
        rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      have hmod2 : idx₁.val % 2 = idx₂.val % 2 := by
        rcases Nat.mod_two_eq_zero_or_one idx₁.val with h | h <;>
          rcases Nat.mod_two_eq_zero_or_one idx₂.val with h' | h' <;> simp_all
      apply Fin.ext; omega
    length_eq := by simp
    chain := by
      refine isCyclicBrickChain_of_forall_getElem fun n hn => ?_
      simp only [List.length_ofFn, List.getElem_ofFn] at hn ⊢
      rcases Nat.mod_two_eq_zero_or_one n with hb0 | hb1
      · have hlt : n + 1 < 2 * m := by omega
        have hdiv : (n + 1) / 2 = n / 2 := by omega
        have hmod : (n + 1) % 2 = 1 := by omega
        simp [Nat.mod_eq_of_lt hlt, hb0, hdiv, hmod, f, brickStep]
      · by_cases htm : n / 2 + 1 < m
        · have hlt : n + 1 < 2 * m := by omega
          have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
          have hmod : (n + 1) % 2 = 0 := by omega
          simp [Nat.mod_eq_of_lt hlt, hb1, hdiv, hmod, htm, f, brickStep]
          ring
        · have ht_eq : n / 2 = m - 1 := by omega
          have hn_eq : n + 1 = 2 * m := by omega
          have hm0 : (n + 1) % (2 * m) = 0 := by simp [hn_eq]
          simp [hm0, hb1, ht_eq, f, brickStep]
          have hnot : ¬ m - 1 + 1 < m := by omega
          simp only [hnot, ↓reduceIte]
          have hc : ((m - 1 : ℕ) : ZMod m) + 1 = 0 := by
            rw [← Nat.cast_one (R := ZMod m), ← Nat.cast_add, Nat.sub_add_cancel (by omega),
              ZMod.natCast_self]
          refine Prod.ext rfl (Prod.ext ?_ rfl)
          linear_combination -hc
    hasWrap := by
      refine ⟨f ⟨2 * m - 1, by omega⟩, List.mem_ofFn.mpr ⟨_, rfl⟩, ?_⟩
      have h1 : (2 * m - 1) / 2 = m - 1 := by omega
      have h2 : (2 * m - 1) % 2 = 1 := by omega
      have h3 : ¬ (m - 1) + 1 < m := by omega
      simp [f, h1, h2, h3, isWrap]
    hasColor1 := by omega }

/-- `B(1, m, q)` when `Nat.Coprime m q.val` (`2 ≤ m`). -/
def brickCycleOneCoprime (m : ℕ) [NeZero m] (hm : 2 ≤ m) (q : ZMod m)
    (hcop : Nat.Coprime m q.val) : BrickCycle 1 m q :=
  let f : Fin (2 * m) → BrickVertex 1 m × Fin 3 := fun idx =>
    let t := idx.val / 2
    let b := decide (idx.val % 2 = 1)
    ((0, (t : ZMod m) * q, b), if b then 2 else 0)
  { entries := List.ofFn f
    nodup := by
      rw [List.map_ofFn, List.nodup_ofFn]
      intro idx₁ idx₂ heq
      have hb : decide (idx₁.val % 2 = 1) = decide (idx₂.val % 2 = 1) :=
        congrArg (Prod.snd ∘ Prod.snd) heq
      have ht : idx₁.val / 2 = idx₂.val / 2 := by
        have hj : ((idx₁.val / 2 : ℕ) : ZMod m) * q = ((idx₂.val / 2 : ℕ) : ZMod m) * q :=
          congrArg (Prod.fst ∘ Prod.snd) heq
        let u := ZMod.unitOfCoprime q.val hcop.symm
        have hu : (u : ZMod m) = q := by
          rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
        have hmul : ((idx₁.val / 2 : ℕ) : ZMod m) * (u : ZMod m) =
            ((idx₂.val / 2 : ℕ) : ZMod m) * (u : ZMod m) := by rwa [hu]
        have hcast : ((idx₁.val / 2 : ℕ) : ZMod m) = ((idx₂.val / 2 : ℕ) : ZMod m) := by
          have := congrArg (· * ((u⁻¹ : (ZMod m)ˣ) : ZMod m)) hmul
          simpa [mul_assoc] using this
        have hv := congrArg ZMod.val hcast
        rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      have hmod2 : idx₁.val % 2 = idx₂.val % 2 := by
        rcases Nat.mod_two_eq_zero_or_one idx₁.val with h | h <;>
          rcases Nat.mod_two_eq_zero_or_one idx₂.val with h' | h' <;> simp_all
      apply Fin.ext; omega
    length_eq := by simp
    chain := by
      refine isCyclicBrickChain_of_forall_getElem fun n hn => ?_
      simp only [List.length_ofFn, List.getElem_ofFn] at hn ⊢
      rcases Nat.mod_two_eq_zero_or_one n with hb0 | hb1
      · have hlt : n + 1 < 2 * m := by omega
        have hdiv : (n + 1) / 2 = n / 2 := by omega
        have hmod : (n + 1) % 2 = 1 := by omega
        simp [Nat.mod_eq_of_lt hlt, hb0, hdiv, hmod, f, brickStep]
      · by_cases htm : n / 2 + 1 < m
        · have hlt : n + 1 < 2 * m := by omega
          have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
          have hmod : (n + 1) % 2 = 0 := by omega
          simp [Nat.mod_eq_of_lt hlt, hb1, hdiv, hmod, f, brickStep]
          ring
        · have ht_eq : n / 2 = m - 1 := by omega
          have hn_eq : n + 1 = 2 * m := by omega
          have hm0 : (n + 1) % (2 * m) = 0 := by simp [hn_eq]
          simp [hm0, hb1, ht_eq, f, brickStep]
          have hc : ((m - 1 : ℕ) : ZMod m) + 1 = 0 := by
            rw [← Nat.cast_one (R := ZMod m), ← Nat.cast_add, Nat.sub_add_cancel (by omega),
              ZMod.natCast_self]
          linear_combination -q * hc
    hasWrap := by
      refine ⟨f ⟨1, by omega⟩, List.mem_ofFn.mpr ⟨_, rfl⟩, ?_⟩
      simp [f, isWrap]
    hasColor1 := by omega }

/-- Swap exit colors `1` and `2` when dualizing `B(g, m / g, v)` to `B(1, m, q)`. -/
def swap12 : Fin 3 → Fin 3
  | 0 => 0
  | 1 => 2
  | 2 => 1

/-- Dualizing a Hamiltonian cycle in `B(g, m / g, u⁻¹)` to `B(1, m, q)` when
`g = gcd m q.val` satisfies `2 ≤ g < m`. -/
def brickCycleOneLift (m g : ℕ) [NeZero m] [NeZero g] (hg2 : 2 ≤ g) (hgm : g ∣ m)
    (q : ZMod m) (hgs : g ∣ q.val) (hcop : Nat.Coprime (m / g) (q.val / g))
    (hm'_pos : NeZero (m / g))
    (C : BrickCycle g (m / g) ((ZMod.unitOfCoprime (q.val / g) hcop.symm)⁻¹ : (ZMod (m / g))ˣ)) :
    BrickCycle 1 m q :=
  let m' := m / g
  let u := q.val / g
  let v : ZMod m' := ((ZMod.unitOfCoprime u hcop.symm)⁻¹ : (ZMod m')ˣ)
  let φ : BrickVertex g m' → BrickVertex 1 m := fun (k, j, b) =>
    (0, (k.val : ZMod m) + (j.val : ZMod m) * q, b)
  have hgm_eq : g * m' = m := Nat.mul_div_cancel' hgm
  have hu_eq : u * g = q.val := Nat.div_mul_cancel hgs
  have hq_eq : (u : ZMod m) * (g : ZMod m) = q := by
    rw [← Nat.cast_mul, hu_eq, ZMod.natCast_zmod_val]
  have hm'q : (m' : ZMod m) * q = 0 := by
    have h0 : (m' : ZMod m) * (g : ZMod m) = 0 := by
      rw [← Nat.cast_mul, mul_comm, hgm_eq, ZMod.natCast_self]
    calc (m' : ZMod m) * q = (m' : ZMod m) * ((u : ZMod m) * (g : ZMod m)) := by rw [hq_eq]
      _ = (u : ZMod m) * ((m' : ZMod m) * (g : ZMod m)) := by ring
      _ = 0 := by rw [h0, mul_zero]
  have hv_q : (v.val : ZMod m) * q = (g : ZMod m) := by
    have hvu : ((v.val * u : ℕ) : ZMod m') = 1 := by
      have h1 := congrArg (Units.val : (ZMod m')ˣ → ZMod m')
        (inv_mul_cancel (ZMod.unitOfCoprime u hcop.symm))
      rw [Units.val_mul, Units.val_one, ZMod.coe_unitOfCoprime] at h1
      simp [v, Nat.cast_mul, h1]
    have hsubZ : (((v.val : ℤ) * (u : ℤ) - 1 : ℤ) : ZMod m') = 0 := by
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, sub_eq_zero]
      simpa [Nat.cast_mul] using hvu
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsubZ
    obtain ⟨c, hc⟩ := hsubZ
    have hmul : (v.val : ZMod m) * q = (((v.val : ℤ) * (u : ℤ) : ℤ) : ZMod m) * (g : ZMod m) := by
      rw [← hq_eq]; push_cast; ring
    rw [hmul, show (v.val : ℤ) * (u : ℤ) = 1 + (m' : ℤ) * c by linarith]
    push_cast
    have hm_zero : ((m' : ZMod m) * (g : ZMod m)) = 0 := by
      rw [← Nat.cast_mul, mul_comm, hgm_eq, ZMod.natCast_self]
    calc (1 + (m' : ZMod m) * (c : ZMod m)) * (g : ZMod m)
        = (g : ZMod m) + (c : ZMod m) * ((m' : ZMod m) * (g : ZMod m)) := by ring
      _ = (g : ZMod m) := by rw [hm_zero, mul_zero, add_zero]
  have hφ_inj : Function.Injective φ := by
    intro ⟨k₁, j₁, b₁⟩ ⟨k₂, j₂, b₂⟩ heq
    have hb : b₁ = b₂ := congrArg (Prod.snd ∘ Prod.snd) heq
    have hj_eq : (k₁.val : ZMod m) + (j₁.val : ZMod m) * q =
        (k₂.val : ZMod m) + (j₂.val : ZMod m) * q := congrArg (Prod.fst ∘ Prod.snd) heq
    have hj1 : ((j₁.val : ℤ) : ZMod m) * (u : ℤ) * (g : ℤ) = (j₁.val : ZMod m) * q := by
      rw [← hq_eq]; simp [mul_assoc]
    have hj2 : ((j₂.val : ℤ) : ZMod m) * (u : ℤ) * (g : ℤ) = (j₂.val : ZMod m) * q := by
      rw [← hq_eq]; simp [mul_assoc]
    have hdiff : ((((j₂.val : ℤ) - (j₁.val : ℤ)) * (u : ℤ) : ℤ) : ZMod m) * (g : ZMod m) =
        (((k₁.val : ℤ) - (k₂.val : ℤ) : ℤ) : ZMod m) := by
      simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast]
      rw [← hj1, ← hj2] at hj_eq
      push_cast at hj_eq ⊢
      linear_combination -hj_eq
    have hk_sub : (k₁.val : ℤ) - (k₂.val : ℤ) = 0 :=
      zmod_eq_zero_of_abs_lt hgm ((j₂.val - j₁.val) * u) _ (by omega) hdiff
    have hk_eq : k₁ = k₂ := Fin.ext (by omega)
    have hmul_j : (j₁.val : ZMod m) * ((u : ZMod m) * (g : ZMod m)) =
        (j₂.val : ZMod m) * ((u : ZMod m) * (g : ZMod m)) := by
      rw [hq_eq]
      rw [hk_eq] at hj_eq
      linear_combination hj_eq
    have hj_val : j₁.val = j₂.val :=
      eq_of_nat_mul_u_g_eq_zero (by omega) (by rw [mul_comm, hgm_eq]) hcop
        (ZMod.val_lt j₁) (ZMod.val_lt j₂) hmul_j
    have hj_eq' : j₁ = j₂ := ZMod.val_injective m' hj_val
    subst hk_eq hj_eq' hb; rfl
  have hstep : ∀ (x : BrickVertex g m') (c : Fin 3),
      φ (brickStep g m' v x c) = brickStep 1 m q (φ x) (swap12 c) := by
    intro ⟨k, j, b⟩ c
    have hzadd : ∀ (x y : ZMod m'), (((x + y).val : ℕ) : ZMod m) * q =
        (x.val : ZMod m) * q + (y.val : ZMod m) * q := by
      intro x y
      have hm'_pos_nat : 0 < m' := Nat.pos_of_ne_zero (NeZero.ne m')
      have hv_eq : (x + y).val = (x.val + y.val) % m' := ZMod.val_add x y
      have hmod := Nat.div_add_mod (x.val + y.val) m'
      have hnat : ((x + y).val : ZMod m) + (((x.val + y.val) / m' : ℕ) : ZMod m) * (m' : ZMod m) =
          (x.val : ZMod m) + (y.val : ZMod m) := by
        rw [← Nat.cast_mul, ← Nat.cast_add, hv_eq, add_comm, mul_comm, hmod, Nat.cast_add]
      calc (((x + y).val : ℕ) : ZMod m) * q
          = ((x.val : ZMod m) + (y.val : ZMod m) -
              (((x.val + y.val) / m' : ℕ) : ZMod m) * (m' : ZMod m)) * q := by
            rw [show ((x + y).val : ZMod m) = (x.val : ZMod m) + (y.val : ZMod m) -
              (((x.val + y.val) / m' : ℕ) : ZMod m) * (m' : ZMod m) by linear_combination hnat]
        _ = (x.val : ZMod m) * q + (y.val : ZMod m) * q -
              (((x.val + y.val) / m' : ℕ) : ZMod m) * ((m' : ZMod m) * q) := by ring
        _ = (x.val : ZMod m) * q + (y.val : ZMod m) * q := by rw [hm'q, mul_zero, sub_zero]
    have h1_mul_q : ((1 : ZMod m').val : ZMod m) * q = q := by
      have hm'_pos_nat : 0 < m' := Nat.pos_of_ne_zero (NeZero.ne m')
      by_cases hm'1 : m' = 1
      · have h0 : (m' : ZMod m) * q = 0 := hm'q
        have h1' : (1 : ZMod m') = 0 := by
          have : Subsingleton (ZMod m') := by rw [hm'1]; infer_instance
          exact Subsingleton.elim 1 0
        rw [h1', ZMod.val_zero, Nat.cast_zero, zero_mul]
        simpa [hm'1] using h0.symm
      · have hgt : 1 < m' := by omega
        rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hgt, Nat.cast_one, one_mul]
    have hj_add : (((j + 1 : ZMod m').val : ZMod m) * q) = (j.val : ZMod m) * q + q := by
      rw [hzadd j 1, h1_mul_q]
    have hj_sub : (((j - 1 : ZMod m').val : ZMod m) * q) = (j.val : ZMod m) * q - q := by
      have h := hzadd (j - 1) 1
      rw [show j - 1 + 1 = j by ring, h1_mul_q] at h
      linear_combination -h
    have hj_v : (((j + v : ZMod m').val : ZMod m) * q) = (j.val : ZMod m) * q + (g : ZMod m) := by
      rw [hzadd j v, hv_q]
    have hj_sub_v : (((j - v : ZMod m').val : ZMod m) * q) = (j.val : ZMod m) * q - (g : ZMod m) := by
      have h := hzadd (j - v) v
      rw [show j - v + v = j by ring, hv_q] at h
      linear_combination -h
    have hsw0 : swap12 0 = 0 := rfl
    have hsw1 : swap12 1 = 2 := rfl
    have hsw2 : swap12 2 = 1 := rfl
    fin_cases c
    · cases b <;> simp [φ, hsw0, brickStep]
    · cases b
      · change φ (brickStep g m' v (k, j, false) 1) = brickStep 1 m q (φ (k, j, false)) 2
        simp only [φ, brickStep, hj_sub, Fin.val_zero, lt_irrefl, ↓reduceDIte]
        refine Prod.ext rfl (Prod.ext ?_ rfl); ring
      · change φ (brickStep g m' v (k, j, true) 1) = brickStep 1 m q (φ (k, j, true)) 2
        simp only [φ, brickStep, hj_add, Fin.val_zero, Nat.zero_add, lt_irrefl, ↓reduceDIte]
        refine Prod.ext rfl (Prod.ext ?_ rfl); ring
    · cases b
      · change φ (brickStep g m' v (k, j, false) 2) = brickStep 1 m q (φ (k, j, false)) 1
        by_cases hk : 0 < k.val
        · simp only [φ, brickStep, hk, ↓reduceDIte]
          have hsub : ((k.val - 1 : ℕ) : ZMod m) = (k.val : ZMod m) - 1 := by
            rw [← Nat.cast_one (R := ZMod m), eq_sub_iff_add_eq, ← Nat.cast_add,
              Nat.sub_add_cancel hk]
          rw [hsub]; ring_nf
        · have hk0 : k.val = 0 := by omega
          simp only [φ, brickStep, hk, ↓reduceDIte, hj_sub_v]
          have hsub : ((g - 1 : ℕ) : ZMod m) = (g : ZMod m) - 1 := by
            rw [← Nat.cast_one (R := ZMod m), eq_sub_iff_add_eq, ← Nat.cast_add,
              Nat.sub_add_cancel (by omega)]
          rw [hk0, Nat.cast_zero, zero_add, hsub]
          ring_nf
      · change φ (brickStep g m' v (k, j, true) 2) = brickStep 1 m q (φ (k, j, true)) 1
        by_cases hk : k.val + 1 < g
        · simp only [φ, brickStep, hk, ↓reduceDIte, Nat.cast_add, Nat.cast_one]
          ring_nf
        · have hkg : k.val + 1 = g := by omega
          simp only [φ, brickStep, hk, ↓reduceDIte, hj_v, Nat.cast_zero, zero_add]
          have hk1 : (k.val : ZMod m) + 1 = (g : ZMod m) := by
            rw [← Nat.cast_one (R := ZMod m), ← Nat.cast_add, hkg]
          refine Prod.ext rfl (Prod.ext ?_ rfl)
          linear_combination -hk1
  { entries := C.entries.map fun e => (φ e.1, swap12 e.2)
    nodup := by
      have hmap : (C.entries.map fun e => (φ e.1, swap12 e.2)).map Prod.fst =
          (C.entries.map Prod.fst).map φ := by simp [List.map_map]
      rw [hmap]
      exact C.nodup.map hφ_inj
    length_eq := by
      simp only [List.length_map, C.length_eq]
      calc 2 * g * m' = 2 * (g * m') := by ring
        _ = 2 * 1 * m := by rw [hgm_eq, mul_one]
    chain := by
      refine isCyclicBrickChain_of_forall_getElem fun i hi => ?_
      simp only [List.length_map] at hi ⊢
      have hlen_pos : 0 < C.entries.length := by omega
      have hmod_lt : (i + 1) % C.entries.length < C.entries.length := Nat.mod_lt _ hlen_pos
      simp only [List.getElem_map]
      rw [← hstep]
      exact congrArg φ (C.chain _ (mem_zip_rotate_iff_exists_getElem.mpr ⟨i, hi, rfl⟩))
    hasWrap := by
      obtain ⟨e, he, hc1⟩ := C.hasColor1 hg2
      refine ⟨(φ e.1, swap12 e.2), List.mem_map.mpr ⟨e, he, rfl⟩, ?_, ?_⟩
      · simp [hc1, swap12]
      · cases hb : e.1.2.2
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
    hasColor1 := by omega }

end CaseOne

/-! ### Main existence theorem for all `B(d, m, q)` -/

private def BrickCycle.castD {d d' m : ℕ} [NeZero d] [NeZero d'] [NeZero m] {q : ZMod m}
    (h : d = d') (C : BrickCycle d m q) : BrickCycle d' m q := by
  subst h; exact C

private theorem exists_brickCycle_aux :
    ∀ (m : ℕ) [NeZero m] (d : ℕ) [NeZero d] (q : ZMod m), Nonempty (BrickCycle d m q) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ihm =>
    intro hm_nz d hd_nz q
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)) with rfl | hm1
    · exact ⟨brickCycleMOne d q⟩
    · have hm2 : 2 ≤ m := hm1
      clear hm1
      revert hd_nz q
      induction d using Nat.strong_induction_on with
      | ind d ihd =>
        intro hd_nz q
        by_cases hev : d % 2 = 0
        · have hk_ne : NeZero (d / 2) := ⟨by have := NeZero.ne d; omega⟩
          have hd_eq : 2 * (d / 2) = d := by omega
          exact ⟨(@brickCycleEven (d / 2) m hk_ne _ q).castD hd_eq⟩
        · by_cases hd1 : d = 1
          · subst hd1
            by_cases hq0 : q = 0
            · subst hq0; exact ⟨brickCycleOneZero m hm2⟩
            · by_cases hq1 : q = 1
              · subst hq1; exact ⟨brickCycleOneOne m hm2⟩
              · by_cases hcop : Nat.Coprime m q.val
                · exact ⟨brickCycleOneCoprime m hm2 q hcop⟩
                · set g := Nat.gcd m q.val
                  have hm_pos : 0 < m := by omega
                  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q.val hm_pos
                  have hg1 : g ≠ 1 := fun h => hcop (Nat.coprime_iff_gcd_eq_one.mpr h)
                  have hg2 : 2 ≤ g := by omega
                  have hgm : g ∣ m := Nat.gcd_dvd_left m q.val
                  have hgs : g ∣ q.val := Nat.gcd_dvd_right m q.val
                  have hq_pos : 0 < q.val := by
                    by_contra h0
                    have hqv : q.val = 0 := by omega
                    have : q = 0 := by rw [← ZMod.natCast_zmod_val q, hqv, Nat.cast_zero]
                    exact hq0 this
                  have hq_lt : q.val < m := ZMod.val_lt q
                  have hg_le_q : g ≤ q.val := Nat.le_of_dvd hq_pos hgs
                  have hgm_lt : m / g < m := Nat.div_lt_self hm_pos hg2
                  have hm'_pos : 0 < m / g := Nat.div_pos (Nat.le_of_dvd hm_pos hgm) hg_pos
                  have hcop' : Nat.Coprime (m / g) (q.val / g) :=
                    Nat.coprime_div_gcd_div_gcd hg_pos
                  have hg_nz : NeZero g := ⟨by omega⟩
                  have hm'_nz : NeZero (m / g) := ⟨by omega⟩
                  let v : ZMod (m / g) :=
                    ((ZMod.unitOfCoprime (q.val / g) hcop'.symm)⁻¹ : (ZMod (m / g))ˣ)
                  obtain ⟨C'⟩ := ihm (m / g) hgm_lt g v
                  exact ⟨@brickCycleOneLift m g _ hg_nz hg2 hgm q hgs hcop' hm'_nz C'⟩
          · have hd_ge3 : 3 ≤ d := by
              have := NeZero.ne d; omega
            have hd0_nz : NeZero (d - 2) := ⟨by omega⟩
            obtain ⟨C₀⟩ := ihd (d - 2) (by omega) (q - 1)
            have hd_eq : (d - 2) + 2 = d := by omega
            exact ⟨(@brickCycleStepTwo (d - 2) m hd0_nz _ hm2 q C₀).castD hd_eq⟩

/-- Every brick-product graph `B(d, m, q)` (`1 ≤ d`, `1 ≤ m`) admits a Hamiltonian cycle
using at least one wrap-around rung (and at least one color-`1` edge when `2 ≤ d`). -/
theorem exists_brickCycle (d m : ℕ) [NeZero d] [NeZero m] (q : ZMod m) :
    Nonempty (BrickCycle d m q) :=
  exists_brickCycle_aux m d q

end BrickHamiltonian
