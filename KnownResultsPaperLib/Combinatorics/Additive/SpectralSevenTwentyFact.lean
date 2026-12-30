module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralPairTree
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyClasses
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyOrd9

/-!
# Checking the 38 case trees for 60 onsets on 720 pulses

Extends `SpectralPairTree` with the two kinds of facts specific to `720 = 2⁴ · 3² · 5`, `k = 60`:

* `Fact720.missing p m` for `(p, m) = (3, 80)` or `(5, 144)`: backed by
  `exists_missing_order_80_of_not_tiling` and `exists_missing_order_144_of_not_tiling`.
* `Fact720.classSqGe side s val` / `Fact720.classSqLe side s val`: lower and upper bounds on
  `pairsDvd A s` (`side = true`) or `pairsDvd B s` (`side = false`), enforced via the side-tag
  bits `2 * c.size` and `2 * c.size + 1` in `PackedFarkas.Known`.

If the tree for a pattern `(m3a, lo9a, hi9a, m3b, lo9b, hi9b)` checks with `decide +kernel`, then
no spectral pair `(A, B)` of size `60` in `ℤ/720` can have those `M₃` and `M₉` values, unless both `A` and
`B` tile (`TilingCanons.false_of_check_720`). No inequality used says which side does not tile.
-/

@[expose] public section

namespace TilingCanons

open ZMod PackedFarkas

/-- The fixed cycle `720` with `60` onsets. -/
def cycle720 : Cycle where
  n := 720
  k := 60
  orders := [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80,
    90, 120, 144, 180, 240, 360, 720]
  primes := [(2, 4), (3, 2), (5, 1)]

instance : NeZero cycle720.n := ⟨by norm_num [cycle720]⟩

theorem cycle720_valid : cycle720.Valid := by decide +kernel

/-- Inequalities for a pattern `(m3a, lo9a, hi9a, m3b, lo9b, hi9b)` on `720, 60`. -/
inductive Fact720
  /-- Any general inequality from `SpectralPairTree.Fact`, except a clause: a clause holds only for the
  side that does not tile, and here that may be either side. -/
  | base (f : Fact)
  /-- Missing order modulo `80` (`p = 3`) or `144` (`p = 5`), for a non-tiling pair. -/
  | missing (p m : ℕ)
  /-- `val ≤ pairsDvd (V side) s` (side `true` = `A`, side `false` = `B`). -/
  | classSqGe (side : Bool) (s val : ℕ)
  /-- `pairsDvd (V side) s ≤ val` (side `true` = `A`, side `false` = `B`). -/
  | classSqLe (side : Bool) (s val : ℕ)
  /-- Three distinct prime powers `p ^ u, p ^ v, p ^ w` (`p ∈ {2, 3}`) cannot all occur on one side
  since `p ^ 3 ∤ 60`. -/
  | primePowThree (p u v w : ℕ)

/-- Weights of a `Fact720`. -/
def Fact720.weight : Fact720 → ℕ → ℤ
  | .base f, d => cycle720.weight f d
  | .missing _ _, _ => 0
  | .classSqGe _ s _, d => cycle720.agree s d
  | .classSqLe _ s _, d => -cycle720.agree s d
  | .primePowThree _ _ _ _, _ => 0

/-- Lower bound of a `Fact720`. -/
def Fact720.bound : Fact720 → ℤ
  | .base f => cycle720.bound f
  | .missing _ _ => 1
  | .classSqGe _ _ val => val
  | .classSqLe _ _ val => -val
  | .primePowThree _ _ _ _ => 1

/-- `need` bitmask of a `Fact720` (uses side-tag bits `2 * size` for `A`, `2 * size + 1` for `B`). -/
def Fact720.need : Fact720 → ℕ
  | .base f => cycle720.need f
  | .missing _ _ => 0
  | .classSqGe side _ _ | .classSqLe side _ _ =>
    2 ^ pos (if side then 2 * cycle720.size else 2 * cycle720.size + 1)
  | .primePowThree p u v w =>
    cycle720.present (· == p ^ u) ||| cycle720.present (· == p ^ v) ||| cycle720.present (· == p ^ w)

/-- `any` bitmask list of a `Fact720`. -/
def Fact720.any : Fact720 → List ℕ
  | .base f => cycle720.any f
  | .missing p m => (cycle720.orders.filter fun d => decide (d ≠ 1 ∧ d ∣ m)).map fun d =>
      cycle720.present fun d' => decide (∃ i < 10, d' = p ^ i * d)
  | .classSqGe _ _ _ | .classSqLe _ _ _ | .primePowThree _ _ _ _ => []

/-- The packed row of a `Fact720`. -/
def Fact720.toRow (f : Fact720) : Row :=
  cycle720.row f.weight f.bound f.need f.any false

/-- Parameter validity for a `Fact720` with respect to `(m3a, lo9a, hi9a, m3b, lo9b, hi9b)`. -/
def Fact720.Ok (m3a lo9a hi9a m3b lo9b hi9b : ℕ) : Fact720 → Prop
  | .base f => cycle720.Ok f ∧ f.isClause = false
  | .missing p m => (p = 3 ∧ m = 80) ∨ (p = 5 ∧ m = 144)
  | .classSqGe side s val =>
    (s = 3 ∧ val = if side then m3a else m3b) ∨ (s = 9 ∧ val = if side then lo9a else lo9b)
  | .classSqLe side s val =>
    (s = 3 ∧ val = if side then m3a else m3b) ∨ (s = 9 ∧ val = if side then hi9a else hi9b)
  | .primePowThree p u v w =>
    (p = 2 ∧ 1 ≤ u ∧ u < v ∧ v < w ∧ w ≤ 4) ∨ (p = 3 ∧ 1 ≤ u ∧ u < v ∧ v < w ∧ w ≤ 2)

instance (m3a lo9a hi9a m3b lo9b hi9b : ℕ) :
    DecidablePred (Fact720.Ok m3a lo9a hi9a m3b lo9b hi9b) :=
  fun f => by cases f <;> unfold Fact720.Ok <;> infer_instance

/-- Coefficient size check for a `Fact720`. -/
def Fact720.Small (f : Fact720) : Prop :=
  ∀ j < cycle720.size,
    -16384 ≤ (if j = 0 then cycle720.k * f.weight 1 - f.bound else f.weight (cycle720.ord j)) ∧
      (if j = 0 then cycle720.k * f.weight 1 - f.bound else f.weight (cycle720.ord j)) ≤ 16384

instance : DecidablePred Fact720.Small := fun f => by unfold Fact720.Small; infer_instance

/-- Compiled check for a `Data Fact720` table. -/
def Compiled720 (m3a lo9a hi9a m3b lo9b hi9b : ℕ) (P : Data Fact720) : Prop :=
  P.base = 2 ^ (40 * cycle720.size) ∧
    P.half = pack (fun _ => 2 ^ 39) cycle720.size ∧
    P.off = pack (fun _ => 16384) cycle720.size ∧
    P.moves = (List.range cycle720.size).map cycle720.move ∧
    P.rows.All fun f r => f.Ok m3a lo9a hi9a m3b lo9b hi9b ∧ f.Small ∧ r = f.toRow

/-- The packed data shared by all the patterns, with the given rows. -/
def data720 (rows : Table Fact720) : Data Fact720 where
  base := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  half := 0x800000000080000000008000000000800000000080000000008000000000800000000080000000008000000000800000000080000000008000000000800000000080000000008000000000800000000080000000008000000000800000000080000000008000000000800000000080000000008000000000800000000080000000008000000000800000000080000000008000000000
  off := 0x400000000040000000004000000000400000000040000000004000000000400000000040000000004000000000400000000040000000004000000000400000000040000000004000000000400000000040000000004000000000400000000040000000004000000000400000000040000000004000000000400000000040000000004000000000400000000040000000004000
  moves := [0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000, 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
  rows := rows

/-- The mark of side `A`: only an inequality on the classes of `A` asks for it. -/
def stateA : ℕ := 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- The mark of side `B`. -/
def stateB : ℕ := 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem stateA_eq : stateA = 2 ^ pos (2 * cycle720.size) := by decide +kernel

theorem stateB_eq : stateB = 2 ^ pos (2 * cycle720.size + 1) := by decide +kernel

/-- What is left to check of the rows of one pattern. -/
def RowsOk720 (m3a lo9a hi9a m3b lo9b hi9b : ℕ) (rows : Table Fact720) : Prop :=
  rows.All fun f r => f.Ok m3a lo9a hi9a m3b lo9b hi9b ∧ f.Small ∧ r = f.toRow

instance (m3a lo9a hi9a m3b lo9b hi9b : ℕ) :
    DecidablePred (RowsOk720 m3a lo9a hi9a m3b lo9b hi9b) :=
  fun _ => by unfold RowsOk720; infer_instance

theorem compiled720_data720 {m3a lo9a hi9a m3b lo9b hi9b : ℕ} {rows : Table Fact720}
    (h : RowsOk720 m3a lo9a hi9a m3b lo9b hi9b rows) :
    Compiled720 m3a lo9a hi9a m3b lo9b hi9b (data720 rows) :=
  ⟨by dsimp only [data720]; decide +kernel, by dsimp only [data720]; decide +kernel,
    by dsimp only [data720]; decide +kernel, by dsimp only [data720]; decide +kernel, h⟩

/-- **Soundness of a checked `720, 60` tree.** If the tree checks at the initial side-tag states
`(2 ^ pos 60, 2 ^ pos 61)`, then no spectral pair `(A, B)` of size `60` in `ℤ/720`, of which one side at
least does not tile, satisfies the pattern's `M₃` and `M₉` bounds. As the side that does not tile may be
either, a pattern settles both orders of the pair. -/
theorem false_of_check_720 {m3a lo9a hi9a m3b lo9b hi9b : ℕ} {P : Data Fact720}
    (hP : Compiled720 m3a lo9a hi9a m3b lo9b hi9b P) {t : Tree}
    (ht : t.check P (2 ^ pos (2 * cycle720.size)) (2 ^ pos (2 * cycle720.size + 1)) = true)
    {A B : Finset (ZMod 720)} (h : ZMod.IsSpectralPair A B) (hA : A.card = 60)
    (hnt : ¬ ((∃ C, IsTiling A C) ∧ ∃ C, IsTiling B C))
    (hM3A : pairsDvd A 3 = m3a) (hM9Alo : lo9a ≤ pairsDvd A 9) (hM9Ahi : pairsDvd A 9 ≤ hi9a)
    (hM3B : pairsDvd B 3 = m3b) (hM9Blo : lo9b ≤ pairsDvd B 9) (hM9Bhi : pairsDvd B 9 ≤ hi9b) :
    False := by
  have hc : cycle720.Valid := cycle720_valid
  obtain ⟨h1, h2, h3, h4, h5⟩ := hP
  set V : Bool → Finset (ZMod cycle720.n) := fun s => if s then A else B
  have hV : ∀ s, ZMod.IsSpectralPair (V s) (V !s) := fun s => by
    cases s
    · exact h.symm
    · exact h
  have hk : ∀ s, (V s).card = cycle720.k := fun s => by
    cases s
    · exact h.card_eq.symm.trans hA
    · exact hA
  have hside_of_need : ∀ {side s : Bool},
      (∀ b, (2 ^ pos (if side then 2 * cycle720.size else 2 * cycle720.size + 1)).testBit b →
        Known cycle720.size (cycle720.count V) s b) → s = side := by
    intro side s hneed
    have hb := hneed _ (by rw [Nat.testBit_two_pow_self])
    cases side <;> cases s
    · rfl
    · simp only [Known, pos, Bool.false_eq_true, ite_false] at hb
      rcases hb with ⟨j, hj, he, -⟩ | ⟨j, hj, he, -⟩ | ⟨he, -⟩ | ⟨-, hf⟩
      · omega
      · omega
      · omega
      · exact absurd hf (by decide)
    · simp only [Known, pos, ite_true] at hb
      rcases hb with ⟨j, hj, he, -⟩ | ⟨j, hj, he, -⟩ | ⟨-, hf⟩ | ⟨he, -⟩
      · omega
      · omega
      · exact absurd hf (by decide)
      · omega
    · rfl
  have hrow_holds : ∀ {f : Fact720}, f.Ok m3a lo9a hi9a m3b lo9b hi9b → f.Small →
      f.toRow.Holds cycle720.size (cycle720.count V) := by
    intro f hf hsm s hneed hany honly
    cases f with
    | base f0 =>
      have hcl : f0.isClause = false := hf.2
      have h0 := Cycle.factRow_holds hc hV hk (fun h1 => absurd h1 (by simp [hcl])) hf.1 hsm
      rw [Cycle.factRow, hcl] at h0
      exact h0 s hneed hany honly
    | missing p m =>
      exfalso
      have hmiss : ∀ {d : ℕ}, d ∈ m.divisors → 1 < d →
          ∃ i < 10, p ^ i * d ∣ 720 ∧ pairsGcd (V !s) (720 / (p ^ i * d)) ≠ 0 := by
        intro d hd hgt
        have hmem : cycle720.present (fun d' => decide (∃ i < 10, d' = p ^ i * d)) ∈
            (Fact720.missing p m).any := by
          simp only [Fact720.any, List.mem_map, List.mem_filter, decide_eq_true_eq]
          refine ⟨d, ⟨?_, Nat.ne_of_gt hgt, (Nat.mem_divisors.1 hd).1⟩, rfl⟩
          have hd720 : d ∈ cycle720.n.divisors := Nat.mem_divisors.2
            ⟨(Nat.mem_divisors.1 hd).1.trans (by rcases hf with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide), by decide⟩
          have := (cycle720_valid.2.2.2.1 ▸ hd720 : d ∈ cycle720.orders.toFinset)
          exact List.mem_toFinset.1 this
        obtain ⟨b, hb, hk'⟩ := hany _ hmem
        obtain ⟨d', hd', hq, hnz⟩ := Cycle.present_spec hc hb hk'
        obtain ⟨i, hi, rfl⟩ := of_decide_eq_true hq
        have hd1 : p ^ i * d ≠ 1 := by
          intro h1
          have hle1 : d ≤ 1 := Nat.le_of_dvd (by norm_num) (h1 ▸ dvd_mul_left d (p ^ i))
          omega
        exact ⟨i, hi, hd', hnz hd1⟩
      rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have : _root_.Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        have hcyc : ∀ d ∈ (80 : ℕ).divisors, 1 < d →
            ∃ k : ℕ, Polynomial.cyclotomic (3 ^ k * d) ℤ ∣ setMaskPoly (V s) := by
          intro d hd hgt
          obtain ⟨i, -, hd', hnz⟩ := hmiss hd hgt
          have hd1 : 3 ^ i * d ≠ 1 := fun h1 => by
            have hle1 : d ≤ 1 := Nat.le_of_dvd (by norm_num) (h1 ▸ dvd_mul_left d (3 ^ i)); omega
          exact ⟨i, Cycle.cyclotomic_dvd_of_pairsGcd (hV s) hd' hd1 hnz⟩
        have hfull : ∀ r : ℕ, ((V s).filter fun x => x.val % 80 = r % 80).card = 0 ∨
            ((V s).filter fun x => x.val % 80 = r % 80).card = 3 := fun r => by
          have h3dv : 3 ∣ ((V s).filter fun x => x.val % 80 = r % 80).card :=
            dvd_card_class_of_cyclotomic_dvd (by norm_num) (B := V s)
              (by rw [hk]; change 3 ∣ 60; norm_num) hcyc r
          have hle3 : ((V s).filter fun x => x.val % 80 = r % 80).card ≤ 3 :=
            card_class_80_le_three (hV s) (hk s) (r % 80)
          generalize ((V s).filter fun x => x.val % 80 = r % 80).card = u at h3dv hle3
          omega
        exact hnt ⟨isTiling_of_full_80_720 h hA (by cases s <;> [exact Or.inl hfull; exact Or.inr hfull]),
          isTiling_of_full_80_720 h.symm (h.card_eq.symm.trans hA)
            (by cases s <;> [exact Or.inr hfull; exact Or.inl hfull])⟩
      · have : _root_.Fact (Nat.Prime 5) := ⟨by decide⟩
        have hcyc : ∀ d ∈ (144 : ℕ).divisors, 1 < d →
            ∃ k : ℕ, Polynomial.cyclotomic (5 ^ k * d) ℤ ∣ setMaskPoly (V s) := by
          intro d hd hgt
          obtain ⟨i, -, hd', hnz⟩ := hmiss hd hgt
          have hd1 : 5 ^ i * d ≠ 1 := fun h1 => by
            have hle1 : d ≤ 1 := Nat.le_of_dvd (by norm_num) (h1 ▸ dvd_mul_left d (5 ^ i)); omega
          exact ⟨i, Cycle.cyclotomic_dvd_of_pairsGcd (hV s) hd' hd1 hnz⟩
        have hfull : ∀ r : ℕ, ((V s).filter fun x => x.val % 144 = r % 144).card = 0 ∨
            ((V s).filter fun x => x.val % 144 = r % 144).card = 5 := fun r => by
          have h5dv : 5 ∣ ((V s).filter fun x => x.val % 144 = r % 144).card :=
            dvd_card_class_of_cyclotomic_dvd (by norm_num) (B := V s)
              (by rw [hk]; change 5 ∣ 60; norm_num) hcyc r
          have hle5 : ((V s).filter fun x => x.val % 144 = r % 144).card ≤ 5 := by
            have hinj : Set.InjOn (fun x : ZMod cycle720.n => x.val / 144)
                ((V s).filter fun x => x.val % 144 = r % 144) := fun x₁ hx₁ x₂ hx₂ heq => by
              have h1 := (Finset.mem_filter.1 hx₁).2; have h2 := (Finset.mem_filter.1 hx₂).2
              have hdiv : x₁.val / 144 = x₂.val / 144 := heq
              exact ZMod.val_injective cycle720.n (by
                have := Nat.div_add_mod x₁.val 144; have := Nat.div_add_mod x₂.val 144; omega)
            calc ((V s).filter fun x => x.val % 144 = r % 144).card
                = (((V s).filter fun x => x.val % 144 = r % 144).image (fun x : ZMod cycle720.n => x.val / 144)).card :=
                  (Finset.card_image_of_injOn hinj).symm
              _ ≤ (Finset.range 5).card := Finset.card_le_card fun k hk => by
                  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hk
                  exact Finset.mem_range.2 (by have := x.val_lt; change x.val < 720 at this; omega)
              _ = 5 := Finset.card_range 5
          generalize ((V s).filter fun x => x.val % 144 = r % 144).card = u at h5dv hle5
          omega
        exact hnt ⟨isTiling_of_full_144_720 h hA (by cases s <;> [exact Or.inl hfull; exact Or.inr hfull]),
          isTiling_of_full_144_720 h.symm (h.card_eq.symm.trans hA)
            (by cases s <;> [exact Or.inr hfull; exact Or.inl hfull])⟩
    | classSqGe side s0 val =>
      obtain rfl := hside_of_need hneed
      refine ⟨_, hsm, rfl, ?_⟩
      have hsd : s0 ∣ 720 := by rcases hf with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
      have hagree : ∑ d ∈ cycle720.n.divisors,
          cycle720.agree s0 d * (pairsGcd (V s) (cycle720.n / d) : ℤ) =
          (pairsDvd (V s) s0 : ℤ) := by
        have hsd' : s0 ∣ cycle720.n := hsd
        rw [pairsDvd_eq_sum hsd', Nat.cast_sum]
        change ∑ d ∈ (720 : ℕ).divisors, cycle720.agree s0 d * (pairsGcd (V s) (720 / d) : ℤ) =
          ∑ g ∈ (720 : ℕ).divisors with s0 ∣ g, (pairsGcd (V s) g : ℤ)
        rw [show (∑ d ∈ (720 : ℕ).divisors, cycle720.agree s0 d * (pairsGcd (V s) (720 / d) : ℤ)) =
            ∑ d ∈ (720 : ℕ).divisors, (if s0 ∣ 720 / d then (pairsGcd (V s) (720 / d) : ℤ) else 0) by
          refine Finset.sum_congr rfl fun d _ => by
            by_cases hd : s0 ∣ 720 / d <;> simp [Cycle.agree, cycle720, hd]]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun d _ => 720 / d) ?_ ?_ ?_ ?_
        · intro d hd
          obtain ⟨hd', hs'⟩ := Finset.mem_filter.1 hd
          exact Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.1 hd').1, by norm_num⟩, hs'⟩
        · intro d₁ hd₁ d₂ hd₂ he
          have h1 := Nat.div_div_self (Nat.mem_divisors.1 (Finset.mem_filter.1 hd₁).1).1 (by norm_num)
          have h2 := Nat.div_div_self (Nat.mem_divisors.1 (Finset.mem_filter.1 hd₂).1).1 (by norm_num)
          rw [← h1, ← h2, he]
        · intro g hg
          obtain ⟨hg', hs'⟩ := Finset.mem_filter.1 hg
          have hg_dv := (Nat.mem_divisors.1 hg').1
          exact ⟨720 / g, Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd hg_dv, by norm_num⟩,
            by rwa [Nat.div_div_self hg_dv (by norm_num)]⟩, Nat.div_div_self hg_dv (by norm_num)⟩
        · intro _ _; rfl
      have hge : (val : ℤ) ≤ (pairsDvd (V s) s0 : ℤ) := by
        rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases s
        · exact_mod_cast (by change m3b ≤ pairsDvd B 3; omega)
        · exact_mod_cast (by change m3a ≤ pairsDvd A 3; omega)
        · exact_mod_cast (by change lo9b ≤ pairsDvd B 9; omega)
        · exact_mod_cast (by change lo9a ≤ pairsDvd A 9; omega)
      have hsum := Cycle.sum_ord hc fun d => Fact720.weight (.classSqGe s s0 val) d * (pairsGcd (V s) (cycle720.n / d) : ℤ)
      simp only [Fact720.weight, Fact720.bound] at hsum ⊢
      rw [hagree] at hsum
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Cycle.size_pos hc)
      rw [zero_add] at hm
      rw [hm, Finset.sum_range_succ'] at hsum ⊢
      rw [Finset.sum_congr rfl (g := fun j => cycle720.agree s0 (cycle720.ord (j + 1)) *
        (pairsGcd (V s) (cycle720.n / cycle720.ord (j + 1)) : ℤ)) fun j hj => by
          have := Finset.mem_range.1 hj
          rw [ite_eq_right j.succ_ne_zero, Cycle.count, ite_eq_right (by lia)]]
      rw [hc.2.1, Nat.div_one, pairsGcd_self, hk] at hsum
      rw [ite_eq_left rfl, Cycle.count, ite_eq_left (Or.inl rfl)]
      push_cast; linarith
    | classSqLe side s0 val =>
      obtain rfl := hside_of_need hneed
      refine ⟨_, hsm, rfl, ?_⟩
      have hsd : s0 ∣ 720 := by rcases hf with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
      have hagree : ∑ d ∈ cycle720.n.divisors,
          cycle720.agree s0 d * (pairsGcd (V s) (cycle720.n / d) : ℤ) =
          (pairsDvd (V s) s0 : ℤ) := by
        have hsd' : s0 ∣ cycle720.n := hsd
        rw [pairsDvd_eq_sum hsd', Nat.cast_sum]
        change ∑ d ∈ (720 : ℕ).divisors, cycle720.agree s0 d * (pairsGcd (V s) (720 / d) : ℤ) =
          ∑ g ∈ (720 : ℕ).divisors with s0 ∣ g, (pairsGcd (V s) g : ℤ)
        rw [show (∑ d ∈ (720 : ℕ).divisors, cycle720.agree s0 d * (pairsGcd (V s) (720 / d) : ℤ)) =
            ∑ d ∈ (720 : ℕ).divisors, (if s0 ∣ 720 / d then (pairsGcd (V s) (720 / d) : ℤ) else 0) by
          refine Finset.sum_congr rfl fun d _ => by
            by_cases hd : s0 ∣ 720 / d <;> simp [Cycle.agree, cycle720, hd]]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun d _ => 720 / d) ?_ ?_ ?_ ?_
        · intro d hd
          obtain ⟨hd', hs'⟩ := Finset.mem_filter.1 hd
          exact Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.1 hd').1, by norm_num⟩, hs'⟩
        · intro d₁ hd₁ d₂ hd₂ he
          have h1 := Nat.div_div_self (Nat.mem_divisors.1 (Finset.mem_filter.1 hd₁).1).1 (by norm_num)
          have h2 := Nat.div_div_self (Nat.mem_divisors.1 (Finset.mem_filter.1 hd₂).1).1 (by norm_num)
          rw [← h1, ← h2, he]
        · intro g hg
          obtain ⟨hg', hs'⟩ := Finset.mem_filter.1 hg
          have hg_dv := (Nat.mem_divisors.1 hg').1
          exact ⟨720 / g, Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd hg_dv, by norm_num⟩,
            by rwa [Nat.div_div_self hg_dv (by norm_num)]⟩, Nat.div_div_self hg_dv (by norm_num)⟩
        · intro _ _; rfl
      have hle : (pairsDvd (V s) s0 : ℤ) ≤ (val : ℤ) := by
        rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases s
        · exact_mod_cast (by change pairsDvd B 3 ≤ m3b; omega)
        · exact_mod_cast (by change pairsDvd A 3 ≤ m3a; omega)
        · exact_mod_cast (by change pairsDvd B 9 ≤ hi9b; omega)
        · exact_mod_cast (by change pairsDvd A 9 ≤ hi9a; omega)
      have hsum := Cycle.sum_ord hc fun d => cycle720.agree s0 d * (pairsGcd (V s) (cycle720.n / d) : ℤ)
      rw [hagree] at hsum
      simp only [Fact720.weight, Fact720.bound]
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Cycle.size_pos hc)
      rw [zero_add] at hm
      rw [hm, Finset.sum_range_succ'] at hsum ⊢
      rw [Finset.sum_congr rfl (g := fun j => -cycle720.agree s0 (cycle720.ord (j + 1)) *
        (pairsGcd (V s) (cycle720.n / cycle720.ord (j + 1)) : ℤ)) fun j hj => by
          have := Finset.mem_range.1 hj
          rw [ite_eq_right j.succ_ne_zero, Cycle.count, ite_eq_right (by lia)]]
      rw [hc.2.1, Nat.div_one, pairsGcd_self, hk] at hsum
      rw [ite_eq_left rfl, Cycle.count, ite_eq_left (Or.inl rfl)]
      have hneg : ∑ j ∈ Finset.range m, -cycle720.agree s0 (cycle720.ord (j + 1)) *
          (pairsGcd (V s) (cycle720.n / cycle720.ord (j + 1)) : ℤ) =
          -(∑ j ∈ Finset.range m, cycle720.agree s0 (cycle720.ord (j + 1)) *
            (pairsGcd (V s) (cycle720.n / cycle720.ord (j + 1)) : ℤ)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hneg]; push_cast; linarith
    | primePowThree p u v w =>
      exfalso
      have hmem : ∀ t : ℕ, 1 ≤ t → p ^ t ∣ 720 →
          (∀ b, (cycle720.present (· == p ^ t)).testBit b = true →
            Known cycle720.size (cycle720.count V) s b) →
          Polynomial.cyclotomic (p ^ t) ℤ ∣ setMaskPoly (V !s) := by
        intro t ht hd hbit
        have hpos : ∃ j < cycle720.size, cycle720.ord j = p ^ t := by
          have hmem' : p ^ t ∈ cycle720.orders.toFinset := by
            rw [cycle720_valid.2.2.2.1]; exact Nat.mem_divisors.2 ⟨hd, by decide⟩
          obtain ⟨j, hj, hjo⟩ := List.getElem_of_mem (List.mem_toFinset.1 hmem')
          exact ⟨j, hj, by rw [Cycle.ord, List.getD_eq_getElem _ _ hj]; exact hjo⟩
        obtain ⟨j, hj, hjo⟩ := hpos
        have hp_tb : (cycle720.present (· == p ^ t)).testBit (pos (cycle720.size + j)) = true :=
          Cycle.testBit_mask.2 ⟨j, hj, beq_iff_eq.2 hjo, rfl⟩
        have hk' := hbit _ hp_tb
        obtain ⟨d', hd', hq, hnz⟩ := Cycle.present_spec hc hp_tb hk'
        have hd'_eq : d' = p ^ t := eq_of_beq hq
        subst hd'_eq
        have hne1 : p ^ t ≠ 1 := by
          rcases hf with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact Nat.ne_of_gt (one_lt_pow₀ (by norm_num) (by omega))
          · exact Nat.ne_of_gt (one_lt_pow₀ (by norm_num) (by omega))
        exact Cycle.cyclotomic_dvd_of_pairsGcd (hV !s) hd' hne1 (by simpa using hnz hne1)
      have hb1 : ∀ b, (cycle720.present (· == p ^ u)).testBit b = true →
          Known cycle720.size (cycle720.count V) s b := fun b hb =>
        hneed b (by simp [Fact720.toRow, Cycle.row, Fact720.need, Nat.testBit_or, hb])
      have hb2 : ∀ b, (cycle720.present (· == p ^ v)).testBit b = true →
          Known cycle720.size (cycle720.count V) s b := fun b hb =>
        hneed b (by simp [Fact720.toRow, Cycle.row, Fact720.need, Nat.testBit_or, hb])
      have hb3 : ∀ b, (cycle720.present (· == p ^ w)).testBit b = true →
          Known cycle720.size (cycle720.count V) s b := fun b hb =>
        hneed b (by simp [Fact720.toRow, Cycle.row, Fact720.need, Nat.testBit_or, hb])
      rcases hf with ⟨rfl, hu, huv, hvw, hw⟩ | ⟨rfl, hu, huv, hvw, hw⟩
      · have h2d : ∀ t, 1 ≤ t → t ≤ 4 → 2 ^ t ∣ 720 := fun t _ ht =>
          (pow_dvd_pow 2 ht).trans (by norm_num)
        have h1 := hmem u hu (h2d u hu (by omega)) hb1
        have h2 := hmem v (by omega) (h2d v (by omega) (by omega)) hb2
        have h3 := hmem w (by omega) (h2d w (by omega) hw) hb3
        have hsub : ({u, v, w} : Finset ℕ) ⊆ levels 2 4 (V !s) := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact mem_levels.2 ⟨⟨by omega, by omega⟩, h1⟩
          · exact mem_levels.2 ⟨⟨by omega, by omega⟩, h2⟩
          · exact mem_levels.2 ⟨⟨by omega, by omega⟩, h3⟩
        have hcard : 3 ≤ (levels 2 4 (V !s)).card :=
          (show ({u, v, w} : Finset ℕ).card = 3 by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
              simp <;> omega) ▸ Finset.card_le_card hsub
        have h8 : 8 ∣ 60 := by
          have hdvd : 2 ^ 3 ∣ (V !s).card :=
            (pow_dvd_pow 2 hcard).trans (pow_card_levels_dvd Nat.prime_two (by norm_num : 2 ^ 4 ∣ 720) (V !s))
          have hcard60 : (V !s).card = 60 := by
            cases s
            · exact hA
            · exact h.card_eq.symm.trans hA
          convert hdvd using 2
          exact hcard60.symm
        norm_num at h8
      · omega
  refine Tree.false_of_check (z := cycle720.count V)
    ⟨h1, h2, h3, fun s j hj => ?_, fun i => ?_⟩
    (Cycle.size_pos hc) (fun s => ite_eq_left (Or.inl rfl)) (fun s j hj => ?_)
    t (2 ^ pos (2 * cycle720.size)) (2 ^ pos (2 * cycle720.size + 1))
    (fun b hb => by
      rw [Nat.testBit_two_pow, decide_eq_true_iff] at hb
      exact Or.inr (Or.inr (Or.inl ⟨hb.symm, rfl⟩)))
    (fun b hb => by
      rw [Nat.testBit_two_pow, decide_eq_true_iff] at hb
      exact Or.inr (Or.inr (Or.inr ⟨hb.symm, rfl⟩)))
    ht
  · rw [h4]
    rcases lt_or_ge j cycle720.size with h6 | h6
    · rw [List.getD_eq_getElem _ _ (by simpa using h6), List.getElem_map, List.getElem_range]
      exact Cycle.move_spec hc hV hk h6 hj
    · rw [List.getD_eq_default _ _ (by simpa using h6)]; simp
  · obtain ⟨f, hf, hsm, hr⟩ := h5.get i
    rw [hr]; exact hrow_holds hf hsm
  · rw [Cycle.count, ite_eq_left (Or.inr hj)]; exact one_ne_zero

/-- **A checked pattern.** The form in which the generated files use the soundness. -/
theorem false_of_check_rows720 {m3a lo9a hi9a m3b lo9b hi9b : ℕ} {rows : Table Fact720}
    (hr : RowsOk720 m3a lo9a hi9a m3b lo9b hi9b rows) {t : Tree}
    (ht : t.check (data720 rows) stateA stateB = true)
    {A B : Finset (ZMod 720)} (h : ZMod.IsSpectralPair A B) (hA : A.card = 60)
    (hnt : ¬ ((∃ C, IsTiling A C) ∧ ∃ C, IsTiling B C))
    (hM : (pairsDvd A 3 = m3a ∧ lo9a ≤ pairsDvd A 9 ∧ pairsDvd A 9 ≤ hi9a) ∧
      pairsDvd B 3 = m3b ∧ lo9b ≤ pairsDvd B 9 ∧ pairsDvd B 9 ≤ hi9b) : False :=
  false_of_check_720 (compiled720_data720 hr) (by rwa [← stateA_eq, ← stateB_eq]) h hA hnt hM.1.1
    hM.1.2.1 hM.1.2.2 hM.2.1 hM.2.2.1 hM.2.2.2

end TilingCanons
