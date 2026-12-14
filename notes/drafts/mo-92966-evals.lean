import MusicConjectures

/-!
# mo-92966: the Python counts re-checked in Lean (evaluations, not proofs)

Run with `lake env lean notes/drafts/mo-92966-evals.lean` after `lake build`. Everything here is
`#eval`: a second computation of the numbers of `scripts/tonnetz_regions.py`, independent of the
Python code, not a proof. What is proved is in `MusicConjectures/Regions/NoteGrid.lean` (the enumerator
`level` lists exactly the connected fundamental domains, for every note clock) and
`MusicConjectures/Regions/SevenNotes.lean` (the swap conjecture and the count of 44 on 7 notes).

`level` keeps each level in a list and tests membership one by one: fine for 7 notes, too slow
for 12. `levelFast` below is the same growth (it calls `extend` and `canon` from `NoteGrid`) with
a hash set per level; it is checked against `level` on 7 notes before being used on 12.
`swapGroups` counts the groups the regions fall into when two regions sharing all cells but one,
up to translation, are joined (union-find over the common parts, as `swap_groups` in the Python
script). One group means every region is reached from any other by swaps.

Results (this machine), the same as Python's:

| Note clock, steps | square touching | hexagonal touching |
|---|---|---|
| 7 notes, (2, 1) | 44 regions, 1 group | 96 regions, 1 group |
| 12 notes, (4, 3) | 747 regions, 1 group | 3487 regions, 1 group |
-/

open MusicConjectures.NoteGrid

/-- `level`, with a hash set per level instead of a list. -/
def levelFast (m : ℕ) (sa sb : ℤ) (dirs : List Cell) : ℕ → Std.HashSet (List Cell)
  | 0 => Std.HashSet.emptyWithCapacity.insert [(0, 0)]
  | k + 1 => (levelFast m sa sb dirs k).fold
      (fun acc l => (extend m sa sb dirs l).foldl (fun acc x => acc.insert x) acc) {}

/-- Union-find root, with a bound on the walk. -/
def root (parent : Array ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | fuel + 1, i => if parent[i]! == i then i else root parent fuel parent[i]!

/-- Number of groups of regions joined by one-cell swaps (up to translation). -/
def swapGroups (rs : Array (List Cell)) : ℕ := Id.run do
  let mut byPart : Std.HashMap (List Cell) ℕ := {}
  let mut parent : Array ℕ := Array.range rs.size
  for i in [0:rs.size] do
    let r := rs[i]!
    for d in r do
      let part := canon (r.erase d)
      match byPart[part]? with
      | none => byPart := byPart.insert part i
      | some j =>
        let a := root parent rs.size i
        let b := root parent rs.size j
        if a != b then parent := parent.set! a b
  return ((List.range rs.size).filter fun i => root parent rs.size i == i).length

/-- The count and the number of swap groups for one note clock and one kind of touching. -/
def report (m : ℕ) (sa sb : ℤ) (dirs : List Cell) : ℕ × ℕ :=
  let rs := (levelFast m sa sb dirs (m - 1)).toArray
  (rs.size, swapGroups rs)

-- `levelFast` agrees with the proved `level` on 7 notes (same regions, both touchings).
#eval
  let same (dirs : List Cell) :=
    let a := level 7 2 1 dirs 6
    let b := levelFast 7 2 1 dirs 6
    a.length == b.size && a.all b.contains
  (same squareDirs, same hexDirs)   -- (true, true)

#eval report 7 2 1 squareDirs     -- (44, 1)
#eval report 7 2 1 hexDirs        -- (96, 1)
#eval report 12 4 3 squareDirs    -- (747, 1)
#eval report 12 4 3 hexDirs       -- (3487, 1)
