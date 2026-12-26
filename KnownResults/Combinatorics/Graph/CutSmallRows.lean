module

public import Mathlib.Data.Nat.Notation
public meta import Lean.Elab.Term

/-!
# The table of numbers of cuts for the moduli below 2000

* `CyclicCut.computeRows`: computes the table, with only the entries that serve.
* `CyclicCut.smallRows`: the table, as numbers, computed once when this file is built.

The kernel checks the table in `CutSmallCheck.lean`; how it was computed does not matter.
-/

namespace CyclicCut

/-- The numbers of cuts for the moduli up to `T`, by the recurrence; then the entries that are enough to cover all
shifts, and those they follow from. The others are `0`. -/
meta def computeRows (T : Nat) : List Nat := Id.run do
  let half := fun (m a : Nat) => if 2 * a < m then a else m - 1 - a
  let mut z : Array (Array Nat) := #[#[], #[1]]
  for m in [2:T + 1] do
    let mut r : Array Nat := #[1]
    for a in [1:(m + 1) / 2] do
      r := r.push ((z[m - a]!)[half (m - a) a]! + (z[a + 1]!)[half (a + 1) (m % (a + 1))]! -
        (if Nat.gcd (m + 1) (a + 1) = 1 then 1 else 0))
    z := z.push r
  let mut need : Array (Array Bool) := z.map fun r => r.map fun _ => false
  let mut out : List Nat := []
  for i in [0:T] do
    let m := T - i
    let row := z[m]!
    let h := (m - 1) / 2
    let mut nd := need[m]!
    need := need.set! m #[]
    if 3 ≤ m then
      let good := fun a => decide (a ≤ h) && decide (m + 2 * (m % 2) < 4 * row[a]!)
      nd := nd.set! 1 true
      let mut a := 1
      for _ in [0:m] do
        if h ≤ a + 1 then break
        let c := ([a + 3, a + 2, a + 1].find? fun c => good c && nd[c]!) <|>
          [a + 3, a + 2, a + 1].find? good
        a := c.getD (a + 1)
        nd := nd.set! a true
    nd := nd.set! 0 true
    let mut packed := 0
    for j in [0:row.size] do
      let a := row.size - 1 - j
      packed := 1024 * packed + if nd[a]! then row[a]! else 0
      if nd[a]! && 0 < a then
        need := need.modify (m - a) fun r => r.set! (half (m - a) a) true
        need := need.modify (a + 1) fun r => r.set! (half (a + 1) (m % (a + 1))) true
    out := packed :: out
  return out

/-- `cut_rows% T` is the list that `computeRows T` gives, written out. -/
local elab "cut_rows% " T:num : term => do
  let nat := Lean.mkConst ``Nat
  return (computeRows T.getNat).foldr
    (fun r l => Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) nat (Lean.mkRawNatLit r) l)
    (Lean.mkApp (Lean.mkConst ``List.nil [.zero]) nat)

@[expose] public section

/-- Lower bounds of the number of cuts for the moduli `1, …, 1999`. -/
def smallRows : List ℕ := cut_rows% 1999

end

end CyclicCut
