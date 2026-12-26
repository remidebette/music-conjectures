module

public import MusicConjectures.Chords.BCIDegreeSucc

/-!
# A finite check on 12 points

The points are `0, …, 10` and `11`. The *reflection* `i` sends `j ≤ 10` to `i - j` modulo 11 and
fixes the point 11: these are the 11 reflections of a dihedral group of order 22.

Take a permutation `v ≠ 1` with `v ^ 3 = 1` that fixes the points 0, 1 and 11: there are 5768.
For `v` or for its inverse, some power of the product with a reflection is one cycle of length 2, 3,
5 or 7. `Twelve.sweepInv` lists the `v` up to inversion, and a table of 33 triples (reflection,
exponent, length) is enough for all of them. The kernel does the check (`Twelve.sweepInv_eq`, about
40 seconds). `BCITwelvePrimitive.lean` says what it proves (`exists_isCycle_pow`).

A primitive group on 12 points with such a cycle contains the alternating group, by a theorem of
Jordan. This is used in `BCICyclicStepTwelve.lean`.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

namespace Twelve

/-! ### The check, on numbers

A map `f` of the points is written as the number `∑ f(i) 16 ^ i`. -/

/-- The image of `i`. -/
def ap (c i : ℕ) : ℕ := Nat.mod (Nat.div c (Nat.pow 16 i)) 16

/-- The image of `j` by the `k`-th power of the product of the map `c` and the map `r`. -/
def itr (c r : ℕ) : ℕ → ℕ → ℕ
  | 0, j => j
  | k + 1, j => ap c (ap r (itr c r k j))

/-- This power moves `b` of the points `< m`. -/
def moves (c r k : ℕ) : ℕ → ℕ → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | m + 1, 0 => Nat.beq (itr c r k m) m && moves c r k m 0
  | m + 1, b + 1 =>
    bif Nat.beq (itr c r k m) m then moves c r k m (b + 1) else moves c r k m b

/-- This power is one cycle of length `p`: it moves `p` points and its `p`-th power is `1`. -/
def isCyc (c r k p : ℕ) : Bool := moves c r k 12 p && moves c r (Nat.mul k p) 12 0

/-- The table: a reflection, an exponent and a length. -/
def table : List (ℕ × ℕ × ℕ) :=
  [(0xB3456789A012, 2, 7), (0xB123456789A0, 2, 7), (0xB23456789A01, 2, 7), (0xBA0123456789,
    6, 5), (0xB56789A01234, 6, 5), (0xB56789A01234, 9, 2), (0xB89A01234567, 6, 5),
    (0xB6789A012345, 6, 5), (0xBA0123456789, 9, 2), (0xB123456789A0, 4, 5), (0xB123456789A0,
    2, 3), (0xB123456789A0, 6, 5), (0xBA0123456789, 2, 5), (0xB23456789A01, 4, 3),
    (0xB23456789A01, 6, 5), (0xB23456789A01, 9, 2), (0xBA0123456789, 2, 3), (0xB56789A01234,
    4, 7), (0xB3456789A012, 2, 3), (0xB89A01234567, 9, 2), (0xB3456789A012, 6, 5),
    (0xB23456789A01, 2, 3), (0xB89A01234567, 2, 7), (0xB456789A0123, 2, 3), (0xB3456789A012,
    3, 2), (0xB9A012345678, 2, 7), (0xB56789A01234, 2, 5), (0xB123456789A0, 4, 3),
    (0xB456789A0123, 2, 5), (0xB3456789A012, 4, 5), (0xB6789A012345, 4, 7), (0xBA0123456789,
    4, 7), (0xB456789A0123, 6, 5)]

/-- The check for one map. -/
def test (c : ℕ) : Bool := table.any fun t => isCyc c t.1 t.2.1 t.2.2

/-- `f n`; the kernel computes `n` before `f n`. -/
def force (n : ℕ) (f : ℕ → Bool) : Bool := Nat.casesOn n (f 0) fun m => f (Nat.succ m)

/-- `c + x 16 ^ a`. -/
def put (c a x : ℕ) : ℕ := Nat.add c (Nat.mul x (Nat.pow 16 a))

/-- The check for all the maps of order 3 that agree with `c` outside `l`. The first argument bounds
the length of `l`. -/
def sweep : ℕ → List ℕ → ℕ → Bool
  | _, [], c => test c
  | 0, _ :: _, _ => false
  | n + 1, a :: l, c => force (put c a a) (sweep n l) &&
      l.all fun x => (l.erase x).all fun y =>
        force (put (put (put c a x) x y) y a) (sweep n ((l.erase x).erase y))

/-- The same, for the maps up to inversion: in the first cycle `a → x → y`, `x ≤ y`. -/
def sweepInv : ℕ → List ℕ → ℕ → Bool
  | _, [], _ => true
  | 0, _ :: _, _ => false
  | n + 1, a :: l, c => force (put c a a) (sweepInv n l) &&
      l.all fun x => (l.erase x).all fun y => Nat.blt y x ||
        force (put (put (put c a x) x y) y a) (sweep n ((l.erase x).erase y))

theorem sweepInv_eq : sweepInv 9 [2, 3, 4, 5, 6, 7, 8, 9, 10] 0xB00000000010 = true := by
  decide +kernel

end Twelve

end OrbitCover.Squarefree
