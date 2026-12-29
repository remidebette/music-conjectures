module

public import MusicConjectures.Paths.BackbiteThirdsStartOk
public import MusicConjectures.Paths.BackbiteThirdsSweepOk

/-!
# Steps 3 and 4: how a row with a block begins, and the last row

The kernel checks what goes with the two books of cases (`BackbiteThirdsStartOk`,
`BackbiteThirdsSweepOk`): the questions that find how a row with a block begins, among 216 ways
(`split_ok`), the lists that say which entry of the sweep treats each way for each number of free
notes (`last_ok`), and the last row, with nothing left free (`turn_ok`). `BackbiteThirds` and
`BackbiteThirdsLinked` draw the conclusions.
-/

@[expose] public section

namespace Backbite.Thirds

open List SimpleGraph Backbite.Tree Backbite.Share

/-- The rules to split the rows with a block: the reason `k` is the way to begin number `k`. -/
noncomputable def splitKit : Kit where
  cut _ _ := false
  stop k r _ _ := Nat.blt k 216 && emb (fun a => a) r false (dec (sweepRoots.getD k 0))
  bad r := lacks (par 18 34) (known fun v => Nat.ble 19 v && Nat.ble v 27) r 1

/-- The first notes from `28` on, each with its questions. -/
noncomputable def splits (L : List (List ℕ)) : ℕ → Bool := passAll
  (fun e ops => run (par 18 34) splitKit ops [[some e, none]]) L

theorem split_ok : splits sweepSplit 28 = true := by decide +kernel

/-- The entries `T` settle the ways to begin `R` when `m` notes are free. -/
noncomputable def settles (m : ℕ) (R T : List ℕ) : Bool :=
  List.rec (fun _ => true) (fun x _ ih T => match T with
    | j :: T => (Nat.blt j 2226 && force (sweepBook.get j) fun e =>
        Nat.beq (Nat.div e 100000000000) x && (Nat.ble (used e) m && (Nat.ble (lim e) (30 + m) &&
          (Nat.beq (tag e) 0 || (Nat.blt m 22 && Nat.beq (lim e) (30 + m)))))) && ih T
    | [] => false) R T

/-- What `n` notes need from the start: the two entries that are used hold. -/
def StartHolds {V : Type*} [Ring V] (n : ℕ) (G D : SimpleGraph V) : Prop :=
  ∀ j < 2332, used (startBook.get j) ≤ 0 → Started n (row (startBook.get j)) G D

/-- What `n` notes need from the sweep: the entries used for at most `n - 12` free notes hold. -/
def SweepHolds {V : Type*} [Ring V] (n : ℕ) (G D : SimpleGraph V) : Prop :=
  ∀ j < 2226, used (sweepBook.get j) ≤ min (n - 12) 22 →
    Swept n (row (sweepBook.get j)) (lim (sweepBook.get j)) (tag (sweepBook.get j)) G D

/-- The first `N` entries of the book hold from 44 notes on. -/
noncomputable def leasts (B : Lean.RArray ℕ) (N : ℕ) : Bool :=
  every (fun j => Nat.ble (least (B.get j)) 44) N 0

theorem leasts_start : leasts startBook 2332 = true := by decide +kernel

theorem leasts_sweep : leasts sweepBook 2226 = true := by decide +kernel

theorem last_ok : passAll (settles · sweepRoots ·) sweepLast 1 = true := by decide +kernel

/-- The neighbours known when nothing is left free: the rails but three, and the steps of 4 from
`28` to `32` and from `29` to `33`. -/
def knownLast (a : ℕ) : List ℕ :=
  known (fun v => Nat.ble v 27 || Nat.ble 31 v) a ++
    bif Nat.beq a 28 then [32] else bif Nat.beq a 32 then [28] else
      bif Nat.beq a 29 then [33] else bif Nat.beq a 33 then [29] else []

/-- The rules for the last row: the only reason to stop is that it has the rails near the seam seen
from the next note. -/
noncomputable def lastKit : Kit where
  cut := cutTo (par 23 40) 24 36
  stop _ r _ _ := every (fun v => con v (Nat.add v 3) r) 5 24 &&
    every (fun v => con v (Nat.add v 3) r) 5 32
  bad r := lacks (par 23 40) knownLast r 1

theorem turn_ok : run (par 23 40) lastKit lastOps [[none]] = true := by decide +kernel

end Backbite.Thirds
