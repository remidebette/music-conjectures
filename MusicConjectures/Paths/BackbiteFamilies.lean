module

public import MusicConjectures.Paths.BackbiteCone
public import MusicConjectures.Paths.BackbitePatterns

/-!
# Families of graphs of any size whose Hamiltonian paths backbites link

Each pattern below (`Backbite.Pattern`) is a small graph some of whose vertices may be replaced by
groups of twins, as many as wanted. The kernel checks the crossings of all its tour words and its
Hamiltonian cycles, and `Pattern.backbiteLinked_of_check` then gives all the graphs so obtained.

The patterns come from the full graphs on 8, 9 and 10 vertices, those with the crossing property
that lose it with any edge more (`Backbite.CrossingFull`), by merging their twins:
`scripts/backbite_patterns.py`. The rings of three and four beads are in `Paths/BackbiteTwins`;
`ringFive` is the next one. `notes/problems/arxiv-2610.05068.md` counts the full graphs reached.
-/

@[expose] public section

namespace Backbite

/-- The patterns on seven vertices: the first has two groups of twins, the second one. -/
def sevenLetters : List (Pattern 7) := [
  ⟨[81, 38, 22, 104, 117, 122, 121], 118, [[0, 4, 2, 1, 5, 3, 6]]⟩,
  ⟨[97, 90, 92, 46, 54, 121, 103], 126, [[0, 5, 3, 1, 4, 2, 6]]⟩]

/-- The patterns on eight vertices other than the ring of four beads: the first has two groups of
twins, the others one. The last is the second pattern on seven vertices and a centre. -/
def eightLetters : List (Pattern 8) := [
  ⟨[161, 98, 28, 204, 212, 227, 250, 249], 252, [[0, 5, 1, 6, 3, 2, 4, 7]]⟩,
  ⟨[193, 146, 76, 44, 50, 248, 229, 227], 254, [[0, 6, 2, 3, 5, 4, 1, 7]]⟩,
  ⟨[225, 218, 220, 174, 182, 249, 231, 255], 254, [[0, 5, 3, 1, 4, 2, 6, 7]]⟩]

/-- The **ring of five beads**: `0`, …, `4` are the beads, groups of twins of any size, and the
other five vertices, all joined to one another, are each joined to two beads. -/
def ringFive : Pattern 10 :=
  ⟨[769, 642, 324, 168, 112, 1016, 1012, 1002, 997, 995], 992, [[0, 8, 2, 6, 4, 5, 3, 7, 1, 9]]⟩

theorem check_sevenLetters : ∀ p ∈ sevenLetters, p.check = true := by decide +kernel

theorem check_eightLetters : ∀ p ∈ eightLetters, p.check = true := by decide +kernel

theorem check_ringFive : ringFive.check = true := by decide +kernel

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- **Two families of any size**, from seven vertices. -/
theorem backbiteLinked_sevenLetters {p : Pattern 7} (hp : p ∈ sevenLetters) {φ : V → Fin 7}
    (h : IsBlowUp G p.graph (fun a => p.single.testBit a = true) φ) : BackbiteLinked G :=
  Pattern.backbiteLinked_of_check (check_sevenLetters p hp) h

/-- **Three families of any size**, from eight vertices. -/
theorem backbiteLinked_eightLetters {p : Pattern 8} (hp : p ∈ eightLetters) {φ : V → Fin 8}
    (h : IsBlowUp G p.graph (fun a => p.single.testBit a = true) φ) : BackbiteLinked G :=
  Pattern.backbiteLinked_of_check (check_eightLetters p hp) h

/-- **Rings of five beads** of any sizes. -/
theorem backbiteLinked_ringFive {φ : V → Fin 10}
    (h : IsBlowUp G ringFive.graph (fun a => ringFive.single.testBit a = true) φ) :
    BackbiteLinked G :=
  Pattern.backbiteLinked_of_check check_ringFive h

end Backbite
