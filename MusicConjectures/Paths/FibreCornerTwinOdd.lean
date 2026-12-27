module

public import MusicConjectures.Paths.FibreCornerBlock
public import MusicConjectures.Paths.FibreCornerRedGenK

/-!
# Two steps equal to their own opposite: corner walk for every odd twin pair `(g, g + 2)`

Combines `blue_constBlock` from `FibreCornerBlock.lean` (at `g + 2`, `K = g`) with
`red_constRedGenK` and `no_sideRedGenK` from `FibreCornerRedGenK.lean`, the first (red) colour when
`gcd(m - l, m - 1) = g` (any odd `g ≥ 3`) and `K = g`:

- **`isHamiltonDecomposableInto_of_corner_twin_odd`**: for **any** odd `g ≥ 3`, whenever
  `gcd(m - l, m - 1) = g` and `gcd(m - l, m + 1) = g + 2` (with `m` even, `0 < l`, `l + 1 < m`),
  switching the `K = g` consecutive squares `(l + 1) (s - r), …, (l + g) (s - r)` splits the
  edges into three Hamilton cycles. No extra inequality on `inv` is needed (`(g + 2) ∣ m - l` and
  `l + 1 < m` automatically give `l + g < m`). The case `g = 3` is
  `isHamiltonDecomposableInto_of_corner_red_three_blue_five`.

On the red colour, classes `1, …, g - 1` mod `g` each have a single cut (`t0 = (l - 1) / g`), while
class `0` splits at `t0` (`t = N - 1`) and `t0 + 1` (`t = inv - 1`) into `0A = [0, inv - 1]`
(from `1` to `l + g`) and `0B = [inv, N - 1]` (from `g + 1` to `l`). The `g + 1` bridges link all
`g + 1` arcs into the single cycle
`0B —(b0)— c1 —(b2)— c3 — … — c_{g-2} —(b_{g-1})— 0A —(b1)— c2 — … — c_{g-1} —(top)— 0B`
(`red_constRedGenK`). Tracking flip parity yields `u (l • d) = !u (l • d)` because the `g - 1`
flipping bridges `b1, …, b_{g-1}` cancel in pairs, `b0` and `top` preserve `u`, and the two arcs
of class `0` have lengths `inv - 1` and `N - 1 - inv` summing to `N - 2`, which is odd since
`g * N = m - 1` is odd (`no_sideRedGenK`).

The method is our own.
-/

@[expose] public section

namespace CornerWalk

open SimpleGraph ColourSwitch

universe u

variable {B : Type u} [AddCommGroup B] {s r : B} {m l : ℕ}

namespace Corner

variable (C : Corner s r m l)
include C

/-- Both colours are Hamilton cycles of the quotient after switching `K = g` consecutive squares,
for any odd `g ≥ 3` with `gcd(m - l, m - 1) = g` and `gcd(m - l, m + 1) = g + 2`. -/
theorem connectedTwinOdd {g : ℕ} (st : Steps s r) (hg : 3 ≤ g) (hodd : g % 2 = 1)
    (gM : Nat.gcd (m - l) (m - 1) = g) (gP : Nat.gcd (m - l) (m + 1) = g + 2) :
    (taken s r (farBlock s r l g) (nearBlock s r l g)).Connected ∧
      (taken s r (farBlock s r l g)ᶜ (nearBlock s r l g)ᶜ).Connected := by
  have hl := C.lt
  have hge : g + 2 ≤ m - l := Nat.le_of_dvd (by omega) (gP ▸ Nat.gcd_dvd_left (m - l) (m + 1))
  have hK : l + g < m := by omega
  constructor
  · exact connected_of_const st fun _ hs hr => ⟨_, C.red_constRedGenK _ hg hodd gM hK hs hr⟩
  · exact connected_of_const st fun _ hs hr =>
      ⟨_, C.blue_constBlock (g := g + 2) (by omega) (by omega) gP hs hr⟩

end Corner

end CornerWalk

namespace FibreSwitches

open SimpleGraph TurnBlocks Wheel ColourSwitch CornerWalk

universe v

variable {A : Type v} [AddCommGroup A] {a b s r : A} {m l : ℕ}

/-- **Two steps equal to their own opposite: corner walk for every odd twin pair `(g, g + 2)`.**

For **any** odd `g ≥ 3`, whenever `gcd(m - l, m - 1) = g` and `gcd(m - l, m + 1) = g + 2`
(with `m` even, `0 < l`, `l + 1 < m`), switching the `K = g` consecutive squares
`(l + 1) (s - r), …, (l + g) (s - r)` splits the edges into three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_corner_twin_odd [Finite A] {g : ℕ}
    (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart ![s, r] a b) (gen : AddSubgroup.closure {s, r, a, b} = ⊤)
    (card : Nat.card A = 8 * m) (even : m % 2 = 0)
    (index : (AddSubgroup.closure {s - r, a, b}).index = 2)
    (turn : m • (s - r) = 0 ∨ m • (s - r) = a + b)
    (close : l • (s - r) + s + r = a ∨ l • (s - r) + s + r = b) (pos : 0 < l) (lt : l + 1 < m)
    (hg : 3 ≤ g) (hodd : g % 2 = 1)
    (gM : Nat.gcd (m - l) (m - 1) = g) (gP : Nat.gcd (m - l) (m + 1) = g + 2) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 := by
  classical
  have hge : g + 2 ≤ m - l := Nat.le_of_dvd (by omega) (gP ▸ Nat.gcd_dvd_left (m - l) (m + 1))
  have hK : l + g < m := by omega
  refine isHamiltonDecomposableInto_of_corner_sets ha hb six gen card index turn close pos lt ?_
    fun C st hκ oκ hω oω => ⟨_, _,
      C.balanceBlock hK,
      C.connectedTwinOdd st hg hodd gM gP,
      fun su => no_sideRedGenK su C even hg hodd gM hK hκ oκ hω oω⟩
  rintro rfl
  rw [Nat.gcd_self] at gM
  omega

/-- **A diagonal and one corner, `gcd(m - l, m - 1) = 3` and `gcd(m - l, m + 1) = 5`**:
switching the three adjacent squares `(l + 1) (s - r), (l + 2) (s - r), (l + 3) (s - r)` yields
three Hamilton cycles, unconditionally for every even `m` and `0 < l`, `l + 1 < m`. -/
theorem isHamiltonDecomposableInto_of_corner_red_three_blue_five [Finite A]
    (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart ![s, r] a b) (gen : AddSubgroup.closure {s, r, a, b} = ⊤)
    (card : Nat.card A = 8 * m) (even : m % 2 = 0)
    (index : (AddSubgroup.closure {s - r, a, b}).index = 2)
    (turn : m • (s - r) = 0 ∨ m • (s - r) = a + b)
    (close : l • (s - r) + s + r = a ∨ l • (s - r) + s + r = b) (pos : 0 < l) (lt : l + 1 < m)
    (gM : Nat.gcd (m - l) (m - 1) = 3) (g5 : Nat.gcd (m - l) (m + 1) = 5) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 :=
  isHamiltonDecomposableInto_of_corner_twin_odd ha hb six gen card even index turn close pos lt le_rfl rfl
    gM g5

end FibreSwitches
