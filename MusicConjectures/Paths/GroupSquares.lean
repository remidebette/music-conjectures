module

public import MusicConjectures.Paths.ClockSquares
public import MusicConjectures.Paths.LayerTablePair

/-!
# Eight neighbours in a small commutative group, by lists of squares

`ClockSquares.lean` settles the note clocks of at most 100 notes by lists that the kernel checks.
This file does the same for any finite commutative group of at most 128 elements, written with
numbers: the elements are the numbers below `N`, and a function `add` adds them
(`LayerStages.Coding`).

* `SettlesEight T`: every choice of eight neighbours in `T`, none its own opposite, that reaches
  all elements gives four Hamilton cycles. `SettlesEight.of_addEquiv` takes it to an isomorphic
  group.
* The four steps are four numbers that come before their opposites (`lo`). The weight of a choice
  is the sum of the powers `2 ^ x` of its steps.
* `go`: the kernel goes through the choices `p < q < r < s`. A choice that an automorphism of the
  list `A` takes to a choice of smaller weight needs nothing, by induction on the weight
  (`smaller`). A choice inside a subgroup of the list `B` does not reach all elements (`excused`).
  Each other choice takes the next number of the list `H` (`good`). It holds squares, as in
  `ClockSquares.lean`: a square `x`, `x + p`, `x + p + q`, `x + q` exchanges the colours of its
  two edges of the step `p` and of its two edges of the step `q`, and after all squares each colour
  is one Hamilton cycle. Where no squares were found, it holds the four walks themselves.
* `isGen`, `isAut`: a table of the list `A` is an automorphism. The kernel checks that it respects
  the addition of each generator of a list `G`, and that it sends only 0 to 0
  (`Tables.exists_aut`).
* **`settlesEight_of`**: if the lists pass for each last step `s`, the group is settled.

The squares are only a short way to write four walks: the kernel builds the walks and checks them
with `FourWalks.Good`.
-/

@[expose] public section

namespace GroupSquares

open SimpleGraph PaperLib.SimpleGraph LayerStages

/-- **The group is settled for eight neighbours.** -/
def SettlesEight (T : Type*) [AddCommGroup T] : Prop :=
  ∀ S : Finset T, S.card = 8 → (∀ x ∈ S, -x ∈ S) → (∀ x ∈ S, x + x ≠ 0) →
    AddSubgroup.closure (S : Set T) = ⊤ → IsHamiltonDecomposableInto (circulantGraph (S : Set T)) 4

/-- A group isomorphic to a settled one is settled. -/
theorem SettlesEight.of_addEquiv {T T' : Type*} [AddCommGroup T] [AddCommGroup T'] (e : T ≃+ T')
    (h : SettlesEight T') : SettlesEight T := by
  intro S eight neg own gen
  have m : ∀ x, e x ∈ S.map e.toEquiv.toEmbedding ↔ x ∈ S := fun x =>
    Finset.mem_map' e.toEquiv.toEmbedding
  have := h (S.map e.toEquiv.toEmbedding) (by rw [Finset.card_map, eight])
    (fun x hx => by
      obtain ⟨y, rfl⟩ := e.surjective x
      rw [← map_neg, m]
      exact neg y ((m y).1 hx))
    (fun x hx => by
      obtain ⟨y, rfl⟩ := e.surjective x
      rw [← map_add, ← map_zero e]
      exact fun k => own y ((m y).1 hx) (e.injective k))
    (by
      rw [Finset.coe_map]
      change AddSubgroup.closure (e.toAddMonoidHom '' (S : Set T)) = ⊤
      rw [← AddMonoidHom.map_closure, gen]
      exact AddSubgroup.map_top_of_surjective _ e.surjective)
  let ψ : circulantGraph (S : Set T) ≃g
      circulantGraph (S.map e.toEquiv.toEmbedding : Set T') :=
    ⟨e.toEquiv, by
      intro x y
      change (circulantGraph _).Adj (e x) (e y) ↔ _
      simp only [circulantGraph, fromRel_adj, ← map_sub, Finset.mem_coe, m, ne_eq,
        e.injective.eq_iff]⟩
  exact (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).2 this

/-! ### What the kernel computes -/

/-- The digit number `x` of `F` in base 128: a table of numbers below 128. -/
def dig (F x : ℕ) : ℕ := Nat.mod (Nat.shiftRight F (Nat.mul 7 x)) 128

/-- The element met from `v` by the move `d`. The digits of `M` are the eight moves. -/
def nx (add : ℕ → ℕ → ℕ) (M d v : ℕ) : ℕ := add v (dig M d)

/-- The eight moves in one number: four steps, then their opposites, read in the table `ng`. -/
def moves (ng a b c d : ℕ) : ℕ :=
  a + 128 * (b + 128 * (c + 128 * (d + 128 * (dig ng a + 128 * (dig ng b +
    128 * (dig ng c + 128 * dig ng d))))))

/-- What the square with first corner `x` and the steps `i` and `j` changes
(`ClockSquares.square`). -/
def square (nx : ℕ → ℕ → ℕ) (x i j : ℕ) : ℕ :=
  Nat.xor (Nat.xor (ClockSquares.slot (Nat.xor i j) i j x)
      (ClockSquares.slot (Nat.xor i j) i j (nx j (nx i x))))
    (Nat.xor (ClockSquares.slot (Nat.xor (Nat.xor i j) 4) i j (nx i x))
      (ClockSquares.slot (Nat.xor (Nat.xor i j) 4) i j (nx j x)))

/-- The digits after `k` squares, read from `Q` in base 2048. -/
def paint (nx : ℕ → ℕ → ℕ) (k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ X => X) (fun _ next Q X => next (Nat.div Q 2048) (Nat.xor X
    (square nx (Nat.div (Nat.mod Q 2048) 16) (Nat.mod (Nat.div Q 4) 4) (Nat.mod Q 4)))) k

/-- The walk of the colour `c`, from `v` by the move `d`. The next move is read from `X`. -/
def walk (nx : ℕ → ℕ → ℕ) (X c k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ _ => 0) (fun _ next v d => Nat.add d (Nat.mul 8 (next (nx d v)
    (Nat.xor (Nat.xor d 4) (Nat.mod (Nat.shiftRight X
      (Nat.add (Nat.mul 12 (nx d v)) (Nat.mul 3 c))) 8))))) k

/-- The squares of `h` give four Hamilton cycles: `h` holds the number of squares (6 binary
digits), the first moves of the four walks (3 each), and the squares (11 each). -/
def goodSquares (N : ℕ) (add : ℕ → ℕ → ℕ) (ng a b c d h : ℕ) : Bool :=
  FourWalks.Good N (nx add (moves ng a b c d)) fun i => walk (nx add (moves ng a b c d))
    (paint (nx add (moves ng a b c d)) (h % 64) (h / 2 ^ 18) (2340 * ((2 ^ (12 * N) - 1) / 4095)))
    i N 0 (h / 2 ^ (6 + 3 * i.1) % 8)

/-- The number `h` gives four Hamilton cycles. If it is odd, `h / 2` holds squares. If it is even,
`h / 2` holds the four walks themselves, one after the other: the `N` moves of each, in base 8. -/
def good (N : ℕ) (add : ℕ → ℕ → ℕ) (ng a b c d h : ℕ) : Bool :=
  bif Nat.beq (h % 2) 1 then goodSquares N add ng a b c d (h / 2) else
    FourWalks.Good N (nx add (moves ng a b c d)) fun i => Nat.div (h / 2) (Nat.pow 8 (N * i.1))

/-- The table `ng` gives the opposite of each element. -/
def isNeg (N : ℕ) (add : ℕ → ℕ → ℕ) (ng : ℕ) : Bool :=
  (List.range N).all fun x => Nat.blt (dig ng x) N && Nat.beq (add x (dig ng x)) 0

/-- `x` comes before its opposite. -/
def lo (ng x : ℕ) : Bool := Nat.blt x (dig ng x)

/-- `x` or its opposite, the one that comes first. -/
def nm (ng x : ℕ) : ℕ := bif Nat.blt x (dig ng x) then x else dig ng x

/-- The weight of the images of four steps by the table `F`. -/
def wt (ng F a b c d : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.pow 2 (nm ng (dig F a))) (Nat.pow 2 (nm ng (dig F b))))
    (Nat.add (Nat.pow 2 (nm ng (dig F c))) (Nat.pow 2 (nm ng (dig F d))))

/-- A table of the list `A` takes the four steps to steps of smaller weight. -/
def smaller (ng : ℕ) (A : List ℕ) (a b c d : ℕ) : Bool :=
  force (Nat.add (Nat.add (Nat.pow 2 a) (Nat.pow 2 b)) (Nat.add (Nat.pow 2 c) (Nat.pow 2 d)))
    fun w => A.any fun F => Nat.blt (wt ng F a b c d) w

/-- The numbers of `G` generate: each number `a` other than 0 is `(a - g) + g` for some `g` of
`G` between 1 and `a`. -/
def isGen (N : ℕ) (add : ℕ → ℕ → ℕ) (G : List ℕ) : Bool :=
  (G.all fun g => Nat.blt g N) && (List.range N).all fun a => Nat.beq a 0 ||
    G.any fun g => Nat.blt 0 g && Nat.ble g a && Nat.beq (add (Nat.sub a g) g) a

/-- The table `F` is an automorphism: it sends 0 to 0 and nothing else to 0, and it respects the
addition of a generator of `G`. -/
def isAut (N : ℕ) (add : ℕ → ℕ → ℕ) (G : List ℕ) (F : ℕ) : Bool :=
  Nat.beq (dig F 0) 0 && (List.range N).all fun a => Nat.blt (dig F a) N &&
    (Nat.beq a 0 || !Nat.beq (dig F a) 0) &&
    G.all fun g => Nat.beq (dig F (add a g)) (add (dig F a) (dig F g))

/-- The four steps are in one of the lists of `B`. -/
def excused (B : List (List ℕ)) (a b c d : ℕ) : Bool :=
  B.any fun S => S.contains a && S.contains b && S.contains c && S.contains d

/-- The elements that come before their opposites and before `s`. -/
def lows (N ng s : ℕ) : List ℕ := (List.range N).filter fun x => lo ng x && Nat.blt x s

/-- The choices `p < q < r` of three steps before `s`. -/
def todo (N ng s : ℕ) : List (ℕ × ℕ × ℕ) :=
  (lows N ng s).flatMap fun r => (lows N ng r).flatMap fun q => (lows N ng q).map fun p =>
    (p, q, r)

/-- The list `H` serves in order the choices that need squares. -/
def go (N : ℕ) (add : ℕ → ℕ → ℕ) (ng : ℕ) (A : List ℕ) (B : List (List ℕ)) (s : ℕ) :
    List (ℕ × ℕ × ℕ) → List ℕ → Bool
  | [], _ => true
  | (p, q, r) :: L, H =>
    bif smaller ng A p q r s || excused B p q r s then go N add ng A B s L H else
      H.head?.any (good N add ng p q r s) && go N add ng A B s L H.tail

/-- What the kernel checks for the last step `s`. -/
def check (N : ℕ) (add : ℕ → ℕ → ℕ) (ng : ℕ) (A : List ℕ) (B : List (List ℕ)) (s : ℕ)
    (H : List ℕ) : Bool :=
  go N add ng A B s (todo N ng s) H

/-- Some list serves the choices with last step `s`. -/
def Checked (N : ℕ) (add : ℕ → ℕ → ℕ) (ng : ℕ) (A : List ℕ) (B : List (List ℕ)) (s : ℕ) : Prop :=
  ∃ H, check N add ng A B s H = true

theorem exists_of_go {N : ℕ} {add : ℕ → ℕ → ℕ} {ng : ℕ} {A : List ℕ} {B : List (List ℕ)}
    {s p q r : ℕ} : ∀ {L : List (ℕ × ℕ × ℕ)} {H : List ℕ}, go N add ng A B s L H = true →
    (p, q, r) ∈ L → smaller ng A p q r s = true ∨ excused B p q r s = true ∨
      ∃ h, good N add ng p q r s h = true
  | (p', q', r') :: L, H, e, m => by
    rw [go] at e
    by_cases k : (smaller ng A p' q' r' s || excused B p' q' r' s) = true
    · rw [k, Bool.cond_true] at e
      rcases List.mem_cons.1 m with m | m
      · obtain ⟨rfl, rfl, rfl⟩ := by simpa using m
        rcases Bool.or_eq_true _ _ ▸ k with k | k
        exacts [Or.inl k, Or.inr (Or.inl k)]
      · exact exists_of_go e m
    · rw [Bool.not_eq_true] at k
      rw [k, Bool.cond_false, Bool.and_eq_true, Option.any_eq_true] at e
      rcases List.mem_cons.1 m with m | m
      · obtain ⟨rfl, rfl, rfl⟩ := by simpa using m
        obtain ⟨h, -, e⟩ := e.1
        exact Or.inr (Or.inr ⟨h, e⟩)
      · exact exists_of_go e.2 m

theorem mem_lows {N ng s x : ℕ} : x ∈ lows N ng s ↔ x < N ∧ lo ng x = true ∧ x < s := by
  simp only [lows, List.mem_filter, List.mem_range, Bool.and_eq_true, Nat.blt_eq]

theorem mem_todo {N ng s p q r : ℕ} (hp : lo ng p = true) (hq : lo ng q = true)
    (hr : lo ng r = true) (pq : p < q) (qr : q < r) (rs : r < s) (hs : s < N) :
    (p, q, r) ∈ todo N ng s := by
  simp only [todo, List.mem_flatMap, List.mem_map, mem_lows]
  exact ⟨r, ⟨by omega, hr, rs⟩, q, ⟨by omega, hq, qr⟩, p, ⟨by omega, hp, pq⟩, rfl⟩

/-! ### What it proves -/

section

variable {T : Type*} [AddCommGroup T] {N : ℕ} {add : ℕ → ℕ → ℕ} {c : ℕ → T} {ng : ℕ}

theorem dig_lt (F x : ℕ) : dig F x < 128 := Nat.mod_lt _ (by decide)

/-- The steps of the numbers of `P`, and their opposites. -/
def Full (c : ℕ → T) (P : Finset ℕ) : Set T := {t | ∃ x ∈ P, t = c x ∨ t = -c x}

/-- The choice `P` is settled. -/
def Ok (c : ℕ → T) (P : Finset ℕ) : Prop :=
  AddSubgroup.closure (Full c P) = ⊤ → IsHamiltonDecomposableInto (circulantGraph (Full c P)) 4

/-- What the tables must be: a coding of the group, and its opposites. -/
structure Tables (T : Type*) [AddCommGroup T] (N : ℕ) (add : ℕ → ℕ → ℕ) (c : ℕ → T) (ng : ℕ) :
    Prop where
  coding : Coding T N add c
  zero : c 0 = 0
  big : N ≤ 128
  neg : isNeg N add ng = true

namespace Tables

variable (V : Tables T N add c ng)
include V

theorem ng_lt {x : ℕ} (hx : x < N) : dig ng x < N := by
  have := V.neg
  simp only [isNeg, List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.blt_eq] at this
  exact (this x hx).1

theorem c_ng {x : ℕ} (hx : x < N) : c (dig ng x) = -c x := by
  have := V.neg
  simp only [isNeg, List.all_eq_true, List.mem_range, Bool.and_eq_true, nat_beq] at this
  have e := congrArg c (this x hx).2
  rw [V.coding.map_add, V.zero] at e
  exact eq_neg_of_add_eq_zero_right e

theorem ng_ng {x : ℕ} (hx : x < N) : dig ng (dig ng x) = x :=
  V.coding.inj (V.ng_lt (V.ng_lt hx)) hx (by rw [V.c_ng (V.ng_lt hx), V.c_ng hx, neg_neg])

/-- Two elements that come before their opposites are not opposite. -/
theorem add_ne_zero {x y : ℕ} (hx : x < N) (hy : y < N) (lx : lo ng x = true)
    (ly : lo ng y = true) : c x + c y ≠ 0 := fun h => by
  have e : y = dig ng x := V.coding.inj hy (V.ng_lt hx) (by
    rw [V.c_ng hx]; exact eq_neg_of_add_eq_zero_right h)
  have := V.ng_ng hx
  rw [lo, Nat.blt_eq] at lx ly
  rw [e, this] at ly
  omega

theorem eq_of_c_eq_or {x y : ℕ} (hx : x < N) (hy : y < N) (lx : lo ng x = true)
    (ly : lo ng y = true) (h : c x = c y ∨ c x = -c y) : x = y := by
  rcases h with h | h
  · exact V.coding.inj hx hy h
  · exact absurd (by rw [h, neg_add_cancel]) (V.add_ne_zero hx hy lx ly)

/-- The move `i` of four steps, in the group. -/
theorem c_nx {a b d e : ℕ} (ha : a < N) (hb : b < N) (hd : d < N) (he : e < N) :
    ∀ i < 8, ∀ v, c (nx add (moves ng a b d e) i v) =
      c v + FourWalks.move ![c a, c b, c d, c e] i := by
  intro i hi v
  have big := V.big
  have key : ∀ m : ℕ, moves ng a b d e / 2 ^ (7 * i) % 128 = m →
      c (nx add (moves ng a b d e) i v) = c v + c m := by
    rintro m rfl
    change c (add v ((moves ng a b d e >>> (7 * i)) % 128)) = _
    rw [Nat.shiftRight_eq_div_pow, V.coding.map_add]
  have a1 : a < 128 := by omega
  have b1 : b < 128 := by omega
  have d1 : d < 128 := by omega
  have e1 : e < 128 := by omega
  have a2 := dig_lt ng a
  have b2 := dig_lt ng b
  have d2 := dig_lt ng d
  have e2 := dig_lt ng e
  interval_cases i
  · exact key a (by rw [moves, ClockSquares.digit_zero a1])
  · exact key b (by rw [moves, ClockSquares.digit_succ _ a1, ClockSquares.digit_zero b1])
  · exact key d (by
      rw [moves, ClockSquares.digit_succ _ a1, ClockSquares.digit_succ _ b1,
        ClockSquares.digit_zero d1])
  · exact key e (by
      rw [moves, ClockSquares.digit_succ _ a1, ClockSquares.digit_succ _ b1,
        ClockSquares.digit_succ _ d1, ClockSquares.digit_zero e1])
  · exact (key (dig ng a) (by
      rw [moves, ClockSquares.digit_succ _ a1, ClockSquares.digit_succ _ b1,
        ClockSquares.digit_succ _ d1, ClockSquares.digit_succ _ e1,
        ClockSquares.digit_zero a2])).trans (by rw [V.c_ng ha]; rfl)
  · exact (key (dig ng b) (by
      rw [moves, ClockSquares.digit_succ _ a1, ClockSquares.digit_succ _ b1,
        ClockSquares.digit_succ _ d1, ClockSquares.digit_succ _ e1, ClockSquares.digit_succ _ a2,
        ClockSquares.digit_zero b2])).trans (by rw [V.c_ng hb]; rfl)
  · exact (key (dig ng d) (by
      rw [moves, ClockSquares.digit_succ _ a1, ClockSquares.digit_succ _ b1,
        ClockSquares.digit_succ _ d1, ClockSquares.digit_succ _ e1, ClockSquares.digit_succ _ a2,
        ClockSquares.digit_succ _ b2, ClockSquares.digit_zero d2])).trans (by
          rw [V.c_ng hd]; rfl)
  · exact (key (dig ng e) (by
      rw [moves, ClockSquares.digit_succ _ a1, ClockSquares.digit_succ _ b1,
        ClockSquares.digit_succ _ d1, ClockSquares.digit_succ _ e1, ClockSquares.digit_succ _ a2,
        ClockSquares.digit_succ _ b2, ClockSquares.digit_succ _ d2]
      simpa using e2)).trans (by rw [V.c_ng he]; rfl)

/-- **Squares that the kernel has checked.** -/
theorem ok_of_good [Finite T] {p q r s h : ℕ} (pq : p < q) (qr : q < r) (rs : r < s) (hs : s < N)
    (lp : lo ng p = true) (lq : lo ng q = true) (lr : lo ng r = true) (ls : lo ng s = true)
    (g : good N add ng p q r s h = true) : Ok c {p, q, r, s} := fun _ => by
  obtain ⟨W, g⟩ : ∃ W, FourWalks.Good N (nx add (moves ng p q r s)) W = true := by
    rw [good] at g
    cases k : Nat.beq (h % 2) 1 <;> rw [k] at g
    · exact ⟨_, Bool.cond_false.symm.trans g⟩
    · exact ⟨_, Bool.cond_true.symm.trans g⟩
  let t : Fin 4 → ℕ := ![p, q, r, s]
  have ht : ∀ i, t i < N ∧ lo ng (t i) = true := by
    intro i; fin_cases i
    exacts [⟨show p < N by omega, lp⟩, ⟨show q < N by omega, lq⟩, ⟨show r < N by omega, lr⟩,
      ⟨hs, ls⟩]
  have tinj : Function.Injective t := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp [t] at e <;> first | rfl | omega
  have ut : ![c p, c q, c r, c s] = fun i => c (t i) := by
    funext i; fin_cases i <;> rfl
  have C : FourWalks.Chart ![c p, c q, c r, c s] N c (nx add (moves ng p q r s)) :=
    { card := V.coding.card
      zero := V.zero
      surj := V.coding.surj
      lt := fun _ _ => V.coding.lt _ _
      next := V.c_nx (by omega) (by omega) (by omega) hs }
  have := C.isHamiltonDecomposableInto (by omega)
    (by rw [ut]; exact fun i j e => tinj (V.coding.inj (ht i).1 (ht j).1 e))
    (fun i j e => by
      rw [ut] at e
      exact V.add_ne_zero (ht i).1 (ht j).1 (ht i).2 (ht j).2 e) g
  convert this using 1
  ext x y
  have m : ∀ z : T, z ∈ Full c {p, q, r, s} ↔ (∃ i, c (t i) = z) ∨ ∃ i, c (t i) = -z := by
    intro z
    have im : ∀ x, x ∈ ({p, q, r, s} : Finset ℕ) ↔ ∃ i, t i = x := fun x => by
      simp [t, Fin.exists_fin_succ, eq_comm]
    constructor
    · rintro ⟨x, hx, e⟩
      obtain ⟨i, rfl⟩ := (im x).1 hx
      rcases e with e | e
      · exact Or.inl ⟨i, e.symm⟩
      · exact Or.inr ⟨i, by rw [e, neg_neg]⟩
    · rintro (⟨i, e⟩ | ⟨i, e⟩)
      · exact ⟨t i, (im _).2 ⟨i, rfl⟩, Or.inl e.symm⟩
      · exact ⟨t i, (im _).2 ⟨i, rfl⟩, Or.inr (by rw [e, neg_neg])⟩
  simp only [circulantGraph, fromRel_adj, m, ut, Set.mem_range, neg_sub]
  tauto

/-- A table that passes `isAut` is an automorphism. -/
theorem exists_aut {G : List ℕ} (hG : isGen N add G = true) {F : ℕ}
    (h : isAut N add G F = true) :
    ∃ φ : T ≃+ T, ∀ a < N, dig F a < N ∧ φ (c a) = c (dig F a) := by
  simp only [isAut, List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.blt_eq, nat_beq,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  simp only [isGen, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    Nat.blt_eq, Nat.ble_eq, nat_beq, Bool.or_eq_true] at hG
  obtain ⟨F0, h⟩ := h
  have hc := V.coding
  choose idx i1 i2 using hc.surj
  have : Finite T := Nat.finite_of_card_ne_zero (by rw [hc.card]; have := i1 0; omega)
  have i3 : ∀ a < N, idx (c a) = a := fun a ha => hc.inj (i1 _) ha (i2 _)
  let φ : T → T := fun t => c (dig F (idx t))
  have φc : ∀ a < N, φ (c a) = c (dig F a) := fun a ha => by
    change c (dig F (idx (c a))) = _
    rw [i3 a ha]
  have φ0 : φ 0 = 0 := by
    have := φc 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) (i1 0))
    rwa [V.zero, F0, V.zero] at this
  -- the addition of a generator
  have step : ∀ t, ∀ g ∈ G, φ (t + c g) = φ t + φ (c g) := fun t g hg => by
    have e : idx (t + c g) = add (idx t) g :=
      hc.inj (i1 _) (hc.lt _ _) (by rw [i2, hc.map_add, i2])
    rw [φc g (hG.1 g hg)]
    change c (dig F (idx (t + c g))) = c (dig F (idx t)) + _
    rw [e, (h _ (i1 t)).2 g hg, hc.map_add]
  -- the addition of any element, by induction on its number
  have all : ∀ a, a < N → ∀ t, φ (t + c a) = φ t + φ (c a) := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
    intro ha t
    rcases hG.2 a ha with rfl | ⟨g, hg, ⟨g0, ga⟩, e⟩
    · rw [V.zero, add_zero, φ0, add_zero]
    · have e' : c a = c (a - g) + c g := by rw [← hc.map_add]; exact congrArg c e.symm
      have lt : a - g < a := by omega
      have h1 : φ (t + c a) = φ t + φ (c (a - g)) + φ (c g) := by
        rw [e', ← add_assoc, step _ g hg, ih _ lt (by omega)]
      have h2 : φ (c a) = φ (c (a - g)) + φ (c g) := by
        have := step (c (a - g)) g hg
        rwa [← e'] at this
      rw [h1, h2, add_assoc]
  have add' : ∀ t t', φ (t + t') = φ t + φ t' := fun t t' => by
    have := all _ (i1 t') t
    rwa [i2] at this
  have inj : Function.Injective (AddMonoidHom.mk' φ add') :=
    (injective_iff_map_eq_zero _).2 fun t e => by
      have e0 : dig F (idx t) = 0 := hc.inj (h _ (i1 t)).1.1
        (Nat.lt_of_le_of_lt (Nat.zero_le _) (i1 0)) (by rw [V.zero]; exact e)
      rcases (h _ (i1 t)).1.2 with k | k
      · rw [← i2 t, k, V.zero]
      · exact absurd (nat_beq.2 e0) (Bool.eq_false_iff.1 k)
  exact ⟨AddEquiv.ofBijective (AddMonoidHom.mk' φ add') (Finite.injective_iff_bijective.1 inj),
    fun a ha => ⟨(h a ha).1.1, φc a ha⟩⟩

/-- The element that comes first, of `z` and its opposite, when `z` is not its own opposite. -/
theorem nm_spec {z : ℕ} (hz : z < N) (own : c z + c z ≠ 0) :
    nm ng z < N ∧ lo ng (nm ng z) = true ∧ (c (nm ng z) = c z ∨ c (nm ng z) = -c z) := by
  have ne : dig ng z ≠ z := fun e => own (by
    nth_rw 2 [← e]; rw [V.c_ng hz, add_neg_cancel])
  by_cases k : z < dig ng z
  · have e : nm ng z = z := by rw [nm, Nat.blt_eq.mpr k, Bool.cond_true]
    rw [e]
    exact ⟨hz, by rw [lo, Nat.blt_eq.mpr k], Or.inl rfl⟩
  · have e : nm ng z = dig ng z := by
      rw [nm, Bool.eq_false_iff.2 fun k' => k (Nat.blt_eq.mp k'), Bool.cond_false]
    rw [e]
    exact ⟨V.ng_lt hz, by rw [lo, Nat.blt_eq, V.ng_ng hz]; omega, Or.inr (V.c_ng hz)⟩

end Tables

/-- The numbers of `P` are elements that come before their opposites. -/
def Low (N ng : ℕ) (P : Finset ℕ) : Prop := ∀ x ∈ P, x < N ∧ lo ng x = true

/-- The weight of a choice. -/
def weight (P : Finset ℕ) : ℕ := ∑ x ∈ P, 2 ^ x

/-- A choice that an automorphism takes to a settled one is settled. -/
theorem Tables.ok_of_aut (V : Tables T N add c ng) {G : List ℕ} (hG : isGen N add G = true)
    {F : ℕ} (hF : isAut N add G F = true)
    {P : Finset ℕ} (low : Low N ng P) :
    ∃ P' : Finset ℕ, P'.card = P.card ∧ Low N ng P' ∧
      weight P' = ∑ x ∈ P, 2 ^ nm ng (dig F x) ∧ (Ok c P' → Ok c P) := by
  classical
  obtain ⟨φ, hφ⟩ := V.exists_aut hG hF
  have own : ∀ x ∈ P, c (dig F x) + c (dig F x) ≠ 0 := fun x hx e => by
    rw [← (hφ x (low x hx).1).2, ← map_add, ← map_zero φ] at e
    exact V.add_ne_zero (low x hx).1 (low x hx).1 (low x hx).2 (low x hx).2 (φ.injective e)
  have spec := fun x (hx : x ∈ P) => V.nm_spec (hφ x (low x hx).1).1 (own x hx)
  have im : ∀ x ∈ P, c (nm ng (dig F x)) = φ (c x) ∨ c (nm ng (dig F x)) = -φ (c x) :=
    fun x hx => by rw [(hφ x (low x hx).1).2]; exact (spec x hx).2.2
  have inj : Set.InjOn (fun x => nm ng (dig F x)) (P : Set ℕ) := by
    intro x hx y hy e
    have hx := Finset.mem_coe.1 hx
    have hy := Finset.mem_coe.1 hy
    have e : c (nm ng (dig F x)) = c (nm ng (dig F y)) := congrArg c e
    refine V.eq_of_c_eq_or (low x hx).1 (low y hy).1 (low x hx).2 (low y hy).2 ?_
    rcases im x hx with h1 | h1 <;> rcases im y hy with h2 | h2 <;> rw [h1, h2] at e
    · exact Or.inl (φ.injective e)
    · exact Or.inr (φ.injective (by rw [map_neg]; exact e))
    · exact Or.inr (φ.injective (by rw [map_neg]; exact neg_eq_iff_eq_neg.1 e))
    · exact Or.inl (φ.injective (neg_injective e))
  have full : ∀ t, φ t ∈ Full c (P.image fun x => nm ng (dig F x)) ↔ t ∈ Full c P := by
    intro t
    simp only [Full, Set.mem_ofPred_eq, Finset.exists_mem_image]
    refine exists_congr fun x => and_congr_right fun hx => ?_
    rcases im x hx with h | h <;> rw [h]
    · rw [← map_neg, φ.injective.eq_iff, φ.injective.eq_iff]
    · rw [neg_neg, ← map_neg, φ.injective.eq_iff, φ.injective.eq_iff, or_comm]
  refine ⟨P.image fun x => nm ng (dig F x), Finset.card_image_of_injOn inj, fun y hy => ?_,
    Finset.sum_image inj, fun ok gen => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨(spec x hx).1, (spec x hx).2.1⟩
  · have set : Full c (P.image fun x => nm ng (dig F x)) = φ.toAddMonoidHom '' Full c P := by
      ext t
      obtain ⟨t, rfl⟩ := φ.surjective t
      rw [full]
      exact ⟨fun h => ⟨t, h, rfl⟩, fun ⟨t', h, e⟩ => by rwa [← φ.injective e]⟩
    have gen' : AddSubgroup.closure (Full c (P.image fun x => nm ng (dig F x))) = ⊤ := by
      rw [set, ← AddMonoidHom.map_closure, gen]
      exact AddSubgroup.map_top_of_surjective _ φ.surjective
    let ψ : circulantGraph (Full c P) ≃g
        circulantGraph (Full c (P.image fun x => nm ng (dig F x))) :=
      ⟨φ.toEquiv, by
        intro x y
        change (circulantGraph _).Adj (φ x) (φ y) ↔ _
        simp only [circulantGraph, fromRel_adj, ← map_sub, full, ne_eq, φ.injective.eq_iff]⟩
    exact (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).2 (ok gen')

/-- A choice inside a subgroup that is not the whole group is settled: it does not reach all
elements. -/
theorem Tables.ok_of_part (V : Tables T N add c ng) {S : List ℕ} (hS : isPartIn N add S = true)
    {P : Finset ℕ} (low : Low N ng P) (mem : ∀ x ∈ P, x ∈ S) : Ok c P := fun gen => by
  obtain ⟨G, ne, hG⟩ := exists_partIn V.coding V.zero hS
  refine absurd (top_le_iff.1 (gen ▸ (AddSubgroup.closure_le G).2 ?_)) ne
  rintro t ⟨x, hx, rfl | rfl⟩
  · exact (hG x (low x hx).1).2 (mem x hx)
  · exact neg_mem ((hG x (low x hx).1).2 (mem x hx))

theorem weight_four {p q r s : ℕ} (pq : p < q) (qr : q < r) (rs : r < s) (f : ℕ → ℕ) :
    ∑ x ∈ ({p, q, r, s} : Finset ℕ), f x = f p + f q + (f r + f s) := by
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega), Finset.sum_singleton]
  ring

/-- **Lists that the kernel has checked settle the group.** -/
theorem settlesEight_of (V : Tables T N add c ng) {G A : List ℕ} {B : List (List ℕ)}
    (hG : isGen N add G = true) (hA : A.all (isAut N add G) = true)
    (hB : B.all (isPartIn N add) = true)
    (h : ∀ s < N, lo ng s = true → Checked N add ng A B s) : SettlesEight T := by
  classical
  have hc := V.coding
  have fin : Finite T := Nat.finite_of_card_ne_zero (by
    rw [hc.card]; obtain ⟨a, ha, -⟩ := hc.surj 0; omega)
  -- every choice of four numbers, by induction on the weight
  have all : ∀ m (P : Finset ℕ), P.card = 4 → Low N ng P → weight P = m → Ok c P := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro P four low wP
    let o := P.orderEmbOfFin four
    have mem : ∀ i, o i ∈ P := Finset.orderEmbOfFin_mem P four
    have eP : P = {o 0, o 1, o 2, o 3} := by
      ext x
      have h1 : x ∈ P ↔ x ∈ Set.range o := by rw [Finset.range_orderEmbOfFin]; rfl
      rw [h1]
      simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
    have pq : o 0 < o 1 := o.strictMono (by decide)
    have qr : o 1 < o 2 := o.strictMono (by decide)
    have rs : o 2 < o 3 := o.strictMono (by decide)
    obtain ⟨H, hH⟩ := h (o 3) (low _ (mem 3)).1 (low _ (mem 3)).2
    rcases exists_of_go hH (mem_todo (low _ (mem 0)).2 (low _ (mem 1)).2 (low _ (mem 2)).2 pq qr
      rs (low _ (mem 3)).1) with k | k | ⟨g, k⟩
    · rw [smaller, force_eq, List.any_eq_true] at k
      obtain ⟨F, hF, lt⟩ := k
      obtain ⟨P', card, low', w', ok⟩ := V.ok_of_aut hG (List.all_eq_true.1 hA F hF) low
      refine ok (ih (weight P') ?_ P' (card.trans four) low' rfl)
      rw [← wP, w', weight, eP, weight_four pq qr rs, weight_four pq qr rs]
      exact Nat.blt_eq.mp lt
    · rw [excused, List.any_eq_true] at k
      obtain ⟨S, hS, k⟩ := k
      simp only [Bool.and_eq_true, List.contains_iff_mem] at k
      refine V.ok_of_part (List.all_eq_true.1 hB S hS) low fun x hx => ?_
      rw [eP] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [k.1.1.1, k.1.1.2, k.1.2, k.2]
    · rw [eP]
      exact V.ok_of_good pq qr rs (low _ (mem 3)).1 (low _ (mem 0)).2 (low _ (mem 1)).2
        (low _ (mem 2)).2 (low _ (mem 3)).2 k
  -- eight neighbours are such a choice
  intro S eight neg own gen
  choose idx i1 i2 using hc.surj
  have inj : Function.Injective idx := fun t t' e => by rw [← i2 t, e, i2]
  have ne : ∀ t ∈ S, idx t ≠ idx (-t) := fun t ht e =>
    own t ht (by nth_rw 2 [inj e]; exact add_neg_cancel t)
  have ngi : ∀ t, dig ng (idx t) = idx (-t) := fun t =>
    hc.inj (V.ng_lt (i1 t)) (i1 _) (by rw [V.c_ng (i1 t), i2, i2])
  let Q := S.filter fun t => idx t < idx (-t)
  have c1 : Q.card = (S.filter fun t => ¬ idx t < idx (-t)).card := by
    refine Finset.card_nbij' (fun t => -t) (fun t => -t) ?_ ?_ (fun t _ => neg_neg t)
      fun t _ => neg_neg t
    · intro t ht
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨neg t h1, by dsimp only; rw [neg_neg]; omega⟩)
    · intro t ht
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
      have := ne t h1
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨neg t h1, by dsimp only; rw [neg_neg]; omega⟩)
  have c2 := Finset.card_filter_add_card_filter_not (s := S) fun t => idx t < idx (-t)
  have four : (Q.image idx).card = 4 := by
    rw [Finset.card_image_of_injective _ inj]
    change Q.card + _ = _ at c2
    omega
  have low : Low N ng (Q.image idx) := fun x hx => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨i1 t, by rw [lo, Nat.blt_eq, ngi]; exact (Finset.mem_filter.1 ht).2⟩
  have set : Full c (Q.image idx) = (S : Set T) := by
    ext t
    simp only [Full, Set.mem_ofPred_eq, Finset.exists_mem_image, i2, Finset.mem_coe]
    constructor
    · rintro ⟨t', ht', rfl | rfl⟩
      · exact (Finset.mem_filter.1 ht').1
      · exact neg _ (Finset.mem_filter.1 ht').1
    · intro ht
      by_cases k : idx t < idx (-t)
      · exact ⟨t, Finset.mem_filter.2 ⟨ht, k⟩, Or.inl rfl⟩
      · have := ne t ht
        exact ⟨-t, Finset.mem_filter.2 ⟨neg t ht, by rw [neg_neg]; omega⟩, Or.inr (neg_neg t).symm⟩
  have := all _ _ four low rfl
  rw [Ok, set] at this
  exact this gen

/-- The lists pass for every last step, if they pass for those of the list `L` and nothing is
asked for the others. -/
theorem checked_of {A : List ℕ} {B : List (List ℕ)} {L : List ℕ}
    (hL : ∀ s ∈ L, Checked N add ng A B s)
    (rest : ((List.range N).all fun s => L.contains s || !lo ng s ||
      check N add ng A B s []) = true) :
    ∀ s < N, lo ng s = true → Checked N add ng A B s := fun s hs ls => by
  have := List.all_eq_true.1 rest s (List.mem_range.2 hs)
  simp only [Bool.or_eq_true, List.contains_iff_mem, Bool.not_eq_true', ls] at this
  rcases this with (k | k) | k
  · exact hL s k
  · exact absurd k (by decide)
  · exact ⟨[], k⟩

end

end GroupSquares
