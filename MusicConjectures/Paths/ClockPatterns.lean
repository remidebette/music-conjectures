module

public import MusicConjectures.Paths.ClockSquares
public import MusicConjectures.Paths.LiftedWalks

/-!
# Eight neighbours on a note clock, by patterns on fewer notes

Four steps on a note clock of `n` notes, and a number `m` that divides `n`. On `m` notes the steps
become smaller, and some may coincide. A *pattern* is a set of four closed walks there, which each
meet all `m` notes once and share out all edges. Its moves, repeated, give four Hamilton cycles on
`n` notes, if what the moves of each walk add up to on `n` notes has the greatest common divisor `m`
with `n` (`FourWalks.Walks.lift`). So one pattern serves many choices of steps.

* `good net m B ρ h`: the kernel builds the four walks of a pattern and checks them. A pattern is
  written as a base and a few squares, as in `ClockSquares.lean`: a square exchanges two colours on
  four edges. `ρ` holds the four steps, and, if `net`, how many times each walk uses each step
  forwards more than backwards. `pattern_of_good` says what this proves.
* `fits`, `serves`: which pattern serves which steps. The steps may be multiplied by a unit, and
  their order and their signs do not matter. A step has two numbers below `m / 2` on `m` notes with
  its opposite: the entries of the list `Lists.E` are found by these numbers. Nothing has to be
  proved about the way an entry is found: a wrong one would not fit.
* `covers L n a b c d`: the kernel goes through all steps `x`, `y`, `z` whose greatest common
  divisors with `n` are `a`, `b` and `c`, with the last step `d`, and each choice is served.
* **`Lists.Part.covered`**: then all these graphs split into four Hamilton cycles.

Example: the steps 13, 4, 6 and 2 on 104 notes are, on 8 notes, 5, 4, 6 and 2, that is 3, 4, 2 and
2 up to signs. So `m` is 8, two steps coincide there, and 4 is its own opposite. No step may be 0 on
`m` notes, since no walk may stay in place. `scripts/alspach_clock_patterns.js` chooses `m` and
writes the lists, in the folder `ClockPatterns`.

Tours lifted from a quotient are used by C. Fan, D. R. Lick and J. Liu, *Discrete Math.* 158 (1996)
49-62, Section 3, pp. 55-61, and by J. Liu, *Discrete Math.* 131 (1994) 163-171
(`LiftedWalks.lean`). The lists are our own.
-/

@[expose] public section

namespace ClockPatterns

open FourWalks

/-! ### What the kernel computes: a pattern -/

/-- `f v`. The kernel computes `v` first, and only once. -/
def force {α : Type} (v : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) v

/-- The digit number `i` of `x`, in base `b`. -/
def dig (b x i : ℕ) : ℕ := Nat.mod (Nat.div x (Nat.pow b i)) b

/-- The note met from `v` by the move `d`. The digits of `M` in base 1024 are the eight moves. -/
def nx (m M d v : ℕ) : ℕ :=
  Nat.mod (Nat.add v (Nat.mod (Nat.shiftRight M (Nat.mul 10 d)) 1024)) m

/-- The eight moves in one number: the four steps `ρ`, then their opposites. -/
def moves (m ρ : ℕ) : ℕ :=
  dig m ρ 0 + 1024 * (dig m ρ 1 + 1024 * (dig m ρ 2 + 1024 * (dig m ρ 3 + 1024 * ((m - dig m ρ 0) +
    1024 * ((m - dig m ρ 1) + 1024 * ((m - dig m ρ 2) + 1024 * (m - dig m ρ 3)))))))

/-- The digit `b` in base 8, for the colours `c` and `c'` at the note `v`. -/
def slot (b c c' v : ℕ) : ℕ :=
  Nat.shiftLeft (Nat.add (Nat.shiftLeft b (Nat.mul 3 c)) (Nat.shiftLeft b (Nat.mul 3 c')))
    (Nat.mul 12 v)

/-- What the square with first corner `x` and the steps `i` and `j` changes, where the edges of `i`
have the colour `c` and those of `j` the colour `c'`. For each note and each colour, a digit in base
8 holds the two moves of this colour there, as the exclusive or of their numbers. -/
def square (m M x i j c c' : ℕ) : ℕ :=
  force (nx m M i x) fun y => force (Nat.xor i j) fun b =>
    Nat.xor (Nat.xor (slot b c c' x) (slot b c c' (nx m M j y)))
      (Nat.xor (slot (Nat.xor b 4) c c' y) (slot (Nat.xor b 4) c c' (nx m M j x)))

/-- The digits after `k` squares, read from `Q` in base `256 m`. -/
def paint (m M k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ X => X) (fun _ next Q X => next (Nat.div Q (Nat.mul 256 m))
    (force (Nat.mod Q (Nat.mul 256 m)) fun q => Nat.xor X
      (square m M (Nat.div q 256) (Nat.mod (Nat.div q 64) 4) (Nat.mod (Nat.div q 16) 4)
        (Nat.mod (Nat.div q 4) 4) (Nat.mod q 4)))) k

/-- The digits that a pattern starts from. They are half of `b`, or else, if `b` is even, those of
the squares of `b` on the colouring where each step has its own colour. -/
def start (m M b : ℕ) : ℕ :=
  bif Nat.beq (Nat.mod b 2) 1 then Nat.div b 2 else
    paint m M (Nat.mod (Nat.div b 2) 128) (Nat.div b 256) (2340 * ((2 ^ (12 * m) - 1) / 4095))

/-- The digits of the pattern `h`: the first moves of the four walks (3 binary digits each), the
number of its start in the list `B` (8), the number of squares (6), and the squares. -/
def digits (m M : ℕ) (B : List ℕ) (h : ℕ) : ℕ :=
  paint m M (Nat.mod (Nat.div h (2 ^ 20)) 64) (Nat.div h (2 ^ 26))
    (start m M (B.getD (Nat.mod (Nat.div h (2 ^ 12)) 256) 0))

/-- `n` moves of the walk of the colour `c`, from `v` by the move `d`. `V` holds the notes met
before and `E` the edges used, as binary digits, and `T` counts the moves: its digit number `d` in
base 1024 is for the move `d`. The next move is read from `X`. -/
def pass (m M X c full n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  Nat.rec (fun v _ V E T k => Nat.beq v 0 && (Nat.beq V full && k E T))
    (fun _ next v d V E T k => force (nx m M d v) fun v' =>
      force (Nat.xor (Nat.xor d 4) (Nat.mod (Nat.shiftRight X
        (Nat.add (Nat.mul 12 v') (Nat.mul 3 c))) 8)) fun d' =>
      next v' d' (Nat.lor V (Nat.shiftLeft 1 v))
        (Nat.lor E (Nat.shiftLeft 1 (FourWalks.edge d v v')))
        (Nat.add T (Nat.shiftLeft 1 (Nat.mul 10 d))) k) n

/-- `T` counts each step as often as its opposite, and `N - m` times more, for the four digits `N`
of `q` in base `2 m + 1`. -/
def balance (m T q : ℕ) : Bool :=
  let e := fun i : ℕ => Nat.beq (Nat.add (Nat.mod (Nat.shiftRight T (Nat.mul 10 i)) 1024) m)
    (Nat.add (Nat.mod (Nat.shiftRight T (Nat.mul 10 (Nat.add i 4))) 1024) (dig (2 * m + 1) q i))
  e 0 && e 1 && e 2 && e 3

/-- What the kernel checks for the pattern `h` with the record `ρ`: four digits in base `m`, the
steps, then for each walk four digits in base `2 m + 1`. -/
def good (net : Bool) (m : ℕ) (B : List ℕ) (ρ h : ℕ) : Bool :=
  force (moves m ρ) fun M => force (digits m M B h) fun X =>
  force (Nat.sub (Nat.pow 2 m) 1) fun full =>
  let f := fun c T => !net || balance m T
    (Nat.div (Nat.div ρ (Nat.pow m 4)) (Nat.pow (2 * m + 1) (4 * c)))
  pass m M X 0 full m 0 (dig 8 h 0) 0 0 0 fun E T => f 0 T &&
  pass m M X 1 full m 0 (dig 8 h 1) 0 E 0 fun E T => f 1 T &&
  pass m M X 2 full m 0 (dig 8 h 2) 0 E 0 fun E T => f 2 T &&
  pass m M X 3 full m 0 (dig 8 h 3) 0 E 0 fun E T => f 3 T &&
    Nat.beq E (Nat.sub (Nat.pow 2 (Nat.mul 4 m)) 1)

/-- The record number `p` in `R`, where each record has `w` binary digits. -/
def record (R w p : ℕ) : ℕ := Nat.mod (Nat.shiftRight R (Nat.mul w p)) (Nat.pow 2 w)

/-- All patterns of the list, from the record number `p` on. -/
def allGood (net : Bool) (m : ℕ) (B : List ℕ) (R w : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | h :: H, p => (force (record R w p) fun ρ => good net m B ρ h) && allGood net m B R w H (p + 1)

/-! ### What the kernel computes: choices of steps -/

/-- `v` or its opposite, whichever is `r` on `m` notes. -/
def turn (n m r v : ℕ) : ℕ := bif Nat.beq (Nat.mod v m) r then v else Nat.sub n v

/-- The step number `j` of the pattern with the record `ρ`: the step `s`, multiplied by the unit
`V`, or its opposite. It must be the step of the pattern on `m` notes. -/
def step (n m ρ V j s : ℕ) (f : ℕ → Bool) : Bool :=
  force (dig m ρ j) fun r => force (turn n m r (Nat.mod (Nat.mul V s) n)) fun w =>
    Nat.beq (Nat.mod w m) r && f w

/-- What the moves of one walk add up to, where `q` has a digit in base `2 m + 1` for each step. -/
def total (n m q w0 w1 w2 w3 : ℕ) : ℕ :=
  let t := fun j w => Nat.add (Nat.mul (dig (Nat.add (Nat.mul 2 m) 1) q j) w)
    (Nat.mul m (Nat.sub n w))
  Nat.add (Nat.add (t 0 w0) (t 1 w1)) (Nat.add (t 2 w2) (t 3 w3))

/-- The pattern with the record `ρ` serves four steps, multiplied by the unit `V`. -/
def fits (net : Bool) (n m V s0 s1 s2 s3 ρ : ℕ) : Bool :=
  step n m ρ V 0 s0 fun w0 => step n m ρ V 1 s1 fun w1 => step n m ρ V 2 s2 fun w2 =>
  step n m ρ V 3 s3 fun w3 => bif Nat.beq n m then true else
    let g := fun c => Nat.beq (Nat.gcd (total n m (Nat.div (Nat.div ρ (Nat.pow m 4))
      (Nat.pow (Nat.add (Nat.mul 2 m) 1) c)) w0 w1 w2 w3) n) m
    net && (g 0 && g 4 && g 8 && g 12)

/-- One of the `k` patterns from the number `p` on serves the steps. -/
def someFits (net : Bool) (n m R w V s0 s1 s2 s3 k : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ => false) (fun _ next p =>
    force (record R w p) (fits net n m V s0 s1 s2 s3) || next (Nat.succ p)) k

/-- The last of `2 ^ f` entries of `E`, from the number `p` on, whose first `u` binary digits are
`k` or more. Each entry has `w` binary digits. -/
def seek (E w u k f : ℕ) : ℕ → ℕ :=
  Nat.rec (fun p => p) (fun f next p =>
    bif Nat.ble k (Nat.mod (Nat.shiftRight E (Nat.mul w (Nat.add p (Nat.pow 2 f)))) (Nat.pow 2 u))
    then next (Nat.add p (Nat.pow 2 f)) else next p) f

/-- The number below `m / 2` of the note `x` or of its opposite, on `m` notes. -/
def low (m x : ℕ) : ℕ :=
  force (Nat.mod x m) fun r => bif Nat.ble (Nat.mul 2 r) m then r else Nat.sub m r

/-- The lists for the note clocks that go round `m` notes: `R` holds the records of the patterns,
`len` of them, with `w` binary digits each, and `E` the entries, `2 ^ f` or fewer, with `w'` each.
An entry says, for the residues of four steps, which patterns can serve them: 40 binary digits for
the residues, 8 for the number of patterns, 13 for the first one, 8 for the order and the others for
the unit. -/
structure Lists where
  net : Bool
  m : ℕ
  len : ℕ
  R : ℕ
  w : ℕ
  E : ℕ
  w' : ℕ
  f : ℕ

/-- One of four numbers: the digit number `i` of `o`, in base 4, says which. -/
def pick (o i x y z d : ℕ) : ℕ :=
  force (Nat.mod (Nat.shiftRight o (Nat.mul 2 i)) 4) fun j =>
    bif Nat.beq j 0 then x else bif Nat.beq j 1 then y else bif Nat.beq j 2 then z else d

/-- Four different numbers. -/
def distinct (a b c d : ℕ) : Bool :=
  !(Nat.beq a b || Nat.beq a c || Nat.beq a d || Nat.beq b c || Nat.beq b d || Nat.beq c d)

/-- The lists serve the steps `x`, `y`, `z` and `d`. -/
def serves (L : Lists) (n x y z d : ℕ) : Bool :=
  force (Nat.add (low L.m x) (Nat.mul 1024 (Nat.add (low L.m y) (Nat.mul 1024
    (Nat.add (low L.m z) (Nat.mul 1024 (low L.m d)))))))
    fun k =>
  force (Nat.shiftRight (record L.E L.w' (seek L.E L.w' 40 k L.f 0)) 40) fun e =>
  force (Nat.shiftRight e 29) fun V => force (Nat.mod (Nat.shiftRight e 21) 256) fun o =>
  force (pick o 0 x y z d) fun s0 => force (pick o 1 x y z d) fun s1 =>
  force (pick o 2 x y z d) fun s2 => force (pick o 3 x y z d) fun s3 =>
  force (Nat.mod e 256) fun k => force (Nat.mod (Nat.shiftRight e 8) 8192) fun p =>
  (Nat.beq (Nat.gcd V n) 1 && distinct s0 s1 s2 s3 && Nat.ble (Nat.add p k) L.len) &&
    someFits L.net n L.m L.R L.w V s0 s1 s2 s3 k p

/-- `f` holds for the multiples of `a` below `n / 2` that have no more in common with `n`. -/
def each (n a : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec true (fun k ih => (force (Nat.mul a k) fun x => !Nat.beq (Nat.gcd x n) a ||
    Nat.ble n (Nat.mul 2 x) || f x) && ih) (Nat.succ (Nat.div n (Nat.mul 2 a)))

/-- The lists serve all steps with `a`, `b`, `c` and `d` in common with `n`, the last step being
`d`. Two steps with the same number are taken in order. -/
def covers (L : Lists) (n a b c d : ℕ) : Bool :=
  (!Nat.beq a c || Nat.beq a b) && each n a fun x => each n b fun y =>
    (Nat.beq a b && Nat.ble y x) || each n c fun z =>
      (Nat.beq b c && Nat.ble z y) || Nat.beq x d || Nat.beq y d || Nat.beq z d ||
        serves L n x y z d

/-- The same for all choices in a list, each one written as a number in base 1 441. -/
def allCovered (L : Lists) : List ℕ → Bool
  | [] => true
  | q :: Q => covers L (dig 1441 q 4) (dig 1441 q 0) (dig 1441 q 1) (dig 1441 q 2) (dig 1441 q 3) &&
    allCovered L Q

/-- All that the kernel checks for the patterns `H`, from the number `p` on and before the number
`q`. The patterns for one `m` are checked in parts, so that the kernel needs less memory. -/
def Lists.check (L : Lists) (B : List ℕ) (p q : ℕ) (H : List ℕ) : Bool :=
  Nat.blt 0 L.m && Nat.blt L.m 1024 && Nat.beq (Nat.add p H.length) q &&
    allGood L.net L.m B L.R L.w H p

/-! ### What a checked pattern says -/

theorem force_eq {α : Type} (v : ℕ) (f : ℕ → α) : force v f = f v := by cases v <;> rfl

/-- How often the move `d` occurs among the first `n`. -/
def count (μ : ℕ → ℕ) (n d : ℕ) : ℕ := ((Finset.range n).filter fun i => μ i = d).card

/-- `run` ends in a number that does not depend on what follows. -/
theorem run_eq (nx : ℕ → ℕ → ℕ) (full : ℕ) : ∀ n W v V M, ∃ (b : Bool) (M' : ℕ),
    ∀ k : ℕ → Bool, run nx full n W v V M k = (b && k M')
  | 0, _, v, V, M => ⟨Nat.beq v 0 && Nat.beq V full, M, fun _ => (Bool.and_assoc _ _ _).symm⟩
  | n + 1, _, _, _, _ => run_eq nx full n _ _ _ _

theorem pass_succ (m M X c full n v d V E T : ℕ) (k : ℕ → ℕ → Bool) :
    pass m M X c full (n + 1) v d V E T k = force (nx m M d v) fun v' =>
      force (Nat.xor (Nat.xor d 4) (Nat.mod (Nat.shiftRight X
        (Nat.add (Nat.mul 12 v') (Nat.mul 3 c))) 8)) fun d' =>
      pass m M X c full n v' d' (Nat.lor V (Nat.shiftLeft 1 v))
        (Nat.lor E (Nat.shiftLeft 1 (edge d v v')))
        (Nat.add T (Nat.shiftLeft 1 (Nat.mul 10 d))) k := rfl

theorem pass_run {m M X c full : ℕ} : ∀ {n v d V E T : ℕ} {k : ℕ → ℕ → Bool}, d < 8 →
    pass m M X c full n v d V E T k = true → ∃ W, run (nx m M) full n W v V E
      (fun E' => k E' (T + ∑ i ∈ Finset.range n, 2 ^ (10 * digit W i))) = true := by
  intro n
  induction n with
  | zero => intro v d V E T k _ h; exact ⟨0, h⟩
  | succ n ih =>
    intro v d V E T k hd h
    rw [pass_succ, force_eq, force_eq] at h
    obtain ⟨W, hW⟩ := ih (Nat.xor_lt_two_pow (n := 3) (Nat.xor_lt_two_pow (n := 3) hd (by decide))
      (Nat.mod_lt _ (by decide))) h
    have h1 : (d + 8 * W) % 8 = d := by omega
    have h2 : (d + 8 * W) / 8 = W := by omega
    refine ⟨d + 8 * W, ?_⟩
    change run (nx m M) full n ((d + 8 * W) / 8) (nx m M ((d + 8 * W) % 8) v) _
      (E ||| 1 <<< edge ((d + 8 * W) % 8) v (nx m M ((d + 8 * W) % 8) v)) _ = true
    rw [h1, h2]
    convert hW using 3
    rw [Finset.sum_range_succ', digit, pow_zero, Nat.div_one, h1, add_comm _ (2 ^ (10 * d)),
      ← add_assoc]
    refine congrArg (k _) (congrArg₂ (· + ·) (congrArg (T + ·) (Nat.one_shiftLeft _).symm)
      (Finset.sum_congr rfl fun i _ => ?_))
    rw [← digit_succ, h2]

/-- The digits of a sum of powers. -/
theorem digits_sum {B : ℕ} : ∀ {n : ℕ} {a : ℕ → ℕ}, (∀ i < n, a i < B) → ∀ i < n,
    (∑ d ∈ Finset.range n, a d * B ^ d) / B ^ i % B = a i := by
  intro n
  induction n with
  | zero => intro a _ i hi; omega
  | succ n ih =>
    intro a ha i hi
    have B0 : 0 < B := (Nat.zero_le _).trans_lt (ha 0 (by omega))
    have e : ∑ d ∈ Finset.range (n + 1), a d * B ^ d =
        a 0 + B * ∑ d ∈ Finset.range n, a (d + 1) * B ^ d := by
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun d _ => by ring
    rw [e]
    cases i with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0 hi)]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ B0,
        Nat.div_eq_of_lt (ha 0 (by omega)), zero_add]
      exact ih (a := fun i => a (i + 1)) (fun i hi => ha _ (by omega)) i (by omega)

theorem tally_eq {m : ℕ} (hm : m < 1024) {μ : ℕ → ℕ} (lt : ∀ i, μ i < 8) {d : ℕ} (hd : d < 8) :
    (∑ i ∈ Finset.range m, 2 ^ (10 * μ i)) >>> (10 * d) % 1024 = count μ m d := by
  have e : ∑ i ∈ Finset.range m, 2 ^ (10 * μ i) =
      ∑ d ∈ Finset.range 8, count μ m d * 1024 ^ d := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := μ) (t := Finset.range 8)
      fun i _ => Finset.mem_range.2 (lt i)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => 1024 ^ d), Finset.sum_const, smul_eq_mul, count]
    intro i hi
    rw [(Finset.mem_filter.1 hi).2, pow_mul]
    norm_num
  rw [e, Nat.shiftRight_eq_div_pow, pow_mul]
  refine digits_sum (B := 1024) (fun d _ => lt_of_le_of_lt ?_ hm) d hd
  exact (Finset.card_filter_le _ _).trans (Finset.card_range m).le

/-- The digits of `q` in base `2 m + 1` say how much more often each step occurs than its
opposite. -/
def Balanced (m q : ℕ) (μ : ℕ → ℕ) : Prop :=
  ∀ i < 4, count μ m i + m = count μ m (i + 4) + dig (2 * m + 1) q i

/-- The four walks of a record: on `m` notes they meet all notes and share out all edges, and, if
`net`, the record says how much more often each step occurs than its opposite. -/
def Pattern (net : Bool) (m ρ : ℕ) : Prop :=
  ∃ μ Q, Walks (fun i : Fin 4 => ((dig m ρ i : ℕ) : ZMod m)) m μ Q ∧
    (net = true → ∀ c : Fin 4, Balanced m (ρ / m ^ 4 / (2 * m + 1) ^ (4 * (c : ℕ))) (μ c))

theorem balanced_of_true {m q : ℕ} (hm : m < 1024) {μ : ℕ → ℕ} (lt : ∀ i, μ i < 8)
    (h : balance m (∑ i ∈ Finset.range m, 2 ^ (10 * μ i)) q = true) : Balanced m q μ := by
  simp only [balance, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  have key : ∀ i < 4, Nat.beq (Nat.add (Nat.mod (Nat.shiftRight
      (∑ i ∈ Finset.range m, 2 ^ (10 * μ i)) (Nat.mul 10 i)) 1024) m)
      (Nat.add (Nat.mod (Nat.shiftRight (∑ i ∈ Finset.range m, 2 ^ (10 * μ i))
        (Nat.mul 10 (Nat.add i 4))) 1024) (dig (2 * m + 1) q i)) = true →
      count μ m i + m = count μ m (i + 4) + dig (2 * m + 1) q i := fun i hi h => by
    have h := Nat.eq_of_beq_eq_true h
    change (∑ i ∈ Finset.range m, 2 ^ (10 * μ i)) >>> (10 * i) % 1024 + m =
      (∑ i ∈ Finset.range m, 2 ^ (10 * μ i)) >>> (10 * (i + 4)) % 1024 + _ at h
    rwa [tally_eq hm lt (by omega), tally_eq hm lt (by omega)] at h
  intro i hi
  interval_cases i
  exacts [key 0 hi h0, key 1 hi h1, key 2 hi h2, key 3 hi h3]

theorem nx_moves {m ρ : ℕ} (hm : m < 1024) (m0 : 0 < m) : ∀ i < 8, ∀ v,
    ((nx m (moves m ρ) i v : ℕ) : ZMod m) =
      v + move (fun i : Fin 4 => ((dig m ρ i : ℕ) : ZMod m)) i := by
  intro i hi v
  have lt : ∀ j, dig m ρ j < m := fun j => Nat.mod_lt _ m0
  let a : ℕ → ℕ := fun i => if i < 4 then dig m ρ i else m - dig m ρ (i - 4)
  have e : moves m ρ = ∑ d ∈ Finset.range 8, a d * 1024 ^ d := by
    simp only [moves, a, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    ring
  have h : moves m ρ >>> (10 * i) % 1024 = a i := by
    rw [e, Nat.shiftRight_eq_div_pow, pow_mul]
    refine digits_sum (B := 1024) (fun d _ => ?_) i hi
    have := lt d
    simp only [a]
    split_ifs <;> omega
  change (((v + moves m ρ >>> (10 * i) % 1024) % m : ℕ) : ZMod m) = _
  rw [ZMod.natCast_mod, h, Nat.cast_add]
  congr 1
  simp only [a, move, Fin.ofNat]
  by_cases h4 : i < 4
  · rw [ite_eq_left h4, ite_eq_left h4, Nat.mod_eq_of_lt h4]
  · rw [ite_eq_right h4, ite_eq_right h4, Nat.cast_sub (lt _).le, ZMod.natCast_self, zero_sub,
      show i % 4 = i - 4 by omega]

theorem pattern_of_good {net : Bool} {m : ℕ} {B : List ℕ} {ρ h : ℕ} (hm : m < 1024) (m0 : 0 < m)
    (g : good net m B ρ h = true) : Pattern net m ρ := by
  simp only [good, force_eq] at g
  have dg : ∀ i, dig 8 h i < 8 := fun i => Nat.mod_lt _ (by decide)
  generalize digits m (moves m ρ) B h = X at g
  obtain ⟨W0, g⟩ := pass_run (dg 0) g
  obtain ⟨b0, M0, e0⟩ := run_eq (nx m (moves m ρ)) (2 ^ m - 1) m W0 0 0 0
  replace g := (e0 _).symm.trans g
  simp only [Bool.and_eq_true] at g
  obtain ⟨t0, f0, g⟩ := g
  obtain ⟨W1, g⟩ := pass_run (dg 1) g
  obtain ⟨b1, M1, e1⟩ := run_eq (nx m (moves m ρ)) (2 ^ m - 1) m W1 0 0 M0
  replace g := (e1 _).symm.trans g
  simp only [Bool.and_eq_true] at g
  obtain ⟨t1, f1, g⟩ := g
  obtain ⟨W2, g⟩ := pass_run (dg 2) g
  obtain ⟨b2, M2, e2⟩ := run_eq (nx m (moves m ρ)) (2 ^ m - 1) m W2 0 0 M1
  replace g := (e2 _).symm.trans g
  simp only [Bool.and_eq_true] at g
  obtain ⟨t2, f2, g⟩ := g
  obtain ⟨W3, g⟩ := pass_run (dg 3) g
  obtain ⟨b3, M3, e3⟩ := run_eq (nx m (moves m ρ)) (2 ^ m - 1) m W3 0 0 M2
  replace g := (e3 _).symm.trans g
  simp only [Bool.and_eq_true] at g
  obtain ⟨t3, f3, g⟩ := g
  have C : Chart (fun i : Fin 4 => ((dig m ρ i : ℕ) : ZMod m)) m (fun v : ℕ => (v : ZMod m))
      (nx m (moves m ρ)) :=
    have : NeZero m := ⟨m0.ne'⟩
    { card := Nat.card_zmod m
      zero := Nat.cast_zero
      surj := fun x => ⟨x.val, ZMod.val_lt x, ZMod.natCast_rightInverse x⟩
      lt := fun _ _ => Nat.mod_lt _ m0
      next := nx_moves hm m0 }
  have G : Good m (nx m (moves m ρ)) ![W0, W1, W2, W3] = true := by
    change run (nx m (moves m ρ)) (2 ^ m - 1) m W0 0 0 0 (fun M =>
      run (nx m (moves m ρ)) (2 ^ m - 1) m W1 0 0 M fun M =>
      run (nx m (moves m ρ)) (2 ^ m - 1) m W2 0 0 M fun M =>
      run (nx m (moves m ρ)) (2 ^ m - 1) m W3 0 0 M fun M => Nat.beq M (2 ^ (4 * m) - 1)) = true
    rw [e0, e1, e2, e3, t0, t1, t2, t3]
    exact g
  refine ⟨_, _, C.walks G, fun hn c => ?_⟩
  subst hn
  have lt : ∀ W i, digit W i < 8 := fun W i => Nat.mod_lt _ (by decide)
  simp only [Bool.not_true, Bool.false_or, zero_add] at f0 f1 f2 f3
  fin_cases c
  exacts [balanced_of_true hm (lt W0) f0, balanced_of_true hm (lt W1) f1,
    balanced_of_true hm (lt W2) f2, balanced_of_true hm (lt W3) f3]

theorem pattern_of_allGood {net : Bool} {m : ℕ} {B : List ℕ} {R w : ℕ} (hm : m < 1024)
    (m0 : 0 < m) : ∀ {H : List ℕ} {p : ℕ}, allGood net m B R w H p = true →
      ∀ i < H.length, Pattern net m (record R w (p + i))
  | h :: H, p, g, i, hi => by
    simp only [allGood, force_eq, Bool.and_eq_true] at g
    cases i with
    | zero => exact pattern_of_good hm m0 g.1
    | succ i =>
      rw [show p + (i + 1) = p + 1 + i by omega]
      exact pattern_of_allGood hm m0 g.2 i (by simpa using hi)

/-! ### A pattern on a larger note clock -/

theorem cast_total {n m q : ℕ} {μ : ℕ → ℕ} (lt : ∀ i, μ i < 8) (bal : Balanced m q μ)
    {w : Fin 4 → ℕ} (le : ∀ i, w i ≤ n) :
    ((total n m q (w 0) (w 1) (w 2) (w 3) : ℕ) : ZMod n) =
      place (fun i => (w i : ZMod n)) μ m := by
  have e : place (fun i => (w i : ZMod n)) μ m =
      ∑ d ∈ Finset.range 8, (count μ m d : ZMod n) * move (fun i => (w i : ZMod n)) d := by
    rw [place, ← Finset.sum_fiberwise_of_maps_to (g := μ) (t := Finset.range 8)
      fun i _ => Finset.mem_range.2 (lt i)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => move (fun i => (w i : ZMod n)) d), Finset.sum_const,
      nsmul_eq_mul, count]
    intro i hi
    rw [(Finset.mem_filter.1 hi).2]
  have b := fun i hi => congrArg (fun k : ℕ => (k : ZMod n)) (bal i hi)
  have b0 := b 0 (by decide)
  have b1 := b 1 (by decide)
  have b2 := b 2 (by decide)
  have b3 := b 3 (by decide)
  have o : ∀ i, ((n - w i : ℕ) : ZMod n) = -(w i : ZMod n) := fun i => by
    rw [Nat.cast_sub (le i), ZMod.natCast_self, zero_sub]
  have t : total n m q (w 0) (w 1) (w 2) (w 3) =
      (dig (2 * m + 1) q 0 * w 0 + m * (n - w 0) + (dig (2 * m + 1) q 1 * w 1 + m * (n - w 1))) +
      (dig (2 * m + 1) q 2 * w 2 + m * (n - w 2) + (dig (2 * m + 1) q 3 * w 3 + m * (n - w 3))) :=
    rfl
  have m4 : ∀ j : Fin 4, move (fun i => (w i : ZMod n)) j = w j := fun j => by
    fin_cases j <;> rfl
  have m8 : ∀ j : Fin 4, move (fun i => (w i : ZMod n)) (j + 4) = -(w j : ZMod n) := fun j => by
    fin_cases j <;> rfl
  rw [e, t]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have z0 := m4 0
  have z1 := m4 1
  have z2 := m4 2
  have z3 := m4 3
  have z4 := m8 0
  have z5 := m8 1
  have z6 := m8 2
  have z7 := m8 3
  norm_num at z0 z1 z2 z3 z4 z5 z6 z7 b0 b1 b2 b3
  rw [z0, z1, z2, z3, z4, z5, z6, z7]
  push_cast [o]
  linear_combination -(w 0 : ZMod n) * b0 - (w 1 : ZMod n) * b1 - (w 2 : ZMod n) * b2 -
    (w 3 : ZMod n) * b3

/-- **A pattern on `m` notes gives four walks on `n` notes**, for four steps that are, on `m` notes,
those of the pattern, if what the moves of each walk add up to has the greatest common divisor `m`
with `n`. -/
theorem walks_of_pattern {n m ρ : ℕ} [NeZero n] {net : Bool} (pat : Pattern net m ρ)
    {w : Fin 4 → ℕ} (le : ∀ i, w i ≤ n) (res : ∀ i, w i % m = dig m ρ i)
    (tot : n = m ∨ net = true ∧ ∀ c : Fin 4, Nat.gcd (total n m
      (ρ / m ^ 4 / (2 * m + 1) ^ (4 * (c : ℕ))) (w 0) (w 1) (w 2) (w 3)) n = m) :
    ∃ μ P, Walks (fun i => (w i : ZMod n)) n μ P := by
  obtain ⟨μ, Q, W, bal⟩ := pat
  have eu : (fun i : Fin 4 => ((dig m ρ i : ℕ) : ZMod m)) = fun i => ((w i : ℕ) : ZMod m) := by
    funext i; rw [← res, ZMod.natCast_mod]
  rw [eu] at W
  rcases tot with rfl | ⟨hn, tot⟩
  · exact ⟨μ, Q, W⟩
  have mn : m ∣ n := tot 0 ▸ Nat.gcd_dvd_right _ _
  have n0 := NeZero.ne n
  let φ : ZMod n →+ ZMod m := (ZMod.castHom mn (ZMod m)).toAddMonoidHom
  have hφ : ∀ k : ℕ, φ (k : ZMod n) = (k : ZMod m) := fun k => map_natCast (ZMod.castHom mn _) k
  have W' : Walks (fun r => φ (w r : ZMod n)) m μ Q := by simpa only [hφ] using W
  have pl := fun c => cast_total (n := n) (W.lt c) (bal hn c) le
  refine ⟨_, _, W'.lift (Nat.card_zmod n) (fun c => ?_) fun c x hx => ?_⟩
  · rw [← pl, ZMod.addOrderOf_coe _ n0, Nat.gcd_comm, tot]
    exact Nat.div_mul_cancel mn
  · rw [← pl]
    set t := total n m (ρ / m ^ 4 / (2 * m + 1) ^ (4 * (c : ℕ))) (w 0) (w 1) (w 2) (w 3)
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective x
    rw [hφ, ZMod.natCast_eq_zero_iff] at hx
    obtain ⟨j, rfl⟩ := hx
    have b := congrArg (fun k : ℤ => (k : ZMod n)) (Nat.gcd_eq_gcd_ab t n)
    rw [show t.gcd n = m from tot c] at b
    push_cast at b
    rw [ZMod.natCast_self, zero_mul, add_zero] at b
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨t.gcdA n * j, ?_⟩
    rw [zsmul_eq_mul]
    push_cast
    rw [b]
    ring

/-- Four walks for steps multiplied by a unit, or their opposites. -/
theorem ok_of_walks {n V : ℕ} [NeZero n] (small : 3 ≤ n) {T : Finset ℕ} (low : ClockSquares.Low n T)
    {s w : Fin 4 → ℕ} (inj : Function.Injective s) (hT : T = Finset.univ.image s)
    (hu : Nat.Coprime V n)
    (hw : ∀ i, (w i : ZMod n) = (V * s i : ℕ) ∨ (w i : ZMod n) = -((V * s i : ℕ) : ZMod n))
    {μ : Fin 4 → ℕ → ℕ} {P : Fin 4 → ℕ → ZMod n} (W : Walks (fun i => (w i : ZMod n)) n μ P) :
    ClockSquares.Ok n T := by
  refine ClockSquares.Ok.of_unit hu ?_
  have low' := ClockSquares.low_times hu low
  have injT := ClockSquares.injOn_times hu low
  let t : Fin 4 → ℕ := fun i => ClockSquares.low n (V * s i)
  have mem : ∀ i, s i ∈ T := fun i => hT ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have ht : ∀ i, 0 < t i ∧ 2 * t i < n := fun i => low' _ (Finset.mem_image_of_mem _ (mem i))
  have tinj : Function.Injective t := fun i j h => inj (injT (mem i) (mem j) h)
  have ut : ∀ i, (w i : ZMod n) = t i ∨ (w i : ZMod n) = -(t i : ZMod n) := fun i => by
    have h1 : ((t i : ℕ) : ZMod n) = _ ∨ _ := ClockSquares.low_cast (n := n) (V * s i)
    rcases h1 with h1 | h1 <;> rcases hw i with h2 | h2 <;> rw [h1, h2]
    exacts [Or.inl rfl, Or.inr rfl, Or.inr (neg_neg _).symm, Or.inl rfl]
  have im : Finset.univ.image t = ClockSquares.times n V T := by
    rw [ClockSquares.times, hT, Finset.image_image]; rfl
  have ne := fun i j => ClockSquares.cast_ne_neg (n := n) (ht i).1 (ht i).2 (ht j).2
  have eq := fun i j (h : (t i : ZMod n) = t j) => tinj (ClockSquares.cast_inj (ht i).2 (ht j).2 h)
  have := W.isHamiltonDecomposableInto (Nat.card_zmod n) small
    (fun i j h => by
      change (w i : ZMod n) = w j at h
      rcases ut i with a | a <;> rcases ut j with b | b <;> rw [a, b] at h
      · exact eq i j h
      · exact absurd h (ne i j)
      · exact absurd h.symm (ne j i)
      · exact eq i j (neg_injective h))
    (fun i j h => by
      have h := eq_neg_of_add_eq_zero_left h
      rcases ut i with a | a <;> rcases ut j with b | b <;> rw [a, b] at h
      · exact ne i j h
      · rw [neg_neg] at h
        obtain rfl := eq i j h
        exact ne i i (a.symm.trans b)
      · obtain rfl := eq i j (neg_injective h)
        exact ne i i (b.symm.trans a)
      · rw [neg_neg] at h
        exact ne j i h.symm)
  unfold ClockSquares.Ok
  convert this using 1
  ext x y
  have m : ∀ z : ZMod n, z ∈ ClockSquares.Full n (ClockSquares.times n V T) ↔
      (∃ i, (w i : ZMod n) = z) ∨ ∃ i, (w i : ZMod n) = -z := by
    intro z
    simp only [ClockSquares.mem_full, ← im, Finset.exists_mem_image, Finset.mem_univ, true_and]
    rw [← exists_or]
    refine exists_congr fun i => ?_
    rcases ut i with a | a <;> rw [a]
    · exact or_congr eq_comm ⟨fun h => by rw [h, neg_neg], fun h => by rw [h, neg_neg]⟩
    · rw [or_comm, neg_inj]
      exact or_congr eq_comm eq_comm
  simp only [SimpleGraph.circulantGraph, SimpleGraph.fromRel_adj, Finset.mem_coe, m, Set.mem_range,
    neg_sub]
  tauto

theorem exists_of_step {n m ρ V j s : ℕ} {f : ℕ → Bool} (n0 : 0 < n)
    (h : step n m ρ V j s f = true) : ∃ w ≤ n, w % m = dig m ρ j ∧
      ((w : ZMod n) = (V * s : ℕ) ∨ (w : ZMod n) = -((V * s : ℕ) : ZMod n)) ∧ f w = true := by
  simp only [step, force_eq, Bool.and_eq_true] at h
  have lt : V * s % n < n := Nat.mod_lt _ n0
  refine ⟨_, ?_, Nat.eq_of_beq_eq_true h.1, ?_, h.2⟩
  · change turn n m _ (V * s % n) ≤ n
    unfold turn
    cases Nat.beq (Nat.mod (V * s % n) m) (dig m ρ j)
    exacts [Nat.sub_le _ _, lt.le]
  · change ((turn n m _ (V * s % n) : ℕ) : ZMod n) = _ ∨ ((turn n m _ (V * s % n) : ℕ) : ZMod n) = _
    unfold turn
    cases Nat.beq (Nat.mod (V * s % n) m) (dig m ρ j)
    · right
      change ((n - V * s % n : ℕ) : ZMod n) = _
      rw [Nat.cast_sub lt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
    · left
      exact ZMod.natCast_mod _ _

theorem ok_of_fits {n m V ρ : ℕ} [NeZero n] {net : Bool} (small : 3 ≤ n) (pat : Pattern net m ρ)
    {T : Finset ℕ} (low : ClockSquares.Low n T) (hu : Nat.Coprime V n) {s : Fin 4 → ℕ}
    (inj : Function.Injective s) (hT : T = Finset.univ.image s)
    (h : fits net n m V (s 0) (s 1) (s 2) (s 3) ρ = true) : ClockSquares.Ok n T := by
  have n0 := NeZero.pos n
  obtain ⟨w0, l0, r0, c0, h⟩ := exists_of_step n0 h
  obtain ⟨w1, l1, r1, c1, h⟩ := exists_of_step n0 h
  obtain ⟨w2, l2, r2, c2, h⟩ := exists_of_step n0 h
  obtain ⟨w3, l3, r3, c3, h⟩ := exists_of_step n0 h
  have tot : n = m ∨ net = true ∧ ∀ c : Fin 4, Nat.gcd (total n m
      (ρ / m ^ 4 / (2 * m + 1) ^ (4 * (c : ℕ))) w0 w1 w2 w3) n = m := by
    by_cases e : n = m
    · exact Or.inl e
    · rw [Bool.eq_false_iff.2 fun h => e (Nat.eq_of_beq_eq_true h)] at h
      simp only [Bool.cond_false, Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨hn, ⟨⟨g0, g1⟩, g2⟩, g3⟩ := h
      refine Or.inr ⟨hn, fun c => ?_⟩
      fin_cases c
      exacts [g0, g1, g2, g3]
  obtain ⟨μ, P, W⟩ := walks_of_pattern (w := ![w0, w1, w2, w3]) pat
    (by intro i; fin_cases i <;> assumption) (by intro i; fin_cases i <;> assumption) tot
  exact ok_of_walks small low inj hT hu (by intro i; fin_cases i <;> assumption) W

theorem exists_of_someFits {net : Bool} {n m R w V s0 s1 s2 s3 : ℕ} : ∀ {k p : ℕ},
    someFits net n m R w V s0 s1 s2 s3 k p = true →
      ∃ i, p ≤ i ∧ i < p + k ∧ fits net n m V s0 s1 s2 s3 (record R w i) = true
  | k + 1, p, h => by
    change (force _ _ || someFits net n m R w V s0 s1 s2 s3 k (p + 1)) = true at h
    rw [force_eq, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨p, le_rfl, by omega, h⟩
    · obtain ⟨i, h1, h2, h3⟩ := exists_of_someFits h
      exact ⟨i, by omega, by omega, h3⟩

/-! ### The choices of steps -/

/-- The kernel has checked the patterns of the lists from the number `p` on, before `q`. -/
def Lists.Part (L : Lists) (p q : ℕ) : Prop :=
  ∀ i, p ≤ i → i < q → Pattern L.net L.m (record L.R L.w i)

theorem Lists.part {L : Lists} {B : List ℕ} {p q : ℕ} {H : List ℕ} (h : L.check B p q H = true) :
    L.Part p q := fun i hp hq => by
  simp only [Lists.check, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  have h2 : p + H.length = q := h2
  have := pattern_of_allGood h1 h0 h3 (i - p) (by omega)
  rwa [show p + (i - p) = i by omega] at this

theorem Lists.Part.trans {L : Lists} {p q r : ℕ} (h : L.Part p q) (h' : L.Part q r) :
    L.Part p r := fun i hp hr =>
  (Nat.lt_or_ge i q).elim (h i hp) fun hq => h' i hq hr

theorem pick_mem (o i x y z d : ℕ) : pick o i x y z d ∈ ({x, y, z, d} : Finset ℕ) := by
  rw [pick, force_eq]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  cases Nat.beq _ 0 <;> cases Nat.beq _ 1 <;> cases Nat.beq _ 2 <;> simp

theorem ok_of_serves {L : Lists} (sound : L.Part 0 L.len) {n x y z d : ℕ} (small : 3 ≤ n)
    (low : ClockSquares.Low n {x, y, z, d}) (h : serves L n x y z d = true) :
    ClockSquares.Ok n {x, y, z, d} := by
  have : NeZero n := ⟨by omega⟩
  simp only [serves, force_eq, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  generalize Nat.shiftRight (record L.E L.w' _) 40 = e at h
  generalize Nat.mod (Nat.shiftRight e 21) 256 = o at h
  obtain ⟨⟨⟨hu, hd⟩, hp⟩, h⟩ := h
  obtain ⟨i, -, h2, h3⟩ := exists_of_someFits h
  let s : Fin 4 → ℕ := fun i => pick o i x y z d
  have inj : Function.Injective s := by
    simp only [distinct, Bool.not_eq_true', Bool.or_eq_false_iff] at hd
    have ne : ∀ {a b : ℕ}, Nat.beq a b = false → a ≠ b := fun h e =>
      Bool.eq_false_iff.1 h (by rw [Nat.beq_eq]; exact e)
    obtain ⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩ := hd
    have h01 : s 0 ≠ s 1 := ne h01
    have h02 : s 0 ≠ s 2 := ne h02
    have h03 : s 0 ≠ s 3 := ne h03
    have h12 : s 1 ≠ s 2 := ne h12
    have h13 : s 1 ≠ s 3 := ne h13
    have h23 : s 2 ≠ s 3 := ne h23
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
  refine ok_of_fits small (sound i (Nat.zero_le i) (lt_of_lt_of_le h2 hp)) low hu inj ?_ h3
  refine (Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun i _ => pick_mem _ _ _ _ _ _)
    ?_).symm
  rw [Finset.card_image_of_injective _ inj]
  exact Finset.card_le_four

theorem of_each {n a : ℕ} {f : ℕ → Bool} (h : each n a f = true) {x : ℕ} (hx : Nat.gcd x n = a)
    (lt : 2 * x < n) : f x = true := by
  have key : ∀ N, (Nat.rec true (fun k ih => (force (Nat.mul a k) fun x =>
      !Nat.beq (Nat.gcd x n) a || Nat.ble n (Nat.mul 2 x) || f x) && ih) N : Bool) = true → ∀ k < N,
      (!Nat.beq (Nat.gcd (a * k) n) a || Nat.ble n (2 * (a * k)) || f (a * k)) = true := by
    intro N
    induction N with
    | zero => intro _ k hk; omega
    | succ N ih =>
      intro h k hk
      rw [Bool.and_eq_true, force_eq] at h
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      exacts [ih h.2 k hk, h.1]
  obtain ⟨k, rfl⟩ : a ∣ x := hx ▸ Nat.gcd_dvd_left _ _
  have a0 : 0 < a := Nat.pos_of_ne_zero fun h => by
    rw [h, zero_mul, Nat.gcd_zero_left] at hx; omega
  have h := key _ h k (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (Nat.mul_pos two_pos a0)).2 (by
    change k * (2 * a) ≤ n
    nlinarith)))
  simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq] at h
  rcases h with (h | h) | h
  · exact absurd (Bool.eq_false_iff.1 h) (by rw [not_not, Nat.beq_eq]; exact hx)
  · omega
  · exact h

/-- The steps with `a`, `b`, `c` and `d` in common with `n`, the last one being `d`: all graphs
split into four Hamilton cycles. -/
def Covered (n a b c d : ℕ) : Prop := ∀ x y z, Nat.gcd x n = a → Nat.gcd y n = b →
  Nat.gcd z n = c → ({x, y, z, d} : Finset ℕ).card = 4 → ClockSquares.Low n {x, y, z, d} →
    ClockSquares.Ok n {x, y, z, d}

theorem covered_of_covers {L : Lists} (sound : L.Part 0 L.len) {n a b c d : ℕ}
    (h : covers L n a b c d = true) : Covered n a b c d := by
  obtain ⟨ac, h⟩ := (Bool.and_eq_true _ _).mp h
  have ac : a = c → a = b := fun e => by
    subst e
    simpa only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_refl, Bool.true_eq_false, false_or,
      Nat.beq_eq] using ac
  -- the steps with the same number, in order
  have key : ∀ x y z, Nat.gcd x n = a → Nat.gcd y n = b → Nat.gcd z n = c → (a = b → x < y) →
      (b = c → y < z) → ({x, y, z, d} : Finset ℕ).card = 4 → ClockSquares.Low n {x, y, z, d} →
      ClockSquares.Ok n {x, y, z, d} := by
    intro x y z hx hy hz xy yz four low
    have lx := low x (by simp)
    have ly := low y (by simp)
    have lz := low z (by simp)
    have h := of_each (of_each (of_each h hx lx.2) hy ly.2 |> (Bool.or_eq_true _ _).mp |>
      (Or.resolve_left · fun h => ?_)) hz lz.2
    · simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
      have few : ∀ i j k : ℕ, ({x, y, z, d} : Finset ℕ) ≠ {i, j, k} := fun i j k h => by
        have := Finset.card_le_three (a := i) (b := j) (c := k)
        rw [← h] at this
        omega
      rcases h with (((h | rfl) | rfl) | rfl) | h
      · have := yz h.1; omega
      · exact absurd (by ext; simp) (few y z x)
      · exact absurd (by ext; simp) (few x z y)
      · exact absurd (by ext; simp) (few x y z)
      · exact ok_of_serves sound (by omega) low h
    · simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
      have := xy h.1; omega
  intro x y z hx hy hz four low
  have ne : x ≠ y ∧ y ≠ z ∧ x ≠ z := by
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · have := Finset.card_le_three (a := x) (b := z) (c := d)
      rw [Finset.insert_eq_of_mem (by simp)] at four; omega
    · have := Finset.card_le_three (a := x) (b := y) (c := d)
      rw [Finset.insert_eq_of_mem (a := y) (by simp)] at four; omega
    · have := Finset.card_le_three (a := y) (b := x) (c := d)
      rw [Finset.insert_eq_of_mem (by simp)] at four; omega
  have use : ∀ x' y' z', ({x', y', z', d} : Finset ℕ) = {x, y, z, d} → Nat.gcd x' n = a →
      Nat.gcd y' n = b → Nat.gcd z' n = c → (a = b → x' < y') → (b = c → y' < z') →
      ClockSquares.Ok n {x, y, z, d} := fun x' y' z' e h1 h2 h3 h4 h5 => by
    rw [← e] at four low ⊢
    exact key x' y' z' h1 h2 h3 h4 h5 four low
  have p1 : ({y, x, z, d} : Finset ℕ) = {x, y, z, d} := by ext; simp; tauto
  have p2 : ({x, z, y, d} : Finset ℕ) = {x, y, z, d} := by ext; simp; tauto
  have p3 : ({y, z, x, d} : Finset ℕ) = {x, y, z, d} := by ext; simp; tauto
  have p4 : ({z, x, y, d} : Finset ℕ) = {x, y, z, d} := by ext; simp; tauto
  have p5 : ({z, y, x, d} : Finset ℕ) = {x, y, z, d} := by ext; simp; tauto
  by_cases ab : a = b <;> by_cases bc : b = c
  · subst ab bc
    rcases (by omega : (x < y ∧ y < z) ∨ (y < x ∧ x < z) ∨ (x < z ∧ z < y) ∨ (y < z ∧ z < x) ∨
      (z < x ∧ x < y) ∨ (z < y ∧ y < x)) with h | h | h | h | h | h
    · exact use x y z rfl hx hy hz (fun _ => h.1) fun _ => h.2
    · exact use y x z p1 hy hx hz (fun _ => h.1) fun _ => h.2
    · exact use x z y p2 hx hz hy (fun _ => h.1) fun _ => h.2
    · exact use y z x p3 hy hz hx (fun _ => h.1) fun _ => h.2
    · exact use z x y p4 hz hx hy (fun _ => h.1) fun _ => h.2
    · exact use z y x p5 hz hy hx (fun _ => h.1) fun _ => h.2
  · subst ab
    rcases lt_or_gt_of_ne ne.1 with h | h
    · exact use x y z rfl hx hy hz (fun _ => h) (absurd · bc)
    · exact use y x z p1 hy hx hz (fun _ => h) (absurd · bc)
  · subst bc
    rcases lt_or_gt_of_ne ne.2.1 with h | h
    · exact use x y z rfl hx hy hz (absurd · ab) fun _ => h
    · exact use x z y p2 hx hz hy (absurd · ab) fun _ => h
  · exact use x y z rfl hx hy hz (absurd · ab) (absurd · bc)

/-- `Covered`, for a choice written as a number in base 1 441. -/
def CoveredCode (q : ℕ) : Prop :=
  Covered (dig 1441 q 4) (dig 1441 q 0) (dig 1441 q 1) (dig 1441 q 2) (dig 1441 q 3)

/-- **What the kernel has checked holds**: all patterns, then the choices in `Q`. -/
theorem Lists.Part.covered {L : Lists} (sound : L.Part 0 L.len) {Q : List ℕ}
    (h : allCovered L Q = true) : ∀ q ∈ Q, CoveredCode q := by
  induction Q with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons q Q ih =>
    obtain ⟨h, h2⟩ := (Bool.and_eq_true _ _).mp h
    exact List.forall_mem_cons.2 ⟨covered_of_covers sound h, ih h2⟩

theorem covered_append {Q R : List ℕ} (h : ∀ q ∈ Q, CoveredCode q) (h' : ∀ q ∈ R, CoveredCode q) :
    ∀ q ∈ Q ++ R, CoveredCode q := List.forall_mem_append.2 ⟨h, h'⟩

end ClockPatterns
