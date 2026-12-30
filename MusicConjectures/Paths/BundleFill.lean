module

public import MusicConjectures.Paths.BundleLabels
public import Mathlib.Tactic.FinCases

/-!
# A bundle of a step of order 4, joined column by column

`s` has order 4: a bundle is four strands side by side, closed with a shift `c` after `d` classes.
Squares in given columns are to make it one tour, when some heights are not free.

Up to a given column the four strands have eight ends, four at the start and four at this column,
which are joined two by two. Only 21 such pairings occur, and a square in the next column changes
one into another one, or closes a tour too early (`stepTable`). A set of pairings is a number, whose
binary digits tell the pairings in it.

* `families`: a list of sets of pairings for each case (the number of columns, whether one column
  has three free heights, the number of columns with free heights `a` and `a + 2` only). Whatever
  two free heights the next column has, some set in the list of the next case can be reached
  (`families_step`), and in the end one of the pairings makes one tour (`families_last`). Both are
  checked by the kernel.
* **`exists_fill`**: the heights exist if three columns at least have a square, one has three free
  heights, at most one column has the free heights `a` and `a + 2` only, or two if `c` is even, and
  the number of columns is odd if `c` is even.

This is our own.
-/

@[expose] public section

namespace LiftedTours

open Strands

namespace FourStrands

/-! ### The tables -/

/-- The pairings: eight numbers for each, the ends 0 to 3 at the start and 4 to 7 at the column. -/
def pairTable : List ℕ := [
  4, 5, 6, 7, 0, 1, 2, 3, 1, 0, 6, 7, 5, 4, 2, 3, 4, 2, 1, 7, 0, 6, 5, 3, 4, 5, 3, 2, 0, 1, 7, 6,
  3, 5, 6, 0, 7, 1, 2, 4, 1, 0, 4, 7, 2, 6, 5, 3, 1, 0, 3, 2, 5, 4, 7, 6, 1, 0, 6, 5, 7, 3, 2, 4,
  6, 2, 1, 7, 5, 4, 0, 3, 4, 2, 1, 5, 0, 3, 7, 6, 3, 2, 1, 0, 7, 6, 5, 4, 4, 7, 3, 2, 0, 6, 5, 1,
  6, 5, 3, 2, 7, 1, 0, 4, 3, 7, 6, 0, 5, 4, 2, 1, 3, 5, 4, 0, 2, 1, 7, 6, 1, 0, 4, 5, 2, 3, 7, 6,
  1, 0, 3, 2, 7, 6, 5, 4, 3, 2, 1, 0, 5, 4, 7, 6, 6, 2, 1, 5, 7, 3, 0, 4, 6, 7, 3, 2, 5, 4, 0, 1,
  3, 7, 4, 0, 2, 6, 5, 1]

/-- A square at the height `h` turns the pairing `i` into the one at the place `4 i + h`; 21 if it
closes a tour. -/
def stepTable : List ℕ := [
  1, 2, 3, 4, 21, 5, 6, 7, 8, 21, 9, 10, 6, 11, 21, 12, 13, 10, 14, 21, 1, 21, 15, 16, 21, 16, 21,
  16, 1, 16, 15, 21, 21, 2, 17, 18, 17, 2, 21, 18, 17, 21, 17, 21, 19, 21, 3, 16, 19, 16, 3, 21,
  21, 20, 17, 4, 17, 20, 21, 4, 6, 5, 21, 7, 6, 21, 6, 21, 21, 10, 21, 10, 8, 10, 9, 21, 21, 11, 6,
  12, 13, 21, 14, 10]

/-- The sets of pairings, by cases. They are found by adding columns one by one, from the pairing 0
alone, with each choice of free heights, and keeping only the smallest sets of each case, until
nothing new comes. -/
def families : List (List ℕ) := [
  [1],
  [],
  [],
  [],
  [],
  [],
  [6, 12, 18, 24],
  [10, 20],
  [],
  [14, 22, 26, 28],
  [],
  [],
  [288, 608, 1408, 1728, 2368, 2560, 5440, 5632, 8320, 9248, 11328, 12352, 16576, 17504, 19456,
    20480],
  [832, 1184, 2144, 4288, 7168, 9472, 17920, 24640],
  [64, 1024, 6304, 25344],
  [864, 1440, 1760, 1984, 2400, 2656, 2880, 5568, 5824, 5952, 7488, 7680, 9376, 9504, 9600, 11360,
    11584, 12480, 13632, 15424, 17632, 18016, 18112, 19552, 19968, 20672, 22016, 23552, 24768,
    25696, 27712, 28736],
  [832, 1184, 2144, 4288, 7168, 9472, 17920, 24640],
  [],
  [6, 12, 18, 24, 98308, 98320, 163844, 163856, 327682, 327688, 360448, 393218, 393224, 425984,
    589828, 589840, 655364, 655376, 851968, 917504, 1114114, 1114120, 1146880, 1179650, 1179656,
    1212416, 1638400, 1703936],
  [98312, 163842, 196610, 196612, 196616, 196624, 229376, 327684, 393232, 458752, 589826, 655368,
    720896, 1114128, 1179652, 1245184],
  [65536, 131072, 557066, 1310740],
  [98316, 98328, 163846, 163858, 196614, 196620, 196626, 196632, 229380, 229392, 327686, 327692,
    360452, 360456, 393234, 393240, 425986, 426000, 458754, 458760, 491520, 589830, 589842, 655372,
    655384, 720900, 720912, 851970, 851972, 917512, 917520, 983040, 1114130, 1114136, 1146888,
    1146896, 1179654, 1179660, 1212418, 1212420, 1245186, 1245192, 1277952, 1638402, 1638416,
    1703940, 1703944, 1769472],
  [98312, 163842, 196610, 196612, 196616, 196624, 229376, 327684, 393232, 458752, 589826, 655368,
    720896, 1114128, 1179652, 1245184],
  [65536, 131072, 557066, 1310740],
  [288, 448, 608, 704, 1408, 1568, 1664, 2368, 2560, 3328, 4416, 4672, 5376, 5632, 8288, 8320,
    9248, 10304, 11264, 12352, 13312, 16480, 16576, 17440, 17536, 18496, 19456, 20480],
  [832, 1120, 1184, 1216, 1344, 1600, 2144, 3136, 4288, 5184, 7168, 9280, 9472, 17472, 17920,
    24640],
  [64, 1024, 6304, 25344],
  [864, 960, 1376, 1440, 1472, 1632, 1696, 1728, 2400, 2656, 2880, 3392, 3648, 4544, 4800, 4928,
    5440, 5696, 7424, 7680, 9312, 9376, 9408, 9504, 9600, 10336, 11328, 11520, 12480, 13376, 13568,
    15360, 17504, 17568, 17600, 17952, 18048, 18528, 19520, 19968, 20672, 21568, 22016, 23552,
    24672, 24768, 26688, 28736],
  [832, 1120, 1184, 1216, 1344, 1600, 2144, 3136, 4288, 5184, 7168, 9280, 9472, 17472, 17920,
    24640],
  [64, 1024, 6304, 25344]]

/-- An end: at the start or at the column, and its height. -/
abbrev End := Bool × ZMod 4

/-- The end that the pairing `i` joins with `e`. -/
def pr (i : ℕ) (e : End) : End :=
  let n := pairTable.getD (8 * i + (if e.1 then 4 else 0) + e.2.val) 0
  (decide (4 ≤ n), (n : ZMod 4))

def tr (i : ℕ) (h : ZMod 4) : ℕ := stepTable.getD (4 * i + h.val) 21

/-- The pairings reached from the set `S` by a square at one of the heights `A`. -/
def reach (S : ℕ) (A : List (ZMod 4)) : ℕ :=
  (List.range 21).foldl (fun a i => if S.testBit i then A.foldl (fun a h => a ||| 1 <<< tr i h) a
    else a) 0

def fam (m : ℕ) (t : Bool) (o : ℕ) : List ℕ :=
  families.getD (6 * m + (if t then 3 else 0) + o) []

/-- The number of columns: 0 to 4, then by parity. -/
def next (m : ℕ) : ℕ := if m < 4 then m + 1 else 3

/-- Some set of the list is part of `R`, but for the digit 21. -/
def Meets (l : List ℕ) (R : ℕ) : Prop := ∃ S ∈ l, S &&& R = S ∧ S < 2 ^ 21

instance (l : List ℕ) (R : ℕ) : Decidable (Meets l R) :=
  inferInstanceAs (Decidable (∃ S ∈ l, S &&& R = S ∧ S < 2 ^ 21))

theorem families_step : ∀ m < 5, ∀ t : Bool, ∀ o < 3, ∀ S ∈ fam m t o,
    (∀ a, Meets (fam (next m) t o) (reach S [a, a + 1])) ∧
    (o < 2 → ∀ a, Meets (fam (next m) t (o + 1)) (reach S [a, a + 2])) ∧
    ∀ a, Meets (fam (next m) true o) (reach S [a, a + 1, a + 2]) := by
  decide +kernel

/-- From an end along the pairing, then across the seam. -/
def round (c : ZMod 4) (i : ℕ) (e : End) : End :=
  let e' := pr i e
  if e'.1 then (false, e'.2 + c) else (true, e'.2 - c)

/-- The pairing `i` makes one tour with the shift `c`. -/
def Closes (c : ZMod 4) (i : ℕ) : Prop := ∀ e : End, ∃ n < 4,
  e = (round c i)^[n] (false, 0) ∨ e = pr i ((round c i)^[n] (false, 0))

instance (c : ZMod 4) (i : ℕ) : Decidable (Closes c i) :=
  inferInstanceAs (Decidable (∀ _ : End, ∃ n < 4, _))

/-- One of the pairings of `S` makes one tour. -/
def Last (c : ZMod 4) (S : ℕ) : Prop := ∃ i < 21, S.testBit i ∧ Closes c i

instance (c : ZMod 4) (S : ℕ) : Decidable (Last c S) :=
  inferInstanceAs (Decidable (∃ i < 21, S.testBit i ∧ Closes c i))

theorem families_last : (∀ o < 3, ∀ S ∈ fam 3 true o, ∀ c : ZMod 4, c = 0 ∨ c = 2 → Last c S) ∧
    ∀ m ∈ [3, 4], ∀ o < 2, ∀ S ∈ fam m true o, ∀ c : ZMod 4, c = 1 ∨ c = 3 → Last c S := by
  decide +kernel

/-- What a square at the height `h` does to a pairing. -/
def Turns (i : ℕ) (h : ZMod 4) : Prop :=
    (pr (tr i h) (true, h) = (true, h + 1) ∧ pr (tr i h) (true, h + 1) = (true, h)) ∧
    (∀ e ∈ [pr i (true, h), pr i (true, h + 1)], e ≠ (true, h) ∧ e ≠ (true, h + 1)) ∧
    ∀ e, e ≠ (true, h) → e ≠ (true, h + 1) → pr (tr i h) e =
      if pr i e = (true, h) then pr i (true, h + 1)
      else if pr i e = (true, h + 1) then pr i (true, h) else pr i e

instance (i : ℕ) (h : ZMod 4) : Decidable (Turns i h) := by unfold Turns; infer_instance

theorem step_spec : ∀ i < 21, ∀ h : ZMod 4, tr i h < 21 → Turns i h := by
  decide +kernel

theorem pr_zero : ∀ (b : Bool) (y : ZMod 4), pr 0 (b, y) = (!b, y) := by decide +kernel

theorem of_testBit_reach {S : ℕ} {A : List (ZMod 4)} {j : ℕ} (h : (reach S A).testBit j) :
    ∃ i < 21, ∃ a ∈ A, S.testBit i ∧ tr i a = j := by
  have in1 : ∀ (i : ℕ) (A : List (ZMod 4)) (z : ℕ),
      (A.foldl (fun a h => a ||| 1 <<< tr i h) z).testBit j →
        z.testBit j ∨ ∃ a ∈ A, tr i a = j := by
    intro i A
    induction A with
    | nil => intro z h; exact Or.inl h
    | cons a A ih =>
      intro z h
      rcases ih _ h with h | ⟨b, hb, e⟩
      · rw [Nat.testBit_or, Bool.or_eq_true] at h
        refine h.imp id fun h => ⟨a, by simp, ?_⟩
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h
        simpa using h
      · exact Or.inr ⟨b, by simp [hb], e⟩
  have in2 : ∀ (l : List ℕ) (z : ℕ), (l.foldl (fun a i => if S.testBit i then
      A.foldl (fun a h => a ||| 1 <<< tr i h) a else a) z).testBit j →
      z.testBit j ∨ ∃ i ∈ l, ∃ a ∈ A, S.testBit i ∧ tr i a = j := by
    intro l
    induction l with
    | nil => intro z h; exact Or.inl h
    | cons i l ih =>
      intro z h
      rcases ih _ h with h | ⟨i', hi', a, ha, h1⟩
      · by_cases hS : S.testBit i
        · simp only [hS, ite_true] at h
          exact (in1 i A z h).imp id fun ⟨a, ha, e⟩ => ⟨i, by simp, a, ha, hS, e⟩
        · simp only [hS] at h
          exact Or.inl h
      · exact Or.inr ⟨i', by simp [hi'], a, ha, h1⟩
  rcases in2 _ _ h with h | ⟨i, hi, a, ha, h1⟩
  · simp at h
  · exact ⟨i, List.mem_range.1 hi, a, ha, h1⟩

/-! ### Along the columns -/

/-- `W j y` is the value at the place `j`, height `y`. There is a square in the column `j`, at the
height `hs j`, if `sq j`. -/
def Follows (sq : ℕ → Prop) (hs : ℕ → ZMod 4) (n : ℕ) (W : ℕ → ZMod 4 → Bool) : Prop :=
  ∀ j < n, (sq j → W j (hs j) = W j (hs j + 1) ∧ W (j + 1) (hs j) = W (j + 1) (hs j + 1)) ∧
    ∀ y, (sq j → y ≠ hs j ∧ y ≠ hs j + 1) → W (j + 1) y = W j y

/-- The value at an end. -/
def val (W : ℕ → ZMod 4 → Bool) (n : ℕ) (e : End) : Bool := if e.1 then W n e.2 else W 0 e.2

/-- With heights that are free, the first `n` columns join the ends as the pairing `i` does. -/
def Gives (sq : ℕ → Prop) (ok : ℕ → ZMod 4 → Prop) (n i : ℕ) : Prop :=
  ∃ hs : ℕ → ZMod 4, (∀ j < n, sq j → ok j (hs j)) ∧ ∀ W, Follows sq hs n W →
    (∀ e, val W n (pr i e) = val W n e) ∧ ∀ j ≤ n, ∀ y, ∃ e, W j y = val W n e

variable {sq : ℕ → Prop} {ok : ℕ → ZMod 4 → Prop} {n i : ℕ}

theorem Follows.mono {hs : ℕ → ZMod 4} {W : ℕ → ZMod 4 → Bool} (h : Follows sq hs (n + 1) W) :
    Follows sq hs n W := fun j hj => h j (by omega)

theorem gives_zero : Gives sq ok 0 0 := by
  refine ⟨0, fun j hj => by omega, fun W _ => ⟨?_, fun j hj y => ?_⟩⟩
  · rintro ⟨_ | _, y⟩ <;> rw [pr_zero] <;> simp [val]
  · obtain rfl : j = 0 := by omega
    exact ⟨(false, y), rfl⟩

/-- A column without a square. -/
theorem Gives.skip (h : Gives sq ok n i) (hn : ¬ sq n) : Gives sq ok (n + 1) i := by
  obtain ⟨hs, h1, h2⟩ := h
  refine ⟨hs, fun j hj hq => ?_, fun W hW => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    exacts [h1 j h hq, absurd hq hn]
  · obtain ⟨h3, h4⟩ := h2 W hW.mono
    have e1 : ∀ y, W (n + 1) y = W n y := fun y => (hW n (by omega)).2 y fun h => absurd h hn
    have e2 : ∀ e, val W (n + 1) e = val W n e := fun e => by simp only [val, e1]
    simp only [e2]
    refine ⟨h3, fun j hj y => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hj) with h | rfl
    · exact h4 j (by omega) y
    · rw [e1]; exact h4 n le_rfl y

/-- A column with a square. -/
theorem Gives.square (h : Gives sq ok n i) (hn : sq n) (hi : i < 21) {a : ZMod 4} (ha : ok n a)
    (ht : tr i a < 21) : Gives sq ok (n + 1) (tr i a) := by
  obtain ⟨hs, h1, h2⟩ := h
  obtain ⟨⟨s1, s2⟩, s3, s4⟩ := step_spec i hi a ht
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at s3
  refine ⟨Function.update hs n a, fun j hj hq => ?_, fun W hW => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · rw [Function.update_of_ne h.ne]; exact h1 j h hq
    · rwa [Function.update_self]
  · have h0 : Follows sq hs n W := fun j hj => by
      have := hW j (by omega)
      rwa [Function.update_of_ne hj.ne] at this
    obtain ⟨h3, h4⟩ := h2 W h0
    obtain ⟨h5, h6⟩ := hW n (by omega)
    rw [Function.update_self] at h5 h6
    obtain ⟨h7, h8⟩ := h5 hn
    -- the ends that are not touched
    have e1 : ∀ e, e ≠ (true, a) → e ≠ (true, a + 1) → val W (n + 1) e = val W n e := by
      rintro ⟨_ | _, y⟩ n1 n2
      · rfl
      · exact h6 y fun _ => ⟨fun h => n1 (by rw [h]), fun h => n2 (by rw [h])⟩
    have o1 : val W n (true, a) = val W n (true, a + 1) := h7
    have v1 : val W (n + 1) (true, a) = val W (n + 1) (true, a + 1) := h8
    constructor
    · intro e
      by_cases n1 : e = (true, a)
      · rw [n1, s1, v1]
      by_cases n2 : e = (true, a + 1)
      · rw [n2, s2, v1]
      rw [s4 e n1 n2, e1 e n1 n2, ← h3 e]
      split_ifs with c1 c2
      · rw [e1 _ s3.2.1 s3.2.2, h3, c1, o1]
      · rw [e1 _ s3.1.1 s3.1.2, h3, c2, o1]
      · exact e1 _ c1 c2
    · intro j hj y
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hj) with h | rfl
      · obtain ⟨e, he⟩ := h4 j (by omega) y
        rw [he]
        by_cases n1 : e = (true, a)
        · exact ⟨_, by rw [n1, ← h3, e1 _ s3.1.1 s3.1.2]⟩
        by_cases n2 : e = (true, a + 1)
        · exact ⟨_, by rw [n2, ← h3, e1 _ s3.2.1 s3.2.2]⟩
        · exact ⟨e, (e1 e n1 n2).symm⟩
      · exact ⟨(true, y), rfl⟩

/-- All pairings of some set of the list `l` are possible. -/
def Some (sq : ℕ → Prop) (ok : ℕ → ZMod 4 → Prop) (n : ℕ) (l : List ℕ) : Prop :=
  ∃ S ∈ l, ∀ i, S.testBit i → i < 21 ∧ Gives sq ok n i

theorem Some.square {S : ℕ} {l : List ℕ} {A : List (ZMod 4)}
    (h : ∀ i, S.testBit i → i < 21 ∧ Gives sq ok n i) (hn : sq n) (hA : ∀ a ∈ A, ok n a)
    (hl : Meets l (reach S A)) : Some sq ok (n + 1) l := by
  obtain ⟨S', h1, h2, h3⟩ := hl
  refine ⟨S', h1, fun i hi => ?_⟩
  have h4 : i < 21 := by
    by_contra h4
    rw [Nat.testBit_lt_two_pow (h3.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))] at hi
    exact absurd hi (by simp)
  have h5 : (reach S A).testBit i := by
    rw [← h2, Nat.testBit_and, Bool.and_eq_true] at hi
    exact hi.2
  obtain ⟨g, hg, a, ha, h6, rfl⟩ := of_testBit_reach h5
  exact ⟨h4, (h g h6).2.square hn hg (hA a ha) h4⟩

/-- The number of columns up to 4, then by parity. -/
def cap : ℕ → ℕ
  | 0 => 0
  | n + 1 => next (cap n)

theorem cap_spec (n : ℕ) : cap n < 5 ∧ (3 ≤ n → 3 ≤ cap n ∧ (Odd n → cap n = 3)) ∧
    (n < 5 → cap n = n) ∧ (3 ≤ n → Even n → cap n = 4) := by
  induction n with
  | zero => simp [cap]
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    simp only [cap, next]
    by_cases h : n < 4
    · rw [h3 (by omega)]
      rw [ite_eq_left h]
      refine ⟨by omega, fun h5 => ⟨by omega, fun h6 => ?_⟩, fun _ => rfl, fun h5 h6 => ?_⟩
      · rw [Nat.odd_iff] at h6; omega
      · rw [Nat.even_iff] at h6; omega
    · have h5 := h2 (by omega)
      refine ⟨by split_ifs <;> omega, fun _ => ⟨by split_ifs <;> omega, fun h6 => ?_⟩, by omega,
        fun _ h6 => ?_⟩
      · rw [h4 (by omega) (by rw [Nat.even_iff]; rw [Nat.odd_iff] at h6; omega)]; simp
      · rw [h5.2 (by rw [Nat.odd_iff]; rw [Nat.even_iff] at h6; omega)]; simp

open Classical in
/-- **The heights, column by column.** `bad` columns have the free heights `a` and `a + 2`, columns
with `free` three free heights, the others two heights that follow each other. -/
theorem exists_some {bad free : ℕ → Prop}
    (h1 : ∀ j, sq j → free j → ∃ a, ∀ b ∈ [a, a + 1, a + 2], ok j b)
    (h2 : ∀ j, sq j → bad j → ∃ a, ∀ b ∈ [a, a + 2], ok j b)
    (h3 : ∀ j, sq j → ¬ free j → ¬ bad j → ∃ a, ∀ b ∈ [a, a + 1], ok j b) (n : ℕ)
    (few : ((Finset.range n).filter fun j => sq j ∧ bad j).card < 3) :
    Some sq ok n (fam (cap ((Finset.range n).filter sq).card)
      (decide (∃ j < n, sq j ∧ free j ∧ ¬ bad j))
      ((Finset.range n).filter fun j => sq j ∧ bad j).card) := by
  induction n with
  | zero =>
    refine ⟨1, by simp [cap]; decide, fun i hi => ?_⟩
    have : i = 0 := by simpa [Nat.testBit_one_eq_true_iff_self_eq_zero] using hi
    rw [this]
    exact ⟨by omega, gives_zero⟩
  | succ n ih =>
    have ex : (∃ j < n + 1, sq j ∧ free j ∧ ¬ bad j) ↔
        (∃ j < n, sq j ∧ free j ∧ ¬ bad j) ∨ sq n ∧ free n ∧ ¬ bad n := by
      constructor
      · rintro ⟨j, hj, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | rfl
        exacts [Or.inl ⟨j, h', h⟩, Or.inr h]
      · rintro (⟨j, hj, h⟩ | h)
        exacts [⟨j, by omega, h⟩, ⟨n, by omega, h⟩]
    have c1 : ∀ (R : ℕ → Prop) [DecidablePred R], ((Finset.range (n + 1)).filter R).card =
        ((Finset.range n).filter R).card + if R n then 1 else 0 := fun R _ => by
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    rw [c1] at few ⊢
    rw [c1]
    simp only [ex]
    set t := ∃ j < n, sq j ∧ free j ∧ ¬ bad j
    set o := ((Finset.range n).filter fun j => sq j ∧ bad j).card
    obtain ⟨S, hS, hi⟩ := ih (by omega)
    obtain ⟨f1, f2, f3⟩ := families_step _ (cap_spec _).1 _ o (by omega) S hS
    by_cases hn : sq n
    · simp only [hn, true_and, ite_true, cap]
      by_cases b : bad n
      · obtain ⟨a, ha⟩ := h2 n hn b
        simp only [b, ite_true, not_true, and_false, or_false] at few ⊢
        exact Some.square hi hn ha (f2 (by simp only [hn, and_self, ite_true] at few; omega) a)
      · by_cases f : free n
        · obtain ⟨a, ha⟩ := h1 n hn f
          simp only [b, f, ite_false, not_false_eq_true, and_self, or_true, decide_true, add_zero]
          exact Some.square hi hn ha (f3 a)
        · obtain ⟨a, ha⟩ := h3 n hn f b
          simp only [b, f, ite_false, false_and, or_false, add_zero]
          exact Some.square hi hn ha (f1 a)
    · simp only [hn, false_and, ite_false, or_false, add_zero]
      exact ⟨S, hS, fun i h => ⟨(hi i h).1, (hi i h).2.skip hn⟩⟩

end FourStrands

/-! ### The bundle -/

open FourStrands

variable {A : Type*} [AddCommGroup A] {s : A} {d : ℕ} {p : ℤ → A} {c : ℤ}

/-- In one tour no square starts where another one ends. -/
theorem One.apart [DecidableEq A] {ν : Equiv.Perm A} {B : Finset A} (h : One ν (sw s B))
    (comm : ∀ x, ν (x + s) = ν x + s) (free : Free s B)
    (away : ∀ x, cls s (ν x) ≠ cls s x) {a b : A} (ha : a ∈ B) (hb : b ∈ B) : a ≠ ν b := by
  rintro rfl
  have fb : b + s ∉ B := free b hb
  have fa : ν b + s ∉ B := free _ ha
  let P : A × Bool → Bool := fun e => decide (e ∈ [(ν b, false), (ν b + s, false), (b, true),
    (b + s, true)])
  have inv : ∀ (f : A × Bool → A × Bool), (∀ e, f (f e) = e) →
      (∀ e ∈ [(ν b, false), (ν b + s, false), (b, true), (b + s, true)],
        f e ∈ [(ν b, false), (ν b + s, false), (b, true), (b + s, true)]) → ∀ e, P (f e) = P e :=
    fun f h1 h2 e => decide_eq_decide.2 ⟨fun h => h1 e ▸ h2 _ h, h2 e⟩
  have s0 : s ≠ 0 := fun h => fb (by rwa [h, add_zero])
  have hP : Inv ν (sw s B) P := by
    constructor
    · refine inv _ (tie_tie ν) fun e he => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [tie, ← comm]
    · refine inv _ (joining_sw free s0).inv fun e he => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [sw, ha, hb, fa, fb]
  have h1 := h P hP (ν b, false) (ν b, true)
  have h2 : P (ν b, true) = false := by
    refine decide_eq_false fun h => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, reduceCtorEq, and_false,
      false_or, and_true] at h
    rcases h with h | h
    · exact away b (congrArg (cls s) h)
    · exact away b ((congrArg (cls s) h).trans (cls_add_self b))
  rw [h2] at h1
  simp [P] at h1

/-- The place `y` steps above `p j`. -/
def place (s : A) (p : ℤ → A) (j : ℕ) (y : ZMod 4) : A := pt s p j y.val

section place

variable (T : Tour s 4 d p c)
include T

theorem pt_eq_place (j : ℕ) (z : ℤ) : pt s p j z = place s p j (z : ZMod 4) := by
  refine T.pt_eq.2 ?_
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (z - ((z : ZMod 4).val : ℤ)) 4).1 (by simp)

theorem place_add (j : ℕ) (y : ZMod 4) : place s p j (y + 1) = place s p j y + s := by
  rw [place, place, pt_add, pt_eq_place T, pt_eq_place T]; congr 1; simp

theorem place_add_two (j : ℕ) (y : ZMod 4) : place s p j (y + 2) = place s p j y + (2 : ℤ) • s := by
  rw [show y + 2 = y + 1 + 1 by ring, place_add T, place_add T, two_smul, add_assoc]

theorem place_inj {j : ℕ} {y y' : ZMod 4} (h : place s p j y = place s p j y') : y = y' := by
  have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 (by exact_mod_cast T.pt_eq.1 h)
  push_cast at h1
  simp only [ZMod.natCast_val, ZMod.cast_id', id_eq] at h1
  exact sub_eq_zero.1 h1

omit T in
theorem cls_place (j : ℕ) (y : ZMod 4) : cls s (place s p j y) = cls s (p j) :=
  (cls_eq.2 ⟨_, rfl⟩).symm

theorem exists_place_of_cls {j : ℕ} {a : A} (h : cls s a = cls s (p j)) :
    ∃ y, a = place s p j y := by
  obtain ⟨z, rfl⟩ := cls_eq.1 h.symm
  exact ⟨z, pt_eq_place T j z⟩

theorem exists_place_four (hd : 0 < d) (a : A) : ∃ j < d, ∃ y, a = place s p j y := by
  obtain ⟨i, y, rfl⟩ := T.surj a
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have h0 := Int.emod_nonneg i hd'
  have h1 := Int.emod_lt_of_pos i (by exact_mod_cast hd : (0 : ℤ) < d)
  refine ⟨(i % d).toNat, by omega, (y + i / d * c : ℤ), ?_⟩
  rw [← pt_eq_place T, Int.toNat_of_nonneg h0, ← T.pt_shift]
  congr 1
  have := Int.emod_add_ediv_mul i d; linarith

theorem index_inj {j j' : ℕ} (hj : j < d) (hj' : j' < d) (h : cls s (p j) = cls s (p j')) :
    j = j' := by
  obtain ⟨z, hz⟩ := cls_eq.1 h
  have h1 := T.inj (i := j') (y := 0) (i' := j) (y' := z) (by simp [pt, hz])
  have h2 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; omega)
  omega

/-- A set of classes and the set of their numbers have as many elements. -/
theorem card_index (hd : 0 < d) (K : Finset (A ⧸ AddSubgroup.zmultiples s))
    [DecidablePred fun j : ℕ => cls s (p j) ∈ K] :
    ((Finset.range d).filter fun j : ℕ => cls s (p j) ∈ K).card = K.card := by
  refine Finset.card_bij (fun j _ => cls s (p j)) (fun j hj => (Finset.mem_filter.1 hj).2)
    (fun j hj j' hj' h => index_inj T (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)
      (Finset.mem_range.1 (Finset.mem_filter.1 hj').1) h) fun q hq => ?_
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨j, hj, y, rfl⟩ := exists_place_four T hd a
  have := cls_place (s := s) (p := p) j y
  exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, this ▸ hq⟩, this.symm⟩

end place

/-- **The heights of the last bundle.** `s` has order 4 and the shift of the bundle is `c`. One
place at most is taken in each class. The columns `K` are three at least, and their number is odd if
`c` is even. One column at most, two if `c` is even, is blocked at two heights that differ by 2, and
one is blocked at one height at most. Then squares at free heights, one in each column, make one
tour. -/
theorem exists_fill [Finite A] [DecidableEq A] (T : Tour s 4 d p c) (hd : 0 < d) {ν : Equiv.Perm A}
    (hν : Along s p ν) (away : ∀ x, cls s (ν x) ≠ cls s x) {Z : Finset A}
    {K : Finset (A ⧸ AddSubgroup.zmultiples s)}
    (Zi : ∀ a ∈ Z, ∀ b ∈ Z, cls s a = cls s b → a = b) (h3 : 3 ≤ K.card)
    (par : Even c → Odd K.card) (few : (opp s ν Z K).card ≤ if Even c then 2 else 1)
    (ex : ∃ q ∈ K, ∀ a, cls s a = q → ¬ ((∃ b ∈ Z, cls s b = cls s a) ∧
      ∃ b ∈ Z, cls s b = cls s (ν a))) :
    ∃ x : A ⧸ AddSubgroup.zmultiples s → A, (∀ q, cls s (x q) = q) ∧
      (∀ q ∈ K, x q ∉ Z ∧ ν (x q) ∉ Z) ∧ (∀ q ∈ K, ∀ q' ∈ K, x q ≠ ν (x q')) ∧
      One ν (sw s (K.image x)) := by
  classical
  have s0 : s ≠ 0 := T.step_ne (by omega)
  have nx : ∀ (j : ℕ) y, ν (place s p j y) = place s p (j + 1) y := fun j y => by
    rw [place, hν]; rfl
  let sq : ℕ → Prop := fun j => cls s (p j) ∈ K
  let ok : ℕ → ZMod 4 → Prop := fun j y => place s p j y ∉ Z ∧ place s p (j + 1) y ∉ Z
  let bad : ℕ → Prop := fun j => cls s (p j) ∈ opp s ν Z K
  let hit : ℕ → Prop := fun j => ∃ y, place s p j y ∈ Z
  let free : ℕ → Prop := fun j => ¬ (hit j ∧ hit (j + 1))
  have uni : ∀ {j y y'}, place s p j y ∈ Z → place s p j y' ∈ Z → y = y' := fun h h' =>
    place_inj T (Zi _ h _ h' (by rw [cls_place, cls_place]))
  have nb : ∀ j, bad j → ∃ u, place s p j u ∈ Z ∧ place s p (j + 1) (u + 2) ∈ Z := fun j h => by
    obtain ⟨-, a, ha, h1, h2⟩ := mem_opp.1 h
    obtain ⟨u, rfl⟩ := exists_place_of_cls T h1
    refine ⟨u, ha, ?_⟩
    rwa [place_add_two T, ← nx]
  have H := exists_some (sq := sq) (ok := ok) (bad := bad) (free := free) (fun j _ hf => ?_)
    (fun j _ hb => ?_) (fun j hj hf hb => ?_) d ?_
  rotate_left
  · -- three free heights
    have go : ∀ u : ZMod 4, ∀ b ∈ [u + 1, u + 1 + 1, u + 1 + 2], b ≠ u := by decide
    by_cases h : hit j
    · have h' : ¬ hit (j + 1) := fun h' => hf ⟨h, h'⟩
      obtain ⟨u, hu⟩ := h
      exact ⟨u + 1, fun b hb => ⟨fun h => go u b hb (uni h hu), fun h => h' ⟨b, h⟩⟩⟩
    · by_cases h' : hit (j + 1)
      · obtain ⟨u, hu⟩ := h'
        exact ⟨u + 1, fun b hb => ⟨fun h' => h ⟨b, h'⟩, fun h => go u b hb (uni h hu)⟩⟩
      · exact ⟨0, fun b _ => ⟨fun h1 => h ⟨b, h1⟩, fun h1 => h' ⟨b, h1⟩⟩⟩
  · have go : ∀ u : ZMod 4, ∀ b ∈ [u + 1, u + 1 + 2], b ≠ u ∧ b ≠ u + 2 := by decide
    obtain ⟨u, h1, h2⟩ := nb j hb
    exact ⟨u + 1, fun b hb => ⟨fun h => (go u b hb).1 (uni h h1),
      fun h => (go u b hb).2 (uni h h2)⟩⟩
  · have go : ∀ u v : ZMod 4, v ≠ u + 2 → ∃ a, ∀ b ∈ [a, a + 1], b ≠ u ∧ b ≠ v := by decide
    obtain ⟨⟨u, hu⟩, v, hv⟩ := not_not.1 hf
    obtain ⟨a, ha⟩ := go u v fun h => hb (mem_opp.2 ⟨hj, _, hu, cls_place _ _, by
      rw [nx, ← place_add_two T, ← h]; exact hv⟩)
    exact ⟨a, fun b hb => ⟨fun h => (ha b hb).1 (uni h hu), fun h => (ha b hb).2 (uni h hv)⟩⟩
  · -- the numbers of columns
    have e : ∀ j, sq j ∧ bad j ↔ cls s (p j) ∈ opp s ν Z K := fun j =>
      ⟨And.right, fun h => ⟨(mem_opp.1 h).1, h⟩⟩
    simp only [e]
    rw [card_index T hd]
    split_ifs at few <;> omega
  have e : ∀ j, sq j ∧ bad j ↔ cls s (p j) ∈ opp s ν Z K := fun j =>
    ⟨And.right, fun h => ⟨(mem_opp.1 h).1, h⟩⟩
  have t : ∃ j < d, sq j ∧ free j ∧ ¬ bad j := by
    obtain ⟨q, hq, h⟩ := ex
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨j, hj, y, rfl⟩ := exists_place_four T hd a
    have hf : free j := fun ⟨⟨u, hu⟩, v, hv⟩ =>
      h _ rfl ⟨⟨_, hu, by rw [cls_place, cls_place]⟩, _, hv,
      by rw [nx, cls_place, cls_place]⟩
    refine ⟨j, hj, ?_, hf, fun hb => ?_⟩
    · have := cls_place (s := s) (p := p) j y
      change cls s (p j) ∈ K
      rw [← this]; exact hq
    · obtain ⟨u, h1, h2⟩ := nb j hb
      exact hf ⟨⟨u, h1⟩, _, h2⟩
  simp only [e] at H
  rw [card_index T hd, card_index T hd] at H
  simp only [t, decide_true] at H
  obtain ⟨S, hS, hi⟩ := H
  -- one of the pairings makes one tour
  obtain ⟨i, i21, iS, close⟩ : Last (c : ZMod 4) S := by
    obtain ⟨c1, c2, -⟩ := cap_spec K.card
    by_cases hc : Even c
    · rw [ite_eq_left hc] at few
      rw [(c2 h3).2 (par hc)] at hS
      refine families_last.1 _ (by omega) S hS _ ?_
      obtain ⟨r, rfl⟩ := hc
      push_cast
      generalize (r : ZMod 4) = r
      revert r; decide
    · rw [ite_eq_right hc] at few
      refine families_last.2 _ ?_ _ (by omega) S hS _ ?_
      · have := (c2 h3).1
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      · obtain ⟨r, rfl⟩ := Int.not_even_iff_odd.1 hc
        push_cast
        generalize (r : ZMod 4) = r
        revert r; decide
  obtain ⟨hs, free', G⟩ := (hi i iS).2
  have num : ∀ q, ∃ j < d, cls s (p j) = q := fun q => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨j, hj, y, rfl⟩ := exists_place_four T hd a
    exact ⟨j, hj, (cls_place j y).symm⟩
  choose J Jd hJ using num
  let x : A ⧸ AddSubgroup.zmultiples s → A := fun q => place s p (J q) (hs (J q))
  have hx : ∀ q, cls s (x q) = q := fun q => (cls_place _ _).trans (hJ q)
  have Jp : ∀ j < d, J (cls s (p j)) = j := fun j hj => index_inj T (Jd _) hj (hJ _)
  -- where the squares are
  have mem : ∀ j < d, ∀ y, place s p j y ∈ K.image x ↔ sq j ∧ y = hs j := by
    intro j hj y
    rw [Finset.mem_image]
    constructor
    · rintro ⟨q, hq, h⟩
      have h1 : q = cls s (p j) := by rw [← hx q, h, cls_place]
      subst h1
      refine ⟨hq, ?_⟩
      simp only [x, Jp j hj] at h
      exact (place_inj T h).symm
    · rintro ⟨h, rfl⟩
      exact ⟨_, h, by simp only [x, Jp j hj]⟩
  have fr : Free s (K.image x) := free_image s0 hx
  have one : One ν (sw s (K.image x)) := by
    intro P hP
    let W : ℕ → ZMod 4 → Bool := fun j y => P (place s p j y, false)
    have up : ∀ j y, W (j + 1) y = P (place s p j y, true) := fun j y => by
      have := hP.1 (place s p j y, true)
      simp only [tie, reduceIte, nx] at this
      exact this
    have fits : Follows sq hs d W := by
      intro j hj
      constructor
      · intro hq
        have h1 := (mem j hj _).2 ⟨hq, rfl⟩
        have h2 := hP.2 (place s p j (hs j), false)
        have h3 := hP.2 (place s p j (hs j), true)
        simp only [sw, h1, ite_true, ← place_add T] at h2 h3
        rw [up, up]
        exact ⟨h2.symm, h3.symm⟩
      · intro y hy
        have h1 : place s p j y ∉ K.image x := fun h => (hy ((mem j hj y).1 h).1).1
          ((mem j hj y).1 h).2
        have h2 : place s p j y - s ∉ K.image x := fun h => by
          have e : place s p j y - s = place s p j (y - 1) := by
            rw [sub_eq_iff_eq_add, ← place_add T, sub_add_cancel]
          rw [e, mem j hj] at h
          exact (hy h.1).2 (by rw [← h.2, sub_add_cancel])
        have := hP.2 (place s p j y, false)
        rw [whole_of h1 h2 false] at this
        rw [up]; exact this
    obtain ⟨g1, g2⟩ := G W fits
    have seam : ∀ y, W d y = W 0 (y + c) := fun y => by
      have : place s p d y = place s p 0 (y + c) := by
        have h1 := T.pt_shift 1 0 (y.val : ℤ)
        rw [zero_add, one_mul, one_mul] at h1
        rw [place, h1, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, pt_eq_place T]
        congr 1; push_cast; simp
      simp only [W, this]
    have g3 : ∀ e, val W d (FourStrands.round c i e) = val W d e := fun e => by
      rw [← g1 e]
      simp only [FourStrands.round]
      rcases pr i e with ⟨_ | _, y⟩
      · simp [val, seam]
      · simp [val, seam]
    have g4 : ∀ n, val W d ((FourStrands.round c i)^[n] (false, 0)) = val W d (false, 0) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', g3, ih]
    have g5 : ∀ e, val W d e = val W d (false, 0) := fun e => by
      obtain ⟨n, -, h | h⟩ := close e
      · rw [h, g4]
      · rw [h, g1, g4]
    have g6 : ∀ e, P e = val W d (false, 0) := by
      rintro ⟨a, β⟩
      obtain ⟨j, hj, y, rfl⟩ := exists_place_four T hd a
      cases β
      · obtain ⟨e, he⟩ := g2 j hj.le y
        exact he.trans (g5 e)
      · obtain ⟨e, he⟩ := g2 (j + 1) hj y
        rw [← up, he, g5]
    exact fun e e' => (g6 e).trans (g6 e').symm
  refine ⟨x, hx, fun q hq => ?_, fun q hq q' hq' => ?_, one⟩
  · have := free' (J q) (Jd q) (by simp only [sq, hJ]; exact hq)
    exact ⟨this.1, by rw [show ν (x q) = _ from nx _ _]; exact this.2⟩
  · exact One.apart one (hν.comm T) fr away (Finset.mem_image_of_mem _ hq)
      (Finset.mem_image_of_mem _ hq')

end LiftedTours
