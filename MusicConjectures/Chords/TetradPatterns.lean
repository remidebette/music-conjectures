module

public import MusicConjectures.Chords.TetradThirdPair

/-!
# The patterns of a four-note chord

Which sums of three notes of a chord are equal? This file proves that on every number of degrees the
answer is one of 63 (`exists_pattern`), unless the intervals of the chord are all multiples of one
of at most 27 steps of the note clock: each of the 63 is the answer for a model, four integers read
on a small note clock, from `0 1 2 3` on 13 degrees to `0 1 4 12` on 32 degrees.

An equality between sums of three notes is a linear relation between the three intervals of the
chord, and there are 73 of them up to sign (`halfRelations`). `search` decides
them one after the other. It keeps the relations that hold, as the rows of a triangular matrix
(`Lat`), the relations that do not, and the models that agree with both. A branch stops when a
relation that should not hold is a combination of those that do, or when three independent relations
hold. `search_sound` proves that the search forgets no chord, and the kernel runs it.

It is a step towards the theorem of H. Koike and I. Kovács ("Isomorphic tetravalent cyclic Haar
graphs", Ars Math. Contemp. 7 (2014), 215–235, arXiv:1212.3208, Theorem 1.1, p. 2), by another
proof.
-/

@[expose] public section

open Finset

namespace OrbitCover

/-! ### Equalities between sums of three notes -/

/-- The 24 orders of four notes. -/
def orders : List (Fin 4 → Fin 4) :=
  [![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3], ![0, 2, 3, 1], ![0, 3, 1, 2], ![0, 3, 2, 1],
   ![1, 0, 2, 3], ![1, 0, 3, 2], ![1, 2, 0, 3], ![1, 2, 3, 0], ![1, 3, 0, 2], ![1, 3, 2, 0],
   ![2, 0, 1, 3], ![2, 0, 3, 1], ![2, 1, 0, 3], ![2, 1, 3, 0], ![2, 3, 0, 1], ![2, 3, 1, 0],
   ![3, 0, 1, 2], ![3, 0, 2, 1], ![3, 1, 0, 2], ![3, 1, 2, 0], ![3, 2, 0, 1], ![3, 2, 1, 0]]

theorem orders_bijective : ∀ τ ∈ orders, Function.Bijective τ := by
  decide +kernel

/-- A triple of integers: the coefficients of the first three notes in a relation between
intervals, the fourth note being the origin. -/
abbrev Vec := ℤ × ℤ × ℤ

/-- The product of a relation with three integers. -/
def dot (u v : Vec) : ℤ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- The three intervals of an integer chord, in the order `τ`, from its last note. -/
def gaps (W : Fin 4 → ℕ) (τ : Fin 4 → Fin 4) : Vec :=
  ((W (τ 0) : ℤ) - W (τ 3), (W (τ 1) : ℤ) - W (τ 3), (W (τ 2) : ℤ) - W (τ 3))

/-- The relation given by an equality between two sums of three notes. -/
def relation (i j k i' j' k' : Fin 4) : Vec :=
  let c : Fin 4 → ℤ := fun t =>
    (if i = t then 1 else 0) + (if j = t then 1 else 0) + (if k = t then 1 else 0) -
      (if i' = t then 1 else 0) - (if j' = t then 1 else 0) - (if k' = t then 1 else 0)
  (c 0, c 1, c 2)

/-- Half of the non-zero relations: each is one of these or the opposite of one. -/
def halfRelations : List Vec :=
  (((List.range 4).flatMap fun x => (List.range 7).flatMap fun y => (List.range 7).map fun z =>
    (((x : ℤ), (y : ℤ) - 3, (z : ℤ) - 3) : Vec)).filter fun v =>
      |v.1| + |v.2.1| + |v.2.2| + |v.1 + v.2.1 + v.2.2| ≤ 6 ∧
        (0 < v.1 ∨ v.1 = 0 ∧ (0 < v.2.1 ∨ v.2.1 = 0 ∧ 0 < v.2.2)))

/-- The differences of two notes. -/
def differences : List Vec :=
  [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, -1, 0), (1, 0, -1), (0, 1, -1)]

theorem relation_mem : ∀ i j k i' j' k' : Fin 4, relation i j k i' j' k' = (0, 0, 0) ∨
    relation i j k i' j' k' ∈ halfRelations ∨ -relation i j k i' j' k' ∈ halfRelations := by
  decide +kernel

section Eval

variable {n : ℕ}

/-- A relation evaluated on three intervals of the note clock. -/
def eval (a : Fin 4 → ZMod n) (x : Vec) : ZMod n := x.1 * a 0 + x.2.1 * a 1 + x.2.2 * a 2

theorem eval_neg (a : Fin 4 → ZMod n) (x : Vec) : eval a (-x) = -eval a x := by
  simp only [eval, Prod.fst_neg, Prod.snd_neg]; push_cast; ring

theorem dot_neg (l x : Vec) : dot l (-x) = -dot l x := by
  simp only [dot, Prod.fst_neg, Prod.snd_neg]; ring

/-- A relation, read on numbers attached to the four notes, the last one being zero. -/
theorem relation_sum {R : Type*} [CommRing R] (f : Fin 4 → R) (h3 : f 3 = 0)
    (i j k i' j' k' : Fin 4) :
    ((relation i j k i' j' k').1 : R) * f 0 + ((relation i j k i' j' k').2.1 : R) * f 1 +
      ((relation i j k i' j' k').2.2 : R) * f 2 = f i + f j + f k - f i' - f j' - f k' := by
  have one : ∀ i : Fin 4, (if i = 0 then (1 : R) else 0) * f 0 +
      (if i = 1 then (1 : R) else 0) * f 1 + (if i = 2 then (1 : R) else 0) * f 2 = f i := by
    intro i
    fin_cases i <;> simp [h3]
  simp only [relation]
  push_cast
  linear_combination one i + one j + one k - one i' - one j' - one k'

end Eval

/-! ### Relations kept in a triangular matrix -/

/-- Three relations `(a, b, c)`, `(0, d, e)` and `(0, 0, f)`. -/
structure Lat where
  (a b c d e f : ℤ)

/-- `v - q u` -/
def subMul (v u : Vec) (q : ℤ) : Vec := (v.1 - q * u.1, v.2.1 - q * u.2.1, v.2.2 - q * u.2.2)

/-- What is left of a relation after subtracting multiples of the rows. -/
def Lat.reduce (H : Lat) (x : Vec) : Vec :=
  let y := subMul x (H.a, H.b, H.c) (x.1 / H.a)
  let z := subMul y (0, H.d, H.e) (y.2.1 / H.d)
  subMul z (0, 0, H.f) (z.2.2 / H.f)

/-- The relation is a combination of the rows. -/
def Lat.mem (H : Lat) (x : Vec) : Bool := H.reduce x == (0, 0, 0)

/-- Euclid's algorithm on two relations, for the coordinate `p`. -/
def euclid (p : Vec → ℤ) : ℕ → Vec → Vec → Vec × Vec
  | 0, u, v => (u, v)
  | k + 1, u, v => if p v = 0 then (u, v) else euclid p k v (subMul u v (p u / p v))

/-- Add a relation to the matrix. The two tests always succeed: Euclid's algorithm is over. -/
def Lat.insert (H : Lat) (x : Vec) : Lat :=
  let r := euclid (·.1) 12 (H.a, H.b, H.c) x
  let s := euclid (·.2.1) 12 (0, H.d, H.e) (if r.2.1 = 0 then r.2 else (0, 0, 0))
  let t := euclid (·.2.2) 12 (0, 0, H.f) (if s.2.2.1 = 0 then s.2 else (0, 0, 0))
  ⟨r.1.1, r.1.2.1, r.1.2.2, s.1.2.1, s.1.2.2, t.1.2.2⟩

/-- Three independent relations: the intervals are killed by the number `a d f`. -/
def Lat.small (H : Lat) : Bool :=
  let m := (H.a * H.d * H.f).natAbs
  decide (m ≠ 0) && decide (m ≤ 27)

/-! ### The models -/

/-- The 63 models: a number of degrees and four integers. -/
def patterns : List (ℕ × (Fin 4 → ℕ)) :=
  [(13, ![0, 1, 2, 3]), (13, ![0, 1, 2, 4]), (13, ![0, 1, 3, 4]), (14, ![0, 1, 2, 7]),
   (14, ![0, 1, 2, 8]), (14, ![0, 1, 3, 12]), (14, ![0, 1, 4, 11]), (14, ![0, 1, 7, 8]),
   (15, ![0, 1, 4, 5]), (15, ![0, 1, 5, 6]), (15, ![0, 1, 5, 10]), (16, ![0, 1, 2, 5]),
   (16, ![0, 1, 3, 5]), (16, ![0, 1, 4, 5]), (16, ![0, 1, 4, 8]), (16, ![0, 1, 4, 9]),
   (17, ![0, 1, 2, 7]), (18, ![0, 1, 2, 7]), (18, ![0, 1, 3, 10]), (18, ![0, 1, 3, 11]),
   (19, ![0, 1, 2, 6]), (19, ![0, 1, 2, 8]), (19, ![0, 1, 3, 12]), (20, ![0, 1, 3, 10]),
   (20, ![0, 1, 3, 13]), (20, ![0, 1, 3, 16]), (20, ![0, 1, 4, 8]), (20, ![0, 1, 4, 9]),
   (20, ![0, 1, 4, 11]), (20, ![0, 1, 6, 12]), (21, ![0, 1, 2, 7]), (21, ![0, 1, 4, 14]),
   (22, ![0, 1, 3, 7]), (22, ![0, 1, 3, 10]), (22, ![0, 1, 4, 14]), (23, ![0, 1, 3, 18]),
   (24, ![0, 1, 3, 10]), (24, ![0, 1, 3, 17]), (24, ![0, 1, 4, 8]), (24, ![0, 1, 4, 9]),
   (24, ![0, 1, 4, 12]), (24, ![0, 1, 4, 13]), (24, ![0, 1, 4, 15]), (24, ![0, 1, 5, 18]),
   (24, ![0, 1, 6, 8]), (24, ![0, 1, 8, 13]), (25, ![0, 1, 3, 8]), (25, ![0, 1, 3, 10]),
   (25, ![0, 1, 3, 18]), (26, ![0, 1, 3, 11]), (26, ![0, 1, 3, 17]), (26, ![0, 1, 3, 18]),
   (27, ![0, 1, 4, 10]), (28, ![0, 1, 3, 9]), (28, ![0, 1, 3, 12]), (28, ![0, 1, 4, 12]),
   (30, ![0, 1, 3, 10]), (30, ![0, 1, 3, 13]), (30, ![0, 1, 4, 11]), (30, ![0, 1, 4, 20]),
   (30, ![0, 1, 5, 12]), (30, ![0, 1, 5, 19]), (32, ![0, 1, 4, 12])]
/-- The models in all orders: the number of degrees and the three intervals from the last note. -/
def allPatterns : List (ℤ × Vec) :=
  patterns.flatMap fun m => orders.map fun τ => ((m.1 : ℤ), gaps m.2 τ)

/-- The relation holds in the model. -/
def agrees (m : ℤ × Vec) (x : Vec) : Bool := dot m.2 x % m.1 == 0

/-! ### The search -/

/-- The relations that hold make two notes equal: two intervals of order two, or two of order three
that are neither equal nor opposite. -/
def torsion (H : Lat) (F : List Vec) : Bool :=
  differences.any fun d => differences.any fun e =>
    let m : Vec := subMul d e 1
    let p : Vec := subMul d e (-1)
    let m' : Vec := subMul e d 1
    (F.contains m || F.contains m') &&
      (H.mem (subMul d d (-1)) && H.mem (subMul e e (-1)) ||
        F.contains p && H.mem (subMul d d (-2)) && H.mem (subMul e e (-2)))

/-- Decide the relations of a list one after the other. `H` holds the relations that are true, `F`
those that are false, and `C` the models that agree. -/
def search : List Vec → Lat → List Vec → List (ℤ × Vec) → Bool
  | [], H, F, C => H.small || !C.isEmpty || torsion H F
  | x :: xs, H, F, C =>
    H.small ||
      if H.mem x then search xs H F (C.filter (agrees · x))
      else search xs H (x :: F) (C.filter fun m => !agrees m x) &&
        (F.any (H.insert x).mem || search xs (H.insert x) F (C.filter (agrees · x)))

/-- The sum of the squares of the four coefficients of a relation. -/
def weight (x : Vec) : ℤ :=
  x.1 * x.1 + x.2.1 * x.2.1 + x.2.2 * x.2.2 + (x.1 + x.2.1 + x.2.2) * (x.1 + x.2.1 + x.2.2)

/-- The relations that are not differences of two notes have seven forms, up to the order of the
notes: the square of their length, and one of them. -/
def forms : List (ℤ × Vec) :=
  [(8, 0, 0, 2), (6, 0, 1, -2), (4, 1, -1, -1), (18, 0, 0, 3), (14, 0, 1, -3), (12, 1, -3, 1),
    (10, 1, -2, -1)]

/-- The relations of one form. -/
def ofWeight (w : ℤ) : List Vec := halfRelations.filter fun x => weight x == w

/-- The search, when `f` is the first form with a true relation, and `l` are the forms before. -/
def searchForm (l : List (ℤ × Vec)) (f : ℤ × Vec) (r : List (ℤ × Vec)) : Bool :=
  let F := ofWeight 2 ++ l.flatMap fun g => ofWeight g.1
  search ((f :: r).flatMap fun g => ofWeight g.1) (Lat.insert ⟨0, 0, 0, 0, 0, 0⟩ f.2) F
    (allPatterns.filter fun m => agrees m f.2 && F.all fun x => !agrees m x)

/-- The search for each first form. -/
def searchAll : List (ℤ × Vec) → List (ℤ × Vec) → Bool
  | _, [] => true
  | l, f :: r => searchForm l f r && searchAll (l ++ [f]) r

set_option maxRecDepth 100000 in
theorem searchAll_forms : searchAll [] forms = true := by decide +kernel

/-! ### The search forgets no chord -/

section Sound

variable {n : ℕ}

theorem eval_subMul (a : Fin 4 → ZMod n) (v u : Vec) (q : ℤ) :
    eval a (subMul v u q) = eval a v - q * eval a u := by
  simp only [eval, subMul]; push_cast; ring

/-- The three rows hold for the intervals `a`. -/
def Lat.Holds (H : Lat) (a : Fin 4 → ZMod n) : Prop :=
  eval a (H.a, H.b, H.c) = 0 ∧ eval a (0, H.d, H.e) = 0 ∧ eval a (0, 0, H.f) = 0

theorem Lat.Holds.of_mem {H : Lat} {a : Fin 4 → ZMod n} (h : H.Holds a) {x : Vec}
    (hx : H.mem x = true) : eval a x = 0 := by
  have h0 : eval a (H.reduce x) = 0 := by
    rw [Lat.mem, beq_iff_eq] at hx
    rw [hx]; simp [eval]
  simp only [Lat.reduce, eval_subMul, h.1, h.2.1, h.2.2, mul_zero, sub_zero] at h0
  exact h0

theorem euclid_zero (a : Fin 4 → ZMod n) (p : Vec → ℤ) : ∀ (k : ℕ) (u v : Vec), eval a u = 0 →
    eval a v = 0 → eval a (euclid p k u v).1 = 0 ∧ eval a (euclid p k u v).2 = 0
  | 0, _, _, hu, hv => ⟨hu, hv⟩
  | k + 1, u, v, hu, hv => by
    rw [euclid]
    split_ifs
    · exact ⟨hu, hv⟩
    · exact euclid_zero a p k _ _ hv (by rw [eval_subMul, hu, hv, mul_zero, sub_zero])

/-- Euclid's algorithm on two relations without first coordinate gives two such relations. -/
theorem euclid_fst (p : Vec → ℤ) : ∀ (k : ℕ) (u v : Vec), u.1 = 0 → v.1 = 0 →
    (euclid p k u v).1.1 = 0 ∧ (euclid p k u v).2.1 = 0
  | 0, _, _, hu, hv => ⟨hu, hv⟩
  | k + 1, u, v, hu, hv => by
    rw [euclid]
    split_ifs
    · exact ⟨hu, hv⟩
    · exact euclid_fst p k _ _ hv (by simp [subMul, hu, hv])

theorem euclid_snd (p : Vec → ℤ) : ∀ (k : ℕ) (u v : Vec), u.2.1 = 0 → v.2.1 = 0 →
    (euclid p k u v).1.2.1 = 0 ∧ (euclid p k u v).2.2.1 = 0
  | 0, _, _, hu, hv => ⟨hu, hv⟩
  | k + 1, u, v, hu, hv => by
    rw [euclid]
    split_ifs
    · exact ⟨hu, hv⟩
    · exact euclid_snd p k _ _ hv (by simp [subMul, hu, hv])

theorem Lat.Holds.insert {H : Lat} {a : Fin 4 → ZMod n} (h : H.Holds a) {x : Vec}
    (hx : eval a x = 0) : (H.insert x).Holds a := by
  have z : eval a (0, 0, 0) = 0 := by simp [eval]
  obtain ⟨h₁, h₂, h₃⟩ := h
  have r := euclid_zero a (·.1) 12 _ _ h₁ hx
  set R := euclid (·.1) 12 (H.a, H.b, H.c) x with hR
  have v : eval a (if R.2.1 = 0 then R.2 else (0, 0, 0)) = 0 ∧
      (if R.2.1 = 0 then R.2 else (0, 0, 0)).1 = 0 := by
    split_ifs with h
    · exact ⟨r.2, h⟩
    · exact ⟨z, rfl⟩
  have s := euclid_zero a (·.2.1) 12 _ _ h₂ v.1
  have s₁ := euclid_fst (·.2.1) 12 (0, H.d, H.e) _ rfl v.2
  set S := euclid (·.2.1) 12 (0, H.d, H.e) (if R.2.1 = 0 then R.2 else (0, 0, 0)) with hS
  have w : eval a (if S.2.2.1 = 0 then S.2 else (0, 0, 0)) = 0 ∧
      (if S.2.2.1 = 0 then S.2 else (0, 0, 0)).1 = 0 ∧
      (if S.2.2.1 = 0 then S.2 else (0, 0, 0)).2.1 = 0 := by
    split_ifs with h
    · exact ⟨s.2, s₁.2, h⟩
    · exact ⟨z, rfl, rfl⟩
  have u := euclid_zero a (·.2.2) 12 _ _ h₃ w.1
  have u₁ := euclid_fst (·.2.2) 12 (0, 0, H.f) _ rfl w.2.1
  have u₂ := euclid_snd (·.2.2) 12 (0, 0, H.f) _ rfl w.2.2
  refine ⟨r.1, ?_, ?_⟩
  · have := s.1
    rwa [show S.1 = (0, S.1.2.1, S.1.2.2) from Prod.ext s₁.1 rfl] at this
  · have := u.1
    rwa [show (euclid (·.2.2) 12 (0, 0, H.f) (if S.2.2.1 = 0 then S.2 else (0, 0, 0))).1 =
      (0, 0, (euclid (·.2.2) 12 (0, 0, H.f) (if S.2.2.1 = 0 then S.2 else (0, 0, 0))).1.2.2) from
      Prod.ext u₁.1 (Prod.ext u₂.1 rfl)] at this

/-- The intervals are killed by a number between 1 and 27. -/
def FewDegrees (a : Fin 4 → ZMod n) : Prop :=
  ∃ k : ℕ, k ≠ 0 ∧ k ≤ 27 ∧ (k : ZMod n) * a 0 = 0 ∧ (k : ZMod n) * a 1 = 0 ∧ (k : ZMod n) * a 2 = 0

theorem Lat.Holds.few {H : Lat} {a : Fin 4 → ZMod n} (h : H.Holds a) (hs : H.small = true) :
    FewDegrees a := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  simp only [Lat.small, Bool.and_eq_true, decide_eq_true_eq] at hs
  simp only [eval] at h₁ h₂ h₃
  push_cast at h₁ h₂ h₃
  have nat : ∀ z : ZMod n, ((H.a * H.d * H.f : ℤ) : ZMod n) * z = 0 →
      (((H.a * H.d * H.f).natAbs : ℕ) : ZMod n) * z = 0 := by
    intro z hz
    rcases Int.natAbs_eq (H.a * H.d * H.f) with h | h
    · rwa [h, Int.cast_natCast] at hz
    · rw [h, Int.cast_neg, Int.cast_natCast] at hz
      linear_combination -hz
  refine ⟨_, hs.1, hs.2, nat _ ?_, nat _ ?_, nat _ ?_⟩ <;> push_cast
  · linear_combination (H.d * H.f : ZMod n) * h₁ - (H.b * H.f : ZMod n) * h₂ +
      (H.b * H.e - H.c * H.d : ZMod n) * h₃
  · linear_combination (H.a * H.f : ZMod n) * h₂ - (H.a * H.e : ZMod n) * h₃
  · linear_combination (H.a * H.d : ZMod n) * h₃

variable [NeZero n]

/-- Two non-zero elements of order three are equal or opposite. -/
theorem eq_or_neg_of_triple {x y : ZMod n} (hx : 3 * x = 0) (hy : 3 * y = 0) (hx0 : x ≠ 0)
    (hy0 : y ≠ 0) : x = y ∨ x = -y := by
  have h3 : 3 ∣ n := by
    by_contra h
    have : IsUnit (3 : ZMod n) := by
      have := (ZMod.isUnit_iff_coprime 3 n).mpr ((Nat.prime_three.coprime_iff_not_dvd).mpr h)
      exact_mod_cast this
    exact hx0 (this.mul_right_eq_zero.mp hx)
  obtain ⟨t, ht⟩ := h3
  have t3 := three_mul_third ht
  rcases (eq_third ht hx).resolve_left hx0 with h | h <;>
    rcases (eq_third ht hy).resolve_left hy0 with h' | h'
  · exact .inl (h.trans h'.symm)
  · exact .inr (by rw [h, h']; linear_combination t3)
  · exact .inr (by rw [h, h']; linear_combination t3)
  · exact .inl (h.trans h'.symm)

theorem not_torsion {H : Lat} {F : List Vec} {a : Fin 4 → ZMod n} (h : H.Holds a)
    (hF : ∀ x ∈ F, eval a x ≠ 0) (hd : ∀ d ∈ differences, eval a d ≠ 0) : torsion H F = false := by
  rw [Bool.eq_false_iff]
  intro ht
  simp only [torsion, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    List.contains_iff_mem] at ht
  obtain ⟨d, hd', e, he', hm, ht⟩ := ht
  have ne : eval a d ≠ eval a e := by
    intro h0
    rcases hm with hm | hm
    · exact hF _ hm (by rw [eval_subMul, h0]; push_cast; ring)
    · exact hF _ hm (by rw [eval_subMul, h0]; push_cast; ring)
  rcases ht with ⟨h₁, h₂⟩ | ⟨⟨hp, h₁⟩, h₂⟩
  · have h₁ := h.of_mem h₁
    have h₂ := h.of_mem h₂
    rw [eval_subMul] at h₁ h₂
    push_cast at h₁ h₂
    exact ne (eq_of_double_eq_zero (by linear_combination h₁) (by linear_combination h₂) (hd d hd')
      (hd e he'))
  · have h₁ := h.of_mem h₁
    have h₂ := h.of_mem h₂
    rw [eval_subMul] at h₁ h₂
    push_cast at h₁ h₂
    rcases eq_or_neg_of_triple (by linear_combination h₁) (by linear_combination h₂) (hd d hd')
      (hd e he') with h0 | h0
    · exact ne h0
    · exact hF _ hp (by rw [eval_subMul, h0]; push_cast; ring)

/-- **The search forgets no chord.** If it succeeds, the intervals are killed by a number up to 27,
or a model agrees with all the relations of the list. -/
theorem search_sound {a : Fin 4 → ZMod n} (hd : ∀ d ∈ differences, eval a d ≠ 0) :
    ∀ (xs : List Vec) (H : Lat) (F : List Vec) (C : List (ℤ × Vec)), H.Holds a →
      (∀ x ∈ F, eval a x ≠ 0) → search xs H F C = true →
      FewDegrees a ∨ ∃ m ∈ C, ∀ x ∈ xs, eval a x = 0 ↔ agrees m x = true
  | [], H, F, C, hH, hF, h => by
    rw [search, not_torsion hH hF hd, Bool.or_false, Bool.or_eq_true] at h
    rcases h with h | h
    · exact .inl (hH.few h)
    · cases C with
      | nil => simp at h
      | cons m C => exact .inr ⟨m, by simp, by simp⟩
  | x :: xs, H, F, C, hH, hF, h => by
    rw [search, Bool.or_eq_true] at h
    rcases h with h | h
    · exact .inl (hH.few h)
    -- what a model that agrees with the rest of the list says of the whole list
    have next : ∀ (p : ℤ × Vec → Bool), (∀ m, p m = true → (eval a x = 0 ↔ agrees m x = true)) →
        (FewDegrees a ∨ ∃ m ∈ C.filter p, ∀ y ∈ xs, eval a y = 0 ↔ agrees m y = true) →
        FewDegrees a ∨ ∃ m ∈ C, ∀ y ∈ x :: xs, eval a y = 0 ↔ agrees m y = true := by
      rintro p hp (h | ⟨m, hm, hxs⟩)
      · exact .inl h
      · obtain ⟨hm, hpm⟩ := List.mem_filter.mp hm
        exact .inr ⟨m, hm, List.forall_mem_cons.mpr ⟨hp m hpm, hxs⟩⟩
    split_ifs at h with hx
    · have h0 := hH.of_mem hx
      exact next _ (fun m hm => iff_of_true h0 hm) (search_sound hd xs H F _ hH hF h)
    · rw [Bool.and_eq_true, Bool.or_eq_true] at h
      by_cases h0 : eval a x = 0
      · have hK := hH.insert h0
        rcases h.2 with h' | h'
        · obtain ⟨f, hf, hf'⟩ := List.any_eq_true.mp h'
          exact absurd (hK.of_mem hf') (hF f hf)
        · exact next _ (fun m hm => iff_of_true h0 hm) (search_sound hd xs _ F _ hK hF h')
      · refine next _ (fun m hm => iff_of_false h0 ?_) (search_sound hd xs H (x :: F) _ hH
          (List.forall_mem_cons.mpr ⟨h0, hF⟩) h.1)
        simpa using hm

end Sound

/-! ### The order of the notes -/

/-- The relation `x` between notes in the order `τ`, written for the notes themselves. -/
def act (τ : Fin 4 → Fin 4) (x : Vec) : Vec :=
  let c : Fin 4 → ℤ := fun j => (if τ 0 = j then x.1 else 0) + (if τ 1 = j then x.2.1 else 0) +
    (if τ 2 = j then x.2.2 else 0) - if τ 3 = j then x.1 + x.2.1 + x.2.2 else 0
  (c 0, c 1, c 2)

/-- A relation of one form is the first one, or its opposite, for another order of the notes. -/
theorem forms_cover : ∀ f ∈ forms, ∀ x ∈ ofWeight f.1, ∃ τ ∈ orders,
    act τ f.2 = x ∨ act τ f.2 = -x := by decide +kernel

/-- The form does not depend on the order of the notes. -/
theorem act_mem : ∀ τ ∈ orders, ∀ x ∈ halfRelations, ∃ y ∈ ofWeight (weight x),
    act τ x = y ∨ act τ x = -y := by decide +kernel

theorem weight_cases : ∀ x ∈ halfRelations, weight x = 2 ∨ ∃ f ∈ forms, weight x = f.1 := by
  decide +kernel

theorem weight_two : ∀ x ∈ ofWeight 2, x ∈ differences ∨ -x ∈ differences := by decide +kernel

theorem exists_free_pattern : ∃ m ∈ allPatterns, ∀ x ∈ halfRelations, agrees m x = false := by
  decide +kernel

section Patterns

variable {n : ℕ}

/-- The intervals of a chord from its last note. -/
def intervals (s : Fin 4 → ZMod n) : Fin 4 → ZMod n := fun i => s i - s 3

theorem eval_act (s : Fin 4 → ZMod n) (τ : Fin 4 → Fin 4) (x : Vec) :
    eval (intervals (s ∘ τ)) x = eval (intervals s) (act τ x) := by
  have one : ∀ (i : Fin 4) (c : ℤ), ((if i = 0 then c else 0 : ℤ) : ZMod n) * (s 0 - s 3) +
      ((if i = 1 then c else 0 : ℤ) : ZMod n) * (s 1 - s 3) +
      ((if i = 2 then c else 0 : ℤ) : ZMod n) * (s 2 - s 3) = c * (s i - s 3) := by
    intro i c
    fin_cases i <;> simp
  simp only [eval, intervals, act, Function.comp]
  have h0 := one (τ 0) x.1
  have h1 := one (τ 1) x.2.1
  have h2 := one (τ 2) x.2.2
  have h3 := one (τ 3) (x.1 + x.2.1 + x.2.2)
  push_cast at h0 h1 h2 h3 ⊢
  linear_combination h3 - h0 - h1 - h2

theorem eval_differences {s : Fin 4 → ZMod n} (hs : Function.Injective s) :
    ∀ d ∈ differences, eval (intervals s) d ≠ 0 := by
  have ne : ∀ i j : Fin 4, i ≠ j → s i - s j ≠ 0 := fun i j h => sub_ne_zero.mpr (hs.ne h)
  intro d hd
  simp only [differences, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [eval, intervals] <;>
    push_cast <;> intro h
  · exact ne 0 3 (by decide) (by linear_combination h)
  · exact ne 1 3 (by decide) (by linear_combination h)
  · exact ne 2 3 (by decide) (by linear_combination h)
  · exact ne 0 1 (by decide) (by linear_combination h)
  · exact ne 0 2 (by decide) (by linear_combination h)
  · exact ne 1 2 (by decide) (by linear_combination h)

/-- The chord has the same equalities between sums of three notes as the model. -/
def SamePattern (s : Fin 4 → ZMod n) (m : ℕ × (Fin 4 → ℕ)) : Prop :=
  ∀ i j k i' j' k', s i + s j + s k = s i' + s j' + s k' ↔
    (m.2 i + m.2 j + m.2 k) % m.1 = (m.2 i' + m.2 j' + m.2 k') % m.1

/-- All the intervals of the chord are killed by a number between 1 and 27. -/
def FewNotes (s : Fin 4 → ZMod n) : Prop :=
  ∃ k : ℕ, k ≠ 0 ∧ k ≤ 27 ∧ ∀ i j, (k : ZMod n) * (s i - s j) = 0

theorem FewNotes.of_comp {s : Fin 4 → ZMod n} {τ : Fin 4 → Fin 4} (hτ : Function.Surjective τ)
    (h : FewNotes (s ∘ τ)) : FewNotes s := by
  obtain ⟨k, h0, hk, h⟩ := h
  refine ⟨k, h0, hk, fun i j => ?_⟩
  obtain ⟨i, rfl⟩ := hτ i
  obtain ⟨j, rfl⟩ := hτ j
  exact h i j

theorem FewDegrees.fewNotes {s : Fin 4 → ZMod n} (h : FewDegrees (intervals s)) : FewNotes s := by
  obtain ⟨k, h0, hk, h₀, h₁, h₂⟩ := h
  simp only [intervals] at h₀ h₁ h₂
  have h : ∀ i, (k : ZMod n) * (s i - s 3) = 0 := by
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · simp
  exact ⟨k, h0, hk, fun i j => by linear_combination h i - h j⟩

/-- A chord that agrees with a model on the 73 relations has the same pattern, in some order. -/
theorem samePattern_of_agrees {s : Fin 4 → ZMod n} {m : ℤ × Vec} (hm : m ∈ allPatterns)
    (h : ∀ x ∈ halfRelations, eval (intervals s) x = 0 ↔ agrees m x = true) :
    ∃ p ∈ patterns, ∃ σ : Equiv.Perm (Fin 4), SamePattern (s ∘ σ) p := by
  obtain ⟨p, hp, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hm
  let t : Equiv.Perm (Fin 4) := Equiv.ofBijective τ (orders_bijective τ hτ)
  have key : ∀ i, τ (t.symm i) = i := fun i => t.apply_symm_apply i
  have main : SamePattern s (p.1, p.2 ∘ τ) := by
    intro i j k i' j' k'
    set x := relation i j k i' j' k' with hx
    have ag : ∀ y, agrees ((p.1 : ℤ), gaps p.2 τ) y = true ↔ (p.1 : ℤ) ∣ dot (gaps p.2 τ) y := by
      intro y; rw [agrees, beq_iff_eq]; exact Int.dvd_iff_emod_eq_zero.symm
    have h₁ : eval (intervals s) x = 0 ↔ (p.1 : ℤ) ∣ dot (gaps p.2 τ) x := by
      rcases relation_mem i j k i' j' k' with h' | h' | h'
      · rw [← hx] at h'; rw [h']; simp [eval, dot]
      · exact (h x h').trans (ag x)
      · have := (h (-x) h').trans (ag (-x))
        rwa [eval_neg, dot_neg, neg_eq_zero, dvd_neg] at this
    have h₂ := relation_sum (intervals s) (sub_self _) i j k i' j' k'
    have h₃ := relation_sum (fun i => (p.2 (τ i) : ℤ) - p.2 (τ 3)) (sub_self _) i j k i' j' k'
    rw [← hx] at h₂ h₃
    have h₄ : dot (gaps p.2 τ) x = x.1 * ((p.2 (τ 0) : ℤ) - p.2 (τ 3)) +
        x.2.1 * ((p.2 (τ 1) : ℤ) - p.2 (τ 3)) + x.2.2 * ((p.2 (τ 2) : ℤ) - p.2 (τ 3)) := by
      simp only [dot, gaps]; ring
    simp only [Int.cast_id] at h₃
    simp only [eval] at h₁
    rw [h₂, h₄, h₃] at h₁
    simp only [intervals] at h₁
    change _ ↔ Nat.ModEq p.1 _ _
    rw [Nat.modEq_iff_dvd, ← dvd_neg]
    simp only [Function.comp]
    push_cast
    refine Iff.trans ?_ (h₁.trans (iff_of_eq (congrArg _ (by ring))))
    rw [← sub_eq_zero]
    exact iff_of_eq (congrArg (· = 0) (by ring))
  refine ⟨p, hp, t.symm, fun i j k i' j' k' => ?_⟩
  have := main (t.symm i) (t.symm j) (t.symm k) (t.symm i') (t.symm j') (t.symm k')
  simpa only [Function.comp, key] using this

/-- No relation of this form is true. -/
def NoForm (a : Fin 4 → ZMod n) (w : ℤ) : Prop := ∀ x ∈ ofWeight w, eval a x ≠ 0

theorem NoForm.comp {s : Fin 4 → ZMod n} {w : ℤ} (h : NoForm (intervals s) w) {τ : Fin 4 → Fin 4}
    (hτ : τ ∈ orders) : NoForm (intervals (s ∘ τ)) w := by
  intro x hx h0
  obtain ⟨hx, hw⟩ := List.mem_filter.mp hx
  obtain ⟨y, hy, h'⟩ := act_mem τ hτ x hx
  rw [beq_iff_eq.mp hw] at hy
  rw [eval_act] at h0
  rcases h' with h' | h'
  · exact h y hy (h' ▸ h0)
  · rw [h', eval_neg, neg_eq_zero] at h0
    exact h y hy h0

/-- The first form with a true relation. -/
theorem exists_first (a : Fin 4 → ZMod n) : ∀ r l : List (ℤ × Vec), searchAll l r = true →
    (∀ g ∈ l, NoForm a g.1) → (∃ f ∈ r, ¬ NoForm a f.1) →
    ∃ l' f r', l ++ r = l' ++ f :: r' ∧ searchForm l' f r' = true ∧ (∀ g ∈ l', NoForm a g.1) ∧
      ¬ NoForm a f.1
  | [], _, _, _, h => by simp at h
  | f :: r, l, hs, hl, h => by
    rw [searchAll, Bool.and_eq_true] at hs
    by_cases hf : NoForm a f.1
    · have := exists_first a r (l ++ [f]) hs.2 (by
        intro g hg
        rcases List.mem_append.mp hg with hg | hg
        · exact hl g hg
        · rw [List.mem_singleton.mp hg]; exact hf) (by
        obtain ⟨g, hg, hg'⟩ := h
        rcases List.mem_cons.mp hg with rfl | hg
        · exact absurd hf hg'
        · exact ⟨g, hg, hg'⟩)
      simpa using this
    · exact ⟨l, f, r, rfl, hs.1, hl, hf⟩

variable [NeZero n]

/-- **Every chord of four notes has the pattern of one of the 63 models**, in some order, or its
intervals are killed by a number between 1 and 27. -/
theorem exists_pattern {s : Fin 4 → ZMod n} (hs : Function.Injective s) :
    FewNotes s ∨ ∃ p ∈ patterns, ∃ σ : Equiv.Perm (Fin 4), SamePattern (s ∘ σ) p := by
  have two : ∀ {s : Fin 4 → ZMod n}, Function.Injective s → NoForm (intervals s) 2 := by
    intro s hs x hx h0
    rcases weight_two x hx with h | h
    · exact eval_differences hs x h h0
    · exact eval_differences hs (-x) h (by rw [eval_neg, h0, neg_zero])
  by_cases hf : ∃ f ∈ forms, ¬ NoForm (intervals s) f.1
  · obtain ⟨l, f, r, hl, hsearch, hno, hyes⟩ :=
      exists_first (intervals s) forms [] searchAll_forms (by simp) hf
    rw [List.nil_append] at hl
    have hfm : f ∈ forms := by rw [hl]; simp
    obtain ⟨x, hx, hx0⟩ : ∃ x ∈ ofWeight f.1, eval (intervals s) x = 0 := by
      by_contra h
      exact hyes fun x hx h0 => h ⟨x, hx, h0⟩
    obtain ⟨τ, hτ, hτx⟩ := forms_cover f hfm x hx
    have bij := orders_bijective τ hτ
    have hs' := hs.comp bij.1
    -- in this order, the first relation of the form is true
    have hf0 : eval (intervals (s ∘ τ)) f.2 = 0 := by
      rw [eval_act]
      rcases hτx with h | h
      · rw [h, hx0]
      · rw [h, eval_neg, hx0, neg_zero]
    have hF : ∀ y ∈ ofWeight 2 ++ l.flatMap (fun g => ofWeight g.1),
        eval (intervals (s ∘ τ)) y ≠ 0 := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact two hs' y hy
      · obtain ⟨g, hg, hy⟩ := List.mem_flatMap.mp hy
        exact (hno g hg).comp hτ y hy
    have h0 : (Lat.mk 0 0 0 0 0 0).Holds (intervals (s ∘ τ)) := by simp [Lat.Holds, eval]
    rcases search_sound (eval_differences hs') _ _ _ _ (h0.insert hf0) hF hsearch with h | h
    · exact .inl (h.fewNotes.of_comp bij.2)
    · right
      obtain ⟨m, hm, hmx⟩ := h
      obtain ⟨hm, hmF⟩ := List.mem_filter.mp hm
      rw [Bool.and_eq_true, List.all_eq_true] at hmF
      obtain ⟨p, hp, σ, hσ⟩ := samePattern_of_agrees (s := s ∘ τ) hm (by
        intro y hy
        have neg : y ∈ ofWeight 2 ++ l.flatMap (fun g => ofWeight g.1) →
            (eval (intervals (s ∘ τ)) y = 0 ↔ agrees m y = true) := fun h =>
          iff_of_false (hF y h) (by simpa using hmF.2 y h)
        have mem : ∀ {w}, weight y = w → y ∈ ofWeight w := fun h =>
          List.mem_filter.mpr ⟨hy, beq_iff_eq.mpr h⟩
        rcases weight_cases y hy with h | ⟨g, hg, h⟩
        · exact neg (List.mem_append_left _ (mem h))
        · rw [hl] at hg
          rcases List.mem_append.mp hg with hg | hg
          · exact neg (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg, mem h⟩))
          · exact hmx y (List.mem_flatMap.mpr ⟨g, hg, mem h⟩))
      exact ⟨p, hp, σ.trans (Equiv.ofBijective τ bij), hσ⟩
  · right
    obtain ⟨m, hm, h⟩ := exists_free_pattern
    refine samePattern_of_agrees hm fun x hx => iff_of_false ?_ (by simp [h x hx])
    rcases weight_cases x hx with hw | ⟨f, hfm, hw⟩
    · exact two hs x (List.mem_filter.mpr ⟨hx, beq_iff_eq.mpr hw⟩)
    · by_contra h0
      exact hf ⟨f, hfm, fun hn => hn x (List.mem_filter.mpr ⟨hx, beq_iff_eq.mpr hw⟩) h0⟩

end Patterns

end OrbitCover
