module

public import MusicConjectures.Paths.EightNeighbours
public import MusicConjectures.Paths.FourWalks
public import Mathlib.Data.ZMod.Units

/-!
# Eight neighbours on a note clock, by lists of squares

A note clock of `n` notes (`ZMod n`) and four steps, named by numbers below `n / 2`. The kernel
goes through all choices of four steps, up to multiplication by a unit, and checks each one against
a list.

* `Full n T`: the eight neighbours of 0 given by a set `T` of four numbers: the steps and their
  opposites. `Ok n T` says that the graph splits into four Hamilton cycles, and
  `Ok.of_unit` that this does not change when all steps are multiplied by a unit.
* `ok_of_settled`: every choice of steps that reaches all notes can be brought to this form: one step
  is a divisor `d` of `n`, and the greatest common divisor of each step with `n` is at least `d`. If
  `d` is 1, this step goes all round (`isHamiltonDecomposableInto_of_generator`).
* `serves n d x y z h`: what the number `h` proves about the steps `d`, `x`, `y`, `z`. If `h` is
  even, `h / 2` is a unit that brings them to four steps with a smaller sum. If `h` is odd, it holds
  a list of squares. Start with one colour for each step. A square `x`, `x + p`, `x + p + q`,
  `x + q` has two edges of the step `p` and two of the step `q`, and it exchanges the two colours
  on them. After all squares of the list each colour is one Hamilton cycle.
* `check n d H`: the kernel goes through the steps `x < y < z`. It leaves out those that split into
  two pairs that each reach all notes (`isHamiltonDecomposableInto_of_parts`), and the list `H`
  serves the others in order.
* **`Settled.isHamiltonDecomposableInto`**: if this holds for all divisors `d`, every choice of
  eight neighbours that reaches all notes of the note clock gives four Hamilton cycles.

The squares are only a short way to write four walks: the kernel builds the walks and checks them
with `FourWalks.Good`, so that nothing has to be proved about the squares. The method is our own.
-/

@[expose] public section

namespace ClockSquares

open SimpleGraph PaperLib.SimpleGraph

/-! ### What the kernel computes -/

/-- The note met from `v` by the move `d`. The digits of `M` in base 128 are the eight moves. -/
def nx (n M d v : ℕ) : ℕ :=
  Nat.mod (Nat.add v (Nat.mod (Nat.shiftRight M (Nat.mul 7 d)) 128)) n

/-- The eight moves in one number: four steps, then their opposites. -/
def moves (n a b c d : ℕ) : ℕ :=
  a + 128 * (b + 128 * (c + 128 * (d + 128 * ((n - a) + 128 * ((n - b) +
    128 * ((n - c) + 128 * (n - d)))))))

/-- The digit `b` in base 8, for the colours `i` and `j` at the note `v`. -/
def slot (b i j v : ℕ) : ℕ :=
  Nat.shiftLeft (Nat.add (Nat.shiftLeft b (Nat.mul 3 i)) (Nat.shiftLeft b (Nat.mul 3 j)))
    (Nat.mul 12 v)

/-- What the square with first corner `x` and the steps `i` and `j` changes. For each note and
each colour, a digit in base 8 holds the two moves of this colour there, as the exclusive or of
their numbers. -/
def square (n M x i j : ℕ) : ℕ :=
  Nat.xor (Nat.xor (slot (Nat.xor i j) i j x) (slot (Nat.xor i j) i j (nx n M j (nx n M i x))))
    (Nat.xor (slot (Nat.xor (Nat.xor i j) 4) i j (nx n M i x))
      (slot (Nat.xor (Nat.xor i j) 4) i j (nx n M j x)))

/-- The digits after `k` squares, read from `Q` in base 2048. -/
def paint (n M k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ X => X) (fun _ next Q X => next (Nat.div Q 2048) (Nat.xor X
    (square n M (Nat.div (Nat.mod Q 2048) 16) (Nat.mod (Nat.div Q 4) 4) (Nat.mod Q 4)))) k

/-- The walk of the colour `c`, from `v` by the move `d`. The next move is read from `X`. -/
def walk (n M X c k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ _ => 0) (fun _ next v d => Nat.add d (Nat.mul 8 (next (nx n M d v)
    (Nat.xor (Nat.xor d 4) (Nat.mod (Nat.shiftRight X
      (Nat.add (Nat.mul 12 (nx n M d v)) (Nat.mul 3 c))) 8))))) k

/-- The squares of `h` give four Hamilton cycles: `h` holds the number of squares (6 binary
digits), the first moves of the four walks (3 each), and the squares (11 each). -/
def good (n a b c d h : ℕ) : Bool :=
  FourWalks.Good n (nx n (moves n a b c d)) fun i => walk n (moves n a b c d)
    (paint n (moves n a b c d) (h % 64) (h / 2 ^ 18) (2340 * ((2 ^ (12 * n) - 1) / 4095)))
    i n 0 (h / 2 ^ (6 + 3 * i.1) % 8)

/-- The number below `n / 2` of the step `x` or of its opposite. -/
def low (n x : ℕ) : ℕ := min (x % n) (n - x % n)

/-- What `h` proves about four steps. -/
def serves (n d x y z h : ℕ) : Bool :=
  bif h % 2 == 0 then
    Nat.gcd (h / 2) n == 1 &&
      (low n (h / 2 * d) == d || low n (h / 2 * x) == d || low n (h / 2 * y) == d ||
        low n (h / 2 * z) == d) &&
      Nat.blt (low n (h / 2 * d) + low n (h / 2 * x) + low n (h / 2 * y) + low n (h / 2 * z))
        (d + x + y + z)
  else good n d x y z (h / 2)

/-- Two pairs that each reach all notes, or steps that do not reach all notes together. -/
def easy (n d x y z : ℕ) : Bool :=
  Nat.gcd (Nat.gcd (Nat.gcd d x) (Nat.gcd y z)) n != 1 ||
    (Nat.gcd (Nat.gcd d x) n == 1 && Nat.gcd (Nat.gcd y z) n == 1) ||
    (Nat.gcd (Nat.gcd d y) n == 1 && Nat.gcd (Nat.gcd x z) n == 1) ||
    (Nat.gcd (Nat.gcd d z) n == 1 && Nat.gcd (Nat.gcd x y) n == 1)

/-- The other steps: their greatest common divisor with `n` is at least `d`. -/
def others (n d : ℕ) : List ℕ :=
  (List.range n).filter fun x => Nat.blt (2 * x) n && Nat.blt d x && Nat.ble d (Nat.gcd x n)

/-- The choices of three other steps that are not easy. -/
def todo (n d : ℕ) : List (ℕ × ℕ × ℕ) :=
  (others n d).flatMap fun x => ((others n d).filter (Nat.blt x)).flatMap fun y =>
    (((others n d).filter (Nat.blt y)).filter fun z => !easy n d x y z).map fun z => (x, y, z)

/-- The list `H` serves the choices in order. -/
def go (n d : ℕ) : List (ℕ × ℕ × ℕ) → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | (x, y, z) :: L, h :: H => serves n d x y z h && go n d L H

/-- What the kernel checks for the divisor `d`. -/
def check (n d : ℕ) (H : List ℕ) : Bool := go n d (todo n d) H

theorem exists_of_go {n d x y z : ℕ} : ∀ {L : List (ℕ × ℕ × ℕ)} {H : List ℕ}, go n d L H = true →
    (x, y, z) ∈ L → ∃ h, serves n d x y z h = true
  | (_, _, _) :: _, h :: _, e, m => by
    simp only [go, Bool.and_eq_true] at e
    rcases List.mem_cons.1 m with m | m
    · obtain ⟨rfl, rfl, rfl⟩ := by simpa using m
      exact ⟨h, e.1⟩
    · exact exists_of_go e.2 m

theorem exists_of_check {n d x y z : ℕ} {H : List ℕ} (h : check n d H = true)
    (hx : x ∈ others n d) (hy : y ∈ others n d) (hz : z ∈ others n d) (xy : x < y) (yz : y < z) :
    easy n d x y z = true ∨ ∃ h, serves n d x y z h = true := by
  by_cases e : easy n d x y z = true
  · exact Or.inl e
  · refine Or.inr (exists_of_go h ?_)
    simp only [todo, List.mem_flatMap, List.mem_map, List.mem_filter]
    exact ⟨x, hx, y, ⟨hy, Nat.blt_eq.mpr xy⟩, z, ⟨⟨hz, Nat.blt_eq.mpr yz⟩, by simpa using e⟩, rfl⟩

/-! ### Four numbers and eight neighbours -/

variable {n : ℕ}

/-- The steps of `T` and their opposites. -/
def Full (n : ℕ) (T : Finset ℕ) : Finset (ZMod n) :=
  T.image (fun t : ℕ => (t : ZMod n)) ∪ T.image fun t : ℕ => -(t : ZMod n)

theorem mem_full {T : Finset ℕ} {x : ZMod n} :
    x ∈ Full n T ↔ ∃ t ∈ T, x = t ∨ x = -(t : ZMod n) := by
  simp only [Full, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨t, h, rfl⟩ | ⟨t, h, rfl⟩)
    exacts [⟨t, h, Or.inl rfl⟩, ⟨t, h, Or.inr rfl⟩]
  · rintro ⟨t, h, rfl | rfl⟩
    exacts [Or.inl ⟨t, h, rfl⟩, Or.inr ⟨t, h, rfl⟩]

/-- The graph of the steps `T` splits into four Hamilton cycles. -/
def Ok (n : ℕ) (T : Finset ℕ) : Prop :=
  IsHamiltonDecomposableInto (circulantGraph (Full n T : Set (ZMod n))) 4

/-- Numbers between 0 and `n / 2`. -/
def Low (n : ℕ) (T : Finset ℕ) : Prop := ∀ t ∈ T, 0 < t ∧ 2 * t < n

/-- The steps reach all notes. -/
def Reach (n : ℕ) (T : Finset ℕ) : Prop := ∀ k, k ∣ n → (∀ t ∈ T, k ∣ t) → k = 1

theorem cast_inj {s t : ℕ} (hs : 2 * s < n) (ht : 2 * t < n) (h : (s : ZMod n) = t) : s = t := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h

theorem cast_ne_neg {s t : ℕ} (hs : 0 < s) (hs' : 2 * s < n) (ht : 2 * t < n) :
    (s : ZMod n) ≠ -(t : ZMod n) := fun h => by
  have h : ((s + t : ℕ) : ZMod n) = 0 := by push_cast; exact eq_neg_iff_add_eq_zero.1 h
  have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h)
  omega

theorem card_full {T : Finset ℕ} (low : Low n T) : (Full n T).card = 2 * T.card := by
  rw [Full, Finset.card_union_of_disjoint, Finset.card_image_of_injOn, Finset.card_image_of_injOn,
    two_mul]
  · exact fun s hs t ht h => cast_inj (low s hs).2 (low t ht).2 (neg_injective h)
  · exact fun s hs t ht h => cast_inj (low s hs).2 (low t ht).2 h
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_image]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
    exact cast_ne_neg (low s hs).1 (low s hs).2 (low t ht).2 h.symm

theorem zero_notMem_full {T : Finset ℕ} (low : Low n T) : 0 ∉ Full n T := fun h => by
  obtain ⟨t, ht, h⟩ := mem_full.1 h
  have h : (t : ZMod n) = 0 := by
    rcases h with h | h
    · exact h.symm
    · exact neg_eq_zero.1 h.symm
  have := Nat.le_of_dvd (low t ht).1 ((ZMod.natCast_eq_zero_iff _ _).1 h)
  have := low t ht
  omega

theorem neg_mem_full {T : Finset ℕ} : ∀ x ∈ Full n T, -x ∈ Full n T := fun x h => by
  obtain ⟨t, ht, h⟩ := mem_full.1 h
  refine mem_full.2 ⟨t, ht, ?_⟩
  rcases h with rfl | rfl
  exacts [Or.inr rfl, Or.inl (neg_neg _)]

/-- Two numbers without a common divisor with `n` reach all notes. -/
theorem closure_eq_top {S : Set (ZMod n)} {a b : ℕ} (h : Nat.gcd (Nat.gcd a b) n = 1)
    (ha : (a : ZMod n) ∈ S) (hb : (b : ZMod n) ∈ S) : AddSubgroup.closure S = ⊤ := by
  have mem : ∀ {t : ℕ} (k : ℤ), (t : ZMod n) ∈ S →
      (t : ZMod n) * (k : ZMod n) ∈ AddSubgroup.closure S := fun k ht => by
    rw [mul_comm, ← zsmul_eq_mul]
    exact zsmul_mem (AddSubgroup.subset_closure ht) k
  have e := Nat.gcd_eq_gcd_ab (Nat.gcd a b) n
  rw [h, Nat.gcd_eq_gcd_ab a b] at e
  have e := congrArg (fun k : ℤ => (k : ZMod n)) e
  push_cast at e
  rw [ZMod.natCast_self, zero_mul, add_zero, add_mul, mul_assoc, mul_assoc] at e
  have one : (1 : ZMod n) ∈ AddSubgroup.closure S := by
    rw [e]
    have h1 := mem (Nat.gcdA a b * Nat.gcdA (Nat.gcd a b) n) ha
    have h2 := mem (Nat.gcdB a b * Nat.gcdA (Nat.gcd a b) n) hb
    push_cast at h1 h2
    exact add_mem h1 h2
  refine (AddSubgroup.eq_top_iff' _).2 fun x => ?_
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  simpa using zsmul_mem one k

/-! ### Multiplication by a unit -/

theorem low_cast [NeZero n] (x : ℕ) :
    ((low n x : ℕ) : ZMod n) = x ∨ ((low n x : ℕ) : ZMod n) = -(x : ZMod n) := by
  have h := (Nat.mod_lt x (NeZero.pos n)).le
  rcases min_choice (x % n) (n - x % n) with e | e <;> rw [low, e]
  · left; simp
  · right; rw [Nat.cast_sub h]; simp

/-- The steps `T` multiplied by `u`. -/
def times (n u : ℕ) (T : Finset ℕ) : Finset ℕ := T.image fun t => low n (u * t)

section unit

variable [NeZero n] {u : ℕ} (hu : Nat.Coprime u n) {T : Finset ℕ}
include hu

omit [NeZero n] in
theorem unit_cancel {x y : ZMod n} (h : (u : ZMod n) * x = u * y) : x = y := by
  rw [← ZMod.coe_unitOfCoprime u hu] at h
  exact (Units.mul_right_inj _).1 h

theorem low_times (low' : Low n T) : Low n (times n u T) := by
  intro t' h
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
  obtain ⟨h1, h2⟩ := low' t ht
  have pos := NeZero.pos n
  have e := low_cast (n := n) (u * t)
  have nz : ∀ k : ℕ, 0 < k → k < n → (u : ZMod n) * (k : ZMod n) ≠ 0 := fun k k0 kn h => by
    have := (ZMod.natCast_eq_zero_iff _ _).1 (unit_cancel hu (h.trans (mul_zero _).symm))
    exact absurd (Nat.le_of_dvd k0 this) (by omega)
  have le : 2 * low n (u * t) ≤ n := by unfold low; omega
  refine ⟨Nat.pos_of_ne_zero fun h => ?_, lt_of_le_of_ne le fun h => ?_⟩
  · rw [h] at e
    refine nz t h1 (by omega) ?_
    rcases e with e | e
    · simpa using e.symm
    · simpa using e
  · refine nz (2 * t) (by omega) h2 ?_
    have h : (2 : ZMod n) * (low n (u * t) : ℕ) = 0 := by
      have := congrArg (fun k : ℕ => (k : ZMod n)) h
      simpa using this
    rcases e with e | e <;> rw [e] at h <;> push_cast at h ⊢
    · rw [← h]; ring
    · rw [← neg_eq_zero, ← h]; ring

theorem injOn_times (low' : Low n T) : Set.InjOn (fun t => low n (u * t)) T := by
  intro s hs t ht h
  have hs := low' s hs
  have ht := low' t ht
  replace h : low n (u * s) = low n (u * t) := h
  have e1 := low_cast (n := n) (u * s)
  have e2 := low_cast (n := n) (u * t)
  rw [← h] at e2
  push_cast at e1 e2
  have : (s : ZMod n) = t ∨ (s : ZMod n) = -(t : ZMod n) := by
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rw [e1] at e2
    · exact Or.inl (unit_cancel hu e2)
    · exact Or.inr (unit_cancel hu (by rw [e2, mul_neg]))
    · exact Or.inr (unit_cancel hu (by rw [mul_neg, ← e2, neg_neg]))
    · exact Or.inl (unit_cancel hu (neg_injective e2))
  rcases this with h | h
  · exact cast_inj hs.2 ht.2 h
  · exact absurd h (cast_ne_neg hs.1 hs.2 ht.2)

theorem gcd_low (t : ℕ) : Nat.gcd (low n (u * t)) n = Nat.gcd t n := by
  have h := (Nat.mod_lt (u * t) (NeZero.pos n)).le
  have e : Nat.gcd (u * t % n) n = Nat.gcd t n := by
    rw [← Nat.gcd_rec, Nat.gcd_comm, Nat.Coprime.gcd_mul_left_cancel _ hu]
  rcases min_choice (u * t % n) (n - u * t % n) with e' | e' <;> rw [low, e']
  · exact e
  · rw [Nat.gcd_comm, Nat.gcd_self_sub_right h, Nat.gcd_comm, e]

theorem reach_times (r : Reach n T) : Reach n (times n u T) := fun k kn h => by
  refine r k kn fun t ht => ?_
  have := Nat.dvd_gcd (h _ (Finset.mem_image_of_mem _ ht)) kn
  rw [gcd_low hu] at this
  exact this.trans (Nat.gcd_dvd_left _ _)

/-- **The steps may be multiplied by a unit.** -/
theorem Ok.of_unit (h : Ok n (times n u T)) : Ok n T := by
  have m : ∀ x : ZMod n, (u : ZMod n) * x ∈ Full n (times n u T) ↔ x ∈ Full n T := by
    intro x
    simp only [mem_full, times, Finset.exists_mem_image]
    refine exists_congr fun t => and_congr_right fun _ => ?_
    have e := low_cast (n := n) (u * t)
    push_cast at e
    have c : ∀ {y : ZMod n}, (u : ZMod n) * x = u * y ↔ x = y :=
      ⟨unit_cancel hu, fun h => by rw [h]⟩
    rcases e with e | e <;> rw [e]
    · rw [← mul_neg, c, c]
    · rw [neg_neg, ← mul_neg, c, c, or_comm]
  let v := ZMod.unitOfCoprime u hu
  have hv : (v : ZMod n) = u := ZMod.coe_unitOfCoprime u hu
  let ψ : circulantGraph (Full n T : Set (ZMod n)) ≃g
      circulantGraph (Full n (times n u T) : Set (ZMod n)) :=
    ⟨Units.mulLeft v, by
      intro x y
      simp only [circulantGraph, fromRel_adj, Units.mulLeft_apply, hv, ← mul_sub, Finset.mem_coe,
        m, ne_eq]
      exact and_congr_left fun _ => not_congr ⟨unit_cancel hu, fun h => by rw [h]⟩⟩
  exact (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).2 h

end unit

/-! ### The two ways to settle four steps -/

/-- **Two pairs that each reach all notes.** -/
theorem ok_of_pairs [NeZero n] {T : Finset ℕ} (low : Low n T) (four : T.card = 4) {p q r s : ℕ}
    (hT : T = {p, q, r, s}) (h1 : Nat.gcd (Nat.gcd p q) n = 1) (h2 : Nat.gcd (Nat.gcd r s) n = 1) :
    Ok n T := by
  have mp : p ∈ T := by simp [hT]
  have mq : q ∈ T := by simp [hT]
  have mr : r ∈ T := by simp [hT]
  have ms : s ∈ T := by simp [hT]
  have few : ∀ i j k : ℕ, T ≠ {i, j, k} := fun i j k h => by
    have := Finset.card_le_three (a := i) (b := j) (c := k)
    rw [← h] at this
    omega
  have pr : r ≠ p := fun h => few p q s (by rw [hT, h]; ext; simp; tauto)
  have ps : s ≠ p := fun h => few p q r (by rw [hT, h]; ext; simp; tauto)
  have qr : r ≠ q := fun h => few p q s (by rw [hT, h]; ext; simp)
  have qs : s ≠ q := fun h => few p q r (by rw [hT, h]; ext; simp; tauto)
  have ne : ∀ {t}, t ∈ ({r, s} : Finset ℕ) → t ∉ ({p, q} : Finset ℕ) := by
    intro t ht h
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht h
    rcases ht with rfl | rfl <;> tauto
  have sub : ({p, q} : Finset ℕ) ⊆ T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have out : ∀ {t}, t ∈ ({r, s} : Finset ℕ) → t ∈ T →
      (t : ZMod n) ∈ Full n T \ Full n {p, q} := by
    intro t ht mt
    refine Finset.mem_sdiff.2 ⟨mem_full.2 ⟨t, mt, Or.inl rfl⟩, fun h => ?_⟩
    obtain ⟨t', ht', h | h⟩ := mem_full.1 h
    · exact ne ht (cast_inj (low t mt).2 (low t' (sub ht')).2 h ▸ ht')
    · exact cast_ne_neg (low t mt).1 (low t mt).2 (low t' (sub ht')).2 h
  refine EightSteps.isHamiltonDecomposableInto_of_parts (T := Full n {p, q})
    (by rw [card_full low, four]) (zero_notMem_full low) neg_mem_full ?_ ?_ neg_mem_full
    (closure_eq_top h1 ?_ ?_) (closure_eq_top h2 ?_ ?_)
  · intro x hx
    obtain ⟨t, ht, h⟩ := mem_full.1 hx
    exact mem_full.2 ⟨t, sub ht, h⟩
  · rw [card_full fun t ht => low t (sub ht)]
    exact even_two_mul _
  · exact mem_full.2 ⟨p, by simp, Or.inl rfl⟩
  · exact mem_full.2 ⟨q, by simp, Or.inl rfl⟩
  · exact Finset.mem_coe.2 (out (by simp) mr)
  · exact Finset.mem_coe.2 (out (by simp) ms)

theorem digit_zero {a m : ℕ} (h : a < 128) : (a + 128 * m) / 2 ^ (7 * 0) % 128 = a := by
  simp only [mul_zero, pow_zero, Nat.div_one]; omega

theorem digit_succ {a m : ℕ} (i : ℕ) (h : a < 128) :
    (a + 128 * m) / 2 ^ (7 * (i + 1)) % 128 = m / 2 ^ (7 * i) % 128 := by
  rw [show 7 * (i + 1) = 7 + 7 * i by ring, pow_add, ← Nat.div_div_eq_div_mul,
    show (a + 128 * m) / 2 ^ 7 = m by omega]

theorem nx_moves (big : n ≤ 128) {a b c d : ℕ} (ha : 0 < a ∧ 2 * a < n) (hb : 0 < b ∧ 2 * b < n)
    (hc : 0 < c ∧ 2 * c < n) (hd : 0 < d ∧ 2 * d < n) : ∀ i < 8, ∀ v,
    ((nx n (moves n a b c d) i v : ℕ) : ZMod n) =
      v + FourWalks.move ![(a : ZMod n), (b : ZMod n), (c : ZMod n), (d : ZMod n)] i := by
  intro i hi v
  have key : ∀ m : ℕ, moves n a b c d / 2 ^ (7 * i) % 128 = m →
      ((nx n (moves n a b c d) i v : ℕ) : ZMod n) = v + (m : ZMod n) := by
    rintro m rfl
    change (((v + (moves n a b c d >>> (7 * i)) % 128) % n : ℕ) : ZMod n) = _
    rw [Nat.shiftRight_eq_div_pow, ZMod.natCast_mod, Nat.cast_add]
  have opp : ∀ {t : ℕ}, 0 < t ∧ 2 * t < n → ((n - t : ℕ) : ZMod n) = -(t : ZMod n) := fun h => by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
  have a1 : a < 128 := by omega
  have b1 : b < 128 := by omega
  have c1 : c < 128 := by omega
  have d1 : d < 128 := by omega
  have a2 : n - a < 128 := by omega
  have b2 : n - b < 128 := by omega
  have c2 : n - c < 128 := by omega
  have d2 : n - d < 128 := by omega
  interval_cases i
  · exact key a (by
      rw [moves, digit_zero a1])
  · exact key b (by
      rw [moves, digit_succ _ a1, digit_zero b1])
  · exact key c (by
      rw [moves, digit_succ _ a1, digit_succ _ b1, digit_zero c1])
  · exact key d (by
      rw [moves, digit_succ _ a1, digit_succ _ b1, digit_succ _ c1, digit_zero d1])
  · exact (key (n - a) (by
      rw [moves, digit_succ _ a1, digit_succ _ b1, digit_succ _ c1, digit_succ _ d1, digit_zero
        a2])).trans (by rw [opp ha]; rfl)
  · exact (key (n - b) (by
      rw [moves, digit_succ _ a1, digit_succ _ b1, digit_succ _ c1, digit_succ _ d1, digit_succ _
        a2, digit_zero b2])).trans (by rw [opp hb]; rfl)
  · exact (key (n - c) (by
      rw [moves, digit_succ _ a1, digit_succ _ b1, digit_succ _ c1, digit_succ _ d1, digit_succ _
        a2, digit_succ _ b2, digit_zero c2])).trans (by rw [opp hc]; rfl)
  · exact (key (n - d) (by
      rw [moves, digit_succ _ a1, digit_succ _ b1, digit_succ _ c1, digit_succ _ d1, digit_succ _
        a2, digit_succ _ b2, digit_succ _ c2]; simpa using d2)).trans (by rw [opp hd]; rfl)

/-- **Squares that the kernel has checked.** -/
theorem ok_of_good [NeZero n] (small : 9 ≤ n) (big : n ≤ 128) {T : Finset ℕ} (low : Low n T)
    (four : T.card = 4) {a b c d h : ℕ} (hT : T = {a, b, c, d}) (g : good n a b c d h = true) :
    Ok n T := by
  have ha := low a (by simp [hT])
  have hb := low b (by simp [hT])
  have hc := low c (by simp [hT])
  have hd := low d (by simp [hT])
  let t : Fin 4 → ℕ := ![a, b, c, d]
  have ht : ∀ i, 0 < t i ∧ 2 * t i < n := by
    intro i; fin_cases i <;> assumption
  have ut : ![(a : ZMod n), (b : ZMod n), (c : ZMod n), (d : ZMod n)] =
      fun i => (t i : ZMod n) := by
    funext i; fin_cases i <;> rfl
  have im : Finset.univ.image t = T := by
    rw [hT]; ext x
    simp [t, Fin.exists_fin_succ, eq_comm]
  have tinj : Function.Injective t := by
    have : (Finset.univ.image t).card = (Finset.univ : Finset (Fin 4)).card := by
      rw [im, four]; rfl
    exact fun i j h => Finset.card_image_iff.1 this (Finset.mem_coe.2 (Finset.mem_univ i))
      (Finset.mem_coe.2 (Finset.mem_univ j)) h
  have pos := NeZero.pos n
  have C : FourWalks.Chart ![(a : ZMod n), (b : ZMod n), (c : ZMod n), (d : ZMod n)] n
      (fun v : ℕ => (v : ZMod n)) (nx n (moves n a b c d)) :=
    { card := Nat.card_zmod n
      zero := Nat.cast_zero
      surj := fun x => ⟨x.val, ZMod.val_lt x, ZMod.natCast_rightInverse x⟩
      lt := fun _ _ => Nat.mod_lt _ pos
      next := nx_moves big ha hb hc hd }
  have := C.isHamiltonDecomposableInto (by omega)
    (by rw [ut]; exact fun i j h => tinj (cast_inj (ht i).2 (ht j).2 h))
    (fun i j h => by
      rw [ut] at h
      exact cast_ne_neg (ht i).1 (ht i).2 (ht j).2 (eq_neg_of_add_eq_zero_left h)) g
  unfold Ok
  convert this using 1
  ext x y
  have m : ∀ z : ZMod n, z ∈ Full n T ↔ (∃ i, (t i : ZMod n) = z) ∨ ∃ i, (t i : ZMod n) = -z := by
    intro z
    simp only [mem_full, ← im, Finset.exists_mem_image, Finset.mem_univ, true_and]
    rw [← exists_or]
    exact exists_congr fun i => or_congr eq_comm ⟨fun h => by rw [h, neg_neg],
      fun h => by rw [h, neg_neg]⟩
  simp only [circulantGraph, fromRel_adj, Finset.mem_coe, m, ut, Set.mem_range, neg_sub]
  tauto

/-! ### All choices of steps -/

/-- What the lists prove for the divisor `d`: some list serves all steps. -/
def Checked (n d : ℕ) : Prop := ∃ H, check n d H = true

theorem ok_of_checked [NeZero n] (small : 9 ≤ n) (big : n ≤ 128) {d : ℕ} (C : Checked n d) :
    ∀ (k : ℕ) (T : Finset ℕ), ∑ t ∈ T, t = k → Low n T → T.card = 4 → Reach n T → d ∈ T →
      (∀ t ∈ T, d ≤ Nat.gcd t n) → Ok n T := by
  obtain ⟨H, hH⟩ := C
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro T sum low four reach dT least
  -- the three other steps in order
  obtain ⟨x, y, z, xy, yz, e⟩ : ∃ x y z, x < y ∧ y < z ∧ T.erase d = {x, y, z} := by
    obtain ⟨x, y, z, h1, h2, h3, e⟩ :=
      Finset.card_eq_three.1 (show (T.erase d).card = 3 by rw [Finset.card_erase_of_mem dT, four])
    rcases lt_or_gt_of_ne h1 with a | a <;> rcases lt_or_gt_of_ne h2 with b | b <;>
      rcases lt_or_gt_of_ne h3 with c | c
    · exact ⟨x, y, z, a, c, e⟩
    · exact ⟨x, z, y, b, c, by rw [e, Finset.pair_comm]⟩
    · omega
    · exact ⟨z, x, y, b, a, by rw [e]; ext; simp; tauto⟩
    · exact ⟨y, x, z, a, b, by rw [e]; ext; simp; tauto⟩
    · omega
    · exact ⟨y, z, x, c, b, by rw [e]; ext; simp; tauto⟩
    · exact ⟨z, y, x, c, a, by rw [e]; ext; simp; tauto⟩
  have hT : T = {d, x, y, z} := by rw [← Finset.insert_erase dT, e]
  have mem : ∀ {t}, t ∈ ({x, y, z} : Finset ℕ) → t ∈ others n d := fun {t} ht => by
    rw [← e, Finset.mem_erase] at ht
    have h1 := low t ht.2
    have h2 := least t ht.2
    have h3 := Nat.gcd_le_left n h1.1
    simp only [others, List.mem_filter, List.mem_range, Bool.and_eq_true]
    exact ⟨by omega, ⟨Nat.blt_eq.mpr h1.2, Nat.blt_eq.mpr (by omega)⟩, Nat.ble_eq.mpr h2⟩
  rcases exists_of_check hH (mem (by simp)) (mem (by simp)) (mem (by simp)) xy yz with h | ⟨h, hh⟩
  · -- two pairs
    simp only [easy, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    rcases h with ((h | h) | h) | h
    · refine absurd (reach _ (Nat.gcd_dvd_right _ _) fun t ht => ?_) h
      rw [hT] at ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      refine (Nat.gcd_dvd_left _ _).trans ?_
      rcases ht with rfl | rfl | rfl | rfl
      · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
      · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
      · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
      · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
    · exact ok_of_pairs low four hT h.1 h.2
    · exact ok_of_pairs low four (by rw [hT]; ext; simp; tauto) h.1 h.2
    · exact ok_of_pairs low four (by rw [hT]; ext; simp; tauto) h.1 h.2
  · unfold serves at hh
    by_cases par : h % 2 = 0
    · -- a unit
      rw [par] at hh
      simp only [beq_self_eq_true, Bool.cond_true, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq] at hh
      obtain ⟨⟨hu, hd⟩, hs⟩ := hh
      have hs := Nat.blt_eq.mp hs
      have inj := injOn_times hu low
      have ns : d ∉ ({x, y, z} : Finset ℕ) := by rw [← e]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ns
      have sums : ∀ f : ℕ → ℕ, ∑ t ∈ T, f t = f d + f x + f y + f z := fun f => by
        rw [hT, Finset.sum_insert (by simpa using ns), Finset.sum_insert (by simp; omega),
          Finset.sum_insert (by simp; omega), Finset.sum_singleton]
        ring
      refine Ok.of_unit hu (ih _ ?_ _ rfl (low_times hu low) ?_ (reach_times hu reach) ?_ ?_)
      · rw [times, Finset.sum_image inj, sums, ← sum, sums fun t => t]
        exact hs
      · rw [times, Finset.card_image_of_injOn inj, four]
      · refine Finset.mem_image.2 ?_
        rcases hd with ((h | h) | h) | h
        exacts [⟨d, dT, h⟩, ⟨x, by simp [hT], h⟩, ⟨y, by simp [hT], h⟩, ⟨z, by simp [hT], h⟩]
      · intro t' ht'
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ht'
        rw [gcd_low hu]
        exact least t ht
    · rw [show (h % 2 == 0) = false by simpa using par] at hh
      exact ok_of_good small big low four hT hh

/-- What the kernel has to check for `n` notes. -/
def Settled (n : ℕ) : Prop := ∀ d, 1 < d → 2 * d < n → d ∣ n → Checked n d

theorem all_nil : ∀ d ∈ ([] : List ℕ), Checked n d := fun _ h => absurd h List.not_mem_nil

theorem all_cons {d : ℕ} {L : List ℕ} (h : Checked n d) (H : ∀ d ∈ L, Checked n d) :
    ∀ d' ∈ d :: L, Checked n d' := List.forall_mem_cons.2 ⟨h, H⟩

theorem settled_of {L : List ℕ} (h : (List.range n).all (fun d => Nat.ble d 1 ||
    Nat.ble n (2 * d) || n % d != 0 || L.contains d) = true) (C : ∀ d ∈ L, Checked n d) :
    Settled n := fun d h1 h2 h3 => by
  have h := List.all_eq_true.1 h d (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, Nat.ble_eq, bne_iff_ne, List.contains_iff_mem] at h
  rcases h with ((h | h) | h) | h
  · omega
  · omega
  · exact absurd (Nat.mod_eq_zero_of_dvd h3) h
  · exact C d h

/-- **A unit brings a step to its greatest common divisor with `n`.** -/
theorem exists_unit_low [NeZero n] {T : Finset ℕ} (low : Low n T) {t : ℕ} (ht : t ∈ T) :
    ∃ u, Nat.Coprime u n ∧ ClockSquares.low n (u * t) = Nat.gcd t n := by
  obtain ⟨d, hd, v, hv⟩ : ∃ d, d ∣ n ∧ ∃ v : (ZMod n)ˣ, (t : ZMod n) = v * (d : ZMod n) := by
    obtain ⟨d, hd, w, hw, e⟩ := ZMod.eq_unit_mul_divisor (t : ZMod n)
    exact ⟨d, hd, hw.unit, e⟩
  have e : ((v⁻¹ : (ZMod n)ˣ) : ZMod n) * t = d := by rw [hv, Units.inv_mul_cancel_left]
  have hu := ZMod.val_coe_unit_coprime v⁻¹
  refine ⟨_, hu, ?_⟩
  obtain ⟨m0, m1⟩ := low_times hu low _ (Finset.mem_image_of_mem _ ht)
  have g := gcd_low hu t
  have c := low_cast (n := n) (((v⁻¹ : (ZMod n)ˣ) : ZMod n).val * t)
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, e] at c
  set m := ClockSquares.low n (((v⁻¹ : (ZMod n)ˣ) : ZMod n).val * t)
  have d1 := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  have dn' : d ≠ n := fun h => by
    rw [h, ZMod.natCast_self, neg_zero, or_self] at c
    have := Nat.le_of_dvd m0 ((ZMod.natCast_eq_zero_iff _ _).1 c)
    omega
  have d2 : 2 * d ≤ n := by
    obtain ⟨j, hj⟩ := hd
    have : j ≠ 0 := by rintro rfl; omega
    have : j ≠ 1 := by rintro rfl; omega
    rw [hj, mul_comm]
    exact Nat.mul_le_mul_left d (by omega)
  have md : m = d := by
    rcases c with c | c
    · rw [ZMod.natCast_eq_natCast_iff'] at c
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at c
    · have c : ((m + d : ℕ) : ZMod n) = 0 := by push_cast; exact eq_neg_iff_add_eq_zero.1 c
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 c)
      omega
  rw [← g, md, Nat.gcd_eq_left hd]

theorem ok_of_settled [NeZero n] (small : 9 ≤ n) (big : n ≤ 128) (C : Settled n) {T : Finset ℕ}
    (low : Low n T) (four : T.card = 4) (reach : Reach n T) : Ok n T := by
  obtain ⟨t, ht, least⟩ := T.exists_min_image (fun t => Nat.gcd t n)
    (Finset.card_pos.1 (by omega))
  have h := low t ht
  by_cases one : Nat.gcd t n = 1
  · exact EightSteps.isHamiltonDecomposableInto_of_generator (by rw [card_full low, four])
      (zero_notMem_full low) neg_mem_full (mem_full.2 ⟨t, ht, Or.inl rfl⟩) (by
        rw [AddSubgroup.zmultiples_eq_closure]
        exact closure_eq_top (a := t) (b := t) (by rwa [Nat.gcd_self]) rfl rfl)
  have dn := Nat.gcd_dvd_right t n
  have d0 := Nat.gcd_pos_of_pos_left n h.1
  have dlt := Nat.le_of_dvd h.1 (Nat.gcd_dvd_left t n)
  obtain ⟨u, hu, e⟩ := exists_unit_low low ht
  refine Ok.of_unit hu (ok_of_checked small big (C _ (by omega) (by omega) dn) _ _ rfl
    (low_times hu low) ?_ (reach_times hu reach) (Finset.mem_image.2 ⟨t, ht, e⟩) ?_)
  · rw [times, Finset.card_image_of_injOn (injOn_times hu low), four]
  · intro t' ht'
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht'
    rw [gcd_low hu]
    exact least s hs

/-! ### From eight neighbours to four numbers -/

/-- **Eight neighbours on a note clock whose lists the kernel has checked.** Every choice of eight
neighbours of 0, closed under opposites, that reaches all notes: the graph splits into four
Hamilton cycles. -/
theorem Settled.isHamiltonDecomposableInto [NeZero n] (C : Settled n) (big : n ≤ 128)
    {S : Finset (ZMod n)} (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set (ZMod n)) = ⊤) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set (ZMod n))) 4 := by
  have small : 9 ≤ n := by
    have := Finset.card_lt_univ_of_notMem zero
    rw [ZMod.card] at this
    omega
  let T : Finset ℕ := (Finset.range n).filter fun t => 0 < t ∧ 2 * t < n ∧ (t : ZMod n) ∈ S
  have low : Low n T := fun t ht => by
    have := (Finset.mem_filter.1 ht).2
    exact ⟨this.1, this.2.1⟩
  have sub : Full n T ⊆ S := fun x hx => by
    obtain ⟨t, ht, h⟩ := mem_full.1 hx
    have h1 := (Finset.mem_filter.1 ht).2.2.2
    rcases h with rfl | rfl
    exacts [h1, neg _ h1]
  -- a step that is not in `T`, nor its opposite, is half of the note clock
  have half : ∀ x ∈ S, x ∉ Full n T → 2 * x.val = n := fun x hx h => by
    have h1 := ZMod.val_lt x
    have h2 : x.val ≠ 0 := fun h => zero (by rwa [(ZMod.val_eq_zero x).1 h] at hx)
    have c := ZMod.natCast_rightInverse x
    by_contra h3
    refine h ?_
    rcases lt_or_gt_of_ne h3 with h3 | h3
    · exact mem_full.2 ⟨x.val, Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, by omega, h3,
        by rwa [c]⟩, Or.inl c.symm⟩
    · have c' : ((n - x.val : ℕ) : ZMod n) = -x := by
        rw [Nat.cast_sub h1.le, ZMod.natCast_self, zero_sub, c]
      exact mem_full.2 ⟨n - x.val, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega,
        by omega, by rw [c']; exact neg _ hx⟩, Or.inr (by rw [c', neg_neg])⟩
  have le : (S \ Full n T).card ≤ 1 := Finset.card_le_one.2 fun x hx y hy => by
    have h1 := half x (Finset.mem_sdiff.1 hx).1 (Finset.mem_sdiff.1 hx).2
    have h2 := half y (Finset.mem_sdiff.1 hy).1 (Finset.mem_sdiff.1 hy).2
    exact ZMod.val_injective n (by omega)
  have sum := Finset.card_sdiff_add_card_eq_card sub
  have two := card_full low
  have full : Full n T = S := Finset.eq_of_subset_of_card_le sub (by omega)
  have ok := ok_of_settled small big C low (by omega) fun k kn h => by
    -- all steps are in the kernel of the map to the note clock of `k` notes
    have : AddSubgroup.closure (S : Set (ZMod n)) ≤ (ZMod.castHom kn (ZMod k)).toAddMonoidHom.ker :=
      (AddSubgroup.closure_le _).2 fun x hx => by
        rw [← full] at hx
        obtain ⟨t, ht, h'⟩ := mem_full.1 (Finset.mem_coe.1 hx)
        have z : ((t : ℕ) : ZMod k) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (h t ht)
        change (ZMod.castHom kn (ZMod k)) x = 0
        rcases h' with rfl | rfl
        · rw [map_natCast, z]
        · rw [map_neg, map_natCast, z, neg_zero]
    rw [gen] at this
    have := this (AddSubgroup.mem_top (1 : ZMod n))
    change (ZMod.castHom kn (ZMod k)) 1 = 0 at this
    rw [map_one] at this
    have : ((1 : ℕ) : ZMod k) = 0 := by rw [Nat.cast_one, this]
    exact Nat.dvd_one.1 ((ZMod.natCast_eq_zero_iff _ _).1 this)
  rw [Ok, full] at ok
  exact ok

end ClockSquares
