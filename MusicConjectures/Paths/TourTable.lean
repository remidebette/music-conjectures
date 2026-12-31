module

public import MusicConjectures.Paths.StepIndices

/-!
# Eight neighbours on a note clock: four steps with few tours

`Four.of_few_tours`: a note clock of more than 1 440 notes, and four steps with 53 tours or fewer
each. The graph splits into four Hamilton cycles. This is a part of `LargeNoteClocks.lean`.

The conditions of the theorems in `StepIndices.lean` are written with the numbers of tours `a`, `b`,
`c`, `d` and the number of notes, and they still hold if there are more notes. So it is enough to
check them for the least multiple of the four numbers above 1 440. That is a finite table, which the
kernel checks. Two more conditions, `far` and `small`, are used for that least multiple only; then
the others are checked for the next multiple.

* Two steps without a common divisor carry the two others (`pair`), in nearly every case.
* If no two do, the three last steps leave layers that are long enough (`lone`).
* Otherwise one step fills the layers alone, or two steps have the same tours (`rest`). This happens
  a few hundred times. Example: 52, 51, 51 and 51 tours, for the steps 52, 51, 2703 and 5355 on
  10 608 notes.
-/

@[expose] public section

namespace EightSteps
namespace TourTable

/-- Two steps with at most `s` tours that generate the group carry two others, with at most `t`
tours. The two others leave `M` classes, in `m` rows of `r`. -/
def carry (N M m r s t : ℕ) : Bool :=
  (Nat.ble r 2 || Nat.ble ((3 * (bif Nat.beq m 1 then 2 * s else s) + 29) * M) N) &&
    (Nat.beq (r % 2) 1 ||
      Nat.ble ((4 * (bif Nat.beq m 1 then 2 * s else s) + 9) * M + 4 * t) N) &&
    (Nat.ble m 2 || Nat.ble ((6 * s + 24 * r + 29) * m) N) &&
    (Nat.beq (m % 2) 1 || Nat.ble ((8 * s + 24 * r + 9) * m + 4 * t) N)

/-- The first steps, with `a` and `b` tours, carry the two others: `of_pair`. Here `b ≤ a` and
`d ≤ c`. The rows are those of one or of the other. -/
def pair (N a b c d : ℕ) : Bool :=
  Nat.beq (a.gcd b) 1 &&
    (carry N (c.gcd d) ((c.gcd d).gcd a) (c.gcd d / (c.gcd d).gcd a) a c ||
      carry N (c.gcd d) ((c.gcd d).gcd b) (c.gcd d / (c.gcd d).gcd b) a c)

/-- One of three numbers is even. -/
def half (y z w : ℕ) : Bool := Nat.beq (y % 2) 0 || Nat.beq (z % 2) 0 || Nat.beq (w % 2) 0

/-- A number of gaps for three cycles, for `x` tours over `M` layers. -/
def gaps (x M : ℕ) : ℕ :=
  min (M - 3) ((x - 8) / 3) - (M - min (M - 3) ((x - 8) / 3) + 1) % 2

/-- The step with `x` tours, over `M` layers, with `g` gaps: `of_rounds`. -/
def rounds (N x M g : ℕ) : Bool :=
  Nat.ble 1 g && Nat.ble (g + 3) M && Nat.beq ((M - g) % 2) 1 && Nat.ble (3 * g + 8) x &&
    (Nat.ble ((6 * x + 17) * M) (N + 18 * g * M) ||
      Nat.beq ((x - 3 * g) % 2) 1 && Nat.ble ((6 * x + 11) * M) (N + 18 * g * M))

/-- At most one of three numbers is a multiple of `x`. -/
def oneMultiple (x y z w : ℕ) : Bool :=
  Nat.ble 1 (y % x) && Nat.ble 1 (z % x) || Nat.ble 1 (y % x) && Nat.ble 1 (w % x) ||
    Nat.ble 1 (z % x) && Nat.ble 1 (w % x)

/-- The step with `x` tours, 25 or more, over `M` short layers: `of_short`. -/
def short (N x M : ℕ) : Bool :=
  Nat.ble 25 x && Nat.ble 5 M && Nat.ble (29 * M) N && (Nat.ble 13 M || Nat.ble (65 * M) N)

/-- The step with `x` tours, over the `M` layers that the three others leave: `of_hasRoom`,
`of_rounds`, `of_short`, `of_longLayers`, `of_fewToursEvenLayers` or `of_evenTours`. -/
def lone (N x y z w M : ℕ) : Bool :=
  (Nat.beq (x % 2) 1 || half y z w) && (
    (Nat.ble (29 * M) N && (Nat.ble (x + 3) M || Nat.beq (M % 2) 1 && Nat.ble (x + 1) M ||
        Nat.ble 14 x && Nat.ble (x + 27) (3 * M)) && Nat.ble 2 x) ||
      rounds N x M (gaps x M) ||
      (Nat.ble 1 (y % x) && Nat.ble 1 (z % x) && Nat.ble 1 (w % x) && short N x M) ||
      bif Nat.beq (x % 2) 1 then
        (Nat.beq (M % 2) 1 && Nat.ble 3 M && Nat.ble 3 x && Nat.ble ((6 * x + 11) * M) N &&
          Nat.ble ((2 * x + 27) * M) N) ||
        (Nat.beq (M % 2) 0 && Nat.ble 4 M && Nat.ble 11 x && Nat.ble (6 * x * M) N) ||
        (Nat.beq (M % 2) 0 && Nat.ble 4 M && Nat.ble 5 x && Nat.ble (6 * x * M) N &&
          Nat.ble (41 * M) N && oneMultiple x y z w)
      else
        (Nat.beq (M % 2) 1 && Nat.ble 5 M && Nat.ble 4 x && Nat.ble ((6 * x + 5) * M) N &&
          Nat.ble ((2 * x + 25) * M) N) ||
        (Nat.beq (M % 2) 1 && Nat.ble 3 M && Nat.ble 4 x && Nat.ble ((6 * x + 17) * M) N))

/-- The step with `a` tours, over the `b` layers of a step that fills them alone, as the two last
steps do together: `of_fillsLong`. -/
def fillsLong (N a b c d : ℕ) : Bool :=
  Nat.beq (c.gcd d) b && Nat.ble 3 a && Nat.ble 2 b && Nat.ble (5 * a * b) N &&
    (Nat.beq b 2 || Nat.ble ((3 * a + 26) * b) N)

/-- The step with `x` tours, over the `e` layers of a step that fills them alone, as the two last
steps, with `p` and `q` tours, do together: `of_filled`. -/
def filled (N x p q e : ℕ) : Bool :=
  Nat.beq (p.gcd q) e && Nat.ble 1 (p % x) && Nat.ble 1 (q % x) && Nat.ble 1 (2 * e % x) &&
    (Nat.ble 5 e && Nat.ble (65 * e) N || Nat.ble 11 e && Nat.ble (29 * e) N) &&
    (Nat.ble 25 x || Nat.beq (x % 2) 0 && Nat.ble 16 x && Nat.beq p e && Nat.beq q e ||
      Nat.ble 1 (2 * p % x) && Nat.ble 1 (2 * q % x) &&
        (Nat.ble 20 x || Nat.ble 17 x && !Nat.beq (p.gcd x) (q.gcd x)))

/-- The other cases, for `a ≥ b ≥ c ≥ d`: `of_fillsLong`, `of_filled`, `of_fills`, `of_twins` and
`of_half`. -/
def rest (N a b c d : ℕ) : Bool :=
  fillsLong N a b c d || filled N a b c d || filled N b a c d ||
    (Nat.beq (d % 2) 0 && Nat.beq b c && Nat.beq (a % b) 0 && Nat.ble (d + 1) b &&
      Nat.ble (29 * b) N) ||
    (Nat.beq a b && Nat.ble 3 a && Nat.ble 1 (2 * c % a) && Nat.ble 1 (2 * d % a)) ||
    (Nat.beq b c && Nat.ble 3 b && Nat.ble 1 (2 * a % b) && Nat.ble 1 (2 * d % b)) ||
    (Nat.beq c d && Nat.ble 3 c && Nat.ble 1 (2 * a % c) && Nat.ble 1 (2 * b % c)) ||
    (Nat.beq b (2 * c) && Nat.ble 9 c && Nat.ble (10 * c) N && Nat.ble 1 (2 * a % c) &&
      Nat.ble 1 (2 * d % c)) ||
    (Nat.beq a (2 * c) && Nat.ble 9 c && Nat.ble (10 * c) N && Nat.ble 1 (2 * b % c) &&
      Nat.ble 1 (2 * d % c))

/-- One of the theorems applies, for `N` notes or more. -/
def settled (N a b c d : ℕ) : Bool :=
  pair N a b c d || pair N a c b d || pair N a d b c || pair N b c a d || pair N b d a c ||
    pair N c d a b || lone N a b c d (b.gcd (c.gcd d)) || lone N b a c d (a.gcd (c.gcd d)) ||
    lone N c a b d (a.gcd (b.gcd d)) || lone N d a b c (a.gcd (b.gcd c)) || rest N a b c d

/-- The step with `a` tours, 45 or more and at least 17 more than its order `N / a`: `of_far`. This
is for `N` notes only, and not for more. -/
def far (N a b c d : ℕ) : Bool :=
  Nat.ble 45 a && Nat.ble (N / a + 17) a && Nat.ble 1 (2 * b % a) && Nat.ble 1 (2 * c % a) &&
    Nat.ble 1 (2 * d % a) &&
    (!Nat.beq a (4 * b.gcd a) || !Nat.beq (b.gcd a) (c.gcd a) && !Nat.beq (b.gcd a) (d.gcd a)) &&
    (!Nat.beq a (4 * c.gcd a) || !Nat.beq (c.gcd a) (d.gcd a))

/-- The step with `d` tours, over the `M` layers of the three others, of 28 notes or fewer:
`of_small`. This is for at most `N` notes, and not for more. -/
def small (N d M : ℕ) : Bool := Nat.ble 2 M && Nat.ble N (28 * M) && Nat.ble (d + 2) (3 * M)

/-- The least multiple of `l` above 1 440. -/
def size (l : ℕ) : ℕ := l * (1440 / l + 1)

/-- `f` holds from 2 to `n + 1`. -/
def below (f : ℕ → Bool) (n : ℕ) : Bool := Nat.rec true (fun k ih => f (k + 2) && ih) n

/-- One of the theorems applies for `N` notes, the least multiple of `l` above 1 440, and for all
the other multiples of `l` above it. -/
def multiples (l a b c d : ℕ) : Bool :=
  settled (size l) a b c d || (far (size l) a b c d || small (size l) d (a.gcd (b.gcd c))) &&
    settled (size l + l) a b c d

/-- The table for the first number of tours `a`. -/
def row (a : ℕ) : Bool :=
  below (fun b => below (fun c => below (fun d =>
    !Nat.beq ((a.gcd b).gcd (c.gcd d)) 1 || multiples ((a.lcm b).lcm (c.lcm d)) a b c d)
      (c - 1)) (b - 1)) (a - 1)

theorem below_iff {f : ℕ → Bool} {n : ℕ} :
    below f n = true ↔ ∀ k, 2 ≤ k → k ≤ n + 1 → f k = true := by
  induction n with
  | zero => exact ⟨fun _ k h h' => by omega, fun _ => rfl⟩
  | succ n ih =>
    change (f (n + 2) && below f n) = true ↔ _
    rw [Bool.and_eq_true, ih]
    refine ⟨fun h k h1 h2 => ?_, fun h => ⟨h _ (by omega) le_rfl, fun k h1 h2 => h k h1 (by omega)⟩⟩
    rcases Nat.lt_or_ge k (n + 2) with h3 | h3
    · exact h.2 k h1 (by omega)
    · rw [show k = n + 2 by omega]; exact h.1

theorem size_le {l n : ℕ} (h : l ∣ n) (large : 1440 < n) : size l ≤ n := by
  obtain ⟨k, rfl⟩ := h
  have l0 : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; omega)
  exact Nat.mul_le_mul_left l ((Nat.div_lt_iff_lt_mul l0).2 (by linarith))

/-- The next multiple. -/
theorem size_add_le {l n : ℕ} (h : l ∣ n) (large : 1440 < n) (ne : n ≠ size l) :
    size l + l ≤ n := by
  have le := size_le h large
  have hs : l ∣ size l := dvd_mul_right _ _
  have := Nat.le_of_dvd (by omega) (Nat.dvd_sub h hs)
  omega

theorem half_iff {y z w : ℕ} : half y z w = true ↔ Even y ∨ Even z ∨ Even w := by
  simp only [half, Bool.or_eq_true, Nat.beq_eq, Nat.even_iff, or_assoc]

/-- For any three others that suit the parity of `x`: the step with `x` tours, over `M` layers. -/
def wide (N x M : ℕ) : Bool := lone N x 0 0 0 M

set_option maxRecDepth 4000 in
/-- The table for at most 53 tours, over 14 to 26 layers. -/
theorem table_wide : below (fun M => Nat.ble M 13 || below (fun x => !Nat.beq (x.gcd M) 1 ||
    wide (size (x * M)) x M || short (size (x * M)) x M) 52) 25 = true := by decide +kernel

/-- The table for the first numbers of tours from `l` to `h - 1`. In parts, so that the kernel needs
less memory. -/
def part (l h : ℕ) : Bool := below (fun a => Nat.ble (a + 1) l || Nat.ble h a || row a) 52

set_option maxRecDepth 4000 in
private theorem table_2 : part 2 30 = true := by decide +kernel

set_option maxRecDepth 4000 in
private theorem table_30 : part 30 37 = true := by decide +kernel

set_option maxRecDepth 4000 in
private theorem table_37 : part 37 42 = true := by decide +kernel

set_option maxRecDepth 4000 in
private theorem table_42 : part 42 46 = true := by decide +kernel

set_option maxRecDepth 4000 in
private theorem table_46 : part 46 50 = true := by decide +kernel

set_option maxRecDepth 4000 in
private theorem table_50 : part 50 54 = true := by decide +kernel

theorem row_of_part {l h a : ℕ} (t : part l h = true) (h2 : 2 ≤ a) (h53 : a ≤ 53) (la : l ≤ a)
    (ah : a < h) : row a = true := by
  have t := below_iff.1 t a h2 (by omega)
  rw [Bool.or_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq] at t
  exact t.resolve_left (by omega)

/-- **The table**: the kernel checks it. -/
theorem table {a : ℕ} (h2 : 2 ≤ a) (h53 : a ≤ 53) : row a = true := by
  rcases Nat.lt_or_ge a 30 with h | h30
  · exact row_of_part table_2 h2 h53 (by omega) h
  rcases Nat.lt_or_ge a 37 with h | h37
  · exact row_of_part table_30 h2 h53 (by omega) h
  rcases Nat.lt_or_ge a 42 with h | h42
  · exact row_of_part table_37 h2 h53 (by omega) h
  rcases Nat.lt_or_ge a 46 with h | h46
  · exact row_of_part table_42 h2 h53 (by omega) h
  rcases Nat.lt_or_ge a 50 with h | h50
  · exact row_of_part table_46 h2 h53 (by omega) h
  exact row_of_part table_50 h2 h53 h50 (by omega)

end TourTable

namespace Four
open TourTable
variable {A : Type*} [AddCommGroup A] [Finite A] [IsAddCyclic A] {S : Finset A} {a b c d : A}

theorem of_carry_true (h : Four S a b c d) {N : ℕ} (le : N ≤ Nat.card A)
    (gen : (ix a).gcd (ix b) = 1) {s t : ℕ} (sa : ix a ≤ s) (sb : ix b ≤ s) (tc : ix c ≤ t)
    (td : ix d ≤ t) (z : carry N ((ix c).gcd (ix d)) (((ix c).gcd (ix d)).gcd (ix a))
      ((ix c).gcd (ix d) / ((ix c).gcd (ix d)).gcd (ix a)) s t = true) : Goal S := by
  simp only [carry, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at z
  have w : ∀ m, (bif Nat.beq m 1 then 2 * s else s) = if m = 1 then 2 * s else s := fun m => by
    by_cases e : m = 1
    · subst e; rfl
    · rw [ite_eq_right e, Bool.eq_false_iff.2 fun h => e (Nat.eq_of_beq_eq_true h)]; rfl
  rw [w] at z
  obtain ⟨⟨⟨z1, z2⟩, z3⟩, z4⟩ := z
  exact h.of_pair gen rfl rfl (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)) sa sb tc td
    (z1.imp_right (·.trans le)) (z2.imp_right (·.trans le)) (z3.imp_right (·.trans le))
    (z4.imp_right (·.trans le))

theorem of_pair_true (h : Four S a b c d) {N : ℕ} (le : N ≤ Nat.card A) (ab : ix b ≤ ix a)
    (cd : ix d ≤ ix c) (t : pair N (ix a) (ix b) (ix c) (ix d) = true) : Goal S := by
  simp only [pair, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at t
  rcases t.2 with z | z
  · exact h.of_carry_true le t.1 le_rfl ab le_rfl cd z
  · exact h.swap.of_carry_true le (by rw [Nat.gcd_comm]; exact t.1) ab le_rfl le_rfl cd z

/-- `a` has 25 tours or more, over short layers. -/
theorem of_short_true (h : Four S a b c d) {N M : ℕ} (le : N ≤ Nat.card A)
    (hM : (ix b).gcd ((ix c).gcd (ix d)) = M)
    (parity : Odd (ix a) ∨ Even (ix b) ∨ Even (ix c) ∨ Even (ix d)) (nb : ¬ ix a ∣ ix b)
    (nc : ¬ ix a ∣ ix c) (nd : ¬ ix a ∣ ix d) (t : short N (ix a) M = true) : Goal S := by
  simp only [short, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at t
  obtain ⟨⟨⟨n25, g5⟩, s29⟩, s65⟩ := t
  have s65 : 13 ≤ M ∨ 65 * M ≤ Nat.card A := s65.imp_right (·.trans le)
  refine h.of_short hM (s29.trans le) ?_ (Or.inl n25) nb nc nd
  rcases Nat.even_or_odd (ix a) with even | odd
  · have og : Odd M := Nat.not_even_iff_odd.1 fun eg => by
      have all := h.gcd_eq
      rw [hM] at all
      have := Nat.dvd_gcd even.two_dvd eg.two_dvd
      rw [all] at this
      omega
    exact Or.inr (Or.inr ⟨even, og, by omega, g5, s65.imp_left fun h => ⟨by omega, h⟩,
      parity.resolve_left (Nat.not_odd_iff_even.2 even)⟩)
  · rcases Nat.even_or_odd M with ⟨w, hw⟩ | og
    · exact Or.inr (Or.inl ⟨odd, ⟨w, hw⟩, by omega, by omega, s65.imp_left fun h => by omega⟩)
    · exact Or.inl ⟨odd, og, by omega, g5, s65.imp_left fun h => by omega⟩

theorem of_lone_true (h : Four S a b c d) {N M : ℕ} (le : N ≤ Nat.card A)
    (hM : (ix b).gcd ((ix c).gcd (ix d)) = M)
    (t : lone N (ix a) (ix b) (ix c) (ix d) M = true) : Goal S := by
  have dv : ∀ {k}, 1 ≤ k % ix a → ¬ ix a ∣ k := fun h1 h2 => by
    rw [Nat.dvd_iff_mod_eq_zero.1 h2] at h1; omega
  simp only [lone, rounds, oneMultiple, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq,
    half_iff] at t
  obtain ⟨hf, ((t | t) | t) | t⟩ := t
  · exact h.of_hasRoom hM (by omega) (t.1.1.trans le) (by rw [Nat.odd_iff]; omega)
      (hf.imp_left Nat.odd_iff.2)
  · obtain ⟨⟨⟨⟨g1, g3⟩, odd⟩, many⟩, size⟩ := t
    have odd := Nat.odd_iff.2 odd
    have size := size.imp (·.trans (Nat.add_le_add_right le _))
      (And.imp Nat.odd_iff.2 (·.trans (Nat.add_le_add_right le _)))
    rcases hf with hf | hf | hf | hf
    · exact h.of_rounds hM g1 g3 odd many size (Or.inl (Nat.odd_iff.2 hf))
    · exact h.of_rounds hM g1 g3 odd many size (Or.inr hf)
    · exact h.swap'.of_rounds (by rw [← hM, Nat.gcd_left_comm]) g1 g3 odd many size (Or.inr hf)
    · exact h.swap''.swap'.of_rounds (by rw [← hM, Nat.gcd_comm, Nat.gcd_assoc]) g1 g3 odd many
        size (Or.inr hf)
  · obtain ⟨⟨⟨n1, n2⟩, n3⟩, t⟩ := t
    exact h.of_short_true le hM (hf.imp_left Nat.odd_iff.2) (dv n1) (dv n2) (dv n3) t
  rcases Nat.mod_two_eq_zero_or_one (ix a) with e | e
  · have hf := hf.resolve_left (by omega)
    simp only [e, show Nat.beq 0 1 = false from rfl, Bool.cond_false, Bool.and_eq_true,
      Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at t
    rcases t with t | t
    · obtain ⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩ := t
      exact h.of_longLayers hM (Or.inr (Or.inr
        ⟨Nat.even_iff.2 e, Nat.odd_iff.2 t1, t2, t3, hf, t4.trans le, t5.trans le⟩))
    · obtain ⟨⟨⟨t1, t2⟩, t3⟩, t4⟩ := t
      exact h.of_evenTours hM (Nat.even_iff.2 e) t3 (Nat.odd_iff.2 t1) t2 hf (t4.trans le)
  · simp only [e, show Nat.beq 1 1 = true from rfl, Bool.cond_true, Bool.and_eq_true,
      Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at t
    rcases t with (t | t) | t
    · obtain ⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩ := t
      exact h.of_longLayers hM
        (Or.inl ⟨Nat.odd_iff.2 e, Nat.odd_iff.2 t1, t2, t3, t4.trans le, t5.trans le⟩)
    · obtain ⟨⟨⟨t1, t2⟩, t3⟩, t4⟩ := t
      exact h.of_longLayers hM
        (Or.inr (Or.inl ⟨Nat.odd_iff.2 e, Nat.even_iff.2 t1, t2, t3, t4.trans le⟩))
    · obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := t
      refine h.of_fewToursEvenLayers hM (Nat.odd_iff.2 e) t3 (Nat.even_iff.2 t1) t2 (t4.trans le)
        (t5.trans le) ?_
      rcases t6 with (t6 | t6) | t6
      exacts [Or.inl ⟨dv t6.1, dv t6.2⟩, Or.inr (Or.inl ⟨dv t6.1, dv t6.2⟩),
        Or.inr (Or.inr ⟨dv t6.1, dv t6.2⟩)]

theorem of_wide_true (h : Four S a b c d) {N M : ℕ} (le : N ≤ Nat.card A)
    (hM : (ix b).gcd ((ix c).gcd (ix d)) = M) (parity : Odd (ix a) ∨ Even (ix b))
    (t : wide N (ix a) M = true) : Goal S := by
  refine h.of_lone_true le hM ?_
  have z : half 0 0 0 = true := rfl
  have n : Nat.ble 1 (0 % ix a) = false := by rw [Nat.zero_mod]; rfl
  have hf : (Nat.beq (ix a % 2) 1 || half (ix b) (ix c) (ix d)) = true := by
    rw [Bool.or_eq_true, Nat.beq_eq, half_iff]
    exact parity.imp Nat.odd_iff.1 Or.inl
  rw [wide, lone, z, oneMultiple, n] at t
  rw [lone, hf]
  simp only [Bool.or_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_false] at t ⊢
  simp only [Bool.or_eq_true] at t ⊢
  refine t.imp Or.inl fun t => ?_
  generalize Nat.beq (ix a % 2) 1 = k at t ⊢
  cases k
  · exact t
  · exact (Bool.or_eq_true _ _).mpr (Or.inl t)

theorem of_fillsLong_true (h : Four S a b c d) {N : ℕ} (le : N ≤ Nat.card A)
    (t : TourTable.fillsLong N (ix a) (ix b) (ix c) (ix d) = true) : Goal S := by
  simp only [TourTable.fillsLong, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at t
  obtain ⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩ := t
  exact h.of_fillsLong t2 t1 t3 (t4.trans le) (t5.imp_right (·.trans le))

theorem of_filled_true (h : Four S a b c d) {N : ℕ} (le : N ≤ Nat.card A)
    (t : TourTable.filled N (ix a) (ix b) (ix c) (ix d) = true) : Goal S := by
  have dv : ∀ {k n}, 1 ≤ k % n → ¬ n ∣ k := fun h1 h2 => by
    rw [Nat.dvd_iff_mod_eq_zero.1 h2] at h1; omega
  simp only [TourTable.filled, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq,
    Nat.ble_eq] at t
  obtain ⟨⟨⟨⟨⟨fill, nb⟩, nc⟩, d2⟩, size⟩, many⟩ := t
  have size : 65 * ix d ≤ Nat.card A ∧ 5 ≤ ix d ∨ 29 * ix d ≤ Nat.card A ∧ 11 ≤ ix d :=
    size.imp (fun h => ⟨h.2.trans le, h.1⟩) fun h => ⟨h.2.trans le, h.1⟩
  have h := h.swap''.swap'
  rcases many with (n25 | ⟨⟨⟨even, n16⟩, hb⟩, hc⟩) | ⟨⟨b2, c2⟩, n20 | ⟨n17, apart⟩⟩
  · exact h.of_filled (Or.inl (by omega)) fill size (dv d2)
      (Or.inr ⟨⟨dv nb, dv nc⟩, Or.inl n25⟩)
  · -- an even number of tours, so an odd number of layers
    have odd : Odd (ix d) := Nat.not_even_iff_odd.1 fun evend => by
      have h2 := Nat.dvd_gcd (Nat.even_iff.2 even).two_dvd (Nat.dvd_gcd evend.two_dvd
        (Nat.dvd_gcd (hb.symm ▸ evend.two_dvd) (hc.symm ▸ evend.two_dvd)))
      rw [h.gcd_eq] at h2
      omega
    exact h.of_filled (Or.inr ⟨by omega, odd⟩) fill size (dv d2)
      (Or.inl ⟨⟨dv (hb.symm ▸ d2), dv (hc.symm ▸ d2)⟩, Or.inl ⟨hb, hc⟩⟩)
  · exact h.of_filled (Or.inl (by omega)) fill size (dv d2)
      (Or.inr ⟨⟨dv nb, dv nc⟩, Or.inr (Or.inr ⟨n20, dv b2, dv c2⟩)⟩)
  · exact h.of_filled (Or.inl n17) fill size (dv d2) (Or.inl ⟨⟨dv b2, dv c2⟩, Or.inr fun e =>
      Bool.eq_false_iff.1 apart (by rw [Nat.beq_eq]; exact e)⟩)

theorem of_rest_true (h : Four S a b c d) {N : ℕ} (le : N ≤ Nat.card A)
    (t : TourTable.rest N (ix a) (ix b) (ix c) (ix d) = true) : Goal S := by
  have dv : ∀ {k n}, 1 ≤ k % n → ¬ n ∣ k := fun h1 h2 => by
    rw [Nat.dvd_iff_mod_eq_zero.1 h2] at h1; omega
  simp only [TourTable.rest, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at t
  obtain (((((((t | t) | t) | t) | t) | t) | t) | t) | t := t
  · exact h.of_fillsLong_true le t
  · exact h.of_filled_true le t
  · exact h.swap.of_filled_true le t
  · obtain ⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩ := t
    exact h.last.swap'.swap''.of_fills (Nat.even_iff.2 t1) t2.symm (Nat.dvd_of_mod_eq_zero t3) t4
      (t5.trans le)
  · obtain ⟨⟨⟨t1, t2⟩, t3⟩, t4⟩ := t
    exact h.of_twins t1 t2 (dv t3) (dv t4)
  · obtain ⟨⟨⟨t1, t2⟩, t3⟩, t4⟩ := t
    exact h.swap.swap'.of_twins t1 t2 (dv t3) (dv t4)
  · obtain ⟨⟨⟨t1, t2⟩, t3⟩, t4⟩ := t
    exact h.last.last.of_twins t1 t2 (dv t3) (dv t4)
  · obtain ⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩ := t
    exact h.swap'.swap.swap'.of_half t1 t2 (t3.trans le) (dv t4) (dv t5)
  · obtain ⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩ := t
    exact h.swap'.swap.of_half t1 t2 (t3.trans le) (dv t4) (dv t5)

theorem of_far_true (h : Four S a b c d) (b1 : ix b ≠ 1) (c1 : ix c ≠ 1)
    (t : far (Nat.card A) (ix a) (ix b) (ix c) (ix d) = true) : Goal S := by
  have dv : ∀ {k n}, 1 ≤ k % n → ¬ n ∣ k := fun h1 h2 => by
    rw [Nat.dvd_iff_mod_eq_zero.1 h2] at h1; omega
  have hm : Nat.card A / ix a = addOrderOf a := by
    rw [← ix_mul_order a, Nat.mul_div_cancel_left _ (ix_pos a)]
  simp only [far, hm, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq] at t
  obtain ⟨⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩ := t
  have ne : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e =>
    Bool.eq_false_iff.1 h (by rw [Nat.beq_eq]; exact e)
  exact h.of_far (.of_add ((order_le_iff a 3).2 h.three_le) t1 t2) (by omega) b1 c1 (dv t3)
    (dv t4) (dv t5) (fun s => t6.elim ne fun e => absurd s.gcd (ne e.1))
    (fun s => t6.elim ne fun e => absurd s.gcd (ne e.2))
    fun s => t7.elim ne fun e => absurd s.gcd (ne e)

/-- The theorems of `settled`, for `N` notes or more. -/
theorem of_settled_true (h : Four S a b c d) {N : ℕ} (le : N ≤ Nat.card A) (ab : ix b ≤ ix a)
    (bc : ix c ≤ ix b) (cd : ix d ≤ ix c)
    (t : settled N (ix a) (ix b) (ix c) (ix d) = true) : Goal S := by
  simp only [settled, Bool.or_eq_true] at t
  obtain ((((((((((t | t) | t) | t) | t) | t) | t) | t) | t) | t) | t) := t
  · exact h.of_pair_true le ab cd t
  · exact h.swap'.of_pair_true le (by omega) (by omega) t
  · exact h.swap''.swap'.of_pair_true le (by omega) (by omega) t
  · exact h.swap.swap'.of_pair_true le (by omega) (by omega) t
  · exact h.swap.swap''.swap'.of_pair_true le (by omega) (by omega) t
  · exact h.last.last.of_pair_true le (by omega) (by omega) t
  · exact h.of_lone_true le rfl t
  · exact h.swap.of_lone_true le rfl t
  · exact h.swap'.swap.of_lone_true le rfl t
  · exact h.last.of_lone_true le rfl t
  · exact h.of_rest_true le t

/-- **No step has more than 53 tours**, and the note clock has more than 1 440 notes. -/
theorem of_few_tours (h : Four S a b c d) (large : 1440 < Nat.card A)
    (d1 : ix d ≠ 1) (ta : ix a ≤ 53) (ab : ix b ≤ ix a)
    (bc : ix c ≤ ix b) (cd : ix d ≤ ix c) : Goal S := by
  have pa := ix_pos a
  have pb := ix_pos b
  have pc := ix_pos c
  have pd := ix_pos d
  have t := below_iff.1 (below_iff.1 (below_iff.1 (table (a := ix a) (by omega) (by omega))
    (ix b) (by omega) (by omega)) (ix c) (by omega) (by omega)) (ix d) (by omega) (by omega)
  have g : ((ix a).gcd (ix b)).gcd ((ix c).gcd (ix d)) = 1 := by
    rw [Nat.gcd_assoc]; exact h.gcd_eq
  rw [g] at t
  have dvd := Nat.lcm_dvd (Nat.lcm_dvd (ix_dvd a) (ix_dvd b)) (Nat.lcm_dvd (ix_dvd c) (ix_dvd d))
  simp only [show Nat.beq 1 1 = true from rfl, Bool.not_true, Bool.false_or, multiples,
    Bool.or_eq_true, Bool.and_eq_true] at t
  -- a number of notes for which the theorems of `settled` apply
  obtain ⟨N, le, t⟩ | t : (∃ N ≤ Nat.card A, settled N (ix a) (ix b) (ix c) (ix d) = true) ∨
      (far (Nat.card A) (ix a) (ix b) (ix c) (ix d) = true ∨
        small (Nat.card A) (ix d) ((ix a).gcd ((ix b).gcd (ix c))) = true) := by
    rcases t with t | ⟨t, t'⟩
    · exact Or.inl ⟨_, size_le dvd large, t⟩
    · by_cases e : Nat.card A = size (((ix a).lcm (ix b)).lcm ((ix c).lcm (ix d)))
      · exact Or.inr (e ▸ t)
      · exact Or.inl ⟨_, size_add_le dvd large e, t'⟩
  swap
  · rcases t with t | t
    · exact h.of_far_true (by omega) (by omega) t
    · simp only [small, Bool.and_eq_true, Nat.ble_eq] at t
      exact h.last.of_small rfl t.1.1 t.1.2 t.2
  exact h.of_settled_true le ab bc cd t

end Four
end EightSteps
