module

public import MusicConjectures.Paths.StepIndices

/-!
# Eight neighbours on a note clock: four steps with few tours

`Four.of_few_tours`: a note clock of more than 4 800 notes, and four steps with 53 tours or fewer
each. The graph splits into four Hamilton cycles. This is a part of `LargeNoteClocks.lean`.

The conditions of the theorems in `StepIndices.lean` are written with the numbers of tours `a`, `b`,
`c`, `d` and the number of notes, and they still hold if there are more notes. So it is enough to
check them for the least multiple of the four numbers above 4 800. That is a finite table, which the
kernel checks.

* Two steps without a common divisor carry the two others (`pair`), in nearly every case.
* If no two do, the three last steps leave layers that are long enough (`lone`).
* Otherwise one step fills the layers alone, or two steps have the same tours (`rest`). This happens
  a few hundred times. Example: 52, 51, 51 and 51 tours, for the steps 52, 51, 2703 and 5355 on
  10 608 notes.
-/

@[expose] public section

namespace EightSteps
namespace TourTable

/-- The first steps, with `a` and `b` tours, carry the two others. Here `b ≤ a` and `d ≤ c`. -/
def pair (N a b c d : ℕ) : Bool :=
  Nat.beq (a.gcd b) 1 && Nat.ble ((8 * a + 53) * c.gcd d + 4 * c) N

/-- One of three numbers is even. -/
def half (y z w : ℕ) : Bool := Nat.beq (y % 2) 0 || Nat.beq (z % 2) 0 || Nat.beq (w % 2) 0

/-- The step with `x` tours, over the `M` layers that the three others leave: `of_hasRoom`,
`of_longLayers`, `of_leaf` or `of_rounds`. -/
def lone (N x y z w M : ℕ) : Bool :=
  bif Nat.beq (x % 2) 1 then
    (Nat.ble (29 * M) N && (Nat.ble (x + 3) M || Nat.beq (M % 2) 1 && Nat.ble (x + 1) M ||
        Nat.ble 22 x && Nat.ble (x + 39) (3 * M)) && Nat.ble 2 x) ||
      (Nat.beq (M % 2) 1 && Nat.ble 3 M && Nat.ble 3 x && Nat.ble ((6 * x + 11) * M) N &&
        Nat.ble ((2 * x + 27) * M) N) ||
      (Nat.beq (M % 2) 0 && Nat.ble 4 M && Nat.ble 17 x && Nat.ble (6 * x * M) N) ||
      (Nat.ble 4 M && Nat.ble 21 x && Nat.ble ((6 * x + 71) * M) (N + 18 * M * M) &&
        Nat.ble (125 * M) N)
  else half y z w && (
    (Nat.ble (29 * M) N && (Nat.ble (x + 3) M || Nat.beq (M % 2) 1 && Nat.ble (x + 1) M ||
        Nat.ble 22 x && Nat.ble (x + 39) (3 * M)) && Nat.ble 2 x) ||
      (Nat.beq (M % 2) 1 && Nat.ble 5 M && Nat.ble 4 x && Nat.ble ((6 * x + 5) * M) N &&
        Nat.ble ((2 * x + 25) * M) N) ||
      (Nat.beq (M % 2) 1 && Nat.ble 3 M && Nat.ble 4 x && Nat.ble 1 (y % x) && Nat.ble 1 (z % x) &&
        Nat.ble 1 (w % x) && Nat.ble (min x 11 * x * M) N && Nat.ble ((6 * x + 17) * M) N) ||
      (Nat.ble 4 M && Nat.ble 21 x && Nat.ble ((6 * x + 71) * M) (N + 18 * M * M) &&
        Nat.ble (125 * M) N))

/-- The step with `a` tours, over the `b` layers of a step that fills them alone, as the two last
steps do together: `of_fillsLong`. -/
def fillsLong (N a b c d : ℕ) : Bool :=
  Nat.beq (c.gcd d) b && Nat.ble 3 a && Nat.ble 2 b && Nat.ble (5 * a * b) N &&
    (Nat.beq b 2 || Nat.ble ((3 * a + 26) * b) N)

/-- The other cases, for `a ≥ b ≥ c ≥ d`: `of_filled`, `of_fills`, `of_fillsLong`, `of_twins` and
`of_half`. -/
def rest (N a b c d : ℕ) : Bool :=
  (Nat.beq (a % 2) 0 && Nat.ble 16 a && Nat.beq c b && Nat.beq d b && Nat.ble (65 * b) N &&
      Nat.ble 5 b && Nat.ble 1 (2 * b % a)) ||
    (Nat.beq (d % 2) 0 && Nat.beq b a && Nat.beq c a && Nat.ble (d + 1) a && Nat.ble (29 * a) N) ||
    fillsLong N a b c d || fillsLong N a c b d || fillsLong N b c a d ||
    (Nat.beq a b && Nat.ble 3 a && Nat.ble 1 (2 * c % a) && Nat.ble 1 (2 * d % a)) ||
    (Nat.beq b c && Nat.ble 3 b && Nat.ble 1 (2 * a % b) && Nat.ble 1 (2 * d % b)) ||
    (Nat.beq b (2 * c) && Nat.ble 9 c && Nat.ble (10 * c) N && Nat.ble 1 (2 * a % c) &&
      Nat.ble 1 (2 * d % c)) ||
    (Nat.beq a (2 * c) && Nat.ble 9 c && Nat.ble (10 * c) N && Nat.ble 1 (2 * b % c) &&
      Nat.ble 1 (2 * d % c))

/-- One of the theorems applies, for `N` notes or more. -/
def settled (N a b c d : ℕ) : Bool :=
  pair N a b c d || pair N a c b d || pair N a d b c || pair N b c a d || pair N b d a c ||
    pair N c d a b || lone N a b c d (b.gcd (c.gcd d)) || lone N b a c d (a.gcd (c.gcd d)) ||
    lone N c a b d (a.gcd (b.gcd d)) || lone N d a b c (a.gcd (b.gcd c)) || rest N a b c d

/-- The least multiple of `l` above 4 800. -/
def size (l : ℕ) : ℕ := l * (4800 / l + 1)

/-- `f` holds from 2 to `n + 1`. -/
def below (f : ℕ → Bool) (n : ℕ) : Bool := Nat.rec true (fun k ih => f (k + 2) && ih) n

/-- The table for the first number of tours `a`. -/
def row (a : ℕ) : Bool :=
  below (fun b => below (fun c => below (fun d =>
    !Nat.beq ((a.gcd b).gcd (c.gcd d)) 1 || settled (size ((a.lcm b).lcm (c.lcm d))) a b c d)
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

theorem size_le {l n : ℕ} (h : l ∣ n) (large : 4800 < n) : size l ≤ n := by
  obtain ⟨k, rfl⟩ := h
  have l0 : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; omega)
  exact Nat.mul_le_mul_left l ((Nat.div_lt_iff_lt_mul l0).2 (by linarith))

theorem half_iff {y z w : ℕ} : half y z w = true ↔ Even y ∨ Even z ∨ Even w := by
  simp only [half, Bool.or_eq_true, Nat.beq_eq, Nat.even_iff, or_assoc]

/-- For any three others that suit the parity of `x`: the step with `x` tours, over `M` layers. -/
def wide (N x M : ℕ) : Bool := lone N x 0 0 0 M

/-- A step of order 3, two others that leave `g` classes with it, and a last one that has `b` tours
and leaves `k` classes with it. The last step has few tours for the `g` layers (`wide`), or one of
the two others fills them alone (`fillsLong`). -/
def three (g k b : ℕ) : Bool :=
  !Nat.beq (b.gcd g) 1 || wide (size (3 * (g * k))) b g || fillsLong (size (3 * (g * k))) b g g g

set_option maxRecDepth 4000 in
/-- The table for a step of order 3. -/
theorem table_three : below (fun g => below (fun k =>
    three g k k && (Nat.ble 30 k || three g k (3 * k))) (2 * g + 17)) 55 = true := by
  decide +kernel

set_option maxRecDepth 4000 in
/-- The table for `x` tours over 14 to 40 layers, if `x` is at most 53, or twice their number. -/
theorem table_wide : below (fun M => Nat.ble M 13 || below (fun x => !Nat.beq (x.gcd M) 1 ||
    wide 4801 x M || Nat.ble 54 x && Nat.ble (2 * M + 1) x || Nat.ble M 16 && Nat.ble x 15) 79) 39 =
      true := by decide +kernel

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

theorem of_pair_true (h : Four S a b c d) {N : ℕ} (le : N ≤ Nat.card A) (ab : ix b ≤ ix a)
    (cd : ix d ≤ ix c) (t : pair N (ix a) (ix b) (ix c) (ix d) = true) : Goal S := by
  simp only [pair, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at t
  exact h.of_pair t.1 rfl le_rfl ab le_rfl cd (t.2.trans le)

theorem of_lone_true (h : Four S a b c d) {N M : ℕ} (le : N ≤ Nat.card A)
    (hM : (ix b).gcd ((ix c).gcd (ix d)) = M)
    (t : lone N (ix a) (ix b) (ix c) (ix d) M = true) : Goal S := by
  have dv : ∀ {k}, 1 ≤ k % ix a → ¬ ix a ∣ k := fun h1 h2 => by
    rw [Nat.dvd_iff_mod_eq_zero.1 h2] at h1; omega
  rcases Nat.mod_two_eq_zero_or_one (ix a) with e | e
  · have e' := Nat.even_iff.2 e
    simp only [lone, e, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, half_iff,
      show Nat.beq 0 1 = false from rfl, Bool.cond_false] at t
    obtain ⟨hf, ((t | t) | t) | t⟩ := t
    · exact h.of_hasRoom hM (by omega) (t.1.1.trans le) (by rw [Nat.odd_iff]; omega) (Or.inr hf)
    · obtain ⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩ := t
      exact h.of_longLayers hM (Or.inr (Or.inr
        ⟨e', Nat.odd_iff.2 t1, t2, t3, hf, t4.trans le, t5.trans le⟩))
    · obtain ⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩ := t
      exact h.of_leaf hM e' t3 (Nat.odd_iff.2 t1) t2 hf (t7.trans le) (t8.trans le) (dv t4) (dv t5)
        (dv t6)
    · obtain ⟨⟨⟨t1, t2⟩, t3⟩, t4⟩ := t
      have size := t3.trans (Nat.add_le_add_right le _)
      rcases hf with hf | hf | hf
      · exact h.of_rounds hM t1 t2 size (t4.trans le) (Or.inr hf)
      · exact h.swap'.of_rounds (by rw [← hM, Nat.gcd_left_comm]) t1 t2 size (t4.trans le)
          (Or.inr hf)
      · exact h.swap''.swap'.of_rounds (by rw [← hM, Nat.gcd_comm, Nat.gcd_assoc]) t1 t2 size
          (t4.trans le) (Or.inr hf)
  · have e' := Nat.odd_iff.2 e
    simp only [lone, e, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq,
      show Nat.beq 1 1 = true from rfl, Bool.cond_true] at t
    obtain ((t | t) | t) | t := t
    · exact h.of_hasRoom hM (by omega) (t.1.1.trans le) (by rw [Nat.odd_iff]; omega) (Or.inl e')
    · obtain ⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩ := t
      exact h.of_longLayers hM (Or.inl ⟨e', Nat.odd_iff.2 t1, t2, t3, t4.trans le, t5.trans le⟩)
    · obtain ⟨⟨⟨t1, t2⟩, t3⟩, t4⟩ := t
      exact h.of_longLayers hM (Or.inr (Or.inl ⟨e', Nat.even_iff.2 t1, t2, t3, t4.trans le⟩))
    · obtain ⟨⟨⟨t1, t2⟩, t3⟩, t4⟩ := t
      exact h.of_rounds hM t1 t2 (t3.trans (Nat.add_le_add_right le _)) (t4.trans le) (Or.inl e')

theorem of_wide_true (h : Four S a b c d) {N M : ℕ} (le : N ≤ Nat.card A)
    (hM : (ix b).gcd ((ix c).gcd (ix d)) = M) (parity : Odd (ix a) ∨ Even (ix b))
    (t : wide N (ix a) M = true) : Goal S := by
  refine h.of_lone_true le hM ?_
  have z : half 0 0 0 = true := rfl
  have n : Nat.ble 1 (0 % ix a) = false := by rw [Nat.zero_mod]; rfl
  rw [wide, lone, z, n] at t
  rw [lone]
  rcases Nat.mod_two_eq_zero_or_one (ix a) with e | e
  · have hf : half (ix b) (ix c) (ix d) = true := half_iff.2
      (Or.inl (parity.resolve_left fun h => by rw [Nat.odd_iff] at h; omega))
    rw [e, show Nat.beq 0 1 = false from rfl, Bool.cond_false] at t ⊢
    rw [hf]
    simp only [Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_false, Bool.or_eq_true] at t ⊢
    tauto
  · rw [e, show Nat.beq 1 1 = true from rfl, Bool.cond_true] at t ⊢
    exact t

theorem of_fillsLong_true (h : Four S a b c d) {N : ℕ} (le : N ≤ Nat.card A)
    (t : TourTable.fillsLong N (ix a) (ix b) (ix c) (ix d) = true) : Goal S := by
  simp only [TourTable.fillsLong, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at t
  obtain ⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩ := t
  exact h.of_fillsLong t2 t1 t3 (t4.trans le) (t5.imp_right (·.trans le))

theorem of_rest_true (h : Four S a b c d) {N : ℕ} (le : N ≤ Nat.card A)
    (t : TourTable.rest N (ix a) (ix b) (ix c) (ix d) = true) : Goal S := by
  have dv : ∀ {k n}, 1 ≤ k % n → ¬ n ∣ k := fun h1 h2 => by
    rw [Nat.dvd_iff_mod_eq_zero.1 h2] at h1; omega
  simp only [TourTable.rest, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at t
  obtain (((((((t | t) | t) | t) | t) | t) | t) | t) | t := t
  · obtain ⟨⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩ := t
    -- an even number of tours, so an odd number of layers
    have odd : Odd (ix b) := Nat.not_even_iff_odd.1 fun even => by
      have h2 := Nat.dvd_gcd (Nat.even_iff.2 t1).two_dvd (Nat.dvd_gcd even.two_dvd
        (Nat.dvd_gcd (t3.symm ▸ even.two_dvd) (t4.symm ▸ even.two_dvd)))
      rw [h.gcd_eq] at h2
      omega
    exact h.of_filled (Or.inr ⟨by omega, odd⟩) (by rw [t3, t4, Nat.gcd_self])
      (Or.inl ⟨t5.trans le, t6⟩) (dv t7)
      (Or.inl ⟨⟨dv (t3 ▸ t7), dv (t4 ▸ t7)⟩, Or.inl ⟨t3, t4⟩⟩)
  · obtain ⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩ := t
    exact h.last.of_fills (Nat.even_iff.2 t1) t2 (by rw [t3]) t4 (t5.trans le)
  · exact h.of_fillsLong_true le t
  · exact h.swap'.of_fillsLong_true le t
  · exact h.swap.swap'.of_fillsLong_true le t
  · obtain ⟨⟨⟨t1, t2⟩, t3⟩, t4⟩ := t
    exact h.of_twins t1 t2 (dv t3) (dv t4)
  · obtain ⟨⟨⟨t1, t2⟩, t3⟩, t4⟩ := t
    exact h.swap.swap'.of_twins t1 t2 (dv t3) (dv t4)
  · obtain ⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩ := t
    exact h.swap'.swap.swap'.of_half t1 t2 (t3.trans le) (dv t4) (dv t5)
  · obtain ⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩ := t
    exact h.swap'.swap.of_half t1 t2 (t3.trans le) (dv t4) (dv t5)

/-- **No step has more than 53 tours**, and the note clock has more than 4 800 notes. -/
theorem of_few_tours (h : Four S a b c d) (large : 4800 < Nat.card A)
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
  have le := size_le (Nat.lcm_dvd (Nat.lcm_dvd (ix_dvd a) (ix_dvd b))
    (Nat.lcm_dvd (ix_dvd c) (ix_dvd d))) large
  generalize size _ = N at t le
  simp only [show Nat.beq 1 1 = true from rfl, Bool.not_true, Bool.false_or, settled,
    Bool.or_eq_true] at t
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

end Four
end EightSteps
