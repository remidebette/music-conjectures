module

public import Cui.A11.Lift

/-!
# The conditional rectangle congruence

The two matrix axes can have different index types. The hypotheses on K and L
only say that L is its inverse, without any unitary assumption on K.
-/

@[expose] public section

namespace A11.Lift

open Matrix

variable {ι κ ν A : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] [CommRing A]

/-- Column weights transported to the row space. -/
def transport (K : Matrix κ ν A) (L : Matrix ν κ A) (d : ν → A) : Matrix κ κ A :=
  K * diagonal d * L

variable (K : Matrix κ ν A) (L : Matrix ν κ A)

omit [DecidableEq κ] in
theorem transport_mul_K (hl : L * K = 1) (d : ν → A) :
    transport K L d * K = K * diagonal d := by
  rw [transport, Matrix.mul_assoc, hl, Matrix.mul_one]

omit [DecidableEq κ] in
theorem transport_mul (hl : L * K = 1) (d e : ν → A) :
    transport K L d * transport K L e = transport K L (fun y => d y * e y) := by
  change transport K L d * (K * diagonal e * L) = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, transport_mul_K K L hl,
    Matrix.mul_assoc K (diagonal d), diagonal_mul_diagonal]
  rfl

omit [DecidableEq κ] in
theorem transport_commute (hl : L * K = 1) (d e : ν → A) :
    Commute (transport K L d) (transport K L e) := by
  rw [commute_iff_eq, transport_mul K L hl, transport_mul K L hl]
  simp only [mul_comm]

variable (a : ι → κ → A) (b : ι → ν → A)

private theorem reflect_one (hl : L * K = 1) (T : Matrix κ κ A) (i : ι)
    (h : Commute (diagonal (a i)) T) (x : κ) (y : ν) :
    ((T * ((1 : Matrix κ κ A) - (2 : Matrix κ κ A) * (diagonal (a i) * transport K L (b i)))) * K) x y =
      (T * K) x y * (1 - 2 * (a i x * b i y)) := by
  have hmove : T * (diagonal (a i) * transport K L (b i)) * K =
      diagonal (a i) * (T * K) * diagonal (b i) := by
    rw [← Matrix.mul_assoc T, ← h.eq, Matrix.mul_assoc (diagonal (a i) * T),
      transport_mul_K K L hl]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.mul_one, two_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul,
    hmove, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [mul_sub, mul_one, two_mul, mul_add]
  ac_rfl

private theorem reflect_aux (hl : L * K = 1) (l : List ι)
    (ht : l.Pairwise fun i j => Commute (diagonal (a j)) (transport K L (b i)))
    (T : Matrix κ κ A) (hc : ∀ i ∈ l, Commute (diagonal (a i)) T) (x : κ) (y : ν) :
    ((T * reflected (fun i => diagonal (a i)) (fun i => transport K L (b i)) l) * K) x y =
      (T * K) x y * (l.map fun i => 1 - 2 * (a i x * b i y)).prod := by
  induction l generalizing T with
  | nil => simp [reflected]
  | cons i l ih =>
    obtain ⟨hi, ht'⟩ := List.pairwise_cons.mp ht
    let U := 1 - 2 * (diagonal (a i) * transport K L (b i))
    have htu : ∀ j ∈ l, Commute (diagonal (a j)) (T * U) := by
      intro j hj
      apply (hc j (List.mem_cons_of_mem i hj)).mul_right
      have hd := (commute_diagonal (a j) (a i)).mul_right (hi j hj)
      rw [commute_iff_eq]
      simp only [U, mul_sub, sub_mul, mul_one, one_mul, two_mul, mul_add, add_mul, hd.eq]
    have hprod : reflected (fun j => diagonal (a j)) (fun j => transport K L (b j)) (i :: l) =
        U * reflected (fun j => diagonal (a j)) (fun j => transport K L (b j)) l := by
      simp only [reflected, U, List.map_cons, List.prod_cons]
    rw [hprod, ← Matrix.mul_assoc T U, ih ht' (T * U) htu, List.map_cons, List.prod_cons,
      ← mul_assoc ((T * K) x y)]
    exact congrArg (· * (l.map fun j => 1 - 2 * (a j x * b j y)).prod)
      (reflect_one K L a b hl T i (hc i (by simp)) x y)

/-- The signed entrywise matrix is the ordered product applied to K.
For bits, each factor on the right is the reflected sign. -/
theorem reflected_apply (hl : L * K = 1) (l : List ι)
    (ht : l.Pairwise fun i j => Commute (diagonal (a j)) (transport K L (b i))) (x : κ) (y : ν) :
    (reflected (fun i => diagonal (a i)) (fun i => transport K L (b i)) l * K) x y =
      K x y * (l.map fun i => 1 - 2 * (a i x * b i y)).prod := by
  simpa only [Matrix.one_mul] using
    reflect_aux K L a b hl l ht 1 (fun _ _ => Commute.one_right _) x y

/-- Normalize the trace using the entrywise products of the signed matrix
and its inverse. No assertion about the entrywise products for K is needed. -/
theorem trace_rectangle (G : Matrix κ ν A) (H : Matrix ν κ A) (m : A)
    (h : ∀ x y, m * (G x y * H y x) = 1) (e : κ → A) (d : ν → A) :
    m * trace (diagonal e * G * diagonal d * H) = (∑ x, e x) * (∑ y, d y) := by
  rw [trace, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [diag_apply, Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  calc
    _ = e x * d y * (m * (G x y * H y x)) := by ac_rfl
    _ = _ := by rw [h x y, mul_one]

/-- Trace estimate with row and column weights e,d. Indicators give the area of a rectangle.
Take n = r - 1. The triangular condition is an exact equality over A. -/
theorem rectangle_congr (hl : L * K = 1) (hr : K * L = 1)
    (n : ℕ) (l : List ι) (e : κ → A) (d : ν → A)
    (G : Matrix κ ν A) (H : Matrix ν κ A) (m : A)
    (hG : ∀ x y, G x y = K x y * (l.map fun i => 1 - 2 * (a i x * b i y)).prod)
    (hH : H * G = 1) (hw : ∀ x y, m * (G x y * H y x) = 1)
    (ha : ∀ i x, a i x * a i x = a i x) (hb : ∀ i y, b i y * b i y = b i y)
    (ht : l.Pairwise fun i j => Commute (diagonal (a j)) (transport K L (b i)))
    (hd : ∀ i, (2 : Matrix κ κ A) ^ n ∣
      diagonal (a i) * transport K L (b i) - transport K L (b i) * diagonal (a i))
    (hef : (2 : Matrix κ κ A) ^ (n + 1) ∣
      diagonal e * transport K L d - transport K L d * diagonal e) :
    (2 : A) ^ (n + 2) ∣ (∑ x, e x) * (∑ y, d y) - m * trace (diagonal e * transport K L d) := by
  let P := fun i => diagonal (a i)
  let Q := fun i => transport K L (b i)
  let T := reflected P Q l
  have hTK : T * K = G := by
    ext x y
    exact (reflected_apply K L a b hl l ht x y).trans (hG x y).symm
  have hZ : K * H * T = 1 := by
    calc
      _ = K * H * T * (K * L) := by rw [hr, Matrix.mul_one]
      _ = K * (H * (T * K)) * L := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hTK, hH, Matrix.mul_one, hr]
  have hP : ∀ i, P i * P i = P i := by
    intro i
    simp only [P, diagonal_mul_diagonal, ha]
  have hQ : ∀ i, Q i * Q i = Q i := by
    intro i
    simp only [Q, transport_mul K L hl, hb]
  have htri : l.Pairwise fun i j => Commute (P j) (P i) ∧ Commute (P j) (Q i) :=
    ht.imp fun {i j} h => ⟨commute_diagonal (a j) (a i), h⟩
  have hc := trace_congr n P Q l (diagonal e) (transport K L d) (K * H) hP hQ htri
    (fun i => commute_diagonal (a i) e) (fun i => transport_commute K L hl (b i) d) hd hef hZ
  have hx : diagonal e * T * transport K L d * (K * H) = diagonal e * G * diagonal d * H := by
    calc
      _ = diagonal e * (T * K) * diagonal d * (L * K) * H := by
        simp only [transport, Matrix.mul_assoc]
      _ = _ := by rw [hTK, hl, Matrix.mul_one]
  rw [← trace_rectangle G H m hw e d, ← hx, ← mul_sub]
  exact dvd_mul_of_dvd_right hc m


/-- Indicator viewed in the coefficient ring. -/
def bit (A : Type*) [CommRing A] (U : Finset κ) (x : κ) : A :=
  if x ∈ U then 1 else 0

omit [Fintype κ] in
theorem bit_idem (U : Finset κ) (x : κ) : bit A U x * bit A U x = bit A U x := by
  by_cases h : x ∈ U <;> simp [bit, h]

theorem sum_bit (U : Finset κ) : (∑ x, bit A U x) = (U.card : A) := by
  simp [bit]

/-- The area step for actual finite rectangles. A commuting trace-one pair
suffices here. The conclusion concerns divisibility in A, so passing back to
integer divisibility requires a separate faithful scalar reduction. -/
theorem area_congr (rows : ι → Finset κ) (cols : ι → Finset ν)
    (hl : L * K = 1) (hr : K * L = 1)
    (n : ℕ) (l : List ι) (U : Finset κ) (V : Finset ν)
    (G : Matrix κ ν A) (H : Matrix ν κ A) (m : A)
    (hG : ∀ x y, G x y =
      K x y * (l.map fun i => 1 - 2 * (bit A (rows i) x * bit A (cols i) y)).prod)
    (hH : H * G = 1) (hw : ∀ x y, m * (G x y * H y x) = 1)
    (ht : l.Pairwise fun i j =>
      Commute (diagonal (bit A (rows j))) (transport K L (bit A (cols i))))
    (hd : ∀ i, (2 : Matrix κ κ A) ^ n ∣
      diagonal (bit A (rows i)) * transport K L (bit A (cols i)) -
      transport K L (bit A (cols i)) * diagonal (bit A (rows i)))
    (hef : Commute (diagonal (bit A U)) (transport K L (bit A V)))
    (htau : trace (diagonal (bit A U) * transport K L (bit A V)) = 1) :
    (2 : A) ^ (n + 2) ∣ (U.card : A) * (V.card : A) - m := by
  have h := rectangle_congr K L (fun i => bit A (rows i)) (fun i => bit A (cols i))
    hl hr n l (bit A U) (bit A V) G H m hG hH hw (fun _ _ => bit_idem _ _)
    (fun _ _ => bit_idem _ _) ht hd (by rw [hef.eq, sub_self]; exact dvd_zero _)
  simpa only [sum_bit, htau, mul_one] using h

end A11.Lift
