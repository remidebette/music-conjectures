module

public import Cui.A11.Rectangle
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-!
# Exact triangular commutation without rank computations

For each complementary column piece D choose one row sign S. The matrix
H S K maps the D-piece to itself. The compression of a one-sided inverse
is automatically a two-sided inverse in the corner. Thus the change of
basis and its inverse both preserve the piece. No orthogonality of K,
positivity argument, field of fractions or trace congruence is used.
-/

@[expose] public section

namespace A11.Lift

open Matrix Finset

private theorem closed_mul {R : Type*} [Semigroup R] {D a b : R}
    (ha : D * a * D = a * D) (hb : D * b * D = b * D) :
    D * (a * b) * D = a * b * D := by
  calc
    _ = D * a * (b * D) := by simp only [mul_assoc]
    _ = D * a * (D * b * D) := by rw [hb]
    _ = D * a * D * (b * D) := by simp only [mul_assoc]
    _ = a * b * D := by rw [ha, mul_assoc, ← mul_assoc D b, hb, mul_assoc]

/-- A one-sided inverse in the corner D R D becomes a one-sided inverse
in R after adding 1-D. Direct finiteness then supplies the reverse order. -/
theorem closed_inverse {R : Type*} [Ring R] [IsDedekindFiniteMonoid R] {D a b : R}
    (hd : D * D = D) (hba : b * a = 1) (ha : D * a * D = a * D) :
    D * b * D = b * D := by
  let u := D * b * D
  let v := a * D
  let c := 1 - D
  have hdu : D * u = u := by simp only [u, ← mul_assoc, hd]
  have hud : u * D = u := by simp only [u, mul_assoc, hd]
  have hdv : D * v = v := by rw [mul_assoc] at ha; exact ha
  have hvd : v * D = v := by simp only [v, mul_assoc, hd]
  have hcc : c * c = c := by simp [c, mul_sub, sub_mul, hd]
  have huv : u * v = D := by
    calc
      _ = D * b * (D * a * D) := by simp only [u, v, mul_assoc]
      _ = D := by rw [ha, mul_assoc D b, ← mul_assoc b a, hba, one_mul, hd]
  have hfull : (u + c) * (v + c) = 1 := by
    have huc : u * c = 0 := by rw [show c = 1 - D from rfl, mul_sub, mul_one, hud, sub_self]
    have hcv : c * v = 0 := by rw [show c = 1 - D from rfl, sub_mul, one_mul, hdv, sub_self]
    rw [add_mul, mul_add, mul_add, huv, huc, hcv, hcc, add_zero, zero_add]
    exact add_sub_cancel _ _
  have hvu : v * u = D := by
    have hcu : c * u = 0 := by rw [show c = 1 - D from rfl, sub_mul, one_mul, hdu, sub_self]
    have hvc : v * c = 0 := by rw [show c = 1 - D from rfl, mul_sub, mul_one, hvd, sub_self]
    have h := mul_eq_one_comm.mp hfull
    rw [add_mul, mul_add, mul_add, hcu, hvc, hcc, add_zero, zero_add] at h
    exact add_right_cancel (h.trans (show D + c = 1 from add_sub_cancel _ _).symm)
  calc
    _ = (b * v) * u := by rw [show b * v = D by rw [show v = a * D from rfl,
      ← mul_assoc, hba, one_mul], hdu]
    _ = b * D := by rw [mul_assoc, hvu]

variable {A X Y : Type*} [CommRing A] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]

/-- G and H are the signed matrix and its inverse. A row sign S transports
the D-piece for K into the D-piece for G. This suffices to transfer
invariance under the row indicator P. -/
theorem preserve_piece (K G : Matrix X Y A) (L H : Matrix Y X A)
    (D : Matrix Y Y A) (S P : Matrix X X A)
    (hl : L * K = 1) (hg : H * G = 1) (hG : G * H = 1)
    (hd : D * D = D) (hs : S * S = 1) (hsp : Commute S P)
    (hp : Commute P (G * D * H)) (hi : G * D * H * (S * K * D) = S * K * D) :
    D * (L * P * K) * D = L * P * K * D := by
  let Q := G * D * H
  have hq : H * Q = D * H := by simp only [Q, ← Matrix.mul_assoc, hg, Matrix.one_mul]
  have hq' : Q * G = G * D := by simp only [Q, Matrix.mul_assoc, hg, Matrix.mul_one]
  have ha : D * (H * S * K) * D = H * S * K * D := by
    calc
      _ = (H * Q) * (S * K * D) := by rw [hq]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_assoc, show Q * (S * K * D) = S * K * D from hi]
                  simp only [Matrix.mul_assoc]
  have hba : L * S * G * (H * S * K) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (L * S) G H, hG, Matrix.mul_one,
        Matrix.mul_assoc L S S, hs, Matrix.mul_one, hl]
  have hb := closed_inverse hd hba ha
  have hc : D * (H * P * G) = H * P * G * D := by
    calc
      _ = H * (Q * P) * G := by rw [← Matrix.mul_assoc H Q, hq]; simp only [Matrix.mul_assoc]
      _ = H * P * (Q * G) := by rw [← show P * Q = Q * P from hp.eq]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hq']; simp only [Matrix.mul_assoc]
  have hc' : D * (H * P * G) * D = H * P * G * D := by
    rw [hc, Matrix.mul_assoc _ D D, hd]
  have hmid : L * S * G * (H * P * G) * (H * S * K) = L * P * K := by
    have hsp' : S * P * S = P := by rw [hsp.eq, Matrix.mul_assoc, hs, Matrix.mul_one]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (L * S) G H, hG, Matrix.mul_one,
      Matrix.mul_assoc (L * S * P) G H, hG, Matrix.mul_one]
    simp only [Matrix.mul_assoc L S P, Matrix.mul_assoc L (S * P) S, hsp']
  have h := closed_mul (closed_mul hb hc') ha
  rwa [hmid] at h

omit [DecidableEq X] in
private theorem piece_support (K G : Matrix X Y A) (H : Matrix Y X A)
    (hg : H * G = 1) (V : Finset Y) (s : X → A) (c : X → Y → A)
    (hs : ∀ x y, y ∈ V → s x * K x y = c x y * G x y)
    (hc : ∀ x z, transport G H (bit A V) x z ≠ 0 → ∀ y ∈ V, c x y = c z y) :
    ∀ x y, (∑ z, transport G H (bit A V) x z * (s z * K z y * bit A V y)) =
      s x * K x y * bit A V y := by
  intro x y
  by_cases hy : y ∈ V
  · have hb : bit A V y = 1 := ite_eq_left hy
    have hG : (∑ z, transport G H (bit A V) x z * G z y) = G x y := by
      rw [← Matrix.mul_apply, transport_mul_K G H hg, Matrix.mul_diagonal, hb, mul_one]
    simp only [hb, mul_one]
    calc
      _ = c x y * (∑ z, transport G H (bit A V) x z * G z y) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun z _ ↦ ?_
        by_cases hz : transport G H (bit A V) x z = 0
        · rw [hz, zero_mul, zero_mul, mul_zero]
        · rw [hs z y hy, hc x z hz y hy, mul_left_comm]
      _ = s x * K x y := by rw [hG, hs x y hy]
  · simp [bit, hy]

private theorem transfer (K : Matrix X Y A) (L : Matrix Y X A)
    (hr : K * L = 1) (P : Matrix X X A) (d : Y → A)
    (pieces : ∀ y, ∃ V : Finset Y, y ∈ V ∧ (∀ z ∈ V, d z = d y) ∧
      diagonal (bit A V) * (L * P * K) * diagonal (bit A V) =
        L * P * K * diagonal (bit A V)) :
    Commute P (transport K L d) := by
  let M := L * P * K
  have he : Commute M (diagonal d) := by
    rw [commute_iff_eq]
    ext z y
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    obtain ⟨V, hy, hd, hp⟩ := pieces y
    by_cases hz : z ∈ V
    · rw [hd z hz, mul_comm]
    · have hzy := congrArg (fun N : Matrix Y Y A ↦ N z y) hp
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, bit, ite_eq_right hz, ite_eq_left hy,
        zero_mul, mul_one] at hzy
      have h : M z y = 0 := hzy.symm
      rw [h, zero_mul, mul_zero]
  rw [commute_iff_eq]
  calc
    _ = K * (M * diagonal d) * L := by
      simp only [M, transport, ← Matrix.mul_assoc, hr, Matrix.one_mul]
    _ = _ := by rw [he.eq]; simp only [M, transport, Matrix.mul_assoc, hr, Matrix.mul_one]

variable {D : ℕ}

/-- The actual columns with the same bits as y up to and including i. -/
def colPiece (cols : Fin D → Finset Y) (i : Fin D) (y : Y) : Finset Y :=
  univ.filter fun z ↦ ∀ k, k ≤ i → (z ∈ cols k ↔ y ∈ cols k)

omit [Fintype X] [Fintype Y] in
private theorem factor_square (a : Finset X) (b : Finset Y) (x : X) (y : Y) :
    (1 - 2 * (bit A a x * bit A b y)) * (1 - 2 * (bit A a x * bit A b y)) = 1 := by
  have he : (1 : A) - 2 = -1 := by rw [one_add_one_eq_two.symm, sub_add_eq_sub_sub,
    sub_self, zero_sub]
  by_cases hx : x ∈ a <;> by_cases hy : y ∈ b <;> simp [bit, hx, hy, he]

private def sgn (A : Type*) [CommRing A] (rows : Fin D → Finset X) (cols : Fin D → Finset Y)
    (l : List (Fin D)) (x : X) (y : Y) : A :=
  (l.map fun i ↦ 1 - 2 * (bit A (rows i) x * bit A (cols i) y)).prod

omit [Fintype X] [Fintype Y] in
private theorem sgn_square (rows : Fin D → Finset X) (cols : Fin D → Finset Y)
    (l : List (Fin D)) (x : X) (y : Y) :
    sgn A rows cols l x y * sgn A rows cols l x y = 1 := by
  induction l with
  | nil => simp [sgn]
  | cons i l ih =>
    simp only [sgn, List.map_cons, List.prod_cons] at *
    rw [mul_mul_mul_comm, factor_square, ih, one_mul]

omit [Fintype X] [Fintype Y] in
private theorem sgn_cross (rows : Fin D → Finset X) (cols : Fin D → Finset Y)
    (l : List (Fin D)) (i : Fin D) (x z : X) (y w : Y)
    (hx : ∀ j, i < j → bit A (rows j) x = bit A (rows j) z)
    (hy : ∀ k, k ≤ i → bit A (cols k) w = bit A (cols k) y) :
    sgn A rows cols l x y * sgn A rows cols l x w =
      sgn A rows cols l z y * sgn A rows cols l z w := by
  induction l with
  | nil => simp [sgn]
  | cons j l ih =>
    simp only [sgn, List.map_cons, List.prod_cons] at *
    rw [mul_mul_mul_comm, mul_mul_mul_comm (1 - 2 * (bit A (rows j) z * bit A (cols j) y)), ih]
    rcases le_or_gt j i with h | h
    · rw [hy j h, factor_square, factor_square]
    · rw [hx j h]

/-- The only support input is for G and H, weighted by a full column
prefix. For the binary argument this follows from cancellation within
each mother at the first differing row bit. -/
theorem triangular (K G : Matrix X Y A) (L H : Matrix Y X A)
    (rows : Fin D → Finset X) (cols : Fin D → Finset Y)
    (hl : L * K = 1) (hr : K * L = 1) (hg : H * G = 1)
    (hG : ∀ x y, G x y = K x y * ((List.finRange D).map fun i ↦
      1 - 2 * (bit A (rows i) x * bit A (cols i) y)).prod)
    (hblock : ∀ i y x z, transport G H (bit A (colPiece cols i y)) x z ≠ 0 →
      ∀ j, i < j → bit A (rows j) x = bit A (rows j) z) :
    ∀ (i j : Fin D), i < j →
      Commute (diagonal (bit A (rows j))) (transport K L (bit A (cols i))) := by
  have hgr : G * H = 1 := by
    have h : K * H * (G * L) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc H G, hg, Matrix.one_mul, hr]
    have h' := mul_eq_one_comm.mp h
    rwa [Matrix.mul_assoc, ← Matrix.mul_assoc L K, hl, Matrix.one_mul] at h'
  intro i j hij
  apply transfer K L hr
  intro y
  let V := colPiece cols i y
  have hy : y ∈ V := mem_filter.mpr ⟨mem_univ _, fun _ _ ↦ Iff.rfl⟩
  have low (w : Y) (hw : w ∈ V) (k : Fin D) (hk : k ≤ i) :
      bit A (cols k) w = bit A (cols k) y := by
    simp only [bit, (mem_filter.mp hw).2 k hk]
  refine ⟨V, hy, fun w hw ↦ low w hw i le_rfl, ?_⟩
  let f := sgn A rows cols (List.finRange D)
  let s := fun x ↦ f x y
  let c := fun x w ↦ s x * f x w
  have hsig (x : X) (w : Y) : f x w * f x w = 1 := sgn_square rows cols _ x w
  have hs : diagonal s * diagonal s = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    exact hsig x y
  have hd : diagonal (bit A V) * diagonal (bit A V) = diagonal (bit A V) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext w
    exact bit_idem V w
  apply preserve_piece K G L H _ (diagonal s) _ hl hg hgr hd hs (commute_diagonal _ _)
  · rw [commute_iff_eq]
    ext x z
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases he : transport G H (bit A V) x z = 0
    · change _ * transport G H (bit A V) x z = transport G H (bit A V) x z * _
      rw [he, zero_mul, mul_zero]
    · rw [hblock i y x z he j hij, mul_comm]
  · have hm (x : X) (w : Y) (_ : w ∈ V) : s x * K x w = c x w * G x w := by
      rw [hG]
      change _ = (s x * f x w) * (K x w * f x w)
      rw [mul_mul_mul_comm, hsig, mul_one]
    have hc (x z : X) (hz : transport G H (bit A V) x z ≠ 0) (w : Y) (hw : w ∈ V) :
        c x w = c z w := sgn_cross rows cols _ i x z y w (hblock i y x z hz) (low w hw)
    ext x w
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact piece_support K G H hg V s c hm hc x w

end A11.Lift
