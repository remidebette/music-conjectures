module

public import Cui.A11.TwoGateRatio

/-!
# No adjacent binary boundaries in a complex two-axis system

The only input is the two-sided primitive-root orthogonality in Sync.Data.
The pair of witnesses may originally use different primitive roots.
-/

@[expose] public section

noncomputable section
namespace A11.TwoGate

open Matrix Classical A11.Cubic A11.Prefix A11.Sync

variable {K I J : Type*} [Field K] {X : I → ℕ} {Y : J → ℕ}
  {q s h t u v r : ℕ} {a b : K} {x w : I} {y z : J}

theorem childChoice (hw : w ∈ piece X 2 h x) (diff : tag X h w ≠ tag X h x)
    (c : Bool) :
    ∃ i, child (piece X q u x ∩ piece X 2 h x) (tag X h) c =
      piece X q u x ∩ piece X 2 (h+1) i := by
  by_cases we : tag X h w = c
  · exact ⟨w,child_piece hw we⟩
  have xe : tag X h x = c := by
    cases h₁ : tag X h w <;> cases h₂ : tag X h x <;> cases c <;> simp_all
  exact ⟨x,child_piece (show x ∈ piece X 2 h x from rfl) xe⟩

theorem blockUnit (ha : a ≠ 0) (hb : b ≠ 0) {i : I} {j : J}
    (hi : i ∈ piece X q u x) (hj : j ∈ piece Y q v y) :
    block X Y x y q u v a b i j * block Y X y x q v u a⁻¹ b⁻¹ j i = 1 := by
  simp only [block, cut, of_apply, hi, hj, and_self, ite_true]

  rw [matrix_pair, ratio, ratio, inv_pow, inv_pow,
    mul_inv_cancel₀ (pow_ne_zero _ ha), mul_inv_cancel₀ (pow_ne_zero _ hb),
    one_pow, one_mul]

theorem blockDual {a b : ℂ} (ha : IsPrimitiveRoot a (2^r)) (hb : IsPrimitiveRoot b (q^s))
    (hq : q.Prime) (x : I) (y : J) :
    block Y X y x q v u a⁻¹ b⁻¹ = (block X Y x y q u v a b)ᴴ := by
  have sa : star a = a⁻¹ := by
    rw [Complex.star_def, Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one
      ha.pow_eq_one (pow_pos Nat.prime_two.pos r).ne')]
  have sb : star b = b⁻¹ := by
    rw [Complex.star_def, Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one
      hb.pow_eq_one (pow_pos hq.pos s).ne')]
  ext j i
  by_cases hi : i ∈ piece X q u x <;> by_cases hj : j ∈ piece Y q v y
  · simp [block, cut, hi, hj, matrix_apply, wave, sa, sb, mul_comm]
  all_goals simp [block, cut, hi, hj]

/-- A same-mother nonzero partial sum survives every primitive choice on
the binary axis. This does not assert a general Galois rule for the sums. -/
theorem boundaryPair [Fintype J] (ht : h+t+1=r) (uv : u+v=s)
    (ha : IsPrimitiveRoot a (2^r)) (hb : IsPrimitiveRoot b (q^s)) (hq : q.Prime)
    (hw : w ∈ piece X q u x ∩ piece X 2 h x)
    (witness : ∃ c : K, IsPrimitiveRoot c (2^r) ∧
      total (piece Y 2 t y ∩ piece Y q v y) (A11.Sync.pure X Y x y c w) ≠ 0) :
    pairing (block X Y x y q u v a b) (block Y X y x q v u a⁻¹ b⁻¹)
      (piece Y q v y ∩ piece Y 2 t y) w x ≠ 0 := by
  intro h0
  obtain ⟨c,hc,nz⟩ := witness
  have eq : pairing (matrix X Y a b) (matrix Y X a⁻¹ b⁻¹)
      (piece Y q v y ∩ piece Y 2 t y) w x = 0 := by
    refine Eq.trans ?_ h0
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ piece Y q v y
    · simp [block, cut, hw.1, hj, show x ∈ piece X q u x from rfl]
    simp [hj]
  have center := centered X Y x y (ha.ne_zero (pow_pos Nat.prime_two.pos r).ne')
    (hb.ne_zero (pow_pos hq.pos s).ne') w x _ eq
  rw [Set.inter_comm] at center
  apply nz
  refine Eq.trans (agree ?_) center
  intro j hj
  have diag : kernel X Y x y a b x j = 1 := by simp [kernel,A11.Sync.pure,delta]
  rw [diag, inv_one, mul_one, kernel, flat uv hb hw.1 hj.2, mul_one,
    binaryPure ht ha hw.2 hj.1, binaryPure ht hc hw.2 hj.1]

end A11.TwoGate

namespace A11.Sync
open Classical A11.Cubic A11.Prefix A11.TwoGate

variable {I J : Type*} [Fintype I] [Fintype J]
  {X : I → ℕ} {Y : J → ℕ} {q s h t u v r : ℕ} {x : I} {y : J}

/-- Adjacent same-mother witnesses cannot coexist on the binary axis. -/
theorem Data.binaryBoundary (d : Data ℂ X Y 2 r q s) (ht : h+t+1=r) (uv : u+v=s) :
    Boundary ℂ X Y x y 2 r q h u t v → ¬ Boundary ℂ Y X y x 2 r q t v h u := by
  rintro ⟨w,hw,nw,wr⟩ ⟨z,hz,nz,zc⟩
  obtain ⟨a,ha⟩ := d.rp
  obtain ⟨b,hb⟩ := d.rq
  have dx := (tag_eq hw.2).not.mpr nw
  have ey := (tag_eq hz.2).not.mpr nz
  have box := actualBox (X := X) (Y := Y) ht uv ha hb d.hq x y
  have row := boundaryPair ht uv ha hb d.hq hw wr
  have col := boundaryPair (show t+h+1=r by omega) (show v+u=s by omega)
    ha.inv hb.inv d.hq hz zc
  rw [inv_inv, inv_inv] at col
  refine noJump (blockDual ha hb d.hq x y) ?_ box (blockIdentity d uv ha hb x y)
    ?_ ?_ hw ⟨rfl,rfl⟩ hz ⟨rfl,rfl⟩ dx ey row col
  · intro i hi j hj
    exact blockUnit (ha.ne_zero (pow_pos Nat.prime_two.pos r).ne')
      (hb.ne_zero (pow_pos d.hq.pos s).ne') hi.1 hj.1
  · intro c
    obtain ⟨i,hi⟩ := childChoice (q := q) (u := u) hw.2 dx c
    rw [hi]
    exact blockTwist d (show h+1+t=r by omega) uv ha hb x i y y
  · intro c
    obtain ⟨j,hj⟩ := childChoice (q := q) (u := v) hz.2 ey c
    rw [hj]
    exact blockTwist d (show h+(t+1)=r by omega) uv ha hb x x y j

end A11.Sync

