module

public import MusicConjectures.Paths.FourWalks

/-!
# Eight neighbours over few classes, from a list

`s` is a step of order `k` in a finite commutative group, and `u 0`, `u 1`, `u 2` are three others.
With few classes modulo `s` there are few such groups, up to the names of the steps.

* `Rel`: the group in numbers. `a • u 0`, `b • u 1` and `c • u 2` are sums of the steps after them,
  with small coefficients (`Rel.Holds`). Any three steps have such numbers (`exists_rel`), with
  `a * b * c` classes.
* `Rel.chart`: then every element has a number, and `Rel.nx` follows the steps on the numbers.
* `Rel.coef`: which sums of the `u i` are multiples of `s`.
* `Rel.Holds.to`: the steps, in the order and with the signs `g`, satisfy the numbers of the list.
* **`Sheet.isHamiltonDecomposableInto`**: a list of groups, with four walks each, that the
  kernel has checked, settles all groups with `n` classes and a step of order `k`.

The method is our own.
-/

@[expose] public section

namespace FourWalks

open SimpleGraph

universe v

/-- A group given by three relations. -/
structure Rel where
  (a x y b z c h0 h1 h2 k : ℕ)

namespace Rel

variable (R : Rel)

/-- The number of `i` times the first step, `j` times the second one, `l` times the third one and
`t` times `s`. -/
def norm (i j l t : ℕ) : ℕ :=
  let j1 := j + i / R.a * R.x
  let l1 := l + i / R.a * R.y + j1 / R.b * R.z
  let t1 := t + i / R.a * R.h0 + j1 / R.b * R.h1 + l1 / R.c * R.h2
  ((i % R.a * R.b + j1 % R.b) * R.c + l1 % R.c) * R.k + t1 % R.k

/-- The number met from `v` by the move `d`. -/
def nx (d v : ℕ) : ℕ :=
  let t := v % R.k
  let v1 := v / R.k
  let l := v1 % R.c
  let v2 := v1 / R.c
  let j := v2 % R.b
  let i := v2 / R.b
  match d with
  | 0 => R.norm (i + 1) j l t
  | 1 => R.norm i (j + 1) l t
  | 2 => R.norm i j (l + 1) t
  | 3 => R.norm i j l (t + 1)
  | 4 => R.norm (i + (R.a - 1)) (j + (R.b - 1) * R.x)
      (l + (R.c - 1) * (R.x * R.z + R.y))
      (t + (R.k - 1) * (R.x * (R.z * R.h2 + R.h1) + R.y * R.h2 + R.h0))
  | 5 => R.norm i (j + (R.b - 1)) (l + (R.c - 1) * R.z)
      (t + (R.k - 1) * (R.z * R.h2 + R.h1))
  | 6 => R.norm i j (l + (R.c - 1)) (t + (R.k - 1) * R.h2)
  | _ => R.norm i j l (t + (R.k - 1))

/-- `norm` for the kernel, which is faster with `Nat.add` than with `+`. -/
def fastNorm (i j l t : ℕ) : ℕ :=
  let q0 := Nat.div i R.a
  let j1 := Nat.add j (Nat.mul q0 R.x)
  let q1 := Nat.div j1 R.b
  let l1 := Nat.add (Nat.add l (Nat.mul q0 R.y)) (Nat.mul q1 R.z)
  let t1 := Nat.add (Nat.add (Nat.add t (Nat.mul q0 R.h0)) (Nat.mul q1 R.h1))
    (Nat.mul (Nat.div l1 R.c) R.h2)
  Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.mod i R.a) R.b) (Nat.mod j1 R.b)) R.c)
    (Nat.mod l1 R.c)) R.k) (Nat.mod t1 R.k)

/-- `nx` for the kernel. -/
def fast (d v : ℕ) : ℕ :=
  let t := Nat.mod v R.k
  let v1 := Nat.div v R.k
  let l := Nat.mod v1 R.c
  let v2 := Nat.div v1 R.c
  let j := Nat.mod v2 R.b
  let i := Nat.div v2 R.b
  match d with
  | 0 => R.fastNorm (Nat.succ i) j l t
  | 1 => R.fastNorm i (Nat.succ j) l t
  | 2 => R.fastNorm i j (Nat.succ l) t
  | 3 => R.fastNorm i j l (Nat.succ t)
  | 4 => R.fastNorm (Nat.add i (R.a - 1)) (Nat.add j ((R.b - 1) * R.x))
      (Nat.add l ((R.c - 1) * (R.x * R.z + R.y)))
      (Nat.add t ((R.k - 1) * (R.x * (R.z * R.h2 + R.h1) + R.y * R.h2 + R.h0)))
  | 5 => R.fastNorm i (Nat.add j (R.b - 1)) (Nat.add l ((R.c - 1) * R.z))
      (Nat.add t ((R.k - 1) * (R.z * R.h2 + R.h1)))
  | 6 => R.fastNorm i j (Nat.add l (R.c - 1)) (Nat.add t ((R.k - 1) * R.h2))
  | _ => R.fastNorm i j l (Nat.add t (R.k - 1))

theorem fast_eq : R.fast = R.nx := rfl

variable {A : Type v} [AddCommGroup A] {u : Fin 4 → A}

/-- The relations hold for the steps `u`, `u 3` being `s`. -/
structure Holds (u : Fin 4 → A) : Prop where
  pos : 0 < R.a ∧ 0 < R.b ∧ 0 < R.c ∧ 0 < R.k
  one : R.a • u 0 = R.x • u 1 + R.y • u 2 + R.h0 • u 3
  two : R.b • u 1 = R.z • u 2 + R.h1 • u 3
  three : R.c • u 2 = R.h2 • u 3
  four : R.k • u 3 = 0

/-- The element of number `v`. -/
def el (u : Fin 4 → A) (v : ℕ) : A :=
  (v / R.k / R.c / R.b) • u 0 + (v / R.k / R.c % R.b) • u 1 + (v / R.k % R.c) • u 2 +
    (v % R.k) • u 3

variable {R}

theorem div_smul_add {n m : ℕ} (a b : A) (h : m • a = b) : n • a = (n % m) • a + (n / m) • b := by
  conv_lhs => rw [← Nat.mod_add_div n m]
  rw [add_smul, mul_comm, mul_smul, h]

theorem Holds.el_norm (H : R.Holds u) (i j l t : ℕ) :
    R.el u (R.norm i j l t) = i • u 0 + j • u 1 + l • u 2 + t • u 3 := by
  obtain ⟨⟨pa, pb, pc, pk⟩, h1, h2, h3, h4⟩ := H
  have dm : ∀ {q r m : ℕ}, r < m → (q * m + r) / m = q ∧ (q * m + r) % m = r := fun {q r m} h => by
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, Nat.mul_add_mod,
      Nat.mod_eq_of_lt h]
    exact ⟨rfl, rfl⟩
  simp only [el, norm]
  rw [(dm (Nat.mod_lt _ pk)).1, (dm (Nat.mod_lt _ pk)).2, (dm (Nat.mod_lt _ pc)).1,
    (dm (Nat.mod_lt _ pc)).2, (dm (Nat.mod_lt _ pb)).1, (dm (Nat.mod_lt _ pb)).2]
  have k1 := div_smul_add (n := i) _ _ h1
  have k2 := div_smul_add (n := j + i / R.a * R.x) _ _ h2
  have k3 := div_smul_add (n := l + i / R.a * R.y + (j + i / R.a * R.x) / R.b * R.z) _ _ h3
  have k4 := div_smul_add (n := t + i / R.a * R.h0 + (j + i / R.a * R.x) / R.b * R.h1 +
    (l + i / R.a * R.y + (j + i / R.a * R.x) / R.b * R.z) / R.c * R.h2) _ _ h4
  generalize (l + i / R.a * R.y + (j + i / R.a * R.x) / R.b * R.z) / R.c = q2 at *
  generalize (j + i / R.a * R.x) / R.b = q1 at *
  generalize i / R.a = q0 at *
  linear_combination (norm := module) -k1 - k2 - k3 - k4

theorem Holds.norm_lt (H : R.Holds u) (i j l t : ℕ) :
    R.norm i j l t < R.a * R.b * R.c * R.k := by
  obtain ⟨⟨pa, pb, pc, pk⟩, -⟩ := H
  have go : ∀ {p q m n : ℕ}, p < m → q < n → p * n + q < m * n := fun {p q m n} h h' =>
    calc p * n + q < p * n + n := by omega
      _ = (p + 1) * n := by ring
      _ ≤ m * n := Nat.mul_le_mul_right _ h
  exact go (go (go (Nat.mod_lt _ pa) (Nat.mod_lt _ pb)) (Nat.mod_lt _ pc)) (Nat.mod_lt _ pk)

theorem Holds.el_nx (H : R.Holds u) : ∀ d < 8, ∀ v, R.el u (R.nx d v) = R.el u v + move u d := by
  intro d hd v
  have H' := H
  obtain ⟨⟨pa, pb, pc, pk⟩, h1, h2, h3, h4⟩ := H'
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero pa.ne'
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero pb.ne'
  obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero pc.ne'
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero pk.ne'
  have ea : R.a - 1 = a := by omega
  have eb : R.b - 1 = b := by omega
  have ec : R.c - 1 = c := by omega
  have ek : R.k - 1 = k := by omega
  rw [ha] at h1; rw [hb] at h2; rw [hc] at h3; rw [hk] at h4
  have el' : R.el u v = (v / R.k / R.c / R.b) • u 0 + (v / R.k / R.c % R.b) • u 1 +
    (v / R.k % R.c) • u 2 + (v % R.k) • u 3 := rfl
  rw [el']
  interval_cases d <;> simp only [nx, H.el_norm, move, ea, eb, ec, ek]
  · change _ = _ + u 0; module
  · change _ = _ + u 1; module
  · change _ = _ + u 2; module
  · change _ = _ + u 3; module
  · change _ = _ + -u 0
    linear_combination (norm := module) h1 + R.x • h2 + (R.x * R.z + R.y) • h3 +
      (R.x * (R.z * R.h2 + R.h1) + R.y * R.h2 + R.h0) • h4
  · change _ = _ + -u 1
    linear_combination (norm := module) h2 + R.z • h3 + (R.z * R.h2 + R.h1) • h4
  · change _ = _ + -u 2
    linear_combination (norm := module) h3 + R.h2 • h4
  · change _ = _ + -u 3
    linear_combination (norm := module) h4

theorem Holds.nx_lt (H : R.Holds u) (d v : ℕ) : R.nx d v < R.a * R.b * R.c * R.k := by
  unfold nx; simp only; split <;> exact H.norm_lt _ _ _ _

theorem el_zero : R.el u 0 = 0 := by simp [el]

/-- Every element has a number. -/
theorem Holds.surj (H : R.Holds u) (gen : AddSubgroup.closure (Set.range u) = ⊤) (x : A) :
    ∃ v < R.a * R.b * R.c * R.k, R.el u v = x := by
  have hx : x ∈ AddSubgroup.closure (Set.range u) := gen ▸ AddSubgroup.mem_top x
  induction hx using AddSubgroup.closure_induction_left with
  | zero =>
    obtain ⟨pa, pb, pc, pk⟩ := H.pos
    exact ⟨0, by positivity, el_zero⟩
  | add_left y hy z _ ih =>
    obtain ⟨r, rfl⟩ := hy
    obtain ⟨v, -, rfl⟩ := ih
    refine ⟨R.nx r v, H.nx_lt _ _, ?_⟩
    rw [H.el_nx r (by omega), move, ite_eq_left r.2, add_comm]
    congr 2; exact Fin.ext (Nat.mod_eq_of_lt r.2)
  | neg_add_cancel y hy z _ ih =>
    obtain ⟨r, rfl⟩ := hy
    obtain ⟨v, -, rfl⟩ := ih
    refine ⟨R.nx (4 + r) v, H.nx_lt _ _, ?_⟩
    rw [H.el_nx (4 + r) (by omega), move, ite_eq_right (by omega), add_comm]
    congr 3; exact Fin.ext (by change (4 + r.1) % 4 = r.1; omega)

theorem Holds.chart (H : R.Holds u) (gen : AddSubgroup.closure (Set.range u) = ⊤)
    (card : Nat.card A = R.a * R.b * R.c * R.k) :
    Chart u (R.a * R.b * R.c * R.k) (R.el u) R.nx :=
  ⟨card, el_zero, H.surj gen, H.nx_lt, H.el_nx⟩

/-! ### Any three steps have such numbers -/

theorem exists_order [Finite A] (H : AddSubgroup A) (v : A) :
    ∃ c : ℕ, 0 < c ∧ ∀ z : ℤ, z • v ∈ H ↔ (c : ℤ) ∣ z := by
  refine ⟨addOrderOf (QuotientAddGroup.mk' H v), addOrderOf_pos _, fun z => ?_⟩
  rw [addOrderOf_dvd_iff_zsmul_eq_zero, ← map_zsmul]
  exact (QuotientAddGroup.eq_zero_iff _).symm

theorem exists_small {H : AddSubgroup A} {v w : A} {c : ℕ} (pos : 0 < c)
    (hc : ∀ z : ℤ, z • v ∈ H ↔ (c : ℤ) ∣ z) (hw : w ∈ H ⊔ AddSubgroup.zmultiples v) :
    ∃ x < c, ∃ h ∈ H, w = x • v + h := by
  obtain ⟨h, hh, _, ⟨z, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hw
  have c0 : (c : ℤ) ≠ 0 := by omega
  have h1 := Int.emod_nonneg z c0
  have h2 := Int.emod_lt_of_pos z (show (0 : ℤ) < c by omega)
  have h3 := Int.emod_add_mul_ediv z c
  refine ⟨(z % c).toNat, by omega, (c * (z / c)) • v + h,
    H.add_mem ((hc _).2 (dvd_mul_right _ _)) hh, ?_⟩
  have h4 : (z % c).toNat • v = (z % c) • v := by
    rw [← natCast_zsmul, Int.toNat_of_nonneg h1]
  rw [h4, ← add_assoc, ← add_smul, h3, add_comm]

/-- **Any three steps have such numbers.** -/
theorem exists_rel [Finite A] (gen : AddSubgroup.closure (Set.range u) = ⊤) :
    ∃ R : Rel, R.Holds u ∧ R.k = addOrderOf (u 3) ∧ R.x < R.b ∧ R.y < R.c ∧ R.z < R.c ∧
      Nat.card A = R.a * R.b * R.c * R.k := by
  let H0 := AddSubgroup.zmultiples (u 3)
  let H1 := H0 ⊔ AddSubgroup.zmultiples (u 2)
  let H2 := H1 ⊔ AddSubgroup.zmultiples (u 1)
  obtain ⟨c, pc, hc⟩ := exists_order H0 (u 2)
  obtain ⟨b, pb, hb⟩ := exists_order H1 (u 1)
  obtain ⟨a, pa, ha⟩ := exists_order H2 (u 0)
  have pk : 0 < addOrderOf (u 3) := addOrderOf_pos _
  have hk : ∀ z : ℤ, z • u 3 ∈ (⊥ : AddSubgroup A) ↔ (addOrderOf (u 3) : ℤ) ∣ z := fun z => by
    rw [AddSubgroup.mem_bot, addOrderOf_dvd_iff_zsmul_eq_zero]
  have last : ∀ {w}, w ∈ H0 → ∃ t < addOrderOf (u 3), w = t • u 3 := fun {w} hw => by
    obtain ⟨t, ht, h, h0, e⟩ := exists_small (H := ⊥) pk hk (by rwa [bot_sup_eq])
    rw [AddSubgroup.mem_bot.1 h0, add_zero] at e
    exact ⟨t, ht, e⟩
  have m1 : a • u 0 ∈ H2 := by simpa using (ha a).2 dvd_rfl
  have m2 : b • u 1 ∈ H1 := by simpa using (hb b).2 dvd_rfl
  have m3 : c • u 2 ∈ H0 := by simpa using (hc c).2 dvd_rfl
  obtain ⟨x, hx, w, hw, e1⟩ := exists_small pb hb m1
  obtain ⟨y, hy, w', hw', e2⟩ := exists_small pc hc hw
  obtain ⟨h0, -, e3⟩ := last hw'
  obtain ⟨z, hz, w'', hw'', e4⟩ := exists_small pc hc m2
  obtain ⟨h1, -, e5⟩ := last hw''
  obtain ⟨h2, -, e6⟩ := last m3
  let R : Rel := ⟨a, x, y, b, z, c, h0, h1, h2, addOrderOf (u 3)⟩
  have H : R.Holds u := ⟨⟨pa, pb, pc, pk⟩, by rw [e1, e2, e3, add_assoc], by rw [e4, e5], e6,
    addOrderOf_nsmul_eq_zero _⟩
  refine ⟨R, H, rfl, hx, hy, hz, ?_⟩
  -- the numbers are different
  let F : Fin a × Fin b × Fin c × Fin (addOrderOf (u 3)) → A := fun q =>
    q.1.1 • u 0 + q.2.1.1 • u 1 + q.2.2.1.1 • u 2 + q.2.2.2.1 • u 3
  have eq : ∀ {i j m : ℕ}, i < m → j < m → (m : ℤ) ∣ i - j → i = j := fun {i j m} hi hj h => by
    have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega)
    omega
  have t0 : ∀ z : ℤ, z • u 3 ∈ H0 := fun z => ⟨z, rfl⟩
  have t1 : ∀ z : ℤ, z • u 2 ∈ H1 := fun z => AddSubgroup.mem_sup_right ⟨z, rfl⟩
  have t2 : ∀ z : ℤ, z • u 1 ∈ H2 := fun z => AddSubgroup.mem_sup_right ⟨z, rfl⟩
  have l1 : H0 ≤ H1 := le_sup_left
  have l2 : H1 ≤ H2 := le_sup_left
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨i, j, l, t⟩ ⟨i', j', l', t'⟩ e
      simp only [F] at e
      have k1 : i = i' := Fin.ext (eq i.2 i'.2 ((ha _).1 (by
        have : ((i.1 : ℤ) - i'.1) • u 0 = ((j'.1 : ℤ) - j.1) • u 1 + (((l'.1 : ℤ) - l.1) • u 2 +
          ((t'.1 : ℤ) - t.1) • u 3) := by linear_combination (norm := module) e
        rw [this]
        exact H2.add_mem (t2 _) (l2 (H1.add_mem (t1 _) (l1 (t0 _)))))))
      subst k1
      have k2 : j = j' := Fin.ext (eq j.2 j'.2 ((hb _).1 (by
        have : ((j.1 : ℤ) - j'.1) • u 1 = ((l'.1 : ℤ) - l.1) • u 2 +
          ((t'.1 : ℤ) - t.1) • u 3 := by linear_combination (norm := module) e
        rw [this]
        exact H1.add_mem (t1 _) (l1 (t0 _)))))
      subst k2
      have k3 : l = l' := Fin.ext (eq l.2 l'.2 ((hc _).1 (by
        have : ((l.1 : ℤ) - l'.1) • u 2 = ((t'.1 : ℤ) - t.1) • u 3 := by
          linear_combination (norm := module) e
        rw [this]
        exact t0 _)))
      subst k3
      have k4 : t = t' := Fin.ext (eq t.2 t'.2 ((hk _).1 (by
        have : ((t.1 : ℤ) - t'.1) • u 3 = 0 := by linear_combination (norm := module) e
        rw [this]
        exact AddSubgroup.zero_mem _)))
      rw [k4]
    · intro w
      obtain ⟨v, hv, rfl⟩ := H.surj gen w
      have hv : v < a * b * c * addOrderOf (u 3) := hv
      refine ⟨⟨⟨v / addOrderOf (u 3) / c / b, ?_⟩, ⟨v / addOrderOf (u 3) / c % b, Nat.mod_lt _ pb⟩,
        ⟨v / addOrderOf (u 3) % c, Nat.mod_lt _ pc⟩, ⟨v % addOrderOf (u 3), Nat.mod_lt _ pk⟩⟩, rfl⟩
      rw [Nat.div_lt_iff_lt_mul pb, Nat.div_lt_iff_lt_mul pc, Nat.div_lt_iff_lt_mul pk]
      exact hv
  rw [← Nat.card_congr (Equiv.ofBijective F bij)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, R]
  ring

/-! ### Sums that are multiples of `s` -/

/-- `v` times the three steps, as a multiple of `s`, if it is one. -/
def coef (R : Rel) (v : ℤ × ℤ × ℤ) : Option ℤ :=
  if v.1 % R.a = 0 then
    if (v.2.1 + v.1 / R.a * R.x) % R.b = 0 then
      if (v.2.2 + v.1 / R.a * R.y + (v.2.1 + v.1 / R.a * R.x) / R.b * R.z) % R.c = 0 then
        some (v.1 / R.a * R.h0 + (v.2.1 + v.1 / R.a * R.x) / R.b * R.h1 +
          (v.2.2 + v.1 / R.a * R.y + (v.2.1 + v.1 / R.a * R.x) / R.b * R.z) / R.c * R.h2)
      else none
    else none
  else none

/-- `v` times three steps. -/
def dot (v : ℤ × ℤ × ℤ) (w : Fin 4 → A) : A := v.1 • w 0 + v.2.1 • w 1 + v.2.2 • w 2

theorem Holds.dot_eq (H : R.Holds u) {v : ℤ × ℤ × ℤ} {t : ℤ} (h : R.coef v = some t) :
    dot v u = t • u 3 := by
  obtain ⟨-, h1, h2, h3, -⟩ := H
  have dv : ∀ {i m : ℤ}, i % m = 0 → i = m * (i / m) := fun {i m} h => by
    have := Int.emod_add_mul_ediv i m; omega
  unfold coef at h
  split_ifs at h with e1 e2 e3
  obtain rfl := Option.some.inj h
  have e1 := dv e1
  have e2 := dv e2
  have e3 := dv e3
  generalize (v.2.2 + v.1 / R.a * R.y + (v.2.1 + v.1 / R.a * R.x) / R.b * R.z) / R.c = q2 at *
  generalize (v.2.1 + v.1 / R.a * R.x) / R.b = q1 at *
  generalize v.1 / (R.a : ℤ) = q0 at *
  have e2 : v.2.1 = R.b * q1 - q0 * R.x := by linarith
  have e3 : v.2.2 = R.c * q2 - q0 * R.y - q1 * R.z := by linarith
  rw [dot, e1, e2, e3]
  linear_combination (norm := module) q0 • h1 + q1 • h2 + q2 • h3

/-! ### Other names for the steps -/

/-- The coefficients `v`, for the steps in another order. -/
def swap : ℕ → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ
  | 0, (i, j, l) => (i, j, l)
  | 1, (i, j, l) => (i, l, j)
  | 2, (i, j, l) => (j, i, l)
  | 3, (i, j, l) => (j, l, i)
  | 4, (i, j, l) => (l, i, j)
  | _, (i, j, l) => (l, j, i)

/-- The steps in another order: `swap` read from the other side. -/
def perm : ℕ → Fin 4 → Fin 4
  | 0 => ![0, 1, 2, 3]
  | 1 => ![0, 2, 1, 3]
  | 2 => ![1, 0, 2, 3]
  | 3 => ![2, 0, 1, 3]
  | 4 => ![1, 2, 0, 3]
  | _ => ![2, 1, 0, 3]

theorem perm_bijective (p : ℕ) : Function.Bijective (perm p) := by
  have h : ∀ q < 6, Function.Bijective (perm q) := by decide
  rcases p with _ | _ | _ | _ | _ | p
  exacts [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
    h 5 (by omega)]

/-- A sign: the binary digit `i` of `g`. -/
def sign (g i : ℕ) : ℤ := bif g.testBit i then -1 else 1

/-- The coefficients `v` for the steps with the names `g`: the binary digits 0 to 3 of `g` are signs
and the rest is an order. -/
def turn (g : ℕ) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  swap (g / 16) (sign g 0 * v.1, sign g 1 * v.2.1, sign g 2 * v.2.2)

/-- The steps with the names `g`. -/
def named (u : Fin 4 → A) (g : ℕ) : Fin 4 → A := fun i => sign g i • u (perm (g / 16) i)

theorem dot_turn (g : ℕ) (v : ℤ × ℤ × ℤ) : dot (turn g v) u = dot v (named u g) := by
  obtain ⟨i, j, l⟩ := v
  have e : ∀ p, dot (swap p (sign g 0 * i, sign g 1 * j, sign g 2 * l)) u =
      dot (i, j, l) fun r => sign g r • u (perm p r) := by
    intro p
    rcases p with _ | _ | _ | _ | _ | p <;> simp only [dot, swap] <;>
      change _ = i • sign g 0 • u _ + j • sign g 1 • u _ + l • sign g 2 • u _
    · change _ = i • sign g 0 • u 0 + j • sign g 1 • u 1 + l • sign g 2 • u 2; module
    · change _ = i • sign g 0 • u 0 + j • sign g 1 • u 2 + l • sign g 2 • u 1; module
    · change _ = i • sign g 0 • u 1 + j • sign g 1 • u 0 + l • sign g 2 • u 2; module
    · change _ = i • sign g 0 • u 2 + j • sign g 1 • u 0 + l • sign g 2 • u 1; module
    · change _ = i • sign g 0 • u 1 + j • sign g 1 • u 2 + l • sign g 2 • u 0; module
    · change _ = i • sign g 0 • u 2 + j • sign g 1 • u 1 + l • sign g 2 • u 0; module
  exact e _

theorem sign_or (g i : ℕ) : sign g i = 1 ∨ sign g i = -1 := by
  unfold sign; cases g.testBit i <;> simp

theorem named_three (g : ℕ) : named u g 3 = sign g 3 • u 3 := by
  have : perm (g / 16) 3 = 3 := by
    rcases g / 16 with _ | _ | _ | _ | _ | p <;> rfl
  rw [named, this]; rfl

theorem named_or (g : ℕ) (i : Fin 4) :
    named u g i = u (perm (g / 16) i) ∨ named u g i = -u (perm (g / 16) i) := by
  rcases sign_or g i with h | h <;> simp [named, h]

/-- What the steps must satisfy. -/
def Apart (u : Fin 4 → A) : Prop := Function.Injective u ∧ ∀ i j, u i + u j ≠ 0

theorem Apart.named (h : Apart u) (g : ℕ) : Apart (named u g) := by
  refine ⟨fun i j e => ?_, fun i j e => ?_⟩
  · by_contra ne
    have ne' := (perm_bijective (g / 16)).1.ne ne
    rcases named_or (u := u) g i with h1 | h1 <;> rcases named_or (u := u) g j with h2 | h2 <;>
      rw [h1, h2] at e
    · exact ne' (h.1 e)
    · exact h.2 _ _ (eq_neg_iff_add_eq_zero.1 e)
    · exact h.2 _ _ (neg_eq_iff_add_eq_zero.1 e)
    · exact ne' (h.1 (neg_injective e))
  · by_cases ij : i = j
    · subst ij
      rcases named_or (u := u) g i with h1 | h1 <;> rw [h1] at e
      · exact h.2 _ _ e
      · exact h.2 (perm (g / 16) i) _ (by rw [← neg_eq_zero, neg_add]; exact e)
    · have ne' := (perm_bijective (g / 16)).1.ne ij
      rcases named_or (u := u) g i with h1 | h1 <;> rcases named_or (u := u) g j with h2 | h2 <;>
        rw [h1, h2] at e
      · exact h.2 _ _ e
      · exact ne' (h.1 (add_neg_eq_zero.1 e))
      · exact ne' (h.1 (neg_add_eq_zero.1 e))
      · exact h.2 (perm (g / 16) i) _ (by rw [← neg_eq_zero, neg_add]; exact e)

theorem closure_named (gen : AddSubgroup.closure (Set.range u) = ⊤) (g : ℕ) :
    AddSubgroup.closure (Set.range (named u g)) = ⊤ := by
  rw [eq_top_iff, ← gen, AddSubgroup.closure_le]
  rintro _ ⟨j, rfl⟩
  obtain ⟨i, rfl⟩ := (perm_bijective (g / 16)).2 j
  have h1 : named u g i ∈ AddSubgroup.closure (Set.range (named u g)) :=
    AddSubgroup.subset_closure ⟨i, rfl⟩
  rcases named_or (u := u) g i with h | h <;> rw [h] at h1
  exacts [h1, neg_mem_iff.1 h1]

theorem _root_.FourWalks.circulantGraph_congr {S S' : Set A}
    (h : ∀ x, x ∈ S ∨ -x ∈ S ↔ x ∈ S' ∨ -x ∈ S') : circulantGraph S = circulantGraph S' := by
  ext v w
  have := h (v - w)
  rw [neg_sub] at this
  simp only [circulantGraph, fromRel_adj]
  rw [this]

theorem graph_named (g : ℕ) :
    circulantGraph (Set.range (named u g)) = circulantGraph (Set.range u) := by
  refine circulantGraph_congr fun x => ?_
  constructor
  · rintro (⟨i, h⟩ | ⟨i, h⟩) <;> rcases named_or (u := u) g i with h1 | h1 <;> rw [h1] at h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr ⟨_, by rw [← h, neg_neg]⟩
    · exact Or.inr ⟨_, h⟩
    · exact Or.inl ⟨_, neg_injective h⟩
  · rintro (⟨j, h⟩ | ⟨j, h⟩) <;> obtain ⟨i, rfl⟩ := (perm_bijective (g / 16)).2 j <;>
      rcases named_or (u := u) g i with h1 | h1
    · exact Or.inl ⟨i, h1.trans h⟩
    · exact Or.inr ⟨i, by rw [h1, h]⟩
    · exact Or.inr ⟨i, h1.trans h⟩
    · exact Or.inl ⟨i, by rw [h1, h, neg_neg]⟩

/-- The multiple `t` of `s`, from 0 to `k - 1`, for the names `g`. -/
def height (k g : ℕ) (t : ℤ) : ℕ := (sign g 3 * t % k).toNat

theorem height_spec {k : ℕ} (pos : 0 < k) (hk : k • u 3 = 0) (g : ℕ) (t : ℤ) :
    t • u 3 = height k g t • named u g 3 := by
  have h1 := Int.emod_nonneg (sign g 3 * t) (show (k : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_add_mul_ediv (sign g 3 * t) k
  have h3 : sign g 3 * sign g 3 = 1 := by rcases sign_or g 3 with h | h <;> rw [h] <;> rfl
  have h4 : (height k g t : ℤ) = sign g 3 * t - k * (sign g 3 * t / k) := by
    rw [height, Int.toNat_of_nonneg h1]; omega
  rw [← natCast_zsmul, h4, named_three, smul_smul, sub_mul, mul_right_comm, h3, one_mul, sub_smul,
    show (k : ℤ) * (sign g 3 * t / k) * sign g 3 = (sign g 3 * t / k * sign g 3) * k by ring,
    mul_smul, natCast_zsmul, hk, smul_zero, sub_zero]

/-- **The relations of `R'` for the steps with other names**, from those of `R`. -/
theorem Holds.to (H : R.Holds u) {R' : Rel} (pos : 0 < R'.a ∧ 0 < R'.b ∧ 0 < R'.c)
    (hk : R'.k = R.k) {g : ℕ} {t0 t1 t2 : ℤ}
    (e0 : R.coef (turn g (R'.a, -(R'.x : ℤ), -(R'.y : ℤ))) = some t0)
    (e1 : R.coef (turn g (0, R'.b, -(R'.z : ℤ))) = some t1)
    (e2 : R.coef (turn g (0, 0, R'.c)) = some t2) (h0 : R'.h0 = height R.k g t0)
    (h1 : R'.h1 = height R.k g t1) (h2 : R'.h2 = height R.k g t2) : R'.Holds (named u g) := by
  have pk := H.pos.2.2.2
  have f0 := H.dot_eq e0
  have f1 := H.dot_eq e1
  have f2 := H.dot_eq e2
  rw [height_spec pk H.four g, dot_turn, dot] at f0 f1 f2
  refine ⟨⟨pos.1, pos.2.1, pos.2.2, hk ▸ pk⟩, ?_, ?_, ?_, ?_⟩
  · rw [h0]; linear_combination (norm := module) f0
  · rw [h1]; linear_combination (norm := module) f1
  · rw [h2]; linear_combination (norm := module) f2
  · rw [hk, named_three, smul_comm, H.four, smul_zero]

/-- Whether a sum is a multiple of `s` does not depend on the heights. -/
theorem coef_isSome {R R' : Rel} (h : R.a = R'.a ∧ R.x = R'.x ∧ R.y = R'.y ∧ R.b = R'.b ∧
    R.z = R'.z ∧ R.c = R'.c) (v : ℤ × ℤ × ℤ) : (R.coef v).isSome = (R'.coef v).isSome := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold coef
  rw [h1, h2, h3, h4, h5, h6]
  split_ifs <;> rfl

end Rel

/-! ### Lists of groups -/

/-- The groups with the same relations modulo `s`: the numbers of `Rel`, names of the steps keeping
these relations, and four walks for some heights. -/
structure Sheet where
  (a x y b z c : ℕ)
  /-- Names that can be tried. -/
  names : List ℕ
  /-- Three heights and four walks. -/
  walks : List ((ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ)

namespace Sheet

/-- The group with the heights `h`. -/
def rel (T : Sheet) (k : ℕ) (h : ℕ × ℕ × ℕ) : Rel :=
  ⟨T.a, T.x, T.y, T.b, T.z, T.c, h.1, h.2.1, h.2.2, k⟩

/-- The heights for the names `g`, if these keep the relations. -/
def image (T : Sheet) (R : Rel) (g : ℕ) : Option (ℕ × ℕ × ℕ) :=
  match R.coef (Rel.turn g (T.a, -(T.x : ℤ), -(T.y : ℤ))),
    R.coef (Rel.turn g (0, T.b, -(T.z : ℤ))), R.coef (Rel.turn g (0, 0, T.c)) with
  | some t0, some t1, some t2 =>
    some (Rel.height R.k g t0, Rel.height R.k g t1, Rel.height R.k g t2)
  | _, _, _ => none

/-- Two steps, or a step and its opposite, are in the same class modulo `s`. -/
def close (R : Rel) : Bool :=
  [((1 : ℤ), (0 : ℤ), (0 : ℤ)), (0, 1, 0), (0, 0, 1), (2, 0, 0), (0, 2, 0), (0, 0, 2), (1, 1, 0),
    (1, -1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1)].any fun v => (R.coef v).isSome

/-- What the kernel checks: every three steps with `n` classes have, under other names, the
relations of a sheet. -/
def reach (n : ℕ) (S : List Sheet) : Bool :=
  (List.range (n + 1)).all fun a => (List.range (n + 1)).all fun b =>
    (List.range (n + 1)).all fun c => !(a * b * c == n) || (List.range b).all fun x =>
      (List.range c).all fun y => (List.range c).all fun z =>
        close ⟨a, x, y, b, z, c, 0, 0, 0, 1⟩ || S.any fun T =>
          (List.range 6).any fun p => (List.range 8).any fun e =>
            (T.image ⟨a, x, y, b, z, c, 0, 0, 0, 1⟩ (16 * p + e)).isSome

/-- What the kernel checks: all heights lead to one with walks. -/
def covers (k : ℕ) (T : Sheet) : Bool :=
  (List.range k).all fun h0 => (List.range k).all fun h1 => (List.range k).all fun h2 =>
    T.names.any fun g => match T.image (T.rel k (h0, h1, h2)) g with
      | some h => T.walks.any fun w => w.1 == h
      | none => false

/-- What the kernel checks: the walks are good. -/
def good (k : ℕ) (T : Sheet) : Bool :=
  T.walks.all fun w => Good (T.a * T.b * T.c * k) (T.rel k w.1).fast
    ![w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2]

variable {A : Type v} [AddCommGroup A] {u : Fin 4 → A} {T : Sheet} {R : Rel}

theorem image_spec {g : ℕ} {h : ℕ × ℕ × ℕ} (e : T.image R g = some h) : ∃ t0 t1 t2 : ℤ,
    R.coef (Rel.turn g (T.a, -(T.x : ℤ), -(T.y : ℤ))) = some t0 ∧
    R.coef (Rel.turn g (0, T.b, -(T.z : ℤ))) = some t1 ∧
    R.coef (Rel.turn g (0, 0, T.c)) = some t2 ∧
    h = (Rel.height R.k g t0, Rel.height R.k g t1, Rel.height R.k g t2) := by
  unfold image at e
  split at e
  · exact ⟨_, _, _, by assumption, by assumption, by assumption, (Option.some.inj e).symm⟩
  · simp at e

theorem holds_of_image (H : R.Holds u) (pos : 0 < T.a ∧ 0 < T.b ∧ 0 < T.c) {g : ℕ}
    {h : ℕ × ℕ × ℕ} (e : T.image R g = some h) : (T.rel R.k h).Holds (Rel.named u g) := by
  obtain ⟨t0, t1, t2, e0, e1, e2, rfl⟩ := image_spec e
  exact H.to (R' := T.rel R.k _) pos rfl e0 e1 e2 rfl rfl rfl

theorem image_isSome {R' : Rel} (h : R.a = R'.a ∧ R.x = R'.x ∧ R.y = R'.y ∧ R.b = R'.b ∧
    R.z = R'.z ∧ R.c = R'.c) {g : ℕ} (e : (T.image R' g).isSome) : (T.image R g).isSome := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 e
  obtain ⟨t0, t1, t2, e0, e1, e2, -⟩ := image_spec hw
  have go : ∀ {v t}, R'.coef v = some t → ∃ t', R.coef v = some t' := fun {v t} e =>
    Option.isSome_iff_exists.1 (by rw [Rel.coef_isSome h, e]; rfl)
  obtain ⟨_, f0⟩ := go e0
  obtain ⟨_, f1⟩ := go e1
  obtain ⟨_, f2⟩ := go e2
  simp only [image, f0, f1, f2, Option.isSome_some]

/-- **Three steps and `s`**, from a list that the kernel has checked. -/
theorem isHamiltonDecomposableInto_range [Finite A] {n k : ℕ} {S : List Sheet} (hk : 3 ≤ k)
    (order : addOrderOf (u 3) = k) (index : (AddSubgroup.zmultiples (u 3)).index = n)
    (gen : AddSubgroup.closure (Set.range u) = ⊤) (ap : Rel.Apart u)
    (far : ∀ v ∈ [((1 : ℤ), (0 : ℤ), (0 : ℤ)), (0, 1, 0), (0, 0, 1), (2, 0, 0), (0, 2, 0),
      (0, 0, 2), (1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1)],
      Rel.dot v u ∉ AddSubgroup.zmultiples (u 3))
    (size : ∀ T ∈ S, T.a * T.b * T.c = n) (h1 : reach n S = true)
    (h2 : ∀ T ∈ S, T.covers k = true) (h3 : ∀ T ∈ S, T.good k = true) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (Set.range u)) 4 := by
  obtain ⟨R, H, Rk, Rx, Ry, Rz, card⟩ := Rel.exists_rel gen
  rw [order] at Rk
  have cA : Nat.card A = n * k := by
    rw [← AddSubgroup.card_mul_index (AddSubgroup.zmultiples (u 3)), index, Nat.card_zmultiples,
      order, mul_comm]
  have n0 : 0 < n := Nat.pos_of_ne_zero (index ▸ AddSubgroup.index_ne_zero_of_finite)
  have abc : R.a * R.b * R.c = n := by
    rw [cA, Rk] at card
    exact (Nat.eq_of_mul_eq_mul_right (by omega) card).symm
  obtain ⟨pa, pb, pc, pk⟩ := H.pos
  have la : R.a ≤ n := Nat.le_of_dvd n0 ⟨R.b * R.c, by rw [← abc, mul_assoc]⟩
  have lb : R.b ≤ n := Nat.le_of_dvd n0 ⟨R.a * R.c, by rw [← abc]; ring⟩
  have lc : R.c ≤ n := Nat.le_of_dvd n0 ⟨R.a * R.b, by rw [← abc]; ring⟩
  -- the sheet
  simp only [reach, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, List.any_eq_true] at h1
  have key := ((h1 R.a (by omega) R.b (by omega) R.c (by omega)).resolve_left (by simp [abc]))
    R.x Rx R.y Ry R.z Rz
  have same : R.a = (⟨R.a, R.x, R.y, R.b, R.z, R.c, 0, 0, 0, 1⟩ : Rel).a ∧
      R.x = (⟨R.a, R.x, R.y, R.b, R.z, R.c, 0, 0, 0, 1⟩ : Rel).x ∧
      R.y = (⟨R.a, R.x, R.y, R.b, R.z, R.c, 0, 0, 0, 1⟩ : Rel).y ∧
      R.b = (⟨R.a, R.x, R.y, R.b, R.z, R.c, 0, 0, 0, 1⟩ : Rel).b ∧
      R.z = (⟨R.a, R.x, R.y, R.b, R.z, R.c, 0, 0, 0, 1⟩ : Rel).z ∧
      R.c = (⟨R.a, R.x, R.y, R.b, R.z, R.c, 0, 0, 0, 1⟩ : Rel).c := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have nc : ¬ close ⟨R.a, R.x, R.y, R.b, R.z, R.c, 0, 0, 0, 1⟩ = true := fun h => by
    obtain ⟨v, hv, h⟩ := List.any_eq_true.1 h
    rw [← Rel.coef_isSome same] at h
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h
    exact far v hv ⟨t, (H.dot_eq ht).symm⟩
  obtain ⟨T, hT, p, -, e, -, h⟩ := key.resolve_left nc
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (image_isSome same h)
  have pT : 0 < T.a ∧ 0 < T.b ∧ 0 < T.c := by
    have h := size T hT
    refine ⟨Nat.pos_of_ne_zero fun h' => ?_, Nat.pos_of_ne_zero fun h' => ?_,
      Nat.pos_of_ne_zero fun h' => ?_⟩ <;> rw [h'] at h <;> simp at h <;> omega
  have H' := holds_of_image H pT hw
  rw [Rk] at H'
  -- the heights
  have hh : w.1 < k ∧ w.2.1 < k ∧ w.2.2 < k := by
    obtain ⟨t0, t1, t2, -, -, -, rfl⟩ := image_spec hw
    have : ∀ g t, Rel.height R.k g t < k := fun g t => by
      have h1 := Int.emod_lt_of_pos (Rel.sign g 3 * t) (show (0 : ℤ) < R.k by omega)
      have h2 := Int.emod_nonneg (Rel.sign g 3 * t) (show (R.k : ℤ) ≠ 0 by omega)
      rw [Rel.height]; omega
    exact ⟨this _ _, this _ _, this _ _⟩
  have c := h2 T hT
  simp only [covers, List.all_eq_true, List.mem_range, List.any_eq_true] at c
  obtain ⟨g, -, c⟩ := c w.1 hh.1 w.2.1 hh.2.1 w.2.2 hh.2.2
  split at c
  · rename_i h' hh'
    obtain ⟨W, hW, e'⟩ := List.any_eq_true.1 c
    obtain rfl := eq_of_beq e'
    have H'' := holds_of_image H' pT hh'
    have gen' := Rel.closure_named (Rel.closure_named gen (16 * p + e)) g
    have ap' := (ap.named (16 * p + e)).named g
    have ok := List.all_eq_true.1 (h3 T hT) W hW
    have ch := H''.chart gen' (by
      change Nat.card A = T.a * T.b * T.c * k
      rw [cA, size T hT])
    have := ch.isHamiltonDecomposableInto (by
      change 3 ≤ T.a * T.b * T.c * k
      rw [size T hT]
      calc 3 ≤ k := hk
        _ ≤ n * k := Nat.le_mul_of_pos_left _ n0) ap'.1 ap'.2 ok
    rwa [Rel.graph_named, Rel.graph_named] at this
  · exact absurd c (by simp)

/-- Six steps, none its own opposite, are three steps and their opposites. -/
theorem exists_three_of_six {L : Finset A} (six : L.card = 6) (neg : ∀ x ∈ L, -x ∈ L)
    (own : ∀ x ∈ L, x + x ≠ 0) : ∃ a ∈ L, ∃ b ∈ L, ∃ c ∈ L, (b ≠ a ∧ b ≠ -a) ∧ (c ≠ a ∧ c ≠ -a) ∧
      (c ≠ b ∧ c ≠ -b) ∧ ∀ x ∈ L, x = a ∨ x = -a ∨ x = b ∨ x = -b ∨ x = c ∨ x = -c := by
  classical
  have pair : ∀ x ∈ L, x ≠ -x := fun x hx h => own x hx (eq_neg_iff_add_eq_zero.1 h)
  have cut : ∀ K : Finset A, K.Nonempty → K ⊆ L → (∀ x ∈ K, -x ∈ K) → ∃ a ∈ K,
      ((K.erase a).erase (-a)).card + 2 = K.card ∧
        ∀ x ∈ (K.erase a).erase (-a), -x ∈ (K.erase a).erase (-a) := by
    rintro K ⟨a, ha⟩ sub hK
    have h1 : -a ∈ K.erase a := Finset.mem_erase.2 ⟨(pair a (sub ha)).symm, hK a ha⟩
    refine ⟨a, ha, ?_, fun x hx => ?_⟩
    · have h2 := Finset.card_erase_add_one h1
      have h3 := Finset.card_erase_add_one ha
      omega
    · simp only [Finset.mem_erase] at hx ⊢
      exact ⟨fun h => hx.2.1 (neg_injective h), fun h => hx.1 (by rw [← h, neg_neg]),
        hK x hx.2.2⟩
  obtain ⟨a, ha, c1, n1⟩ := cut L (Finset.card_pos.1 (by omega)) subset_rfl neg
  have s1 : (L.erase a).erase (-a) ⊆ L := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  obtain ⟨b, hb, c2, n2⟩ := cut _ (Finset.card_pos.1 (by omega)) s1 n1
  set K := (L.erase a).erase (-a)
  have s2 : (K.erase b).erase (-b) ⊆ K := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  obtain ⟨c, hc, c3, -⟩ := cut _ (Finset.card_pos.1 (by omega)) (s2.trans s1) n2
  set K' := (K.erase b).erase (-b)
  have e3 : (K'.erase c).erase (-c) = ∅ := Finset.card_eq_zero.1 (by omega)
  have mK : ∀ {x}, x ∈ K ↔ x ≠ -a ∧ x ≠ a ∧ x ∈ L := by simp [K]
  have mK' : ∀ {x}, x ∈ K' ↔ x ≠ -b ∧ x ≠ b ∧ x ∈ K := by simp [K']
  have h1 := mK.1 hb
  have h2 := mK'.1 hc
  have h3 := mK.1 h2.2.2
  refine ⟨a, ha, b, h1.2.2, c, h3.2.2, ⟨h1.2.1, h1.1⟩, ⟨h3.2.1, h3.1⟩, ⟨h2.2.1, h2.1⟩,
    fun x hx => ?_⟩
  by_contra H
  push Not at H
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := H
  have : x ∈ (K'.erase c).erase (-c) := by
    simp only [Finset.mem_erase, mK', mK]
    exact ⟨g6, g5, g4, g3, g2, g1, hx⟩
  rw [e3] at this
  simp at this

/-- **Six steps over few classes**, from a list that the kernel has checked. The six steps `L`, none
its own opposite, are in six different classes modulo `s`, none of them the class of 0. With `s`, of
order `k`, they generate the group, and there are `n` classes. -/
theorem isHamiltonDecomposableInto [Finite A] {s : A} {n k : ℕ} {S : List Sheet} (hk : 3 ≤ k)
    (size : S.all (fun T => T.a * T.b * T.c == n) = true) (h1 : reach n S = true)
    (h2 : S.all (covers k) = true) (h3 : S.all (good k) = true)
    {L : Finset A} (six : L.card = 6) (neg : ∀ x ∈ L, -x ∈ L) (own : ∀ x ∈ L, x + x ≠ 0)
    (order : addOrderOf s = k) (index : (AddSubgroup.zmultiples s).index = n)
    (zero : ∀ x ∈ L, x ∉ AddSubgroup.zmultiples s)
    (sep : ∀ x ∈ L, ∀ y ∈ L, x - y ∈ AddSubgroup.zmultiples s → x = y)
    (gen : AddSubgroup.closure (insert s (L : Set A)) = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert s (L : Set A))) 4 := by
  obtain ⟨a, ha, b, hb, c, hc, ba, ca, cb, all⟩ := exists_three_of_six six neg own
  let u : Fin 4 → A := ![a, b, c, s]
  have ran : Set.range u = {a, b, c, s} := by
    simp only [u, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
  have graph : circulantGraph (insert s (L : Set A)) = circulantGraph (Set.range u) := by
    refine circulantGraph_congr fun x => ?_
    have im : ∀ y, y ∈ insert s (L : Set A) → y ∈ Set.range u ∨ -y ∈ Set.range u := by
      rintro y (rfl | hy)
      · exact Or.inl ⟨3, rfl⟩
      · rw [ran]
        rcases all y hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have im' : ∀ y, y ∈ Set.range u → y ∈ insert s (L : Set A) := by
      rw [ran]
      rintro y (rfl | rfl | rfl | rfl)
      exacts [Or.inr ha, Or.inr hb, Or.inr hc, Or.inl rfl]
    constructor
    · rintro (h | h)
      · exact im x h
      · exact (im _ h).symm.imp_left fun h => by rwa [neg_neg] at h
    · exact Or.imp (im' x) (im' _)
  have gen' : AddSubgroup.closure (Set.range u) = ⊤ := by
    rw [eq_top_iff, ← gen, AddSubgroup.closure_le]
    have hm : ∀ {y}, y ∈ ({a, b, c, s} : Set A) → y ∈ AddSubgroup.closure (Set.range u) :=
      fun h => AddSubgroup.subset_closure (ran ▸ h)
    rintro y (rfl | hy)
    · exact hm (by simp)
    · rcases all y hy with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hm (by simp), neg_mem (hm (by simp)), hm (by simp), neg_mem (hm (by simp)),
        hm (by simp), neg_mem (hm (by simp))]
  -- the classes
  have sums : ∀ x ∈ L, ∀ y ∈ L, x ≠ -y → x + y ∉ AddSubgroup.zmultiples s := fun x hx y hy ne h =>
    ne (sep x hx (-y) (neg y hy) (by rwa [sub_neg_eq_add]))
  have diffs : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → x - y ∉ AddSubgroup.zmultiples s := fun x hx y hy ne h =>
    ne (sep x hx y hy h)
  have self : ∀ x ∈ L, x ≠ -x := fun x hx h => own x hx (eq_neg_iff_add_eq_zero.1 h)
  have hs : s ∈ AddSubgroup.zmultiples s := AddSubgroup.mem_zmultiples s
  have flip : ∀ {x y : A}, x ≠ -y → y ≠ -x := fun h h' => h (by rw [h', neg_neg])
  have ss : s + s ≠ 0 := fun h => by
    have := addOrderOf_le_of_nsmul_eq_zero (x := s) two_pos (by rw [two_nsmul, h])
    omega
  have u3 : ∀ x ∈ L, x ≠ s ∧ x + s ≠ 0 := fun x hx => ⟨fun h => zero x hx (h ▸ hs), fun h =>
    zero x hx (by rw [eq_neg_of_add_eq_zero_left h]; exact neg_mem hs)⟩
  have nz : ∀ {x : A}, x ∉ AddSubgroup.zmultiples s → x ≠ 0 := fun h h' =>
    h (h' ▸ AddSubgroup.zero_mem _)
  have ap : Rel.Apart u := by
    constructor
    · intro i j h
      fin_cases i <;> fin_cases j <;> first | rfl | exfalso
      exacts [ba.1 h.symm, ca.1 h.symm, (u3 a ha).1 h, ba.1 h, cb.1 h.symm, (u3 b hb).1 h, ca.1 h,
        cb.1 h, (u3 c hc).1 h, (u3 a ha).1 h.symm, (u3 b hb).1 h.symm, (u3 c hc).1 h.symm]
    · intro i j
      fin_cases i <;> fin_cases j
      exacts [own a ha, nz (sums a ha b hb (flip ba.2)), nz (sums a ha c hc (flip ca.2)),
        (u3 a ha).2, nz (sums b hb a ha ba.2), own b hb, nz (sums b hb c hc (flip cb.2)),
        (u3 b hb).2, nz (sums c hc a ha ca.2), nz (sums c hc b hb cb.2), own c hc, (u3 c hc).2,
        fun h => (u3 a ha).2 (add_comm a s ▸ h), fun h => (u3 b hb).2 (add_comm b s ▸ h),
        fun h => (u3 c hc).2 (add_comm c s ▸ h), ss]
  rw [graph]
  refine isHamiltonDecomposableInto_range hk order index gen' ap ?_
    (fun T hT => eq_of_beq (List.all_eq_true.1 size T hT)) h1 (List.all_eq_true.1 h2)
    (List.all_eq_true.1 h3)
  have d : ∀ i j l : ℤ, Rel.dot (i, j, l) u = i • a + j • b + l • c := fun i j l => rfl
  simp only [List.forall_mem_cons, d, one_smul, zero_smul, add_zero, zero_add, two_smul, neg_smul,
    ← sub_eq_add_neg, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨zero a ha, zero b hb, zero c hc, sums a ha a ha (self a ha), sums b hb b hb (self b hb),
    sums c hc c hc (self c hc), sums a ha b hb (flip ba.2), diffs a ha b hb ba.1.symm,
    sums a ha c hc (flip ca.2), diffs a ha c hc ca.1.symm, sums b hb c hc (flip cb.2),
    diffs b hb c hc cb.1.symm⟩

end Sheet

end FourWalks
