module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs

/-!
# A turning order of `ℤ/p`

Let `t` be a residue modulo an odd `p` with `t² + t + 1 = 0`. The steps `±1`, `±t`, `±t²` make
`ℤ/p` a triangular grid folded up, with three axes. A *turning order* goes through all of `ℤ/p`,
each residue once, by such steps, and never steps twice in a row along the same axis.

**Theorem** (`exists_turning_order`). There is one for every odd `p > 1` and every such `t`.

`HasTurningOrder` states the notion for steps `± tⁱ`, `i` modulo any `q`, with `i` moving by one
each time; for `q = 3` that is the above (`hasTurningOrder_three`). For `q ≥ 5` it is open in
general; `FairOrderPQSmall.lean` has it for `p q < 1000`, from tables.

Proof (`notes/problems/gillibert-fair-traversal.md`, "One line outside N"). Write the residues as
`κ t`, and pair each *bottom* `2j - 1` with the *top* `2j` above it. With `m = 1/t`, adding `1` or
`1 + t` to a bottom leads to a top, and on the numbers `j` this is a rotation of `ℤ/H`, with `H` =
`(p + 1)/2` (`m` even) or `(p - 1)/2` (`m` odd). `exists_cycles_walk` walks the cycles of a
rotation one after the other, each from `j` round to `j` itself, then on to `j + 1`. So the order
is bottom, top, bottom, top, …: the step from a bottom to a top is `1` or `1 + t = -t²`, that from
a top to a bottom is `-t` (in the pair) or `t` (to the next pair), and the axes alternate. The
residue `0` is the top of the pair `j = 0`, whose bottom is left out (`m` even), or the bottom of
the pair `j = (p + 1)/2`, which comes last (`m` odd).

Ours (no source): the statement and the proof. Used for the groups of order `3p`
(`FairOrderThreePrime.lean`).
-/

@[expose] public section

namespace TurningOrder

/-- **A turning order** of `ℤ/p` for a residue `t` and an exponent modulo `q`: the residues
`x 0, …, x (p - 1)` are all different, the step from `x k` to `x (k + 1)` is `± t ^ l (k + 1)`, and
the exponent `l` moves by `1` or `-1` modulo `q` each time. (In use `t ^ q = 1`.) -/
def HasTurningOrder (p q : ℕ) (t : ZMod p) : Prop :=
  ∃ (x : ℕ → ZMod p) (l : ℕ → ZMod q), (∀ i < p, ∀ j < p, x i = x j → i = j) ∧
    (∀ k, l (k + 1) = l k + 1 ∨ l (k + 1) = l k - 1) ∧
    ∀ k, k + 1 < p → x (k + 1) = x k + t ^ (l (k + 1)).val ∨
      x (k + 1) = x k - t ^ (l (k + 1)).val

/-- **The cycles of a rotation, one after the other.** The rotation by `s` of the residues below
`H` has `d = gcd s H` cycles. The walk `a 0, b 0 = a 1, b 1 = a 2, …` follows the rotation from `o`
round to `o` itself, goes on from `o + 1`, and so on for `d` cycles; `a k` is where the `k`-th step
of the rotation starts and `b k` where it ends. -/
theorem exists_cycles_walk {H s o : ℕ} (hH : 0 < H) (hs : s < H) (ho : o + s.gcd H ≤ H) :
    ∃ a b : ℕ → ℕ, (∀ k < H, a k < H) ∧ (∀ k < H, b k < H) ∧
      (∀ k < H, b k = a k + s ∨ b k + H = a k + s) ∧
      (∀ i < H, ∀ j < H, a i = a j → i = j) ∧ (∀ i < H, ∀ j < H, b i = b j → i = j) ∧
      (∀ k < H, a (k + 1) = b k ∨ a (k + 1) = b k + 1) ∧ a 0 = o ∧ a H = o + s.gcd H := by
  obtain ⟨d, hd⟩ : ∃ d, d = s.gcd H := ⟨_, rfl⟩
  rw [← hd] at ho ⊢
  have hd0 : 0 < d := hd ▸ Nat.gcd_pos_of_pos_right s hH
  obtain ⟨e, he⟩ : d ∣ H := hd ▸ Nat.gcd_dvd_right s H
  obtain ⟨s', hs'⟩ : d ∣ s := hd ▸ Nat.gcd_dvd_left s H
  have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hcop : Nat.Coprime e s' := by
    have h1 : d * Nat.gcd s' e = d * 1 := by rw [← Nat.gcd_mul_left, ← hs', ← he, ← hd, mul_one]
    exact (Nat.gcd_comm e s').trans (Nat.eq_of_mul_eq_mul_left hd0 h1)
  let f : ℕ → ℕ → ℕ := fun c i => (o + c + i * s) % H
  have hf : ∀ c i, f c i < H := fun c i => Nat.mod_lt _ hH
  have hdiv : ∀ k < H, k / e < d := fun k hk => by rwa [Nat.div_lt_iff_lt_mul he0, ← he]
  have hrot : ∀ c i, f c (i + 1) = f c i + s ∨ f c (i + 1) + H = f c i + s := by
    intro c i
    have h1 : f c (i + 1) = (f c i + s) % H := by
      simp only [f, Nat.mod_add_mod]; congr 1; ring
    have := hf c i
    rcases Nat.lt_or_ge (f c i + s) H with h2 | h2
    · left; rw [h1, Nat.mod_eq_of_lt h2]
    · right; rw [h1, Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)]; omega
  have hinj : ∀ i < H, ∀ j < H, f (i / e) (i % e) = f (j / e) (j % e) → i = j := by
    intro i hi j hj h
    have h1 : o + i / e + i % e * s ≡ o + j / e + j % e * s [MOD H] := h
    have h2 : i / e = j / e := by
      have h3 := h1.of_dvd (he ▸ dvd_mul_right d e)
      have h4 : ∀ x y, o + x + y * s ≡ o + x [MOD d] := fun x y => by
        have : y * s ≡ 0 [MOD d] :=
          (Nat.modEq_zero_iff_dvd).2 (hs' ▸ (dvd_mul_right d s').mul_left y)
        simpa using this.add_left (o + x)
      have h5 := Nat.ModEq.add_left_cancel' o ((h4 _ _).symm.trans (h3.trans (h4 _ _)))
      exact h5.eq_of_lt_of_lt (hdiv i hi) (hdiv j hj)
    rw [h2] at h1
    have h3 := Nat.ModEq.add_left_cancel' _ h1
    rw [hs', he, mul_left_comm, mul_left_comm (j % e)] at h3
    have h4 := Nat.ModEq.mul_left_cancel' hd0.ne' h3
    have h5 := Nat.ModEq.cancel_right_of_coprime hcop h4
    have h6 := h5.eq_of_lt_of_lt (Nat.mod_lt _ he0) (Nat.mod_lt _ he0)
    rw [← Nat.mod_add_div i e, ← Nat.mod_add_div j e, h2, h6]
  have hback : ∀ c < d, f c e = o + c := by
    intro c hc
    have : e * s = H * s' := by rw [hs', he]; ring
    simp only [f]
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hstart : ∀ c < d, f c 0 = o + c := by
    intro c hc
    simp only [f]
    rw [zero_mul, add_zero, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨a, ha, haH⟩ : ∃ a : ℕ → ℕ, (∀ k < H, a k = f (k / e) (k % e)) ∧ a H = o + d :=
    ⟨fun k => if k < H then f (k / e) (k % e) else o + d, fun k hk => ite_eq_left hk,
      ite_eq_right (lt_irrefl H)⟩
  refine ⟨a, fun k => f (k / e) (k % e + 1),
    fun k hk => ?_, fun k _ => hf _ _, fun k hk => ?_, fun i hi j hj h => ?_,
    fun i hi j hj h => ?_, fun k hk => ?_, ?_, haH⟩
  · rw [ha k hk]; exact hf _ _
  · rw [ha k hk]; exact hrot _ _
  · rw [ha i hi, ha j hj] at h; exact hinj i hi j hj h
  · refine hinj i hi j hj ?_
    simp only at h
    have h1 := hrot (i / e) (i % e)
    have h2 := hrot (j / e) (j % e)
    have := hf (i / e) (i % e)
    have := hf (j / e) (j % e)
    omega
  · have hm := Nat.mod_add_div k e
    have hme := Nat.mod_lt k he0
    rcases Nat.lt_or_ge (k % e + 1) e with h1 | h1
    · left
      have h2 : (k + 1) / e = k / e ∧ (k + 1) % e = k % e + 1 :=
        (Nat.div_mod_unique he0).2 ⟨by omega, h1⟩
      have h3 : k + 1 < H := by
        have h4 : e * (k / e + 1) ≤ e * d := Nat.mul_le_mul_left e (hdiv k hk)
        rw [he, mul_comm d e]
        rw [mul_add] at h4
        omega
      rw [ha _ h3, h2.1, h2.2]
    · right
      have h2 : (k + 1) / e = k / e + 1 ∧ (k + 1) % e = 0 :=
        (Nat.div_mod_unique he0).2 ⟨by rw [mul_add]; omega, he0⟩
      have h5 : f (k / e) (k % e + 1) = o + k / e := by
        rw [show k % e + 1 = e by omega, hback _ (hdiv k hk)]
      simp only [h5]
      rcases Nat.lt_or_ge (k + 1) H with h3 | h3
      · have h4 := hdiv _ h3
        rw [h2.1] at h4
        rw [ha _ h3, h2.1, h2.2, hstart _ h4, add_assoc]
      · have h4 : k / e + 1 = d := by
          rw [← h2.1, show k + 1 = H by omega, he, Nat.mul_div_cancel _ he0]
        rw [show k + 1 = H by omega, haH]
        omega
  · rw [ha 0 hH, Nat.zero_div, Nat.zero_mod]
    exact hstart 0 hd0

/-- **A turning order of `ℤ/p`.** For an odd `p > 1` and a residue `t` with `t² + t + 1 = 0`, the
residues `x 0, …, x (p - 1)` are all different, the step from `x k` to `x (k + 1)` is
`± t ^ l (k + 1)`, and `l k ≠ l (k + 1)`: no two steps in a row are along the same axis. -/
theorem exists_turning_order {p : ℕ} (hp : Odd p) (hp1 : 1 < p) (t : ZMod p)
    (ht : t ^ 2 + t + 1 = 0) :
    ∃ (x : ℕ → ZMod p) (l : ℕ → ZMod 3), (∀ i < p, ∀ j < p, x i = x j → i = j) ∧
      (∀ k, l k ≠ l (k + 1)) ∧
      ∀ k, k + 1 < p → x (k + 1) = x k + t ^ (l (k + 1)).val ∨
        x (k + 1) = x k - t ^ (l (k + 1)).val := by
  have hne : NeZero p := ⟨by omega⟩
  -- `m` is the inverse of `t`
  obtain ⟨m, hm⟩ : ∃ m, m = (-1 - t).val := ⟨_, rfl⟩
  have hmp : m < p := hm ▸ ZMod.val_lt _
  have hmt : (m : ZMod p) * t = 1 := by
    rw [hm, ZMod.natCast_zmod_val]; linear_combination -ht
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have : Fact (1 < p) := ⟨hp1⟩
      rw [h0, Nat.cast_zero, zero_mul] at hmt
      exact absurd hmt zero_ne_one
    · exact h0
  have hpp : (p : ZMod p) = 0 := ZMod.natCast_self p
  -- two indices at distance less than `p` give different residues
  have hκ : ∀ u v : ℕ, u < v + p → v < u + p → (u : ZMod p) * t = v * t → u = v := by
    intro u v h1 h2 h
    have h3 : (u : ZMod p) = v := by linear_combination (m : ZMod p) * h - ((u : ZMod p) - v) * hmt
    have h4 := (Nat.modEq_iff_dvd.1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 h3))
    obtain ⟨z, hz⟩ := h4
    have h5 : z = 0 := by
      by_contra h0
      rcases lt_or_gt_of_ne h0 with h0 | h0 <;> nlinarith
    rw [h5, mul_zero] at hz
    omega
  have hv0 : (0 : ZMod 3).val = 0 := rfl
  have hv1 : (1 : ZMod 3).val = 1 := rfl
  have hv2 : (2 : ZMod 3).val = 2 := rfl
  obtain ⟨r, hr⟩ := hp
  have hpr : (p : ZMod p) = 2 * r + 1 := by
    simpa using congrArg (Nat.cast (R := ZMod p)) hr
  rcases Nat.even_or_odd' m with ⟨s, hs | hs⟩
  · -- `m` even: `0` is the top of the pair `0`, and the first bottom is left out
    obtain ⟨a, b, haH, hbH, hab, hai, hbi, hstep, ha0, -⟩ :=
      exists_cycles_walk (H := r + 1) (s := s) (o := 0) (by omega) (by omega)
        (by rw [zero_add]; exact Nat.gcd_le_right _ (by omega))
    have hapos : ∀ k, 0 < k → k < r + 1 → 0 < a k := fun k h1 h2 =>
      Nat.pos_of_ne_zero fun h => h1.ne' (hai k h2 0 (by omega) (h.trans ha0.symm))
    have hms : (m : ZMod p) = 2 * s := by rw [hs]; push_cast; ring
    let κ : ℕ → ℕ := fun n => if n % 2 = 0 then 2 * b (n / 2) else 2 * a (n / 2 + 1) - 1
    let l : ℕ → ZMod 3 := fun n => if n % 2 = 0 then
      (if b (n / 2) = a (n / 2) + s then 2 else 0) else 1
    refine ⟨fun n => (κ n : ZMod p) * t, l, fun i hi j hj h => ?_, fun k => ?_, fun k hk => ?_⟩
    · have key : ∀ i < p, κ i < p := by
        intro i hi
        simp only [κ]
        split_ifs with h
        · have := hbH (i / 2) (by omega); omega
        · have := haH (i / 2 + 1) (by omega); omega
      have h1 := hκ _ _ (by have := key i hi; omega) (by have := key j hj; omega) h
      simp only [κ] at h1
      split_ifs at h1 with h2 h3 h3
      · have := hbi (i / 2) (by omega) (j / 2) (by omega) (by omega); omega
      · have := hapos (j / 2 + 1) (by omega) (by omega); omega
      · have := hapos (i / 2 + 1) (by omega) (by omega); omega
      · have h4 := hapos (j / 2 + 1) (by omega) (by omega)
        have h5 := hapos (i / 2 + 1) (by omega) (by omega)
        have := hai (i / 2 + 1) (by omega) (j / 2 + 1) (by omega) (by omega); omega
    · simp only [l]
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · rw [ite_eq_left h, ite_eq_right (show ¬ (k + 1) % 2 = 0 by omega)]; split_ifs <;> decide
      · rw [ite_eq_right (show ¬ k % 2 = 0 by omega), ite_eq_left (show (k + 1) % 2 = 0 by omega)]
        split_ifs <;> decide
    · rcases Nat.mod_two_eq_zero_or_one k with h | h
      · -- from a top to a bottom
        have e1 : l (k + 1) = 1 := ite_eq_right (by omega)
        have e2 : κ k = 2 * b (k / 2) := ite_eq_left h
        have e3 : κ (k + 1) = 2 * a (k / 2 + 1) - 1 := by
          simp only [κ]; rw [ite_eq_right (by omega), show (k + 1) / 2 = k / 2 by omega]
        have h4 := hapos (k / 2 + 1) (by omega) (by omega)
        have e4 : (κ (k + 1) : ZMod p) = 2 * a (k / 2 + 1) - 1 := by
          rw [e3, Nat.cast_sub (by omega)]; push_cast; ring
        have e5 : (κ k : ZMod p) = 2 * b (k / 2) := by rw [e2]; push_cast; ring
        simp only [e1, hv1, pow_one, e4, e5]
        rcases hstep (k / 2) (by omega) with h5 | h5
        · right; rw [h5]; ring
        · left; rw [h5]; push_cast; ring
      · -- from a bottom to a top
        have h4 := hapos (k / 2 + 1) (by omega) (by omega)
        have e2 : κ k = 2 * a (k / 2 + 1) - 1 := ite_eq_right (by omega)
        have e4 : (κ k : ZMod p) = 2 * a (k / 2 + 1) - 1 := by
          rw [e2, Nat.cast_sub (by omega)]; push_cast; ring
        have e3 : κ (k + 1) = 2 * b (k / 2 + 1) := by
          simp only [κ]; rw [ite_eq_left (by omega), show (k + 1) / 2 = k / 2 + 1 by omega]
        have e5 : (κ (k + 1) : ZMod p) = 2 * b (k / 2 + 1) := by rw [e3]; push_cast; ring
        have e1 : l (k + 1) = if b (k / 2 + 1) = a (k / 2 + 1) + s then 2 else 0 := by
          simp only [l]; rw [ite_eq_left (by omega), show (k + 1) / 2 = k / 2 + 1 by omega]
        simp only [e1, e4, e5]
        rcases hab (k / 2 + 1) (by omega) with h5 | h5
        · right
          rw [ite_eq_left h5, hv2, h5]; push_cast
          linear_combination hmt - t * hms + ht
        · left
          rw [ite_eq_right (by omega), hv0, pow_zero]
          have h6 : (b (k / 2 + 1) : ZMod p) + (r + 1) = a (k / 2 + 1) + s := by
            simpa using congrArg (Nat.cast (R := ZMod p)) h5
          linear_combination 2 * t * h6 + hmt - t * hms - t * hpp + t * hpr
  · -- `m` odd: `0` is the bottom of the pair above the last one, and comes last
    have hr0 : 0 < r := by omega
    have hgcd : s.gcd r ≤ r := Nat.gcd_le_right _ hr0
    obtain ⟨a, b, haH, hbH, hab, hai, hbi, hstep, -, haE⟩ :=
      exists_cycles_walk (H := r) (s := s) (o := r - s.gcd r) hr0 (by omega) (by omega)
    rw [Nat.sub_add_cancel hgcd] at haE
    have hms : (m : ZMod p) = 2 * s + 1 := by rw [hs]; push_cast; ring
    have hai' : ∀ i < r + 1, ∀ j < r + 1, a i = a j → i = j := by
      intro i hi j hj h
      rcases Nat.lt_or_ge i r with h1 | h1 <;> rcases Nat.lt_or_ge j r with h2 | h2
      · exact hai i h1 j h2 h
      · have := haH i h1; rw [show j = r by omega, haE] at h; omega
      · have := haH j h2; rw [show i = r by omega, haE] at h; omega
      · omega
    have haH' : ∀ i < r + 1, a i ≤ r := by
      intro i hi
      rcases Nat.lt_or_ge i r with h1 | h1
      · exact (haH i h1).le
      · rw [show i = r by omega, haE]
    let κ : ℕ → ℕ := fun n => if n % 2 = 0 then 2 * a (n / 2) + 1 else 2 * b (n / 2) + 2
    let l : ℕ → ZMod 3 := fun n => if n % 2 = 0 then 1 else
      (if b (n / 2) = a (n / 2) + s then 0 else 2)
    refine ⟨fun n => (κ n : ZMod p) * t, l, fun i hi j hj h => ?_, fun k => ?_, fun k hk => ?_⟩
    · have key : ∀ i < p, 0 < κ i ∧ κ i ≤ p := by
        intro i hi
        simp only [κ]
        split_ifs with h
        · have := haH' (i / 2) (by omega); omega
        · have := hbH (i / 2) (by omega); omega
      have h1 := hκ _ _ (by have := key i hi; have := key j hj; omega)
        (by have := key j hj; have := key i hi; omega) h
      simp only [κ] at h1
      split_ifs at h1 with h2 h3 h3
      · have := hai' (i / 2) (by omega) (j / 2) (by omega) (by omega); omega
      · omega
      · omega
      · have := hbi (i / 2) (by omega) (j / 2) (by omega) (by omega); omega
    · simp only [l]
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · rw [ite_eq_left h, ite_eq_right (show ¬ (k + 1) % 2 = 0 by omega)]; split_ifs <;> decide
      · rw [ite_eq_right (show ¬ k % 2 = 0 by omega), ite_eq_left (show (k + 1) % 2 = 0 by omega)]
        split_ifs <;> decide
    · rcases Nat.mod_two_eq_zero_or_one k with h | h
      · -- from a bottom to a top
        have e4 : (κ k : ZMod p) = 2 * a (k / 2) + 1 := by
          rw [show κ k = 2 * a (k / 2) + 1 from ite_eq_left h]; push_cast; ring
        have e5 : (κ (k + 1) : ZMod p) = 2 * b (k / 2) + 2 := by
          simp only [κ]; rw [ite_eq_right (by omega), show (k + 1) / 2 = k / 2 by omega]
          push_cast; ring
        have e1 : l (k + 1) = if b (k / 2) = a (k / 2) + s then 0 else 2 := by
          simp only [l]; rw [ite_eq_right (by omega), show (k + 1) / 2 = k / 2 by omega]
        simp only [e1, e4, e5]
        rcases hab (k / 2) (by omega) with h5 | h5
        · left
          rw [ite_eq_left h5, hv0, h5, pow_zero]; push_cast
          linear_combination hmt - t * hms
        · right
          rw [ite_eq_right (by omega), hv2]
          have h6 : (b (k / 2) : ZMod p) + r = a (k / 2) + s := by
            simpa using congrArg (Nat.cast (R := ZMod p)) h5
          linear_combination 2 * t * h6 + hmt - t * hms + ht - t * hpp + t * hpr
      · -- from a top to a bottom
        have e1 : l (k + 1) = 1 := ite_eq_left (by omega)
        have e4 : (κ k : ZMod p) = 2 * b (k / 2) + 2 := by
          rw [show κ k = 2 * b (k / 2) + 2 from ite_eq_right (by omega)]; push_cast; ring
        have e5 : (κ (k + 1) : ZMod p) = 2 * a (k / 2 + 1) + 1 := by
          simp only [κ]; rw [ite_eq_left (by omega), show (k + 1) / 2 = k / 2 + 1 by omega]
          push_cast; ring
        simp only [e1, hv1, pow_one, e4, e5]
        rcases hstep (k / 2) (by omega) with h5 | h5
        · right; rw [h5]; ring
        · left; rw [h5]; push_cast; ring

/-- **For `q = 3` there is always a turning order.** -/
theorem hasTurningOrder_three {p : ℕ} (hp : Odd p) (hp1 : 1 < p) (t : ZMod p)
    (ht : t ^ 2 + t + 1 = 0) : HasTurningOrder p 3 t := by
  obtain ⟨x, l, hx, hl, hs⟩ := exists_turning_order hp hp1 t ht
  have h3 : ∀ a b : ZMod 3, a ≠ b → b = a + 1 ∨ b = a - 1 := by decide
  exact ⟨x, l, hx, fun k => h3 _ _ (hl k), hs⟩

end TurningOrder
