module

public import MusicConjectures.Paths.BackbiteBoards

/-!
# Backbites link all rows on Klein bottle grids

A **Klein bottle grid** of width `2m` (`m ≥ 2`) and height `h` (`h ≥ 3`) wraps normally around
the width and wraps around the height with a flip: `(x, h - 1)` joins to `(s - x, 0)`, where
`s = (h + 1) % 2` (`0` for odd `h`, `1` for even `h`). The parity flips once across the seam (so
the graph is non-bipartite), yet the shifted rows of squares still form a **board of tiles**
(`kleinTile`, `klein_isBoard`).

Because `m ≥ 2` and `h ≥ 3`, no two notes cut the board (`klein_noGap`): between each row `y` and
row `y + 1`, the notes form a single cycle of length `2m`, and these `h` cycles lie on distinct
rows of notes. Therefore `Tiles.backbiteLinked_of_noGap` (`BackbiteBoards`) immediately gives:

**Backbites link all rows of every `2m × h` Klein bottle grid** (`backbiteLinked_klein`), for all
`m ≥ 2` and `h ≥ 3`. These graphs are not Cayley graphs of two steps in a commutative group (and
they are non-bipartite), so this extends `BackbiteOddSteps` to a new infinite family.
-/

@[expose] public section

namespace Backbite.Tiles

open SimpleGraph

variable {m h : ℕ}

/-- The shift `s = (h + 1) % 2` used when wrapping the height with a flip so that faces stay
2-colourable. -/
def kleinShift (m h : ℕ) : ZMod (2 * m) :=
  ((h + 1) % 2 : ℕ)

/-- The `x`-coordinate of the `(false, false)` corner of tile `(i, y)`. -/
def kleinX0 (m h : ℕ) (t : Fin m × Fin h) : ZMod (2 * m) :=
  ((2 * t.1.val + t.2.val % 2 : ℕ) : ZMod (2 * m))

/-- The white-square tiles of the `2m × h` Klein bottle grid. -/
def kleinTile (m h : ℕ) [NeZero h] (t : Fin m × Fin h) (a b : Bool) : ZMod (2 * m) × Fin h :=
  let x : ZMod (2 * m) := kleinX0 m h t + if a then 1 else 0
  if b then
    if hy : t.2.val + 1 < h then (x, ⟨t.2.val + 1, hy⟩)
    else (kleinShift m h - x, ⟨0, NeZero.pos h⟩)
  else (x, t.2)

/-! ### Helper arithmetic in `ZMod (2 * m)` and `Fin m` -/

private theorem zmod_nat_val_eq {n k : ℕ} (hk : k < n) : ((k : ZMod n)).val = k := by
  have : NeZero n := ⟨by omega⟩
  exact ZMod.val_natCast_of_lt hk

private theorem kleinX0_val (_hm : 2 ≤ m) (t : Fin m × Fin h) :
    (kleinX0 m h t).val = 2 * t.1.val + t.2.val % 2 := by
  unfold kleinX0
  have h1 := t.1.isLt
  exact zmod_nat_val_eq (by omega)

private theorem kleinX0_add_one_val (hm : 2 ≤ m) (t : Fin m × Fin h) :
    (kleinX0 m h t + 1).val = (2 * t.1.val + t.2.val % 2 + 1) % (2 * m) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have h1 : ((2 * t.1.val + t.2.val % 2 : ℕ) : ZMod (2 * m)) + 1 =
      ((2 * t.1.val + t.2.val % 2 + 1 : ℕ) : ZMod (2 * m)) := by push_cast; rfl
  unfold kleinX0; rw [h1, ZMod.val_natCast]

private theorem kleinX_parity (hm : 2 ≤ m) (t : Fin m × Fin h) (a : Bool) :
    (kleinX0 m h t + if a then 1 else 0).val % 2 = (t.2.val + if a then 1 else 0) % 2 := by
  cases a
  · simp only [Bool.false_eq_true, ite_false, add_zero, kleinX0_val hm]
    omega
  · simp only [ite_true, kleinX0_add_one_val hm]
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m)]
    omega

private theorem kleinShift_sub_parity (hm : 2 ≤ m) (h : ℕ) (x : ZMod (2 * m)) :
    (kleinShift m h - x).val % 2 = (h + 1 + x.val) % 2 := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hs : (kleinShift m h).val = (h + 1) % 2 := by
    unfold kleinShift
    exact ZMod.val_natCast_of_lt (by omega)
  rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val]
  have hdv : 2 ∣ 2 * m := dvd_mul_right 2 m
  by_cases hx : x = 0
  · subst hx; simp [hs]
  · simp only [hx, ite_false]
    have hlt := x.val_lt
    have hmod := Nat.mod_mod_of_dvd ((kleinShift m h).val + (2 * m - x.val)) hdv
    rw [hmod]
    omega

private theorem two_mul_sub_one_zmod (hm : 2 ≤ m) [NeZero m] (i : Fin m) :
    (2 : ZMod (2 * m)) * ((i - 1).val : ZMod (2 * m)) =
      (2 : ZMod (2 * m)) * (i.val : ZMod (2 * m)) - 2 := by
  have h1 : ((2 * m : ℕ) : ZMod (2 * m)) = 0 := ZMod.natCast_self (2 * m)
  have h1v : (1 : Fin m).val = 1 := by
    rw [Fin.val_one' m]; exact Nat.mod_eq_of_lt (by omega)
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi
    have hsub : (i - 1).val = m - 1 := by
      rw [hi0, zero_sub, Fin.val_neg', h1v, Nat.mod_eq_of_lt (by omega)]
    rw [hi, hsub]
    have : 2 * (m - 1) + 2 = 2 * m := by omega
    have h2 : (2 : ZMod (2 * m)) * ((m - 1 : ℕ) : ZMod (2 * m)) + 2 = 0 := by
      have := congrArg (fun k : ℕ => (k : ZMod (2 * m))) this
      simpa [Nat.cast_add, Nat.cast_mul, h1] using this
    simp only [Nat.cast_zero, mul_zero, zero_sub]
    linear_combination h2
  · have hne : i ≠ 0 := fun e => hi (congrArg Fin.val e)
    have hsub : (i - 1).val = i.val - 1 := Fin.val_sub_one_of_ne_zero hne
    rw [hsub]
    have : 2 * (i.val - 1) + 2 = 2 * i.val := by omega
    have h2 : (2 : ZMod (2 * m)) * ((i.val - 1 : ℕ) : ZMod (2 * m)) + 2 =
        (2 : ZMod (2 * m)) * (i.val : ZMod (2 * m)) := by
      have := congrArg (fun k : ℕ => (k : ZMod (2 * m))) this
      simpa [Nat.cast_add, Nat.cast_mul] using this
    linear_combination h2

private theorem two_mul_add_one_zmod (hm : 2 ≤ m) [NeZero m] (i : Fin m) :
    (2 : ZMod (2 * m)) * ((i + 1).val : ZMod (2 * m)) =
      (2 : ZMod (2 * m)) * (i.val : ZMod (2 * m)) + 2 := by
  have := two_mul_sub_one_zmod hm (i + 1)
  rw [add_sub_cancel_right] at this
  linear_combination -this

private theorem two_mul_neg_zmod [NeZero m] (i : Fin m) :
    (2 : ZMod (2 * m)) * ((-i).val : ZMod (2 * m)) =
      -((2 : ZMod (2 * m)) * (i.val : ZMod (2 * m))) := by
  have h1 : ((2 * m : ℕ) : ZMod (2 * m)) = 0 := ZMod.natCast_self (2 * m)
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext (by simpa using hi)
    subst hi0; simp
  · have hneg : (-i).val = m - i.val := by
      rw [Fin.val_neg']
      have := i.isLt
      exact Nat.mod_eq_of_lt (by omega)
    rw [hneg]
    have : 2 * (m - i.val) + 2 * i.val = 2 * m := by have := i.isLt; omega
    have h2 : (2 : ZMod (2 * m)) * ((m - i.val : ℕ) : ZMod (2 * m)) +
        (2 : ZMod (2 * m)) * (i.val : ZMod (2 * m)) = 0 := by
      have := congrArg (fun k : ℕ => (k : ZMod (2 * m))) this
      simpa [Nat.cast_add, Nat.cast_mul, h1] using this
    linear_combination h2

/-- Corner parity invariant: bottom corners (`b = false`) and wrapped seam corners (`v.2 = 0`) have
`x + y ≡ a (mod 2)`; interior top corners (`b = true, v.2 ≠ 0`) have `x + y ≡ !a (mod 2)`. -/
private theorem kleinTile_parity (hm : 2 ≤ m) [NeZero h] (t : Fin m × Fin h) (a b : Bool) :
    ((kleinTile m h t a b).1.val + (kleinTile m h t a b).2.val) % 2 =
      (if a == (b && decide ((kleinTile m h t a b).2.val ≠ 0)) then 0 else 1) := by
  have hx := kleinX_parity hm t a
  unfold kleinTile
  cases b <;> cases a
  · simp only [Bool.false_eq_true, ite_false, add_zero, Bool.false_and, beq_self_eq_true,
      ite_true] at hx ⊢
    omega
  · simp only [Bool.false_eq_true, ite_false, ite_true, Bool.false_and,
      show (true == false) = false by rfl] at hx ⊢
    omega
  · simp only [Bool.false_eq_true, ite_false, ite_true, add_zero, Bool.true_and] at hx ⊢
    by_cases hy : t.2.val + 1 < h
    · rw [dite_eq_left hy]; dsimp only
      have hne : t.2.val + 1 ≠ 0 := by omega
      simp only [hne, ne_eq, not_false_eq_true, decide_true,
        show (false == true) = false by rfl, Bool.false_eq_true, ite_false]
      omega
    · rw [dite_eq_right hy]; dsimp only
      have hdec : decide ((0 : Fin h).val ≠ 0) = false := decide_eq_false (by simp)
      change ((kleinShift m h - kleinX0 m h t).val + 0) % 2 =
        if (false == decide ((0 : Fin h).val ≠ 0)) then 0 else 1
      rw [hdec]; simp only [beq_self_eq_true, ite_true, add_zero]
      rw [kleinShift_sub_parity hm]; omega
  · simp only [ite_true, Bool.true_and] at hx ⊢
    by_cases hy : t.2.val + 1 < h
    · rw [dite_eq_left hy]; dsimp only
      have hne : t.2.val + 1 ≠ 0 := by omega
      simp only [hne, ne_eq, not_false_eq_true, decide_true, beq_self_eq_true, ite_true]
      omega
    · rw [dite_eq_right hy]; dsimp only
      have hdec : decide ((0 : Fin h).val ≠ 0) = false := decide_eq_false (by simp)
      change ((kleinShift m h - (kleinX0 m h t + 1)).val + 0) % 2 =
        if (true == decide ((0 : Fin h).val ≠ 0)) then 0 else 1
      rw [hdec]; simp only [show (true == false) = false by rfl, Bool.false_eq_true, ite_false,
        add_zero]
      rw [kleinShift_sub_parity hm]; omega

private theorem kleinX0_add_one_div (hm : 2 ≤ m) (t : Fin m × Fin h) :
    ((kleinX0 m h t + 1).val - 1) / 2 =
      if t.2.val % 2 = 1 ∧ t.1.val = m - 1 then 0 else t.1.val := by
  have hv := kleinX0_add_one_val hm t
  have h1 := t.1.isLt
  have h2 : t.2.val % 2 = 0 ∨ t.2.val % 2 = 1 := by omega
  rcases h2 with he | ho
  · have hlt : 2 * t.1.val + t.2.val % 2 + 1 < 2 * m := by omega
    rw [hv, Nat.mod_eq_of_lt hlt, he]
    simp only [Nat.zero_ne_one, false_and, ite_false]
    omega
  · by_cases hlast : t.1.val = m - 1
    · have heq : 2 * t.1.val + t.2.val % 2 + 1 = 2 * m := by omega
      rw [hv, heq, Nat.mod_self]
      simp [ho, hlast]
    · have hlt : 2 * t.1.val + t.2.val % 2 + 1 < 2 * m := by omega
      rw [hv, Nat.mod_eq_of_lt hlt, ho]
      simp only [hlast, and_false, ite_false]
      omega

private theorem klein_bot_unique (hm : 2 ≤ m) [NeZero h] {t : Fin m × Fin h} {a : Bool}
    {v : ZMod (2 * m) × Fin h} (he : kleinTile m h t a false = v) :
    t.2 = v.2 ∧ a = decide ((v.1.val + v.2.val) % 2 = 1) ∧
      t.1.val = (if a then (v.1.val - 1) / 2 + (if v.1.val = 0 then m - 1 else 0)
                 else v.1.val / 2) := by
  have hp := kleinTile_parity hm t a false
  rw [he] at hp
  have ha : a = decide ((v.1.val + v.2.val) % 2 = 1) := by
    cases a <;> simp at hp ⊢ <;> omega
  unfold kleinTile at he
  simp only [Bool.false_eq_true, ite_false] at he
  have hx : kleinX0 m h t + (if a then 1 else 0) = v.1 := congrArg Prod.fst he
  have hy : t.2 = v.2 := congrArg Prod.snd he
  have hv := congrArg ZMod.val hx
  cases a
  · simp only [Bool.false_eq_true, ite_false, add_zero, kleinX0_val hm] at hv
    exact ⟨hy, ha, by simp only [Bool.false_eq_true, ite_false]; omega⟩
  · simp only [ite_true] at hv ⊢
    refine ⟨hy, ha, ?_⟩
    rw [← hv]
    have hd := kleinX0_add_one_div hm t
    have hval := kleinX0_add_one_val hm t
    have h1 := t.1.isLt
    have h2 : t.2.val % 2 = 0 ∨ t.2.val % 2 = 1 := by omega
    rcases h2 with he2 | ho2
    · have hlt : 2 * t.1.val + t.2.val % 2 + 1 < 2 * m := by omega
      have hne0 : (kleinX0 m h t + 1).val ≠ 0 := by rw [hval, Nat.mod_eq_of_lt hlt]; omega
      simp [hne0, hd, he2]
    · by_cases hlast : t.1.val = m - 1
      · have heq : 2 * t.1.val + t.2.val % 2 + 1 = 2 * m := by omega
        have hz : (kleinX0 m h t + 1).val = 0 := by rw [hval, heq, Nat.mod_self]
        simp [hz, hlast]
      · have hlt : 2 * t.1.val + t.2.val % 2 + 1 < 2 * m := by omega
        have hne0 : (kleinX0 m h t + 1).val ≠ 0 := by rw [hval, Nat.mod_eq_of_lt hlt]; omega
        simp [hne0, hd, hlast]

private theorem klein_top_unique (hm : 2 ≤ m) [NeZero h] {t : Fin m × Fin h} {a : Bool}
    {v : ZMod (2 * m) × Fin h} (he : kleinTile m h t a true = v) :
    t.2.val = (if v.2.val = 0 then h - 1 else v.2.val - 1) ∧
      a = decide ((v.1.val + v.2.val) % 2 = (if v.2.val = 0 then 1 else 0)) ∧
      (let x' : ZMod (2 * m) := if v.2.val = 0 then kleinShift m h - v.1 else v.1
       t.1.val = (if a then (x'.val - 1) / 2 + (if x'.val = 0 then m - 1 else 0)
                  else x'.val / 2)) := by
  have hp := kleinTile_parity hm t a true
  rw [he] at hp
  have ha : a = decide ((v.1.val + v.2.val) % 2 = (if v.2.val = 0 then 1 else 0)) := by
    by_cases hv0 : v.2.val = 0 <;> cases a <;> simp [hv0] at hp ⊢ <;> omega
  have hdiv_step : ∀ (x' : ZMod (2 * m)),
      kleinX0 m h t + (if a then 1 else 0) = x' →
      t.1.val = (if a then (x'.val - 1) / 2 + (if x'.val = 0 then m - 1 else 0)
                 else x'.val / 2) := by
    intro x' hx'
    have hv := congrArg ZMod.val hx'
    cases a
    · simp only [Bool.false_eq_true, ite_false, add_zero, kleinX0_val hm] at hv ⊢; omega
    · simp only [ite_true] at hv ⊢
      rw [← hv]
      have hd := kleinX0_add_one_div hm t
      have hval := kleinX0_add_one_val hm t
      have h1 := t.1.isLt
      have h2 : t.2.val % 2 = 0 ∨ t.2.val % 2 = 1 := by omega
      rcases h2 with he2 | ho2
      · have hlt : 2 * t.1.val + t.2.val % 2 + 1 < 2 * m := by omega
        have hne0 : (kleinX0 m h t + 1).val ≠ 0 := by rw [hval, Nat.mod_eq_of_lt hlt]; omega
        simp [hne0, hd, he2]
      · by_cases hlast : t.1.val = m - 1
        · have heq : 2 * t.1.val + t.2.val % 2 + 1 = 2 * m := by omega
          have hz : (kleinX0 m h t + 1).val = 0 := by rw [hval, heq, Nat.mod_self]
          simp [hz, hlast]
        · have hlt : 2 * t.1.val + t.2.val % 2 + 1 < 2 * m := by omega
          have hne0 : (kleinX0 m h t + 1).val ≠ 0 := by rw [hval, Nat.mod_eq_of_lt hlt]; omega
          simp [hne0, hd, hlast]
  unfold kleinTile at he
  simp only [ite_true] at he
  by_cases hy : t.2.val + 1 < h
  · rw [dite_eq_left hy] at he
    have hx : kleinX0 m h t + (if a then 1 else 0) = v.1 := congrArg Prod.fst he
    have hy' : t.2.val + 1 = v.2.val := congrArg (fun p => p.2.val) he
    have hv0 : v.2.val ≠ 0 := by omega
    have htv : t.2.val = v.2.val - 1 := by omega
    exact ⟨by simp [hv0, htv], ha, by simp only [hv0, ite_false]; exact hdiv_step v.1 hx⟩
  · rw [dite_eq_right hy] at he
    have hx : kleinShift m h - (kleinX0 m h t + if a then 1 else 0) = v.1 := congrArg Prod.fst he
    have hv0 : v.2.val = 0 := (congrArg (fun p => p.2.val) he).symm
    have htv : t.2.val = h - 1 := by have := t.2.isLt; omega
    have hx' : kleinX0 m h t + (if a then 1 else 0) = kleinShift m h - v.1 := by
      have := congrArg (fun z => kleinShift m h - z) hx
      simpa [sub_sub_cancel] using this
    exact ⟨by simp [hv0, htv], ha, by simp only [hv0, ite_true]; exact hdiv_step _ hx'⟩

private theorem klein_add_one_from_x {x : ZMod (2 * m)} {y : Fin h} (hm : 2 ≤ m)
    (hp : (x.val + y.val) % 2 = 1) :
    let _ : NeZero (2 * m) := ⟨by omega⟩
    let i : Fin m := ⟨if x.val = 0 then m - 1 else (x.val - 1) / 2, by
      have : x.val < 2 * m := x.val_lt; split_ifs <;> omega⟩
    kleinX0 m h (i, y) + 1 = x := by
  have : NeZero (2 * m) := ⟨by omega⟩
  apply ZMod.val_injective
  rw [kleinX0_add_one_val hm]
  have hlt : x.val < 2 * m := x.val_lt
  by_cases hx0 : x.val = 0
  · have hy1 : y.val % 2 = 1 := by omega
    have heq : 2 * (m - 1) + 1 + 1 = 2 * m := by omega
    simp only [hx0, ite_true, hy1, heq, Nat.mod_self]
  · simp only [hx0, ite_false]
    have hx1 : (x.val - 1) % 2 = y.val % 2 := by omega
    have hval : 2 * ((x.val - 1) / 2) + y.val % 2 + 1 = x.val := by omega
    rw [hval, Nat.mod_eq_of_lt hlt]

private theorem exists_bot (hm : 2 ≤ m) [NeZero h] (v : ZMod (2 * m) × Fin h) :
    ∃ t : Fin m × Fin h, ∃ a : Bool, kleinTile m h t a false = v := by
  have : NeZero (2 * m) := ⟨by omega⟩
  by_cases hp : (v.1.val + v.2.val) % 2 = 0
  · let i : Fin m := ⟨v.1.val / 2, by have := v.1.val_lt; omega⟩
    refine ⟨(i, v.2), false, ?_⟩
    unfold kleinTile
    simp only [Bool.false_eq_true, ite_false, add_zero]
    have hx_eq : kleinX0 m h (i, v.2) = v.1 := by
      apply ZMod.val_injective; rw [kleinX0_val hm]; dsimp [i]; omega
    exact Prod.ext hx_eq rfl
  · have hp1 : (v.1.val + v.2.val) % 2 = 1 := by omega
    let i : Fin m := ⟨if v.1.val = 0 then m - 1 else (v.1.val - 1) / 2, by
      have : v.1.val < 2 * m := v.1.val_lt; split_ifs <;> omega⟩
    refine ⟨(i, v.2), true, ?_⟩
    unfold kleinTile
    simp only [Bool.false_eq_true, ite_false, ite_true]
    exact Prod.ext (klein_add_one_from_x hm hp1) rfl

private theorem exists_top (hm : 2 ≤ m) [NeZero h] (v : ZMod (2 * m) × Fin h) :
    ∃ t : Fin m × Fin h, ∃ a : Bool, kleinTile m h t a true = v := by
  have : NeZero (2 * m) := ⟨by omega⟩
  by_cases hv0 : v.2.val = 0
  · let y : Fin h := ⟨h - 1, by have := NeZero.pos h; omega⟩
    let x' : ZMod (2 * m) := kleinShift m h - v.1
    have hpar : (x'.val + y.val) % 2 = (v.1.val + v.2.val) % 2 := by
      change ((kleinShift m h - v.1).val + (h - 1)) % 2 = (v.1.val + v.2.val) % 2
      have hs := kleinShift_sub_parity hm h v.1
      have hp := NeZero.pos h
      omega
    have hne : ¬(y.val + 1 < h) := by change ¬(h - 1 + 1 < h); omega
    by_cases hp : (v.1.val + v.2.val) % 2 = 0
    · let i : Fin m := ⟨x'.val / 2, by have := x'.val_lt; omega⟩
      refine ⟨(i, y), false, ?_⟩
      unfold kleinTile
      simp only [ite_true, hne, dite_false, Bool.false_eq_true, ite_false, add_zero]
      refine Prod.ext ?_ (Fin.ext hv0.symm)
      suffices kleinX0 m h (i, y) = x' by
        rw [this]; change kleinShift m h - (kleinShift m h - v.1) = v.1; abel
      apply ZMod.val_injective; rw [kleinX0_val hm]; dsimp [i]; omega
    · have hp1 : (x'.val + y.val) % 2 = 1 := by omega
      let i : Fin m := ⟨if x'.val = 0 then m - 1 else (x'.val - 1) / 2, by
        have : x'.val < 2 * m := x'.val_lt; split_ifs <;> omega⟩
      refine ⟨(i, y), true, ?_⟩
      unfold kleinTile
      simp only [ite_true, hne, dite_false, ite_true]
      refine Prod.ext ?_ (Fin.ext hv0.symm)
      rw [klein_add_one_from_x hm hp1]
      change kleinShift m h - (kleinShift m h - v.1) = v.1; abel
  · let y : Fin h := ⟨v.2.val - 1, by omega⟩
    have hy : y.val + 1 < h := by change v.2.val - 1 + 1 < h; have := v.2.isLt; omega
    by_cases hp : (v.1.val + v.2.val) % 2 = 1
    · let i : Fin m := ⟨v.1.val / 2, by have := v.1.val_lt; omega⟩
      refine ⟨(i, y), false, ?_⟩
      unfold kleinTile
      simp only [ite_true, hy, dite_true, Bool.false_eq_true, ite_false, add_zero]
      refine Prod.ext ?_ (Fin.ext (by change v.2.val - 1 + 1 = v.2.val; omega))
      apply ZMod.val_injective; rw [kleinX0_val hm]; dsimp [i, y]; omega
    · have hp1 : (v.1.val + y.val) % 2 = 1 := by dsimp [y]; omega
      let i : Fin m := ⟨if v.1.val = 0 then m - 1 else (v.1.val - 1) / 2, by
        have : v.1.val < 2 * m := v.1.val_lt; split_ifs <;> omega⟩
      refine ⟨(i, y), true, ?_⟩
      unfold kleinTile
      simp only [ite_true, hy, dite_true, ite_true]
      exact Prod.ext (klein_add_one_from_x hm hp1)
        (Fin.ext (by change v.2.val - 1 + 1 = v.2.val; omega))

private theorem klein_row_ne (hm : 2 ≤ m) [NeZero h] (hh : 3 ≤ h) {t u : Fin m × Fin h}
    {a a' : Bool} (he : kleinTile m h t a false = kleinTile m h u a' true) : t.2 ≠ u.2 := by
  intro hy
  have h1 : (kleinTile m h t a false).2.val = t.2.val := by unfold kleinTile; simp
  have h2 := (klein_top_unique hm he.symm).1
  rw [h1, ← hy] at h2
  have := t.2.isLt
  split_ifs at h2 <;> omega

private theorem klein_b_eq_of_row_eq (hm : 2 ≤ m) [NeZero h] (hh : 3 ≤ h) {t u : Fin m × Fin h}
    {a b a' b' : Bool} (he : kleinTile m h t a b = kleinTile m h u a' b') (hy : t.2 = u.2) :
    b = b' := by
  cases b <;> cases b'
  · rfl
  · exact absurd hy (klein_row_ne hm hh he)
  · exact absurd hy.symm (klein_row_ne hm hh he.symm)
  · rfl

private theorem klein_y_eq_of_same_b (hm : 2 ≤ m) [NeZero h] {t u : Fin m × Fin h}
    {a b a' : Bool} (he : kleinTile m h t a b = kleinTile m h u a' b) : t.2 = u.2 := by
  cases b
  · exact (klein_bot_unique hm he).1.trans (klein_bot_unique hm rfl).1.symm
  · exact Fin.ext ((klein_top_unique hm he).1.trans (klein_top_unique hm rfl).1.symm)

private theorem klein_eq_of_same_b (hm : 2 ≤ m) [NeZero h] {t u : Fin m × Fin h}
    {a b a' : Bool} (he : kleinTile m h t a b = kleinTile m h u a' b) : t = u ∧ a = a' := by
  cases b
  · obtain ⟨h1, h2, h3⟩ := klein_bot_unique hm he
    obtain ⟨h1', h2', h3'⟩ := klein_bot_unique hm (t := u) (a := a') (v := kleinTile m h u a' false) rfl
    have ha : a = a' := h2.trans h2'.symm
    subst ha
    exact ⟨Prod.ext (Fin.ext (h3.trans h3'.symm)) (h1.trans h1'.symm), rfl⟩
  · obtain ⟨h1, h2, h3⟩ := klein_top_unique hm he
    obtain ⟨h1', h2', h3'⟩ := klein_top_unique hm (t := u) (a := a') (v := kleinTile m h u a' true) rfl
    have ha : a = a' := h2.trans h2'.symm
    subst ha
    exact ⟨Prod.ext (Fin.ext (h3.trans h3'.symm)) (Fin.ext (h1.trans h1'.symm)), rfl⟩

/-- The white-square tiles of the `2m × h` Klein bottle grid (`m ≥ 2`, `h ≥ 3`) form a board. -/
theorem klein_isBoard (hm : 2 ≤ m) (hh : 3 ≤ h) [NeZero h] : IsBoard (kleinTile m h) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t a b a' b' he
    have hb : b = b' := klein_b_eq_of_row_eq hm hh he rfl
    subst hb
    exact ⟨(klein_eq_of_same_b hm he).2, rfl⟩
  · intro v
    obtain ⟨t, a, ht⟩ := exists_bot hm v
    obtain ⟨t', a', ht'⟩ := exists_top hm v
    refine ⟨t, t', a, false, a', true,
      fun he => klein_row_ne hm hh (ht.trans ht'.symm) (congrArg Prod.snd he),
      ht, ht', fun u i j hu => ?_⟩
    cases j
    · obtain ⟨h1, h2⟩ := klein_eq_of_same_b hm (hu.trans ht.symm)
      exact Or.inl ⟨h1, h2, rfl⟩
    · obtain ⟨h1, h2⟩ := klein_eq_of_same_b hm (hu.trans ht'.symm)
      exact Or.inr ⟨h1, h2, rfl⟩
  · intro t u a b a' b' c' d' e1 e2
    by_contra hne
    have hb1 : b' ≠ b := fun hb => by subst hb; exact hne (klein_eq_of_same_b hm e1).1
    have hb2 : d' ≠ b := fun hb => by subst hb; exact hne (klein_eq_of_same_b hm e2).1
    have hd : d' = b' := by cases b <;> cases b' <;> cases d' <;> simp_all
    subst hd
    have htwo_eq : ∀ {t u : Fin m × Fin h} {a a' c' : Bool},
        kleinTile m h t a false = kleinTile m h u a' true →
        kleinTile m h t (!a) false = kleinTile m h u c' true → False := by
      intro t u a a' c' h1 h2
      have hsub : ∀ {x y : ZMod (2 * m)}, x = y → x + 1 = y - 1 → False := by
        intro x y hx hy
        have h20 : ((2 : ℕ) : ZMod (2 * m)) = 0 := by
          push_cast; linear_combination hy - hx
        have hv := congrArg ZMod.val h20
        rw [zmod_nat_val_eq (by omega), ZMod.val_zero] at hv
        omega
      have hpar1 := kleinTile_parity hm t a false
      rw [h1, kleinTile_parity hm] at hpar1
      have hpar2 := kleinTile_parity hm t (!a) false
      rw [h2, kleinTile_parity hm] at hpar2
      have hc : c' = !a' := by
        have h1y : (kleinTile m h t a false).2 = (kleinTile m h u a' true).2 := congrArg Prod.snd h1
        have h2y : (kleinTile m h t (!a) false).2 = (kleinTile m h u c' true).2 := congrArg Prod.snd h2
        have hty : (kleinTile m h t a false).2 = (kleinTile m h t (!a) false).2 := by
          unfold kleinTile; simp
        have h2eq : (kleinTile m h u c' true).2 = (kleinTile m h u a' true).2 := by
          rw [← h2y, ← hty, h1y]
        rw [← h1y] at hpar1; rw [← h2y, ← hty] at hpar2
        cases a <;> cases a' <;> cases c' <;>
          by_cases hv : (kleinTile m h t false false).2.val = 0 <;>
          simp_all [kleinTile]
      subst hc
      unfold kleinTile at h1 h2
      by_cases hu : u.2.val + 1 < h
      · have he1 : kleinX0 m h t + (if a then 1 else 0) = kleinX0 m h u + (if a' then 1 else 0) := by
          have := congrArg Prod.fst h1; simp [hu] at this; exact this
        have he2 : kleinX0 m h t + (if !a then 1 else 0) = kleinX0 m h u + (if !a' then 1 else 0) := by
          have := congrArg Prod.fst h2; cases a <;> cases a' <;> simp [hu] at this ⊢ <;> exact this
        cases a <;> cases a' <;> simp only [Bool.false_eq_true, ite_false, ite_true,
          Bool.not_false, Bool.not_true, add_zero] at he1 he2
        · have hy : t.2.val = u.2.val + 1 := by
            have := congrArg (fun p => p.2.val) h1; simp [hu] at this; exact this
          have hv := congrArg (fun z : ZMod (2 * m) => z.val % 2) he1
          rw [kleinX0_val hm, kleinX0_val hm, hy] at hv; omega
        · have h20 : ((2 : ℕ) : ZMod (2 * m)) = 0 := by push_cast; linear_combination he2 - he1
          have hv := congrArg ZMod.val h20
          rw [zmod_nat_val_eq (by omega), ZMod.val_zero] at hv; omega
        · have h20 : ((2 : ℕ) : ZMod (2 * m)) = 0 := by push_cast; linear_combination he1 - he2
          have hv := congrArg ZMod.val h20
          rw [zmod_nat_val_eq (by omega), ZMod.val_zero] at hv; omega
        · have hy : t.2.val = u.2.val + 1 := by
            have := congrArg (fun p => p.2.val) h1; simp [hu] at this; exact this
          have hv := congrArg (fun z : ZMod (2 * m) => z.val % 2) he1
          rw [kleinX0_add_one_val hm, kleinX0_add_one_val hm,
            Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m),
            Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m), hy] at hv; omega
      · have he1 : kleinX0 m h t + (if a then 1 else 0) =
            kleinShift m h - (kleinX0 m h u + (if a' then 1 else 0)) := by
          have := congrArg Prod.fst h1; simp [hu] at this; exact this
        have he2 : kleinX0 m h t + (if !a then 1 else 0) =
            kleinShift m h - (kleinX0 m h u + (if !a' then 1 else 0)) := by
          have := congrArg Prod.fst h2; cases a <;> cases a' <;> simp [hu] at this ⊢ <;> exact this
        cases a <;> cases a' <;> simp only [Bool.false_eq_true, ite_false, ite_true,
          Bool.not_false, Bool.not_true, add_zero] at he1 he2
        · have h20 : ((2 : ℕ) : ZMod (2 * m)) = 0 := by push_cast; linear_combination he2 - he1
          have hv := congrArg ZMod.val h20
          rw [zmod_nat_val_eq (by omega), ZMod.val_zero] at hv; omega
        · have ht0 : t.2.val = 0 := by
            have := congrArg (fun p => p.2.val) h1; simp [hu] at this; exact congrArg Fin.val this
          have hu0 : u.2.val = h - 1 := by have := u.2.isLt; omega
          have hv := congrArg (fun z : ZMod (2 * m) => z.val % 2) he1
          rw [kleinX0_val hm, kleinShift_sub_parity hm, kleinX0_add_one_val hm] at hv
          have hmod_add : (h + 1 + (2 * u.1.val + u.2.val % 2 + 1) % (2 * m)) % 2 =
              (h + 1 + (2 * u.1.val + u.2.val % 2 + 1)) % 2 := by
            rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m), ← Nat.add_mod]
          rw [hmod_add, ht0, hu0] at hv
          omega
        · have ht0 : t.2.val = 0 := by
            have := congrArg (fun p => p.2.val) h1; simp [hu] at this; exact congrArg Fin.val this
          have hu0 : u.2.val = h - 1 := by have := u.2.isLt; omega
          have hv := congrArg (fun z : ZMod (2 * m) => z.val % 2) he1
          rw [kleinX0_add_one_val hm, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m),
            kleinShift_sub_parity hm, kleinX0_val hm, ht0, hu0] at hv; omega
        · have h20 : ((2 : ℕ) : ZMod (2 * m)) = 0 := by push_cast; linear_combination he1 - he2
          have hv := congrArg ZMod.val h20
          rw [zmod_nat_val_eq (by omega), ZMod.val_zero] at hv; omega
    cases b
    · have hb' : d' = true := by cases d' <;> simp_all
      subst hb'
      exact htwo_eq e1 e2
    · have hb' : d' = false := by cases d' <;> simp_all
      subst hb'
      exact htwo_eq e1.symm (by
        have hpar1 := kleinTile_parity hm t a true
        rw [e1, kleinTile_parity hm] at hpar1
        have hpar2 := kleinTile_parity hm t (!a) true
        rw [e2, kleinTile_parity hm] at hpar2
        have hc : c' = !a' := by
          have h1y : (kleinTile m h t a true).2 = (kleinTile m h u a' false).2 := congrArg Prod.snd e1
          have h2y : (kleinTile m h t (!a) true).2 = (kleinTile m h u c' false).2 := congrArg Prod.snd e2
          have hty : (kleinTile m h t a true).2 = (kleinTile m h t (!a) true).2 := by
            unfold kleinTile; split_ifs <;> rfl
          have hdec_eq : (kleinTile m h u c' false).2 = (kleinTile m h u a' false).2 := by
            rw [← h2y, ← hty, h1y]
          rw [← h1y] at hpar1; rw [← h2y, ← hty] at hpar2
          have h0 : ∀ x : Bool, (false && x) = false := fun _ => rfl
          have h1 : ∀ x : Bool, (true && x) = x := fun _ => rfl
          simp only [h0, h1] at hpar1 hpar2
          generalize hq : decide ((kleinTile m h t a true).2.val ≠ 0) = q at hpar1 hpar2
          cases a <;> cases a' <;> cases c' <;> cases q <;>
            simp only [Bool.not_false, Bool.not_true, beq_self_eq_true,
              show (false == true) = false by rfl, show (true == false) = false by rfl,
              Bool.false_eq_true, ite_true, ite_false] at hpar1 hpar2 ⊢ <;>
            omega
        subst hc; simpa using e2.symm)
  · intro t u a b a' b' c' d' e1 e2
    by_contra hne
    have hrow1 := klein_b_eq_of_row_eq hm hh e1
    have hb1 : b' ≠ b := fun hb => by subst hb; exact hne (klein_eq_of_same_b hm e1).1
    have hd1 : d' ≠ !b := fun hb => by subst hb; exact hne (klein_eq_of_same_b hm e2).1
    have hd : d' = b := by cases b <;> cases d' <;> simp_all
    subst hd
    cases d'
    · have hb' : b' = true := by cases b' <;> simp_all
      subst hb'
      have ht0 := (klein_top_unique hm e2).1
      have hu0 := (klein_top_unique hm e1.symm).1
      change t.2.val = if (kleinTile m h u c' false).2.val = 0 then h - 1 else (kleinTile m h u c' false).2.val - 1 at ht0
      change u.2.val = if (kleinTile m h t a false).2.val = 0 then h - 1 else (kleinTile m h t a false).2.val - 1 at hu0
      have hv1' : (kleinTile m h t a false).2.val = t.2.val := rfl
      have hv2' : (kleinTile m h u c' false).2.val = u.2.val := rfl
      rw [hv2'] at ht0; rw [hv1'] at hu0
      have := t.2.isLt; have := u.2.isLt
      split_ifs at ht0 hu0 <;> omega
    · have hb' : b' = false := by cases b' <;> simp_all
      subst hb'
      have ht0 := (klein_top_unique hm e1).1
      have hu0 := (klein_top_unique hm e2.symm).1
      have hv1' : (kleinTile m h u a' false).2.val = u.2.val := rfl
      have hv2' : (kleinTile m h t a (!true)).2.val = t.2.val := rfl
      rw [hv1'] at ht0; rw [hv2'] at hu0
      have := t.2.isLt; have := u.2.isLt
      split_ifs at ht0 hu0 <;> omega

/-! ### No two notes cut the board -/

/-- The row `y + 1` in `Fin h`. -/
def nextRow [NeZero h] (y : Fin h) : Fin h :=
  if hy : y.val + 1 < h then ⟨y.val + 1, hy⟩ else ⟨0, NeZero.pos h⟩

private theorem nextRow_injective [NeZero h] : Function.Injective (nextRow (h := h)) := by
  intro y₁ y₂ he
  unfold nextRow at he
  split_ifs at he with h1 h2
  · exact Fin.ext (by have := congrArg Fin.val he; dsimp at this; omega)
  · have := congrArg Fin.val he; dsimp at this; omega
  · have := congrArg Fin.val he; dsimp at this; omega
  · exact Fin.ext (by have := y₁.isLt; have := y₂.isLt; omega)

/-- The bijection `Fin m → Fin m` matching row `y` to row `y + 1` along the two diagonals. -/
def rowMap (m h : ℕ) [NeZero m] [NeZero h] (y : Fin h) (i : Fin m) : Fin m :=
  if y.val + 1 < h then
    if y.val % 2 = 0 then i else i + 1
  else
    -i

/-- A top corner of `(i, y)` coincides with a bottom corner of `(rowMap i, nextRow y)` and
another coincides with a bottom corner of `(rowMap i - 1, nextRow y)`. -/
private theorem klein_top_join (hm : 2 ≤ m) [NeZero m] [NeZero h] (y : Fin h) (i : Fin m) :
    (∃ a a', kleinTile m h (i, y) a true = kleinTile m h (rowMap m h y i, nextRow y) a' false) ∧
    (∃ a a', kleinTile m h (i, y) a true = kleinTile m h (rowMap m h y i - 1, nextRow y) a' false) := by
  unfold rowMap nextRow
  split_ifs with hy he
  · have h0 : y.val % 2 = 0 := he
    have h1 : (y.val + 1) % 2 = 1 := by omega
    refine ⟨⟨true, false, ?_⟩, ⟨false, true, ?_⟩⟩
    · unfold kleinTile
      simp only [ite_true, hy, dite_true, Bool.false_eq_true, ite_false]
      refine Prod.ext ?_ rfl
      unfold kleinX0; dsimp; simp only [h0, h1]; push_cast; ring
    · unfold kleinTile
      simp only [ite_true, hy, dite_true, Bool.false_eq_true, ite_false]
      refine Prod.ext ?_ rfl
      unfold kleinX0; dsimp; simp only [h0, h1]; push_cast
      rw [two_mul_sub_one_zmod hm]; ring
  · have h0 : y.val % 2 = 1 := by omega
    have h1 : (y.val + 1) % 2 = 0 := by omega
    refine ⟨⟨true, false, ?_⟩, ⟨false, true, ?_⟩⟩
    · unfold kleinTile
      simp only [ite_true, hy, dite_true, Bool.false_eq_true, ite_false]
      refine Prod.ext ?_ rfl
      unfold kleinX0; dsimp; simp only [h0, h1]; push_cast
      rw [two_mul_add_one_zmod hm]; ring
    · unfold kleinTile
      simp only [ite_true, hy, dite_true, Bool.false_eq_true, ite_false]
      refine Prod.ext ?_ rfl
      unfold kleinX0; dsimp; simp only [h0, h1]; push_cast
      rw [add_sub_cancel_right]; ring
  · have hy0 : y.val = h - 1 := by have := y.isLt; omega
    refine ⟨⟨false, false, ?_⟩, ⟨true, true, ?_⟩⟩
    · unfold kleinTile
      simp only [ite_true, hy, dite_false, Bool.false_eq_true, ite_false]
      refine Prod.ext ?_ rfl
      unfold kleinX0 kleinShift; dsimp
      simp only [hy0]; push_cast
      rw [two_mul_neg_zmod]
      by_cases hp : h % 2 = 0
      · have h1 : (h - 1) % 2 = 1 := by omega
        have h2 : (h + 1) % 2 = 1 := by omega
        simp [h1, h2]
      · have h1 : (h - 1) % 2 = 0 := by omega
        have h2 : (h + 1) % 2 = 0 := by omega
        simp [h1, h2]
    · unfold kleinTile
      simp only [ite_true, hy, dite_false, Bool.false_eq_true, ite_false]
      refine Prod.ext ?_ rfl
      unfold kleinX0 kleinShift; dsimp
      simp only [hy0]; push_cast
      rw [two_mul_sub_one_zmod hm, two_mul_neg_zmod]
      by_cases hp : h % 2 = 0
      · have h1 : (h - 1) % 2 = 1 := by omega
        have h2 : (h + 1) % 2 = 1 := by omega
        simp [h1, h2]; ring
      · have h1 : (h - 1) % 2 = 0 := by omega
        have h2 : (h + 1) % 2 = 0 := by omega
        simp [h1, h2]; ring

/-- On a nonempty finite cycle `Fin n`, any predicate that is neither always true nor always false
has a `true → false` transition. -/
private theorem exists_transition {n : ℕ} [NeZero n] (p : Fin n → Prop)
    (ht : ∃ j, p j) (hf : ∃ j, ¬p j) : ∃ j : Fin n, p j ∧ ¬p (j + 1) := by
  classical
  obtain ⟨a, ha⟩ := ht
  obtain ⟨b, hb⟩ := hf
  have haux : ∀ k : ℕ, ¬p (a + Fin.ofNat n k) → ∃ j : Fin n, p j ∧ ¬p (j + 1) := by
    intro k
    induction k with
    | zero => intro h0; simp at h0; exact absurd ha h0
    | succ k ih =>
      intro hk
      by_cases hp : p (a + Fin.ofNat n k)
      · refine ⟨a + Fin.ofNat n k, hp, ?_⟩
        have hsucc : a + Fin.ofNat n k + 1 = a + Fin.ofNat n (k + 1) := by
          apply Fin.ext
          simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one' n, Nat.add_mod_mod, Nat.mod_add_mod]
          rw [← add_assoc]
        rwa [hsucc]
      · exact ih hp
  refine haux (b - a).val ?_
  have : a + Fin.ofNat n (b - a).val = b := by
    simp
  rwa [this]

private theorem rowMap_bijective [NeZero m] [NeZero h] (y : Fin h) :
    Function.Bijective (rowMap m h y) := by
  unfold rowMap
  split_ifs
  · exact Function.bijective_id
  · exact ⟨fun a b e => by simpa using e, fun b => ⟨b - 1, by simp⟩⟩
  · exact ⟨fun a b e => by simpa using e, fun b => ⟨-b, by simp⟩⟩

private theorem klein_level_edge_diff (hm : 2 ≤ m) [NeZero m] [NeZero h] {y : Fin h}
    {i₁ i₂ : Fin m} {b₁ b₂ : Bool} (hne : i₁ ≠ i₂ ∨ b₁ ≠ b₂)
    {a₁ a₂ a₁' a₂' : Bool}
    (e1 : kleinTile m h (i₁, y) a₁ true =
      kleinTile m h (if b₁ then rowMap m h y i₁ - 1 else rowMap m h y i₁, nextRow y) a₁' false)
    (e2 : kleinTile m h (i₂, y) a₂ true =
      kleinTile m h (if b₂ then rowMap m h y i₂ - 1 else rowMap m h y i₂, nextRow y) a₂' false) :
    kleinTile m h (i₁, y) a₁ true ≠ kleinTile m h (i₂, y) a₂ true := by
  intro he
  obtain ⟨ht, _⟩ := klein_eq_of_same_b hm he
  have hi : i₁ = i₂ := congrArg Prod.fst ht
  subst hi
  have hb : b₁ ≠ b₂ := hne.resolve_left (not_not.mpr rfl)
  obtain ⟨ht', _⟩ := klein_eq_of_same_b hm (e1.symm.trans (he.trans e2))
  have hj := congrArg Prod.fst ht'
  have hsub_ne : ∀ x : Fin m, x ≠ x - 1 := fun x hx => by
    have h1 : (1 : Fin m) = 0 := by
      have := congrArg (fun z => x - z) hx
      simpa [sub_self, sub_sub_cancel] using this
    have hv := congrArg Fin.val h1
    have h1v : (1 : Fin m).val = 1 := by
      rw [Fin.val_one' m]; exact Nat.mod_eq_of_lt (by omega)
    rw [h1v] at hv; simp at hv
  cases b₁ <;> cases b₂
  · exact hb rfl
  · simp only [ite_true, Bool.false_eq_true, ite_false] at hj
    exact hsub_ne (rowMap m h y i₁) hj
  · simp only [ite_true, Bool.false_eq_true, ite_false] at hj
    exact hsub_ne (rowMap m h y i₁) hj.symm
  · exact hb rfl

/-- Between row `y` and `nextRow y`, any predicate that is not constant on their union has at
least two distinct crossing notes (both with second coordinate `nextRow y`). -/
private theorem klein_level_two_notes (hm : 2 ≤ m) [NeZero m] [NeZero h] (hh : 3 ≤ h)
    {Q : Fin m × Fin h → Prop} (y : Fin h)
    (ht : (∃ i, Q (i, y)) ∨ (∃ i, Q (i, nextRow y)))
    (hf : (∃ i, ¬Q (i, y)) ∨ (∃ i, ¬Q (i, nextRow y))) :
    ∃ v₁ v₂ : ZMod (2 * m) × Fin h, v₁ ≠ v₂ ∧ v₁.2 = nextRow y ∧ v₂.2 = nextRow y ∧
      (∃ t t' a a' c c', kleinTile m h t a c = v₁ ∧ kleinTile m h t' a' c' = v₁ ∧ Q t ∧ ¬Q t') ∧
      (∃ t t' a a' c c', kleinTile m h t a c = v₂ ∧ kleinTile m h t' a' c' = v₂ ∧ Q t ∧ ¬Q t') := by
  classical
  let f := rowMap m h y
  have hf_bij := rowMap_bijective (m := m) (h := h) y
  let g : Fin m → Fin m := fun k => if y.val + 1 < h then f k else f (-k)
  let rIdx : Fin m → Fin m := fun k => if y.val + 1 < h then k else -k
  let cyc : Fin (2 * m) → Fin m × Fin h := fun j =>
    let k : Fin m := ⟨j.val / 2, by omega⟩
    if j.val % 2 = 0 then (rIdx k, y) else (g k, nextRow y)
  have hcyc_t : ∃ j, Q (cyc j) := by
    rcases ht with ⟨i, hi⟩ | ⟨i, hi⟩
    · obtain ⟨k, hk⟩ : ∃ k : Fin m, rIdx k = i := by
        unfold rIdx; split_ifs; exact ⟨i, rfl⟩; exact ⟨-i, by simp⟩
      refine ⟨⟨2 * k.val, by omega⟩, ?_⟩
      change Q (if (2 * k.val) % 2 = 0 then (rIdx ⟨(2 * k.val) / 2, by omega⟩, y)
                else (g ⟨(2 * k.val) / 2, by omega⟩, nextRow y))
      simp only [Nat.mul_mod_right, ite_true]
      have hk' : (⟨(2 * k.val) / 2, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
      rwa [hk', hk]
    · obtain ⟨k, hk⟩ : ∃ k : Fin m, g k = i := by
        unfold g; split_ifs
        · exact hf_bij.2 i
        · obtain ⟨u, hu⟩ := hf_bij.2 i; exact ⟨-u, by simpa using hu⟩
      refine ⟨⟨2 * k.val + 1, by omega⟩, ?_⟩
      change Q (if (2 * k.val + 1) % 2 = 0 then (rIdx ⟨(2 * k.val + 1) / 2, by omega⟩, y)
                else (g ⟨(2 * k.val + 1) / 2, by omega⟩, nextRow y))
      have hodd : (2 * k.val + 1) % 2 ≠ 0 := by omega
      simp only [hodd, ite_false]
      have hk' : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
      rwa [hk', hk]
  have hcyc_f : ∃ j, ¬Q (cyc j) := by
    rcases hf with ⟨i, hi⟩ | ⟨i, hi⟩
    · obtain ⟨k, hk⟩ : ∃ k : Fin m, rIdx k = i := by
        unfold rIdx; split_ifs; exact ⟨i, rfl⟩; exact ⟨-i, by simp⟩
      refine ⟨⟨2 * k.val, by omega⟩, ?_⟩
      change ¬Q (if (2 * k.val) % 2 = 0 then (rIdx ⟨(2 * k.val) / 2, by omega⟩, y)
                 else (g ⟨(2 * k.val) / 2, by omega⟩, nextRow y))
      simp only [Nat.mul_mod_right, ite_true]
      have hk' : (⟨(2 * k.val) / 2, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
      rwa [hk', hk]
    · obtain ⟨k, hk⟩ : ∃ k : Fin m, g k = i := by
        unfold g; split_ifs
        · exact hf_bij.2 i
        · obtain ⟨u, hu⟩ := hf_bij.2 i; exact ⟨-u, by simpa using hu⟩
      refine ⟨⟨2 * k.val + 1, by omega⟩, ?_⟩
      change ¬Q (if (2 * k.val + 1) % 2 = 0 then (rIdx ⟨(2 * k.val + 1) / 2, by omega⟩, y)
                 else (g ⟨(2 * k.val + 1) / 2, by omega⟩, nextRow y))
      have hodd : (2 * k.val + 1) % 2 ≠ 0 := by omega
      simp only [hodd, ite_false]
      have hk' : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
      rwa [hk', hk]
  have hne_row : y ≠ nextRow y := by
    unfold nextRow; split_ifs with hy
    · intro e; have := congrArg Fin.val e; dsimp at this; omega
    · intro e; have := congrArg Fin.val e; dsimp at this; have := y.isLt; omega
  have hcyc_inj : Function.Injective cyc := by
    intro a b e
    change (if a.val % 2 = 0 then (rIdx ⟨a.val / 2, by omega⟩, y)
            else (g ⟨a.val / 2, by omega⟩, nextRow y)) =
           (if b.val % 2 = 0 then (rIdx ⟨b.val / 2, by omega⟩, y)
            else (g ⟨b.val / 2, by omega⟩, nextRow y)) at e
    split_ifs at e with ha hb
    · have hr : rIdx ⟨a.val / 2, by omega⟩ = rIdx ⟨b.val / 2, by omega⟩ := congrArg Prod.fst e
      have hk : a.val / 2 = b.val / 2 := by
        unfold rIdx at hr; split_ifs at hr
        · exact congrArg Fin.val hr
        · exact congrArg Fin.val (neg_injective hr)
      exact Fin.ext (by omega)
    · exact absurd (congrArg Prod.snd e) hne_row
    · exact absurd (congrArg Prod.snd e).symm hne_row
    · have hg : g ⟨a.val / 2, by omega⟩ = g ⟨b.val / 2, by omega⟩ := congrArg Prod.fst e
      have hk : a.val / 2 = b.val / 2 := by
        unfold g at hg; split_ifs at hg
        · exact congrArg Fin.val (hf_bij.1 hg)
        · exact congrArg Fin.val (neg_injective (hf_bij.1 hg))
      exact Fin.ext (by omega)
  have hedge : ∀ j : Fin (2 * m), ∃ (i : Fin m) (b : Bool),
      ((cyc j = (i, y) ∧ cyc (j + 1) = (if b then f i - 1 else f i, nextRow y)) ∨
       (cyc (j + 1) = (i, y) ∧ cyc j = (if b then f i - 1 else f i, nextRow y))) ∧
      (∀ j' : Fin (2 * m), j' ≠ j →
        ∀ i' b',
          ((cyc j' = (i', y) ∧ cyc (j' + 1) = (if b' then f i' - 1 else f i', nextRow y)) ∨
           (cyc (j' + 1) = (i', y) ∧ cyc j' = (if b' then f i' - 1 else f i', nextRow y))) →
          i' ≠ i ∨ b' ≠ b) := by
    intro j
    let k : Fin m := ⟨j.val / 2, by omega⟩
    let k1 : Fin m := k + 1
    have hval1 : (j + 1).val = (j.val + 1) % (2 * m) := by
      have h1 : (1 : Fin (2 * m)).val = 1 := by
        rw [Fin.val_one' (2 * m)]; exact Nat.mod_eq_of_lt (by omega)
      rw [Fin.val_add, h1]
    have hdiv_even : j.val % 2 = 0 →
        (j + 1).val % 2 = 1 ∧ (j + 1).val / 2 = k.val := by
      intro he
      have hlt : j.val + 1 < 2 * m := by have := j.isLt; omega
      rw [hval1, Nat.mod_eq_of_lt hlt]
      exact ⟨by omega, by change (j.val + 1) / 2 = j.val / 2; omega⟩
    have hdiv_odd : j.val % 2 = 1 →
        (j + 1).val % 2 = 0 ∧ (j + 1).val / 2 = k1.val := by
      intro ho; rw [hval1]
      by_cases hlast : j.val + 1 = 2 * m
      · have hk1 : k1.val = 0 := by
          have hkval : k.val = m - 1 := by change j.val / 2 = m - 1; omega
          have h1v : (1 : Fin m).val = 1 := by
            rw [Fin.val_one' m]; exact Nat.mod_eq_of_lt (by omega)
          have : k1 = 0 := Fin.ext (by
            change (k.val + (1 : Fin m).val) % m = 0
            rw [hkval, h1v, Nat.sub_add_cancel (by omega : 0 < m), Nat.mod_self])
          rw [this]; rfl
        rw [hlast, Nat.mod_self, hk1]; simp
      · have hlt : j.val + 1 < 2 * m := by have := j.isLt; omega
        have h1v : (1 : Fin m).val = 1 := by
          rw [Fin.val_one' m]; exact Nat.mod_eq_of_lt (by omega)
        have hk1 : k1.val = k.val + 1 := by
          change (k.val + (1 : Fin m).val) % m = k.val + 1
          rw [h1v]; exact Nat.mod_eq_of_lt (by change j.val / 2 + 1 < m; omega)
        rw [Nat.mod_eq_of_lt hlt, hk1]
        exact ⟨by omega, by change (j.val + 1) / 2 = j.val / 2 + 1; omega⟩
    have hstep_b : ∀ k : Fin m, g k = f (rIdx k) ∧ g k = f (rIdx (k + 1)) - 1 := by
      intro k; unfold g rIdx f rowMap
      split_ifs with hy he
      · exact ⟨rfl, by simp⟩
      · exact ⟨rfl, by simp⟩
      · refine ⟨rfl, ?_⟩
        have : -(k + 1) = -k - 1 := by abel
        simp [this]
    have huniq : ∀ j' : Fin (2 * m), j' ≠ j →
        ∀ (i' : Fin m) (b' : Bool),
          ((cyc j' = (i', y) ∧ cyc (j' + 1) = (if b' then f i' - 1 else f i', nextRow y)) ∨
           (cyc (j' + 1) = (i', y) ∧ cyc j' = (if b' then f i' - 1 else f i', nextRow y))) →
          ∀ (i : Fin m) (b : Bool),
            ((cyc j = (i, y) ∧ cyc (j + 1) = (if b then f i - 1 else f i, nextRow y)) ∨
             (cyc (j + 1) = (i, y) ∧ cyc j = (if b then f i - 1 else f i, nextRow y))) →
            i' ≠ i ∨ b' ≠ b := by
      intro j' hne i' b' h' i b h
      by_contra hboth
      push Not at hboth
      obtain ⟨rfl, rfl⟩ := hboth
      have hno2 : ∀ x : Fin (2 * m), (x + 1) + 1 ≠ x := fun x hx => by
        have h1v : (1 : Fin (2 * m)).val = 1 := by
          rw [Fin.val_one' (2 * m)]; exact Nat.mod_eq_of_lt (by omega)
        have hv : ((x.val + 1) % (2 * m) + 1) % (2 * m) = x.val := by
          have := congrArg Fin.val hx
          rwa [Fin.val_add, Fin.val_add, h1v] at this
        rw [Nat.mod_add_mod] at hv
        have hxlt := x.isLt
        by_cases h1 : x.val + 2 < 2 * m
        · rw [Nat.mod_eq_of_lt h1] at hv; omega
        · have h2 : x.val + 2 = (x.val + 2 - 2 * m) + 2 * m := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
      rcases h' with ⟨h'1, h'2⟩ | ⟨h'1, h'2⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (hcyc_inj (h'1.trans h1.symm))
      · have ej : j' = j + 1 := hcyc_inj (h'1.trans h1.symm)
        have ej1 : j' + 1 = j := hcyc_inj (h'2.trans h2.symm)
        exact hno2 j (by rw [← ej]; exact ej1)
      · have ej : j = j' + 1 := hcyc_inj (h1.trans h'1.symm)
        have ej1 : j + 1 = j' := hcyc_inj (h2.trans h'2.symm)
        exact hno2 j' (by rw [← ej]; exact ej1)
      · exact hne (hcyc_inj (h'2.trans h2.symm))
    by_cases hp : j.val % 2 = 0
    · obtain ⟨hp1, hd1⟩ := hdiv_even hp
      have hpair : cyc j = (rIdx k, y) ∧ cyc (j + 1) = (f (rIdx k), nextRow y) := by
        refine ⟨by simp [cyc, hp, k], ?_⟩
        change (if (j + 1).val % 2 = 0 then (rIdx ⟨(j + 1).val / 2, by have := (j + 1).isLt; omega⟩, y)
                else (g ⟨(j + 1).val / 2, by have := (j + 1).isLt; omega⟩, nextRow y)) = _
        have hk_eq : (⟨(j + 1).val / 2, by have := (j + 1).isLt; omega⟩ : Fin m) = k := Fin.ext hd1
        simp only [hp1, Nat.one_ne_zero, ite_false, hk_eq]
        exact Prod.ext (hstep_b k).1 rfl
      exact ⟨rIdx k, false, Or.inl (by simpa using hpair), fun j' hne i' b' h' =>
        huniq j' hne i' b' h' (rIdx k) false (Or.inl (by simpa using hpair))⟩
    · have ho : j.val % 2 = 1 := by omega
      obtain ⟨hp1, hd1⟩ := hdiv_odd ho
      have hpair : cyc (j + 1) = (rIdx k1, y) ∧ cyc j = (f (rIdx k1) - 1, nextRow y) := by
        refine ⟨?_, ?_⟩
        · change (if (j + 1).val % 2 = 0 then (rIdx ⟨(j + 1).val / 2, by have := (j + 1).isLt; omega⟩, y)
                  else (g ⟨(j + 1).val / 2, by have := (j + 1).isLt; omega⟩, nextRow y)) = _
          have hk_eq : (⟨(j + 1).val / 2, by have := (j + 1).isLt; omega⟩ : Fin m) = k1 := Fin.ext hd1
          simp only [hp1, ite_true, hk_eq]
        · change (if j.val % 2 = 0 then (rIdx k, y) else (g k, nextRow y)) = _
          simp only [ho, Nat.one_ne_zero, ite_false]
          exact Prod.ext (hstep_b k).2 rfl
      exact ⟨rIdx k1, true, Or.inr (by simpa using hpair), fun j' hne i' b' h' =>
        huniq j' hne i' b' h' (rIdx k1) true (Or.inr (by simpa using hpair))⟩
  obtain ⟨j₁, h1t, h1f⟩ := exists_transition (fun j => Q (cyc j)) hcyc_t hcyc_f
  obtain ⟨j₂, h2f, h2t⟩ := exists_transition (fun j => ¬Q (cyc j)) hcyc_f (by simpa using hcyc_t)
  have h2t' : Q (cyc (j₂ + 1)) := by simpa using h2t
  have hne_j : j₁ ≠ j₂ := fun e => by subst e; exact h2f h1t
  obtain ⟨i₁, b₁, he1, hu1⟩ := hedge j₁
  obtain ⟨i₂, b₂, he2, _⟩ := hedge j₂
  have hpair_ne : i₂ ≠ i₁ ∨ b₂ ≠ b₁ := hu1 j₂ hne_j.symm i₂ b₂ he2
  have mk_note : ∀ (i : Fin m) (b : Bool),
      ∃ v : ZMod (2 * m) × Fin h, ∃ a a' : Bool,
        v.2 = nextRow y ∧
        kleinTile m h (i, y) a true = v ∧
        kleinTile m h (if b then f i - 1 else f i, nextRow y) a' false = v := by
    intro i b
    obtain ⟨⟨a0, a0', e0⟩, ⟨a1, a1', e1⟩⟩ := klein_top_join hm y i
    cases b
    · refine ⟨_, a0, a0', ?_, rfl, e0.symm⟩
      rw [e0]; unfold kleinTile; simp
    · refine ⟨_, a1, a1', ?_, rfl, e1.symm⟩
      rw [e1]; unfold kleinTile; simp
  obtain ⟨v₁, a₁, a₁', hv1y, h1a, h1b⟩ := mk_note i₁ b₁
  obtain ⟨v₂, a₂, a₂', hv2y, h2a, h2b⟩ := mk_note i₂ b₂
  have hpair_ne' : i₁ ≠ i₂ ∨ b₁ ≠ b₂ := hpair_ne.imp Ne.symm Ne.symm
  have hv_ne : v₁ ≠ v₂ := by
    rw [← h1a, ← h2a]
    exact klein_level_edge_diff hm hpair_ne' (h1a.trans h1b.symm) (h2a.trans h2b.symm)
  refine ⟨v₁, v₂, hv_ne, hv1y, hv2y, ?_, ?_⟩
  · rcases he1 with ⟨p, q⟩ | ⟨p, q⟩
    · rw [p] at h1t; rw [q] at h1f
      exact ⟨_, _, a₁, a₁', true, false, h1a, h1b, h1t, h1f⟩
    · rw [q] at h1t; rw [p] at h1f
      exact ⟨_, _, a₁', a₁, false, true, h1b, h1a, h1t, h1f⟩
  · rcases he2 with ⟨p, q⟩ | ⟨p, q⟩
    · rw [p] at h2f; rw [q] at h2t'
      exact ⟨_, _, a₂', a₂, false, true, h2b, h2a, h2t', h2f⟩
    · rw [q] at h2f; rw [p] at h2t'
      exact ⟨_, _, a₂, a₂', true, false, h2a, h2b, h2t', h2f⟩

/-- **No two notes cut the `2m × h` Klein bottle board** (`m ≥ 2`, `h ≥ 3`). -/
theorem klein_noGap (hm : 2 ≤ m) (hh : 3 ≤ h) [NeZero h] : NoGap (kleinTile m h) := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero (2 * m) := ⟨by omega⟩
  intro Q ⟨⟨i₀, y₀⟩, h₀⟩ ⟨⟨i₁, y₁⟩, h₁⟩ g g'
  have of_four : ∀ {v₁ v₂ v₃ v₄ : ZMod (2 * m) × Fin h},
      v₁ ≠ v₂ → v₃ ≠ v₄ → v₁.2 ≠ v₃.2 → v₁.2 = v₂.2 → v₃.2 = v₄.2 →
      (∃ t t' a a' c c', kleinTile m h t a c = v₁ ∧ kleinTile m h t' a' c' = v₁ ∧ Q t ∧ ¬Q t') →
      (∃ t t' a a' c c', kleinTile m h t a c = v₂ ∧ kleinTile m h t' a' c' = v₂ ∧ Q t ∧ ¬Q t') →
      (∃ t t' a a' c c', kleinTile m h t a c = v₃ ∧ kleinTile m h t' a' c' = v₃ ∧ Q t ∧ ¬Q t') →
      (∃ t t' a a' c c', kleinTile m h t a c = v₄ ∧ kleinTile m h t' a' c' = v₄ ∧ Q t ∧ ¬Q t') →
      ∃ t t' a c a' c', kleinTile m h t a c = kleinTile m h t' a' c' ∧
        Q t ∧ ¬Q t' ∧ kleinTile m h t a c ≠ g ∧ kleinTile m h t a c ≠ g' := by
    intro v₁ v₂ v₃ v₄ h12 h34 h13 h12y h34y p1 p2 p3 p4
    have pick : ∃ v, (v = v₁ ∨ v = v₂ ∨ v = v₃ ∨ v = v₄) ∧ v ≠ g ∧ v ≠ g' := by
      by_contra hall
      push Not at hall
      have hcard : ({v₁, v₂, v₃, v₄} : Finset _).card ≤ ({g, g'} : Finset _).card := by
        refine Finset.card_le_card fun v hv => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        by_cases hvg : v = g
        · exact Or.inl hvg
        · exact Or.inr (hall v hv hvg)
      have h4 : ({v₁, v₂, v₃, v₄} : Finset _).card = 4 := by
        have h13' : v₁ ≠ v₃ := fun e => h13 (congrArg Prod.snd e)
        have h14' : v₁ ≠ v₄ := fun e => h13 (by rw [congrArg Prod.snd e, ← h34y])
        have h23' : v₂ ≠ v₃ := fun e => h13 (by rw [h12y, congrArg Prod.snd e])
        have h24' : v₂ ≠ v₄ := fun e => h13 (by rw [h12y, congrArg Prod.snd e, ← h34y])
        simp [Finset.card_insert_of_notMem, h12, h13', h14', h23', h24', h34]
      have h2 := Finset.card_le_two (a := g) (b := g')
      omega
    obtain ⟨v, hv, hvg, hvg'⟩ := pick
    rcases hv with rfl | rfl | rfl | rfl
    · obtain ⟨t, t', a, a', c, c', e1, e2, qt, qnt⟩ := p1
      exact ⟨t, t', a, c, a', c', e1.trans e2.symm, qt, qnt, by rwa [e1], by rwa [e1]⟩
    · obtain ⟨t, t', a, a', c, c', e1, e2, qt, qnt⟩ := p2
      exact ⟨t, t', a, c, a', c', e1.trans e2.symm, qt, qnt, by rwa [e1], by rwa [e1]⟩
    · obtain ⟨t, t', a, a', c, c', e1, e2, qt, qnt⟩ := p3
      exact ⟨t, t', a, c, a', c', e1.trans e2.symm, qt, qnt, by rwa [e1], by rwa [e1]⟩
    · obtain ⟨t, t', a, a', c, c', e1, e2, qt, qnt⟩ := p4
      exact ⟨t, t', a, c, a', c', e1.trans e2.symm, qt, qnt, by rwa [e1], by rwa [e1]⟩
  by_cases hmix : ∃ y : Fin h, (∃ i, Q (i, y)) ∧ (∃ i, ¬Q (i, y))
  · obtain ⟨y, hyt, hyf⟩ := hmix
    let py : Fin h := if hy : y.val = 0 then ⟨h - 1, by omega⟩ else ⟨y.val - 1, by omega⟩
    have hpy : nextRow py = y := by
      unfold nextRow py
      by_cases h0 : y.val = 0
      · simp only [h0, dite_true]
        have hnot : ¬(h - 1 + 1 < h) := by omega
        simp only [hnot, dite_false]
        exact Fin.ext h0.symm
      · simp only [h0, dite_false]
        have hlt : y.val - 1 + 1 < h := by have := y.isLt; omega
        simp only [hlt, dite_true]
        exact Fin.ext (by dsimp; omega)
    have hpy_ne : py ≠ y := by
      intro e; rw [e] at hpy
      unfold nextRow at hpy; split_ifs at hpy with h1
      · have := congrArg Fin.val hpy; dsimp at this; omega
      · have := congrArg Fin.val hpy; dsimp at this; have := y.isLt; omega
    obtain ⟨v₁, v₂, h12, h1y, h2y, p1, p2⟩ := klein_level_two_notes hm hh y (Or.inl hyt) (Or.inl hyf)
    obtain ⟨v₃, v₄, h34, h3y, h4y, p3, p4⟩ := klein_level_two_notes hm hh py
      (Or.inr (by rwa [hpy])) (Or.inr (by rwa [hpy]))
    have hrow_ne : nextRow y ≠ nextRow py := fun e => hpy_ne (nextRow_injective e).symm
    exact of_four h12 h34 (by rw [h1y, h3y]; exact hrow_ne) (h1y.trans h2y.symm) (h3y.trans h4y.symm)
      p1 p2 p3 p4
  · push Not at hmix
    let full : Fin h → Prop := fun y => ∀ i, Q (i, y)
    have hf_t : ∃ y, full y := ⟨y₀, fun i => hmix y₀ ⟨i₀, h₀⟩ i⟩
    have hf_f : ∃ y, ¬full y := ⟨y₁, fun hf => h₁ (hf i₁)⟩
    obtain ⟨ya, hta, hfa⟩ := exists_transition full hf_t hf_f
    obtain ⟨yb, hfb, htb⟩ := exists_transition (fun y => ¬full y) hf_f (by simpa using hf_t)
    have htb' : full (yb + 1) := by simpa using htb
    have hy_ne : ya ≠ yb := fun e => by subst e; exact hfb hta
    have hnr_eq : ∀ y : Fin h, nextRow y = y + 1 := fun y => by
      unfold nextRow
      have h1 : (1 : Fin h).val = 1 := by
        rw [Fin.val_one' h]; exact Nat.mod_eq_of_lt (by omega)
      apply Fin.ext; rw [Fin.val_add, h1]
      split_ifs with hy
      · dsimp; exact (Nat.mod_eq_of_lt hy).symm
      · dsimp; have : y.val + 1 = h := by have := y.isLt; omega
        rw [this, Nat.mod_self]
    have hfull_two : ∀ y : Fin h, (full y ∧ ¬full (nextRow y)) ∨ (¬full y ∧ full (nextRow y)) →
        ∃ v₁ v₂ : ZMod (2 * m) × Fin h, v₁ ≠ v₂ ∧ v₁.2 = nextRow y ∧ v₂.2 = nextRow y ∧
          (∃ t t' a a' c c', kleinTile m h t a c = v₁ ∧ kleinTile m h t' a' c' = v₁ ∧ Q t ∧ ¬Q t') ∧
          (∃ t t' a a' c c', kleinTile m h t a c = v₂ ∧ kleinTile m h t' a' c' = v₂ ∧ Q t ∧ ¬Q t') := by
      intro y hy
      have h_all : (full y ∧ ∀ i, ¬Q (i, nextRow y)) ∨ ((∀ i, ¬Q (i, y)) ∧ full (nextRow y)) := by
        rcases hy with ⟨hf1, hn2⟩ | ⟨hn1, hf2⟩
        · exact Or.inl ⟨hf1, fun i hi => hn2 (fun j => hmix (nextRow y) ⟨i, hi⟩ j)⟩
        · exact Or.inr ⟨fun i hi => hn1 (fun j => hmix y ⟨i, hi⟩ j), hf2⟩
      let i0 : Fin m := ⟨0, by omega⟩
      let i1 : Fin m := ⟨1, by omega⟩
      have hi01 : i0 ≠ i1 := fun e => by have := congrArg Fin.val e; dsimp [i0, i1] at this; omega
      obtain ⟨⟨a0, a0', e0⟩, _⟩ := klein_top_join hm y i0
      obtain ⟨⟨a1, a1', e1⟩, _⟩ := klein_top_join hm y i1
      have hv0y : (kleinTile m h (i0, y) a0 true).2 = nextRow y := by
        rw [e0]; unfold kleinTile; simp
      have hv1y : (kleinTile m h (i1, y) a1 true).2 = nextRow y := by
        rw [e1]; unfold kleinTile; simp
      have hv_ne : kleinTile m h (i0, y) a0 true ≠ kleinTile m h (i1, y) a1 true :=
        klein_level_edge_diff hm (b₁ := false) (b₂ := false) (Or.inl hi01) e0 e1
      refine ⟨_, _, hv_ne, hv0y, hv1y, ?_, ?_⟩
      · rcases h_all with ⟨hf1, hn2⟩ | ⟨hn1, hf2⟩
        · exact ⟨_, _, a0, a0', true, false, rfl, e0.symm, hf1 i0, hn2 _⟩
        · exact ⟨_, _, a0', a0, false, true, e0.symm, rfl, hf2 _, hn1 i0⟩
      · rcases h_all with ⟨hf1, hn2⟩ | ⟨hn1, hf2⟩
        · exact ⟨_, _, a1, a1', true, false, rfl, e1.symm, hf1 i1, hn2 _⟩
        · exact ⟨_, _, a1', a1, false, true, e1.symm, rfl, hf2 _, hn1 i1⟩
    obtain ⟨v₁, v₂, h12, h1y, h2y, p1, p2⟩ := hfull_two ya (Or.inl ⟨hta, by rwa [hnr_eq]⟩)
    obtain ⟨v₃, v₄, h34, h3y, h4y, p3, p4⟩ := hfull_two yb (Or.inr ⟨hfb, by rwa [hnr_eq]⟩)
    have hrow_ne : nextRow ya ≠ nextRow yb := fun e => hy_ne (nextRow_injective e)
    exact of_four h12 h34 (by rw [h1y, h3y]; exact hrow_ne) (h1y.trans h2y.symm) (h3y.trans h4y.symm)
      p1 p2 p3 p4

/-- **Backbites link all rows of every `2m × h` Klein bottle grid** (`m ≥ 2`, `h ≥ 3`). -/
theorem backbiteLinked_klein (hm : 2 ≤ m) (hh : 3 ≤ h) [NeZero h] :
    BackbiteLinked (gridGraph (kleinTile m h)) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  exact backbiteLinked_of_noGap (klein_isBoard hm hh) (klein_isBoard hm hh).isGrid (klein_noGap hm hh)

end Backbite.Tiles
