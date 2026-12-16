module

public import MusicConjectures.Chords.PairCounts
public import MusicConjectures.Chords.TriadHalf

/-!
# Four-note chords with two notes half the note clock apart

Let `n = 2 * h` with 8 not dividing `n`, and `A = {0, h, b, c}` a chord of four notes with no
period. **If the numbers of walks in the cover tell half the note clock from the other intervals,
and `4 * (c - b) ≠ 0`, the nerve of the cover determines `A` up to an affine map**
(`affineEquiv_of_nerveIso_tetrad_half_walks`). It is enough that half the note clock is the only
interval that occurs twice in `A` (`affineEquiv_of_nerveIso_tetrad_half`).

This is a case of the theorem of H. Koike and I. Kovács ("Isomorphic tetravalent cyclic Haar
graphs", Ars Math. Contemp. 7 (2014), 215–235, arXiv:1212.3208, Theorem 1.1, p. 2), by another
proof, which shows where the number 8 comes from.

* A nerve isomorphism keeps the pairs of degrees and the pairs of chords half the note clock apart
  (`map_add_half`).
* So the two notes `0` and `h` keep their names, up to their exchange. The names of `b` and `c` are
  the same in all the chords that can be reached.
* This gives the images of `b` and `c` up to adding `h`, and the number of steps after which the
  interval `c - b` closes. When 8 does not divide `n`, that number settles the choice between an
  interval and the same interval plus `h` (`exists_unit_lift`).
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n : ℕ} [NeZero n]

section Arithmetic

variable {h : ℕ}

omit [NeZero n] in
theorem half_add_half (hn : n = 2 * h) : (h : ZMod n) + h = 0 := by
  have : ((2 * h : ℕ) : ZMod n) = 0 := by rw [← hn]; exact ZMod.natCast_self n
  push_cast at this
  linear_combination this

/-- Only `0` and half the note clock vanish when doubled. -/
theorem eq_zero_or_half (hn : n = 2 * h) {x : ZMod n} (hx : x + x = 0) : x = 0 ∨ x = h := by
  have h₁ : ((x.val + x.val : ℕ) : ZMod n) = 0 := by
    push_cast; rw [ZMod.natCast_zmod_val]; exact hx
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h₁
  have hlt := ZMod.val_lt x
  have hk2 : k < 2 := by
    by_contra hge
    have : n * 2 ≤ n * k := Nat.mul_le_mul_left n (not_lt.mp hge)
    omega
  have hval : x.val = 0 ∨ x.val = h := by
    interval_cases k <;> omega
  rcases hval with h₀ | h₀
  · exact .inl ((ZMod.val_eq_zero x).mp h₀)
  · exact .inr (by rw [← h₀, ZMod.natCast_zmod_val])

theorem half_ne_zero (hn : n = 2 * h) : (h : ZMod n) ≠ 0 := by
  intro h₀
  have hpos := NeZero.pos n
  have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h₀)
  omega

/-- Two pairs of elements with the same relations are sent one to the other by a unit. -/
theorem exists_unit_pair {a₁ a₂ a₁' a₂' : ZMod n}
    (H : ∀ k l : ℕ, (k : ZMod n) * a₁ + l * a₂ = 0 ↔ (k : ZMod n) * a₁' + l * a₂' = 0) :
    ∃ u v : ZMod n, u * v = 1 ∧ u * a₁ = a₁' ∧ u * a₂ = a₂' := by
  have H' : ∀ k l : ZMod n, k * a₁ + l * a₂ = 0 ↔ k * a₁' + l * a₂' = 0 := by
    intro k l
    have := H k.val l.val
    rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
  set S := AddSubgroup.closure ({a₁, a₂} : Set (ZMod n)) with hS
  obtain ⟨⟨g, hg⟩, hgen⟩ := IsAddCyclic.exists_generator (α := S)
  obtain ⟨r, s, hrs⟩ := AddSubgroup.mem_closure_pair.mp hg
  have mul : ∀ a ∈ S, ∃ k : ZMod n, k * g = a := by
    intro a ha
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hgen ⟨a, ha⟩)
    exact ⟨k, by rw [← zsmul_eq_mul]; exact congrArg Subtype.val hk⟩
  obtain ⟨k₁, hk₁⟩ := mul a₁ (AddSubgroup.subset_closure (by simp))
  obtain ⟨k₂, hk₂⟩ := mul a₂ (AddSubgroup.subset_closure (by simp))
  rw [zsmul_eq_mul, zsmul_eq_mul] at hrs
  obtain ⟨u, v, huv, hu⟩ := exists_unit_mul_eq g ((r : ZMod n) * a₁' + s * a₂') (fun k => by
    have := H' (k * r) (k * s)
    rw [← hrs]
    constructor
    · intro e; linear_combination this.mp (by linear_combination e)
    · intro e; linear_combination this.mpr (by linear_combination e))
  refine ⟨u, v, huv, ?_, ?_⟩
  · have := (H' (k₁ * r - 1) (k₁ * s)).mp (by linear_combination hk₁ + k₁ * hrs)
    linear_combination -u * hk₁ + k₁ * hu + this
  · have := (H' (k₂ * r) (k₂ * s - 1)).mp (by linear_combination hk₂ + k₂ * hrs)
    linear_combination -u * hk₂ + k₂ * hu + this

/-- **Where 8 comes in.** If a unit sends `d` to `d'` up to half the note clock, and `d` and `d'`
close after the same numbers of steps, another unit, equal to the first up to half the note clock,
sends `d` to `d'` exactly, when 8 does not divide the number of degrees. -/
theorem exists_unit_lift (hn : n = 2 * h) (h8 : ¬ 8 ∣ n) {u v d d' : ZMod n} (huv : u * v = 1)
    (hd : 2 * (u * d) = 2 * d') (H : ∀ k : ℕ, (k : ZMod n) * d = 0 ↔ (k : ZMod n) * d' = 0) :
    ∃ w z : ZMod n, w * z = 1 ∧ w * d = d' ∧ (w = u ∨ w = u + h) := by
  have oo := half_add_half hn
  have o0 := half_ne_zero hn
  have hmul : ∀ x : ZMod n, (h : ZMod n) * x = 0 ∨ (h : ZMod n) * x = h := fun x =>
    eq_zero_or_half hn (by linear_combination x * oo)
  have hunit : ∀ x y : ZMod n, x * y = 1 → (h : ZMod n) * x = h := fun x y hxy =>
    (hmul x).resolve_left fun h₀ => o0 (by linear_combination y * h₀ - (h : ZMod n) * hxy)
  have hu := hunit u v huv
  have hv := hunit v u (by linear_combination huv)
  rcases eq_zero_or_half hn (x := u * d - d') (by linear_combination hd) with e | e
  · exact ⟨u, v, huv, by linear_combination e, .inl rfl⟩
  rcases Nat.even_or_odd' h with ⟨m, hm | hm⟩
  · have hm' : (h : ZMod n) = 2 * m := by rw [hm]; push_cast; ring
    have hh : (h : ZMod n) * h = 0 := by linear_combination (h : ZMod n) * hm' + (m : ZMod n) * oo
    rcases hmul d with hd0 | hd0
    · -- the interval is even: the numbers of steps differ
      exfalso
      have hmo : (m : ZMod n) * h = h := by
        obtain ⟨t, ht⟩ : ∃ t, m = 2 * t + 1 := by
          rcases Nat.even_or_odd' m with ⟨t, ht | ht⟩
          · exact absurd ⟨t, by omega⟩ h8
          · exact ⟨t, ht⟩
        have : (m : ZMod n) = 2 * t + 1 := by rw [ht]; push_cast; ring
        linear_combination (h : ZMod n) * this + (t : ZMod n) * oo
      have h₂ := eq_zero_or_half hn (x := (m : ZMod n) * d)
        (by linear_combination hd0 - d * hm')
      have key := H m
      rcases h₂ with h₂ | h₂
      · exact o0 (by linear_combination u * h₂ - key.mp h₂ - (m : ZMod n) * e - hmo)
      · exact o0 (h₂ ▸ key.mpr (by linear_combination u * h₂ - (m : ZMod n) * e - hmo + hu))
    · refine ⟨u + h, v + h, ?_, ?_, .inr rfl⟩
      · linear_combination huv + hu + hv + hh + oo
      · linear_combination e + hd0 + oo
  · -- an odd half: the numbers of steps differ
    exfalso
    have hm' : (h : ZMod n) = 2 * m + 1 := by rw [hm]; push_cast; ring
    have hh : (h : ZMod n) * h = h := by linear_combination (h : ZMod n) * hm' + (m : ZMod n) * oo
    have key := H h
    rcases hmul d with hd0 | hd0
    · exact o0 (by linear_combination u * hd0 - key.mp hd0 - (h : ZMod n) * e - hh)
    · exact o0 (hd0 ▸ key.mpr (by linear_combination u * hd0 - (h : ZMod n) * e - hh + hu))

end Arithmetic

/-- A relabelling that keeps the numbers of walks keeps the pairs half the note clock apart, when
these numbers tell half the note clock from the other intervals. -/
theorem map_add_half {h : ℕ} (hn : n = 2 * h) {A B : Finset (ZMod n)} (f : Equiv.Perm (ZMod n))
    (hf : ∀ m x y, walks B m 0 (f y - f x) = walks A m 0 (y - x))
    (h₁ : ∀ d : ZMod n, (∀ m, walks A m 0 d = walks A m 0 h) → d = h) (x : ZMod n) :
    f (x + h) = f x + h := by
  have o0 := half_ne_zero hn
  have a₁ : ∀ m, walks B m 0 (f x - f (x + h)) = walks A m 0 h := by
    intro m
    rw [← neg_sub, walks_neg, hf, add_sub_cancel_left]
  obtain ⟨z, hz⟩ := f.surjective (2 * f x - f (x + h))
  have a₂ : ∀ m, walks A m 0 (z - x) = walks A m 0 h := by
    intro m
    rw [← hf, hz, ← a₁ m]; congr 1; ring
  have a₃ : f (x + h) ≠ f x := fun e => o0 (by linear_combination f.injective e)
  have a₅ : z = x + h := by linear_combination h₁ _ a₂
  rw [a₅] at hz
  rcases eq_zero_or_half hn (x := f (x + h) - f x) (by linear_combination hz) with e | e
  · exact absurd (sub_eq_zero.mp e) a₃
  · linear_combination e

set_option maxHeartbeats 1600000 in
-- one long proof: the renaming of the notes is followed from chord to chord
/-- **A chord of four notes with two notes half the note clock apart is determined by the nerve of
its cover up to an affine map**, when 8 does not divide the number of degrees, the chord has no
period, the numbers of walks tell half the note clock from the other intervals, and
`4 * (c - b) ≠ 0`. -/
theorem affineEquiv_of_nerveIso_tetrad_half_walks {h : ℕ} (hn : n = 2 * h) (h8 : ¬ 8 ∣ n)
    {b c : ZMod n} (hA : ({0, (h : ZMod n), b, c} : Finset (ZMod n)).card = 4)
    (hper : Function.Injective fun x : ZMod n => ({0, (h : ZMod n), b, c} : Finset _).image (x - ·))
    (h₁ : ∀ d : ZMod n, (∀ m, walks {0, (h : ZMod n), b, c} m 0 d =
      walks {0, (h : ZMod n), b, c} m 0 h) → d = h)
    (h₂ : 4 * (c - b) ≠ 0) {B : Finset (ZMod n)} (hB : B.card = 4)
    (hN : NerveIso {0, (h : ZMod n), b, c} B) : AffineEquiv {0, (h : ZMod n), b, c} B := by
  set A : Finset (ZMod n) := {0, (h : ZMod n), b, c} with hAdef
  have oo := half_add_half hn
  have o0 := half_ne_zero hn
  have hbc : b ≠ c := fun e => h₂ (by rw [e]; ring)
  have m0 : (0 : ZMod n) ∈ A := by simp [hAdef]
  have mo : (h : ZMod n) ∈ A := by simp [hAdef]
  have mb : b ∈ A := by simp [hAdef]
  have mc : c ∈ A := by simp [hAdef]
  obtain ⟨e, he⟩ := hN
  choose Y hY using blocks_of_nerveIso (hA.trans hB.symm) e he
  have hinj := rename_injective hper hY
  let Yp : Equiv.Perm (ZMod n) := Equiv.ofBijective Y (Finite.injective_iff_bijective.mp hinj)
  -- the pairs half the note clock apart
  have Yo : ∀ x, Y (x + h) = Y x + h := by
    refine map_add_half (B := B) hn Yp (fun m x y => ?_) h₁
    have := walks_rename_degree hY hinj m 0 y x
    rw [zero_add, zero_add] at this
    rw [← this]
    congr 1
    change Y y - Y x = _
    ring
  have eo : ∀ x, e (x + h) = e x + h := by
    refine map_add_half (B := B) hn e (fun m x y => ?_) h₁
    have := walks_rename_chord hY hinj m 0 (-x) (-y)
    rw [show y - x = -x - -y by ring, ← this]
    congr 1
    rw [zero_sub, zero_sub, neg_neg, neg_neg]
    ring
  -- the names of the notes in the chord `x`
  let r : ZMod n → ZMod n → ZMod n := fun x a => Y x - e (x - a)
  have rmem : ∀ x {a}, a ∈ A → r x a ∈ B := fun x _ ha => rename_mem hY x ha
  have rinj : ∀ x {a a'}, r x a = r x a' → a = a' := fun x _ _ => rename_inj x
  have ro : ∀ x, r x h = r x 0 + h := by
    intro x
    have := eo (x - h)
    rw [sub_add_cancel] at this
    change Y x - e (x - h) = Y x - e (x - 0) + h
    rw [sub_zero]
    linear_combination this
  set β := r 0 0 with hβ
  set γ := r 0 b with hγ
  set δ := r 0 c with hδ
  have hBeq : ∀ y ∈ B, y = β ∨ y = β + h ∨ y = γ ∨ y = δ := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := rename_surj hY 0 hy
    simp only [hAdef, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl (ro 0))
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
  have hob : (h : ZMod n) ≠ b := by
    intro e
    have : A = {0, b, c} := by rw [hAdef, e]; simp
    have := this ▸ card_le_three (a := (0 : ZMod n)) (b := b) (c := c)
    omega
  have hoc : (h : ZMod n) ≠ c := by
    intro e
    have : A = {0, b, c} := by
      rw [hAdef, e]; ext z; simp only [mem_insert, mem_singleton]; tauto
    have := this ▸ card_le_three (a := (0 : ZMod n)) (b := b) (c := c)
    omega
  have h0b : (0 : ZMod n) ≠ b := by
    intro e
    have : A = {b, (h : ZMod n), c} := by
      rw [hAdef, e]; ext z; simp only [mem_insert, mem_singleton]; tauto
    have := this ▸ card_le_three (a := b) (b := (h : ZMod n)) (c := c)
    omega
  have h0c : (0 : ZMod n) ≠ c := by
    intro e
    have : A = {c, (h : ZMod n), b} := by
      rw [hAdef, e]; ext z; simp only [mem_insert, mem_singleton]; tauto
    have := this ▸ card_le_three (a := c) (b := (h : ZMod n)) (c := b)
    omega
  have hγδ : γ ≠ δ := fun e => hbc (rinj 0 e)
  have nγδ : δ ≠ γ + h := by
    intro e'
    have e₁ : e (0 - b) = e (0 - c + h) := by rw [eo]; linear_combination e'
    have e₂ := e.injective e₁
    exact h₂ (by linear_combination 4 * e₂ + 2 * oo)
  have nδγ : γ ≠ δ + h := fun e' => nγδ (by linear_combination -e' - oo)
  have nβγ : γ ≠ β := fun e => h0b (rinj 0 e).symm
  have nβδ : δ ≠ β := fun e => h0c (rinj 0 e).symm
  have nβγ' : γ ≠ β + h := fun e => hob (rinj 0 (e.trans (ro 0).symm)).symm
  have nβδ' : δ ≠ β + h := fun e => hoc (rinj 0 (e.trans (ro 0).symm)).symm
  have r0 : ∀ x, r x 0 = β ∨ r x 0 = β + h := by
    intro x
    have m₁ := hBeq _ (rmem x m0)
    have m₂ := hBeq _ (rmem x mo)
    rw [ro x] at m₂
    rcases m₁ with m₁ | m₁ | m₁ | m₁
    · exact .inl m₁
    · exact .inr m₁
    · exfalso
      rw [m₁] at m₂
      rcases m₂ with m₂ | m₂ | m₂ | m₂
      · exact nβγ' (by linear_combination m₂ - oo)
      · exact nβγ (add_right_cancel m₂)
      · exact o0 (by linear_combination m₂)
      · exact nγδ m₂.symm
    · exfalso
      rw [m₁] at m₂
      rcases m₂ with m₂ | m₂ | m₂ | m₂
      · exact nβδ' (by linear_combination m₂ - oo)
      · exact nβδ (add_right_cancel m₂)
      · exact nδγ m₂.symm
      · exact o0 (by linear_combination m₂)
  have other : ∀ x {a}, a ∈ A → a ≠ 0 → a ≠ h → r x a = γ ∨ r x a = δ := by
    intro x a ha ha0 hao
    have n₁ : r x a ≠ r x 0 := fun e => ha0 (rinj x e)
    have n₂ : r x a ≠ r x 0 + h := fun e => hao (rinj x (e.trans (ro x).symm))
    rcases hBeq _ (rmem x ha) with m | m | m | m
    · exfalso
      rcases r0 x with m' | m'
      · exact n₁ (m.trans m'.symm)
      · exact n₂ (by rw [m, m']; linear_combination -oo)
    · exfalso
      rcases r0 x with m' | m'
      · exact n₂ (by rw [m, m'])
      · exact n₁ (m.trans m'.symm)
    · exact .inl m
    · exact .inr m
  have rb := fun x => other x mb h0b.symm hob.symm
  have rc := fun x => other x mc h0c.symm hoc.symm
  -- `b` and `c` keep their names from the chord `x` to the chord `x + (c - b)`
  have stepd : ∀ x, r x b = γ → r (x + (c - b)) b = γ := by
    intro x hx
    have n₁ : r (x + (c - b)) c ≠ γ := by
      intro e'
      have : Y (x + (c - b)) = Y x := by
        have e₁ : x + (c - b) - c = x - b := by ring
        have e₂ : Y (x + (c - b)) - e (x + (c - b) - c) = Y x - e (x - b) := e'.trans hx.symm
        rw [e₁] at e₂
        exact sub_left_injective e₂
      exact hbc (by linear_combination -(hinj this))
    rcases rb (x + (c - b)) with m | m
    · exact m
    · exact absurd (rinj _ (m.trans ((rc _).resolve_left n₁).symm)) hbc
  have stepd' : ∀ x, r x b = δ → r (x + (c - b)) b = δ := by
    intro x hx
    have n₁ : r (x + (c - b)) c ≠ δ := by
      intro e'
      have : Y (x + (c - b)) = Y x := by
        have e₁ : x + (c - b) - c = x - b := by ring
        have e₂ : Y (x + (c - b)) - e (x + (c - b) - c) = Y x - e (x - b) := e'.trans hx.symm
        rw [e₁] at e₂
        exact sub_left_injective e₂
      exact hbc (by linear_combination -(hinj this))
    rcases rb (x + (c - b)) with m | m
    · exact absurd (rinj _ (m.trans ((rc _).resolve_right n₁).symm)) hbc
    · exact m
  have rc' : ∀ x, r x b = γ → r x c = δ := fun x hx =>
    (rc x).resolve_left fun m => hbc (rinj x (hx.trans m.symm))
  have Yd : ∀ x, r x b = γ → Y (x + (c - b)) = Y x + (δ - γ) := by
    intro x hx
    have e₁ : Y (x + (c - b)) - e (x + (c - b) - c) = δ := rc' _ (stepd x hx)
    have e₂ : Y x - e (x - b) = γ := hx
    rw [show x + (c - b) - c = x - b by ring] at e₁
    linear_combination e₁ - e₂
  have Ydk : ∀ (k : ℕ) x, r x b = γ →
      r (x + k * (c - b)) b = γ ∧ Y (x + k * (c - b)) = Y x + k * (δ - γ) := by
    intro k x hx
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      have e₁ : x + ((k + 1 : ℕ) : ZMod n) * (c - b) = x + k * (c - b) + (c - b) := by
        push_cast; ring
      rw [e₁]
      refine ⟨stepd _ ih.1, ?_⟩
      rw [Yd _ ih.1, ih.2]; push_cast; ring
  have hδγ4 : 4 * (δ - γ) ≠ 0 := by
    intro e'
    have := (Ydk 4 0 rfl).2
    push_cast at this
    rw [e', add_zero] at this
    exact h₂ (by linear_combination hinj this)
  have e0 : ∀ x, 2 * e x = 2 * Y x - 2 * β := by
    intro x
    have : Y x - e (x - 0) = β ∨ Y x - e (x - 0) = β + h := r0 x
    rw [sub_zero] at this
    rcases this with m | m
    · linear_combination -2 * m
    · linear_combination -2 * m - oo
  -- and from the chord `x` to the chords `x + c` and `x + b`
  have stepc : ∀ x, r x b = γ → r (x + c) b = γ := by
    intro x hx
    refine (rb (x + c)).resolve_right fun m => hδγ4 ?_
    have m' : r (x + c) c = γ :=
      (rc (x + c)).resolve_right fun m' => hbc (rinj _ (m.trans m'.symm))
    have e₁ : Y (x + c) - e (x + c - b) = δ := m
    have e₂ : Y (x + c) - e (x + c - c) = γ := m'
    rw [show x + c - b = x + (c - b) by ring] at e₁
    rw [add_sub_cancel_right] at e₂
    linear_combination -2 * e₁ + 2 * e₂ - e0 (x + (c - b)) + e0 x - 2 * Yd x hx
  have stepb : ∀ x, r x b = γ → r (x + b) b = γ := by
    intro x hx
    refine (rb (x + b)).resolve_right fun m => ?_
    have := stepd' _ m
    rw [show x + b + (c - b) = x + c by ring, stepc x hx] at this
    exact hγδ this
  have Yb : ∀ x, r x b = γ → 2 * Y (x + b) = 2 * Y x + 2 * (γ - β) := by
    intro x hx
    have e₁ : Y (x + b) - e (x + b - b) = γ := stepb x hx
    rw [add_sub_cancel_right] at e₁
    linear_combination 2 * e₁ + e0 x
  have Ybk : ∀ k : ℕ, r (k * b) b = γ ∧ 2 * Y (k * b) = 2 * Y 0 + k * (2 * (γ - β)) := by
    intro k
    induction k with
    | zero => simp [← hγ]
    | succ k ih =>
      have e₁ : ((k + 1 : ℕ) : ZMod n) * b = k * b + b := by push_cast; ring
      rw [e₁]
      refine ⟨stepb _ ih.1, ?_⟩
      rw [Yb _ ih.1, ih.2]; push_cast; ring
  -- the relations
  have dbl : ∀ x, 2 * x = 0 ↔ 2 * Y x = 2 * Y 0 := by
    intro x
    constructor
    · intro hx
      rcases eq_zero_or_half hn (x := x) (by linear_combination hx) with rfl | rfl
      · rfl
      · have := Yo 0
        rw [zero_add] at this
        rw [this]; linear_combination oo
    · intro hx
      rcases eq_zero_or_half hn (x := Y x - Y 0) (by linear_combination hx) with m | m
      · rw [hinj (sub_eq_zero.mp m), mul_zero]
      · have : Y x = Y (0 + h) := by rw [Yo]; linear_combination m
        rw [hinj this]; linear_combination oo
  obtain ⟨u, v, huv, hub, hud⟩ := exists_unit_pair (a₁ := 2 * b) (a₂ := 2 * (c - b))
    (a₁' := 2 * (γ - β)) (a₂' := 2 * (δ - γ)) (fun k l => by
      have e₁ := dbl (k * b + l * (c - b))
      rw [(Ydk l _ (Ybk k).1).2] at e₁
      have e₂ := (Ybk k).2
      constructor
      · intro m; linear_combination e₁.mp (by linear_combination m) - e₂
      · intro m; linear_combination e₁.mpr (by linear_combination m + e₂))
  obtain ⟨w, z, hwz, hwd, hwu⟩ := exists_unit_lift (d := c - b) (d' := δ - γ) hn h8 huv
    (by linear_combination hud) (fun k => by
      have e₁ := (Ydk k 0 rfl).2
      rw [zero_add] at e₁
      constructor
      · intro m; rw [m] at e₁; linear_combination -e₁
      · intro m; rw [m, add_zero] at e₁; exact hinj e₁)
  have hwb : 2 * (w * b) = 2 * (γ - β) := by
    rcases hwu with rfl | rfl
    · linear_combination hub
    · linear_combination hub + b * oo
  have hwo : w * h = h := by
    refine (eq_zero_or_half hn (x := w * h) (by linear_combination w * oo)).resolve_left fun m => ?_
    exact o0 (by linear_combination z * m - (h : ZMod n) * hwz)
  have hwc : w * c = w * b + (δ - γ) := by linear_combination hwd
  have winj : Function.Injective fun x : ZMod n => w * x := by
    intro x y hxy
    have hxy' : w * x = w * y := hxy
    linear_combination z * hxy' - (x - y) * hwz
  have mB : β ∈ B ∧ β + h ∈ B ∧ γ ∈ B ∧ δ ∈ B :=
    ⟨rmem 0 m0, ro 0 ▸ rmem 0 mo, rmem 0 mb, rmem 0 mc⟩
  -- the affine map
  have fin : ∀ t : ZMod n, (∀ a ∈ A, w * a + t ∈ B) → AffineEquiv A B := by
    intro t ht
    refine ⟨w, z, t, hwz, eq_of_subset_of_card_le (image_subset_iff.mpr ht) ?_⟩
    rw [card_image_of_injective _ fun x y hxy => winj (add_right_cancel hxy), hA, hB]
  rcases eq_zero_or_half hn (x := w * b - (γ - β)) (by linear_combination hwb) with m | m
  · refine fin β fun a ha => ?_
    simp only [hAdef, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · simpa using mB.1
    · rw [hwo, add_comm]; exact mB.2.1
    · convert mB.2.2.1 using 1; linear_combination m
    · convert mB.2.2.2 using 1; linear_combination hwc + m
  · refine fin (β + h) fun a ha => ?_
    simp only [hAdef, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · simpa using mB.2.1
    · convert mB.1 using 1; linear_combination hwo + oo
    · convert mB.2.2.1 using 1; linear_combination m + oo
    · convert mB.2.2.2 using 1; linear_combination hwc + m + oo

/-- The same when half the note clock is the only interval that occurs twice in the chord. -/
theorem affineEquiv_of_nerveIso_tetrad_half {h : ℕ} (hn : n = 2 * h) (h8 : ¬ 8 ∣ n) {b c : ZMod n}
    (hA : ({0, (h : ZMod n), b, c} : Finset (ZMod n)).card = 4)
    (ho : share {0, (h : ZMod n), b, c} 0 h = 2)
    (h₁ : ∀ d : ZMod n, d ≠ 0 → d ≠ h → share {0, (h : ZMod n), b, c} 0 d ≤ 1)
    (h₂ : 4 * (c - b) ≠ 0) {B : Finset (ZMod n)} (hB : B.card = 4)
    (hN : NerveIso {0, (h : ZMod n), b, c} B) : AffineEquiv {0, (h : ZMod n), b, c} B := by
  set A : Finset (ZMod n) := {0, (h : ZMod n), b, c} with hAdef
  have full : ∀ x y : ZMod n, A.image (x - ·) = A.image (y - ·) → share A x y = 4 := by
    intro x y hxy
    rw [share, hxy, inter_self, card_image_of_injective _ sub_right_injective, hA]
  have h₁' : ∀ d : ZMod n, d ≠ 0 → share A 0 d = 2 → d = h := fun d hd he => by
    by_contra hne
    have := h₁ d hd hne
    omega
  refine affineEquiv_of_nerveIso_tetrad_half_walks hn h8 hA ?_ (fun d hd => ?_) h₂ hB hN
  · intro x y hxy
    by_contra hne
    have h4 : share A 0 (y - x) = 4 := by
      rw [← share_add A 0 (y - x) x, zero_add, sub_add_cancel]
      exact full x y hxy
    rcases eq_or_ne (y - x) h with e | e
    · rw [e] at h4; omega
    · have := h₁ _ (sub_ne_zero.mpr (Ne.symm hne)) e
      omega
  · have h1 := hd 1
    simp only [walks, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true] at h1
    refine h₁' d ?_ (h1.trans ho)
    rintro rfl
    have := full 0 0 rfl
    have h1' : share A 0 0 = share A 0 h := h1
    omega

/-- An example on 34 degrees: the chord `{0, 17, 1, 3}` is determined by the nerve of its cover. -/
theorem affineEquiv_of_nerveIso_half_thirtyFour {B : Finset (ZMod 34)} (hB : B.card = 4)
    (hN : NerveIso {0, ((17 : ℕ) : ZMod 34), 1, 3} B) :
    AffineEquiv {0, ((17 : ℕ) : ZMod 34), 1, 3} B :=
  affineEquiv_of_nerveIso_tetrad_half (by norm_num) (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hB hN

end OrbitCover
