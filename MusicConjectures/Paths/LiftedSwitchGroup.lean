module

public import MusicConjectures.Paths.LiftedOddStep
public import MusicConjectures.Paths.LiftedSwitch

/-!
# Three steps that change side

A finite commutative group with a homomorphism to `ZMod 2` that sends the three steps `s`, `r`, `t`
to 1: the graph with six neighbours is bipartite.

* `isHamiltonDecomposableInto_of_next`: two tours modulo `s`, and a map `f` that gives the next
  place along the second, with `f (f x + s) = x + s` (so it runs the other way one step `s` higher).
  If `f` adds `r` at two places `v` and `v + t`, and the first tour joins `v` to `v + t` and `v + r`
  to `v + t + r`, one square at a single height leaves three closed tours (`LiftedSwitch.lean`).
* `isHamiltonDecomposableInto_of_open`: the classes are laid out in lines of the step `r`, of even
  length, with one square switched between each line and the next and none between the last and the
  first (`FourNeighbours.lean`), and `t` leads from the last line to the first an odd number of
  places along. The tour runs through the lines in turn, up and down, and one step `s` higher it
  runs the other way. So it passes the squares between the last line and the first the same way.
* **`isHamiltonDecomposableInto_of_even_lines`**: `r`, `-r`, `t`, `-t` are different modulo `s`,
  whose multiples have even index, 6 or more. The order of `r` modulo `s` is even, and the subgroup
  of `s, t` has odd index, not larger than that of `s, r`. Then the graph of the three steps splits
  into three Hamilton cycles.
* **`isHamiltonDecomposableInto_of_odd_lines`**: so it does when the subgroups of `s, r` and of
  `s, t` have odd index.

This is a case of E. E. Westlund, Discrete Math. 331 (2014) 117–132, Theorem 3.4 p. 119, when the
index is 8 or more; the proof is ours.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph ColourSwitch

universe v

variable {A : Type v} [AddCommGroup A] {s r t : A} {m d : ℕ} {c c' : ℤ} {p q : ℤ → A}

section next

variable {f : A → A}

/-- Two steps `s` higher, the next place is the same. -/
theorem next_even (fs : ∀ x, f (f x + s) = x + s) (x : A) (y : ℤ) (hy : y % 2 = 0) :
    f (x + y • s) = f x + y • s := by
  have two : ∀ x, f (x + s + s) = f x + s + s := fun x => by
    have := fs (f x + s)
    rwa [fs x] at this
  have nat : ∀ (n : ℕ) x, f (x + (2 * n : ℤ) • s) = f x + (2 * n : ℤ) • s := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      have e : ∀ z : A, z + (2 * ((n + 1 : ℕ) : ℤ)) • s = z + s + s + (2 * n : ℤ) • s := fun z => by
        push_cast; module
      rw [e, e, ih, two]
  obtain ⟨k, rfl⟩ : ∃ k, y = 2 * k := ⟨y / 2, by omega⟩
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact nat n x
  · have := nat n (x + (2 * -(n : ℤ)) • s)
    rw [add_assoc, ← add_smul, show 2 * -(n : ℤ) + 2 * n = 0 by ring, zero_smul, add_zero] at this
    rw [this, add_assoc, ← add_smul, show 2 * (n : ℤ) + 2 * -n = 0 by ring, zero_smul, add_zero]

/-- The tour is read so that `f` goes forward, with a chosen place at `n₀`. -/
theorem exists_reading (T : Tour s m d q c) (hd : 3 ≤ d) (hc : c % 2 = 0)
    (fa : ∀ x, (graph s q).Adj x (f x)) (ff : ∀ x, f (f x) ≠ x) (fs : ∀ x, f (f x + s) = x + s)
    (v : A) (n₀ : ℤ) : ∃ (q₁ : ℤ → A) (c₁ : ℤ), Tour s m d q₁ c₁ ∧ graph s q₁ = graph s q ∧
      c₁ % 2 = 0 ∧ q₁ n₀ = v ∧ ∀ k, f (q₁ k) = q₁ (k + 1) := by
  obtain ⟨i, y, hv⟩ := T.surj v
  -- first the height of `v`
  obtain ⟨T₀, G₀⟩ := T.read (Or.inl rfl) 0 y
  set q₀ : ℤ → A := fun n => q (1 * n + 0) + y • s with hq₀
  have v0 : q₀ i = v := by rw [hv]; simp [q₀, pt]
  have c0 : (1 * c) % 2 = 0 := by omega
  have p0 : ∀ k, pt s q₀ k 0 = q₀ k := fun k => by simp [pt]
  have near : ∀ k, f (q₀ k) = q₀ (k + 1) ∨ f (q₀ k) = q₀ (k - 1) := fun k => by
    have := fa (q₀ k)
    rw [← G₀, ← p0 k, graph_adj T₀ hd, p0, p0, p0] at this
    exact this
  have far : ∀ k, q₀ (k + 1) ≠ q₀ (k - 1) := fun k h => by
    have := T₀.pt_ne hd (k - 1) 0 0 (k := 2) (by omega) (by omega) (by omega)
    rw [p0, p0, show k - 1 + 2 = k + 1 by ring] at this
    exact this h
  have on : ∀ k (n : ℕ), f (q₀ k) = q₀ (k + 1) → f (q₀ (k + n)) = q₀ (k + n + 1) := by
    intro k n h
    induction n with
    | zero => simpa using h
    | succ n ih =>
      push_cast
      rw [← add_assoc]
      refine (near _).resolve_right fun h' => ff (q₀ (k + n)) ?_
      rw [ih, h', add_sub_cancel_right]
  have turn : ∀ k (n : ℤ), f (q₀ (k + n * d)) = f (q₀ k) + (n * (1 * c)) • s := fun k n => by
    rw [T₀.shift_int, next_even fs _ _ (by rw [Int.mul_emod, c0]; simp)]
  have all : (∀ k, f (q₀ k) = q₀ (k + 1)) ∨ ∀ k, f (q₀ k) = q₀ (k - 1) := by
    by_cases h : ∃ k, f (q₀ k) = q₀ (k + 1)
    · obtain ⟨k, h⟩ := h
      refine Or.inl fun k' => (near k').resolve_right fun h' => ?_
      obtain ⟨n, hn⟩ : ∃ n : ℕ, k' + ((k - k').toNat : ℤ) * d = k + n :=
        ⟨(k' + ((k - k').toNat : ℤ) * d - k).toNat, by
          have : ((k - k').toNat : ℤ) * 1 ≤ (k - k').toNat * d :=
            mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega⟩
      have h1 := on k n h
      rw [← hn, turn, h', ← T₀.shift_int, show k' - 1 + ((k - k').toNat : ℤ) * d =
        k' + ((k - k').toNat : ℤ) * d - 1 by ring] at h1
      exact far _ h1.symm
    · exact Or.inr fun k => (near k).resolve_left fun h' => h ⟨k, h'⟩
  rcases all with all | all
  · obtain ⟨T₁, G₁⟩ := T₀.read (Or.inl rfl) (i - n₀) 0
    refine ⟨_, _, T₁, G₁.trans G₀, by omega, ?_, fun k => ?_⟩
    · simp only [zero_smul, add_zero, one_mul, add_sub_cancel]; exact v0
    · simp only [zero_smul, add_zero, one_mul]
      rw [all]; congr 1; ring
  · obtain ⟨T₁, G₁⟩ := T₀.read (Or.inr rfl) (i + n₀) 0
    refine ⟨_, _, T₁, G₁.trans G₀, by omega, ?_, fun k => ?_⟩
    · simp only [zero_smul, add_zero]
      rw [show -1 * n₀ + (i + n₀) = i by ring]; exact v0
    · simp only [zero_smul, add_zero]
      rw [all]; congr 1; ring

/-- Going `y` steps `s` up changes side `y` times. -/
theorem side_add {F : A → ZMod 2} (Fs : ∀ x, F (x + s) = F x + 1) (x : A) (y : ℤ) :
    F (x + y • s) = F x + y := by
  have nat : ∀ (n : ℕ) x, F (x + (n : ℤ) • s) = F x + n := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih => intro x; push_cast; rw [add_smul, one_smul, ← add_assoc, Fs, ih, add_assoc]
  obtain ⟨n, rfl | rfl⟩ := y.eq_nat_or_neg
  · simpa using nat n x
  · have := nat n (x + (-(n : ℤ)) • s)
    rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero] at this
    rw [this]; push_cast; ring

/-- The side of a place of a tour whose steps all change side. -/
theorem side_pt (T : Tour s m d p c) (hd : 3 ≤ d) {F : A → ZMod 2} (Fs : ∀ x, F (x + s) = F x + 1)
    (step : ∀ x y, (graph s p).Adj x y → F y = F x + 1) (i y : ℤ) :
    F (pt s p i y) = F (p 0) + i + y := by
  have next : ∀ i, F (p (i + 1)) = F (p i) + 1 := fun i => by
    have := step _ _ ((graph_adj T hd (i := i) (y := 0)).2 (Or.inl rfl))
    simpa [pt] using this
  have nat : ∀ (n : ℕ) i, F (p (i + n)) = F (p i) + n := by
    intro n i
    induction n with
    | zero => simp
    | succ n ih => push_cast; rw [← add_assoc, next, ih, add_assoc]
  have h : F (p i) = F (p 0) + i := by
    obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
    · simpa using nat n 0
    · have := nat n (-(n : ℤ))
      rw [neg_add_cancel] at this
      rw [this]; push_cast; ring
  rw [pt, side_add Fs, h]

/-- **One square at a single height, found from the next place along the second tour.** -/
theorem isHamiltonDecomposableInto_of_next [Finite A] (T : Tour s m d p c) (T' : Tour s m d q c')
    (hd : d % 2 = 0) (hd6 : 6 ≤ d) (hm : m % 2 = 0) (h4 : 4 ≤ m)
    (D : Disjoint (graph s p) (graph s q)) (hG : graph s p ⊔ graph s q = circulantGraph {r, t})
    (hr : r + r ∉ AddSubgroup.zmultiples s) (ht : t + t ∉ AddSubgroup.zmultiples s)
    (h1 : r - t ∉ AddSubgroup.zmultiples s) (h2 : r + t ∉ AddSubgroup.zmultiples s)
    (ec : c % 2 = 0) (ec' : c' % 2 = 0) {F : A → ZMod 2} (Fs : ∀ x, F (x + s) = F x + 1)
    (Fp : ∀ x y, (graph s p).Adj x y → F y = F x + 1)
    (fa : ∀ x, (graph s q).Adj x (f x)) (ff : ∀ x, f (f x) ≠ x) (fs : ∀ x, f (f x + s) = x + s)
    {v : A} (f₁ : f v = v + r) (f₂ : f (v + t) = v + t + r) (b₁ : (graph s p).Adj v (v + t))
    (b₂ : (graph s p).Adj (v + r) (v + t + r)) (Fv : F (f (v + r)) = F (v + r) + 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have hA := apart_of_steps D hG hr ht h1 h2
  -- the second tour goes from `v` to `v + r` at the end
  obtain ⟨q₁, c₁, T₂, G₂, ec₁, q2, fw⟩ := exists_reading T' (by omega) ec' fa ff fs v
    ((d - 2 : ℕ) : ℤ)
  have q1 : q₁ ((d - 1 : ℕ) : ℤ) = v + r := by
    rw [← f₁, ← q2, fw]; congr 1; omega
  have fwd : ∀ k y : ℤ, y % 2 = 0 → f (pt s q₁ k y) = pt s q₁ (k + 1) y := fun k y hy => by
    rw [pt, next_even fs _ _ hy, fw]; rfl
  have bwd : ∀ k y : ℤ, y % 2 = 1 → f (pt s q₁ k y) = pt s q₁ (k - 1) y := fun k y hy => by
    have h3 := fs (q₁ (k - 1))
    rw [fw, sub_add_cancel] at h3
    have h4 := next_even fs (q₁ k + s) (y - 1) (by omega)
    rw [h3] at h4
    rw [show pt s q₁ k y = q₁ k + s + (y - 1) • s by simp only [pt]; module, h4]
    simp only [pt]; module
  -- the first tour goes from `v + r` to `v + t + r`
  obtain ⟨p₁, c₀, T₁, G₁, ec₀, p0, p1⟩ : ∃ (p₁ : ℤ → A) (c₀ : ℤ), Tour s m d p₁ c₀ ∧
      graph s p₁ = graph s p ∧ c₀ % 2 = 0 ∧ p₁ 0 = v + r ∧ p₁ 1 = v + t + r := by
    obtain ⟨i, y, hv⟩ := T.surj (v + r)
    have b := b₂
    rw [hv, graph_adj T (by omega)] at b
    rcases b with b | b
    · obtain ⟨T₁, G₁⟩ := T.read (Or.inl rfl) i y
      refine ⟨_, _, T₁, G₁, by omega, ?_, ?_⟩
      · rw [hv]; simp [pt]
      · rw [b, pt]; congr 2; ring
    · obtain ⟨T₁, G₁⟩ := T.read (Or.inr rfl) i y
      refine ⟨_, _, T₁, G₁, by omega, ?_, ?_⟩
      · rw [hv]; simp [pt]
      · rw [b, pt]; congr 2; ring
  have low : ∀ i : ℤ, (i % d).toNat < d := fun i => by
    have := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega); omega
  have mul2 : ∀ {a c : ℤ}, c % 2 = 0 → (a * c) % 2 = 0 := fun h => by rw [Int.mul_emod, h]; simp
  -- classes that differ
  have z0 := zero_mem (AddSubgroup.zmultiples s)
  have r0 : r ∉ AddSubgroup.zmultiples s := fun h => hr (add_mem h h)
  have t0 : t ∉ AddSubgroup.zmultiples s := fun h => ht (add_mem h h)
  have apart : ∀ {P : ℤ → A} {g y y' : ℤ} {x x' : A}, x = pt s P g y → x' = pt s P g y' →
      x - x' ∈ AddSubgroup.zmultiples s := fun {P g y y' x x'} h h' => by
    rw [h, h']; exact ⟨y - y', by simp only [pt]; module⟩
  -- the other edge of the second tour
  obtain ⟨k, η, kd, hq⟩ : ∃ (k : ℕ) (η : ℤ), k + 2 < d ∧
      (η % 2 = 0 ∧ v + t + r = pt s q₁ (k + 1 : ℕ) η ∧ v + t = pt s q₁ k η ∨
        η % 2 = 1 ∧ v + t + r = pt s q₁ k η ∧ v + t = pt s q₁ (k + 1 : ℕ) η) := by
    obtain ⟨i, y, hw⟩ := T₂.surj (v + t)
    rw [T₂.pt_mod (by omega)] at hw
    have hi := low i
    generalize (i % d).toNat = κ at *
    generalize y + i / d * c₁ = η at *
    have k1 : κ ≠ d - 1 := by
      rintro rfl
      have := apart hw (show v + r = pt s q₁ ((d - 1 : ℕ) : ℤ) 0 by simp [pt, q1])
      exact h1 (by have := neg_mem this; convert this using 1; abel)
    have k2 : κ ≠ d - 2 := by
      rintro rfl
      have := apart hw (show v = pt s q₁ ((d - 2 : ℕ) : ℤ) 0 by simp [pt, q2])
      exact t0 (by convert this using 1; abel)
    rcases Int.emod_two_eq_zero_or_one η with h | h
    · refine ⟨κ, η, by omega, Or.inl ⟨h, ?_, hw⟩⟩
      rw [← f₂, hw, fwd _ _ h]; push_cast; rfl
    · have h3 : v + t + r = pt s q₁ ((κ : ℤ) - 1) η := by rw [← f₂, hw, bwd _ _ h]
      have k0 : κ ≠ 0 := by
        rintro rfl
        have h5 := T₂.pt_shift (-1) ((d - 1 : ℕ) : ℤ) η
        rw [show ((d - 1 : ℕ) : ℤ) + -1 * d = ((0 : ℕ) : ℤ) - 1 by omega] at h5
        rw [h5] at h3
        have := apart h3 (show v + r = pt s q₁ ((d - 1 : ℕ) : ℤ) 0 by simp [pt, q1])
        exact t0 (by convert this using 1; abel)
      refine ⟨κ - 1, η, by omega, Or.inr ⟨h, ?_, ?_⟩⟩
      · rw [h3]; congr 1; omega
      · rw [hw]; congr 1; omega
  -- the other edge of the first
  obtain ⟨j, ζ, j2, jd, hp⟩ : ∃ (j : ℕ) (ζ : ℤ), 2 ≤ j ∧ j + 1 < d ∧
      (v = pt s p₁ j ζ ∧ v + t = pt s p₁ (j + 1 : ℕ) ζ ∨
        v = pt s p₁ (j + 1 : ℕ) ζ ∧ v + t = pt s p₁ j ζ) := by
    have wrap : ∀ {κ : ℕ} {ζ : ℤ}, κ = d - 1 → pt s p₁ ((κ : ℤ) + 1) ζ = pt s p₁ 0 (ζ + c₀) := by
      rintro κ ζ rfl
      have := T₁.pt_shift 1 0 ζ
      rw [one_mul, one_mul] at this
      rw [← this]; congr 1; omega
    have at0 : v + r = pt s p₁ ((0 : ℕ) : ℤ) 0 := by simp [pt, p0]
    have at1 : v + t + r = pt s p₁ ((1 : ℕ) : ℤ) 0 := by simp [pt, p1]
    have main : ∀ {x x' : A} {i y : ℤ}, x = pt s p₁ i y → x' = pt s p₁ (i + 1) y →
        x - (v + r) ∉ AddSubgroup.zmultiples s → x - (v + t + r) ∉ AddSubgroup.zmultiples s →
        x' - (v + r) ∉ AddSubgroup.zmultiples s → ∃ (j : ℕ) (ζ : ℤ), 2 ≤ j ∧ j + 1 < d ∧
          x = pt s p₁ j ζ ∧ x' = pt s p₁ (j + 1 : ℕ) ζ := by
      intro x x' i y e e' n0 n1 n2
      have m0 := T₁.pt_mod (by omega) i y
      have m1 := T₁.pt_move m0 1
      rw [← e] at m0
      rw [← e'] at m1
      have hi := low i
      generalize (i % d).toNat = κ at *
      generalize y + i / d * c₀ = ζ at *
      have k0 : κ ≠ 0 := by rintro rfl; exact n0 (apart m0 at0)
      have k1 : κ ≠ 1 := by rintro rfl; exact n1 (apart m0 at1)
      have k2 : κ ≠ d - 1 := by
        intro h
        rw [wrap h] at m1
        exact n2 (apart m1 (by simpa using at0))
      exact ⟨κ, ζ, by omega, by omega, m0, by push_cast; exact m1⟩
    obtain ⟨i, y, hv⟩ := T₁.surj v
    have b := b₁
    rw [← G₁, hv, graph_adj T₁ (by omega), ← hv] at b
    have g1 : v - (v + r) ∉ AddSubgroup.zmultiples s := fun h => r0 (by
      have := neg_mem h; convert this using 1; abel)
    have g2 : v + t - (v + r) ∉ AddSubgroup.zmultiples s := fun h => h1 (by
      have := neg_mem h; convert this using 1; abel)
    rcases b with b | b
    · obtain ⟨j, ζ, j2, jd, e, e'⟩ := main hv b g1 (fun h => h2 (by
        have := neg_mem h; convert this using 1; abel)) g2
      exact ⟨j, ζ, j2, jd, Or.inl ⟨e, e'⟩⟩
    · obtain ⟨j, ζ, j2, jd, e, e'⟩ := main b (by rw [sub_add_cancel]; exact hv) g2 (fun h => r0 (by
        have := neg_mem h; convert this using 1; abel)) g1
      exact ⟨j, ζ, j2, jd, Or.inr ⟨e', e⟩⟩
  -- the next edge of the second tour
  obtain ⟨X, b, X2, Xd, hX, oX⟩ : ∃ (X : ℕ) (b : ℤ), 2 ≤ X ∧ X + 1 < d ∧ q₁ 0 = pt s p₁ X b ∧
      (X + b) % 2 = 1 := by
    obtain ⟨i, y, hw⟩ := T₁.surj (q₁ 0)
    rw [T₁.pt_mod (by omega)] at hw
    have hi := low i
    generalize (i % d).toNat = X at *
    generalize y + i / d * c₀ = b at *
    have g : (graph s q₁).Adj (v + r) (pt s p₁ X (b + c₁)) := by
      have e : v + r = pt s q₁ ((d - 1 : ℕ) : ℤ) 0 := by simp [pt, q1]
      rw [e, graph_adj T₂ (by omega)]
      left
      have := T₂.pt_shift 1 0 0
      rw [show ((d - 1 : ℕ) : ℤ) + 1 = 0 + 1 * d by omega, this]
      simp only [pt, hw]; module
    have D' := apart_of_steps (r := r) (t := t) (s := s) (p := p₁) (q := q₁) (by rwa [G₁, G₂])
      (by rwa [G₁, G₂]) hr ht h1 h2
    have e0 : v + r = pt s p₁ 0 0 := by simp [pt, p0]
    have near : ∀ {x : A} {y : ℤ}, (graph s p₁).Adj (v + r) x → pt s p₁ X (b + c₁) = x + y • s →
        False := fun h h' => D' _ _ h _ (h' ▸ g)
    refine ⟨X, b, ?_, ?_, hw, ?_⟩
    · rcases Nat.lt_or_ge X 2 with h | h
      · exfalso
        obtain rfl | rfl : X = 0 ∨ X = 1 := by omega
        · have := g.ne
          have h3 := T₂.inj (i := 0) (y := 0) (i' := ((d - 1 : ℕ) : ℤ)) (y' := b) (by
            simp only [pt, q1, hw, zero_smul, add_zero, Nat.cast_zero, p0])
          have := small h3 (by omega) (by omega)
          omega
        · refine near (x := pt s p₁ 1 0) (y := b + c₁) ?_ (by simp only [pt, Nat.cast_one]; module)
          rw [e0, graph_adj T₁ (by omega)]
          exact Or.inl (by rw [zero_add])
      · exact h
    · by_contra h
      obtain rfl : X = d - 1 := by omega
      refine near (x := pt s p₁ (0 - 1) 0) (y := b + c₁ + c₀) ?_ ?_
      · rw [e0, graph_adj T₁ (by omega)]
        exact Or.inr rfl
      · have := T₁.pt_shift (-1) ((d - 1 : ℕ) : ℤ) 0
        rw [show (0 : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) + -1 * d by omega, this]
        simp only [pt]; module
    · have a1 := side_pt T₁ (by omega) Fs (G₁ ▸ Fp) X b
      rw [← hw, p0] at a1
      have a2 : F (q₁ 0) = F (v + r) + 1 := by
        rw [← Fv, ← q1, fw, show ((d - 1 : ℕ) : ℤ) + 1 = 0 + 1 * d by omega, T₂.shift_int,
          side_add Fs, one_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd c₁ 2).2 (by omega), add_zero]
      rw [a2] at a1
      have e : ((X + b - 1 : ℤ) : ZMod 2) = 0 := by
        push_cast at a1 ⊢; linear_combination -a1
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 e
      omega
  rw [circulantGraph_split]
  refine isHamiltonDecomposableInto_of_switch T₁ T₂ hd hd6 hm h4 ec₀ ec₁ (by rwa [G₁, G₂])
    (by rw [G₁, G₂, hG]) (X := X) (b := b) (j := j)
    (ζ := ζ) (k := k) (η := η) (x := v + t) X2 Xd (fun y => ?_) (fun y => ?_) oX j2 jd kd ?_ ?_
  · simp only [pt, q1, Nat.cast_zero, p0]
  · simp only [pt, Nat.cast_zero, hX]; module
  · rwa [show pt s q₁ ((d - 2 : ℕ) : ℤ) 0 = v by simp [pt, q2]]
  · rwa [show pt s p₁ ((1 : ℕ) : ℤ) 0 = v + t + r by simp [pt, p1]]

end next

/-! ### The next place, line by line -/

section lines

open Classical in
/-- The next place: `M` marks the corners of the switched squares, and `F` says which way the line
is run. The tour goes along `r` where `F` is 0 and against it where it is 1; at a switched square it
changes line instead. -/
noncomputable def nextPlace (r t : A) (M : A → Prop) (F : A → ZMod 2) (u : A) : A :=
  if F u = 0 then if M u then u + t else if M (u - t) then u - t else u + r
  else if M (u - r) then u + t else if M (u - r - t) then u - t else u - r

variable {M : A → Prop} {F : A → ZMod 2} (Ms : ∀ x, M (x + s) ↔ M x) (Mr : ∀ x, M x → ¬ M (x + r))
  (Mt : ∀ x, M x → ¬ M (x + t)) (Fs : ∀ x, F (x + s) = F x + 1)
  (Fr : ∀ x, ¬ M x → ¬ M (x - t) → F (x + r) = F x)
  (Ft : ∀ x, M x → F (x + t) = F x + 1) (Fu : ∀ x, M x → F (x + r + t) = F (x + r) + 1)

include Ms Mt Fs Fr Ft Fu in
/-- One step `s` higher, the tour runs the other way. -/
theorem nextPlace_add (u : A) :
    nextPlace r t M F (nextPlace r t M F u + s) = u + s := by
  have two : ∀ {a : ZMod 2}, a ≠ 0 → a = 1 := by decide
  have o1 : (1 : ZMod 2) + 1 = 0 := by decide
  have o0 : (1 : ZMod 2) ≠ 0 := by decide
  have Mt' : ∀ x, M (x - t) → ¬ M x := fun x h h' => Mt _ h (by rwa [sub_add_cancel])
  have Ft' : ∀ x, M (x - t) → F (x - t) = F x + 1 := fun x h => by
    have := Ft _ h
    rw [sub_add_cancel] at this
    rw [this, add_assoc, o1, add_zero]
  by_cases h0 : F u = 0
  · by_cases a : M u
    · have e : nextPlace r t M F u = u + t := by simp only [nextPlace, h0, a, ite_true]
      have f1 : F (u + t + s) = 0 := by rw [Fs, Ft _ a, h0, zero_add, o1]
      have m1 : ¬ M (u + t + s) := fun h => Mt _ a ((Ms _).1 h)
      have m2 : M (u + t + s - t) := by
        rw [show u + t + s - t = u + s by abel]; exact (Ms _).2 a
      rw [e, nextPlace, ite_eq_left f1, ite_eq_right m1, ite_eq_left m2]; abel
    · by_cases b : M (u - t)
      · have e : nextPlace r t M F u = u - t := by
          simp only [nextPlace, h0, a, b, ite_true, ite_false]
        have f1 : F (u - t + s) = 0 := by rw [Fs, Ft' _ b, h0, zero_add, o1]
        have m1 : M (u - t + s) := (Ms _).2 b
        rw [e, nextPlace, ite_eq_left f1, ite_eq_left m1]; abel
      · have e : nextPlace r t M F u = u + r := by
          simp only [nextPlace, h0, a, b, ite_true, ite_false]
        have f1 : F (u + r + s) ≠ 0 := by rw [Fs, Fr _ a b, h0, zero_add]; exact o0
        have m1 : ¬ M (u + r + s - r) := by
          rw [show u + r + s - r = u + s by abel]; exact fun h => a ((Ms _).1 h)
        have m2 : ¬ M (u + r + s - r - t) := by
          rw [show u + r + s - r - t = u - t + s by abel]; exact fun h => b ((Ms _).1 h)
        rw [e, nextPlace, ite_eq_right f1, ite_eq_right m1, ite_eq_right m2]; abel
  · have h1 := two h0
    by_cases a : M (u - r)
    · have e : nextPlace r t M F u = u + t := by simp only [nextPlace, h0, a, ite_true, ite_false]
      have f0 : F (u + t) = 0 := by
        have := Fu _ a
        rwa [sub_add_cancel, h1, o1] at this
      have f1 : F (u + t + s) ≠ 0 := by rw [Fs, f0, zero_add]; exact o0
      have m1 : ¬ M (u + t + s - r) := by
        rw [show u + t + s - r = u - r + t + s by abel]; exact fun h => Mt _ a ((Ms _).1 h)
      have m2 : M (u + t + s - r - t) := by
        rw [show u + t + s - r - t = u - r + s by abel]; exact (Ms _).2 a
      rw [e, nextPlace, ite_eq_right f1, ite_eq_right m1, ite_eq_left m2]; abel
    · by_cases b : M (u - r - t)
      · have e : nextPlace r t M F u = u - t := by
          simp only [nextPlace, h0, a, b, ite_true, ite_false]
        have f0 : F (u - t) = 0 := by
          have := Fu _ b
          rw [show u - r - t + r + t = u by abel, show u - r - t + r = u - t by abel, h1] at this
          exact (add_eq_right.1 this.symm)
        have f1 : F (u - t + s) ≠ 0 := by rw [Fs, f0, zero_add]; exact o0
        have m1 : M (u - t + s - r) := by
          rw [show u - t + s - r = u - r - t + s by abel]; exact (Ms _).2 b
        rw [e, nextPlace, ite_eq_right f1, ite_eq_left m1]; abel
      · have e : nextPlace r t M F u = u - r := by simp only [nextPlace, h0, a, b, ite_false]
        have f1 : F (u - r + s) = 0 := by
          have := Fr _ a b
          rw [sub_add_cancel] at this
          rw [Fs, ← this, h1, o1]
        have m1 : ¬ M (u - r + s) := fun h => a ((Ms _).1 h)
        have m2 : ¬ M (u - r + s - t) := by
          rw [show u - r + s - t = u - r - t + s by abel]; exact fun h => b ((Ms _).1 h)
        rw [e, nextPlace, ite_eq_left f1, ite_eq_right m1, ite_eq_right m2]; abel

include Mr Fr Ft Fu in
/-- The tour does not turn back. -/
theorem nextPlace_ne (r2 : r + r ≠ 0) (t2 : t + t ≠ 0) (h1 : r ≠ t) (h2 : r + t ≠ 0) (u : A) :
    nextPlace r t M F (nextPlace r t M F u) ≠ u := by
  have o0 : (1 : ZMod 2) ≠ 0 := by decide
  have o1 : (1 : ZMod 2) + 1 = 0 := by decide
  have two : ∀ {a : ZMod 2}, a ≠ 0 → a = 1 := by decide
  -- what each step says about the place it leaves and the place it reaches
  have key : ∀ x, (nextPlace r t M F x = x + r ∧ F x = 0 ∧ F (x + r) = 0) ∨
      (nextPlace r t M F x = x - r ∧ F x = 1 ∧ F (x - r) = 1) ∨
      (nextPlace r t M F x = x + t ∧ (F x = 0 ∧ M x ∨ F x = 1 ∧ M (x - r))) ∨
      (nextPlace r t M F x = x - t ∧ (F x = 0 ∧ M (x - t) ∨ F x = 1 ∧ M (x - r - t))) := by
    intro x
    unfold nextPlace
    split_ifs with a b c b c
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨a, b⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl ⟨a, c⟩⟩))
    · exact Or.inl ⟨rfl, a, by rw [Fr _ b c, a]⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr ⟨two a, b⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr ⟨two a, c⟩⟩))
    · have := Fr _ b c
      rw [sub_add_cancel] at this
      exact Or.inr (Or.inl ⟨rfl, two a, by rw [← this, two a]⟩)
  intro h
  generalize hv : nextPlace r t M F u = v at h
  have ku := key u
  have kv := key v
  rw [hv] at ku
  rw [h] at kv
  have z : ∀ {x y : A}, x = x + y → y = 0 := fun h => by simpa using h
  -- up a switched square, then down again
  have back : ∀ {x : A}, (F x = 0 ∧ M x ∨ F x = 1 ∧ M (x - r)) →
      ¬ (F (x + t) = 0 ∧ M (x + t - t) ∨ F (x + t) = 1 ∧ M (x + t - r - t)) := by
    intro x h
    have e1 : x + t - t = x := by abel
    have e2 : x + t - r - t = x - r := by abel
    rw [e1, e2]
    rintro (⟨f, g⟩ | ⟨f, g⟩) <;> rcases h with ⟨f', g'⟩ | ⟨f', g'⟩
    · rw [Ft _ g', f', zero_add] at f; exact o0 f
    · exact Mr _ g' (by rwa [sub_add_cancel])
    · exact Mr _ g (by rwa [sub_add_cancel])
    · have := Fu _ g'
      rw [sub_add_cancel, f, f', o1] at this; exact o0 this
  rcases ku with ⟨a, a'⟩ | ⟨a, a'⟩ | ⟨a, a'⟩ | ⟨a, a'⟩ <;>
    rcases kv with ⟨b, b'⟩ | ⟨b, b'⟩ | ⟨b, b'⟩ | ⟨b, b'⟩ <;> rw [a] at b b'
  · exact r2 (z (b.trans (by abel)))
  · exact o0 (b'.1.symm.trans a'.2)
  · exact h2 (z (b.trans (by abel)))
  · exact h1 (sub_eq_zero.1 (z (b.trans (by abel))))
  · exact o0 (a'.2.symm.trans b'.1)
  · exact r2 (neg_eq_zero.1 (z (b.trans (by abel))))
  · exact h1 (sub_eq_zero.1 (neg_eq_zero.1 (z (b.trans (by abel)))))
  · exact h2 (neg_eq_zero.1 (z (b.trans (by abel))))
  · exact h2 (z (b.trans (by abel)))
  · exact h1 (sub_eq_zero.1 (neg_eq_zero.1 (z (b.trans (by abel)))))
  · exact t2 (z (b.trans (by abel)))
  · exact back a' b'
  · exact h1 (sub_eq_zero.1 (z (b.trans (by abel))))
  · exact h2 (neg_eq_zero.1 (z (b.trans (by abel))))
  · refine back b' ?_
    rwa [sub_add_cancel]
  · exact t2 (neg_eq_zero.1 (z (b.trans (by abel))))

end lines

/-! ### What the statements for a group give -/

/-- A step that changes side has even order; if it is not its own opposite, the order is 4 or
more. -/
theorem order_of_side [Finite A] (φ : A →+ ZMod 2) (φs : φ s = 1) (s2 : s + s ≠ 0) :
    addOrderOf s % 2 = 0 ∧ 4 ≤ addOrderOf s := by
  have hm : addOrderOf s % 2 = 0 := by
    have h := congrArg φ (addOrderOf_nsmul_eq_zero s)
    rw [map_nsmul, φs, map_zero, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h
    exact Nat.mod_eq_zero_of_dvd h
  have p := addOrderOf_pos s
  have : addOrderOf s ≠ 2 := fun h => s2 (by
    have := addOrderOf_nsmul_eq_zero s; rwa [h, two_nsmul] at this)
  omega

/-- The steps modulo `s`. -/
theorem steps_of_closure (gen : AddSubgroup.closure {s, r, t} = ⊤)
    (hr : r + r ∉ AddSubgroup.zmultiples s) (ht : t + t ∉ AddSubgroup.zmultiples s)
    (h1 : r - t ∉ AddSubgroup.zmultiples s) (h2 : r + t ∉ AddSubgroup.zmultiples s) :
    Steps (cls s r) (cls s t) ∧ AddSubgroup.closure {cls s r, cls s t} = ⊤ := by
  have c0 : ∀ {x : A}, cls s x = 0 → x ∈ AddSubgroup.zmultiples s := fun {x} =>
    (QuotientAddGroup.eq_zero_iff x).1
  refine ⟨⟨fun h => hr (c0 h), fun h => ht (c0 h), fun h => h1 (c0 (sub_eq_zero.2 h)),
    fun h => h2 (c0 h)⟩, ?_⟩
  have s0 : (QuotientAddGroup.mk' (AddSubgroup.zmultiples s)) s = 0 :=
    (QuotientAddGroup.eq_zero_iff s).2 (AddSubgroup.mem_zmultiples s)
  have h3 := congrArg (AddSubgroup.map (QuotientAddGroup.mk' (AddSubgroup.zmultiples s))) gen
  rw [AddMonoidHom.map_closure, AddSubgroup.map_top_of_surjective _
    (QuotientAddGroup.mk'_surjective _), Set.image_insert_eq, Set.image_pair, s0,
    AddSubgroup.closure_insert_zero] at h3
  exact h3

/-- The number of lines of the step `u`, modulo `s`. -/
theorem index_zmultiples_cls (u : A) : (AddSubgroup.zmultiples (cls s u)).index =
    (AddSubgroup.closure {s, u}).index := by
  have s0 : (QuotientAddGroup.mk' (AddSubgroup.zmultiples s)) s = 0 :=
    (QuotientAddGroup.eq_zero_iff s).2 (AddSubgroup.mem_zmultiples s)
  have h3 : AddSubgroup.map (QuotientAddGroup.mk' (AddSubgroup.zmultiples s))
      (AddSubgroup.closure {s, u}) = AddSubgroup.zmultiples (cls s u) := by
    rw [AddMonoidHom.map_closure, Set.image_pair, s0, AddSubgroup.closure_insert_zero]
    exact (AddSubgroup.zmultiples_eq_closure _).symm
  rw [← h3]
  refine AddSubgroup.index_map_eq _ (QuotientAddGroup.mk'_surjective _) ?_
  rw [QuotientAddGroup.ker_mk', AddSubgroup.zmultiples_le]
  exact AddSubgroup.subset_closure (by simp)

/-- The step `-t` gives the same graph as `t`. -/
theorem circulantGraph_neg_right : circulantGraph {s, r, t} = circulantGraph {s, r, -t} := by
  ext x y
  simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  have : ∀ x y : A, x - y = -t ↔ y - x = t := fun x y => by rw [← neg_sub, neg_inj]
  rw [this, this]; tauto

/-- **The squares between the last line and the first not switched.** `F` says which way the tour of
the colour of `r` runs, and one of those squares has the same value of `F` on both sides. -/
theorem isHamiltonDecomposableInto_of_run [Finite A]
    (hm : addOrderOf s % 2 = 0) (h4 : 4 ≤ addOrderOf s)
    (hd : (AddSubgroup.zmultiples s).index % 2 = 0) (hd6 : 6 ≤ (AddSubgroup.zmultiples s).index)
    (hr : r + r ∉ AddSubgroup.zmultiples s) (ht : t + t ∉ AddSubgroup.zmultiples s)
    (h1 : r - t ∉ AddSubgroup.zmultiples s) (h2 : r + t ∉ AddSubgroup.zmultiples s)
    (φ : A →+ ZMod 2) (φs : φ s = 1) (φr : φ r = 1) (φt : φ t = 1) {L c : ℤ} {H : ℕ} {w : ℕ → ℤ}
    (G : Grid (cls s r) (cls s t) L H c) (good : Grid.GoodAt (cls s r) (cls s t) H w)
    {F : A → ZMod 2}
    (Fs : ∀ x, F (x + s) = F x + 1)
    (Fr : ∀ x, cls s x ∉ Grid.corners (cls s r) (cls s t) H w →
      cls s (x - t) ∉ Grid.corners (cls s r) (cls s t) H w → F (x + r) = F x)
    (Ft : ∀ x, cls s x ∈ Grid.corners (cls s r) (cls s t) H w → F (x + t) = F x + 1)
    (Fu : ∀ x, cls s x ∈ Grid.corners (cls s r) (cls s t) H w → F (x + r + t) = F (x + r) + 1)
    {j : ℤ} (j1 : ¬ L ∣ j - w (H - 1)) (j2 : ¬ L ∣ j + c - w 0)
    (Fj : ∀ v, cls s v = place (cls s r) (cls s t) H j → F (v + t) = F v) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have c0 : ∀ {x : A}, cls s x = 0 → x ∈ AddSubgroup.zmultiples s := fun {x} =>
    (QuotientAddGroup.eq_zero_iff x).1
  have cadd : ∀ x y : A, cls s (x + y) = cls s x + cls s y := fun _ _ => rfl
  have csub : ∀ x y : A, cls s (x - y) = cls s x - cls s y := fun _ _ => rfl
  have cs : ∀ x, cls s (x + s) = cls s x := fun x => cls_eq.2 ⟨-1, by module⟩
  have st : Steps (cls s r) (cls s t) := ⟨fun h => hr (c0 h), fun h => ht (c0 h),
    fun h => h1 (c0 (sub_eq_zero.2 h)), fun h => h2 (c0 h)⟩
  obtain ⟨V, C₁, C₂⟩ := good
  set S := Grid.corners (cls s r) (cls s t) H w with hS
  have e' := sup_switched (S := S) st
  have key : ∀ {K}, K ≤ circulantGraph {cls s r, cls s t} → (∀ x, (K.neighborSet x).encard = 2) →
      K.Connected →
        PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (circulantGraph {cls s r, cls s t}) K :=
    fun h1 h2 h3 =>
      PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
      ⟨inferInstance, inferInstance, ⟨h1, h2⟩, h3⟩
  obtain ⟨p, c₁, q, c₂, T, T', ep, eq, D, hG⟩ := exists_tours_of_cycles (m := addOrderOf s)
    (d := (AddSubgroup.zmultiples s).index) (fun y => addOrderOf_dvd_iff_zsmul_eq_zero.symm)
    (by omega) rfl st (key (e' ▸ le_sup_right) (encard_neighborSet st.symm V.symm) C₂)
    (key (e' ▸ le_sup_left) (encard_neighborSet st V) C₁) (disjoint_switched st).symm
    (by rw [sup_comm, e'])
  have o1 : (1 : ZMod 2) + 1 = 0 := by decide
  have mem : ∀ {i j}, i ≤ H → (ColourSwitch.place (cls s r) (cls s t) i j ∈ S ↔
      i < H ∧ L ∣ j - w i) := fun hi => G.mem_corners (by omega) hi
  let M : A → Prop := fun x => cls s x ∈ S
  have Ms : ∀ x, M (x + s) ↔ M x := fun x => by simp only [M, cs]
  have Mr : ∀ x, M x → ¬ M (x + r) := fun x h => (V _ h).1
  have Mt : ∀ x, M x → ¬ M (x + t) := fun x h => (V _ h).2
  obtain ⟨v₀, hv₀⟩ := QuotientAddGroup.mk_surjective (ColourSwitch.place (cls s r) (cls s t) H j)
  obtain ⟨v, hv, Fv⟩ : ∃ v, cls s v = ColourSwitch.place (cls s r) (cls s t) H j ∧ F v = 0 := by
    by_cases h : F v₀ = 0
    · exact ⟨v₀, hv₀, h⟩
    · have two : ∀ {a : ZMod 2}, a ≠ 0 → a = 1 := by decide
      exact ⟨v₀ + s, (cs _).trans hv₀, by rw [Fs, two h, o1]⟩
  have hvt : cls s (v + t) = ColourSwitch.place (cls s r) (cls s t) 0 (j + c) := by
    rw [cadd, hv, G.place_wrap]
  have Fvt : F (v + t) = 0 := by rw [Fj v hv, Fv]
  have m1 : ¬ M v := by
    change ¬ cls s v ∈ S
    rw [hv, mem le_rfl]; omega
  have m2 : ¬ M (v - t) := by
    change ¬ cls s (v - t) ∈ S
    rw [csub, hv]
    rcases Nat.eq_zero_or_pos H with h | h
    · obtain ⟨i, hi, j', e⟩ := G.surj (ColourSwitch.place (cls s r) (cls s t) H j - cls s t)
      rw [e, mem hi]; omega
    · rw [show H = H - 1 + 1 by omega, Grid.place_sub_right, mem (by omega)]
      exact fun h' => j1 h'.2
  have m3 : ¬ M (v + t) := by
    change ¬ cls s (v + t) ∈ S
    rw [hvt, mem (by omega)]
    exact fun h' => j2 h'.2
  have adj : ∀ {x y : A}, (circulantGraph {r, t}).Adj x y → (circulantGraph {r, t}).Adj y x :=
    fun h => h.symm
  have r0 : r ≠ 0 := fun h => hr (by rw [h, add_zero]; exact zero_mem _)
  have t0 : t ≠ 0 := fun h => ht (by rw [h, add_zero]; exact zero_mem _)
  have ar : ∀ x, (circulantGraph {r, t}).Adj x (x + r) := fun x => by
    simp [circulantGraph_adj, r0]
  have at' : ∀ x, (circulantGraph {r, t}).Adj x (x + t) := fun x => by
    simp [circulantGraph_adj, t0]
  -- the edges of the second tour
  have qr : ∀ x, ¬ M x → ¬ M (x - t) → (graph s q).Adj x (x + r) := fun x a b =>
    (eq _ _).2 ⟨ar x, adj_left st a b⟩
  have qt : ∀ x, M x ∨ M (x - r) → (graph s q).Adj x (x + t) := fun x a =>
    (eq _ _).2 ⟨at' x, adj_right st a⟩
  have fa : ∀ x, (graph s q).Adj x (nextPlace r t M F x) := by
    intro x
    unfold nextPlace
    split_ifs with a b c b c
    · exact qt x (Or.inl b)
    · have := qt (x - t) (Or.inl c)
      rw [sub_add_cancel] at this
      exact this.symm
    · exact qr x b c
    · exact qt x (Or.inr b)
    · have := qt (x - t) (Or.inr (by rwa [sub_right_comm]))
      rw [sub_add_cancel] at this
      exact this.symm
    · have := qr (x - r) b c
      rw [sub_add_cancel] at this
      exact this.symm
  have line_r : ∀ {x : A}, cls s x = ColourSwitch.place (cls s r) (cls s t) H (j + 1) ∨
      cls s x = ColourSwitch.place (cls s r) (cls s t) H (j - 1) → ¬ M x := by
    rintro x (h | h) <;> change ¬ cls s x ∈ S <;> rw [h, mem le_rfl] <;> omega
  have step : ∀ x y, (circulantGraph {r, t}).Adj x y → φ y = φ x + 1 := by
    intro x y h
    have flip : ∀ {a b : ZMod 2}, a - b = 1 → b = a + 1 := by decide
    have two : ∀ {a b : ZMod 2}, a - b = 1 → a = b + 1 := by decide
    rw [circulantGraph_adj] at h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h.2 with (h | h) | (h | h) <;> have h := congrArg φ h <;> rw [map_sub] at h
    exacts [flip (h.trans φr), flip (h.trans φt), two (h.trans φr), two (h.trans φt)]
  have φs' : ∀ x, φ (x + s) = φ x + 1 := fun x => by rw [map_add, φs]
  have even : ∀ {p : ℤ → A} {c : ℤ}, Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index p c →
      graph s p ≤ circulantGraph {r, t} → c % 2 = 0 := by
    intro p c T h
    have e := side_pt T (by omega) φs' (fun x y a => step x y (h a))
      (0 + 1 * (AddSubgroup.zmultiples s).index) 0
    rw [T.pt_shift, side_pt T (by omega) φs' (fun x y a => step x y (h a))] at e
    have e' : ((c - (AddSubgroup.zmultiples s).index : ℤ) : ZMod 2) = 0 := by
      push_cast; push_cast at e; linear_combination e
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 e'
    omega
  have lp : graph s p ≤ circulantGraph {r, t} := hG ▸ le_sup_left
  have lq : graph s q ≤ circulantGraph {r, t} := hG ▸ le_sup_right
  refine isHamiltonDecomposableInto_of_next T T' hd hd6 hm h4 D hG hr ht h1 h2 (even T lp)
    (even T' lq) φs' (fun x y a => step x y (lp a)) (f := nextPlace r t M F) fa
    (nextPlace_ne Mr Fr Ft Fu (fun h => hr (h ▸ zero_mem _))
      (fun h => ht (h ▸ zero_mem _)) (fun h => h1 (by rw [h, sub_self]; exact zero_mem _))
      fun h => h2 (h ▸ zero_mem _)) (nextPlace_add Ms Mt Fs Fr Ft Fu) (v := v) ?_ ?_ ?_ ?_
    (step _ _ (lq (fa _)))
  · simp only [nextPlace, Fv, m1, m2, ite_true, ite_false]
  · simp only [nextPlace, Fvt, m3, add_sub_cancel_right, m1, ite_true, ite_false]
  · refine (ep _ _).2 ⟨at' v, adj_left st.symm m1 ?_⟩
    exact line_r (x := v - r) (Or.inr (by rw [csub, hv, Grid.place_sub_left]))
  · rw [add_right_comm]
    have e1 : ¬ M (v + r) := line_r (Or.inl (by rw [cadd, hv, Grid.place_add_left]))
    have e2 : ¬ cls s (v + r) - cls s r ∈ S := by rw [cadd, add_sub_cancel_right]; exact m1
    exact (ep _ _).2 ⟨at' _, adj_left st.symm e1 e2⟩

/-- **Lines of even length, the squares between the last and the first not switched.** -/
theorem isHamiltonDecomposableInto_of_open [Finite A]
    (hm : addOrderOf s % 2 = 0) (h4 : 4 ≤ addOrderOf s)
    (hd : (AddSubgroup.zmultiples s).index % 2 = 0) (hd6 : 6 ≤ (AddSubgroup.zmultiples s).index)
    (hr : r + r ∉ AddSubgroup.zmultiples s) (ht : t + t ∉ AddSubgroup.zmultiples s)
    (h1 : r - t ∉ AddSubgroup.zmultiples s) (h2 : r + t ∉ AddSubgroup.zmultiples s)
    (φ : A →+ ZMod 2) (φs : φ s = 1) (φr : φ r = 1) (φt : φ t = 1) {L c : ℤ} {H : ℕ} {w : ℕ → ℤ}
    (G : Grid (cls s r) (cls s t) L H c) (good : Grid.GoodAt (cls s r) (cls s t) H w)
    (eL : L % 2 = 0) (oc : c % 2 = 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have cadd : ∀ x y : A, cls s (x + y) = cls s x + cls s y := fun _ _ => rfl
  have cs : ∀ x, cls s (x + s) = cls s x := fun x => cls_eq.2 ⟨-1, by module⟩
  -- the place along its line, modulo 2
  choose line lH pos hp using G.surj
  let F : A → ZMod 2 := fun x => φ x + pos (cls s x)
  have cast : ∀ i j : ℤ, (i : ZMod 2) = j ↔ (2 : ℤ) ∣ i - j := fun i j => by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]; rfl
  have at_place : ∀ i ≤ H, ∀ j, ((pos (place (cls s r) (cls s t) i j) : ℤ) :
      ZMod 2) = j := fun i hi j => by
    have h := (G.inj _ hi _ (lH _) _ _ (hp (place (cls s r) (cls s t) i j))).2
    have := (show (2 : ℤ) ∣ L by omega).trans h
    exact (cast _ _).2 (by omega)
  have o1 : (1 : ZMod 2) + 1 = 0 := by decide
  have Fs : ∀ x, F (x + s) = F x + 1 := fun x => by
    simp only [F, cs, map_add, φs]; ring
  have Fr : ∀ x, F (x + r) = F x := fun x => by
    have h : ((pos (cls s (x + r)) : ℤ) : ZMod 2) = pos (cls s x) + 1 := by
      rw [cadd]
      conv_lhs => rw [hp (cls s x), Grid.place_add_left, at_place _ (lH _)]
      push_cast; rfl
    simp only [F, map_add, φr, h]
    linear_combination o1
  have Ft : ∀ x, line (cls s x) < H → F (x + t) = F x + 1 := fun x hx => by
    have h : ((pos (cls s (x + t)) : ℤ) : ZMod 2) = pos (cls s x) := by
      rw [cadd]
      conv_lhs => rw [hp (cls s x), Grid.place_add_right, at_place _ (by omega)]
    simp only [F, map_add, φt, h]; ring
  have low : ∀ x, cls s x ∈ Grid.corners (cls s r) (cls s t) H w → line (cls s x) < H :=
    fun x h => by
      rw [hp (cls s x)] at h
      exact ((G.mem_corners (by omega) (lH _)).1 h).1
  -- the corner of a square between the last line and the first, away from the switched ones
  obtain ⟨j, j1, j2⟩ : ∃ j : ℤ, ¬ L ∣ j - w (H - 1) ∧ ¬ L ∣ j + c - w 0 := by
    have L3 := G.three_le
    by_contra hne
    push Not at hne
    have L0 : (L.toNat : ℤ) = L := Int.toNat_of_nonneg (by omega)
    have sm : ∀ {z : ℤ}, L ∣ z → -L < z → z < L → z = 0 := fun h a b =>
      small (m := L.toNat) (by rwa [L0]) (by omega) (by omega)
    have a1 := hne (w (H - 1) + 1) fun h => by
      have := sm h (by omega) (by omega); omega
    have a2 := hne (w (H - 1) + 2) fun h => by
      have := sm h (by omega) (by omega); omega
    have := sm (Int.dvd_sub a2 a1) (by omega) (by omega)
    omega
  refine isHamiltonDecomposableInto_of_run hm h4 hd hd6 hr ht h1 h2 φ φs φr φt G good Fs
    (fun x _ _ => Fr x) (fun x h => Ft x (low x h)) (fun x h => ?_) j1 j2 fun v hv => ?_
  · rw [add_right_comm, Fr, Fr, Ft x (low x h)]
  · have hvt : cls s (v + t) = place (cls s r) (cls s t) 0 (j + c) := by
      rw [show cls s (v + t) = cls s v + cls s t from rfl, hv, G.place_wrap]
    have e1 : ((pos (cls s (v + t)) : ℤ) : ZMod 2) = j + 1 := by
      rw [hvt, at_place _ (by omega)]
      push_cast
      rw [show (c : ZMod 2) = 1 by
        have := (cast c 1).2 (by omega); simpa using this]
    have e2 : ((pos (cls s v) : ℤ) : ZMod 2) = j := by rw [hv, at_place _ le_rfl]
    simp only [F, map_add, φt, e1, e2]
    linear_combination o1

/-- **Three steps that change side, lines of even length.** The subgroup of `s, t` has odd index,
not larger than that of `s, r`, and the order of `r` modulo `s` is even. -/
theorem isHamiltonDecomposableInto_of_even_lines [Finite A]
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (φ : A →+ ZMod 2) (φs : φ s = 1) (φr : φ r = 1)
    (φt : φ t = 1) (s2 : s + s ≠ 0) (hd : (AddSubgroup.zmultiples s).index % 2 = 0)
    (hd6 : 6 ≤ (AddSubgroup.zmultiples s).index) (hL : addOrderOf (cls s r) % 2 = 0)
    (ot : (AddSubgroup.closure {s, t}).index % 2 = 1)
    (le : (AddSubgroup.closure {s, t}).index ≤ (AddSubgroup.closure {s, r}).index)
    (hr : r + r ∉ AddSubgroup.zmultiples s) (ht : t + t ∉ AddSubgroup.zmultiples s)
    (h1 : r - t ∉ AddSubgroup.zmultiples s) (h2 : r + t ∉ AddSubgroup.zmultiples s) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  obtain ⟨hm, h4⟩ := order_of_side φ φs s2
  obtain ⟨st, gen'⟩ := steps_of_closure gen hr ht h1 h2
  obtain ⟨L, H, c, G, hH⟩ := exists_grid_index st gen'
  obtain ⟨L', H', c', G', hH'⟩ := exists_grid_index st.symm (by rwa [Set.pair_comm])
  rw [index_zmultiples_cls] at hH hH'
  have g1 := G.gcd_dvd G'
  rw [← hH'] at g1
  have g2 := Nat.le_of_dvd (by omega) g1
  have og : Int.gcd c L % 2 = 1 := by
    obtain ⟨k, hk⟩ := g1
    rcases Nat.mod_two_eq_zero_or_one (Int.gcd c L) with h | h
    · rw [hk, Nat.mul_mod, h] at ot; omega
    · exact h
  have eL : L % 2 = 0 := by
    have := (show (2 : ℤ) ∣ addOrderOf (cls s r) by
      exact_mod_cast Nat.dvd_of_mod_eq_zero hL).trans (addOrderOf_dvd_iff_zsmul_eq_zero.2 G.period)
    omega
  have oc : c % 2 = 1 := by
    by_contra h
    have : ((2 : ℕ) : ℤ) ∣ Int.gcd c L :=
      Int.dvd_coe_gcd (by push_cast; omega) (by push_cast; omega)
    omega
  rcases Nat.mod_two_eq_zero_or_one H with eH | oH
  · rcases G.openShape st (by omega) (by omega) with ⟨w, -, good⟩ | ⟨w, -, good⟩
    · exact isHamiltonDecomposableInto_of_open hm h4 hd hd6 hr ht h1 h2 φ φs φr φt G good eL oc
    · rw [circulantGraph_neg_right (t := t)]
      refine isHamiltonDecomposableInto_of_open (t := -t) hm h4 hd hd6 hr
        (fun h => ht (by have := neg_mem h; convert this using 1; abel)) (by rwa [sub_neg_eq_add])
        (by rwa [← sub_eq_add_neg]) φ φs φr (by rw [map_neg, φt]; decide) (c := -c) G.neg good eL
        (by omega)
  · exact isHamiltonDecomposableInto_of_open hm h4 hd hd6 hr ht h1 h2 φ φs φr φt G
      (G.good_odd st rfl og oH (by omega)) eL oc

/-- **Three steps that change side, an odd number of lines both ways.** -/
theorem isHamiltonDecomposableInto_of_odd_lines [Finite A]
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (φ : A →+ ZMod 2) (φs : φ s = 1) (φr : φ r = 1)
    (φt : φ t = 1) (s2 : s + s ≠ 0) (hd : (AddSubgroup.zmultiples s).index % 2 = 0)
    (hd6 : 6 ≤ (AddSubgroup.zmultiples s).index)
    (or : (AddSubgroup.closure {s, r}).index % 2 = 1)
    (ot : (AddSubgroup.closure {s, t}).index % 2 = 1)
    (hr : r + r ∉ AddSubgroup.zmultiples s) (ht : t + t ∉ AddSubgroup.zmultiples s)
    (h1 : r - t ∉ AddSubgroup.zmultiples s) (h2 : r + t ∉ AddSubgroup.zmultiples s) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have even : ∀ {u : A}, (AddSubgroup.closure {s, u}).index % 2 = 1 →
      addOrderOf (cls s u) % 2 = 0 := fun {u} o => by
    have e1 := AddSubgroup.card_mul_index (AddSubgroup.zmultiples (cls s u))
    rw [Nat.card_zmultiples, index_zmultiples_cls] at e1
    have e2 : (addOrderOf (cls s u) * (AddSubgroup.closure {s, u}).index) % 2 = 0 := by
      rw [e1]; exact hd
    rcases Nat.mod_two_eq_zero_or_one (addOrderOf (cls s u)) with h | h
    · exact h
    · rw [Nat.mul_mod, h, o] at e2; omega
  rcases le_total (AddSubgroup.closure {s, t}).index (AddSubgroup.closure {s, r}).index with h | h
  · exact isHamiltonDecomposableInto_of_even_lines gen φ φs φr φt s2 hd hd6 (even or) ot h hr ht h1
      h2
  · rw [show ({s, r, t} : Set A) = {s, t, r} by rw [Set.pair_comm r t]] at gen ⊢
    exact isHamiltonDecomposableInto_of_even_lines gen φ φs φt φr s2 hd hd6 (even ot) or h ht hr
      (fun h => h1 (by have := neg_mem h; rwa [neg_sub] at this)) (by rwa [add_comm])

end LiftedTours
