module

public import KnownResultsPaperLib.Combinatorics.Graph.FourNeighbours
public import MusicConjectures.Paths.EdgeColours

/-!
# Two Hamilton cycles that take one chosen edge each

`c` and `d` are two steps that generate a finite commutative group. Their graph splits into two
Hamilton cycles (`FourNeighbours.lean`). Here two different edges are chosen, and the split is asked
to put them in different cycles.

A split can be moved by any element of the group. So it is enough that the pattern of the switches
does not repeat itself. The points of `S`, where the switches are, are read in the classes of the
multiples of `c`.

* `Open`: one class has no switch, every other class has one.
* `Wrapped`: every class has one switch, and just one of the gaps from a class to the next has an
  even height.
* `Grid.exists_pattern`: one of the two holds, for the step `d` or for `-d`, when the multiples of
  `c` have two classes or more, and enough of them.
* **`splits_cross`**: an edge of step `c` and an edge of step `d` can be in different cycles.
* **`splits_of_not_plain`**: so can any two different edges, when one of the two steps does not
  generate the group by itself.
-/

@[expose] public section

namespace ColourSwitch

open SimpleGraph SwitchedTorus

universe u

variable {A : Type u} [AddCommGroup A] {a b c d x y g : A} {S : Set A}

/-- The switches in `S` make both colours one cycle. -/
def IsGood (c d : A) (S : Set A) : Prop :=
  Valid c d S ∧ (switched c d S).Connected ∧ (switched d c S).Connected

/-- Where the first colour does not follow the step `c`. -/
def Cut (d : A) (S : Set A) (x : A) : Prop := x ∈ S ∨ x - d ∈ S

/-- One class of the multiples of `c` has no switch, and every other class has one. -/
structure Open (c d : A) (S : Set A) (e : A) : Prop where
  good : IsGood c d S
  out : d ∉ AddSubgroup.zmultiples c
  inj : ∀ s ∈ S, ∀ s' ∈ S, s - s' ∈ AddSubgroup.zmultiples c → s = s'
  none : ∀ s ∈ S, s - e ∉ AddSubgroup.zmultiples c
  some : ∀ x, x - e ∉ AddSubgroup.zmultiples c → ∃ s ∈ S, s - x ∈ AddSubgroup.zmultiples c

/-- Every class of the multiples of `c` has one switch, and one gap only has an even height. -/
structure Wrapped (c d : A) (S : Set A) (e : A) : Prop where
  good : IsGood c d S
  out : d ∉ AddSubgroup.zmultiples c
  odd : c ∉ AddSubgroup.zmultiples (c + c)
  inj : ∀ s ∈ S, ∀ s' ∈ S, s - s' ∈ AddSubgroup.zmultiples c → s = s'
  some : ∀ x, ∃ s ∈ S, s - x ∈ AddSubgroup.zmultiples c
  mem : e ∈ S
  even : ∃ s ∈ S, s + d - e ∈ AddSubgroup.zmultiples (c + c)
  only : ∀ s ∈ S, ∀ s' ∈ S, s' + d - s ∈ AddSubgroup.zmultiples (c + c) → s = e

/-! ### The patterns do not repeat -/

theorem two_le_zmultiples : AddSubgroup.zmultiples (c + c) ≤ AddSubgroup.zmultiples c := by
  rw [AddSubgroup.zmultiples_le]
  exact add_mem (AddSubgroup.mem_zmultiples c) (AddSubgroup.mem_zmultiples c)

/-- In one class, `Cut` holds at two points at most. -/
theorem cut_eq (inj : ∀ s ∈ S, ∀ s' ∈ S, s - s' ∈ AddSubgroup.zmultiples c → s = s') {s s' : A}
    (hs : s ∈ S) (hs' : s' ∈ S) (h : s' + d - s ∈ AddSubgroup.zmultiples c) (hx : Cut d S x)
    (hxs : x - s ∈ AddSubgroup.zmultiples c) : x = s ∨ x = s' + d := by
  rcases hx with hx | hx
  · exact Or.inl (inj _ hx _ hs hxs)
  · refine Or.inr (sub_eq_iff_eq_add.1 (inj _ hx _ hs' ?_))
    have := sub_mem hxs h
    rwa [show x - s - (s' + d - s) = x - d - s' by abel] at this

theorem Open.not_periodic [Finite A] (st : Steps c d) {e : A} (h : Open c d S e) (hg : g ≠ 0) :
    ∃ x, Cut d S x ∧ ¬ Cut d S (x + g) := by
  by_contra! per
  have back : ∀ x, Cut d S (x + g) → Cut d S x := fun x hx => by
    have many : ∀ n : ℕ, Cut d S (x + g + n • g) := fun n => by
      induction n with
      | zero => simpa using hx
      | succ n ih => rw [succ_nsmul, ← add_assoc]; exact per _ ih
    have := many (addOrderOf g - 1)
    rwa [add_assoc, ← succ_nsmul', Nat.sub_add_cancel (addOrderOf_pos g),
      addOrderOf_nsmul_eq_zero, add_zero] at this
  -- the class after the one of `e` has only one cut
  obtain ⟨s, hs, s1⟩ := h.some (e + d) (by simpa using h.out)
  have single : ∀ x, Cut d S x → x - s ∈ AddSubgroup.zmultiples c → x = s := by
    rintro x (hx | hx) hxs
    · exact h.inj _ hx _ hs hxs
    · refine absurd ?_ (h.none _ hx)
      have := add_mem hxs s1
      rwa [show x - s + (s - (e + d)) = x - d - e by abel] at this
  -- the others, but the one of `e`, have two
  have two : ∀ y, y - e ∉ AddSubgroup.zmultiples c → y - s ∉ AddSubgroup.zmultiples c →
      ∃ y₁ y₂, y₁ ≠ y₂ ∧ (Cut d S y₁ ∧ Cut d S y₂) ∧ y₁ - y ∈ AddSubgroup.zmultiples c ∧
        y₂ - y ∈ AddSubgroup.zmultiples c := by
    intro y h1 h2
    obtain ⟨t, ht, t1⟩ := h.some y h1
    obtain ⟨t', ht', t2⟩ := h.some (y - d) fun h' => h2 (by
      have := sub_mem h' s1
      rwa [show y - d - e - (s - (e + d)) = y - s by abel] at this)
    refine ⟨t, t' + d, ?_, ⟨Or.inl ht, Or.inr (by rwa [add_sub_cancel_right])⟩, t1, ?_⟩
    · rintro rfl; exact (h.good.1 _ ht').2 ht
    · rwa [show t' + d - y = t' - (y - d) by abel]
  have gZ : g ∉ AddSubgroup.zmultiples c := fun h' =>
    hg (by simpa using single _ (per s (Or.inl hs)) (by simpa using h'))
  have g1 : s + g - e ∈ AddSubgroup.zmultiples c := by
    by_contra h'
    obtain ⟨y₁, y₂, ne, ⟨c1, c2⟩, m1, m2⟩ := two _ h' (by simpa using gZ)
    have := fun y (hy : Cut d S y) (m : y - (s + g) ∈ AddSubgroup.zmultiples c) =>
      single (y - g) (back _ (by rwa [sub_add_cancel])) (by rwa [sub_sub, add_comm g])
    exact ne (sub_left_injective ((this _ c1 m1).trans (this _ c2 m2).symm))
  have d1 : s + d - e ∈ AddSubgroup.zmultiples c := by
    by_contra h'
    obtain ⟨y₁, y₂, ne, ⟨c1, c2⟩, m1, m2⟩ := two _ h' (by simpa using h.out)
    have := fun y (hy : Cut d S y) (m : y - (s + d) ∈ AddSubgroup.zmultiples c) =>
      single (y + g) (per _ hy) (by
        have := sub_mem (add_mem m g1) s1
        rwa [show y - (s + d) + (s + g - e) - (s - (e + d)) = y + g - s by abel] at this)
    exact ne (add_right_cancel ((this _ c1 m1).trans (this _ c2 m2).symm))
  -- two classes only, and `g = d`
  have e1 : s + g - d = s := by
    refine h.inj _ ((per s (Or.inl hs)).resolve_left fun h' => h.none _ h' g1) _ hs ?_
    have := sub_mem g1 d1
    rwa [show s + g - e - (s + d - e) = s + g - d - s by abel] at this
  obtain rfl : g = d := by simpa [add_sub_assoc, sub_eq_zero] using e1
  rcases per (s + g) (Or.inr (by rwa [add_sub_cancel_right])) with h' | h'
  · have := h.inj _ h' _ hs (by
      have := sub_mem d1 s1
      rwa [show s + g - e - (s - (e + g)) = s + g + g - s by abel] at this)
    exact st.right (by simpa [add_assoc] using this)
  · rw [add_sub_cancel_right] at h'
    exact h.none _ h' g1

theorem Wrapped.not_periodic {e : A} (h : Wrapped c d S e) (hg : g ≠ 0) :
    ∃ x, Cut d S x ∧ ¬ Cut d S (x + g) := by
  by_contra! per
  have dZ := AddSubgroup.mem_zmultiples c
  obtain ⟨s, hs, ev⟩ := h.even
  have hv := h.good.1
  have ne : s + d ≠ e := fun h' => (hv s hs).2 (h' ▸ h.mem)
  -- the two cuts of the class of `e` go to the two cuts of another class
  have k1 := per e (Or.inl h.mem)
  have k2 := per (s + d) (Or.inr (by rwa [add_sub_cancel_right]))
  obtain ⟨t, ht, t1⟩ := h.some (e + g)
  obtain ⟨t', ht', t2⟩ := h.some (e + g - d)
  have t3 : t' + d - t ∈ AddSubgroup.zmultiples c := by
    have := sub_mem t2 t1
    rwa [show t' - (e + g - d) - (t - (e + g)) = t' + d - t by abel] at this
  have r1 := cut_eq h.inj ht ht' t3 k1 (by rw [← neg_sub]; exact neg_mem t1)
  have r2 := cut_eq h.inj ht ht' t3 k2 (by
    have := sub_mem (two_le_zmultiples ev) t1
    rwa [show s + d - e - (t - (e + g)) = s + d + g - t by abel] at this)
  have r3 : t' + d - t ∈ AddSubgroup.zmultiples (c + c) := by
    rcases r1 with r1 | r1 <;> rcases r2 with r2 | r2
    · exact absurd (add_right_cancel (r2.trans r1.symm)) ne
    · rwa [← r1, ← r2, add_sub_add_right_eq_sub]
    · rw [← r1, ← r2, add_sub_add_right_eq_sub, ← neg_sub]; exact neg_mem ev
    · exact absurd (add_right_cancel (r2.trans r1.symm)) ne
  obtain rfl := h.only t ht t' ht' r3
  -- so `g` is a multiple of `c`, and even
  have e1 : g ∈ AddSubgroup.zmultiples (c + c) := by
    rcases r1 with r1 | r1
    · exact absurd (by simpa using r1) hg
    · rwa [← r1, add_sub_cancel_left] at r3
  -- in the next class it is odd
  obtain ⟨u, hu, u1⟩ := h.some (t + d)
  obtain ⟨u', hu', u2⟩ := h.some (u - d)
  have u3 : u' + d - u ∈ AddSubgroup.zmultiples c := by
    rwa [show u' - (u - d) = u' + d - u by abel] at u2
  rcases cut_eq h.inj hu hu' u3 (per u (Or.inl hu)) (by simpa using two_le_zmultiples e1)
    with r | r
  · exact hg (by simpa using r)
  · have := h.only u hu u' hu' (by rwa [← r, add_sub_cancel_left])
    subst this
    refine h.out ?_
    simpa using neg_mem u1

/-- The edges of step `d` of the first colour do not repeat either. -/
theorem not_periodic_right (st : Steps c d)
    (inj : ∀ s ∈ S, ∀ s' ∈ S, s - s' ∈ AddSubgroup.zmultiples c → s = s')
    (h : ∃ x, Cut d S x ∧ ¬ Cut d S (x + g)) : ∃ x, Cut c S x ∧ ¬ Cut c S (x + g) := by
  by_contra! per
  have key : ∀ x ∈ S, x + g ∈ S := by
    intro x hx
    by_contra no
    have h1 := (per x (Or.inl hx)).resolve_left no
    have h2 := (per (x + c) (Or.inr (by rwa [add_sub_cancel_right]))).resolve_right
      (by rwa [add_right_comm, add_sub_cancel_right])
    have h3 := inj _ h2 _ h1 (by
      rw [show x + c + g - (x + g - c) = c + c by abel]
      exact two_le_zmultiples (AddSubgroup.mem_zmultiples _))
    refine st.left ?_
    rw [← sub_eq_zero, show x + c + g - (x + g - c) = c + c by abel] at h3
    exact h3
  obtain ⟨x, h1, h2⟩ := h
  refine h2 (h1.imp (key x) fun h => ?_)
  rw [add_sub_right_comm]
  exact key _ h

theorem Open.exists_free (st : Steps c d) {e : A} (h : Open c d S e) (g : A) :
    ∃ x, ¬ Cut d S x ∧ ¬ Cut c S (x + g) := by
  have cc := AddSubgroup.mem_zmultiples c
  have free : ∀ x, x - e ∈ AddSubgroup.zmultiples c → ¬ Cut c S x := by
    rintro x hx (h' | h')
    · exact h.none _ h' hx
    · exact h.none _ h' (by rw [sub_right_comm]; exact sub_mem hx cc)
  by_contra! no
  have k : ∀ z ∈ AddSubgroup.zmultiples c, Cut d S (e - g + z) := fun z hz => by
    by_contra h'
    exact free _ (by rwa [show e - g + z + g - e = z by abel]) (no _ h')
  -- three points of a class would be cuts
  have same : ∀ {z z'}, z ∈ AddSubgroup.zmultiples c → z' ∈ AddSubgroup.zmultiples c → z ≠ z' →
      ¬ (e - g + z ∈ S ∧ e - g + z' ∈ S) ∧ ¬ (e - g + z - d ∈ S ∧ e - g + z' - d ∈ S) :=
    fun hz hz' ne => ⟨fun h' => ne (add_left_cancel (h.inj _ h'.1 _ h'.2 (by
      rw [add_sub_add_left_eq_sub]; exact sub_mem hz hz'))), fun h' => ne (add_left_cancel
      (sub_left_injective (h.inj _ h'.1 _ h'.2 (by
        rw [sub_sub_sub_cancel_right, add_sub_add_left_eq_sub]; exact sub_mem hz hz'))))⟩
  have c0 := st.left_ne
  have s1 := same (zero_mem _) cc c0.symm
  have s2 := same (zero_mem _) (add_mem cc cc) st.left.symm
  have s3 := same cc (add_mem cc cc) (by simpa using c0)
  have k1 := k _ (zero_mem _)
  have k2 := k _ cc
  have k3 := k _ (add_mem cc cc)
  unfold Cut at k1 k2 k3
  tauto

theorem Wrapped.exists_free (st : Steps c d) {e : A} (h : Wrapped c d S e) (g : A) :
    ∃ x, ¬ Cut d S x ∧ ¬ Cut c S (x + g) := by
  have cc := AddSubgroup.mem_zmultiples c
  have c0 := st.left_ne
  obtain ⟨s, hs, ev⟩ := h.even
  have free : ∀ z ∈ AddSubgroup.zmultiples c, z ∉ AddSubgroup.zmultiples (c + c) →
      ¬ Cut d S (e + z) := by
    intro z hz oz h'
    rcases cut_eq h.inj h.mem hs (two_le_zmultiples ev) h' (by simpa using hz) with r | r
    · exact oz (by rw [add_eq_left.1 r]; exact zero_mem _)
    · exact oz (by rwa [← r, add_sub_cancel_left] at ev)
  by_contra! no
  have k1 := no _ (free c cc h.odd)
  have k2 := no _ (free (-c) (neg_mem cc) (by simpa using h.odd))
  have three : c + (c + c) ≠ 0 := fun h' => h.odd (by
    have m := neg_mem (AddSubgroup.mem_zmultiples (c + c))
    rwa [← eq_neg_of_add_eq_zero_left h'] at m)
  have far : ∀ {u v}, u ∈ S → v ∈ S → u - v ∈ AddSubgroup.zmultiples c → u - v = 0 :=
    fun hu hv h' => sub_eq_zero.2 (h.inj _ hu _ hv h')
  have e1 : e + c + g - (e + -c + g) = c + c := by abel
  have e2 : e + c + g - (e + -c + g - c) = c + (c + c) := by abel
  have e3 : e + c + g - c - (e + -c + g) = c := by abel
  have e4 : e + c + g - c - (e + -c + g - c) = c + c := by abel
  rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2
  · exact st.left (e1 ▸ far k1 k2 (e1 ▸ add_mem cc cc))
  · exact three (e2 ▸ far k1 k2 (e2 ▸ add_mem cc (add_mem cc cc)))
  · exact c0 (e3 ▸ far k1 k2 (e3.symm ▸ cc))
  · exact st.left (e4 ▸ far k1 k2 (e4 ▸ add_mem cc cc))

/-! ### The patterns of the four-neighbour theorem -/

namespace Grid

variable {L c' : ℤ} {H : ℕ}

theorem place_sub (i : ℕ) (j j' : ℤ) : place a b i j - place a b i j' = (j - j') • a := by
  simp only [place, sub_smul]; abel

variable (G : Grid a b L H c')
include G

theorem place_sub_mem {i i' : ℕ} (hi : i ≤ H) (hi' : i' ≤ H) {j j' : ℤ} :
    place a b i j - place a b i' j' ∈ AddSubgroup.zmultiples a ↔ i = i' := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 h
    refine (G.inj i hi i' hi' j (j' + n) ?_).1
    rw [← sub_add_cancel (place a b i j) (place a b i' j'), ← hn]
    simp only [place, add_smul]; abel
  · rintro rfl
    rw [place_sub]; exact AddSubgroup.zsmul_mem_zmultiples _ _

theorem zsmul_mem (h2 : (2 : ℤ) ∣ L) (n : ℤ) :
    n • a ∈ AddSubgroup.zmultiples (a + a) ↔ (2 : ℤ) ∣ n := by
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨m, hm⟩
    have := (G.inj 0 (Nat.zero_le _) 0 (Nat.zero_le _) (m * 2) n (by
      simp only [place, zero_smul, zero_add]
      rw [← hm, mul_smul, two_smul])).2
    have := h2.trans this
    omega
  · rintro ⟨m, rfl⟩
    exact ⟨m, by rw [mul_comm, mul_smul, two_smul]⟩

theorem step_out (h : 1 ≤ H) : b ∉ AddSubgroup.zmultiples a := fun h' => by
  have := (G.place_sub_mem (i := 1) (i' := 0) h (Nat.zero_le _) (j := 0) (j' := 0)).1
    (by simpa [place] using h')
  omega

theorem corners_inj {N : ℕ} (hN : N ≤ H + 1) {w : ℕ → ℤ} : ∀ s ∈ corners a b N w,
    ∀ s' ∈ corners a b N w, s - s' ∈ AddSubgroup.zmultiples a → s = s' := by
  rintro _ ⟨i, hi, rfl⟩ _ ⟨i', hi', rfl⟩ h
  rw [(G.place_sub_mem (by omega) (by omega)).1 h]

/-- One switch in each gap but the last. -/
theorem isOpen (hH : 1 ≤ H) {w : ℕ → ℤ} (h : GoodAt a b H w) :
    Open a b (corners a b H w) (place a b H 0) where
  good := h
  out := G.step_out hH
  inj := G.corners_inj (by omega)
  none := by
    rintro _ ⟨i, hi, rfl⟩ h
    have := (G.place_sub_mem hi.le le_rfl).1 h
    omega
  some x hx := by
    obtain ⟨i, hi, j, rfl⟩ := G.surj x
    rw [G.place_sub_mem hi le_rfl] at hx
    exact ⟨_, ⟨i, by omega, rfl⟩, (G.place_sub_mem hi hi).2 rfl⟩

/-- One switch in each gap, and one gap `k` only where the heights differ by an even number. -/
theorem wrapped (hH : 1 ≤ H) (h2 : (2 : ℤ) ∣ L) {w : ℕ → ℤ} (h : GoodAt a b (H + 1) w) {k : ℕ}
    (hk : k ≤ H) (h0 : (2 : ℤ) ∣ w H + c' - w 0 ↔ k = 0)
    (hs : ∀ i < H, (2 : ℤ) ∣ w i - w (i + 1) ↔ k = i + 1) :
    Wrapped a b (corners a b (H + 1) w) (place a b k (w k)) := by
  have gap : ∀ i < H, place a b i (w i) + b - place a b (i + 1) (w (i + 1)) =
      (w i - w (i + 1)) • a := fun i _ => by rw [place_add_right, place_sub]
  have gap0 : place a b H (w H) + b - place a b 0 (w 0) = (w H + c' - w 0) • a := by
    rw [G.place_wrap, place_sub]
  refine ⟨h, G.step_out hH, fun h' => ?_, G.corners_inj le_rfl, fun x => ?_, ⟨k, by omega, rfl⟩,
    ?_, ?_⟩
  · have := (G.zsmul_mem h2 1).1 (by simpa using h')
    omega
  · obtain ⟨i, hi, j, rfl⟩ := G.surj x
    exact ⟨_, ⟨i, by omega, rfl⟩, (G.place_sub_mem hi hi).2 rfl⟩
  · rcases k with _ | k
    · exact ⟨_, ⟨H, by omega, rfl⟩, by rw [gap0, G.zsmul_mem h2]; exact h0.2 rfl⟩
    · exact ⟨_, ⟨k, by omega, rfl⟩, by rw [gap k (by omega), G.zsmul_mem h2]
                                       exact (hs k (by omega)).2 rfl⟩
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨i', hi', rfl⟩ h'
    have same := two_le_zmultiples h'
    rcases Nat.lt_or_ge i' H with l | l
    · rw [place_add_right, G.place_sub_mem (by omega) (by omega)] at same
      subst same
      rw [gap i' l, G.zsmul_mem h2] at h'
      rw [(hs i' l).1 h']
    · obtain rfl : i' = H := by omega
      rw [G.place_wrap, G.place_sub_mem (by omega) (by omega)] at same
      subst same
      rw [gap0, G.zsmul_mem h2] at h'
      rw [h0.1 h']

/-- With enough columns, and two at least, one of the two patterns is there. -/
theorem exists_pattern (st : Steps a b) (hgH : Int.gcd c' L ≤ H + 1) (hH : 1 ≤ H) :
    (∃ S e, Open a b S e ∨ Wrapped a b S e) ∨ ∃ S e, Open a (-b) S e ∨ Wrapped a (-b) S e := by
  have hL := G.three_le
  have hgL : (Int.gcd c' L : ℤ) ∣ L := Int.gcd_dvd_right ..
  have hgc : (Int.gcd c' L : ℤ) ∣ c' := Int.gcd_dvd_left ..
  by_cases hpar : Int.gcd c' L % 2 = (H + 1) % 2
  · exact (G.openShape st hgH hpar).imp (fun ⟨w, _, h⟩ => ⟨_, _, Or.inl (G.isOpen hH h)⟩)
      fun ⟨w, _, h⟩ => ⟨_, _, Or.inl (G.neg.isOpen hH h)⟩
  obtain ⟨g, hg⟩ : ∃ g, g = Int.gcd c' L := ⟨_, rfl⟩
  rw [← hg] at hgH hgL hgc hpar
  refine Or.inl ?_
  rcases Nat.mod_two_eq_zero_or_one g with h2 | h2
  · have hg0 : 0 < g := hg ▸ Int.gcd_pos_of_ne_zero_right _ (by omega)
    have hL2 : (2 : ℤ) ∣ L := (show (2 : ℤ) ∣ g by omega).trans hgL
    have hc2 : (2 : ℤ) ∣ c' := (show (2 : ℤ) ∣ g by omega).trans hgc
    rcases Nat.lt_or_ge g 3 with h3 | h3
    · obtain rfl : g = 2 := by omega
      refine ⟨_, _, Or.inr (G.wrapped hH hL2 (G.good_wrap_two st hg.symm (by omega) (by omega))
        (k := H) le_rfl ?_ ?_)⟩
      · simp only [word]; split_ifs <;> constructor <;> intro h' <;> first | omega | trivial
      · intro i hi
        simp only [word]; split_ifs <;> constructor <;> intro h' <;> omega
    · refine ⟨_, _, Or.inr (G.wrapped hH hL2 (G.good_wrap_even st hg h2 (by omega) (by omega) hgH)
        (k := 0) (Nat.zero_le _) ?_ ?_)⟩
      · simp only [word]; split_ifs <;> constructor <;> intro h' <;> first | omega | trivial
      · intro i hi
        simp only [word]; split_ifs <;> constructor <;> intro h' <;> first | omega | trivial
  · exact ⟨_, _, Or.inl (G.isOpen hH (G.good_odd st hg h2 (by omega) (by omega)))⟩

end Grid

/-! ### Two chosen edges -/

/-- Two Hamilton cycles share the edges out, one with the edge of step `t` at `x`, and the other
with the edge of step `u` at `y`. -/
def Splits (c d x t y u : A) : Prop :=
  ∃ C D : SimpleGraph A, (Disjoint C D ∧ C ⊔ D = circulantGraph {c, d}) ∧
    ((∀ v, (C.neighborSet v).encard = 2) ∧ ∀ v, (D.neighborSet v).encard = 2) ∧
    (C.Connected ∧ D.Connected) ∧ C.Adj x (x + t) ∧ D.Adj y (y + u)

theorem Splits.symm {t u : A} (h : Splits c d x t y u) : Splits c d y u x t :=
  let ⟨C, D, ⟨h1, h2⟩, h3, h4, h5, h6⟩ := h
  ⟨D, C, ⟨h1.symm, by rw [sup_comm, h2]⟩, h3.symm, h4.symm, h6, h5⟩

theorem Splits.swap {t u : A} (h : Splits c d x t y u) : Splits d c x t y u :=
  let ⟨C, D, ⟨h1, h2⟩, h3⟩ := h
  ⟨C, D, ⟨h1, by rw [h2, Set.pair_comm]⟩, h3⟩

/-- Moving a split by `l`. -/
theorem splits_of_move (st : Steps c d) (h : IsGood c d S) {t u : A} (l : A)
    (h1 : (switched c d S).Adj (x + l) (x + l + t))
    (h2 : (switched d c S).Adj (y + l) (y + l + u)) : Splits c d x t y u := by
  have conn : ∀ {C : SimpleGraph A}, C.Connected → (C.comap (· + l)).Connected := fun {C} hC =>
    (SimpleGraph.Iso.comap (Equiv.addRight l) C).connected_iff.2 hC
  have deg : ∀ {C : SimpleGraph A}, (∀ v, (C.neighborSet v).encard = 2) →
      ∀ v, ((C.comap (· + l)).neighborSet v).encard = 2 := fun {C} hC v => by
    rw [← hC (v + l), ← (Equiv.addRight l).injective.encard_image]
    congr 1
    ext w
    simp only [mem_neighborSet, comap_adj, Set.mem_image, Equiv.coe_addRight]
    exact ⟨fun ⟨z, h, e⟩ => e ▸ h, fun h => ⟨w - l, by simpa using h, by simp⟩⟩
  refine ⟨(switched c d S).comap (· + l), (switched d c S).comap (· + l), ⟨?_, ?_⟩,
    ⟨deg (encard_neighborSet st h.1), deg (encard_neighborSet st.symm h.1.symm)⟩,
    ⟨conn h.2.1, conn h.2.2⟩, ?_, ?_⟩
  · exact disjoint_left.2 fun v w => disjoint_left.1 (disjoint_switched st) _ _
  · ext v w
    have := congrArg (fun K : SimpleGraph A => K.Adj (v + l) (w + l)) (sup_switched (S := S) st)
    simpa [circulantGraph_adj] using this
  · rwa [comap_adj, add_right_comm]
  · rwa [comap_adj, add_right_comm]

theorem adj_of_not_cut (st : Steps c d) (h : ¬ Cut d S x) : (switched c d S).Adj x (x + c) :=
  adj_left st (fun h' => h (Or.inl h')) fun h' => h (Or.inr h')

/-- What a pattern gives. -/
theorem splits_of_pattern [Finite A] (st : Steps c d)
    (h : ∃ S e, Open c d S e ∨ Wrapped c d S e) :
    (∀ x y, Splits c d x c y d) ∧ (∀ x y, x ≠ y → Splits c d x c y c) ∧
      ∀ x y, x ≠ y → Splits c d x d y d := by
  obtain ⟨S, e, h⟩ := h
  have good : IsGood c d S := h.elim (·.good) (·.good)
  have inj := h.elim (·.inj) (·.inj)
  have free : ∀ g, ∃ x, ¬ Cut d S x ∧ ¬ Cut c S (x + g) :=
    fun g => h.elim (·.exists_free st g) (·.exists_free st g)
  have per : ∀ g ≠ 0, ∃ x, Cut d S x ∧ ¬ Cut d S (x + g) :=
    fun g hg => h.elim (·.not_periodic st hg) (·.not_periodic hg)
  refine ⟨fun x y => ?_, fun x y hxy => ?_, fun x y hxy => ?_⟩
  · obtain ⟨z, h1, h2⟩ := free (y - x)
    refine splits_of_move st good (z - x) ?_ ?_
    · rw [add_sub_cancel]; exact adj_of_not_cut st h1
    · rw [show y + (z - x) = z + (y - x) by abel]; exact adj_of_not_cut st.symm h2
  · obtain ⟨z, h1, h2⟩ := per (x - y) (sub_ne_zero.2 hxy)
    refine splits_of_move st good (z - y) ?_ ?_
    · rw [show x + (z - y) = z + (x - y) by abel]; exact adj_of_not_cut st h2
    · rw [add_sub_cancel]; exact adj_right st.symm h1
  · obtain ⟨z, h1, h2⟩ := not_periodic_right st inj (per (y - x) (sub_ne_zero.2 hxy.symm))
    refine splits_of_move st good (z - x) ?_ ?_
    · rw [add_sub_cancel]; exact adj_right st h1
    · rw [show y + (z - x) = z + (y - x) by abel]; exact adj_of_not_cut st.symm h2

/-- Reading the step `d` backwards. -/
theorem Splits.neg {t u : A} (h : Splits c (-d) x t y u) : Splits c d x t y u := by
  obtain ⟨C, D, ⟨h1, h2⟩, h3⟩ := h
  refine ⟨C, D, ⟨h1, ?_⟩, h3⟩
  rw [h2]
  ext v w
  simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff, eq_neg_iff_add_eq_zero,
    ← sub_eq_zero (a := v - w) (b := d), ← sub_eq_zero (a := w - v) (b := d)]
  rw [show v - w + d = -(w - v - d) by abel, show w - v + d = -(v - w - d) by abel, neg_eq_zero,
    neg_eq_zero]
  tauto

/-- The same for the chosen edge. -/
theorem Splits.right_neg {t : A} (h : Splits c d x t (y + d) (-d)) : Splits c d x t y d :=
  let ⟨C, D, h1, h2, h3, h4, h5⟩ := h
  ⟨C, D, h1, h2, h3, h4, by rw [add_neg_cancel_right] at h5; exact h5.symm⟩

/-- **Two chosen edges**, when one of the steps does not generate the group by itself. -/
theorem splits_of_not_plain [Finite A] (st : Steps c d) (gen : AddSubgroup.closure {c, d} = ⊤)
    (np : ¬ (AddSubgroup.zmultiples c = ⊤ ∧ AddSubgroup.zmultiples d = ⊤)) :
    (∀ x y, Splits c d x c y d) ∧ (∀ x y, x ≠ y → Splits c d x c y c) ∧
      ∀ x y, x ≠ y → Splits c d x d y d := by
  -- from a layout with two columns at least
  have key : ∀ {c d : A}, Steps c d → ∀ {L c' : ℤ} {H : ℕ}, Grid c d L H c' →
      Int.gcd c' L ≤ H + 1 → 1 ≤ H → (∀ x y, Splits c d x c y d) ∧
        (∀ x y, x ≠ y → Splits c d x c y c) ∧ ∀ x y, x ≠ y → Splits c d x d y d := by
    intro c d st L c' H G h1 h2
    rcases G.exists_pattern st h1 h2 with h | h
    · exact splits_of_pattern st h
    · obtain ⟨k1, k2, k3⟩ := splits_of_pattern st.neg h
      exact ⟨fun x y => (k1 _ _).neg.right_neg, fun x y h => (k2 x y h).neg, fun x y h =>
        ((k3 (x + d) (y + d) (by simpa using h)).neg.right_neg.symm.right_neg).symm⟩
  have gen' : AddSubgroup.closure {d, c} = ⊤ := by rw [Set.pair_comm]; exact gen
  obtain ⟨L, H, c', G, i1⟩ := exists_grid_index st gen
  obtain ⟨L', H', c'', G', i2⟩ := exists_grid_index st.symm gen'
  have top : ∀ K : AddSubgroup A, K.index = 1 → K = ⊤ := fun K => AddSubgroup.index_eq_one.1
  have d1 := Nat.le_of_dvd (by omega) (G.gcd_dvd G')
  have d2 := Nat.le_of_dvd (by omega) (G'.gcd_dvd G)
  by_cases h : 1 ≤ H ∧ Int.gcd c' L ≤ H + 1
  · exact key st G h.2 h.1
  · obtain ⟨k1, k2, k3⟩ := key st.symm G' (by omega) (by
      by_contra h'
      have e2 := top _ (by rw [i2]; omega)
      have : H ≠ 0 := fun h0 => np ⟨top _ (by rw [i1]; omega), e2⟩
      omega)
    exact ⟨fun x y => (k1 y x).swap.symm, fun x y h => (k3 x y h).swap,
      fun x y h => (k2 x y h).swap⟩

/-- **Two chosen edges**, one of each step. -/
theorem splits_cross [Finite A] (st : Steps c d) (gen : AddSubgroup.closure {c, d} = ⊤) (x y : A) :
    Splits c d x c y d := by
  by_cases np : AddSubgroup.zmultiples c = ⊤ ∧ AddSubgroup.zmultiples d = ⊤
  · have conn : ∀ {c d : A}, Steps c d → AddSubgroup.zmultiples c = ⊤ →
        (switched c d ∅).Connected := by
      intro c d st h
      refine (connected_iff _).2 ⟨fun v w => ?_, ⟨0⟩⟩
      have step : ∀ v, (switched c d ∅).Reachable v (v + c) :=
        fun v => (adj_left st (by simp) (by simp)).reachable
      have many : ∀ n : ℕ, ∀ v, (switched c d ∅).Reachable v (v + n • c) := fun n => by
        induction n with
        | zero => intro v; simp
        | succ n ih => intro v; rw [succ_nsmul, ← add_assoc]; exact (ih v).trans (step _)
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (h ▸ AddSubgroup.mem_top (w - v))
      obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
      · have := many m v
        rwa [← natCast_zsmul, hn, add_sub_cancel] at this
      · have := (many m w).symm
        rwa [show w + m • c = v by
          rw [← natCast_zsmul, ← neg_neg ((m : ℤ) • c), ← neg_smul, hn]; abel] at this
    exact splits_of_move st (S := ∅) ⟨fun x hx => absurd hx (by simp), conn st np.1,
      conn st.symm np.2⟩ 0 (adj_left st (by simp) (by simp)) (adj_left st.symm (by simp) (by simp))
  · exact (splits_of_not_plain st gen np).1 x y

end ColourSwitch
