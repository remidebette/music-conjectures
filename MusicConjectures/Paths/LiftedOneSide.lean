module

public import MusicConjectures.Paths.LiftedSwitchGroup

/-!
# Only one of the three steps changes side

A finite commutative group with a homomorphism to `ZMod 2` that sends the step `s` to 1 and the
steps `r`, `t` to 0.

* `exists_next`, `exists_side`: a tour modulo `s` with an even shift has a map to the next place,
  the other way one step `s` higher, and its graph has two sides that `s` exchanges too.
* `isHamiltonDecomposableInto_of_side`: the classes are laid out in lines of the step `r`, with one
  square switched between each line and the next and none between the last and the first
  (`FourNeighbours.lean`). The tour that has the colour of `t` crosses from the last line to the
  first at each place of the line. At two places next to each other it crosses the same way: this
  is clear when the line has odd length. When it has even length, there is a place that no switch
  touches, and `(H + 1) t` is an odd multiple of `r` modulo `s`, so the directions cannot alternate.
  One square at a single height (`LiftedSwitchGroup.lean`) then leaves three closed tours.
* **`isHamiltonDecomposableInto_of_one_side`**: `r`, `-r`, `t`, `-t` are different modulo `s`, whose
  multiples have even index, 6 or more. The subgroup of `s, t` has odd index, not larger than that
  of `s, r`, which is at least 2. Then the graph of the three steps splits into three Hamilton
  cycles.

This is a case of E. E. Westlund, Discrete Math. 331 (2014) 117–132, Theorem 3.4 p. 119, when the
index is 8 or more; the proof is ours.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph ColourSwitch

universe v

variable {A : Type v} [AddCommGroup A] {s r t : A} {m d : ℕ} {c c' : ℤ} {p q : ℤ → A}

/-- Two readings of a place of a tour with an even shift. -/
theorem Tour.even_of_eq (T : Tour s m d p c) (hm : m % 2 = 0) (hc : c % 2 = 0) {i y i' y' : ℤ}
    (h : pt s p i y = pt s p i' y') : (d : ℤ) ∣ i - i' ∧ (2 : ℤ) ∣ y - y' := by
  refine ⟨T.inj h, ?_⟩
  obtain ⟨n, hn⟩ := T.inj h
  obtain rfl : i = i' + n * d := by linarith
  rw [T.pt_shift, T.pt_eq] at h
  have h1 := (show (2 : ℤ) ∣ m by omega).trans h
  have h2 : (2 : ℤ) ∣ n * c := (show (2 : ℤ) ∣ c by omega).mul_left n
  omega

/-- The sides of the graph of a tour of even length with an even shift. -/
theorem exists_side (T : Tour s m d p c) (hd3 : 3 ≤ d) (hd : d % 2 = 0) (hm : m % 2 = 0)
    (hc : c % 2 = 0) : ∃ F : A → ZMod 2, (∀ x, F (x + s) = F x + 1) ∧
      ∀ x y, (graph s p).Adj x y → F y = F x + 1 := by
  choose i y h using T.surj
  have key : ∀ i' y', (i (pt s p i' y') : ZMod 2) + y (pt s p i' y') = i' + y' := fun i' y' => by
    obtain ⟨h1, h2⟩ := T.even_of_eq hm hc (h (pt s p i' y'))
    have h3 := (show (2 : ℤ) ∣ d by omega).trans h1
    rw [← sub_eq_zero]
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd
      (i (pt s p i' y') + y (pt s p i' y') - (i' + y')) 2).2 (by push_cast; omega)
    push_cast at this
    exact this
  have o1 : (1 : ZMod 2) + 1 = 0 := by decide
  refine ⟨fun x => i x + y x, fun x => ?_, fun x x' a => ?_⟩
  · obtain ⟨j, z, rfl⟩ := T.surj x
    simp only [pt_add, key]
    push_cast; ring
  · obtain ⟨j, z, rfl⟩ := T.surj x
    rw [graph_adj T hd3] at a
    rcases a with rfl | rfl <;> simp only [key] <;> push_cast
    · ring
    · linear_combination -o1

/-- The next place along a tour with an even shift, the other way at odd heights. -/
theorem exists_next (T : Tour s m d q c) (hd3 : 3 ≤ d) (hm : m % 2 = 0) (hc : c % 2 = 0) :
    ∃ f : A → A, (∀ x, (graph s q).Adj x (f x)) ∧ (∀ x, f (f x) ≠ x) ∧
      (∀ x, f (f x + s) = x + s) ∧ ∀ x y, (graph s q).Adj x y → f x = y ∨ f y = x := by
  choose i y h using T.surj
  let f : A → A := fun x => pt s q (i x + if y x % 2 = 0 then 1 else -1) (y x)
  have key : ∀ i' y', f (pt s q i' y') = pt s q (i' + if y' % 2 = 0 then 1 else -1) y' :=
    fun i' y' => by
      have h1 := h (pt s q i' y')
      obtain ⟨-, h2⟩ := T.even_of_eq hm hc h1
      have h3 : (y (pt s q i' y') % 2 = 0) ↔ y' % 2 = 0 := by omega
      simp only [f, h3]
      exact (T.pt_move h1 _).symm
  refine ⟨f, fun x => ?_, fun x => ?_, fun x => ?_, fun x x' a => ?_⟩ <;>
    obtain ⟨j, z, rfl⟩ := T.surj x
  · rw [key, graph_adj T hd3]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [key j z, key]
    split_ifs <;> rw [add_assoc] <;>
      exact T.pt_ne hd3 _ _ _ (by omega) (by omega) (by omega)
  · rw [key, pt_add, key, pt_add]
    congr 1
    split_ifs <;> omega
  · rw [graph_adj T hd3] at a
    rcases a with rfl | rfl <;> rw [key, key] <;> split_ifs
    · exact Or.inl rfl
    · exact Or.inr (by congr 1; ring)
    · exact Or.inr (by congr 1; ring)
    · exact Or.inl rfl

/-- Along the first line and the second, the sides of the first tour are opposite. -/
theorem side_across {L a b : ℤ} (hL : 0 < L) {D : ℤ → ZMod 2} (per : ∀ j, D (j + L) = D j)
    (h0 : D a = 0) (h1 : D (a + 1) = 0)
    (step : ∀ j, ¬ L ∣ j - a → ¬ L ∣ j - b → D (j + 1) = D j) (j : ℤ) : D j = 0 := by
  have pd : ∀ {x y : ℤ}, L ∣ x - y → D x = D y := fun h => SwitchedTorus.periodic_of_dvd per h
  have st : ∀ j, ¬ L ∣ j - b → D (j + 1) = D j := fun j h => by
    by_cases h' : L ∣ j - a
    · rw [pd h', pd (y := a + 1) (by rwa [add_sub_add_right_eq_sub]), h0, h1]
    · exact step j h' h
  have run : ∀ n : ℕ, (n : ℤ) < L → D (b + 1 + n) = D (b + 1) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← ih (by push_cast at hn; omega)]
      push_cast
      rw [← add_assoc]
      refine st _ fun h => ?_
      have := Int.le_of_dvd (by omega) h
      push_cast at hn; omega
  have all : ∀ j, D j = D (b + 1) := fun j => by
    have e1 := Int.emod_nonneg (j - (b + 1)) hL.ne'
    have e2 := Int.emod_lt_of_pos (j - (b + 1)) hL
    rw [← run ((j - (b + 1)) % L).toNat (by omega), Int.toNat_of_nonneg e1]
    refine pd ?_
    have := Int.dvd_self_sub_emod (x := j - (b + 1)) (m := L)
    convert this using 1; ring
  rw [all, ← all a, h0]

/-- A property of the whole numbers that alternates. -/
theorem alternate {B : ℤ → Prop} (alt : ∀ j, B (j + 1) ↔ ¬ B j) (n j : ℤ) (hn : n % 2 = 1) :
    B (j + n) ↔ ¬ B j := by
  have nat : ∀ (n : ℕ) j, (B (j + n) ↔ (n % 2 = 0 ↔ B j)) := by
    intro n
    induction n with
    | zero => intro j; simp
    | succ n ih =>
      intro j
      push_cast
      rw [← add_assoc, alt, ih]
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · have : (n + 1) % 2 = 1 := by omega
        simp [h, this]
      · have : (n + 1) % 2 = 0 := by omega
        simp [h, this]
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [nat, show k % 2 = 1 by omega]; simp
  · have := nat k (j + -(k : ℤ))
    rw [neg_add_cancel_right, show k % 2 = 1 by omega] at this
    rw [this]; simp

section crossings

variable {f : A → A}

/-- When the second tour passes two sides of a square the same way, the other two sides belong to
the first. -/
theorem first_edges (hG : graph s p ⊔ graph s q = circulantGraph {r, t})
    (fq : ∀ x y, (graph s q).Adj x y → f x = y ∨ f y = x) (fi : ∀ {x y}, f x = f y → x = y)
    (hr : r + r ∉ AddSubgroup.zmultiples s) (h1 : r - t ∉ AddSubgroup.zmultiples s)
    (h2 : r + t ∉ AddSubgroup.zmultiples s) {v : A}
    (f₁ : f v = v + t) (f₂ : f (v + r) = v + r + t) :
    (graph s p).Adj v (v + r) ∧ (graph s p).Adj (v + t) (v + t + r) := by
  have rnt : r ≠ t := fun h => h1 (by rw [h, sub_self]; exact zero_mem _)
  have rt : ∀ x : A, x ≠ x + t + r := fun x h => h2 (by
    rw [show r + t = 0 by rw [add_comm]; simpa [add_assoc] using h.symm]; exact zero_mem _)
  have r0 : r ≠ 0 := fun h => hr (by rw [h, add_zero]; exact zero_mem _)
  have inP : ∀ x, ¬ (graph s q).Adj x (x + r) → (graph s p).Adj x (x + r) := fun x h => by
    have : (circulantGraph {r, t}).Adj x (x + r) := by simp [circulantGraph_adj, r0]
    rw [← hG, sup_adj] at this
    exact this.resolve_right h
  refine ⟨inP _ fun h => ?_, inP _ fun h => ?_⟩ <;> rcases fq _ _ h with h | h
  · exact rnt (add_left_cancel (h.symm.trans f₁))
  · rw [f₂, add_right_comm] at h; exact rt v h.symm
  · rw [add_right_comm, ← f₂] at h
    exact rnt (add_left_cancel (fi h)).symm
  · have := fi (h.trans f₁.symm)
    exact rt v this.symm

/-- **Two crossings the same way.** The second tour goes from `v` to `v + t` and from `v + r` to
`v + r + t`, and after one of the two it changes side for the first tour. -/
theorem isHamiltonDecomposableInto_of_crossings [Finite A] (T : Tour s m d p c)
    (T' : Tour s m d q c') (hd : d % 2 = 0) (hd6 : 6 ≤ d) (hm : m % 2 = 0) (h4 : 4 ≤ m)
    (D : Disjoint (graph s p) (graph s q)) (hG : graph s p ⊔ graph s q = circulantGraph {r, t})
    (hr : r + r ∉ AddSubgroup.zmultiples s) (ht : t + t ∉ AddSubgroup.zmultiples s)
    (h1 : r - t ∉ AddSubgroup.zmultiples s) (h2 : r + t ∉ AddSubgroup.zmultiples s)
    (ec : c % 2 = 0) (ec' : c' % 2 = 0) {F : A → ZMod 2} (Fs : ∀ x, F (x + s) = F x + 1)
    (Fp : ∀ x y, (graph s p).Adj x y → F y = F x + 1)
    (fa : ∀ x, (graph s q).Adj x (f x)) (ff : ∀ x, f (f x) ≠ x) (fs : ∀ x, f (f x + s) = x + s)
    (fq : ∀ x y, (graph s q).Adj x y → f x = y ∨ f y = x) (fi : ∀ {x y}, f x = f y → x = y)
    {v : A} (f₁ : f v = v + t) (f₂ : f (v + r) = v + r + t)
    (Fv : F (f (v + t)) = F (v + t) + 1 ∨ F (f (v + r + t)) = F (v + r + t) + 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  obtain ⟨b₁, b₂⟩ := first_edges hG fq fi hr h1 h2 f₁ f₂
  rw [show ({s, r, t} : Set A) = {s, t, r} by rw [Set.pair_comm r t]]
  rw [Set.pair_comm r t] at hG
  have ht1 : t - r ∉ AddSubgroup.zmultiples s := fun h => h1 (by
    have := neg_mem h; rwa [neg_sub] at this)
  have ht2 : t + r ∉ AddSubgroup.zmultiples s := by rwa [add_comm]
  rcases Fv with Fv | Fv
  · exact isHamiltonDecomposableInto_of_next T T' hd hd6 hm h4 D hG ht hr ht1 ht2 ec ec' Fs Fp fa
      ff fs f₁ f₂ b₁ (by rwa [add_right_comm] at b₂) Fv
  · -- the square is read from its other side
    have flip : ∀ x y : A, x - y = -r ↔ y - x = r := fun x y => by rw [← neg_sub, neg_inj]
    have e : circulantGraph {s, t, r} = circulantGraph {s, t, -r} := by
      ext x y
      simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff, flip]
      tauto
    have e2 : circulantGraph {t, r} = circulantGraph {t, -r} := by
      ext x y
      simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff, flip]
      tauto
    have e3 : v + r + -r = v := by abel
    have e4 : v + r + -r + t = v + t := by abel
    have e5 : v + r + t = v + t + r := by abel
    rw [e]
    exact isHamiltonDecomposableInto_of_next T T' hd hd6 hm h4 D (hG.trans e2)
      ht (fun h => hr (by have := neg_mem h; convert this using 1; abel)) (by rwa [sub_neg_eq_add])
      (by rwa [← sub_eq_add_neg]) ec ec' Fs Fp fa ff fs (v := v + r) f₂
      (by rw [e3]; exact f₁) (by rw [e3]; exact b₁.symm) (by rw [e4, e5]; exact b₂.symm) Fv

end crossings

/-- **One switch between each line and the next, none between the last and the first.** -/
theorem isHamiltonDecomposableInto_of_side [Finite A]
    (hm : addOrderOf s % 2 = 0) (h4 : 4 ≤ addOrderOf s)
    (hd : (AddSubgroup.zmultiples s).index % 2 = 0) (hd6 : 6 ≤ (AddSubgroup.zmultiples s).index)
    (hr : r + r ∉ AddSubgroup.zmultiples s) (ht : t + t ∉ AddSubgroup.zmultiples s)
    (h1 : r - t ∉ AddSubgroup.zmultiples s) (h2 : r + t ∉ AddSubgroup.zmultiples s)
    (φ : A →+ ZMod 2) (φs : φ s = 1) (φr : φ r = 0) (φt : φ t = 0) {L c : ℤ} {H : ℕ} {w : ℕ → ℤ}
    (G : Grid (cls s r) (cls s t) L H c) (good : Grid.GoodAt (cls s r) (cls s t) H w)
    (H1 : 1 ≤ H) (odd : L % 2 = 1 ∨ c % 2 = 1 ∧ ∃ u, ∀ i < H, ¬ L ∣ u - w i ∧ ¬ L ∣ u - (w i + 1)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have c0 : ∀ {x : A}, cls s x = 0 → x ∈ AddSubgroup.zmultiples s := fun {x} =>
    (QuotientAddGroup.eq_zero_iff x).1
  have st : Steps (cls s r) (cls s t) := ⟨fun h => hr (c0 h), fun h => ht (c0 h),
    fun h => h1 (c0 (sub_eq_zero.2 h)), fun h => h2 (c0 h)⟩
  have L3 := G.three_le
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
    (by omega) rfl st (key (e' ▸ le_sup_left) (encard_neighborSet st V) C₁)
    (key (e' ▸ le_sup_right) (encard_neighborSet st.symm V.symm) C₂) (disjoint_switched st) e'
  have mem : ∀ {i j}, i ≤ H → (place (cls s r) (cls s t) i j ∈ S ↔ i < H ∧ L ∣ j - w i) :=
    fun hi => G.mem_corners (by omega) hi
  -- `s` alone changes side: the shifts are even
  have flat : ∀ x y, (circulantGraph {r, t}).Adj x y → φ y = φ x := by
    intro x y h
    rw [circulantGraph_adj] at h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h.2 with (h | h) | (h | h) <;> have h := congrArg φ h <;> rw [map_sub] at h
    exacts [(sub_eq_zero.1 (h.trans φr)).symm, (sub_eq_zero.1 (h.trans φt)).symm,
      sub_eq_zero.1 (h.trans φr), sub_eq_zero.1 (h.trans φt)]
  have φsm : ∀ y : ℤ, φ (y • s) = y := fun y => by rw [map_zsmul, φs, zsmul_one]
  have cast : ∀ {y : ℤ}, (y : ZMod 2) = 0 → y % 2 = 0 := fun h => by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h; omega
  have even : ∀ {p : ℤ → A} {c : ℤ}, Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index p c →
      graph s p ≤ circulantGraph {r, t} → c % 2 = 0 := by
    intro p c T h
    have nat : ∀ n : ℕ, φ (p n) = φ (p 0) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have := flat _ _ (h ((graph_adj T (by omega) (i := n) (y := 0)).2 (Or.inl rfl)))
        simp only [pt, zero_smul, add_zero] at this
        push_cast; rw [this, ih]
    have e := nat (AddSubgroup.zmultiples s).index
    rw [show (((AddSubgroup.zmultiples s).index : ℕ) : ℤ) = 0 + (AddSubgroup.zmultiples s).index by
      ring, T.shift, map_add, φsm, add_eq_left] at e
    exact cast e
  have lp : graph s p ≤ circulantGraph {r, t} := hG ▸ le_sup_left
  have lq : graph s q ≤ circulantGraph {r, t} := hG ▸ le_sup_right
  obtain ⟨f, fa, ff, fs, fq⟩ := exists_next T' (by omega) hm (even T' lq)
  obtain ⟨F, Fs, Fp⟩ := exists_side T (by omega) hd hm (even T lp)
  have fi : ∀ {x y}, f x = f y → x = y := fun {x y} h => by
    have := fs x
    rw [h, fs] at this
    exact (add_right_cancel this).symm
  -- the places of the lines
  let P : ℕ → ℤ → A := fun i j => i • t + j • r
  have cP : ∀ i j (y : ℤ), cls s (P i j + y • s) = place (cls s r) (cls s t) i j := fun i j y =>
    (cls_eq.2 ⟨-y, by module⟩ : cls s (P i j + y • s) = cls s (P i j)).trans rfl
  have cP0 : ∀ i j, cls s (P i j) = place (cls s r) (cls s t) i j := fun i j => by
    simpa using cP i j 0
  have Pr : ∀ i j, P i j + r = P i (j + 1) := fun i j => by simp only [P]; module
  have Pt : ∀ i j, P i j + t = P (i + 1) j := fun i j => by simp only [P]; module
  obtain ⟨la, hla⟩ : ∃ la : ℤ, L • r = la • s := by
    obtain ⟨y, hy⟩ := c0 (x := L • r) G.period
    exact ⟨y, hy.symm⟩
  obtain ⟨lb, hlb⟩ : ∃ lb : ℤ, (H + 1) • t = c • r + lb • s := by
    obtain ⟨y, hy⟩ := c0 (x := (H + 1) • t - c • r) (sub_eq_zero.2 G.wrap)
    exact ⟨y, by rw [show y • s = _ from hy]; abel⟩
  have ela : la % 2 = 0 := cast (by rw [← φsm, ← hla, map_zsmul, φr, smul_zero])
  have elb : lb % 2 = 0 := cast (by
    have := congrArg φ hlb
    rw [map_add, map_nsmul, map_zsmul, φr, φt, φsm, smul_zero, smul_zero, zero_add] at this
    exact this.symm)
  have PL : ∀ i j, P i (j + L) = P i j + la • s := fun i j => by
    simp only [P, add_smul, hla]; abel
  have PH : ∀ j, P H j + t = P 0 (j + c) + lb • s := fun j => by
    rw [Pt]; simp only [P, hlb, add_smul]; rw [zero_smul]; abel
  -- the edges
  have r0 : r ≠ 0 := fun h => hr (by rw [h, add_zero]; exact zero_mem _)
  have t0 : t ≠ 0 := fun h => ht (by rw [h, add_zero]; exact zero_mem _)
  have t2 : ∀ x : A, x ≠ x + t + t := fun x h => ht (by
    rw [show t + t = 0 by simpa [add_assoc] using h.symm]; exact zero_mem _)
  have ar : ∀ x, (circulantGraph {r, t}).Adj x (x + r) := fun x => by
    simp [circulantGraph_adj, r0]
  have at' : ∀ x, (circulantGraph {r, t}).Adj x (x + t) := fun x => by
    simp [circulantGraph_adj, t0]
  have sub_r : ∀ i j, place (cls s r) (cls s t) i j - cls s r = place (cls s r) (cls s t) i (j - 1) :=
    fun i j => Grid.place_sub_left i j
  -- the second tour goes along `t` outside the switched squares
  have qt : ∀ {i j} (y : ℤ), i ≤ H → (i < H → ¬ L ∣ j - w i ∧ ¬ L ∣ j - (w i + 1)) →
      (graph s q).Adj (P i j + y • s) (P i j + y • s + t) := fun {i j} y hi h => by
    refine (eq _ _).2 ⟨at' _, adj_left st.symm ?_ ?_⟩
    · rw [cP, mem hi]; exact fun h' => (h h'.1).1 h'.2
    · rw [cP, sub_r, mem hi]
      exact fun h' => (h h'.1).2 (by rw [← sub_sub, sub_right_comm]; exact h'.2)
  have go : ∀ {x}, f x = x + t → (graph s q).Adj (x + t) (x + t + t) → f (x + t) = x + t + t :=
    fun {x} h a => (fq _ _ a).resolve_right fun h' => t2 x (fi (h.trans h'.symm))
  -- the sides of the first tour, on the first line and the second
  have cross : ∀ j, F (P 1 j) = F (P 0 j) + 1 := by
    have green : ∀ {i j}, i ≤ H → ¬ (i < H ∧ L ∣ j - w i) →
        cls s (P i j) - cls s t ∉ S → F (P i (j + 1)) = F (P i j) + 1 := fun {i j} hi a b => by
      rw [← Pr]
      exact Fp _ _ ((ep _ _).2 ⟨ar _, adj_left st (by rwa [cP0, mem hi]) b⟩)
    have rung : ∀ {j}, (P 0 j ∈ {x : A | cls s x ∈ S} ∨ cls s (P 0 j) - cls s r ∈ S) →
        F (P 1 j) = F (P 0 j) + 1 := fun {j} a => by
      have e : P 1 j = P 0 j + t := (Pt 0 j).symm
      rw [e]
      exact Fp _ _ ((ep _ _).2 ⟨at' _, adj_right st a⟩)
    have o1 : (1 : ZMod 2) + 1 = 0 := by decide
    have all := side_across (L := L) (a := w 0) (b := w 1) (by omega)
      (D := fun j => F (P 1 j) + F (P 0 j) + 1) (fun j => ?_) ?_ ?_ fun j a b => ?_
    · intro j
      have := all j
      linear_combination this - F (P 0 j) * o1 - o1
    · simp only [PL, side_add Fs]
      have : (la : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (by omega)
      rw [this, add_zero, add_zero]
    · have := rung (j := w 0) (Or.inl (show cls s (P 0 (w 0)) ∈ S by
        rw [cP0, mem (by omega)]; exact ⟨by omega, by simp⟩))
      simp only [this]
      linear_combination F (P 0 (w 0)) * o1 + o1
    · have := rung (j := w 0 + 1) (Or.inr (by
        rw [cP0, sub_r, mem (by omega)]; exact ⟨by omega, by simp⟩))
      simp only [this]
      linear_combination F (P 0 (w 0 + 1)) * o1 + o1
    · have g0 := green (i := 0) (j := j) (by omega) (fun h => a h.2) (by
        obtain ⟨n, hn⟩ : ∃ n, H = n := ⟨_, rfl⟩
        rw [cP0, G.place_zero_sub, mem le_rfl]; omega)
      have g1 := green (i := 1) (j := j) (by omega) (fun h => b h.2) (by
        rw [cP0, show (1 : ℕ) = 0 + 1 from rfl, Grid.place_sub_right, mem (by omega)]
        exact fun h => a h.2)
      simp only [g0, g1]
      linear_combination o1
  -- two crossings next to each other, the same way
  let B : ℤ → Prop := fun j => f (P H j) = P H j + t
  have wrap : ∀ j (y : ℤ), (graph s q).Adj (P H j + y • s) (P H j + y • s + t) := fun j y =>
    qt y le_rfl fun h => absurd h (lt_irrefl _)
  have up : ∀ j (y : ℤ), f (P H j) = P H j + t → y % 2 = 0 → f (P H j + y • s) = P H j + y • s + t :=
    fun j y h hy => by rw [next_even fs _ _ hy, h]; abel
  have nB : ∀ j, ¬ B j → f (P H j + s) = P H j + s + t := fun j h => by
    have a := wrap j 0
    rw [zero_smul, add_zero] at a
    have := (fq _ _ a).resolve_left h
    have h3 := fs (P H j + t)
    rw [this] at h3
    rw [h3]; abel
  have Bs : ∀ j, f (P H j + s) = P H j + s + t → ¬ B j := fun j h h' => by
    have h3 := fs (P H j)
    rw [show f (P H j) = _ from h', show P H j + t + s = P H j + s + t by abel, ← h] at h3
    exact ff _ h3
  obtain ⟨j, hj⟩ : ∃ j, B j ↔ B (j + 1) := by
    by_contra hne
    push Not at hne
    have alt : ∀ j, B (j + 1) ↔ ¬ B j := fun j => by
      have := hne j
      tauto
    have int := fun n j => alternate alt n j
    rcases odd with oL | ⟨oc, u, hu⟩
    · refine iff_not_self ((Iff.symm ?_).trans (int L 0 oL))
      have e := PL H 0
      have e2 := next_even fs (P H 0) la ela
      have : B (0 + L) ↔ B 0 := by
        simp only [B, e, e2]
        rw [add_right_comm (P H 0) (la • s) t, add_left_inj]
      exact this
    · -- a place that no switch touches
      have climb : ∀ y : ℤ, f (P H (u - c) + y • s) = P H (u - c) + y • s + t →
          f (P H u + (y + lb) • s) = P H u + (y + lb) • s + t := by
        intro y h
        have start : P H (u - c) + y • s + t = P 0 u + (y + lb) • s := by
          rw [add_right_comm, PH, sub_add_cancel, add_smul]; abel
        have all : ∀ i ≤ H, f (P i u + (y + lb) • s) = P i u + (y + lb) • s + t := by
          intro i
          induction i with
          | zero =>
            intro _
            have a := qt (i := 0) (j := u) (y + lb) (by omega) fun h => hu 0 h
            rw [← start] at a ⊢
            exact go h a
          | succ i ih =>
            intro hi
            have a := qt (i := i + 1) (j := u) (y + lb) hi fun h => hu _ h
            rw [show P (i + 1) u + (y + lb) • s = P i u + (y + lb) • s + t by
              rw [← Pt]; abel] at a ⊢
            exact go (ih (by omega)) a
        exact all H le_rfl
      have h3 := int c (u - c) oc
      rw [sub_add_cancel] at h3
      by_cases h : B (u - c)
      · have h4 := climb 0 (by rw [zero_smul, add_zero]; exact h)
        rw [zero_add, next_even fs _ _ elb, add_right_comm (P H u), add_left_inj] at h4
        exact h3.1 h4 h
      · have h4 := climb 1 (by rw [one_smul]; exact nB _ h)
        rw [add_smul, one_smul, ← add_assoc, next_even fs _ _ elb, add_right_comm (P H u + s),
          add_left_inj] at h4
        exact Bs _ h4 (h3.2 h)
  obtain ⟨y, f₁, f₂⟩ : ∃ y : ℤ, f (P H j + y • s) = P H j + y • s + t ∧
      f (P H (j + 1) + y • s) = P H (j + 1) + y • s + t := by
    by_cases h : B j
    · exact ⟨0, by simpa using h, by simpa using hj.1 h⟩
    · exact ⟨1, by simpa using nB _ h, by simpa using nB _ (fun h' => h (hj.2 h'))⟩
  obtain ⟨v, hv⟩ : ∃ v, P H j + y • s = v := ⟨_, rfl⟩
  have hv' : P H (j + 1) + y • s = v + r := by rw [← hv, ← Pr]; abel
  have base : ∀ z, P H z + y • s + t = P 0 (z + c) + (lb + y) • s := fun z => by
    rw [add_right_comm, PH, add_smul]; abel
  have next : ∀ z, f (P H z + y • s) = P H z + y • s + t →
      ¬ L ∣ z + c - w 0 → ¬ L ∣ z + c - (w 0 + 1) →
        F (f (P H z + y • s + t)) = F (P H z + y • s + t) + 1 := fun z h a b => by
    have e := qt (i := 0) (j := z + c) (lb + y) (by omega) fun _ => ⟨a, b⟩
    rw [← base] at e
    rw [go h e, base, add_right_comm, Pt, zero_add, side_add Fs, side_add Fs, cross]
    ring
  have next₁ := next j f₁
  have next₂ := next (j + 1) f₂
  rw [hv] at f₁ next₁
  rw [hv'] at f₂ next₂
  have n0 : ¬ L ∣ j + c - w 0 := fun h => by
    refine disjoint_left.1 D _ _ (first_edges hG fq fi hr h1 h2 f₁ f₂).2
      ((eq _ _).2 ⟨ar _, adj_right st.symm (Or.inl ?_)⟩)
    rw [← hv, base, cP, mem (by omega)]
    exact ⟨by omega, h⟩
  refine isHamiltonDecomposableInto_of_crossings T T' hd hd6 hm h4 D hG hr ht h1 h2 (even T lp)
    (even T' lq) Fs Fp fa ff fs fq fi f₁ f₂ ?_
  by_cases n1 : L ∣ j + c - (w 0 + 1)
  · refine Or.inr (next₂ (fun h => ?_) fun h => ?_) <;>
      have := Int.le_of_dvd (by omega) (Int.dvd_sub h n1) <;> omega
  · exact Or.inl (next₁ n0 n1)

/-- A staircase that stays low leaves a place that no switch touches. -/
theorem exists_untouched {L : ℤ} {k r H : ℕ} (hH : H ≤ 2 * r + k) (hL : 4 ≤ L)
    (hk : (k : ℤ) + 1 < L) : ∃ u, ∀ i < H, ¬ L ∣ u - SwitchedTorus.word r i ∧
      ¬ L ∣ u - (SwitchedTorus.word r i + 1) := by
  refine ⟨L - 1, fun i hi => ?_⟩
  have h0 := SwitchedTorus.word_nonneg r i
  have h1 : SwitchedTorus.word r i + 1 < L - 1 := by
    simp only [SwitchedTorus.word]
    split_ifs <;> omega
  constructor <;> intro h <;> have := Int.le_of_dvd (by omega) h <;> omega

/-- The same, for the shapes of `FourNeighbours.lean` without a switch on the wrap. -/
theorem exists_untouched_of_shape {L c : ℤ} {H : ℕ} {w : ℕ → ℤ} (h : Grid.Shape L H c H w)
    (H1 : 1 ≤ H) (L3 : 3 ≤ L) (eL : L % 2 = 0) (oc : c % 2 = 1) :
    ∃ u, ∀ i < H, ¬ L ∣ u - w i ∧ ¬ L ∣ u - (w i + 1) := by
  have half : ∀ {k : ℤ}, 0 < k → k ∣ L → k < L → 2 * k ≤ L := by
    rintro k h0 ⟨n, rfl⟩ h
    have : 1 < n := by by_contra h'; nlinarith
    nlinarith
  rcases h with ⟨h, -⟩ | ⟨-, r, k, rfl, k1, kL, ⟨rfl, h⟩ | ⟨-, -, h, -⟩⟩ | ⟨h, -⟩
  · omega
  · refine exists_untouched le_rfl (by omega) ?_
    rcases h with rfl | ⟨h, h'⟩ | ⟨h, h'⟩
    · push_cast; omega
    · by_contra hk
      have e : ((k + 1 : ℕ) : ℤ) = L := by push_cast; omega
      rw [e] at h
      have := (show (2 : ℤ) ∣ L by omega).trans h
      omega
    · have := half (by omega) h' kL
      omega
  · omega
  · omega

/-- **Only the step `s` changes side**, and the subgroup of `s, t` has odd index, not larger than
that of `s, r`. -/
theorem isHamiltonDecomposableInto_of_one_side [Finite A]
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (φ : A →+ ZMod 2) (φs : φ s = 1) (φr : φ r = 0)
    (φt : φ t = 0) (s2 : s + s ≠ 0) (hd : (AddSubgroup.zmultiples s).index % 2 = 0)
    (hd6 : 6 ≤ (AddSubgroup.zmultiples s).index)
    (ot : (AddSubgroup.closure {s, t}).index % 2 = 1)
    (le : (AddSubgroup.closure {s, t}).index ≤ (AddSubgroup.closure {s, r}).index)
    (two : 2 ≤ (AddSubgroup.closure {s, r}).index)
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
  have L3 := G.three_le
  have oc : L % 2 = 0 → c % 2 = 1 := fun eL => by
    by_contra h
    have : ((2 : ℕ) : ℤ) ∣ Int.gcd c L :=
      Int.dvd_coe_gcd (by push_cast; omega) (by push_cast; omega)
    omega
  rcases Nat.mod_two_eq_zero_or_one H with eH | oH
  · rcases G.openShape st (by omega) (by omega) with ⟨w, sh, good⟩ | ⟨w, sh, good⟩
    · refine isHamiltonDecomposableInto_of_side hm h4 hd hd6 hr ht h1 h2 φ φs φr φt G good
        (by omega) ?_
      rcases Int.emod_two_eq_zero_or_one L with eL | oL
      · exact Or.inr ⟨oc eL, exists_untouched_of_shape sh (by omega) L3 eL (oc eL)⟩
      · exact Or.inl oL
    · rw [circulantGraph_neg_right (t := t)]
      refine isHamiltonDecomposableInto_of_side (t := -t) hm h4 hd hd6 hr
        (fun h => ht (by have := neg_mem h; convert this using 1; abel)) (by rwa [sub_neg_eq_add])
        (by rwa [← sub_eq_add_neg]) φ φs φr (by rw [map_neg, φt, neg_zero]) (c := -c) G.neg good
        (by omega) ?_
      rcases Int.emod_two_eq_zero_or_one L with eL | oL
      · have := oc eL
        exact Or.inr ⟨by omega, exists_untouched_of_shape sh (by omega) L3 eL (by omega)⟩
      · exact Or.inl oL
  · have good := G.good_odd st rfl og oH (by omega)
    refine isHamiltonDecomposableInto_of_side hm h4 hd hd6 hr ht h1 h2 φ φs φr φt G good
      (by omega) ?_
    rcases Int.emod_two_eq_zero_or_one L with eL | oL
    · refine Or.inr ⟨oc eL, exists_untouched (k := Int.gcd c L) (by omega) (by omega) ?_⟩
      have hgL : (Int.gcd c L : ℤ) ∣ L := Int.gcd_dvd_right ..
      obtain ⟨n, hn⟩ := hgL
      have g0 : (0 : ℤ) < Int.gcd c L := by omega
      have n1 : n ≠ 1 := by rintro rfl; omega
      have : 1 < n := by
        by_contra h'
        have : n ≤ 0 := by omega
        nlinarith
      nlinarith
    · exact Or.inl oL

end LiftedTours
