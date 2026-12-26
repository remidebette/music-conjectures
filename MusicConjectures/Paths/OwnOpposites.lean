module

public import MusicConjectures.Paths.ThreeNoteClocks

/-!
# Six neighbours, two steps equal to their own opposite

The six neighbours are `±s`, `±r`, `a` and `b`, with `2 a = 0` and `2 b = 0`. The edges of `a`
and `b` form cycles of length 4: `0`, `a`, `a + b`, `b`. A step `t` with `4 t = 0` forms the
same cycles. So, when `s` and `r` reach neither `a` nor `b`, the graph is that of three steps
`s`, `r`, `t` of another group, where `2 t` takes the place of `a + b`.

* **`isHamiltonDecomposableInto_iff_of_own_opposites`**: one graph splits into three Hamilton
  cycles if and only if the other does. `H` is the group that `s` and `r` generate, placed in
  both groups.
* `isHamiltonDecomposableInto_two_two`: `ZMod n × ZMod m × ZMod 2 × ZMod 2` with one step round
  each, `n` and `m` even, 4 or more. Here the graph is a product of three cycles, and the result
  is known in print (J. Aubert and B. Schneider, Discrete Math. 38 (1982) 7–16, Théorème Principal
  B, pp. 8–9).

`scripts/alspach_involutions.py` counts the choices.
-/

@[expose] public section

namespace OwnOpposites

open SimpleGraph

universe v

variable {H A B : Type*} [AddCommGroup H] [AddCommGroup A] [AddCommGroup B]

/-- The cycle `0`, `a`, `a + b`, `b`. -/
def corner (a b : A) : ZMod 4 → A := ![0, a, a + b, b]

/-- The place `h` of `H`, then `k` corners along the cycle of `a` and `b`. -/
def left (ι : H →+ A) (a b : A) (z : H × ZMod 4) : A := ι z.1 + corner a b z.2

/-- The place `h` of `H`, then `k` steps `t`. -/
def right (j : H × ZMod 4 →+ B) (z : H × ZMod 4) : B := j z

theorem corner_step {a b : A} (ha : a + a = 0) (hb : b + b = 0) (k : ZMod 4) :
    (corner a b (k + 1) = corner a b k + a ∧ corner a b (k - 1) = corner a b k + b) ∨
      (corner a b (k + 1) = corner a b k + b ∧ corner a b (k - 1) = corner a b k + a) := by
  have e1 : a + b + a = b := by rw [add_right_comm, ha, zero_add]
  have e2 : a + b + b = a := by rw [add_assoc, hb, add_zero]
  fin_cases k
  · exact Or.inl ⟨(zero_add a).symm, (zero_add b).symm⟩
  · exact Or.inr ⟨rfl, ha.symm⟩
  · exact Or.inl ⟨e1.symm, e2.symm⟩
  · exact Or.inr ⟨hb.symm, add_comm a b⟩

/-- The six moves on `H × ZMod 4`. -/
def moves (σ ρ : H) : Set (H × ZMod 4) :=
  {(σ, 0), (-σ, 0), (ρ, 0), (-ρ, 0), (0, 1), (0, -1)}

theorem adj_left {ι : H →+ A} {σ ρ : H} {a b : A} (ha : a + a = 0) (hb : b + b = 0)
    (z : H × ZMod 4) (y : A) : (circulantGraph {ι σ, ι ρ, a, b}).Adj (left ι a b z) y ↔
      left ι a b z ≠ y ∧ ∃ w ∈ moves σ ρ, y = left ι a b (z + w) := by
  obtain ⟨h, k⟩ := z
  have na : -a = a := neg_eq_of_add_eq_zero_left ha
  have nb : -b = b := neg_eq_of_add_eq_zero_left hb
  have key : (∃ w ∈ moves σ ρ, y = left ι a b ((h, k) + w)) ↔
      (y - left ι a b (h, k) = ι σ ∨ y - left ι a b (h, k) = -ι σ ∨ y - left ι a b (h, k) = ι ρ ∨
        y - left ι a b (h, k) = -ι ρ ∨ y - left ι a b (h, k) = a ∨ y - left ι a b (h, k) = b) := by
    simp only [moves, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
      Prod.mk_add_mk, add_zero, left, map_add, map_sub, sub_eq_iff_eq_add, ← sub_eq_add_neg]
    have g1 : ∀ x : A, x + (ι h + corner a b k) = ι h + x + corner a b k := fun x => by abel
    have g3 : ∀ x : A, ι h + (corner a b k + x) = ι h + x + corner a b k := fun x => by abel
    rcases corner_step ha hb k with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · rw [c1, c2]
      simp only [sub_eq_add_neg, g1, g3]
    · rw [c1, c2]
      simp only [sub_eq_add_neg, g1, g3]
      tauto
  rw [circulantGraph_adj, key]
  refine and_congr_right fun _ => ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have n1 : ∀ u v x : A, u - v = x ↔ v - u = -x := fun u v x => by
    rw [← neg_sub v u, neg_eq_iff_eq_neg]
  rw [n1 (left ι a b (h, k)) y, n1 (left ι a b (h, k)) y, n1 (left ι a b (h, k)) y,
    n1 (left ι a b (h, k)) y, na, nb]
  tauto

theorem adj_right {j : H × ZMod 4 →+ B} {σ ρ : H} (z : H × ZMod 4) (y : B) :
    (circulantGraph {j (σ, 0), j (ρ, 0), j (0, 1)}).Adj (j z) y ↔
      j z ≠ y ∧ ∃ w ∈ moves σ ρ, y = j (z + w) := by
  rw [circulantGraph_adj]
  refine and_congr_right fun _ => ?_
  have m1 : ((-σ, 0) : H × ZMod 4) = -(σ, 0) := by simp
  have m2 : ((-ρ, 0) : H × ZMod 4) = -(ρ, 0) := by simp
  have m3 : ((0, -1) : H × ZMod 4) = -(0, 1) := by simp
  simp only [moves, m1, m2, m3, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
    exists_eq_left, map_add, map_neg]
  have n1 : ∀ x : B, j z - y = x ↔ y = j z + -x := fun x => by
    rw [sub_eq_iff_eq_add, ← sub_eq_add_neg, eq_sub_iff_add_eq, add_comm, eq_comm]
  have n2 : ∀ x : B, y - j z = x ↔ y = j z + x := fun x => by
    rw [sub_eq_iff_eq_add, add_comm]
  simp only [n1, n2]
  tauto

/-- **Two steps equal to their own opposite are one step of order 4.** `ι` places `H` in `A`, and
`j` sends `(h, k)` to the place `h` of `H` in the other group and `k` steps `t`. -/
theorem isHamiltonDecomposableInto_iff_of_own_opposites {ι : H →+ A} {j : H × ZMod 4 →+ B}
    {σ ρ : H} {a b : A} {n : ℕ} (ha : a + a = 0) (hb : b + b = 0) (inj : Function.Injective ι)
    (na : ∀ h, ι h ≠ a) (nb : ∀ h, ι h ≠ b) (surj : Function.Surjective (left ι a b))
    (surj' : Function.Surjective j) (inj' : ∀ h, j (h, 0) = 0 → h = 0) (nt : ∀ h, j (h, 1) ≠ 0)
    (link : ∀ h, ι h = a + b ↔ j (h, 2) = 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {ι σ, ι ρ, a, b}) n ↔
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto
        (circulantGraph {j (σ, 0), j (ρ, 0), j (0, 1)}) n := by
  -- the two maps identify the same places
  have same : ∀ z z', left ι a b z = left ι a b z' ↔ j z = j z' := by
    have nt' : ∀ h, j (h, 3) ≠ 0 := fun h h' => nt (-h) (by
      have : ((-h, 1) : H × ZMod 4) = -(h, 3) := Prod.ext rfl (show (1 : ZMod 4) = -3 by decide)
      rw [this, map_neg, h', neg_zero])
    have e0 : ∀ h h' : H, (ι h = ι h') ↔ j (h - h', 0) = 0 := fun h h' =>
      ⟨fun k => by rw [inj k, sub_self]; exact map_zero j, fun k => by
        rw [sub_eq_zero.1 (inj' _ k)]⟩
    have e2 : ∀ h h' : H, (ι h = ι h' + (a + b)) ↔ j (h - h', 2) = 0 := fun h h' => by
      rw [← link, map_sub, sub_eq_iff_eq_add, add_comm (a + b)]
    have ea : ∀ h h' : H, ι h ≠ ι h' + a := fun h h' k => na (h - h') (by rw [map_sub, k]; abel)
    have eb : ∀ h h' : H, ι h ≠ ι h' + b := fun h h' k => nb (h - h') (by rw [map_sub, k]; abel)
    have na' : -a = a := neg_eq_of_add_eq_zero_left ha
    have nb' : -b = b := neg_eq_of_add_eq_zero_left hb
    rintro ⟨h, k⟩ ⟨h', k'⟩
    rw [← sub_eq_zero (a := j _), ← map_sub, Prod.mk_sub_mk]
    -- the difference of two corners
    have d : (k - k' = 0 ∧ corner a b k' - corner a b k = 0) ∨
        (k - k' = 2 ∧ corner a b k' - corner a b k = a + b) ∨ ((k - k' = 1 ∨ k - k' = 3) ∧
          (corner a b k' - corner a b k = a ∨ corner a b k' - corner a b k = b)) := by
      have t3 : a - b = a + b := by rw [sub_eq_add_neg, nb']
      have t4 : b - a = a + b := by rw [sub_eq_add_neg, na', add_comm]
      have t5 : a - (a + b) = b := by rw [← neg_sub, add_sub_cancel_left, nb']
      have t6 : b - (a + b) = a := by rw [← neg_sub, add_sub_cancel_right, na']
      have t7 : 0 - (a + b) = a + b := by rw [zero_sub, neg_add, na', nb']
      have za : 0 - a = a := by rw [zero_sub, na']
      have zb : 0 - b = b := by rw [zero_sub, nb']
      have t1 : a + b - a = b := add_sub_cancel_left a b
      have t2 : a + b - b = a := add_sub_cancel_right a b
      fin_cases k <;> fin_cases k' <;>
        first
          | exact Or.inl ⟨by decide, sub_self _⟩
          | (refine Or.inr (Or.inl ⟨by decide, ?_⟩)
             first
               | exact sub_zero _
               | exact t3
               | exact t4
               | exact t7)
          | (refine Or.inr (Or.inr ⟨by decide, ?_⟩)
             first
               | exact Or.inl (sub_zero _)
               | exact Or.inr (sub_zero _)
               | exact Or.inl za
               | exact Or.inr zb
               | exact Or.inr t1
               | exact Or.inl t2
               | exact Or.inr t5
               | exact Or.inl t6)
    have l : left ι a b (h, k) = left ι a b (h', k') ↔
        ι h = ι h' + (corner a b k' - corner a b k) := by
      simp only [left]
      rw [← add_sub_assoc, eq_sub_iff_add_eq]
    rw [l]
    rcases d with ⟨m, d⟩ | ⟨m, d⟩ | ⟨m, d⟩
    · rw [m, d, add_zero]; exact e0 h h'
    · rw [m, d]; exact e2 h h'
    · refine iff_of_false ?_ ?_
      · rcases d with d | d <;> rw [d]
        exacts [ea h h', eb h h']
      · rcases m with m | m <;> rw [m]
        exacts [nt _, nt' _]
  let f : A → B := fun x => j (Function.surjInv surj x)
  have hf : ∀ z, f (left ι a b z) = j z := fun z => (same _ _).1 (Function.surjInv_eq surj _)
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      obtain ⟨z, rfl⟩ := surj x
      obtain ⟨z', rfl⟩ := surj y
      rw [hf, hf] at h
      exact (same _ _).2 h
    · intro y
      obtain ⟨z, rfl⟩ := surj' y
      exact ⟨_, hf z⟩
  refine PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff
    ⟨Equiv.ofBijective f bij, fun {x y} => ?_⟩
  obtain ⟨z, rfl⟩ := surj x
  obtain ⟨z', rfl⟩ := surj y
  rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply, hf, hf, adj_right, adj_left ha hb]
  simp only [ne_eq, same]

/-- **`ZMod n × ZMod m × ZMod 2 × ZMod 2`, `n` and `m` even, 4 or more**, with one step round each:
three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_two_two {n m : ℕ} (hn : 4 ≤ n) (en : Even n) (hm : 4 ≤ m)
    (em : Even m) : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph ({((1, 0), 0, 0), ((0, 1), 0, 0), (0, 1, 0), (0, 0, 1)} :
        Set ((ZMod n × ZMod m) × ZMod 2 × ZMod 2))) 3 := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have : Fact (1 < m) := ⟨by omega⟩
  let ι : ZMod n × ZMod m →+ (ZMod n × ZMod m) × ZMod 2 × ZMod 2 := AddMonoidHom.inl _ _
  have key := isHamiltonDecomposableInto_iff_of_own_opposites (n := 3) (ι := ι)
    (j := AddMonoidHom.id ((ZMod n × ZMod m) × ZMod 4)) (σ := (1, 0)) (ρ := (0, 1))
    (a := (0, 1, 0)) (b := (0, 0, 1)) (by ext <;> simp; decide) (by ext <;> simp; decide)
    (fun x y h => congrArg Prod.fst h) (fun h h' => by simpa [ι] using congrArg (·.2.1) h')
    (fun h h' => by simpa [ι] using congrArg (·.2.2) h') ?_ Function.surjective_id
    (fun h h' => congrArg Prod.fst h')
    (fun h h' => absurd (congrArg Prod.snd h') (show ¬ (1 : ZMod 4) = 0 by decide))
    (fun h => iff_of_false
      (fun h' => by simpa [ι] using congrArg (·.2.1) h')
      fun h' => absurd (congrArg Prod.snd h') (show ¬ (2 : ZMod 4) = 0 by decide))
  · refine key.2 ?_
    have two : ∀ {l : ℕ}, 4 ≤ l → (1 : ZMod l) + 1 ≠ 0 := fun {l} hl h => by
      have : ((2 : ℕ) : ZMod l) = 0 := by rw [← h]; norm_num
      rw [ZMod.natCast_eq_zero_iff] at this
      exact absurd (Nat.le_of_dvd two_pos this) (by omega)
    have e : ({((1, 0), 0), ((0, 1), 0), (0, 1)} : Set ((ZMod n × ZMod m) × ZMod 4)) =
        {(0, 1), ((1, 0), 0), ((0, 1), 0)} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    change PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph ({((1, 0), 0), ((0, 1), 0), (0, 1)} : Set ((ZMod n × ZMod m) × ZMod 4))) 3
    rw [e]
    refine GridBlocks.isHamiltonDecomposableInto_three_note_clocks (k := 4) (by omega) (by omega) hn
      en hm em ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ext <;> simp; decide
    · ext <;> simp
    · ext <;> simp
    · simp; ring
    · rw [eq_top_iff]
      rintro ⟨⟨x, y⟩, z⟩ -
      have : (((x, y), z) : (ZMod n × ZMod m) × ZMod 4) =
          z.val • (0, 1) + (x.val • ((1, 0), 0) + y.val • ((0, 1), 0)) := by
        ext <;> simp
      rw [this]
      refine add_mem ?_ (add_mem ?_ ?_) <;>
        exact AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp)) _
    · intro h; exact absurd (congrArg Prod.snd h) (show ¬ (1 : ZMod 4) + 1 = 0 by decide)
    · intro h; exact two hn (by simpa using congrArg (·.1.1) h)
    · intro h; exact two hm (by simpa using congrArg (·.1.2) h)
    · intro h
      exact absurd (congrArg Prod.snd h) (show ¬ (1 : ZMod 4) = 0 by decide)
    · intro h
      exact absurd (congrArg Prod.snd h) (show ¬ (1 : ZMod 4) = 0 by decide)
    · intro h; simpa using congrArg (·.1.1) h
    · intro h
      exact absurd (congrArg Prod.snd h) (show ¬ (1 : ZMod 4) + 0 = 0 by decide)
    · intro h
      exact absurd (congrArg Prod.snd h) (show ¬ (1 : ZMod 4) + 0 = 0 by decide)
    · intro h; simpa using congrArg (·.1.1) h
  · rintro ⟨h, x, y⟩
    have : ∀ x y : ZMod 2, ∃ k : ZMod 4, corner ((1, 0) : ZMod 2 × ZMod 2) (0, 1) k = (x, y) := by
      decide
    obtain ⟨k, hk⟩ := this x y
    refine ⟨(h, k), ?_⟩
    rw [← hk]
    fin_cases k <;> simp [left, corner, ι]

end OwnOpposites
