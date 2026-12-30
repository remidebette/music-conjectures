module

public import MusicConjectures.Paths.PairOfSquares
public import MusicConjectures.Paths.OddOrderStep
public import MusicConjectures.Paths.LiftedSameClass

/-!
# Three bundles over few classes, with long tours

The step `s` has order `m`, and there are `d` classes modulo its multiples. Three bundles, with
`g r` tours each, go along the classes. Squares join the tours of the bundle `r`, so `g r - 1` of
them are needed, and all squares together have to make the `d` tours of `s` one. A tree on the
classes has `d - 1` squares.

* `Grown.exists_joined`: squares along a tree, and one more if the number of classes is odd.
* **`isHamiltonDecomposableInto_of_tree`**: exactly `d - 1` squares are needed, or `d` and `d` is
  odd.
* **`isHamiltonDecomposableInto_of_pair`**: `d + 1` squares, or `d + 2` and `d` is odd.

Both ask for room along the tours (`RoomFor`): a condition on the numbers `d`, `m`, `g r` alone,
which holds when the tours are long. The three bundles may go through the same classes.

Squares that exchange edges between the lifted tours and the step are those of C. Fan, D. R. Lick
and J. Liu, *Pseudo-cartesian product and hamiltonian decompositions of Cayley graphs on abelian
groups*, Discrete Math. 158 (1996) 49–62, Section 3 pp. 55–61, for one bundle. The rest is our own.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers Strands

variable {A : Type*} [AddCommGroup A] {s : A}

section joined

variable {g : Fin 3 → ℕ} [DecidableEq A] {ν : Fin 3 → Equiv.Perm A}
  {μ : Fin 3 → Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)} [∀ r, NeZero (g r)]
  {L : ∀ r, A → ZMod (g r)} {U : ∀ r, Finset (ZMod (g r))} {D : Finset A} {C : Fin 3 → Finset A}
  {X₀ : Finset (A ⧸ AddSubgroup.zmultiples s)} {w : ℕ}

/-- **Squares along a tree**, for the bundles of the list `l`, and one more for each bundle in `e`:
none, or one if the number of classes is odd. -/
theorem Grown.exists_joined [Fintype (A ⧸ AddSubgroup.zmultiples s)] [Finite A]
    (G : Grown s ν L U D X₀ C X₀) (H : ∀ r, Bundle s (ν r) (g r) (L r))
    (hμ : ∀ r a, cls s (ν r a) = μ r (cls s a)) (nofix : ∀ r q, μ r q ≠ q)
    (round : ∀ r, Round (μ r))
    (clear : ∀ r q, ¬ (q ∈ X₀ ∧ μ r q ∈ X₀) → ∃ W : Finset A, W.card ≤ w ∧
      ∀ x, cls s x = q → x ∈ D ∨ ν r x ∈ D → x ∈ W)
    (joined : ∀ q ∈ X₀, ∀ q' ∈ X₀, q ≠ q' → ∃ r, ∃ a ∈ C r,
      (cls s a = q ∧ cls s (ν r a) = q') ∨ (cls s a = q' ∧ cls s (ν r a) = q))
    {l : List (Fin 3)} {e : Option (Fin 3)}
    (len : l.length + X₀.card = Fintype.card (A ⧸ AddSubgroup.zmultiples s))
    (fits : RoomFor g (addOrderOf s) w (fun r => (U r).card) (fun r => (C r).card) l)
    (odd : ∀ r ∈ e, Odd (Fintype.card (A ⧸ AddSubgroup.zmultiples s)) ∧
      Room g (addOrderOf s) w (fun r => (U r).card) (fun r => (C r).card + l.count r) r) :
    ∃ C', (∀ r, C r ⊆ C' r) ∧ Placed s ν L U D C' ∧ StepOne s ν C' ∧
      ∀ r, (C' r).card = (C r).card + l.count r + if e = some r then 1 else 0 := by
  obtain ⟨C₁, G₁, sub, card⟩ := Grown.exists_all H hμ nofix round clear l G len fits
  cases e with
  | none => exact ⟨C₁, sub, G₁.toPlaced, OneOn.stepOne (by simpa using G₁.one), by simpa using card⟩
  | some r =>
    obtain ⟨h1, h2⟩ := odd r rfl
    obtain ⟨x, hx, P, one⟩ := G₁.exists_neutral H hμ nofix round clear
      (fun q hq q' hq' ne => by
        obtain ⟨r, a, ha, h⟩ := joined q hq q' hq' ne
        exact ⟨r, a, sub r ha, h⟩) h1 (r := r) (by simpa only [card] using h2)
    refine ⟨_, fun r' y hy => mem_add.2 (Or.inl (sub r' hy)), P, one, fun r' => ?_⟩
    rw [congrFun (card_add hx) r']
    by_cases h : r' = r
    · subst h; simp [card]
    · simp [card, h, Ne.symm h]

end joined

variable [Finite A] {m d : ℕ} {G : SimpleGraph A} {p : Fin 3 → ℤ → A} {c : Fin 3 → ℤ}

/-- What the bundles are on the classes. -/
theorem exists_ways (hd : 3 ≤ d) (hm : 3 ≤ m) (T : ∀ r, Tour s m d (p r) (c r)) :
    ∃ (ν : Fin 3 → Equiv.Perm A) (μ : Fin 3 → Equiv.Perm (A ⧸ AddSubgroup.zmultiples s))
      (L : ∀ r, A → ZMod (Int.gcd (c r) m)), (∀ r, Along s (p r) (ν r)) ∧
      (∀ r, Bundle s (ν r) (Int.gcd (c r) m) (L r)) ∧ (∀ r a, cls s (ν r a) = μ r (cls s a)) ∧
      (∀ r q, μ r q ≠ q) ∧ (∀ r, Round (μ r)) ∧ (∀ r, NeZero (Int.gcd (c r) m)) ∧
      addOrderOf s = m := by
  choose ν hν using fun r => (T r).exists_along
  choose μ round hμ using fun r => (hν r).exists_round (T r) (by omega)
  choose L H using fun r => (hν r).exists_bundle (T r)
  refine ⟨ν, μ, L, hν, H, hμ, fun r q h => ?_, round, fun r => ⟨?_⟩, ?_⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [← hμ] at h
    obtain ⟨z, hz⟩ := cls_eq.1 h
    obtain ⟨i, y, rfl⟩ := (T r).surj a
    rw [hν] at hz
    refine (T r).pt_ne hd i (y + z) y one_ne_zero (by omega) (by omega) (Eq.trans ?_ hz.symm)
    simp only [pt]
    module
  · exact fun h => by have := (Int.gcd_eq_zero_iff.1 h).2; omega
  · refine Nat.dvd_antisymm (addOrderOf_dvd_iff_nsmul_eq_zero.2 ?_) ?_
    · rw [← natCast_zsmul]; exact ((T 0).order _).2 (dvd_refl _)
    · have := ((T 0).order (addOrderOf s)).1 (by rw [natCast_zsmul, addOrderOf_nsmul_eq_zero])
      exact_mod_cast this

/-- **As many squares as a tree has**, or one more if the number of classes is odd. -/
theorem isHamiltonDecomposableInto_of_tree (hd : 3 ≤ d) (hm : 3 ≤ m)
    (hN : (AddSubgroup.zmultiples s).index = d) (T : ∀ r, Tour s m d (p r) (c r))
    (dis : ∀ r r', r ≠ r' → Disjoint (graph s (p r)) (graph s (p r')))
    (hG : ∀ v w, G.Adj v w ↔ (∃ r, (graph s (p r)).Adj v w) ∨ (circulantGraph {s}).Adj v w)
    {l : List (Fin 3)} {e : Option (Fin 3)} (len : l.length + 1 = d)
    (fits : RoomFor (fun r => Int.gcd (c r) m) m 0 (fun _ => 0) (fun _ => 0) l)
    (odd : ∀ r ∈ e, Odd d ∧
      Room (fun r => Int.gcd (c r) m) m 0 (fun _ => 0) (fun r => l.count r) r)
    (all : ∀ r, l.count r + (if e = some r then 1 else 0) + 1 = Int.gcd (c r) m) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 4 := by
  classical
  have := Fintype.ofFinite (A ⧸ AddSubgroup.zmultiples s)
  obtain ⟨ν, μ, L, hν, H, hμ, nofix, round, nz, order⟩ := exists_ways hd hm T
  have cQ : Fintype.card (A ⧸ AddSubgroup.zmultiples s) = d := by
    rw [← Nat.card_eq_fintype_card]; exact hN
  have s0 := (T 0).step_ne hm
  have start : Grown s ν L (fun _ => ∅) ∅ {cls s 0} (fun _ => ∅) {cls s 0} := grown_empty _
  obtain ⟨C, -, P, one, card⟩ := start.exists_joined (w := 0) (l := l) (e := e) H hμ nofix round
    (fun r q _ => ⟨∅, by simp, by simp⟩)
    (fun q hq q' hq' ne => (ne (by simp_all)).elim) (by simpa [cQ] using len)
    (by simpa [order] using fits) (by simpa [order, cQ] using odd)
  refine isHamiltonDecomposableInto_of_squares hd hm T dis hG hν (P.free s0) P.ns
    (fun r => (H r).one_of_injOn s0 (P.free s0 r) (P.inj r) ?_) one
  rw [card, ← all r]; simp

/-- **Two squares more than a tree has**, or three if the number of classes is odd. The first two
squares of the bundle `r₁` are above each other, with a square of the bundle `r₂` between them. -/
theorem isHamiltonDecomposableInto_of_pair (hd : 3 ≤ d) (hm : 4 ≤ m)
    (hN : (AddSubgroup.zmultiples s).index = d) (T : ∀ r, Tour s m d (p r) (c r))
    (dis : ∀ r r', r ≠ r' → Disjoint (graph s (p r)) (graph s (p r')))
    (hG : ∀ v w, G.Adj v w ↔ (∃ r, (graph s (p r)).Adj v w) ∨ (circulantGraph {s}).Adj v w)
    (r₁ r₂ : Fin 3) {l : List (Fin 3)} {e : Option (Fin 3)} (len : l.length + 2 = d)
    (three : 3 ≤ Int.gcd (c r₁) m)
    (fits : RoomFor (fun r => Int.gcd (c r) m) m 3
      (fun r => (if r = r₁ then 1 else 0) + if r = r₂ then 1 else 0)
      (fun r => if r = r₁ then 1 else 0) l)
    (odd : ∀ r ∈ e, Odd d ∧ Room (fun r => Int.gcd (c r) m) m 3
      (fun r => (if r = r₁ then 1 else 0) + if r = r₂ then 1 else 0)
      (fun r => (if r = r₁ then 1 else 0) + l.count r) r)
    (all : ∀ r, (if r = r₁ then 1 else 0) + l.count r + (if e = some r then 1 else 0) +
      ((if r = r₁ then 1 else 0) + if r = r₂ then 1 else 0) + 1 = Int.gcd (c r) m) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 4 := by
  classical
  have := Fintype.ofFinite (A ⧸ AddSubgroup.zmultiples s)
  obtain ⟨ν, μ, L, hν, H, hμ, nofix, round, nz, order⟩ := exists_ways hd (by omega) T
  have cQ : Fintype.card (A ⧸ AddSubgroup.zmultiples s) = d := by
    rw [← Nat.card_eq_fintype_card]; exact hN
  have mul : ∀ i : ℤ, 0 < i → i < 4 → i • s ≠ 0 := fun i h1 h2 h => by
    have := Int.le_of_dvd h1 (((T 0).order i).1 h)
    omega
  have s3 : s ≠ 0 ∧ s + s ≠ 0 ∧ s + s + s ≠ 0 :=
    ⟨by simpa using mul 1 (by omega) (by omega),
      fun h => mul 2 (by omega) (by omega) (by rw [← h]; module),
      fun h => mul 3 (by omega) (by omega) (by rw [← h]; module)⟩
  obtain ⟨a, b, E⟩ := Pair.exists hμ round (by omega) r₁ r₂
  obtain ⟨C₀, start, edge, card₀⟩ := E.grown H hμ nofix three ⟨s3.1, s3.2.1⟩
  have ct := E.card_tours H three
  obtain ⟨C, sub, P, one, card⟩ := start.exists_joined (w := 3) (l := l) (e := e) H hμ nofix round
    (E.clear hμ nofix)
    (fun q hq q' hq' ne => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq hq'
      refine ⟨r₁, ?_⟩
      rcases edge with ⟨h, h'⟩ | ⟨h, h'⟩ <;> refine ⟨_, h, ?_⟩ <;> rw [h'] <;>
        rcases hq with rfl | rfl <;> rcases hq' with rfl | rfl <;> simp at ne ⊢)
    (by rw [Finset.card_pair (E.apart hμ nofix).1, cQ, len])
    (by simpa only [order, ct, card₀] using fits)
    (by simpa only [order, ct, card₀, cQ] using odd)
  obtain ⟨B, ns, free, inj, cB, one'⟩ := E.finish H hμ nofix (by omega) s3 P one
    (edge.imp (And.imp_left (sub r₁ ·)) (And.imp_left (sub r₁ ·)))
  refine isHamiltonDecomposableInto_of_squares hd (by omega) T dis hG hν free ns
    (fun r => (H r).one_of_injOn s3.1 (free r) (inj r) ?_) one'
  rw [cB, card, card₀, ← all r]

/-! ### Three steps, each of which goes round the classes -/

/-- The numbers of `d` classes, `m` places in each, and `g r` tours of the step `r`, that leave room
for all squares: along a tree (`isHamiltonDecomposableInto_of_tree`), or with two squares more
(`isHamiltonDecomposableInto_of_pair`). -/
def LongTours (d m : ℕ) (g : Fin 3 → ℕ) : Prop :=
  (∃ (l : List (Fin 3)) (e : Option (Fin 3)), l.length + 1 = d ∧
    RoomFor g m 0 (fun _ => 0) (fun _ => 0) l ∧
    (∀ r ∈ e, Odd d ∧ Room g m 0 (fun _ => 0) (fun r => l.count r) r) ∧
    ∀ r, l.count r + (if e = some r then 1 else 0) + 1 = g r) ∨
  ∃ (r₁ r₂ : Fin 3) (l : List (Fin 3)) (e : Option (Fin 3)), l.length + 2 = d ∧ 3 ≤ g r₁ ∧
    RoomFor g m 3 (fun r => (if r = r₁ then 1 else 0) + if r = r₂ then 1 else 0)
      (fun r => if r = r₁ then 1 else 0) l ∧
    (∀ r ∈ e, Odd d ∧ Room g m 3 (fun r => (if r = r₁ then 1 else 0) + if r = r₂ then 1 else 0)
      (fun r => (if r = r₁ then 1 else 0) + l.count r) r) ∧
    ∀ r, (if r = r₁ then 1 else 0) + l.count r + (if e = some r then 1 else 0) +
      ((if r = r₁ then 1 else 0) + if r = r₂ then 1 else 0) + 1 = g r

/-- Room for one square, from the number of the others. -/
theorem room_of_total {g u n : Fin 3 → ℕ} {m w : ℕ} {r : Fin 3} (h1 : n r + u r + 1 ≤ g r)
    (h2 : w + ∑ r', n r' < m / g r) : Room g m w u n r := by
  have h3 : ∑ r' ∈ Finset.univ.erase r, n r' ≤ ∑ r', n r' :=
    Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  exact ((Nat.add_le_add_left h3 w).trans_lt h2).trans_le (Nat.le_mul_of_pos_right _ (by omega))

/-- Room for all squares of a list, from their number. -/
theorem roomFor_of_total {g u : Fin 3 → ℕ} {m w : ℕ} (l : List (Fin 3)) :
    ∀ n : Fin 3 → ℕ, (∀ r, n r + u r + l.count r + 1 ≤ g r) →
      (∀ r, w + ∑ r', n r' + l.length ≤ m / g r) → RoomFor g m w u n l := by
  induction l with
  | nil => exact fun _ _ _ => trivial
  | cons r l ih =>
    intro n h1 h2
    refine ⟨room_of_total ?_ ?_, ih _ (fun r' => ?_) fun r' => ?_⟩
    · have := h1 r; omega
    · have := h2 r; rw [List.length_cons] at this; omega
    · have := h1 r'
      rw [List.count_cons] at this
      by_cases h : r' = r
      · subst h; simp only [beq_self_eq_true, ite_true] at this; rw [Function.update_self]; omega
      · rw [Function.update_of_ne h]; omega
    · have := h2 r'
      rw [List.length_cons] at this
      have e : ∑ r', Function.update n r (n r + 1) r' = ∑ r', n r' + 1 := by
        rw [Finset.sum_update_of_mem (Finset.mem_univ r), ← Finset.add_sum_erase _ n
          (Finset.mem_univ r), Finset.sdiff_singleton_eq_erase]
        omega
      rw [e]; omega

/-- A list with given numbers of each bundle. -/
theorem exists_list (k : Fin 3 → ℕ) : ∃ l : List (Fin 3), l.length = ∑ r, k r ∧
    ∀ r, l.count r = k r := by
  refine ⟨List.replicate (k 0) 0 ++ List.replicate (k 1) 1 ++ List.replicate (k 2) 2,
    by simp [Fin.sum_univ_three, add_assoc], fun r => ?_⟩
  fin_cases r <;> simp [List.count_replicate]

/-- **Long tours leave room.** The numbers of tours add up to `d + 2`, `d + 3`, `d + 4` or `d + 5`,
the first or the third if `d` is even, and each tour has at least `d + 3` places in each class. -/
theorem longTours_of_le {d m : ℕ} {g : Fin 3 → ℕ} (hd : 3 ≤ d) (pos : ∀ r, 0 < g r)
    (sum : ∑ r, g r = d + 2 ∨ ∑ r, g r = d + 4 ∨
      Odd d ∧ (∑ r, g r = d + 3 ∨ ∑ r, g r = d + 5))
    (room : ∀ r, (d + 3) * g r ≤ m) : LongTours d m g := by
  have div : ∀ r, d + 3 ≤ m / g r := fun r => (Nat.le_div_iff_mul_le (pos r)).2 (room r)
  -- squares along the tree, and one more
  have cut : ∀ (f : Fin 3 → ℕ) (N : ℕ), (∑ r, f r = N ∨ Odd d ∧ ∑ r, f r = N + 1) →
      ∃ (l : List (Fin 3)) (e : Option (Fin 3)), l.length = N ∧ (∀ r ∈ e, Odd d) ∧
        ∀ r, l.count r + (if e = some r then 1 else 0) = f r := by
    rintro f N (h | ⟨h, h'⟩)
    · obtain ⟨l, h1, h2⟩ := exists_list f
      exact ⟨l, none, h1.trans h, by simp, by simpa using h2⟩
    · obtain ⟨r, hr⟩ : ∃ r, 0 < f r := by
        by_contra no
        push Not at no
        rw [Finset.sum_eq_zero fun r _ => Nat.le_zero.1 (no r)] at h'
        omega
      obtain ⟨l, h1, h2⟩ := exists_list (Function.update f r (f r - 1))
      refine ⟨l, some r, ?_, fun _ _ => h, fun r' => ?_⟩
      · rw [h1, Finset.sum_update_of_mem (Finset.mem_univ r), Finset.sdiff_singleton_eq_erase]
        rw [← Finset.add_sum_erase _ f (Finset.mem_univ r)] at h'
        omega
      · rw [h2]
        by_cases e : r' = r
        · subst e; simp; omega
        · simp [e, Ne.symm e]
  have total : ∀ (l : List (Fin 3)), ∑ r, l.count r = l.length := fun l => by
    simpa using Multiset.sum_count_eq_card (s := Finset.univ) (m := (l : Multiset (Fin 3)))
      (by simp)
  by_cases few : ∑ r, g r ≤ d + 3
  · obtain ⟨l, e, h1, h2, h3⟩ := cut (fun r => g r - 1) (d - 1) (by
      have := pos 0; have := pos 1; have := pos 2
      simp only [Fin.sum_univ_three] at sum few ⊢
      rcases sum with h | h | ⟨o, h | h⟩
      exacts [Or.inl (by omega), Or.inl (by omega), Or.inr ⟨o, by omega⟩, Or.inl (by omega)])
    refine Or.inl ⟨l, e, by omega, roomFor_of_total l _ (fun r => ?_) fun r => ?_,
      fun r hr => ⟨h2 r hr, room_of_total ?_ ?_⟩, fun r => ?_⟩
    · have := h3 r; have := pos r; omega
    · have := div r; simp; omega
    · have a := h3 r; have := pos r
      simp only [Option.mem_def.1 hr, ite_true] at a; omega
    · have := div r; rw [total]; omega
    · have := h3 r; have := pos r; omega
  · -- the bundle of the first two squares, and that of the one between
    obtain ⟨r₁, r₂, h1, h2⟩ : ∃ r₁ r₂, 3 ≤ g r₁ ∧ ∀ r, (if r = r₁ then 1 else 0) +
        ((if r = r₁ then 1 else 0) + if r = r₂ then 1 else 0) + 1 ≤ g r := by
      have p0 := pos 0; have p1 := pos 1; have p2 := pos 2
      rw [Fin.sum_univ_three] at sum few
      by_cases a : ∃ r, 4 ≤ g r
      · obtain ⟨r, hr⟩ := a
        refine ⟨r, r, by omega, fun r' => ?_⟩
        by_cases e : r' = r
        · subst e; simp; omega
        · have := pos r'; simp only [e, ite_false]; omega
      · push Not at a
        have a0 := a 0; have a1 := a 1; have a2 := a 2
        have : ∃ r₁ r₂, r₁ ≠ r₂ ∧ 3 ≤ g r₁ ∧ 2 ≤ g r₂ := by
          by_cases b0 : 3 ≤ g 0
          · by_cases b1 : 2 ≤ g 1
            exacts [⟨0, 1, by decide, b0, b1⟩, ⟨0, 2, by decide, b0, by omega⟩]
          by_cases b1 : 3 ≤ g 1
          · by_cases b2 : 2 ≤ g 0
            exacts [⟨1, 0, by decide, b1, b2⟩, ⟨1, 2, by decide, b1, by omega⟩]
          · by_cases b2 : 2 ≤ g 0
            exacts [⟨2, 0, by decide, by omega, b2⟩, ⟨2, 1, by decide, by omega, by omega⟩]
        obtain ⟨r₁, r₂, ne, h1, h2⟩ := this
        refine ⟨r₁, r₂, h1, fun r => ?_⟩
        by_cases e : r = r₁
        · subst e; simp [ne]; omega
        · by_cases e' : r = r₂
          · subst e'; simp [e]; omega
          · have := pos r; simp only [e, e', ite_false]; omega
    have one : ∀ r₀ : Fin 3, ∑ r, (if r = r₀ then 1 else 0) = 1 := fun r₀ => by simp
    let v : Fin 3 → ℕ := fun r => (if r = r₁ then 1 else 0) +
      ((if r = r₁ then 1 else 0) + if r = r₂ then 1 else 0)
    have sv : ∑ r, v r = 3 := by simp only [v, Finset.sum_add_distrib, one, Nat.reduceAdd]
    obtain ⟨l, e, h3, h4, h5⟩ := cut (fun r => g r - 1 - v r) (d - 2) (by
      have v0 : v 0 + 1 ≤ g 0 := h2 0
      have v1 : v 1 + 1 ≤ g 1 := h2 1
      have v2 : v 2 + 1 ≤ g 2 := h2 2
      simp only [Fin.sum_univ_three] at sum few sv ⊢
      rcases sum with h | h | ⟨o, h | h⟩
      exacts [Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inr ⟨o, by omega⟩])
    refine Or.inr ⟨r₁, r₂, l, e, by omega, h1, roomFor_of_total l _ (fun r => ?_) fun r => ?_,
      fun r hr => ⟨h4 r hr, room_of_total ?_ ?_⟩, fun r => ?_⟩
    · have a := h5 r; have := h2 r; simp only [v] at a; omega
    · have := div r; rw [one]; omega
    · have a := h5 r; have := h2 r
      simp only [v, Option.mem_def.1 hr, ite_true] at a; omega
    · have := div r; rw [Finset.sum_add_distrib, one, total]; omega
    · have a := h5 r; have := h2 r; simp only [v] at a; omega

/-- The number of tours of a step that goes round the classes is the index of its multiples. -/
theorem Tour.gcd_eq_index {u : A} {c : ℤ} (T : Tour s m d (fun i => i • u) c)
    (hm : 0 < m) (hN : (AddSubgroup.zmultiples s).index = d) :
    Int.gcd c m = (AddSubgroup.zmultiples u).index := by
  have os : addOrderOf s = m := by
    refine Nat.dvd_antisymm (addOrderOf_dvd_iff_nsmul_eq_zero.2 ?_) ?_
    · rw [← natCast_zsmul]; exact (T.order _).2 (dvd_refl _)
    · have := (T.order (addOrderOf s)).1 (by rw [natCast_zsmul, addOrderOf_nsmul_eq_zero])
      exact_mod_cast this
  have e : (d : ℤ) • u = c • s := by simpa using T.shift 0
  have d0 : 0 < d := hN ▸ Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  -- the order of `u` is `d` times the order of `c • s`
  have dvd : d ∣ addOrderOf u := by
    have := T.inj (i := addOrderOf u) (y := 0) (i' := 0) (y' := 0) (by simp [pt])
    rw [sub_zero] at this
    exact_mod_cast this
  have o1 : addOrderOf (d • u) = addOrderOf u / d := addOrderOf_nsmul_of_dvd d0.ne' dvd
  have o2 : addOrderOf (d • u) = m / Int.gcd c m := by
    rw [← natCast_zsmul, e]
    have : addOrderOf (c • s) = addOrderOf (c.natAbs • s) := by
      rcases Int.natAbs_eq c with h | h
      · conv_lhs => rw [h, natCast_zsmul]
      · conv_lhs => rw [h, neg_smul, natCast_zsmul, addOrderOf_neg]
    rw [this, addOrderOf_nsmul, os, Nat.gcd_comm]
    rfl
  have g1 : Int.gcd c m ∣ m := by exact_mod_cast Int.gcd_dvd_right c (m : ℤ)
  have c1 := (AddSubgroup.zmultiples u).index_mul_card
  have c2 := (AddSubgroup.zmultiples s).index_mul_card
  rw [Nat.card_zmultiples] at c1 c2
  rw [hN, os, ← c1] at c2
  obtain ⟨t, ht⟩ := g1
  obtain ⟨t', ht'⟩ := dvd
  have gp : 0 < Int.gcd c m := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at ht; omega
  rw [o1, ht', Nat.mul_div_cancel_left _ d0] at o2
  nth_rw 1 [ht] at o2
  rw [Nat.mul_div_cancel_left _ gp] at o2
  subst o2
  have tp : 0 < t' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at ht; omega
  rw [ht', ht] at c2
  refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos d0 tp) ?_
  rw [← c2]; ring

/-- A step that generates the group together with `s` makes a tour. -/
theorem exists_tour_of_closure {u : A} (gen : AddSubgroup.closure {s, u} = ⊤) :
    ∃ c, Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index (fun i => i • u) c := by
  refine exists_step_tour ?_
  have h3 := congrArg (AddSubgroup.map (QuotientAddGroup.mk' (AddSubgroup.zmultiples s))) gen
  rw [AddMonoidHom.map_closure, AddSubgroup.map_top_of_surjective _
    (QuotientAddGroup.mk'_surjective _), Set.image_pair] at h3
  have h4 : (QuotientAddGroup.mk' (AddSubgroup.zmultiples s)) s = 0 :=
    (QuotientAddGroup.eq_zero_iff s).2 (AddSubgroup.mem_zmultiples s)
  rw [h4, AddSubgroup.closure_insert_zero, ← AddSubgroup.zmultiples_eq_closure] at h3
  exact h3

/-- With three classes or more, such a step is not its own opposite. -/
theorem add_self_ne_zero {u : A} (hd : 3 ≤ (AddSubgroup.zmultiples s).index)
    (gen : AddSubgroup.closure {s, u} = ⊤) : u + u ≠ 0 := fun h => by
  obtain ⟨c, T⟩ := exists_tour_of_closure gen
  have := T.inj (i := 2) (y := 0) (i' := 0) (y' := 0) (by simp [pt, two_smul, h])
  have := Int.le_of_dvd (by omega) this
  omega

/-- **Three steps, each of which generates the group together with `s`**, as three bundles of tours
that share no edge. -/
theorem exists_tours_of_steps {u : Fin 3 → A}
    (hd : 3 ≤ (AddSubgroup.zmultiples s).index) (hm : 0 < addOrderOf s)
    (gen : ∀ r, AddSubgroup.closure {s, u r} = ⊤) (ne : ∀ r r', r ≠ r' → u r ≠ u r' ∧ u r ≠ -u r')
    (hG : ∀ v w, G.Adj v w ↔ (∃ r, (circulantGraph {u r}).Adj v w) ∨
      (circulantGraph {s}).Adj v w) :
    ∃ c : Fin 3 → ℤ,
      (∀ r, Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index (fun i => i • u r) (c r)) ∧
      (∀ r r', r ≠ r' → Disjoint (graph s fun i => i • u r) (graph s fun i => i • u r')) ∧
      (∀ v w, G.Adj v w ↔ (∃ r, (graph s fun i => i • u r).Adj v w) ∨
        (circulantGraph {s}).Adj v w) ∧
      (fun r => (AddSubgroup.zmultiples (u r)).index) =
        fun r => Int.gcd (c r) (addOrderOf s) := by
  choose c T using fun r => exists_tour_of_closure (gen r)
  have u2 := fun r => add_self_ne_zero hd (gen r)
  have gr : ∀ r, graph s (fun i => i • u r) = circulantGraph {u r} := fun r => by
    ext x x'
    rw [step_adj fun h => u2 r (by rw [h, add_zero])]
    obtain ⟨i, y, rfl⟩ := (T r).surj x
    rw [graph_adj (T r) hd]
    simp only [pt, add_smul, sub_smul, one_smul]
    rw [add_right_comm (i • u r), sub_add_eq_add_sub]
  refine ⟨c, T, fun r r' h => ?_, fun v w => by simp only [hG, gr],
    funext fun r => ((T r).gcd_eq_index hm rfl).symm⟩
  exact (step_tours_graphs hd (T r) (T r') (u2 r) (u2 r') (ne r r' h).1
    fun h' => (ne r r' h).2 (eq_neg_of_add_eq_zero_left h')).1

/-- **A step `s` and three others, each of which generates the group together with `s`**: if there
is room for the squares, the graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_long_tours {u : Fin 3 → A}
    (hd : 3 ≤ (AddSubgroup.zmultiples s).index) (hm : 4 ≤ addOrderOf s)
    (gen : ∀ r, AddSubgroup.closure {s, u r} = ⊤) (ne : ∀ r r', r ≠ r' → u r ≠ u r' ∧ u r ≠ -u r')
    (long : LongTours (AddSubgroup.zmultiples s).index (addOrderOf s)
      fun r => (AddSubgroup.zmultiples (u r)).index)
    (hG : ∀ v w, G.Adj v w ↔ (∃ r, (circulantGraph {u r}).Adj v w) ∨
      (circulantGraph {s}).Adj v w) : PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 4 := by
  obtain ⟨c, T, dis, hG', ix⟩ := exists_tours_of_steps hd (by omega) gen ne hG
  rw [ix] at long
  rcases long with ⟨l, e, h1, h2, h3, h4⟩ | ⟨r₁, r₂, l, e, h1, h2, h3, h4, h5⟩
  · exact isHamiltonDecomposableInto_of_tree hd (by omega) rfl T dis hG' h1 h2 h3 h4
  · exact isHamiltonDecomposableInto_of_pair hd hm rfl T dis hG' r₁ r₂ h1 h2 h3 h4 h5

end LiftedTours
