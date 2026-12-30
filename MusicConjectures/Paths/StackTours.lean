module

public import MusicConjectures.Paths.StackRoom

/-!
# Three bundles over few classes, with any number of long tours

The step `s` has order `m`, and there are `d` classes modulo its multiples. Three bundles, with
`g r` tours each, go along the classes. As in `FewTours.lean`, squares join the tours of each
bundle, and all of them have to leave one tour of `s`. Here the bundle `r` has `n r` squares along
a tree on the classes and a stack of `k r` squares, an even number (`StackSquares.lean`). So the
numbers of tours may add up to anything from `d + 2` on, if `d` is odd or the sum is even with `d`.

* `Stacked`: there is room for the squares, a condition on numbers alone.
* **`isHamiltonDecomposableInto_of_stacks`**: the theorem for bundles.
* **`isHamiltonDecomposableInto_of_stacked_tours`**: for a step and three others, each of which
  generates the group together with it.
* `stacked_of_le`: there is room if each tour has at least `d + 12` places in each class.

Squares that exchange edges between the lifted tours and the step are those of C. Fan, D. R. Lick
and J. Liu, *Pseudo-cartesian product and hamiltonian decompositions of Cayley graphs on abelian
groups*, Discrete Math. 158 (1996) 49–62, Section 3 pp. 55–61, for one bundle. The rest is our own.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers Strands

/-- The places that a stack of `k` squares takes from one of `g` tours, between two classes. -/
def stackTaken (k g : ℕ) : ℕ := if k = 0 then 0 else 2 * ((k + 2 + g - 1) / g)

/-- There is room for `n r` squares along a tree and `k r` in a stack, for each of three bundles
with `g r` tours, over `d` classes of `m` places. -/
def Stacked (d m : ℕ) (g k n : Fin 3 → ℕ) : Prop :=
  (∀ r, Even (k r) ∧ n r + k r + 1 = g r) ∧ (∑ r, n r + 1 = d ∨ Odd d ∧ ∑ r, n r = d) ∧
    cross (k 1) (k 0) < m ∧ cross (k 2) (k 0) + cross (k 2) (k 1) < m ∧
      ∀ r, 0 < n r → ∑ r', stackTaken (k r') (g r) + ∑ r' ∈ Finset.univ.erase r, n r' < m / g r

instance (d m : ℕ) (g k n : Fin 3 → ℕ) : Decidable (Stacked d m g k n) :=
  inferInstanceAs (Decidable (_ ∧ _))

variable {A : Type*} [AddCommGroup A] {s : A}

/-- What is off the squares and off a stack. -/
theorem Off.put [DecidableEq A] {ν : Fin 3 → Equiv.Perm A} {B : Fin 3 → Finset A} {r : Fin 3}
    {a b c y : A} {k : ℕ} (W : Window s ν B r a b c k) (ε : ℕ) (o : Off ν B y)
    (h : ∀ i < k, y ≠ a + i • s ∧ y ≠ b + i • s ∧ y ≠ c + i • s) :
    Off ν (put B r (stack s a b k ε)) y := by
  intro r'
  refine ⟨fun h' => ?_, fun h' => ?_⟩ <;> rcases mem_put.1 h' with h5 | ⟨e5, h5⟩
  · exact (o r').1 h5
  · obtain ⟨i, hi, e⟩ := mem_stack.1 h5
    simp only [level] at e
    split_ifs at e
    exacts [(h i hi).1 e.symm, (h i hi).2.1 e.symm]
  · exact (o r').2 h5
  · obtain ⟨i, hi, e⟩ := mem_stack.1 h5
    rw [e5, Equiv.eq_symm_apply, W.next_level] at e
    simp only [level] at e
    split_ifs at e
    exacts [(h i hi).2.1 e.symm, (h i hi).2.2 e.symm]

variable [Finite A] {m d : ℕ} {G : SimpleGraph A} {p : Fin 3 → ℤ → A} {c : Fin 3 → ℤ}

/-- **Three bundles, a tree and three stacks.** -/
theorem isHamiltonDecomposableInto_of_stacks (hd : 3 ≤ d) (hm : 3 ≤ m)
    (hN : (AddSubgroup.zmultiples s).index = d) (T : ∀ r, Tour s m d (p r) (c r))
    (dis : ∀ r r', r ≠ r' → Disjoint (graph s (p r)) (graph s (p r')))
    (hG : ∀ v w, G.Adj v w ↔ (∃ r, (graph s (p r)).Adj v w) ∨ (circulantGraph {s}).Adj v w)
    {k n : Fin 3 → ℕ} (room : Stacked d m (fun r => Int.gcd (c r) m) k n) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 4 := by
  classical
  have := Fintype.ofFinite (A ⧸ AddSubgroup.zmultiples s)
  obtain ⟨ν, μ, L, hν, H, hμ, nofix, round, nz, order⟩ := exists_ways hd hm T
  obtain ⟨num, sum, far1, far2, fits⟩ := room
  have cQ : Fintype.card (A ⧸ AddSubgroup.zmultiples s) = d := by
    rw [← Nat.card_eq_fintype_card]; exact hN
  have s0 := (T 0).step_ne hm
  have move : ∀ r (x : A) (i : ℕ), ν r (x + i • s) = ν r x + i • s := fun r x i => by
    induction i with
    | zero => simp
    | succ i ih => rw [succ_nsmul, ← add_assoc, (H r).comm, ih, add_assoc]
  have lt : ∀ r, k r < m := fun r => by
    have h1 := (num r).2
    have h2 : Int.gcd (c r) m ≤ m :=
      Nat.le_of_dvd (by omega) (by exact_mod_cast Int.gcd_dvd_right (c r) (m : ℤ))
    simp only at h1; omega
  -- three classes in a row, and the places of the stacks
  let y₀ : Fin 3 → Fin 3 → A := fun r => ![0, ν r 0, ν r (ν r 0)]
  have sep : ∀ r, cls s (0 : A) ≠ cls s (ν r 0) ∧ cls s (0 : A) ≠ cls s (ν r (ν r 0)) ∧
      cls s (ν r 0) ≠ cls s (ν r (ν r 0)) := fun r => by
    have h1 := nofix r (cls s 0)
    have h2 := nofix r (μ r (cls s 0))
    have h3 := (round r).twice_ne (by omega) (cls s 0)
    simp only [hμ]
    exact ⟨h1.symm, h3.symm, h2.symm⟩
  have inj₀ : ∀ r j j', cls s (y₀ r j) = cls s (y₀ r j') → j = j' := fun r j j' h => by
    obtain ⟨h1, h2, h3⟩ := sep r
    fin_cases j <;> fin_cases j' <;> simp only [y₀] at h <;>
      first
        | rfl
        | exact absurd h h1
        | exact absurd h h2
        | exact absurd h h3
        | exact absurd h.symm h1
        | exact absurd h.symm h2
        | exact absurd h.symm h3
  obtain ⟨z₁, a1⟩ := exists_shift (inj₀ 1) (y₀ 0) (y₀ 0) (k := k 1) (k₁ := k 0) (k₂ := 0)
    (by rw [order]; simpa [cross] using far1)
  obtain ⟨z₂, a2⟩ := exists_shift (inj₀ 2) (y₀ 0) (fun j => y₀ 1 j + z₁ • s) (k := k 2)
    (k₁ := k 0) (k₂ := k 1) (by rw [order]; exact far2)
  let z : Fin 3 → ℕ := ![0, z₁, z₂]
  let y : Fin 3 → Fin 3 → A := fun r j => y₀ r j + z r • s
  have apart : ∀ r r', r ≠ r' → ∀ j j', ∀ i < k r, ∀ i' < k r',
      y r j + i • s ≠ y r' j' + i' • s := by
    have h1 : ∀ j j', ∀ i < k 1, ∀ i' < k 0, y 1 j + i • s ≠ y 0 j' + i' • s :=
      fun j j' i hi i' hi' => by simpa [y, z] using (a1 j j' i hi).1 i' hi'
    have h2 : ∀ j j', ∀ i < k 2, ∀ i' < k 0, y 2 j + i • s ≠ y 0 j' + i' • s :=
      fun j j' i hi i' hi' => by simpa [y, z] using (a2 j j' i hi).1 i' hi'
    have h3 : ∀ j j', ∀ i < k 2, ∀ i' < k 1, y 2 j + i • s ≠ y 1 j' + i' • s :=
      fun j j' i hi i' hi' => by simpa [y, z] using (a2 j j' i hi).2 i' hi'
    intro r r' hr j j' i hi i' hi'
    fin_cases r <;> fin_cases r' <;>
      first
        | exact absurd rfl hr
        | exact h1 j j' i hi i' hi'
        | exact h2 j j' i hi i' hi'
        | exact h3 j j' i hi i' hi'
        | exact (h1 j' j i' hi' i hi).symm
        | exact (h2 j' j i' hi' i hi).symm
        | exact (h3 j' j i' hi' i hi).symm
  have y1 : ∀ r, ν r (y r 0) = y r 1 := fun r => move r 0 (z r)
  have y2 : ∀ r, ν r (y r 1) = y r 2 := fun r => move r (ν r 0) (z r)
  have inj : ∀ r j j', cls s (y r j) = cls s (y r j') → j = j' := fun r j j' h =>
    inj₀ r j j' (by simpa [y] using h)
  -- the places and the tours kept for the stacks
  let D : Finset A := Finset.univ.biUnion fun r => if k r = 0 then ∅ else
    (Finset.univ ×ˢ Finset.range (k r + 2)).image fun u : Fin 3 × ℕ => y r u.1 - s + u.2 • s
  have memD : ∀ x, x ∈ D ↔ ∃ r, k r ≠ 0 ∧ ∃ j, ∃ i < k r + 2, x = y r j - s + i • s := fun x => by
    simp only [D, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine exists_congr fun r => ?_
    split_ifs with h
    · simp [h]
    · simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range,
        Prod.exists, ne_eq, h, not_false_eq_true]
      exact exists_congr fun j => exists_congr fun i => and_congr_right fun _ => eq_comm
  let U : ∀ r, Finset (ZMod (Int.gcd (c r) m)) := fun r =>
    (Finset.range (k r)).image fun i : ℕ => L r (y r 0) + i
  have cU : ∀ r, (U r).card ≤ k r := fun r => Finset.card_image_le.trans (by simp)
  have spot : ∀ r q t, ∃ W : Finset A, W.card ≤ ∑ r', stackTaken (k r') (Int.gcd (c r) m) ∧
      ∀ x, cls s x = q → L r x = t → x ∈ D ∨ ν r x ∈ D → x ∈ W := by
    intro r q t
    have one : ∀ r' q, ∃ W : Finset A, 2 * W.card ≤ stackTaken (k r') (Int.gcd (c r) m) ∧
        ∀ x, cls s x = q → L r x = t →
          (k r' ≠ 0 ∧ ∃ j, ∃ i < k r' + 2, x = y r' j - s + i • s) → x ∈ W := fun r' q => by
      by_cases h : k r' = 0
      · exact ⟨∅, by simp, fun x _ _ h' => (h'.1 h).elim⟩
      · obtain ⟨W, h1, h2⟩ := exists_spots (H r) (y := fun j => y r' j - s)
          (fun j j' h => inj r' j j' (by
            have cs : ∀ x : A, cls s (x - s) = cls s x := fun x => by
              have := cls_height (s := s) (x - s) 1
              rwa [one_smul, sub_add_cancel, eq_comm] at this
            simpa only [cs] using h)) (k r' + 2) q t
        exact ⟨W, by simp only [stackTaken, h, ite_false]; omega, fun x hx ht h' => h2 x hx ht h'.2⟩
    choose W₁ c1 w1 using fun r' => one r' q
    choose W₂ c2 w2 using fun r' => one r' (μ r q)
    refine ⟨Finset.univ.biUnion fun r' => W₁ r' ∪ (W₂ r').image (ν r).symm,
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r' _ => ?_), fun x hx ht h => ?_⟩
    · have := Finset.card_union_le (W₁ r') ((W₂ r').image (ν r).symm)
      have := Finset.card_image_le (s := W₂ r') (f := (ν r).symm)
      have := c1 r'; have := c2 r'
      omega
    · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
      rcases h with h | h <;> obtain ⟨r', h⟩ := (memD _).1 h
      · exact ⟨r', Or.inl (w1 r' x hx ht h)⟩
      · exact ⟨r', Or.inr ⟨_, w2 r' _ (by rw [hμ, hx]) (by rw [(H r).next, ht]) h, by simp⟩⟩
  obtain ⟨C, P, one, cC⟩ := exists_tree_of_counts (U := U) (D := D) (n := n) H hμ nofix round spot
    (fun r => by
      have h1 : n r + k r + 1 = Int.gcd (c r) m := (num r).2
      have := cU r; omega)
    (fun r hr => by rw [order]; exact fits r hr) (by rw [cQ]; exact sum)
  -- the stacks, one after the other
  have offD : ∀ x ∈ D, Off ν C x := fun x hx r =>
    ⟨fun h => (P.off r x h).1 hx, fun h => (P.off r _ h).2 (by simpa using hx)⟩
  have near : ∀ r j, ∀ i < k r, y r j + i • s ∈ D := fun r j i hi =>
    (memD _).2 ⟨r, by omega, j, i + 1, by omega, by rw [succ_nsmul]; abel⟩
  have window : ∀ r B, (∀ j, ∀ i < k r, Off ν B (y r j + i • s)) →
      Window s ν B r (y r 0) (y r 1) (y r 2) (k r) := fun r B h =>
    { comm := (H r).comm
      ab := y1 r
      bc := y2 r
      nab := fun h => absurd (inj r _ _ h) (by decide)
      nac := fun h => absurd (inj r _ _ h) (by decide)
      nbc := fun h => absurd (inj r _ _ h) (by decide)
      lt := by rw [order]; exact lt r
      off := fun i hi => ⟨h 0 i hi, h 1 i hi, h 2 i hi⟩ }
  have keep : ∀ {r r' B}, r' ≠ r → (W : Window s ν B r (y r 0) (y r 1) (y r 2) (k r)) → ∀ ε,
      (∀ j, ∀ i < k r', Off ν B (y r' j + i • s)) → ∀ j, ∀ i < k r',
        Off ν (put B r (stack s (y r 0) (y r 1) (k r) ε)) (y r' j + i • s) :=
    fun hr W ε o j i hi => (o j i hi).put W ε fun i' hi' =>
      ⟨apart _ _ hr j 0 i hi i' hi', apart _ _ hr j 1 i hi i' hi', apart _ _ hr j 2 i hi i' hi'⟩
  have o0 := fun r j i hi => offD _ (near r j i hi)
  have w0 := window 0 C (o0 0)
  obtain ⟨ε₀, one0⟩ := one.exists_stack P.ns (num 0).1 w0
  have ns0 := w0.noShared P.ns ε₀
  have w1 := window 1 _ (keep (by decide) w0 ε₀ (o0 1))
  obtain ⟨ε₁, one1⟩ := one0.exists_stack ns0 (num 1).1 w1
  have ns1 := w1.noShared ns0 ε₁
  have w2 := window 2 _ (keep (by decide) w1 ε₁ (keep (by decide) w0 ε₀ (o0 2)))
  obtain ⟨ε₂, one2⟩ := one1.exists_stack ns1 (num 2).1 w2
  have ns2 := w2.noShared ns1 ε₂
  set B := put _ 2 (stack s (y 2 0) (y 2 1) (k 2) ε₂) with hB
  let ε : Fin 3 → ℕ := ![ε₀, ε₁, ε₂]
  have memB : ∀ r x, x ∈ B r ↔ x ∈ C r ∨ ∃ i < k r, level s (y r 0) (y r 1) (ε r) i = x := by
    intro r x
    simp only [hB, mem_put, mem_stack]
    fin_cases r <;> simp [ε]
  -- the places and labels of a stack
  have lev : ∀ r i, ∃ j, level s (y r 0) (y r 1) (ε r) i = y r j + i • s ∧
      (j = 0 ↔ Even (i + ε r)) ∧ (j = 1 ↔ ¬ Even (i + ε r)) := fun r i => by
    simp only [level]
    by_cases h : Even (i + ε r)
    · exact ⟨0, by simp [h], by simp [h], by simp [h]⟩
    · exact ⟨1, by simp [h], by simp [h], by simp [h]⟩
  have lab : ∀ r i, L r (level s (y r 0) (y r 1) (ε r) i) = L r (y r 0) + i := fun r i => by
    have : L r (y r 1) = L r (y r 0) := by rw [← y1, (H r).next]
    simp only [level, (H r).add_nsmul]
    split_ifs <;> simp [this]
  have injL : ∀ r, ∀ i < k r, ∀ i' < k r, (L r (y r 0) + i : ZMod (Int.gcd (c r) m)) =
      L r (y r 0) + i' → i = i' := fun r i hi i' hi' h => by
    have h1 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (add_left_cancel h)
    have h2 := (num r).2
    simp only at h2
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  have fresh : ∀ r, ∀ x ∈ C r, ∀ i < k r, L r x ≠ L r (y r 0) + i := fun r x hx i hi h =>
    P.lab r x hx (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, h.symm⟩)
  have injB : ∀ r, Set.InjOn (L r) (B r) := by
    intro r x hx x' hx' h
    rcases (memB r x).1 hx with h1 | ⟨i, hi, rfl⟩ <;>
      rcases (memB r x').1 hx' with h2 | ⟨i', hi', rfl⟩
    · exact P.inj r h1 h2 h
    · exact (fresh r x h1 i' hi' (by rw [h, lab])).elim
    · exact (fresh r x' h2 i hi (by rw [← h, lab])).elim
    · rw [lab, lab] at h
      rw [injL r i hi i' hi' h]
  have cardB : ∀ r, (B r).card = n r + k r := fun r => by
    have e : B r = C r ∪ (Finset.range (k r)).image (level s (y r 0) (y r 1) (ε r)) := by
      ext x; simp [memB]
    have i1 : Set.InjOn (level s (y r 0) (y r 1) (ε r)) (Finset.range (k r)) :=
      fun i hi i' hi' h => injL r i (by simpa using hi) i' (by simpa using hi') (by
        rw [← lab, ← lab, h])
    rw [e, Finset.card_union_of_disjoint, cC, Finset.card_image_of_injOn i1, Finset.card_range]
    rw [Finset.disjoint_right]
    intro x hx h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    exact fresh r _ h i (Finset.mem_range.1 hi) (lab r i)
  have free : ∀ r, Free s (B r) := by
    intro r x hx hx'
    rcases (memB r x).1 hx with h1 | ⟨i, hi, rfl⟩ <;>
      rcases (memB r _).1 hx' with h2 | ⟨i', hi', h2⟩
    · exact P.free s0 r x h1 h2
    · obtain ⟨j, e, -⟩ := lev r i'
      refine (P.off r x h1).1 ((memD _).2 ⟨r, by omega, j, i', by omega, ?_⟩)
      rw [e] at h2
      rw [eq_sub_of_add_eq h2.symm]; abel
    · obtain ⟨j, e, -⟩ := lev r i
      refine (P.off r _ h2).1 ((memD _).2 ⟨r, by omega, j, i + 2, by omega, ?_⟩)
      rw [e, add_nsmul, two_nsmul]; abel
    · obtain ⟨j, e, e0, e1⟩ := lev r i
      obtain ⟨j', e', e0', e1'⟩ := lev r i'
      rw [e, e', add_assoc (y r j), ← succ_nsmul] at h2
      obtain rfl := inj r j' j (by
        have := congrArg (cls s) h2
        simpa only [cls_height] using this)
      have := height_inj (by rw [order]; exact hi'.trans (lt r))
        (by rw [order]; have := lt r; omega) h2
      subst this
      have h3 := e0.symm.trans e0'
      rw [Nat.even_iff, Nat.even_iff] at h3
      omega
  refine isHamiltonDecomposableInto_of_squares hd hm T dis hG hν free ns2
    (fun r => (H r).one_of_injOn s0 (free r) (injB r) ?_) one2
  rw [cardB]; exact (num r).2

/-- **A step `s` and three others, each of which generates the group together with `s`**: if there
is room for a tree and three stacks, the graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_stacked_tours {u : Fin 3 → A}
    (hd : 3 ≤ (AddSubgroup.zmultiples s).index) (hm : 3 ≤ addOrderOf s)
    (gen : ∀ r, AddSubgroup.closure {s, u r} = ⊤) (ne : ∀ r r', r ≠ r' → u r ≠ u r' ∧ u r ≠ -u r')
    {k n : Fin 3 → ℕ} (room : Stacked (AddSubgroup.zmultiples s).index (addOrderOf s)
      (fun r => (AddSubgroup.zmultiples (u r)).index) k n)
    (hG : ∀ v w, G.Adj v w ↔ (∃ r, (circulantGraph {u r}).Adj v w) ∨
      (circulantGraph {s}).Adj v w) : PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 4 := by
  obtain ⟨c, T, dis, hG', ix⟩ := exists_tours_of_steps hd (by omega) gen ne hG
  rw [ix] at room
  exact isHamiltonDecomposableInto_of_stacks hd hm rfl T dis hG' room

/-- **Long tours leave room.** The numbers of tours add up to `d + 2` or more, `d` is odd or the
sum is even with `d`, and each tour has at least `d + 12` places in each class. -/
theorem stacked_of_le {d m : ℕ} {g : Fin 3 → ℕ} (hd : 3 ≤ d) (pos : ∀ r, 0 < g r)
    (sum : d + 2 ≤ ∑ r, g r) (par : Odd d ∨ Even (d + ∑ r, g r))
    (room : ∀ r, (d + 12) * g r ≤ m) : ∃ k n, Stacked d m g k n := by
  obtain ⟨M, hM, r₀, h₀⟩ : ∃ M, (∀ r, g r ≤ M) ∧ ∃ r, g r = M := by
    obtain ⟨r, -, h⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
    exact ⟨g r, fun r' => h r' (Finset.mem_univ _), r, rfl⟩
  have big : (d + 12) * M ≤ m := h₀ ▸ room r₀
  have big' : 15 * M ≤ m := (Nat.mul_le_mul_right M (by omega)).trans big
  rw [Fin.sum_univ_three] at sum par
  -- the halves of the stacks, the first as large as possible, then the second
  obtain ⟨q, hq⟩ : ∃ q, q = (g 0 + g 1 + g 2 - (d + 2)) / 2 := ⟨_, rfl⟩
  have p0 := pos 0; have p1 := pos 1; have p2 := pos 2
  obtain ⟨a, b, c, ha, hb, hc, abc⟩ : ∃ a b c, 2 * a + 1 ≤ g 0 ∧ 2 * b + 1 ≤ g 1 ∧
      2 * c + 1 ≤ g 2 ∧ a + b + c = q :=
    ⟨min q ((g 0 - 1) / 2), min (q - min q ((g 0 - 1) / 2)) ((g 1 - 1) / 2),
      q - min q ((g 0 - 1) / 2) - min (q - min q ((g 0 - 1) / 2)) ((g 1 - 1) / 2),
      by omega, by omega, by omega, by omega⟩
  let k : Fin 3 → ℕ := ![2 * a, 2 * b, 2 * c]
  let n : Fin 3 → ℕ := fun r => g r - 1 - k r
  have kg : ∀ r, k r + 1 ≤ g r := by
    intro r; fin_cases r <;> simp only [k] <;> assumption
  have kM : ∀ r, k r + 1 ≤ M := fun r => (kg r).trans (hM r)
  have sn : ∑ r, n r + 1 = d ∨ Odd d ∧ ∑ r, n r = d := by
    have e : ∑ r, n r + 3 + 2 * q = g 0 + g 1 + g 2 := by
      have h0 : 2 * a + 1 ≤ g 0 := ha
      simp only [Fin.sum_univ_three, n, k, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      omega
    rw [Nat.odd_iff, Nat.even_iff] at par
    rw [Nat.odd_iff]
    omega
  have cr : ∀ r r', cross (k r) (k r') ≤ 3 * (k r + k r') := fun r r' => by
    unfold cross; split_ifs <;> omega
  refine ⟨k, n, fun r => ⟨?_, ?_⟩, sn, ?_, ?_, fun r hr => ?_⟩
  · fin_cases r <;> simp [k]
  · have := kg r; simp only [n]; omega
  · have := cr 1 0; have := kM 1; have := kM 0; omega
  · have := cr 2 0; have := cr 2 1; have := kM 2; have := kM 1; have := kM 0; omega
  · have gp := pos r
    -- how many times the most tours are those of this step
    obtain ⟨K, hK⟩ : ∃ K, K = M / g r := ⟨_, rfl⟩
    have K1 : 1 ≤ K := by rw [hK]; exact (Nat.one_le_div_iff gp).2 (hM r)
    have K2 : K * g r ≤ M := by rw [hK]; exact Nat.div_mul_le_self _ _
    have st : ∀ r', stackTaken (k r') (g r) ≤ 2 * (K + 1) := fun r' => by
      unfold stackTaken
      split_ifs
      · omega
      · refine Nat.mul_le_mul_left 2 ?_
        rw [hK, ← Nat.add_div_right _ gp]
        exact Nat.div_le_div_right (by have := kM r'; omega)
    have h1 : ∑ r', stackTaken (k r') (g r) ≤ 6 * (K + 1) := by
      rw [Fin.sum_univ_three]
      have := st 0; have := st 1; have := st 2; omega
    have h2 : ∑ r' ∈ Finset.univ.erase r, n r' + 1 ≤ d := by
      have := Finset.add_sum_erase Finset.univ n (Finset.mem_univ r)
      omega
    have h3 : (d + 12) * K ≤ m / g r := (Nat.le_div_iff_mul_le gp).2 (by
      rw [mul_assoc]; exact (Nat.mul_le_mul_left _ K2).trans big)
    have h4 : (d + 6) * 1 ≤ (d + 6) * K := Nat.mul_le_mul_left _ K1
    have h5 : (d + 12) * K = (d + 6) * K + 6 * K := by ring
    omega

end LiftedTours
