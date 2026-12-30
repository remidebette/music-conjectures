module

public import MusicConjectures.Paths.WrapLayers

/-!
# Six neighbours, two exchanges in one gap that both join

`AnyLayers.lean` joins the steep tours with one exchange in each gap, so `x` layers serve for `x`
tours at most. Each gap holds two exchanges, one for each tour of the layer. Here both may join
tours, and `x` layers serve for up to `2 x - 1` tours.

* `exists_double`: with three steep tours or more, some gap can hold two exchanges that both join.
* `exists_finish`: with two steep tours and no parity obstruction, one gap can hold an exchange that
  joins them and one that changes nothing.
* `layered_double`, `isHamiltonDecomposableInto_of_layers_double`,
  `isHamiltonDecomposableInto_clock_double`: three Hamilton cycles.

Both lemmas move an edge of the layer by `s`, the shift from the last layer back to the first: the
tours and their directions do not change, and the moved edges do not touch one another.

These are cases of Alspach's conjecture (B. Alspach, Research problem 59, Discrete Math. 50 (1984),
p. 115), with the construction of M. Dean, *On Hamilton cycle decomposition of 6-regular circulant
graphs*, Graphs Combin. 22 (2006) 331–340, Lemmas 3.1 and 3.2 pp. 336–340, and our own choice of the
exchanges. The preprint of Q. Peng and P. Wu, *Hamilton decompositions of six-regular abelian Cayley
graphs* (December 2026), Theorem 1, claims every case with six neighbours. It is not refereed and we
know of no confirmation. Nothing here uses it.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers

universe u

variable {T : Type u} [AddCommGroup T] {m : ℕ} {C : Bool → SimpleGraph T} {s : T}
  {c : T → T} {δ : T → Bool}

/-! ### Edges moved by `s` -/

/-- The edges of the two cycles together are kept by the move `s`. -/
def Moved (C : Bool → SimpleGraph T) (s : T) : Prop :=
  ∀ r u v, (C r).Adj u v → ∃ r', (C r').Adj (u + s) (v + s)

theorem Moved.nsmul (h : Moved C s) {r : Bool} {u v : T} (huv : (C r).Adj u v) (k : ℕ) :
    ∃ r', (C r').Adj (u + k • s) (v + k • s) := by
  induction k with
  | zero => exact ⟨r, by simpa using huv⟩
  | succ k ih =>
    obtain ⟨r', h'⟩ := ih
    obtain ⟨r'', h''⟩ := h _ _ _ h'
    exact ⟨r'', by simpa only [succ_nsmul, add_assoc] using h''⟩

theorem apply_nsmul {X : Type*} {f : T → X} (h : ∀ t, f (t + s) = f t) (t : T) (k : ℕ) :
    f (t + k • s) = f t := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, ← add_assoc, h, ih]

variable [DecidableEq T]

/-- The first `n` multiples of `s` are different. -/
def Free (s : T) (n : ℕ) : Prop := ∀ i < n, ∀ j < n, i • s = j • s → i = j

omit [DecidableEq T] in
/-- Three places of the family `u + k s, v + k s`: an edge between two tours meets two at most. -/
theorem exists_apart (hc : ∀ t, c (t + s) = c t) {n i j k : ℕ} (hs : Free s n) (hi : i < n)
    (hj : j < n) (hk : k < n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {p q : T} (hpq : c p ≠ c q)
    (u v : T) : ∃ l, (l = i ∨ l = j ∨ l = k) ∧ p ≠ u + l • s ∧ p ≠ v + l • s ∧ q ≠ u + l • s ∧
      q ≠ v + l • s := by
  have inj : ∀ {w : T} {l l' : ℕ}, l < n → l' < n → l ≠ l' → w + l • s ≠ w + l' • s :=
    fun h1 h2 h3 h => h3 (hs _ h1 _ h2 (add_left_cancel h))
  have cu := apply_nsmul hc u
  have cv := apply_nsmul hc v
  by_contra h
  push Not at h
  have a1 := h i (by simp)
  have a2 := h j (by simp)
  have a3 := h k (by simp)
  have u1 := inj (w := u) hi hj hij
  have u2 := inj (w := u) hi hk hik
  have u3 := inj (w := u) hj hk hjk
  have v1 := inj (w := v) hi hj hij
  have v2 := inj (w := v) hi hk hik
  have v3 := inj (w := v) hj hk hjk
  have c1 := cu i
  have c2 := cu j
  have c3 := cu k
  have d1 := cv i
  have d2 := cv j
  have d3 := cv k
  clear h inj cu cv hs hc
  generalize u + i • s = ui at *
  generalize u + j • s = uj at *
  generalize u + k • s = uk at *
  generalize v + i • s = vi at *
  generalize v + j • s = vj at *
  generalize v + k • s = vk at *
  grind

variable [Fintype T]

/-- **Two exchanges that both join, for one gap.** -/
theorem exists_double (hC : ∀ r, (C r).Connected) (hM : Moved C s) (hc : ∀ t, c (t + s) = c t)
    (hs : Free s 3) (h3 : 3 ≤ count c) : ∃ r p q u v, (C r).Adj p q ∧ (C !r).Adj u v ∧
      c p ≠ c q ∧ glue c p q u ≠ glue c p q v ∧ p ≠ u ∧ p ≠ v ∧ q ≠ u ∧ q ≠ v := by
  obtain ⟨p, q, hpq, hne⟩ := exists_cross (c := c) (hC false) fun h => by
    have := count_le_one.2 h; omega
  obtain ⟨w, hw1, hw2⟩ : ∃ w, c w ≠ c p ∧ c w ≠ c q := by
    by_contra h
    push Not at h
    have : Finset.univ.image c ⊆ {c p, c q} := by
      intro y hy
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hy
      have := h t
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have := (Finset.card_le_card this).trans Finset.card_le_two
    unfold count at h3
    omega
  obtain ⟨r0, h0⟩ := hM.nsmul hpq 0
  obtain ⟨r1, h1⟩ := hM.nsmul hpq 1
  obtain ⟨r2, h2⟩ := hM.nsmul hpq 2
  obtain ⟨r, i, j, hi, hj, hij, ai, aj⟩ : ∃ r i j, i < 3 ∧ j < 3 ∧ i ≠ j ∧
      (C r).Adj (p + i • s) (q + i • s) ∧ (C r).Adj (p + j • s) (q + j • s) := by
    rcases (by decide : ∀ a b c : Bool, a = b ∨ a = c ∨ b = c) r0 r1 r2 with rfl | rfl | rfl
    exacts [⟨_, 0, 1, by omega, by omega, by omega, h0, h1⟩,
      ⟨_, 0, 2, by omega, by omega, by omega, h0, h2⟩,
      ⟨_, 1, 2, by omega, by omega, by omega, h1, h2⟩]
  -- the other cycle leaves the tour of `w`
  obtain ⟨u, v, huv, hcu, hcv⟩ : ∃ u v, (C !r).Adj u v ∧ c u = c w ∧ c v ≠ c w := by
    obtain ⟨u, v, huv, hne⟩ : ∃ u v, (C !r).Adj u v ∧ (c u = c w) ≠ (c v = c w) := by
      by_contra h
      push Not at h
      exact hw1 (((const_of_adj (hC !r) (f := fun t => c t = c w) h) p w).mpr rfl).symm
    by_cases h : c u = c w
    · exact ⟨u, v, huv, h, fun h' => hne (by simp [h, h'])⟩
    · refine ⟨v, u, huv.symm, ?_, h⟩
      by_contra h'
      exact hne (by simp [h, h'])
  have cp := apply_nsmul hc p
  have cq := apply_nsmul hc q
  -- `v` touches one of the two moved edges at most
  obtain ⟨l, al, v1, v2⟩ : ∃ l, (C r).Adj (p + l • s) (q + l • s) ∧ p + l • s ≠ v ∧
      q + l • s ≠ v := by
    have e1 : p + i • s ≠ p + j • s := fun h => hij (hs _ hi _ hj (add_left_cancel h))
    have e2 : q + i • s ≠ q + j • s := fun h => hij (hs _ hi _ hj (add_left_cancel h))
    have p1 := cp i
    have p2 := cp j
    have q1 := cq i
    have q2 := cq j
    by_cases h : p + i • s ≠ v ∧ q + i • s ≠ v
    · exact ⟨i, ai, h⟩
    · refine ⟨j, aj, ?_, ?_⟩ <;> intro h' <;> refine h ⟨?_, ?_⟩ <;> intro h'' <;> grind
  refine ⟨r, _, _, u, v, al, huv, by rwa [cp, cq], ?_, ?_, v1, ?_, v2⟩
  · simp only [glue, cp, cq]
    grind
  · rintro h; rw [← h, cp] at hcu; exact hw1 hcu.symm
  · rintro h; rw [← h, cq] at hcu; exact hw2 hcu.symm

/-- **One exchange that joins the last two tours and one that is neutral, for one gap.** -/
theorem exists_finish (hC : ∀ r, (C r).Connected) (hM : Moved C s) (hc : ∀ t, c (t + s) = c t)
    (hδ : ∀ t, δ (t + s) = δ t) (hs : Free s 5) (h2 : count c = 2) (hB : ¬ Blocked C s) :
    ∃ r p q u v, (C r).Adj p q ∧ (C !r).Adj u v ∧ c p ≠ c q ∧
      turned c δ p q u = turned c δ p q v ∧ p ≠ u ∧ p ≠ v ∧ q ≠ u ∧ q ≠ v := by
  have h2' : ¬ ∀ t t', c t = c t' := fun h => by have := count_le_one.2 h; omega
  have cross := fun r => exists_cross (c := c) (hC r) h2'
  -- when the exchange at `p q` makes `u v` neutral
  have inner : ∀ {p q u v}, c u = c v → δ u = δ v → turned c δ p q u = turned c δ p q v :=
    fun h1 h2 => by simp only [turned, h1, h2]
  have outer : ∀ {p q u v}, c p ≠ c q → c u ≠ c v → ((δ u = δ v) ↔ δ p ≠ δ q) →
      turned c δ p q u = turned c δ p q v := by
    intro p q u v hpq huv h
    have a := two_labels h2 hpq u
    have b := two_labels h2 hpq v
    simp only [turned]
    rcases a with a | a <;> rcases b with b | b
    · exact absurd (a.trans b.symm) huv
    · rw [ite_eq_right (by rwa [a]), ite_eq_left b]
      revert h; cases δ u <;> cases δ v <;> cases δ p <;> cases δ q <;> simp
    · rw [ite_eq_left a, ite_eq_right (by rwa [b])]
      revert h; cases δ u <;> cases δ v <;> cases δ p <;> cases δ q <;> simp
    · exact absurd (a.trans b.symm) huv
  by_contra goal
  -- of five moved copies of an edge, three are in one cycle
  have use : ∀ {r₀ u v}, (C r₀).Adj u v → ∃ r, (∃ l : ℕ, (C r).Adj (u + l • s) (v + l • s)) ∧
      ∀ p q, (C !r).Adj p q → c p ≠ c q → turned c δ p q u ≠ turned c δ p q v := by
    intro r₀ u v huv
    choose b hb using fun k => hM.nsmul huv k
    obtain ⟨r, i, j, k, hi, hj, hk, hij, hik, hjk, e1, e2, e3⟩ : ∃ r i j k, i < 5 ∧ j < 5 ∧ k < 5 ∧
        i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ b i = r ∧ b j = r ∧ b k = r := by
      have t : ∀ b0 b1 b2 b3 b4 : Bool, ∃ r, ∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
          ![b0, b1, b2, b3, b4] i = r ∧ ![b0, b1, b2, b3, b4] j = r ∧
            ![b0, b1, b2, b3, b4] k = r := by decide +kernel
      obtain ⟨r, i, j, k, h1, h2, h3, h4, h5, h6⟩ := t (b 0) (b 1) (b 2) (b 3) (b 4)
      have e : ∀ i : Fin 5, ![b 0, b 1, b 2, b 3, b 4] i = b i := by
        intro i; fin_cases i <;> rfl
      rw [e] at h4 h5 h6
      exact ⟨r, i, j, k, i.2, j.2, k.2, fun h => h1 (Fin.ext h), fun h => h2 (Fin.ext h),
        fun h => h3 (Fin.ext h), h4, h5, h6⟩
    refine ⟨r, ⟨i, e1 ▸ hb i⟩, fun p q hpq hne h => goal ?_⟩
    obtain ⟨l, hl, g1, g2, g3, g4⟩ := exists_apart hc hs hi hj hk hij hik hjk hne u v
    have al : (C r).Adj (u + l • s) (v + l • s) := by
      rcases hl with rfl | rfl | rfl
      exacts [e1 ▸ hb _, e2 ▸ hb _, e3 ▸ hb _]
    refine ⟨!r, p, q, _, _, hpq, by rwa [Bool.not_not], hne, ?_, g1, g2, g3, g4⟩
    simp only [turned, apply_nsmul hc, apply_nsmul hδ] at h ⊢
    exact h
  -- inside one tour, every edge joins opposite directions
  have int : ∀ {r u v}, (C r).Adj u v → c u = c v → δ u ≠ δ v := fun huv h h' => by
    obtain ⟨r, -, h3⟩ := use huv
    obtain ⟨p, q, hpq, hne⟩ := cross !r
    exact h3 p q hpq hne (inner h h')
  -- edges of both kinds between the two tours
  obtain ⟨r₁, x, y, hxy, xy1, xy2⟩ : ∃ r x y, (C r).Adj x y ∧ c x ≠ c y ∧ δ x = δ y := by
    by_contra h
    push Not at h
    refine hB ⟨δ, hδ, fun r u v huv => ?_⟩
    by_cases h' : c u = c v
    exacts [int huv h', h r u v huv h']
  obtain ⟨r₂, z, w, hzw, zw1, zw2⟩ : ∃ r z w, (C r).Adj z w ∧ c z ≠ c w ∧ δ z ≠ δ w := by
    by_contra h
    push Not at h
    refine hB ⟨turned c δ x y, fun t => by simp only [turned, hc, hδ], fun r u v huv => ?_⟩
    have k := int huv
    have k' := h r u v huv
    have a := two_labels h2 xy1 u
    have b := two_labels h2 xy1 v
    simp only [turned, xy2]
    by_cases h' : c u = c v
    · have := k h'
      simp only [h']
      split_ifs
      · revert this; cases δ u <;> cases δ v <;> simp
      · exact this
    · have := k' h'
      rcases a with a | a <;> rcases b with b | b
      · exact absurd (a.trans b.symm) h'
      · rw [ite_eq_right (by rwa [a]), ite_eq_left b, this]; cases δ v <;> cases δ y <;> simp
      · rw [ite_eq_left a, ite_eq_right (by rwa [b]), this]; cases δ v <;> cases δ y <;> simp
      · exact absurd (a.trans b.symm) h'
  obtain ⟨r, -, hX⟩ := use hxy
  obtain ⟨r', ⟨l, hl⟩, hY⟩ := use hzw
  obtain ⟨p, q, hpq, hne⟩ := cross !r
  by_cases h : r' = r
  · subst h
    by_cases h : δ p = δ q
    · exact hY p q hpq hne (outer hne zw1 (by simp [zw2, h]))
    · exact hX p q hpq hne (outer hne xy1 (by simp [xy2, h]))
  · obtain rfl : r' = !r := by cases r <;> cases r' <;> simp at h ⊢
    have cl : c (z + l • s) ≠ c (w + l • s) := by rwa [apply_nsmul hc, apply_nsmul hc]
    exact hX _ _ hl cl (outer cl xy1 (by simp [xy2, apply_nsmul hδ, zw2]))

/-! ### Stages with two exchanges in the lowest gaps -/

section put

variable {e : Bool → ℕ → Option (T × T)}
  {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} (S : State C m ∅ e σ)
  (L : Level m ∅ s e σ c δ) {r : Bool} {g : ℕ} {p q : T} (hg : g ≤ m) (h0 : e r g = none)
  (ha : ∀ p' q', e (!r) g = some (p', q') → p ≠ p' ∧ p ≠ q' ∧ q ≠ p' ∧ q ≠ q')
  (hC : (C r).Adj p q)
include S L hg h0 ha hC

theorem State.put_merge (hpq : c p ≠ c q) :
    State C m ∅ (LayerStages.put e r g p q) (exch σ (pt m g p) (pt m g q)) ∧
      Level m ∅ s (LayerStages.put e r g p q) (exch σ (pt m g p) (pt m g q)) (glue c p q)
        (turned c δ p q) := by
  obtain ⟨w1, w2⟩ := S.whole_pair h0 ha hg
  refine ⟨S.put h0 ha hg hC (by simp) fun g' p' q' _ h h' => ?_, L.merge S hg w1 w2 hpq⟩
  have := (L.entry h).1
  rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hpq this, hpq this.symm]

theorem State.put_neutral (hd : δ p = δ q) (hc : ∀ t t', c t = c t') :
    State C m ∅ (LayerStages.put e r g p q) (exch σ (pt m g p) (pt m g q)) ∧
      One (up m s) (exch σ (pt m g p) (pt m g q)) := by
  obtain ⟨w1, w2⟩ := S.whole_pair h0 ha hg
  refine ⟨S.put h0 ha hg hC (by simp) fun g' p' q' _ h h' => ?_, L.neutral S hg w1 w2 hC.ne hd hc⟩
  have := (L.entry h).2
  rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [this hd, this hd.symm]

end put

/-- The first cycle is exchanged in the gaps below `j`, the second in those below `d`. -/
def Low (C : Bool → SimpleGraph T) (m : ℕ) (s : T) (j d : ℕ) (c : T → T) (δ : T → Bool) : Prop :=
  ∃ e σ, State C m ∅ e σ ∧ Level m ∅ s e σ c δ ∧
    (∀ g, e false g ≠ none ↔ g < j) ∧ ∀ g, e true g ≠ none ↔ g < d

omit [Fintype T] [DecidableEq T] in
theorem Low.dir {j d : ℕ} (H : Low C m s j d c δ) (t : T) : δ (t + s) = δ t :=
  let ⟨_, _, _, L, _⟩ := H; L.dir t

omit [Fintype T] [DecidableEq T] in
theorem Low.label {j d : ℕ} (H : Low C m s j d c δ) (t : T) : c (t + s) = c t :=
  let ⟨_, _, _, L, _⟩ := H; L.label t

omit [Fintype T] [DecidableEq T] in
theorem Low.start (h1 : ∀ t, c (t + s) = c t)
    (h2 : ∀ t t', c t = c t' → ∃ k : ℕ, t' = t + k • s) : Low C m s 0 0 c fun _ => false :=
  ⟨_, _, State.start, Level.start h1 h2, by simp, by simp⟩

theorem Low.one {j d : ℕ} (H : Low C m s j d c δ) (hC : (C false).Connected) (hj : j < m)
    (hd : d ≤ j) (h2 : 2 ≤ count c) :
    ∃ c' δ', Low C m s (j + 1) d c' δ' ∧ count c' + 1 = count c := by
  obtain ⟨e, σ, S, L, e1, e2⟩ := H
  obtain ⟨p, q, hpq, hne⟩ := exists_cross (c := c) hC fun h => by
    have := count_le_one.2 h; omega
  have no1 : e false j = none := by by_contra h; exact lt_irrefl j ((e1 j).1 h)
  have no2 : e true j = none := by by_contra h; exact absurd ((e2 j).1 h) (by omega)
  obtain ⟨S', L'⟩ := S.put_merge L hj.le no1 (fun p' q' h => by
    rw [Bool.not_false, no2] at h; cases h) hpq hne
  refine ⟨_, _, ⟨_, _, S', L', fun g => ?_, fun g => ?_⟩, count_glue hne⟩
  · by_cases h : g = j
    · simp [put, h]
    · simp only [put, h, and_false, ite_false, e1]; omega
  · simp [put, e2]

theorem Low.ones {j d : ℕ} (hC : (C false).Connected) (hd : d ≤ j) (n : ℕ)
    (H : Low C m s j d c δ) (hj : j + n ≤ m) (h2 : n < count c) :
    ∃ c' δ', Low C m s (j + n) d c' δ' ∧ count c' + n = count c := by
  induction n with
  | zero => exact ⟨c, δ, H, rfl⟩
  | succ n ih =>
    obtain ⟨c', δ', H', h⟩ := ih (by omega) (by omega)
    obtain ⟨c'', δ'', H'', h'⟩ := H'.one hC (by omega) (by omega) (by omega)
    exact ⟨c'', δ'', H'', by omega⟩

theorem Low.two {j : ℕ} (H : Low C m s j j c δ) (hC : ∀ r, (C r).Connected) (hM : Moved C s)
    (hs : Free s 3) (hj : j < m) (h3 : 3 ≤ count c) :
    ∃ c' δ', Low C m s (j + 1) (j + 1) c' δ' ∧ count c' + 2 = count c := by
  obtain ⟨r, p, q, u, v, hpq, huv, h1, h2, a1, a2, a3, a4⟩ := exists_double hC hM H.label hs h3
  obtain ⟨e, σ, S, L, e1, e2⟩ := H
  have no : ∀ r, e r j = none := by
    rintro (_ | _) <;> by_contra h
    exacts [lt_irrefl j ((e1 j).1 h), lt_irrefl j ((e2 j).1 h)]
  obtain ⟨S', L'⟩ := S.put_merge L hj.le (no r) (fun p' q' h => by rw [no] at h; cases h) hpq h1
  obtain ⟨S'', L''⟩ := S'.put_merge L' hj.le (r := !r) (by simp [put, no]) (fun p' q' h => by
    simp only [Bool.not_not, put, and_self, ite_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨a1.symm, a3.symm, a2.symm, a4.symm⟩) huv h2
  refine ⟨_, _, ⟨_, _, S'', L'', fun g => ?_, fun g => ?_⟩, by
    have := count_glue h1; have := count_glue h2; omega⟩
  all_goals
    by_cases h : g = j
    · cases r <;> simp [put, h]
    · simp only [put, h, and_false, ite_false, e1, e2]; omega

theorem Low.twos (hC : ∀ r, (C r).Connected) (hM : Moved C s) (hs : Free s 3) (n : ℕ)
    (H : Low C m s 0 0 c δ) (hj : n ≤ m) (h3 : 2 * n < count c) :
    ∃ c' δ', Low C m s n n c' δ' ∧ count c' + 2 * n = count c := by
  induction n with
  | zero => exact ⟨c, δ, H, rfl⟩
  | succ n ih =>
    obtain ⟨c', δ', H', h⟩ := ih (by omega) (by omega)
    obtain ⟨c'', δ'', H'', h'⟩ := H'.two hC hM hs (by omega) (by omega)
    exact ⟨c'', δ'', H'', by omega⟩

/-- **More tours than layers.** `n` steep tours at the start, `m + 1` layers. For `n` odd,
`m < n ≤ 2 m + 1`; for `n` even, `m < n ≤ 2 m`, and nothing in the way. -/
theorem exists_ready_double (hC : ∀ r, (C r).Connected) (hM : Moved C s)
    (h1 : ∀ t, c (t + s) = c t) (h2 : ∀ t t', c t = c t' → ∃ k : ℕ, t' = t + k • s) (hm : 1 ≤ m)
    (hn : m < count c) (h : (count c % 2 = 1 ∧ count c ≤ 2 * m + 1 ∧ Free s 3) ∨
      (count c % 2 = 0 ∧ count c ≤ 2 * m ∧ Free s 5 ∧ ¬ Blocked C s)) :
    ∃ e σ d l, State C m ∅ e σ ∧ One (up m s) σ ∧ (∀ g < m, e false g ≠ none) ∧
      (∀ g < m, e true g ≠ none ↔ g < d ∨ l ≤ g) ∧ (∀ r, e r m = none) ∧ d ≤ l ∧ l ≤ m ∧
        (l - d) % 2 = 0 ∧ (2 * m ≤ count c → d = l) := by
  have H : Low C m s 0 0 c fun _ => false := Low.start h1 h2
  rcases h with ⟨ho, hn2, hs⟩ | ⟨ho, hn2, hs, hB⟩
  · obtain ⟨c₁, δ₁, H₁, e₁⟩ := H.twos hC hM hs (count c - m - 1) (by omega) (by omega)
    obtain ⟨c₂, δ₂, H₂, e₂⟩ := Low.ones (hC false) le_rfl (2 * m + 1 - count c) H₁ (by omega)
      (by omega)
    obtain ⟨e, σ, S, L, f1, f2⟩ := H₂
    refine ⟨e, σ, count c - m - 1, m, S, ?_, fun g hg => (f1 g).2 (by omega), fun g hg => ?_, ?_,
      by omega, le_rfl, by omega, by omega⟩
    · have one := count_le_one.1 (show count c₂ ≤ 1 by omega)
      rintro P hP ⟨a, β⟩ ⟨a', β'⟩
      obtain ⟨g₁, hg1, t, rfl⟩ := exists_pt a
      obtain ⟨g₂, hg2, t', rfl⟩ := exists_pt a'
      exact L.same hP _ _ hg1 hg2 (one _ _)
    · rw [f2]; omega
    · rintro (_ | _) <;> by_contra h
      · have := (f1 m).1 h; omega
      · have := (f2 m).1 h; omega
  · have hs3 : Free s 3 := fun i hi j hj => hs i (by omega) j (by omega)
    obtain ⟨c₁, δ₁, H₁, e₁⟩ := H.twos hC hM hs3 (count c - m - 1) (by omega) (by omega)
    obtain ⟨c₂, δ₂, H₂, e₂⟩ := Low.ones (hC false) le_rfl (2 * m - count c) H₁ (by omega) (by omega)
    obtain ⟨r, p, q, u, v, hpq, huv, k1, k2, a1, a2, a3, a4⟩ :=
      exists_finish hC hM H₂.label H₂.dir hs (by omega) hB
    obtain ⟨e, σ, S, L, f1, f2⟩ := H₂
    have no : ∀ r, ∀ g, m - 1 ≤ g → e r g = none := by
      rintro (_ | _) g hg <;> by_contra h
      · have := (f1 g).1 h; omega
      · have := (f2 g).1 h; omega
    obtain ⟨S', L'⟩ := S.put_merge L (g := m - 1) (by omega) (no r _ le_rfl)
      (fun p' q' h => by rw [no _ _ le_rfl] at h; cases h) hpq k1
    obtain ⟨S'', one⟩ := S'.put_neutral L' (g := m - 1) (by omega) (r := !r)
      (by simp [put, no _ _ le_rfl]) (fun p' q' h => by
        simp only [Bool.not_not, put, and_self, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨a1.symm, a3.symm, a2.symm, a4.symm⟩) huv k2 (glue_two (by omega) k1)
    refine ⟨_, _, count c - m - 1, m - 1, S'', one, fun g hg => ?_, fun g hg => ?_, fun r' => ?_,
      by omega, by omega, by omega, by omega⟩
    · by_cases h : g = m - 1
      · cases r <;> simp [put, h]
      · simp only [put, h, and_false, ite_false]; exact (f1 g).2 (by omega)
    · by_cases h : g = m - 1
      · cases r <;> simp [put, h]
      · simp only [put, h, and_false, ite_false, f2]; omega
    · simp only [put, show m ≠ m - 1 by omega, and_false, ite_false]; exact no r' m (by omega)

/-! ### Groups -/

section group

variable {A : Type u} [AddCommGroup A]

open ColourSwitch in
/-- **More tours than layers.** `x ≥ 3` layers, each with the steps `p` and `q`, that lead back to
the first layer moved by `s`. The steep steps alone make `n ≥ x` tours of `x o` places. There are
three Hamilton cycles if `n` is odd, `n ≤ 2 x - 1` and `o ≥ 3`, or if `n` is even, `n ≤ 2 x - 2`,
`o ≥ 5` and no homomorphism to `ZMod 2` sends `p` and `q` to 1 and `s` to 0. A layer has 17 places
or more, unless `n` is one of the two bounds. -/
theorem layered_double [Finite A] {p q s : A} (st : Steps p q)
    (hpq : AddSubgroup.closure {p, q} = ⊤) {x : ℕ} (hx : 3 ≤ x)
    (hA : 17 ≤ Nat.card A ∨ 2 * x - 2 ≤ (AddSubgroup.zmultiples s).index)
    (hn : x ≤ (AddSubgroup.zmultiples s).index)
    (h : (Odd (AddSubgroup.zmultiples s).index ∧ (AddSubgroup.zmultiples s).index ≤ 2 * x - 1 ∧
        3 ≤ addOrderOf s) ∨
      (Even (AddSubgroup.zmultiples s).index ∧ (AddSubgroup.zmultiples s).index ≤ 2 * x - 2 ∧
        5 ≤ addOrderOf s ∧ ¬ ∃ φ : A →+ ZMod 2, φ p = 1 ∧ φ q = 1 ∧ φ s = 0)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (circulantGraph {p, q}) x ⊔ steep (Equiv.addRight s) x) 3 := by
  classical
  have := Fintype.ofFinite A
  obtain ⟨m, rfl⟩ : ∃ m, x = m + 1 := ⟨x - 1, by omega⟩
  obtain ⟨C, hC, hd, hsup⟩ := exists_two_cycles st hpq
  obtain ⟨c, hcount, hc⟩ := exists_labels s
  have free : ∀ n ≤ addOrderOf s, Free s n := fun n hn i hi j hj h =>
    nsmul_injOn_Iio_addOrderOf (show i < _ by omega) (show j < _ by omega) h
  have hM : Moved C s := fun r u v huv => by
    have h1 : (C false ⊔ C true).Adj u v := by cases r <;> simp [huv]
    rw [hsup, circulantGraph_adj] at h1
    have h2 : (circulantGraph {p, q}).Adj (u + s) (v + s) := by
      rw [circulantGraph_adj, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
      exact ⟨fun h => h1.1 (add_right_cancel h), h1.2⟩
    rw [← hsup] at h2
    rcases h2 with h2 | h2
    exacts [⟨_, h2⟩, ⟨_, h2⟩]
  have way : (count c % 2 = 1 ∧ count c ≤ 2 * m + 1 ∧ Free s 3) ∨
      (count c % 2 = 0 ∧ count c ≤ 2 * m ∧ Free s 5 ∧ ¬ Blocked C s) := by
    rw [hcount]
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, hφ⟩
    · exact Or.inl ⟨Nat.odd_iff.1 h1, by omega, free _ h3⟩
    · exact Or.inr ⟨Nat.even_iff.1 h1, by omega, free _ h3, fun h =>
        hφ (exists_hom_of_blocked st hpq hsup h)⟩
  obtain ⟨e, σ, d, l, S, h1, f1, f2, f3, hdl, hl, hpar, hfull⟩ :=
    exists_ready_double (fun r => (hC r).connected) hM (fun t => (hc _ _).2 (exists_nsmul_neg t s))
      (fun t t' => (hc t t').1) (by omega) (by omega) way
  have none' : ∀ g, d ≤ g → g < l → e true g = none := fun g h3 h4 => by
    by_contra h'
    have := (f2 g (by omega)).1 h'
    omega
  obtain ⟨e', σ', S', h1', g1, g2⟩ : ∃ e' σ', State C m ∅ e' σ' ∧ One (up m s) σ' ∧
      (∀ g, d ≤ g → g < l → e' true g ≠ none) ∧
      ∀ r g, ¬ (r = true ∧ d ≤ g ∧ g < l) → e' r g = e r g := by
    rcases hdl.eq_or_lt with h4 | h4
    · exact ⟨e, σ, S, h1, fun g _ _ => by omega, fun _ _ _ => rfl⟩
    · have hT : 17 ≤ Fintype.card A := by
        rw [← Nat.card_eq_fintype_card]
        exact hA.resolve_right fun h => h4.ne (hfull (by omega))
      have k : d + 2 * ((l - d) / 2) = l := by omega
      have := S.fill (r := true) (fun v =>
        (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
          (hC true)).2.2.1.2 v) hT (by simp) ((l - d) / 2) d h1 (by omega)
        (fun g h5 h6 => none' g h5 (by omega))
      rwa [k] at this
  rw [← hsup]
  refine S'.isHamiltonDecomposableInto hC hd (Or.inl (by omega)) (fun r g hg => ?_)
    (fun r => ?_) h1'
  · by_cases h' : r = true ∧ d ≤ g ∧ g < l
    · obtain ⟨rfl, h5, h6⟩ := h'; exact g1 g h5 h6
    · rw [g2 r g h']
      cases r
      · exact f1 g hg
      · exact (f2 g hg).2 (by simp at h'; omega)
  · rw [g2 r m (by omega)]; exact f3 r

open ColourSwitch in
/-- **Six neighbours, more tours than layers.** `a`, `b`, `c` generate a finite commutative group,
`b` and `c` reach a subgroup `H` with `x ≥ 3` classes. Alone, the step `a` makes `n ≥ x` tours of
`x o` places. The graph splits into three Hamilton cycles if `n` is odd, `n ≤ 2 x - 1` and `o ≥ 3`,
or if `n` is even, `n ≤ 2 x - 2`, `o ≥ 5` and no homomorphism from `H` to `ZMod 2` sends `b` and `c`
to 1 and `x a` to 0. `H` has 17 elements or more, unless `n` is one of the two bounds. -/
theorem isHamiltonDecomposableInto_of_layers_double [Finite A] {a b c : A} {H : AddSubgroup A}
    (st : Steps b c) (hH : AddSubgroup.closure {b, c} = H)
    (hg : AddSubgroup.closure {a, b, c} = ⊤) (hx : 3 ≤ H.index)
    (hN : 17 ≤ Nat.card H ∨
      2 * H.index - 2 ≤ (AddSubgroup.zmultiples (H.index • a)).relIndex H)
    (hn : H.index ≤ (AddSubgroup.zmultiples (H.index • a)).relIndex H)
    (h : (Odd ((AddSubgroup.zmultiples (H.index • a)).relIndex H) ∧
        (AddSubgroup.zmultiples (H.index • a)).relIndex H ≤ 2 * H.index - 1 ∧
          3 ≤ addOrderOf (H.index • a)) ∨
      (Even ((AddSubgroup.zmultiples (H.index • a)).relIndex H) ∧
        (AddSubgroup.zmultiples (H.index • a)).relIndex H ≤ 2 * H.index - 2 ∧
          5 ≤ addOrderOf (H.index • a) ∧
            ¬ ∃ φ : H →+ ZMod 2, (∀ t : H, (t : A) = b ∨ (t : A) = c → φ t = 1) ∧
              ∀ t : H, (t : A) = H.index • a → φ t = 0)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
  obtain ⟨b', c', s, hb, hc, hs, st', cl, hidx, ⟨ψ⟩⟩ := exists_layers st hH hg (by omega)
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1 ?_
  have ho : addOrderOf (H.index • a) = addOrderOf s := by rw [← hs, AddSubgroup.addOrderOf_coe]
  rw [← hs, hidx s] at hN hn h
  rw [hs, ho] at h
  refine layered_double st' cl hx hN hn (h.imp_right fun ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2, h3, fun ⟨φ, f1, f2, f3⟩ => h4 ⟨φ, ?_, ?_⟩⟩)
  · rintro t (ht | ht)
    · rw [show t = b' from Subtype.ext (ht.trans hb.symm), f1]
    · rw [show t = c' from Subtype.ext (ht.trans hc.symm), f2]
  · intro t ht
    rw [show t = s from Subtype.ext (ht.trans hs.symm), f3]

open ColourSwitch in
/-- **The same on a note clock of `x N` notes**, `x ≥ 3`: steps `a`, `x p` and `x q`, where `a` and
`x` have no common factor, nor have `p`, `q` and `N`. Alone, `a` makes `n = gcd a N ≥ x` tours.
There are three Hamilton cycles if `n` is odd, `n ≤ 2 x - 1` and `N ≥ 3 n`, or if `n` is even,
`n ≤ 2 x - 2`, `N ≥ 5 n`, and `p` or `q` is even. `N ≥ 17`, unless `n` is one of the two bounds. -/
theorem isHamiltonDecomposableInto_clock_double {a x N p q : ℕ} (hx : 3 ≤ x)
    (hax : Nat.gcd a x = 1) (hp : 0 < p) (hpq : p < q) (hq : 2 * q < N)
    (hg : Nat.gcd (Nat.gcd p q) N = 1) (hN : 17 ≤ N ∨ 2 * x - 2 ≤ Nat.gcd a N)
    (hn : x ≤ Nat.gcd a N)
    (h : (Odd (Nat.gcd a N) ∧ Nat.gcd a N ≤ 2 * x - 1 ∧ 3 * Nat.gcd a N ≤ N) ∨
      (Even (Nat.gcd a N) ∧ Nat.gcd a N ≤ 2 * x - 2 ∧ 5 * Nat.gcd a N ≤ N ∧ (Even p ∨ Even q))) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {(a : ZMod (x * N)),
      ((x * p : ℕ) : ZMod (x * N)), ((x * q : ℕ) : ZMod (x * N))}) 3 := by
  obtain ⟨ψ⟩ := exists_iso_clock hx (by omega) hax hp hpq hq
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1 ?_
  have : NeZero N := ⟨by omega⟩
  have hidx := index_zmultiples_natCast (a := a) (N := N) (by omega)
  have ho : ∀ k, k * Nat.gcd a N ≤ N → k ≤ addOrderOf (a : ZMod N) := fun k hk => by
    rw [ZMod.addOrderOf_coe a (by omega), Nat.gcd_comm]
    exact (Nat.le_div_iff_mul_le (Nat.gcd_pos_of_pos_right a (by omega))).2 hk
  refine layered_double (steps_natCast hp hpq hq) (closure_natCast (by omega) hg) hx
    (by rwa [Nat.card_zmod, hidx]) (by rwa [hidx]) ?_
  rw [hidx]
  refine h.imp (fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ho 3 h3⟩) fun ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2, ho 5 h3, fun ⟨φ, f1, f2, _⟩ => ?_⟩
  rcases h4 with h4 | h4
  · rw [map_natCast_even φ h4] at f1; exact absurd f1 (by decide)
  · rw [map_natCast_even φ h4] at f2; exact absurd f2 (by decide)

/-- For example steps 4, 3 and 6 on 60 notes: `x = 3` layers of 20 notes, and four tours. -/
example : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
    (circulantGraph {(4 : ZMod 60), 3, 6}) 3 := by
  have := isHamiltonDecomposableInto_clock_double (a := 4) (x := 3) (N := 20) (p := 1) (q := 2)
    (by omega) (by decide) (by omega) (by omega) (by omega) (by decide) (by omega) (by decide)
    (Or.inr (by decide))
  exact_mod_cast this

end group

end LayerStages
