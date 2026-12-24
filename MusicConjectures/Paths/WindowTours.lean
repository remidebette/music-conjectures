module

public import KnownResultsPaperLib.Combinatorics.Graph.CirculantSix

/-!
# One finite check, a whole family of note clocks

Closed tours that share out all the edges of a note graph (a *Hamilton decomposition*), for one
choice of steps and infinitely many note clocks at once.

Colour each edge from `x` to `x + s i` by its step `i`, then change the colour of finitely many
edges, all starting in a *window* of the first `W` places. If on `n` notes every colour is one
closed tour, the same changes work on every longer note clock whose extra notes are a common
multiple of the steps: outside the window colour `i` only goes on by its own step, so the added
notes bring every strand back to its place.

* `Pattern`: the finite certificate, a list of changes and one tour of each colour on `n` notes.
  It is checked by the kernel.
* **`Pattern.isHamiltonDecomposableInto`**: such a certificate settles every `N ≥ n` for which
  each step divides `N - n`, for any number of steps.
* **`isHamiltonDecomposableInto_two_three_six`**: steps 2, 3, 6 on `6 m` notes, `m ≥ 3`.
* **`isHamiltonDecomposableInto_three_four_six`**: steps 3, 4, 6 on `12 m` notes, `m ≥ 2`.

More families are in `WindowFamilies1.lean` to `WindowFamilies6.lean` (generated).
`scripts/alspach_window.py` finds patterns and prints them in this form (`--lean`).

These are cases of Alspach's conjecture (B. Alspach, Research problem 59, Discrete Math. 50
(1984), p. 115). No step of either family goes round all the notes, so M. Dean's theorem (Graphs
Combin. 22 (2006) 331–340, Main Theorem p. 331) does not apply. On up to 60 notes, neither family
is covered by the refereed theorems compared in
`notes/problems/alspach-hamilton-decomposition-abelian-cayley.md`. Two other sources reach them:

* D. Bryant and M. Dean, J. Combin. Theory Ser. B 114 (2015) 237–246, arXiv:1408.5211, p. 2,
  report a computation for graphs of up to 31 vertices, so for 18, 24 and 30 notes;
* the preprint of Q. Peng and P. Wu, *Hamilton decompositions of six-regular abelian Cayley
  graphs* (December 2026), Theorem 1, claims every case with six neighbours. It is not refereed
  and we know of no confirmation. Nothing here uses it.

`PaperLib.SimpleGraph.IsHamiltonDecomposableInto` is PaperLib's (AI-written, agent-reviewed).
-/

@[expose] public section

namespace WindowTours

open SimpleGraph

variable {k : ℕ}

/-- Colour the edge from `x` to `x + s i` by `i`, except for a list of changes `(i, x, new)`. -/
def recolour (ch : List (Fin k × ℕ × Fin k)) (i : Fin k) (x : ℕ) : Fin k :=
  ((ch.find? fun e => decide (e.1 = i ∧ e.2.1 = x)).map (·.2.2)).getD i

theorem recolour_eq {ch : List (Fin k × ℕ × Fin k)} {W : ℕ} (h : ∀ e ∈ ch, e.2.1 < W) (i : Fin k)
    {x : ℕ} (hx : W ≤ x) : recolour ch i x = i := by
  have : (ch.find? fun e => decide (e.1 = i ∧ e.2.1 = x)) = none := by
    rw [List.find?_eq_none]
    intro e he h'
    have := h e he
    simp only [decide_eq_true_eq] at h'
    omega
  rw [recolour, this]; rfl

/-- The colour of the edge that arrives at `x` by the step `s i`; an edge that comes round from
the end of the note clock starts outside the window and keeps its colour. -/
def arriving (s : Fin k → ℕ) (col : Fin k → ℕ → Fin k) (i : Fin k) (x : ℕ) : Fin k :=
  if s i ≤ x then col i (x - s i) else i

/-- `u` and `v` are neighbours in colour `c` on the note clock of `n` notes, for the computer. -/
def Near (s : Fin k → ℕ) (n : ℕ) (col : Fin k → ℕ → Fin k) (c : Fin k) (u v : ℕ) : Prop :=
  u < n ∧ v < n ∧ ∃ i, (col i u = c ∧ (v = u + s i ∨ v + n = u + s i)) ∨
    (col i v = c ∧ (u = v + s i ∨ u + n = v + s i))

instance (s : Fin k → ℕ) (n : ℕ) (col : Fin k → ℕ → Fin k) (c : Fin k) (u v : ℕ) :
    Decidable (Near s n col c u v) := by unfold Near; infer_instance

/-- **A window pattern** for the steps `s`, checked on `n` notes: a finite certificate. -/
structure Pattern (s : Fin k → ℕ) (n W : ℕ) (ch : List (Fin k × ℕ × Fin k))
    (t : Fin k → List ℕ) : Prop where
  /-- Every changed edge starts in the window. -/
  inside : ∀ e ∈ ch, e.2.1 < W
  /-- An edge that starts in the window does not come round. -/
  room : ∀ i, W + s i ≤ n
  pos : ∀ i, 0 < s i
  inj : ∀ i j, s i = s j → i = j
  short : ∀ i j, s i + s j < n
  /-- At every note, two edges of each colour. -/
  two : ∀ c, ∀ v < n, (Finset.univ.filter fun i => recolour ch i v = c).card +
    (Finset.univ.filter fun i => arriving s (recolour ch) i v = c).card = 2
  /-- One tour of each colour. -/
  chain : ∀ c, (t c).IsChain (Near s n (recolour ch) c)
  all : ∀ c, ∀ v < n, v ∈ t c

section colour

variable {N : ℕ} [NeZero N] (s : Fin k → ℕ) (col : Fin k → ℕ → Fin k)

/-- The edges of colour `c` on the note clock of `N` notes. -/
def tour (N : ℕ) [NeZero N] (c : Fin k) : SimpleGraph (ZMod N) :=
  SimpleGraph.fromRel fun x y => ∃ i, y = x + (s i : ZMod N) ∧ col i x.val = c

variable {s col}

omit [NeZero N] in
theorem cast_ne {m : ℕ} (h0 : 0 < m) (h : m < N) : (m : ZMod N) ≠ 0 := fun h' =>
  absurd (Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff m N).1 h')) (by omega)

omit [NeZero N] in
theorem cast_inj {a b : ℕ} (ha : a < N) (hb : b < N) (h : (a : ZMod N) = b) : a = b := by
  have := (ZMod.natCast_eq_natCast_iff' a b N).1 h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem tour_adj (pos : ∀ i, 0 < s i) (short : ∀ i j, s i + s j < N) {c : Fin k} {x y : ZMod N} :
    (tour s col N c).Adj x y ↔ (∃ i, y = x + (s i : ZMod N) ∧ col i x.val = c) ∨
      ∃ i, x = y + (s i : ZMod N) ∧ col i y.val = c := by
  rw [tour, fromRel_adj, and_iff_right_iff_imp]
  rintro (⟨i, h, -⟩ | ⟨i, h, -⟩) rfl <;>
    exact cast_ne (N := N) (pos i) (by have := short i i; omega) (by simpa using h)

theorem edge (pos : ∀ i, 0 < s i) (short : ∀ i j, s i + s j < N) {c i : Fin k} {u : ℕ} (hu : u < N)
    (h : col i u = c) : (tour s col N c).Adj (u : ZMod N) ((u + s i : ℕ) : ZMod N) :=
  (tour_adj pos short).2 (.inl ⟨i, by push_cast; rfl, by rwa [ZMod.val_natCast_of_lt hu]⟩)

/-- Outside the window, colour `c` goes on by its own step. -/
theorem slide (pos : ∀ i, 0 < s i) (short : ∀ i j, s i + s j < N) {W : ℕ}
    (hW : ∀ i x, W ≤ x → col i x = i) (c : Fin k) {z : ℕ} (hz : W ≤ z) (hzN : z < N) (j : ℕ)
    (hj : z + j * s c < N) :
    (tour s col N c).Reachable (z : ZMod N) ((z + (j + 1) * s c : ℕ) : ZMod N) := by
  induction j with
  | zero => simpa using (edge (i := c) pos short hzN (hW c z hz)).reachable
  | succ j ih =>
    have e : z + (j + 1 + 1) * s c = z + (j + 1) * s c + s c := by ring
    rw [e]
    refine (ih ?_).trans (edge (i := c) pos short hj (hW c _ (by omega))).reachable
    have : j * s c ≤ (j + 1) * s c := Nat.mul_le_mul_right _ (by omega)
    omega

theorem val_sub {i : Fin k} (hs : s i < N) (x : ZMod N) :
    (x - (s i : ZMod N)).val = if s i ≤ x.val then x.val - s i else x.val + N - s i := by
  have hx := ZMod.val_lt x
  have key : ∀ m : ℕ, m < N → ((m : ℕ) : ZMod N) = x - (s i : ZMod N) →
      (x - (s i : ZMod N)).val = m := fun m hm h => by rw [← h, ZMod.val_natCast_of_lt hm]
  split_ifs with h
  · exact key _ (by omega) (by rw [Nat.cast_sub h, ZMod.natCast_zmod_val])
  · exact key _ (by omega) (by rw [Nat.cast_sub (by omega)]; simp)

end colour

/-- **One finite check, a whole family.** A pattern checked on `n` notes gives closed tours that
share out all the edges on every note clock of `N ≥ n` notes, when each step divides `N - n`. -/
theorem Pattern.isHamiltonDecomposableInto {s : Fin k → ℕ} {n W : ℕ}
    {ch : List (Fin k × ℕ × Fin k)} {t : Fin k → List ℕ} (P : Pattern s n W ch t) {N : ℕ}
    (hN : n ≤ N) (hd : ∀ i, s i ∣ N - n) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph (Set.range fun i => (s i : ZMod N))) k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.2 ⟨Fin.elim0,
      PaperLib.SimpleGraph.isHamiltonDecomposition_iff.2
        ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩⟩
    ext x y; simp [circulantGraph]
  have n0 : 0 < n := by have := P.short ⟨0, hk⟩ ⟨0, hk⟩; omega
  have : NeZero N := ⟨by omega⟩
  have pos := P.pos
  have short : ∀ i j, s i + s j < N := fun i j => (P.short i j).trans_le hN
  have hW : ∀ i x, W ≤ x → recolour ch i x = i := fun i x hx => recolour_eq P.inside i hx
  have adj := fun c x y => tour_adj (N := N) (col := recolour ch) pos short (c := c) (x := x)
    (y := y)
  -- connected
  have near : ∀ c u v i, u < n → v < n → recolour ch i u = c → (v = u + s i ∨ v + n = u + s i) →
      (tour s (recolour ch) N c).Reachable (u : ZMod N) (v : ZMod N) := by
    intro c u v i hu hv hc h
    rcases h with rfl | h
    · exact (edge pos short (by omega) hc).reachable
    · have r := P.room i
      have hu' : W ≤ u := by omega
      obtain rfl : i = c := by rw [← hc, hW i u hu']
      obtain ⟨q, hq⟩ := hd i
      have e : (q + 1) * s i = s i + (N - n) := by rw [hq]; ring
      have e' : q * s i = N - n := by rw [hq]; ring
      have := slide pos short hW i hu' (by omega) q (by omega)
      rwa [e, show u + (s i + (N - n)) = v + N by omega, Nat.cast_add, ZMod.natCast_self,
        add_zero] at this
  have conn : ∀ c, (tour s (recolour ch) N c).Connected := by
    intro c
    have small : ∀ u < n, ∀ v < n,
        (tour s (recolour ch) N c).Reachable (u : ZMod N) (v : ZMod N) := by
      have key : ∀ l : List ℕ, l.IsChain (Near s n (recolour ch) c) → ∀ x ∈ l, ∀ y ∈ l.head?,
          (tour s (recolour ch) N c).Reachable (y : ZMod N) (x : ZMod N) := by
        intro l
        induction l with
        | nil => simp
        | cons u l ih =>
          intro h x hx y hy
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          subst hy
          rcases List.mem_cons.1 hx with rfl | hx
          · exact .rfl
          · cases l with
            | nil => simp at hx
            | cons v l =>
              rw [List.isChain_cons_cons] at h
              refine .trans ?_ (ih h.2 x hx v (by simp))
              obtain ⟨hu, hv, i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h.1
              · exact near c _ _ i hu hv h1 h2
              · exact (near c _ _ i hv hu h1 h2).symm
      intro u hu v hv
      have h1 := P.all c u hu
      have h2 := P.all c v hv
      have h3 := key _ (P.chain c)
      cases ht : t c with
      | nil => simp [ht] at h1
      | cons w l =>
        rw [ht] at h1 h2 h3
        exact (h3 u h1 w (by simp)).symm.trans (h3 v h2 w (by simp))
    have down : ∀ d z, N - z = d → z < N → ∃ u < n,
        (tour s (recolour ch) N c).Reachable (z : ZMod N) (u : ZMod N) := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro z hd' hz
        by_cases h : z < n
        · exact ⟨z, h, .rfl⟩
        have r := P.room c
        have p := pos c
        have e := (edge (i := c) pos short hz (hW c z (by omega))).reachable
        by_cases h' : z + s c < N
        · obtain ⟨u, hu, h2⟩ := ih (N - (z + s c)) (by omega) (z + s c) rfl h'
          exact ⟨u, hu, e.trans h2⟩
        · refine ⟨z + s c - N, by omega, ?_⟩
          rwa [show z + s c = z + s c - N + N by omega, Nat.cast_add _ N, ZMod.natCast_self,
            add_zero] at e
    refine (connected_iff _).2 ⟨fun x y => ?_, ⟨0⟩⟩
    obtain ⟨u, hu, h1⟩ := down _ x.val rfl (ZMod.val_lt x)
    obtain ⟨v, hv, h2⟩ := down _ y.val rfl (ZMod.val_lt y)
    rw [ZMod.natCast_zmod_val] at h1 h2
    exact h1.trans ((small u hu v hv).trans h2.symm)
  -- two edges at every note
  have arr : ∀ i (x : ZMod N), recolour ch i (x - (s i : ZMod N)).val =
      arriving s (recolour ch) i x.val := by
    intro i x
    have := short i i
    have r := P.room i
    rw [val_sub (by omega), arriving]
    split_ifs with h
    · rfl
    · exact hW i _ (by omega)
  have two : ∀ c (x : ZMod N), (Finset.univ.filter fun i => recolour ch i x.val = c).card +
      (Finset.univ.filter fun i => arriving s (recolour ch) i x.val = c).card = 2 := by
    intro c x
    by_cases h : x.val < n
    · exact P.two c _ h
    · have h1 : ∀ i, recolour ch i x.val = i := fun i => hW i _ (by have := P.room i; omega)
      have h2 : ∀ i, arriving s (recolour ch) i x.val = i := fun i => by
        have := P.room i
        rw [arriving, ite_eq_left (by omega)]; exact hW i _ (by omega)
      simp [h1, h2, Finset.filter_eq']
  have deg : ∀ c x, ((tour s (recolour ch) N c).neighborSet x).encard = 2 := by
    intro c x
    have e : (tour s (recolour ch) N c).neighborSet x =
        (((Finset.univ.filter fun i => recolour ch i x.val = c).image
          fun i => x + (s i : ZMod N)) ∪
        ((Finset.univ.filter fun i => arriving s (recolour ch) i x.val = c).image
          fun i => x - (s i : ZMod N)) : Finset (ZMod N)) := by
      ext y
      simp only [mem_neighborSet, adj, Finset.coe_union, Finset.coe_image, Finset.coe_filter,
        Finset.mem_univ, true_and, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, ← arr]
      refine or_congr ⟨fun ⟨i, h, h'⟩ => ⟨i, h', h.symm⟩, fun ⟨i, h', h⟩ => ⟨i, h.symm, h'⟩⟩
        ⟨fun ⟨i, h, h'⟩ => ⟨i, ?_, ?_⟩, fun ⟨i, h', h⟩ => ⟨i, ?_, ?_⟩⟩
      · rw [h, add_sub_cancel_right]; exact h'
      · rw [h, add_sub_cancel_right]
      · rw [← h, sub_add_cancel]
      · rw [← h]; exact h'
    have lt : ∀ i, s i < N := fun i => by have := short i i; omega
    rw [e, Set.encard_coe_eq_coe_finsetCard, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective, Finset.card_image_of_injective, two c x]
    · rfl
    · exact fun i j h => P.inj i j (cast_inj (lt i) (lt j) (sub_right_injective h))
    · exact fun i j h => P.inj i j (cast_inj (lt i) (lt j) (add_right_injective x h))
    · rw [Finset.disjoint_left]
      simp only [Finset.mem_image, not_exists, not_and]
      rintro _ ⟨i, -, rfl⟩ j - h
      refine cast_ne (N := N) (m := s i + s j) (by have := pos i; omega) (short i j) ?_
      push_cast
      have := sub_eq_iff_eq_add.1 h
      rw [add_assoc] at this
      simpa using this
  have sup : ⨆ c, tour s (recolour ch) N c =
      circulantGraph (Set.range fun i => (s i : ZMod N)) := by
    ext x y
    have h0 : (0 : ZMod N) ∉ Set.range fun i => (s i : ZMod N) := by
      rintro ⟨i, h⟩
      exact cast_ne (N := N) (pos i) (by have := short i i; omega) h
    rw [iSup_adj, ColourSwitch.circulantGraph_adj' h0]
    simp only [adj, Set.mem_range]
    constructor
    · rintro ⟨c, ⟨i, h, -⟩ | ⟨i, h, -⟩⟩
      · exact .inr ⟨i, by rw [h]; ring⟩
      · exact .inl ⟨i, by rw [h]; ring⟩
    · rintro (⟨i, h⟩ | ⟨i, h⟩)
      · exact ⟨_, .inr ⟨i, by rw [h]; ring, rfl⟩⟩
      · exact ⟨_, .inl ⟨i, by rw [h]; ring, rfl⟩⟩
  refine PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.2
    ⟨tour s (recolour ch) N, PaperLib.SimpleGraph.isHamiltonDecomposition_iff.2
    ⟨fun c => PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
      ⟨inferInstance, ⟨0⟩, ⟨sup ▸ le_iSup _ c, fun x => deg c x⟩, conn c⟩, ?_, sup⟩⟩
  -- no edge in two colours
  intro c d hcd
  rw [← disjoint_edgeSet, Set.disjoint_left]
  rintro ⟨x, y⟩ h1 h2
  replace h1 := (adj c x y).1 h1
  replace h2 := (adj d x y).1 h2
  have lt : ∀ i, s i < N := fun i => by have := short i i; omega
  have same : ∀ (x y : ZMod N) (i j : Fin k), y = x + (s i : ZMod N) → y = x + (s j : ZMod N) →
      i = j := fun x y i j h h' =>
    P.inj i j (cast_inj (lt i) (lt j) (add_left_cancel (h.symm.trans h')))
  have opp : ∀ (x y : ZMod N) (i j : Fin k), y = x + (s i : ZMod N) → x = y + (s j : ZMod N) →
      False := fun x y i j h h' => by
    refine cast_ne (N := N) (m := s i + s j) (by have := pos i; omega) (short i j) ?_
    rw [h, add_assoc] at h'
    push_cast
    simpa using h'
  rcases h1 with ⟨i, h1, h1'⟩ | ⟨i, h1, h1'⟩ <;> rcases h2 with ⟨j, h2, h2'⟩ | ⟨j, h2, h2'⟩
  · obtain rfl := same _ _ _ _ h1 h2; exact hcd (h1'.symm.trans h2')
  · exact opp _ _ _ _ h1 h2
  · exact opp _ _ _ _ h2 h1
  · obtain rfl := same _ _ _ _ h1 h2; exact hcd (h1'.symm.trans h2')

/-- The same for three steps `a`, `b`, `c` that divide `L`: every note clock of `n`, `n + L`,
`n + 2 L`, … notes. -/
theorem Pattern.three {a b c n W L : ℕ} {ch : List (Fin 3 × ℕ × Fin 3)} {t : Fin 3 → List ℕ}
    (P : Pattern ![a, b, c] n W ch t) (hL : a ∣ L ∧ b ∣ L ∧ c ∣ L) {N : ℕ} (hN : n ≤ N)
    (hd : L ∣ N - n) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {(a : ZMod N), (b : ZMod N), (c : ZMod N)}) 3 := by
  have := P.isHamiltonDecomposableInto hN (by
    simp only [Fin.forall_fin_succ]
    simpa using ⟨hL.1.trans hd, hL.2.1.trans hd, hL.2.2.trans hd⟩)
  convert this using 2
  ext x; simp [Fin.exists_fin_succ, eq_comm]

/-! ### Two families -/

/-- Steps 2, 3, 6. The changes, and one tour of each colour on 18 notes. -/
theorem pattern_two_three_six : Pattern ![2, 3, 6] 18 12 [
    (0, 0, 2), (0, 1, 2), (0, 3, 1), (0, 4, 2), (0, 6, 1), (0, 8, 1), (0, 9, 2), (0, 11, 1),
    (1, 1, 0), (1, 3, 0), (1, 5, 2), (1, 7, 2), (1, 8, 0), (1, 10, 0), (2, 0, 0), (2, 1, 1),
    (2, 2, 0), (2, 3, 0), (2, 4, 1), (2, 5, 0)] ![
    [
      0, 16, 14, 12, 10, 13, 15, 17, 1, 4, 2, 8, 11, 5, 7, 9, 3, 6],
    [
      0, 3, 5, 2, 17, 14, 11, 13, 16, 1, 7, 4, 10, 8, 6, 9, 12, 15],
    [
      0, 2, 14, 8, 5, 17, 11, 9, 15, 3, 1, 13, 7, 10, 16, 4, 6, 12]] := by
  constructor <;> decide +kernel

/-- Steps 3, 4, 6. The changes, and one tour of each colour on 24 notes. -/
theorem pattern_three_four_six : Pattern ![3, 4, 6] 24 16 [
    (0, 1, 2), (0, 5, 2), (0, 6, 1), (0, 7, 2), (0, 9, 2), (0, 10, 1), (0, 11, 1), (0, 15, 1),
    (1, 4, 0), (1, 6, 0), (1, 7, 2), (1, 9, 0), (1, 10, 0), (1, 11, 2), (1, 13, 2), (1, 14, 2),
    (2, 1, 0), (2, 4, 1), (2, 5, 0), (2, 7, 1), (2, 8, 1), (2, 9, 0), (2, 11, 1), (2, 12, 0)] ![
    [
      0, 3, 6, 10, 14, 17, 20, 23, 2, 5, 11, 8, 4, 7, 1, 22, 19, 16, 13, 9, 15, 12, 18, 21],
    [
      0, 4, 10, 13, 7, 3, 23, 19, 15, 18, 22, 2, 6, 9, 5, 1, 21, 17, 11, 14, 8, 12, 16, 20],
    [
      0, 6, 12, 9, 3, 21, 15, 11, 7, 10, 16, 22, 4, 1, 19, 13, 17, 23, 5, 8, 2, 20, 14, 18]] := by
  constructor <;> decide +kernel

/-- **Steps 2, 3 and 6 on every note clock of `6 m` notes, `m ≥ 3`**: three closed tours through
all the notes that use every edge once. -/
theorem isHamiltonDecomposableInto_two_three_six {m : ℕ} (hm : 3 ≤ m) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {(2 : ZMod (6 * m)), 3, 6}) 3 := by
  have := pattern_two_three_six.isHamiltonDecomposableInto (N := 6 * m) (by omega)
    (by simp only [Fin.forall_fin_succ]; simp; omega)
  convert this using 2
  ext x; simp [Fin.exists_fin_succ, eq_comm]

/-- **Steps 3, 4 and 6 on every note clock of `12 m` notes, `m ≥ 2`.** -/
theorem isHamiltonDecomposableInto_three_four_six {m : ℕ} (hm : 2 ≤ m) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {(3 : ZMod (12 * m)), 4, 6}) 3 := by
  have := pattern_three_four_six.isHamiltonDecomposableInto (N := 12 * m) (by omega)
    (by simp only [Fin.forall_fin_succ]; simp; omega)
  convert this using 2
  ext x; simp [Fin.exists_fin_succ, eq_comm]

end WindowTours
