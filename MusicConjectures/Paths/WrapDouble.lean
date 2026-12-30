module

public import MusicConjectures.Paths.DoubleLayers
public import MusicConjectures.Paths.EvenColumns
public import MusicConjectures.Paths.OppositePair

/-!
# Six neighbours, one exchange more, and up to `2 x` steep tours

`WrapLayers.lean` and `EvenLayers.lean` make one exchange more than there are places for, in the
last gap, when a homomorphism to `ZMod 2` stands in the way. They join `x + 1` steep tours at most,
or 2. Here each other gap can hold two exchanges that both join, as in `DoubleLayers.lean`. So `x`
layers serve for any even number of tours up to `2 x`.

* `HasOpposite a b s`: two Hamilton cycles that share out the edges of `a` and `b`, and in the first
  an edge that `s` moves to one passed in the opposite way. `ColumnTours.HasPair` is the same with
  one passed the same way.
* `layered_wrap_double`: `x` layers that lead back to the first moved by `s`, with an even number of
  steep tours, 4 to `2 x`. It asks for a pair passed the same way if `x` is odd, and in opposite
  ways if `x` is even.
* `isHamiltonDecomposableInto_of_layers_wrap_double`: six neighbours, for `x` odd, with the pairs of
  `ColumnTours.lean` and `EvenColumns.lean`.

The preprint of Q. Peng and P. Wu (December 2026, zenodo.25071137), unconfirmed, claims these
cases.
-/

@[expose] public section

namespace ColumnTours

open SimpleGraph TourDirection

universe u

variable {A : Type u} [AddCommGroup A]

/-- Two Hamilton cycles that share out the edges, and in the first an edge that `s` moves to one
passed in the opposite way. -/
def HasOpposite (a b s : A) : Prop :=
  ∃ C : Bool → SimpleGraph A,
    (∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (circulantGraph {a, b}) (C r)) ∧
    Disjoint (C false) (C true) ∧ C false ⊔ C true = circulantGraph {a, b} ∧
    ∃ f N u v, IsRun (C false) f N ∧ Dir f N u v ∧ Dir f N (v + s) (u + s)

theorem HasOpposite.of_eq {a b a' b' s : A} (h : HasOpposite a' b' s)
    (e : circulantGraph {a', b'} = circulantGraph {a, b}) : HasOpposite a b s := by
  unfold HasOpposite at h ⊢
  rwa [e] at h

end ColumnTours

namespace LayerStages

open SimpleGraph Strands Layers TourDirection

universe u

variable {T : Type u} [AddCommGroup T] [Fintype T] [DecidableEq T] {m : ℕ}
  {C : Bool → SimpleGraph T} {s : T} {c : T → T} {δ : T → Bool} {B : Finset T}
  {W : Option (T × T)}

section put

omit [Fintype T] in
/-- One exchange that joins two tours. -/
theorem State.put_merge_base [Finite T] {e : Bool → ℕ → Option (T × T)}
    {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} (S : State C m B e σ)
    (L : Level m B s e σ c δ) {r : Bool} {g : ℕ} {p q : T} (hg : g ≤ m) (h0 : e r g = none)
    (ha : ∀ p' q', e (!r) g = some (p', q') → p ≠ p' ∧ p ≠ q' ∧ q ≠ p' ∧ q ≠ q')
    (hC : (C r).Adj p q) (hpq : c p ≠ c q) :
    State C m B (LayerStages.put e r g p q) (exch σ (pt m g p) (pt m g q)) ∧
      Level m B s (LayerStages.put e r g p q) (exch σ (pt m g p) (pt m g q)) (glue c p q)
        (turned c δ p q) := by
  obtain ⟨w1, w2⟩ := S.whole_pair h0 ha hg
  refine ⟨S.put h0 ha hg hC (fun _ hp hq => hpq (L.base p hp q hq)) fun g' p' q' _ h h' => ?_,
    L.merge S hg w1 w2 hpq⟩
  have := (L.entry h).1
  rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hpq this, hpq this.symm]

end put

/-- The first cycle is exchanged in the gaps below `j` and at `W` in the gap `m`, the second in the
gaps below `d`. -/
def LowWrap (C : Bool → SimpleGraph T) (m : ℕ) (B : Finset T) (W : Option (T × T)) (s : T) (j d : ℕ)
    (c : T → T) (δ : T → Bool) : Prop :=
  ∃ e σ, State C m B e σ ∧ Level m B s e σ c δ ∧ (∀ g < m, e false g ≠ none ↔ g < j) ∧
    (∀ g < m, e true g ≠ none ↔ g < d) ∧ e false m = W ∧ e true m = none

theorem LowWrap.one {j d : ℕ} (H : LowWrap C m B W s j d c δ) (hC : (C false).Connected)
    (hj : j < m) (hd : d ≤ j) (h2 : 2 ≤ count c) :
    ∃ c' δ', LowWrap C m B W s (j + 1) d c' δ' ∧ count c' + 1 = count c := by
  obtain ⟨e, σ, S, L, e1, e2, w1, w2⟩ := H
  obtain ⟨p, q, hpq, hne⟩ := exists_cross (c := c) hC fun h => by
    have := count_le_one.2 h; omega
  have no1 : e false j = none := by by_contra h; exact lt_irrefl j ((e1 j hj).1 h)
  have no2 : e true j = none := by by_contra h; exact absurd ((e2 j hj).1 h) (by omega)
  obtain ⟨S', L'⟩ := S.put_merge_base L hj.le no1 (fun p' q' h => by
    rw [Bool.not_false, no2] at h; cases h) hpq hne
  refine ⟨_, _, ⟨_, _, S', L', fun g hg => ?_, fun g hg => ?_, ?_, ?_⟩, count_glue hne⟩
  · by_cases h : g = j
    · simp [put, h]
    · simp only [put, h, and_false, ite_false, e1 g hg]; omega
  · simp [put, e2 g hg]
  · simp [put, hj.ne', w1]
  · simp [put, w2]

theorem LowWrap.two {j : ℕ} (H : LowWrap C m B W s j j c δ) (hC : ∀ r, (C r).Connected)
    (hM : Moved C s) (hs : Free s 3) (hj : j < m) (h3 : 3 ≤ count c) :
    ∃ c' δ', LowWrap C m B W s (j + 1) (j + 1) c' δ' ∧ count c' + 2 = count c := by
  obtain ⟨e, σ, S, L, e1, e2, w1, w2⟩ := H
  obtain ⟨r, p, q, u, v, hpq, huv, h1, h2, a1, a2, a3, a4⟩ := exists_double hC hM L.label hs h3
  have no : ∀ r, e r j = none := by
    rintro (_ | _) <;> by_contra h
    exacts [lt_irrefl j ((e1 j hj).1 h), lt_irrefl j ((e2 j hj).1 h)]
  obtain ⟨S', L'⟩ := S.put_merge_base L hj.le (no r) (fun p' q' h => by rw [no] at h; cases h)
    hpq h1
  obtain ⟨S'', L''⟩ := S'.put_merge_base L' hj.le (r := !r) (by simp [put, no]) (fun p' q' h => by
    simp only [Bool.not_not, put, and_self, ite_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨a1.symm, a3.symm, a2.symm, a4.symm⟩) huv h2
  refine ⟨_, _, ⟨_, _, S'', L'', fun g hg => ?_, fun g hg => ?_, ?_, ?_⟩, by
    have := count_glue h1; have := count_glue h2; omega⟩
  iterate 2
    by_cases h : g = j
    · cases r <;> simp [put, h]
    · simp only [put, h, and_false, ite_false, e1 g hg, e2 g hg]; omega
  · simp [put, hj.ne', w1]
  · simp [put, hj.ne', w2]

theorem LowWrap.twos (hC : ∀ r, (C r).Connected) (hM : Moved C s) (hs : Free s 3) (n : ℕ)
    (H : LowWrap C m B W s 0 0 c δ) (hj : n ≤ m) (h3 : 2 * n < count c) :
    ∃ c' δ', LowWrap C m B W s n n c' δ' ∧ count c' + 2 * n = count c := by
  induction n with
  | zero => exact ⟨c, δ, H, rfl⟩
  | succ n ih =>
    obtain ⟨c', δ', H', h⟩ := ih (by omega) (by omega)
    obtain ⟨c'', δ'', H'', h'⟩ := H'.two hC hM hs (by omega) (by omega)
    exact ⟨c'', δ'', H'', by omega⟩

/-- The gaps that are left are filled two at a time. -/
theorem LowWrap.full {G : SimpleGraph T} {j d : ℕ} (H : LowWrap C m B W s j d c δ)
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r)) (h1 : count c ≤ 1)
    (hT : 17 ≤ Fintype.card T ∨ j = m ∧ d = m) (hB : B.card ≤ 2) (hj : j ≤ m) (hd : d ≤ m)
    (hj2 : (m - j) % 2 = 0) (hd2 : (m - d) % 2 = 0) :
    ∃ e σ, State C m B e σ ∧ One (up m s) σ ∧ (∀ r, ∀ g < m, e r g ≠ none) ∧ e false m = W ∧
      e true m = none := by
  obtain ⟨e, σ, S, L, e1, e2, w1, w2⟩ := H
  have one : One (up m s) σ := by
    rintro P hP ⟨a, β⟩ ⟨a', β'⟩
    obtain ⟨g₁, hg1, t, rfl⟩ := exists_pt a
    obtain ⟨g₂, hg2, t', rfl⟩ := exists_pt a'
    exact L.same hP _ _ hg1 hg2 (count_le_one.1 h1 _ _)
  rcases hT with hT | ⟨rfl, rfl⟩
  swap
  · refine ⟨e, σ, S, one, ?_, w1, w2⟩
    rintro (_ | _) g hg
    exacts [(e1 g hg).2 hg, (e2 g hg).2 hg]
  have hD : ∀ r v, ((C r).neighborSet v).encard = 2 := fun r v =>
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      (hC r)).2.2.1.2 v
  obtain ⟨e₁, σ₁, S₁, h₁, f₁, o₁⟩ := S.fill (hD false) hT hB ((m - j) / 2) j one (by omega)
    fun g h2 h3 => by by_contra h; have := (e1 g (by omega)).1 h; omega
  obtain ⟨e₂, σ₂, S₂, h₂, f₂, o₂⟩ := S₁.fill (hD true) hT hB ((m - d) / 2) d h₁ (by omega)
    fun g h2 h3 => by
      rw [o₁ _ _ (by simp)]; by_contra h; have := (e2 g (by omega)).1 h; omega
  refine ⟨e₂, σ₂, S₂, h₂, fun r g hg => ?_, ?_, ?_⟩
  · cases r
    · rw [o₂ _ _ (by simp)]
      rcases Nat.lt_or_ge g j with h | h
      · rw [o₁ _ _ (by omega)]; exact (e1 g hg).2 h
      · exact f₁ g h (by omega)
    · rcases Nat.lt_or_ge g d with h | h
      · rw [o₂ _ _ (by omega), o₁ _ _ (by simp)]; exact (e2 g hg).2 h
      · exact f₂ g h (by omega)
  · rw [o₂ _ _ (by simp), o₁ _ _ (by omega), w1]
  · rw [o₂ _ _ (by omega), o₁ _ _ (by simp), w2]

end LayerStages

namespace LayerStages

open SimpleGraph Strands Layers TourDirection ColourSwitch ColumnTours

universe u

/-- **One exchange more, up to `2 x` steep tours.** `x ≥ 2` layers, each with the steps `p` and `q`,
lead back to the first layer moved by `s`. A homomorphism to `ZMod 2` sends `p` and `q` to 1 and `s`
to 0. In two Hamilton cycles of a layer, `s` takes an edge of the first to one passed the same way
if `x` is odd, and in the opposite way if `x` is even. The steep steps alone make an even number of
tours, from 4 to `2 x`, and `s` has order 3 or more. A layer has 17 places or more, unless there are
`2 x` tours. Then there are three Hamilton cycles. -/
theorem layered_wrap_double {A : Type u} [AddCommGroup A] [Finite A] {p q s : A} {x : ℕ}
    (hx : 2 ≤ x) (hp : Odd x ∧ HasPair p q s ∨ Even x ∧ HasOpposite p q s)
    (hA : 17 ≤ Nat.card A ∨ (AddSubgroup.zmultiples s).index = 2 * x)
    {φ : A →+ ZMod 2} (φp : φ p = 1) (φq : φ q = 1) (φs : φ s = 0) (hs : 3 ≤ addOrderOf s)
    (hn : Even (AddSubgroup.zmultiples s).index) (hn4 : 4 ≤ (AddSubgroup.zmultiples s).index)
    (hnx : (AddSubgroup.zmultiples s).index ≤ 2 * x) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (circulantGraph {p, q}) x ⊔ steep (Equiv.addRight s) x) 3 := by
  classical
  have := Fintype.ofFinite A
  obtain ⟨m, rfl⟩ : ∃ m, x = m + 1 := ⟨x - 1, by omega⟩
  rw [Nat.even_iff] at hn
  -- the pair of edges
  obtain ⟨C, hC, hd, hsup, f, N, u, v, R, d1, d2⟩ : ∃ C : Bool → SimpleGraph A,
      (∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (circulantGraph {p, q}) (C r)) ∧
      Disjoint (C false) (C true) ∧ C false ⊔ C true = circulantGraph {p, q} ∧
      ∃ f N u v, IsRun (C false) f N ∧ Dir f N u v ∧
        (m % 2 = 0 ∧ Dir f N (u + s) (v + s) ∨ m % 2 = 1 ∧ Dir f N (v + s) (u + s)) := by
    rcases hp with ⟨h, C, h1, h2, h3, f, N, u, v, R, d1, d2⟩ |
      ⟨h, C, h1, h2, h3, f, N, u, v, R, d1, d2⟩
    · rw [Nat.odd_iff] at h
      exact ⟨C, h1, h2, h3, f, N, u, v, R, d1, Or.inl ⟨by omega, d2⟩⟩
    · rw [Nat.even_iff] at h
      exact ⟨C, h1, h2, h3, f, N, u, v, R, d1, Or.inr ⟨by omega, d2⟩⟩
  obtain ⟨c, hcount, hc⟩ := exists_labels s
  have uv := R.adj_of_dir d1
  have hφ : φ v ≠ φ u := by
    have h : (circulantGraph {p, q}).Adj u v := hsup ▸ Or.inl uv
    have two : ∀ z : ZMod 2, z ≠ z + 1 := by decide
    rw [circulantGraph_adj] at h
    rcases h.2 with h | h <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    · have : φ u = φ v + 1 := by
        rw [← sub_eq_iff_eq_add', ← map_sub]; rcases h with h | h <;> rw [h] <;> assumption
      rw [this]; exact two _
    · have : φ v = φ u + 1 := by
        rw [← sub_eq_iff_eq_add', ← map_sub]; rcases h with h | h <;> rw [h] <;> assumption
      rw [this]; exact (two _).symm
  have huv : c u ≠ c v := fun h => by
    obtain ⟨k, hk⟩ := (hc _ _).1 h
    exact hφ (by rw [hk, map_add, map_nsmul, φs, smul_zero, add_zero])
  obtain ⟨e₀, σ₀, S₀, L₀, f₀, w1, w2⟩ := Stage.start_wrap (m := m) (C := C) (by omega)
    (fun t => (hc _ _).2 (exists_nsmul_neg t s)) (fun t t' => (hc t t').1) uv huv
  have H : LowWrap C m {u + s, v + s} (some (u, v)) s 0 0 _ _ :=
    ⟨e₀, σ₀, S₀, L₀, fun g hg => by rw [f₀ _ _ hg.ne]; simp,
      fun g hg => by rw [f₀ _ _ hg.ne]; simp, w1, w2⟩
  have k1 := count_glue huv
  have free : Free s 3 := fun i hi j hj h =>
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
  have conn := fun r => (hC r).connected
  have card := Nat.card_eq_fintype_card (α := A)
  obtain ⟨a, ha⟩ : ∃ a, count c = 2 * a + 2 := ⟨(count c - 2) / 2, by omega⟩
  obtain ⟨e, σ, S, h1, full, w1, w2⟩ : ∃ e σ, State C m {u + s, v + s} e σ ∧ One (up m s) σ ∧
      (∀ r, ∀ g < m, e r g ≠ none) ∧ e false m = some (u, v) ∧ e true m = none := by
    rcases Nat.mod_two_eq_zero_or_one (m - a) with h2 | h2
    · obtain ⟨c₁, δ₁, H₁, e₁⟩ := H.twos conn hM free a (by omega) (by omega)
      exact H₁.full hC (by omega) (by omega) Finset.card_le_two (by omega) (by omega) h2 h2
    · obtain ⟨c₁, δ₁, H₁, e₁⟩ := H.twos conn hM free (a - 1) (by omega) (by omega)
      obtain ⟨c₂, δ₂, H₂, e₂⟩ := H₁.one (conn false) (by omega) le_rfl (by omega)
      obtain ⟨c₃, δ₃, H₃, e₃⟩ := H₂.one (conn false) (by omega) (by omega) (by omega)
      exact H₃.full hC (by omega) (by omega) Finset.card_le_two (by omega) (by omega) (by omega)
        (by omega)
  have room : Room m s := by
    by_cases h : 2 ≤ m
    · exact Or.inl h
    · refine Or.inr ⟨by omega, fun h0 => ?_, ?_⟩
      · rw [h0, addOrderOf_zero] at hs; omega
      · have h1 := AddSubgroup.card_mul_index (AddSubgroup.zmultiples s)
        rw [Nat.card_zmultiples] at h1
        nlinarith
  rw [← hsup]
  exact S.isHamiltonDecomposableInto_wrap hC hd room full w1 w2 h1 R d1 d2

/-- **Six neighbours, an odd number of layers, up to `2 x` steep tours.** `a`, `b`, `c` generate a
finite commutative group; `b` and `c` reach a subgroup `H` with an odd number `x ≥ 3` of classes. A
homomorphism from `H` to `ZMod 2` sends `b` and `c` to 1 and `x a` to 0. In `H`, the multiples of
`b` and those of `c` both have an odd number of classes, or both an even number and then `x a` is an
even multiple of `b` plus an even multiple of `c`. The multiples of `x a` have an even number of
classes in `H`, from 4 to `2 x`, and are three or more. `H` has 17 elements or more, unless there
are `2 x` classes. Then the graph splits into three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_layers_wrap_double {A : Type u} [AddCommGroup A] [Finite A]
    {a b c : A} {H : AddSubgroup A} (st : Steps b c) (hH : AddSubgroup.closure {b, c} = H)
    (hg : AddSubgroup.closure {a, b, c} = ⊤) (hx : 3 ≤ H.index) (hx2 : Odd H.index)
    (hN : 17 ≤ Nat.card H ∨ (AddSubgroup.zmultiples (H.index • a)).relIndex H = 2 * H.index)
    (hbc : Odd ((AddSubgroup.zmultiples b).relIndex H) ∧
        Odd ((AddSubgroup.zmultiples c).relIndex H) ∨
      Even ((AddSubgroup.zmultiples b).relIndex H) ∧
        Even ((AddSubgroup.zmultiples c).relIndex H) ∧
        ∃ m n : ℤ, H.index • a = (2 * m) • b + (2 * n) • c)
    (hφ : ∃ φ : H →+ ZMod 2, (∀ t : H, (t : A) = b ∨ (t : A) = c → φ t = 1) ∧
      ∀ t : H, (t : A) = H.index • a → φ t = 0)
    (hs : 3 ≤ addOrderOf (H.index • a))
    (hn : Even ((AddSubgroup.zmultiples (H.index • a)).relIndex H))
    (hn4 : 4 ≤ (AddSubgroup.zmultiples (H.index • a)).relIndex H)
    (hnx : (AddSubgroup.zmultiples (H.index • a)).relIndex H ≤ 2 * H.index) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
  obtain ⟨φ, f1, f2⟩ := hφ
  obtain ⟨b', c', s, eb, ec, es, st', cl, hidx, ⟨ψ⟩⟩ := exists_layers st hH hg (by omega)
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1 ?_
  rw [← es, hidx] at hn hn4 hnx hN
  rw [← eb, ← ec, hidx, hidx] at hbc
  have φb := f1 b' (Or.inl eb)
  have φc := f1 c' (Or.inr ec)
  have pair : HasPair b' c' s := by
    rcases hbc with ⟨ob, oc⟩ | ⟨ob, oc, m, n, e⟩
    · exact exists_hasPair st' cl ob oc φb φc s
    · exact exists_hasPair_even st' cl ob oc ⟨m, n, Subtype.ext (by simp [es, e])⟩
  exact layered_wrap_double (by omega) (Or.inl ⟨hx2, pair⟩) hN φb φc (f2 _ es)
    (by rwa [← AddSubgroup.addOrderOf_coe, es]) hn hn4 hnx

end LayerStages
