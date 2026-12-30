module

public import MusicConjectures.Paths.ManyTours
public import MusicConjectures.Paths.ThreeChords

/-!
# An even number of layers with three tours

`ManyTours.lean` fills the gaps between the layers two at a time, so the number of layers is odd
there. For an even number, one gap has to be filled alone: each of the three cycles gives one edge
there, and the steps up must stay one tour. The three edges of `ThreeChords.lean` do this.

* `exists_state_of_edges`: the first gap is filled with three edges, if they leave one tour.
  `exists_state_of_good`: the three edges of `ThreeChords.lean`.
* `isHamiltonDecomposableInto_of_first_gaps`: the other gaps, once the first `k` are filled and an
  even number of them is left. `isHamiltonDecomposableInto_of_first_gap`: an even number of layers.
* **`isHamiltonDecomposableInto_of_layers_three_even`**: a step `a` that goes all round, and six
  steps that generate a subgroup of even index. The graph splits into four Hamilton cycles if the
  index is 2 and the subgroup has 13 elements or more, or if it has 19 or more.

P. Wu and Q. Peng, *Hamilton decompositions of abelian Cayley graphs in all even valencies*
(preprint of December 2026, not refereed; we know of no confirmation of it), proof of Theorem 5.1
pp. 13–16, also fill one gap with three edges and the others two at a time, for 19 elements or more.
The proof here does not rest on it.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers ThreeChords

universe u

variable {T : Type u} [AddCommGroup T] {m : ℕ} {s : T} {C : Fin 3 → SimpleGraph T}

/-- **The first gap filled alone** with three edges `p r`, `q r`, one of each cycle, that share no
place. The steps up stay one tour if a function that does not change along them is constant: `f t`
is its value at the place `t` of the first layer, `f (t + s)` the value one gap higher. -/
theorem exists_state_of_edges [DecidableEq T] {p q : Fin 3 → T} (adj : ∀ r, (C r).Adj (p r) (q r))
    (apart : ∀ r r', r ≠ r' → p r ≠ p r' ∧ p r ≠ q r' ∧ q r ≠ p r' ∧ q r ≠ q r')
    (round : ∀ f : T → Bool, (∀ t, (∀ r, t ≠ p r ∧ t ≠ q r) → f (t + s) = f t) →
      (∀ r, f (p r) = f (q r) ∧ f (p r + s) = f (q r + s)) → ∀ t t', f t = f t') (hm : 1 ≤ m) :
    ∃ e σ, State C m ∅ e σ ∧ One (up m s) σ ∧ ∀ r g, e r g ≠ none ↔ g < 1 := by
  -- the three exchanges
  obtain ⟨σ, S⟩ : ∃ σ, State C m ∅ (fun r g => if g = 0 then some (p r, q r) else none) σ := by
    have S₁ := (State.start (C := C) (m := m) (B := ∅)).put_of (r := 0) (g := 0) rfl (by simp)
      (Nat.zero_le _) (adj 0) (by simp) (by simp)
    have S₂ := S₁.put_of (r := 1) (g := 0) (by simp [LayerStages.put])
      (fun r₁ _ p' q' k => by
        rcases put_eq k with ⟨-, -, rfl, rfl⟩ | ⟨-, k⟩
        · exact apart 1 0 (by decide)
        · cases k)
      (Nat.zero_le _) (adj 1) (by simp) (by
        rintro g p q (rfl | k) k'
        · simp [LayerStages.put] at k'
        · omega)
    have S := S₂.put_of (r := 2) (g := 0) (by simp [LayerStages.put])
      (fun r₁ _ p' q' k => by
        rcases put_eq k with ⟨-, -, rfl, rfl⟩ | ⟨-, k⟩
        · exact apart 2 1 (by decide)
        · rcases put_eq k with ⟨-, -, rfl, rfl⟩ | ⟨-, k⟩
          · exact apart 2 0 (by decide)
          · cases k)
      (Nat.zero_le _) (adj 2) (by simp) (by
        rintro g p q (rfl | k) k'
        · simp [LayerStages.put] at k'
        · omega)
    have key : LayerStages.put (LayerStages.put (LayerStages.put (fun _ _ => none) 0 0 (p 0) (q 0))
        1 0 (p 1) (q 1)) 2 0 (p 2) (q 2) = fun r g => if g = 0 then some (p r, q r) else none := by
      funext r g
      by_cases hg : g = 0
      · subst hg
        fin_cases r <;> simp [LayerStages.put]
      · simp [LayerStages.put, hg]
    exact ⟨_, key ▸ S⟩
  refine ⟨_, σ, S, ?_, fun r₁ g => by by_cases hg : g = 0 <;> simp [hg]⟩
  -- a function that does not change along the tours is the same everywhere
  intro P hP
  have rise : ∀ g < m, ∀ t, P (pt m (g + 1) t, false) = P (pt m g t, true) := fun g hg t => by
    rw [← hP.1 (pt m g t, true)]
    simp [tie, up_pt hg]
  have whole : ∀ g, 0 < g → g ≤ m → ∀ t, P (pt m g t, true) = P (pt m g t, false) := by
    intro g hg hgm t
    rw [← hP.2 (pt m g t, false),
      S.whole hgm (fun r₁ p q k => by simp [hg.ne'] at k) false]
    rfl
  have climb : ∀ g, g ≤ m → 0 < g → ∀ t, P (pt m g t, true) = P (pt m 0 t, true) := by
    intro g
    induction g with
    | zero => omega
    | succ g ih =>
      intro hg _ t
      rw [whole _ (by omega) hg, rise g (by omega)]
      rcases Nat.eq_zero_or_pos g with rfl | k
      exacts [rfl, ih (by omega) k t]
  have col : ∀ t, P (pt m 0 t, true) = P (pt m 0 (t + s), false) := fun t => by
    rw [← climb m le_rfl (by omega), ← hP.1 (pt m m t, true)]
    simp [tie, up_last]
  have pair : ∀ r β, P (pt m 0 (p r), β) = P (pt m 0 (q r), β) := fun r β => by
    rw [← hP.2 (pt m 0 _, β), (S.done (r := r) (g := 0) (p := p r) (q := q r) (by simp) β).1]
  have low := round (fun t => P (pt m 0 t, false)) (fun t ht => by
      rw [← col, ← hP.2 (pt m 0 t, false), S.whole (Nat.zero_le _) (fun r p' q' k => by
        simp only [reduceIte, Option.some.injEq, Prod.mk.injEq] at k
        exact ⟨k.1 ▸ (ht r).1, k.2 ▸ (ht r).2⟩) false]
      rfl)
    (fun r => ⟨pair r _, by rw [← col, ← col]; exact pair r _⟩)
  have every : ∀ x, P x = P (pt m 0 0, false) := by
    rintro ⟨x, β⟩
    obtain ⟨g, hg, t, rfl⟩ := exists_pt x
    rcases Nat.eq_zero_or_pos g with rfl | k
    · cases β
      exacts [low t 0, (col t).trans (low _ 0)]
    · have : P (pt m g t, true) = P (pt m 0 0, false) :=
        (climb g hg k t).trans ((col t).trans (low _ 0))
      cases β
      exacts [(whole g k hg t).symm.trans this, this]
  exact fun x y => (every x).trans (every y).symm

/-- The three edges given one after the other. -/
theorem exists_state_of_three [DecidableEq T] {r r' r'' : Fin 3} (h1 : r ≠ r') (h2 : r ≠ r'')
    (h3 : r' ≠ r'') {a b a' b' a'' b'' : T} (e : (C r).Adj a b) (e' : (C r').Adj a' b')
    (e'' : (C r'').Adj a'' b'') (nodup : [a, b, a', b', a'', b''].Nodup)
    (round : ∀ f : T → Bool, (∀ t, t ∉ [a, b, a', b', a'', b''] → f (t + s) = f t) →
      f a = f b → f (a + s) = f (b + s) → f a' = f b' → f (a' + s) = f (b' + s) →
      f a'' = f b'' → f (a'' + s) = f (b'' + s) → ∀ t t', f t = f t') (hm : 1 ≤ m) :
    ∃ e σ, State C m ∅ e σ ∧ One (up m s) σ ∧ ∀ r g, e r g ≠ none ↔ g < 1 := by
  have all : ∀ r₁, r₁ = r ∨ r₁ = r' ∨ r₁ = r'' := by omega
  let p : Fin 3 → T := fun k => if k = r then a else if k = r' then a' else a''
  let q : Fin 3 → T := fun k => if k = r then b else if k = r' then b' else b''
  have p1 : p r = a ∧ q r = b := by simp [p, q]
  have p2 : p r' = a' ∧ q r' = b' := by simp [p, q, h1.symm]
  have p3 : p r'' = a'' ∧ q r'' = b'' := by simp [p, q, h2.symm, h3.symm]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, not_false_eq_true,
    List.nodup_nil, and_true] at nodup
  refine exists_state_of_edges (p := p) (q := q) (fun k => ?_) (fun k k' hk => ?_)
    (fun f f1 f2 => ?_) hm
  · rcases all k with rfl | rfl | rfl
    exacts [by rwa [p1.1, p1.2], by rwa [p2.1, p2.2], by rwa [p3.1, p3.2]]
  · rcases all k with rfl | rfl | rfl <;> rcases all k' with rfl | rfl | rfl <;>
      simp only [p1, p2, p3] <;> first | exact absurd rfl hk | tauto
  · have g1 := f2 r
    have g2 := f2 r'
    have g3 := f2 r''
    rw [p1.1, p1.2] at g1
    rw [p2.1, p2.2] at g2
    rw [p3.1, p3.2] at g3
    refine round f (fun t ht => f1 t fun k => ?_) g1.1 g1.2 g2.1 g2.2 g3.1 g3.2
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
    rcases all k with rfl | rfl | rfl <;> simp only [p1, p2, p3] <;> tauto

/-- One tour before: the three edges of `ThreeChords.lean`. -/
theorem exists_state_of_good [DecidableEq T] {h : ℕ}
    (inj : ∀ m n : ℤ, m • s = n • s ↔ (h : ℤ) ∣ m - n) (sur : ∀ t : T, ∃ n : ℤ, t = n • s)
    (good : Good C s h) (hm : 1 ≤ m) :
    ∃ e σ, State C m ∅ e σ ∧ One (up m s) σ ∧ ∀ r g, e r g ≠ none ↔ g < 1 := by
  obtain ⟨r, r', r'', h1, h2, h3, i, i', j, j', o, a, a', u, w, a'', huw⟩ := good
  have hu : i < u ∧ u < i + h ∧ u ≠ i' ∧ u ≠ j ∧ u ≠ j' := by
    rcases huw with ⟨k, -⟩ | ⟨k, -⟩ <;> rw [mem_two] at k <;> omega
  have hw : i < w ∧ w < i + h ∧ w ≠ i' ∧ w ≠ j ∧ w ≠ j' := by
    rcases huw with ⟨-, k⟩ | ⟨-, k⟩ <;> rw [mem_two] at k <;> omega
  have uw : u ≠ w := fun k => a''.ne (by rw [k])
  have ne : ∀ {x y : ℤ}, i ≤ x ∧ x < i + h → i ≤ y ∧ y < i + h → x ≠ y → x • s ≠ y • s := by
    intro x y hx hy hxy e
    have := Int.eq_zero_of_abs_lt_dvd ((inj x y).1 e) (by rw [abs_lt]; omega)
    omega
  refine exists_state_of_three h1 h2 h3 a a' a'' ?_ (fun f f0 e1 e1' e2 e2' e3 e3' => ?_) hm
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      exact ne (by omega) (by omega) (by omega)
  have next : ∀ n : ℤ, f ((n + 1) • s) = f (n • s + s) := fun n => by rw [add_zsmul, one_zsmul]
  have round : ∀ n : ℤ, i ≤ n → n < i + h → f (n • s) = f (i • s) :=
    const_round (f := fun n : ℤ => f (n • s)) o uw huw (by rw [(inj (i + h) i).2 (by simp)])
      (fun n n1 n2 k1 k2 k3 k4 k5 k6 => by
        rw [next, f0]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ne (by omega) (by omega) (by omega))
      e1 (by rw [next, next, e1']) e2 (by rw [next, next, e2']) e3 (by rw [next, next, e3'])
  have low : ∀ t, f t = f (i • s) := fun t => by
    obtain ⟨n, rfl⟩ := sur t
    have h0 : (0 : ℤ) < h := by omega
    have k : n • s = (i + (n - i) % h) • s := (inj _ _).2 ⟨(n - i) / h, by rw [Int.emod_def]; ring⟩
    rw [k]
    have := Int.emod_nonneg (n - i) h0.ne'
    have := Int.emod_lt_of_pos (n - i) h0
    exact round _ (by omega) (by omega)
  exact fun t t' => (low t).trans (low t').symm

/-- **The first `k` gaps filled**, with three cycles: if there are more, and an even number of them,
they are filled two at a time. -/
theorem isHamiltonDecomposableInto_of_first_gaps [Finite T] [DecidableEq T] {G : SimpleGraph T}
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) {k x : ℕ} (k1 : 1 ≤ k) (hx : k + 1 ≤ x)
    (even : Even (x - (k + 1))) (s0 : s ≠ 0 ∨ 2 ≤ k) (first : ∀ m, k ≤ m → ∃ e σ, State C m ∅ e σ ∧
      One (up m s) σ ∧ ∀ r g, e r g ≠ none ↔ g < k) (more : x = k + 1 ∨ HasPaths C) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) x ⊔ steep (Equiv.addRight s) x) 4 := by
  obtain ⟨n, rfl⟩ : ∃ n, x = k + 2 * n + 1 := by
    obtain ⟨n, hn⟩ := even
    exact ⟨n, by omega⟩
  obtain ⟨e, σ, S, h1, he⟩ : ∃ e σ, State C (k + 2 * n) ∅ e σ ∧ One (up (k + 2 * n) s) σ ∧
      ∀ r g, e r g ≠ none ↔ g < k + 2 * n := by
    obtain ⟨e, σ, S, h1, he⟩ := first (k + 2 * n) (by omega)
    rcases more with l | H
    · obtain rfl : n = 0 := by omega
      exact ⟨e, σ, S, h1, he⟩
    · exact H.fill S h1 he n le_rfl
  exact S.isHamiltonDecomposableInto_many hC hd (by omega) (s0.imp_right (by omega))
    (fun r g hg => (he r g).2 hg)
    (fun r => by by_contra l; exact lt_irrefl _ ((he r _).1 l)) h1

/-- **An even number of layers** with three cycles, once the first gap is filled. -/
theorem isHamiltonDecomposableInto_of_first_gap [Finite T] [DecidableEq T] {G : SimpleGraph T}
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) {x : ℕ} (hx : 2 ≤ x) (even : Even x)
    (s0 : s ≠ 0) (first : ∀ m, 1 ≤ m → ∃ e σ, State C m ∅ e σ ∧ One (up m s) σ ∧
      ∀ r g, e r g ≠ none ↔ g < 1) (more : x = 2 ∨ HasPaths C) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) x ⊔ steep (Equiv.addRight s) x) 4 :=
  isHamiltonDecomposableInto_of_first_gaps hC hd le_rfl hx (even.tsub even_two) (Or.inl s0) first
    more

/-! ### Groups -/

variable {A : Type u} [AddCommGroup A]

/-- **Layers with three cycles, an even number of them**: see the head of the file. -/
theorem isHamiltonDecomposableInto_of_layers_three_even [Finite A] {a : A} {L : Finset A}
    {H : AddSubgroup A} (six : L.card = 6) (h0 : 0 ∉ L) (neg : ∀ x ∈ L, -x ∈ L)
    (hH : AddSubgroup.closure (L : Set A) = H) (ha : AddSubgroup.zmultiples a = ⊤)
    (even : Even H.index) (hN : 13 ≤ Nat.card H) (hN' : H.index = 2 ∨ 19 ≤ Nat.card H)
    (three : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {t : H | (t : A) ∈ (L : Set A)}) 3) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a (L : Set A))) 4 := by
  classical
  have := Fintype.ofFinite H
  have hx : 2 ≤ H.index := by
    have : H.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
    obtain ⟨k, hk⟩ := even
    omega
  have hg : AddSubgroup.closure (insert a (L : Set A)) = ⊤ := by
    rw [eq_top_iff, ← ha, AddSubgroup.zmultiples_eq_closure]
    exact AddSubgroup.closure_mono (by simp)
  let s : H := ⟨H.index • a, H.nsmul_index_mem a⟩
  have gen := zmultiples_index_nsmul ha s rfl
  obtain ⟨ψ⟩ := exists_iso_of_subgroup_set (by simpa using h0) hH hg hx s rfl
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1 ?_
  obtain ⟨C, hC⟩ := PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.1 three
  obtain ⟨h1, h2, h3⟩ := PaperLib.SimpleGraph.isHamiltonDecomposition_iff.1 hC
  have order : addOrderOf s = Nat.card H := addOrderOf_eq_card_of_zmultiples_eq_top gen
  have inj : ∀ m n : ℤ, m • s = n • s ↔ (Nat.card H : ℤ) ∣ m - n := fun m n => by
    rw [← order, addOrderOf_dvd_iff_zsmul_eq_zero, sub_zsmul, ← sub_eq_add_neg,
      sub_eq_zero]
  have sur : ∀ t : H, ∃ n : ℤ, t = n • s := fun t => by
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (gen ▸ AddSubgroup.mem_top t)
    exact ⟨n, hn.symm⟩
  have deg : ∀ r v, ((C r).neighborSet v).encard = 2 := fun r =>
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      (h1 r)).2.2.1.2
  have conn : ∀ r, (C r).Connected := fun r =>
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      (h1 r)).2.2.2
  -- the six steps are multiples of `s`
  have memH : ∀ x ∈ L, x ∈ H := fun x hx => hH ▸ AddSubgroup.subset_closure hx
  obtain ⟨p₁, p₂, p₃, p0, p12, p23, p3, m1, m2, m3⟩ := exists_steps (L := L.subtype (· ∈ H)) inj sur
    (by omega) (by rw [Finset.card_subtype, Finset.filter_true_of_mem memH, six])
    (by simpa using h0) (fun x hx => by simpa using neg _ (Finset.mem_subtype.1 hx))
  have edge : ∀ p, p = p₁ ∨ p = p₂ ∨ p = p₃ → ∀ i : ℤ, ∃ r, (C r).Adj (i • s) ((i + p) • s) := by
    intro p hp i
    have mem : p • s ∈ L.subtype (· ∈ H) := by rcases hp with rfl | rfl | rfl <;> assumption
    rw [← iSup_adj, h3, ColourSwitch.circulantGraph_adj' (by simpa using h0)]
    refine Or.inr ?_
    rw [add_zsmul, add_sub_cancel_left]
    exact Finset.mem_subtype.1 mem
  have good := exists_good hN (Nat.card_eq_fintype_card).symm inj deg conn p0 p12 p23 p3 edge
  have s0 : s ≠ 0 := fun k => by
    rw [k, addOrderOf_zero] at order
    omega
  have := isHamiltonDecomposableInto_of_first_gap h1 (fun r r' h => h2 h) hx even s0
    (fun m hm => exists_state_of_good inj sur good hm)
    (hN'.imp_right fun k => hasPaths_three deg (by rwa [← Nat.card_eq_fintype_card]))
  rwa [h3] at this

end LayerStages
