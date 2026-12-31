module

public import MusicConjectures.Paths.SharedGaps
public import MusicConjectures.Paths.WrapLayers

/-!
# A step with an even number of tours, over layers that one step fills alone

A step `s` makes `n` tours of `M` layers, and each layer has three Hamilton cycles. When each cycle
is exchanged once in each of the `M - 1` gaps between layers, the parity can forbid that one tour is
left: that is so if `M` is odd, `n` is even, and every step of the layer goes from one half of the
tours to the other.

Here one exchange more is made, in the last gap, from the last layer back to the first
(`WrapLayers.lean` does it for six neighbours). It is made with a cycle that is the tour of one step
`b`. Such a cycle passes all the steps `b` in the same direction, so that the edge from `t` to
`t + b` and the one from `t + s` to `t + s + b` are passed the same way round. Then the copies of
that cycle stay in one piece when `M` is odd (`connected_joined_wrap`).

* `State.isHamiltonDecomposableInto_many_wrap`: all exchanges made, one more in the last gap.
* `exists_state_wrap`: the exchanges. The cycle of `b` makes the `n - 1` joins, one of them in the
  last gap; then the other gaps are filled two at a time.
* **`isHamiltonDecomposableInto_of_one_even_step`**: a step `a` with `n` tours, `n` even; a step `b`
  that generates a subgroup `H` alone, with 29 elements or more and an odd number `M > n` of
  classes; and four other steps that split `H` into two Hamilton cycles. Then the graph of all eight
  splits into four Hamilton cycles.

The proof does not rest on any preprint.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers TourDirection

universe u

variable {T : Type u} [AddCommGroup T] {m : ℕ} {s : T}

/-! ### The tour of one step -/

/-- The tour of a step that generates the group. -/
theorem isRun_nsmul [Finite T] {b : T} (top : AddSubgroup.zmultiples b = ⊤)
    (size : 3 ≤ Nat.card T) : IsRun (circulantGraph {b}) (fun i => i • b) (Nat.card T) := by
  have ord : addOrderOf b = Nat.card T := by
    rw [← Nat.card_zmultiples, top, AddSubgroup.card_top]
  have eq : ∀ {i j : ℕ}, i • b = j • b ↔ i % Nat.card T = j % Nat.card T := fun {i j} => by
    rw [nsmul_eq_nsmul_iff_modEq, ord]
    rfl
  have ex : ∀ t, ∃ i < Nat.card T, i • b = t := fun t => by
    have : t ∈ AddSubgroup.zmultiples b := top ▸ AddSubgroup.mem_top t
    rw [← mem_multiples_iff_mem_zmultiples, AddSubmonoid.mem_multiples_iff] at this
    obtain ⟨i, hi⟩ := this
    exact ⟨i % Nat.card T, Nat.mod_lt _ (by omega), by rw [← hi, eq, Nat.mod_mod]⟩
  have small : ∀ {i}, i < Nat.card T → i % Nat.card T = i := fun h => Nat.mod_eq_of_lt h
  refine ⟨?_, fun {i j} h1 h2 h3 h4 h => ?_, fun t => ?_, fun {i j} hi hj h => ?_,
    fun {t t'} => ?_⟩
  · rw [eq, Nat.mod_self, Nat.zero_mod]
  · rw [eq] at h
    rcases Nat.lt_or_ge i (Nat.card T) with k | k <;>
      rcases Nat.lt_or_ge j (Nat.card T) with k' | k'
    · rwa [small k, small k'] at h
    · obtain rfl : j = Nat.card T := by omega
      rw [small k, Nat.mod_self] at h
      omega
    · obtain rfl : i = Nat.card T := by omega
      rw [small k', Nat.mod_self] at h
      omega
    · omega
  · obtain ⟨i, hi, rfl⟩ := ex t
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact ⟨Nat.card T, by omega, le_rfl, by rw [eq, Nat.mod_self, Nat.zero_mod]⟩
    · exact ⟨i, h, hi.le, rfl⟩
  · rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, h'⟩
    · rwa [eq, small hi, small hj] at h
    · rw [eq, small hi] at h
      rw [eq, small hj] at h'
      rcases Nat.lt_or_ge (j + 1) (Nat.card T) with k | k
      · rw [small k] at h
        subst h
        rcases Nat.lt_or_ge (j + 1 + 1) (Nat.card T) with k' | k'
        · rw [small k'] at h'
          omega
        · rw [show j + 1 + 1 = Nat.card T by omega, Nat.mod_self] at h'
          omega
      · rw [show j + 1 = Nat.card T by omega, Nat.mod_self] at h
        subst h
        rw [small (by omega)] at h'
        omega
  · have b0 : b ≠ 0 := by
      rintro rfl
      rw [addOrderOf_zero] at ord
      omega
    rw [circulantGraph_adj]
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, h | h⟩
      · obtain ⟨i, hi, rfl⟩ := ex t'
        exact ⟨i, hi, by rw [succ_nsmul, Sym2.eq_swap, sub_eq_iff_eq_add'.1 h]⟩
      · obtain ⟨i, hi, rfl⟩ := ex t
        exact ⟨i, hi, by rw [succ_nsmul, sub_eq_iff_eq_add'.1 h]⟩
    · rintro ⟨i, -, h⟩
      rw [succ_nsmul] at h
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [b0]

/-- It passes each step in the same direction. -/
theorem dir_nsmul [Finite T] {b : T} (top : AddSubgroup.zmultiples b = ⊤)
    (size : 3 ≤ Nat.card T) (t : T) : Dir (fun i => i • b) (Nat.card T) t (t + b) := by
  obtain ⟨i, h1, h2, rfl⟩ := (isRun_nsmul top size).surj t
  rcases Nat.lt_or_ge i (Nat.card T) with h | h
  · exact ⟨i, h, rfl, succ_nsmul b i⟩
  · obtain rfl : i = Nat.card T := by omega
    have := (isRun_nsmul top size).closed
    simp only [zero_smul] at this
    exact ⟨0, by omega, by simp [this], by simp [this]⟩

/-! ### All exchanges made -/

/-- **All exchanges made, one more in the last gap, one steep tour**: `k + 1` Hamilton cycles, if
the two edges of the last exchange are passed the same way round and the number `m + 1` of layers is
odd. -/
theorem State.isHamiltonDecomposableInto_many_wrap [Finite T] {k : ℕ} {G : SimpleGraph T}
    {C : Fin k → SimpleGraph T} {e : Fin k → ℕ → Option (T × T)}
    {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} (S : State C m ∅ e σ)
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) (hm : 2 ≤ m) (even : m % 2 = 0)
    (full : ∀ r, ∀ g < m, e r g ≠ none) {r₀ : Fin k} {u v : T}
    (w1 : e r₀ m = some (u, v)) (w2 : ∀ r, r ≠ r₀ → e r m = none)
    (first : ∀ p q, e r₀ 0 = some (p, q) → s(u + s, v + s) ≠ s(p, q)) (h1 : One (up m s) σ)
    {f : ℕ → T} {N : ℕ} (R : IsRun (C r₀) f N) (d1 : Dir f N u v)
    (d2 : Dir f N (u + s) (v + s)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) (k + 1) := by
  classical
  have deg : ∀ r v, ((C r).neighborSet v).encard = 2 := fun r =>
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      (hC r)).2.2.1.2
  obtain ⟨p, q, at', adj, turn, apart⟩ := S.exists_edges_of_pos deg (by omega) full
  have hx : 2 ≤ m + 1 := by omega
  have ne : ∀ r g, p r g ≠ q r g := fun r g => (adj r g).ne
  have uv := R.adj_of_dir d1
  have uv' := R.adj_of_dir d2
  have m0 : ∀ {t t' : T}, pt m m t ≠ pt m 0 t' := fun h => by
    have := ((pt_inj le_rfl (Nat.zero_le _)).1 h).1; omega
  have wr : ∀ t, (steep (Equiv.addRight s) (m + 1)).Adj (pt m m t) (pt m 0 (t + s)) := fun t => by
    rw [pt_eq (by omega), pt_eq (by omega)]
    exact steep_adj_of_up hx (Or.inr ⟨rfl, rfl, rfl⟩)
  -- the square of the last gap, by its flat edges and by its steep edges
  let sf := sq (pt m m u) (pt m m v) (pt m 0 (u + s)) (pt m 0 (v + s))
  let st := sq (pt m m u) (pt m 0 (u + s)) (pt m m v) (pt m 0 (v + s))
  have sf_le : sf ≤ flat (C r₀) (m + 1) := sq_le ⟨rfl, uv⟩ ⟨rfl, uv'⟩
  have st_le : st ≤ steep (Equiv.addRight s) (m + 1) := sq_le (wr u) (wr v)
  -- the edges of the last gap are not those of another gap
  have off_f : Disjoint (given (p r₀) (q r₀) (ne r₀) (m + 1)) sf := by
    rw [disjoint_left]
    rintro a b ⟨h2, g, hg, h3, h4⟩ h
    have h4 := Sym2.eq_iff.2 h4
    rw [sq_adj] at h
    obtain ⟨i, hi, t, rfl⟩ := exists_pt a
    obtain ⟨j, hj, t', rfl⟩ := exists_pt b
    have h3 : i = g ∨ i = g + 1 := by rwa [pt_eq (by omega)] at h3
    have key : ∀ {l x y}, l ≤ m → s(pt m i t, pt m j t') = s(pt m l x, pt m l y) →
        i = l ∧ s(t, t') = s(x, y) := fun {l x y} hl h => by
      rcases Sym2.eq_iff.1 h with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
        obtain ⟨h7, rfl⟩ := (pt_inj hi hl).1 h5 <;> obtain ⟨-, rfl⟩ := (pt_inj hj hl).1 h6
      exacts [⟨h7, rfl⟩, ⟨h7, Sym2.eq_swap⟩]
    rcases h.1 with h | h
    · obtain ⟨rfl, k⟩ := key le_rfl h
      obtain rfl : i = g + 1 := by omega
      exact S.turn (at' r₀ g (by omega)) w1 (h4.symm.trans k)
    · obtain ⟨rfl, k⟩ := key (Nat.zero_le _) h
      obtain rfl : g = 0 := by omega
      exact first _ _ (at' r₀ 0 (by omega)) (k.symm.trans h4)
  have off_t : ∀ r, Disjoint (taken (p r) (q r) (m + 1)) st := fun r => by
    rw [disjoint_left]
    rintro a b ⟨-, g, hg, h3, -⟩ h
    rw [sq_adj] at h
    obtain ⟨i, hi, t, rfl⟩ := exists_pt a
    obtain ⟨j, hj, t', rfl⟩ := exists_pt b
    rw [pt_eq (by omega), pt_eq (by omega)] at h3
    simp only at h3
    rcases h.1 with h | h <;> rcases Sym2.eq_iff.1 h with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
      have h5 := ((pt_inj (by omega) (by omega)).1 h5).1 <;>
      have h6 := ((pt_inj (by omega) (by omega)).1 h6).1 <;> omega
  have sum : ∀ {K L : SimpleGraph (Fin (m + 1) × T)}, Disjoint K L → ∀ v,
      ((K ⊔ L).neighborSet v).encard = (K.neighborSet v).encard + (L.neighborSet v).encard := by
    intro K L h v
    rw [← Set.encard_union_eq (Set.disjoint_left.2 fun w hw hw' => disjoint_left.1 h v w hw hw')]
    rfl
  have deg_sq : ∀ v, (sf.neighborSet v).encard = (st.neighborSet v).encard := by
    intro w
    have n1 : pt m m u ≠ pt m m v := fun h => uv.ne ((pt_inj le_rfl le_rfl).1 h).2
    have n2 : pt m 0 (u + s) ≠ pt m 0 (v + s) := fun h =>
      uv'.ne ((pt_inj (Nat.zero_le _) (Nat.zero_le _)).1 h).2
    rw [encard_sq ⟨n1, m0, m0, m0, m0, n2⟩, encard_sq ⟨m0, n1, m0, m0.symm, n2, m0⟩]
    exact if_congr (by tauto) rfl rfl
  refine isHamiltonDecomposableInto_of_exchange (S := steep (Equiv.addRight s) (m + 1))
    (A := fun r => flat (C r) (m + 1))
    (g := fun r => given (p r) (q r) (ne r) (m + 1) ⊔ if r = r₀ then sf else ⊥)
    (t := fun r => taken (p r) (q r) (m + 1) ⊔ if r = r₀ then st else ⊥)
    (encard_steep (τ := Equiv.addRight s) (Or.inr (by omega)) hx)
    (fun r v => ?_) (fun r r' h => ?_)
    (fun r => disjoint_flat_steep hx) (fun r => ?_) (fun r => ?_)
    (fun r r' h => ?_) (fun r w => ?_) (fun v w => ?_) (fun r => ?_) ?_
  · rw [encard_flat]
    exact deg r v.2
  · rw [disjoint_left]
    exact fun v w h1 h2 => disjoint_left.1 (hd r r' h) _ _ h1.2 h2.2
  · split_ifs with h
    · subst h
      exact sup_le (given_le (adj r)) sf_le
    · simpa using given_le (adj r)
  · split_ifs with h
    · exact sup_le (taken_le hx) st_le
    · simpa using taken_le hx
  · have main : Disjoint (taken (p r) (q r) (m + 1)) (taken (p r') (q r') (m + 1)) := by
      rw [disjoint_left]
      rintro v w ⟨-, g, hg, h3, h4⟩ ⟨-, g', -, h3', h4'⟩
      obtain rfl : g = g' := by omega
      have := apart r r' h g (by omega)
      grind
    split_ifs with h2 h3 h3
    · exact absurd (h2.trans h3.symm) h
    · simpa using ⟨main, (off_t r').symm⟩
    · simpa using ⟨main, off_t r⟩
    · simpa using main
  · split_ifs with h
    · subst h
      rw [sum off_f, sum (off_t r), encard_given_eq_taken (turn r), deg_sq]
    · simpa using encard_given_eq_taken (turn r) w
  · simp only [flat, sup_adj, iSup_adj, exists_and_left]
  · split_ifs with h
    · subst h
      refine (connected_joined_wrap (n := ne r) R (adj r) (by omega) d1
        (Or.inl ⟨even, d2⟩)).mono fun a b h => ?_
      simp only [sup_adj, sdiff_adj] at h ⊢
      tauto
    · simpa using connected_joined (hC r) hx (adj r)
  · set K := (steep (Equiv.addRight s) (m + 1) \ ⨆ r, taken (p r) (q r) (m + 1) ⊔
        if r = r₀ then st else ⊥) ⊔
      ⨆ r, given (p r) (q r) (ne r) (m + 1) ⊔ if r = r₀ then sf else ⊥
    have giv : ∀ r, ∀ g < m, ∀ i, i = g ∨ i = g + 1 →
        K.connectedComponentMk (pt m i (p r g)) = K.connectedComponentMk (pt m i (q r g)) := by
      intro r g hg i hi
      refine ConnectedComponent.sound (Adj.reachable (Or.inr ?_))
      rw [iSup_adj, pt_eq (by omega), pt_eq (by omega)]
      exact ⟨r, Or.inl ⟨rfl, g, by omega, hi, Or.inl ⟨rfl, rfl⟩⟩⟩
    have last : ∀ {a b}, sf.Adj a b → K.connectedComponentMk a = K.connectedComponentMk b :=
      fun h => by
        refine ConnectedComponent.sound (Adj.reachable (Or.inr ?_))
        rw [iSup_adj]
        exact ⟨r₀, Or.inr (by rwa [ite_eq_left rfl])⟩
    refine connected_of_const fun i hi t => S.const h1
      (fun g t => K.connectedComponentMk (pt m g t)) (fun g hg t ht => ?_)
      (fun r g hg p' q' h => ?_) (fun t ht => ?_) (fun r p' q' h => ?_) hi t
    · refine ConnectedComponent.sound (Adj.reachable (Or.inl ⟨?_, ?_⟩))
      · rw [pt_eq (by omega), pt_eq (by omega)]
        exact steep_adj_of_up hx (Or.inl ⟨rfl, rfl⟩)
      · rw [iSup_adj]
        rintro ⟨r, h | h⟩
        · rw [pt_eq (by omega), pt_eq (by omega)] at h
          obtain ⟨-, g', -, h3, h4⟩ := h
          simp only at h3 h4
          obtain rfl : g' = g := by omega
          have := ht r _ _ (at' r _ hg)
          tauto
        · split_ifs at h
          · rw [sq_adj] at h
            rcases h.1 with h | h <;> rcases Sym2.eq_iff.1 h with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
              have h5 := ((pt_inj (by omega) (by omega)).1 h5).1 <;>
              have h6 := ((pt_inj (by omega) (by omega)).1 h6).1 <;> omega
          · exact h
    · rw [at' r g hg] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨giv r g hg g (Or.inl rfl), giv r g hg (g + 1) (Or.inr rfl)⟩
    · refine ConnectedComponent.sound (Adj.reachable (Or.inl ⟨wr t, ?_⟩))
      rw [iSup_adj]
      rintro ⟨r, h | h⟩
      · rw [pt_eq (by omega), pt_eq (by omega)] at h
        obtain ⟨-, g', -, h3, -⟩ := h
        simp only at h3
        omega
      · split_ifs at h
        · rw [sq_adj] at h
          have tuv := ht r₀ _ _ w1
          rcases h.1 with h | h <;> rcases Sym2.eq_iff.1 h with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
            have h5 := (pt_inj (by omega) (by omega)).1 h5
          · exact tuv.1 h5.2
          · omega
          · exact tuv.2 h5.2
          · omega
        · exact h
    · by_cases k : r = r₀
      · subst k
        rw [w1] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨last (sq_adj.2 ⟨Or.inl rfl, fun h => uv.ne ((pt_inj le_rfl le_rfl).1 h).2⟩),
          last (sq_adj.2 ⟨Or.inr rfl, fun h =>
            uv'.ne ((pt_inj (Nat.zero_le _) (Nat.zero_le _)).1 h).2⟩)⟩
      · rw [w2 r k] at h
        cases h

/-! ### The exchanges -/

/-- **The exchanges, one of them in the last gap.** There are `n` tours, `n` is even, and `m ≥ n`
gaps before the last, an even number too. `D` is one of the two directions of the first cycle. -/
theorem exists_state_wrap [Finite T] [DecidableEq T] {C : Fin 3 → SimpleGraph T} {n : ℕ}
    (index : (AddSubgroup.zmultiples s).index = n) (size : 29 ≤ Nat.card T)
    (deg : ∀ r v, ((C r).neighborSet v).encard = 2) (conn : (C 0).Connected) {D : T → T → Prop}
    (dir : ∀ p q, (C 0).Adj p q → D p q ∨ D q p) (n2 : 2 ≤ n) (evenn : Even n) (evenm : Even m)
    (hm : n ≤ m) :
    ∃ e σ u v, State C m ∅ e σ ∧ One (up m s) σ ∧ (∀ r, ∀ g < m, e r g ≠ none) ∧ D u v ∧
      e 0 m = some (u, v) ∧ (∀ r, r ≠ 0 → e r m = none) ∧
        ∀ p q, e 0 0 = some (p, q) → s(u + s, v + s) ≠ s(p, q) := by
  have := Fintype.ofFinite T
  rw [Nat.card_eq_fintype_card] at size
  obtain ⟨h, rfl⟩ := evenn
  obtain ⟨j, rfl⟩ := evenm
  obtain ⟨l, card, cls⟩ := exists_labels s
  rw [index] at card
  have hs : ∀ t, l (t + s) = l t := fun t => ((cls t _).2 ⟨1, by simp⟩).symm
  have S₀ : State C (j + j) ∅ (fun _ _ => none) fun a => (a.1, !a.2) := State.start
  have L₀ := Level.start (ι := Fin 3) (m := j + j) hs fun t t' => (cls t t').1
  -- all joins but one, from the third gap on
  obtain ⟨e₁, σ₁, c₁, δ₁, S₁, L₁, k₁, f₁, -⟩ := L₀.joins conn (h + h - 2) (g := 2) S₀ (by omega)
    (fun _ _ _ => rfl) (by omega)
  simp only [ne_eq, not_true_eq_false, false_or] at f₁
  have none₁ : ∀ i g, ¬ (i = 0 ∧ 2 ≤ g ∧ g < 2 + (h + h - 2)) → e₁ i g = none := fun i g k => by
    by_contra k'
    exact k ((f₁ i g).1 k')
  -- the last one, in the last gap
  obtain ⟨u, v, uv, duv, ne⟩ : ∃ u v, (C 0).Adj u v ∧ D u v ∧ c₁ u ≠ c₁ v := by
    obtain ⟨p, q, pq, ne⟩ := exists_cross (c := c₁) conn fun k => by
      have := count_le_one.2 k
      omega
    rcases dir p q pq with k | k
    exacts [⟨p, q, pq, k, ne⟩, ⟨q, p, pq.symm, k, ne.symm⟩]
  obtain ⟨σ₂, δ₂, S₂, L₂⟩ := L₁.join S₁ (g := j + j) le_rfl
    (fun i => none₁ i _ (by omega)) uv ne
  have o₂ := L₂.one (by have := count_glue ne; omega)
  have f₂ : ∀ i g, LayerStages.put e₁ 0 (j + j) u v i g ≠ none ↔
      i = 0 ∧ (g = j + j ∨ 2 ≤ g ∧ g < h + h) := fun i g => by
    by_cases k : i = 0 ∧ g = j + j
    · simp [LayerStages.put, k]
    · simp only [LayerStages.put, k, ite_false, f₁]
      omega
  have w₂ : LayerStages.put e₁ 0 (j + j) u v 0 (j + j) = some (u, v) := by simp [LayerStages.put]
  generalize LayerStages.put e₁ 0 (j + j) u v = e₂ at S₂ f₂ w₂
  have none₂ : ∀ i g, ¬ (i = 0 ∧ (g = j + j ∨ 2 ≤ g ∧ g < h + h)) → e₂ i g = none :=
    fun i g k => by
      by_contra k'
      exact k ((f₂ i g).1 k')
  -- the gaps that are left, two at a time
  obtain ⟨e₃, σ₃, S₃, o₃, z₃, f₃, y₃⟩ := S₂.fill_run size (by simp) (deg 0) (j - h) (g := h + h) o₂
    (by omega) fun g _ _ => none₂ _ _ (by omega)
  obtain ⟨e₄, σ₄, S₄, o₄, z₄, f₄, y₄⟩ := S₃.fill_run size (by simp) (deg 1) j (g := 0) o₃
    (by omega) fun g _ _ => by
      rw [z₃ 1 (by decide)]
      exact none₂ _ _ (by simp)
  obtain ⟨e₅, σ₅, S₅, o₅, z₅, f₅, y₅⟩ := S₄.fill_run size (by simp) (deg 2) j (g := 0) o₄
    (by omega) fun g _ _ => by
      rw [z₄ 2 (by decide), z₃ 2 (by decide)]
      exact none₂ _ _ (by simp)
  have e0 : e₅ 0 = e₃ 0 := by rw [z₅ 0 (by decide), z₄ 0 (by decide)]
  have low : ∀ g < 2, e₅ 0 g = none := fun g hg => by
    rw [e0]
    by_contra k
    rcases (f₃ g).1 k with k | k
    · exact k (none₂ _ _ (by omega))
    · omega
  obtain ⟨e₆, σ₆, S₆, o₆, z₆, f₆, a₆, y₆⟩ := S₅.fill_next size (by simp) (deg 0) o₅ (g := 0)
    (by omega) (low 0 (by omega)) (low 1 (by omega)) (E := ends (e₅ 0 2) ∪ {u + s, v + s})
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (card_ends _) Finset.card_le_two)) (by
      rintro g (rfl | k)
      · exact Finset.subset_union_left
      · omega)
  have w₃ : e₃ 0 (j + j) = some (u, v) := by rw [y₃ _ _ (by rw [w₂]; simp), w₂]
  have w₆ : e₆ 0 (j + j) = some (u, v) := by
    rw [y₆ _ _ (by rw [e0, w₃]; simp), e0, w₃]
  have r1 : e₆ 1 = e₄ 1 := by rw [z₆ 1 (by decide), z₅ 1 (by decide)]
  have r2 : e₆ 2 = e₅ 2 := z₆ 2 (by decide)
  refine ⟨e₆, σ₆, u, v, S₆, o₆, fun r g hg => ?_, duv, w₆, fun r hr => ?_, fun p q h h' => ?_⟩
  · obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by revert r; decide
    · rw [f₆, e0, f₃, f₂]
      simp only [true_and]
      omega
    · rw [r1, f₄]
      exact Or.inr ⟨by omega, by omega⟩
    · rw [r2, f₅]
      exact Or.inr ⟨by omega, by omega⟩
  · by_contra k
    obtain rfl | rfl : r = 1 ∨ r = 2 := by omega
    · rw [r1, ← ne_eq, f₄, z₃ 1 (by decide), f₂] at k
      simp at k
      omega
    · rw [r2, ← ne_eq, f₅, z₄ 2 (by decide), z₃ 2 (by decide), f₂] at k
      simp at k
      omega
  · have := a₆ p q h
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at this
    rcases Sym2.eq_iff.1 h' with ⟨-, k⟩ | ⟨k, -⟩
    exacts [this.2.2 k.symm, this.2.1 k.symm]

/-! ### Groups -/

/-- **Layers that one step fills alone, from the layers to the group**: a step `a`; a step `b` that
generates a subgroup `H` alone; and steps `L` that split `H` into two Hamilton cycles, `C 0` and
`C 1`. The layers are the classes of `H`, `s` is the first multiple of `a` in `H`, the cycle 0 is
the tour of `b`, and the two next ones are `C 0` and `C 1`. -/
theorem isHamiltonDecomposableInto_of_filled_group {A : Type u} [AddCommGroup A] [Finite A]
    {a b : A} {L : Set A} {H : AddSubgroup A} (h0 : 0 ∉ L) (hH : AddSubgroup.closure L = H)
    (hb : AddSubgroup.zmultiples b = H) (hbL : b ∉ L ∧ -b ∉ L)
    (hg : AddSubgroup.closure (insert a (insert b L)) = ⊤) (size : 3 ≤ Nat.card H)
    (two' : 2 ≤ H.index) {C : Fin 2 → SimpleGraph H}
    (hC : PaperLib.SimpleGraph.IsHamiltonDecomposition (circulantGraph {t : H | (t : A) ∈ L}) C)
    (key : ∀ (m : ℕ) (s b' : H) (D : Fin 3 → SimpleGraph H), H.index = m + 1 →
      (AddSubgroup.zmultiples s).index = (AddSubgroup.zmultiples a).index →
      (s : A) ∈ AddSubgroup.zmultiples a → (b' : A) = b →
      AddSubgroup.zmultiples b' = ⊤ → D 0 = circulantGraph {b'} → (∀ r : Fin 2, D r.succ = C r) →
      (∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph
        (circulantGraph {t : H | (t : A) ∈ insert b L}) (D r)) →
      (∀ r r', r ≠ r' → Disjoint (D r) (D r')) →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto
        (flat (⨆ r, D r) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) 4) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a (insert b L))) 4 := by
  classical
  have bH : b ∈ H := hb ▸ AddSubgroup.mem_zmultiples b
  have b0 : b ≠ 0 := by
    rintro rfl
    rw [← hb, AddSubgroup.zmultiples_zero_eq_bot, AddSubgroup.card_bot] at size
    omega
  have h0' : 0 ∉ insert b L := fun h => h.elim (fun h => b0 h.symm) h0
  have hH' : AddSubgroup.closure (insert b L) = H := by
    refine le_antisymm ?_ (hH ▸ AddSubgroup.closure_mono (Set.subset_insert b L))
    rw [AddSubgroup.closure_le, Set.insert_subset_iff]
    exact ⟨bH, fun t ht => hH ▸ AddSubgroup.subset_closure ht⟩
  obtain ⟨m, hm⟩ : ∃ m, H.index = m + 1 := ⟨H.index - 1, by omega⟩
  let s : H := ⟨H.index • a, H.nsmul_index_mem a⟩
  have index : (AddSubgroup.zmultiples s).index = (AddSubgroup.zmultiples a).index := by
    refine index_zmultiples_index_nsmul ?_ s rfl
    rw [eq_top_iff, ← hg, AddSubgroup.closure_le, Set.insert_subset_iff]
    exact ⟨AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples a), fun t ht =>
      AddSubgroup.mem_sup_right (hH' ▸ AddSubgroup.subset_closure ht)⟩
  obtain ⟨ψ⟩ := exists_iso_of_subgroup_set h0' hH' hg (by omega) s rfl
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1 ?_
  -- the three cycles of a layer
  let b' : H := ⟨b, bH⟩
  have top : AddSubgroup.zmultiples b' = ⊤ := by
    refine eq_top_iff.2 fun t _ => ?_
    obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 (hb.ge t.2)
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨j, Subtype.ext hj⟩
  obtain ⟨h1, h2, h3⟩ := PaperLib.SimpleGraph.isHamiltonDecomposition_iff.1 hC
  let D : Fin 3 → SimpleGraph H := Fin.cons (circulantGraph {b'}) C
  have b2 : b' + b' ≠ 0 := fun h => by
    have := addOrderOf_dvd_of_nsmul_eq_zero (x := b') (n := 2) (by rw [two_nsmul, h])
    rw [← Nat.card_zmultiples, top, AddSubgroup.card_top] at this
    have := Nat.le_of_dvd two_pos this
    omega
  have adj : ∀ t t' : H, (circulantGraph {t : H | (t : A) ∈ insert b L}).Adj t t' ↔
      (circulantGraph {b'}).Adj t t' ∨ (circulantGraph {t : H | (t : A) ∈ L}).Adj t t' :=
    fun t t' => by
      simp only [circulantGraph_adj, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        b', Subtype.ext_iff]
      tauto
  have ham : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph
      (circulantGraph {t : H | (t : A) ∈ insert b L}) (circulantGraph {b'}) :=
    PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
      ⟨inferInstance, inferInstance, ⟨fun t t' h => (adj t t').2 (Or.inl h),
        ColourSwitch.circulantGraph_singleton_encard b2⟩,
        ColourSwitch.circulantGraph_singleton_connected top⟩
  have hD : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph
      (circulantGraph {t : H | (t : A) ∈ insert b L}) (D r) := by
    refine Fin.cases ham fun r => ?_
    have := PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1 (h1 r)
    exact PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
      ⟨inferInstance, inferInstance, ⟨fun t t' h => (adj t t').2 (Or.inr (this.2.2.1.1 h)),
        this.2.2.1.2⟩, this.2.2.2⟩
  have dis : ∀ r, Disjoint (circulantGraph {b'}) (C r) := fun r => by
    rw [disjoint_left]
    intro t t' h h'
    have h' := (h1 r).le h'
    simp only [circulantGraph_adj, Set.mem_ofPred_eq, Set.mem_singleton_iff] at h h'
    rcases h.2 with h | h
    · rw [h, ← neg_sub t t', h] at h'
      exact h'.2.elim hbL.1 hbL.2
    · rw [h, ← neg_sub t' t, h] at h'
      exact h'.2.elim hbL.2 hbL.1
  have hd : ∀ r r', r ≠ r' → Disjoint (D r) (D r') := by
    refine Fin.cases (Fin.cases (fun h => absurd rfl h) fun r' _ => dis r') fun r =>
      Fin.cases (fun _ => (dis r).symm) fun r' h => h2 fun k => h (congrArg Fin.succ k)
  have sup : ⨆ r, D r = circulantGraph {t : H | (t : A) ∈ insert b L} := by
    ext t t'
    rw [adj, ← h3]
    simp only [iSup_adj, Fin.exists_fin_succ (n := 2), D, Fin.cons_zero, Fin.cons_succ]
  have := key m s b' D hm index (nsmul_mem (AddSubgroup.mem_zmultiples a) _) rfl top rfl
    (fun _ => rfl) hD hd
  rwa [sup, ← hm] at this

/-- **A step with an even number of tours, over layers that one step fills alone**: a step `a` with
`n` tours, `n` even; a step `b` that generates a subgroup `H` alone, with an odd number `M > n` of
classes; and steps `L` that split `H` into two Hamilton cycles. See the head of the file. -/
theorem isHamiltonDecomposableInto_of_one_even_step {A : Type u} [AddCommGroup A] [Finite A]
    {a b : A} {L : Set A} {H : AddSubgroup A} (h0 : 0 ∉ L) (hH : AddSubgroup.closure L = H)
    (hb : AddSubgroup.zmultiples b = H) (hbL : b ∉ L ∧ -b ∉ L)
    (hg : AddSubgroup.closure (insert a (insert b L)) = ⊤) (size : 29 ≤ Nat.card H)
    (one : (AddSubgroup.zmultiples a).index ≠ 1) (evenn : Even (AddSubgroup.zmultiples a).index)
    (odd : Odd H.index) (lt : (AddSubgroup.zmultiples a).index < H.index)
    (two : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {t : H | (t : A) ∈ L}) 2) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a (insert b L))) 4 := by
  classical
  have n0 : (AddSubgroup.zmultiples a).index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  obtain ⟨C, hC⟩ := PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.1 two
  refine isHamiltonDecomposableInto_of_filled_group h0 hH hb hbL hg (by omega) (by omega) hC
    fun m s b' D hm index _ _ top D0 _ hD hd => ?_
  obtain ⟨j, hj⟩ := odd
  have R := isRun_nsmul top (by omega)
  rw [← D0] at R
  have ham := fun r =>
    PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1 (hD r)
  obtain ⟨e, σ, u, v, S, o, full, d1, w1, w2, first⟩ := exists_state_wrap (C := D) (m := m) index
    size (fun r => (ham r).2.2.1.2) (ham 0).2.2.2 (fun p q => R.dir_or) (by omega)
    evenn ⟨j, by omega⟩ (by omega)
  have d2 : Dir (fun i => i • b') (Nat.card H) (u + s) (v + s) := by
    have key : v = u + b' := by
      obtain ⟨i, -, rfl, rfl⟩ := d1
      exact succ_nsmul b' i
    rw [key, add_right_comm]
    exact dir_nsmul top (by omega) _
  exact S.isHamiltonDecomposableInto_many_wrap hD hd (by omega) (by omega) full w1 w2 first o R
    d1 d2

end LayerStages
