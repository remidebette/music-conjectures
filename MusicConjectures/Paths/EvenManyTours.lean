module

public import MusicConjectures.Paths.ManyTours
public import MusicConjectures.Paths.ThreeChords

/-!
# An even number of layers with three tours

`ManyTours.lean` fills the gaps between the layers two at a time, so the number of layers is odd
there. For an even number, one gap has to be filled alone: each of the three cycles gives one edge
there, and the steps up must stay one tour. The three edges of `ThreeChords.lean` do this.

* `exists_state_of_good`: the first gap is filled with these three edges.
* `isHamiltonDecomposableInto_of_good`: an even number of layers.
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

/-- **The first gap filled alone** with three edges, one of each cycle. The steps up stay one tour.
-/
theorem exists_state_of_good [DecidableEq T] {h : ℕ}
    (inj : ∀ m n : ℤ, m • s = n • s ↔ (h : ℤ) ∣ m - n) (sur : ∀ t : T, ∃ n : ℤ, t = n • s)
    (good : Good C s h) (hm : 1 ≤ m) :
    ∃ e σ, State C m ∅ e σ ∧ One (up m s) σ ∧ ∀ r g, e r g ≠ none ↔ g < 1 := by
  obtain ⟨r, r', r'', h1, h2, h3, i, i', j, j', o, a, a', u, w, a'', huw⟩ := good
  have hu : i < u ∧ u < i + h ∧ u ≠ i' ∧ u ≠ j ∧ u ≠ j' := by
    rcases huw with ⟨k, -⟩ | ⟨k, -⟩ <;> rw [mem_two] at k <;> omega
  have hw : i < w ∧ w < i + h ∧ w ≠ i' ∧ w ≠ j ∧ w ≠ j' := by
    rcases huw with ⟨-, k⟩ | ⟨-, k⟩ <;> rw [mem_two] at k <;> omega
  have ne : ∀ {x y : ℤ}, i ≤ x → x < i + h → i ≤ y → y < i + h → x ≠ y → x • s ≠ y • s := by
    intro x y x1 x2 y1 y2 hxy e
    have := Int.eq_zero_of_abs_lt_dvd ((inj x y).1 e) (by rw [abs_lt]; omega)
    omega
  -- the three exchanges
  have S₁ := (State.start (C := C) (m := m) (B := ∅)).put_of (r := r) (g := 0) rfl (by simp)
    (Nat.zero_le _) a (by simp) (by simp)
  have S₂ := S₁.put_of (r := r') (g := 0) (by simp [LayerStages.put, h1.symm])
    (fun r₁ _ p q k => by
      rcases put_eq k with ⟨-, -, rfl, rfl⟩ | ⟨-, k⟩
      · refine ⟨ne ?_ ?_ ?_ ?_ ?_, ne ?_ ?_ ?_ ?_ ?_, ne ?_ ?_ ?_ ?_ ?_, ne ?_ ?_ ?_ ?_ ?_⟩ <;>
          omega
      · cases k)
    (Nat.zero_le _) a' (by simp) (by
      rintro g p q (rfl | k) k'
      · simp [LayerStages.put] at k'
      · omega)
  have S := S₂.put_of (r := r'') (g := 0) (by simp [LayerStages.put, h2.symm, h3.symm])
    (fun r₁ _ p q k => by
      rcases put_eq k with ⟨-, -, rfl, rfl⟩ | ⟨-, k⟩
      · refine ⟨ne ?_ ?_ ?_ ?_ ?_, ne ?_ ?_ ?_ ?_ ?_, ne ?_ ?_ ?_ ?_ ?_, ne ?_ ?_ ?_ ?_ ?_⟩ <;>
          omega
      · rcases put_eq k with ⟨-, -, rfl, rfl⟩ | ⟨-, k⟩
        · refine ⟨ne ?_ ?_ ?_ ?_ ?_, ne ?_ ?_ ?_ ?_ ?_, ne ?_ ?_ ?_ ?_ ?_, ne ?_ ?_ ?_ ?_ ?_⟩ <;>
            omega
        · cases k)
    (Nat.zero_le _) a'' (by simp) (by
      rintro g p q (rfl | k) k'
      · simp [LayerStages.put] at k'
      · omega)
  set e := LayerStages.put (LayerStages.put (LayerStages.put (fun _ _ => none) r 0 (i • s) (i' • s))
    r' 0 (j • s) (j' • s)) r'' 0 (u • s) (w • s) with he
  have er : e r 0 = some (i • s, i' • s) := by simp [he, LayerStages.put, h1, h2]
  have er' : e r' 0 = some (j • s, j' • s) := by simp [he, LayerStages.put, h3]
  have er'' : e r'' 0 = some (u • s, w • s) := by simp [he, LayerStages.put]
  have eg : ∀ r₁ g, 0 < g → e r₁ g = none := fun r₁ g hg => by
    simp [he, LayerStages.put, show g ≠ 0 by omega]
  have all : ∀ r₁, r₁ = r ∨ r₁ = r' ∨ r₁ = r'' := by omega
  refine ⟨e, _, S, ?_, fun r₁ g => ⟨fun k => ?_, fun k => ?_⟩⟩
  rotate_left
  · by_contra k'
    exact k (eg r₁ g (by omega))
  · obtain rfl : g = 0 := by omega
    rcases all r₁ with rfl | rfl | rfl
    exacts [by simp [er], by simp [er'], by simp [er'']]
  -- a function that does not change along the tours is the same everywhere
  intro P hP
  have rise : ∀ g < m, ∀ t, P (pt m (g + 1) t, false) = P (pt m g t, true) := fun g hg t => by
    rw [← hP.1 (pt m g t, true)]
    simp [tie, up_pt hg]
  have whole : ∀ g, 0 < g → g ≤ m → ∀ t, P (pt m g t, true) = P (pt m g t, false) := by
    intro g hg hgm t
    rw [← hP.2 (pt m g t, false),
      S.whole hgm (fun r₁ p q k => by rw [eg r₁ g hg] at k; cases k) false]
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
  have pair : ∀ {r₁ p q}, e r₁ 0 = some (p, q) → ∀ β, P (pt m 0 p, β) = P (pt m 0 q, β) :=
    fun k β => by rw [← hP.2 (pt m 0 _, β), (S.done k β).1]
  have next : ∀ n : ℤ, P (pt m 0 ((n + 1) • s), false) = P (pt m 0 (n • s), true) := fun n => by
    rw [col, add_zsmul, one_zsmul]
  have round : ∀ n : ℤ, i ≤ n → n < i + h →
      P (pt m 0 (n • s), false) = P (pt m 0 (i • s), false) := by
    refine const_round (f := fun n : ℤ => P (pt m 0 (n • s), false)) o
      (fun k => a''.ne (by rw [k])) huw ?_ (fun n n1 n2 k1 k2 k3 k4 k5 k6 => ?_) (pair er _) ?_
      (pair er' _) ?_ (pair er'' _) ?_
    · rw [(inj (i + h) i).2 (by simp)]
    · rw [next, ← hP.2 (pt m 0 (n • s), false), S.whole (Nat.zero_le _) (fun r₁ p q k => ?_) false]
      · rfl
      · rcases all r₁ with rfl | rfl | rfl
        · rw [er] at k
          simp only [Option.some.injEq, Prod.mk.injEq] at k
          rw [← k.1, ← k.2]
          exact ⟨ne n1 n2 (by omega) (by omega) k1, ne n1 n2 (by omega) (by omega) k2⟩
        · rw [er'] at k
          simp only [Option.some.injEq, Prod.mk.injEq] at k
          rw [← k.1, ← k.2]
          exact ⟨ne n1 n2 (by omega) (by omega) k3, ne n1 n2 (by omega) (by omega) k4⟩
        · rw [er''] at k
          simp only [Option.some.injEq, Prod.mk.injEq] at k
          rw [← k.1, ← k.2]
          exact ⟨ne n1 n2 (by omega) (by omega) k5, ne n1 n2 (by omega) (by omega) k6⟩
    all_goals rw [next, next]
    exacts [pair er _, pair er' _, pair er'' _]
  have low : ∀ t, P (pt m 0 t, false) = P (pt m 0 (i • s), false) := fun t => by
    obtain ⟨n, rfl⟩ := sur t
    have h0 : (0 : ℤ) < h := by omega
    have k : n • s = (i + (n - i) % h) • s := (inj _ _).2 ⟨(n - i) / h, by rw [Int.emod_def]; ring⟩
    rw [k]
    have := Int.emod_nonneg (n - i) h0.ne'
    have := Int.emod_lt_of_pos (n - i) h0
    exact round _ (by omega) (by omega)
  have every : ∀ x, P x = P (pt m 0 (i • s), false) := by
    rintro ⟨x, β⟩
    obtain ⟨g, hg, t, rfl⟩ := exists_pt x
    rcases Nat.eq_zero_or_pos g with rfl | k
    · cases β
      exacts [low t, (col t).trans (low _)]
    · have : P (pt m g t, true) = P (pt m 0 (i • s), false) :=
        (climb g hg k t).trans ((col t).trans (low _))
      cases β
      exacts [(whole g k hg t).symm.trans this, this]
  exact fun x y => (every x).trans (every y).symm

/-- **An even number of layers** with three cycles: if there are more than two, the other gaps are
filled two at a time. -/
theorem isHamiltonDecomposableInto_of_good [Finite T] [DecidableEq T] {G : SimpleGraph T}
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) {x h : ℕ} (hx : 2 ≤ x) (even : Even x)
    (s0 : s ≠ 0) (inj : ∀ m n : ℤ, m • s = n • s ↔ (h : ℤ) ∣ m - n)
    (sur : ∀ t : T, ∃ n : ℤ, t = n • s) (good : Good C s h) (more : x = 2 ∨ HasPaths C) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) x ⊔ steep (Equiv.addRight s) x) 4 := by
  obtain ⟨n, rfl⟩ : ∃ n, x = 1 + 2 * n + 1 := by
    obtain ⟨k, rfl⟩ := even
    exact ⟨k - 1, by omega⟩
  obtain ⟨e, σ, S, h1, he⟩ : ∃ e σ, State C (1 + 2 * n) ∅ e σ ∧ One (up (1 + 2 * n) s) σ ∧
      ∀ r g, e r g ≠ none ↔ g < 1 + 2 * n := by
    obtain ⟨e, σ, S, h1, he⟩ := exists_state_of_good (m := 1 + 2 * n) inj sur good (by omega)
    rcases more with k | H
    · obtain rfl : n = 0 := by omega
      exact ⟨e, σ, S, h1, he⟩
    · exact H.fill S h1 he n le_rfl
  exact S.isHamiltonDecomposableInto_many hC hd (by omega) (Or.inl s0) (fun r g hg => (he r g).2 hg)
    (fun r => by by_contra k; exact lt_irrefl _ ((he r _).1 k)) h1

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
  have := isHamiltonDecomposableInto_of_good h1 (fun r r' h => h2 h) hx even s0 inj sur good
    (hN'.imp_right fun k => hasPaths_three deg (by rwa [← Nat.card_eq_fintype_card]))
  rwa [h3] at this

end LayerStages
