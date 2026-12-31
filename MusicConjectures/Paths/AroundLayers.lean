module

public import MusicConjectures.Paths.OneEvenStep
public import MusicConjectures.Paths.Zigzag

/-!
# Exchanges in every gap between layers, from the last layer to the first too

A step `s` goes from each layer to the next one, and from the last layer back to the first. Layers
`0` to `m` have `m + 1` gaps between them, if the one from the last layer to the first is counted.
`Layers.lean` makes exchanges in the `m` others; `WrapLayers.lean` and `OneEvenStep.lean` make one
or two in the last gap. Here they are made in any gap.

* `isHamiltonDecomposableInto_of_perm`: exchanges along any permutation of the places. Each edge of
  a set, and its image by the permutation, are given away for the two steps of the permutation
  between their ends.
* `State.isHamiltonDecomposableInto_around`: the same for layers, if each cycle, once its exchanges
  are made, is in one piece over all the layers.
* `Beside.connected`: that is so for a cycle that makes a *zigzag* in the last gap and in the one
  before: it exchanges the first edge of a path in one, the second in the other, and so on. This
  needs a step `s` that takes the path to another path of the same cycle (`Beside`). If the zigzag
  has an even number of edges, the cycle must pass the second one and its image by `s` in the same
  direction if the number of layers is odd, and in opposite directions if it is even.
* `connected_around_wrap`: that is so too for a cycle with one exchange in each gap, the last one
  included, if the number of layers is odd and the cycle passes the edge of the last gap and its
  image by `s` in the same direction.

The proof does not rest on any preprint.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers TourDirection

universe u

/-! ### Exchanges along a permutation -/

section perm

variable {V : Type*} (u : Equiv.Perm V) (X : SimpleGraph V)

/-- The edges given away: those of `X`, and their images by the step `u`. -/
def gaveAt : SimpleGraph V := X ⊔ X.comap u.symm

/-- The edges taken: the steps `u` from the ends of the edges of `X`. -/
def tookAt : SimpleGraph V where
  Adj v w := v ≠ w ∧ ((w = u v ∧ ∃ x, X.Adj v x) ∨ (v = u w ∧ ∃ x, X.Adj w x))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {u X}

theorem encard_gaveAt (u1 : ∀ v, u v ≠ v) (u2 : ∀ v, u (u v) ≠ v)
    (uni : ∀ {v x y}, X.Adj v x → X.Adj v y → x = y)
    (turn : ∀ {v w}, X.Adj v w → ¬ X.Adj (u v) (u w)) (v : V) :
    ((gaveAt u X).neighborSet v).encard = ((tookAt u X).neighborSet v).encard := by
  obtain ⟨v, rfl⟩ := u.surjective v
  have h1 : (gaveAt u X).neighborSet (u v) = {w | X.Adj (u v) w} ∪ u '' {w | X.Adj v w} := by
    ext w
    simp only [mem_neighborSet, gaveAt, sup_adj, comap_adj, Equiv.symm_apply_apply,
      Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
    refine or_congr_right ⟨fun h => ⟨_, h, by simp⟩, ?_⟩
    rintro ⟨x, h, rfl⟩
    simpa using h
  have h2 : (tookAt u X).neighborSet (u v) =
      {w | w = u (u v) ∧ ∃ x, X.Adj (u v) x} ∪ {w | w = v ∧ ∃ x, X.Adj v x} := by
    ext w
    simp only [mem_neighborSet, tookAt, Set.mem_union, Set.mem_ofPred_eq, u.injective.eq_iff]
    constructor
    · rintro ⟨-, h | ⟨rfl, h⟩⟩
      exacts [Or.inl h, Or.inr ⟨rfl, h⟩]
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      exacts [⟨(u1 _).symm, Or.inl ⟨rfl, h⟩⟩, ⟨u1 _, Or.inr ⟨rfl, h⟩⟩]
  have one : ∀ a b : V, {w | X.Adj a w}.encard = {w | w = b ∧ ∃ x, X.Adj a x}.encard := by
    intro a b
    by_cases h : ∃ x, X.Adj a x
    · obtain ⟨x, hx⟩ := h
      rw [show {w | X.Adj a w} = {x} from Set.ext fun w =>
          ⟨fun h => uni h hx, by rintro rfl; exact hx⟩,
        show {w | w = b ∧ ∃ x, X.Adj a x} = {b} from Set.ext fun w =>
          ⟨fun h => h.1, by rintro rfl; exact ⟨rfl, x, hx⟩⟩]
      simp
    · rw [show {w | X.Adj a w} = ∅ from Set.eq_empty_of_forall_notMem fun w hw => h ⟨w, hw⟩,
        show {w | w = b ∧ ∃ x, X.Adj a x} = ∅ from
          Set.eq_empty_of_forall_notMem fun w hw => h hw.2]
  rw [h1, h2, Set.encard_union_eq, Set.encard_union_eq, u.injective.encard_image, one (u v),
    one v v]
  · refine Set.disjoint_left.2 ?_
    rintro w ⟨rfl, -⟩ ⟨h, -⟩
    exact u2 v h
  · refine Set.disjoint_left.2 ?_
    rintro _ h ⟨w, h', rfl⟩
    exact turn h' h

/-- **Exchanges along a permutation.** The graph `S` holds the steps `u`, and the cycle `r` gives
the edges `X r` and their images by `u`, for the steps at their ends. No two of these edges have a
common end. If all graphs are connected afterwards, they are Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_perm [Finite V] {κ : ℕ} {G S : SimpleGraph V}
    {A X : Fin κ → SimpleGraph V} (hu : ∀ v w, S.Adj v w ↔ w = u v ∨ v = u w)
    (u2 : ∀ v, u (u v) ≠ v)
    (hS : ∀ v, (S.neighborSet v).encard = 2) (hA : ∀ r v, ((A r).neighborSet v).encard = 2)
    (dA : ∀ r r', r ≠ r' → Disjoint (A r) (A r')) (dS : ∀ r, Disjoint (A r) S)
    (le : ∀ r v w, (X r).Adj v w → (A r).Adj v w ∧ (A r).Adj (u v) (u w))
    (uni : ∀ {r r' v x y}, (X r).Adj v x → (X r').Adj v y → r = r' ∧ x = y)
    (turn : ∀ r v w, (X r).Adj v w → ¬ (X r).Adj (u v) (u w))
    (U : ∀ v w, G.Adj v w ↔ (∃ r, (A r).Adj v w) ∨ S.Adj v w)
    (cA : ∀ r, (A r \ gaveAt u (X r) ⊔ tookAt u (X r)).Connected)
    (cS : ((S \ ⨆ r, tookAt u (X r)) ⊔ ⨆ r, gaveAt u (X r)).Connected) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G (κ + 1) := by
  have u1 : ∀ v, u v ≠ v := fun v h => S.loopless.irrefl v ((hu v v).2 (Or.inl h.symm))
  refine isHamiltonDecomposableInto_of_exchange hS hA dA dS (fun r => ?_) (fun r => ?_)
    (fun r r' ne => ?_) (fun r v => encard_gaveAt u1 u2 (fun h h' => (uni h h').2)
      (fun h => turn r _ _ h) v) U cA cS
  · rintro v w (h | h)
    · exact (le r v w h).1
    · simpa using (le r _ _ h).2
  · rintro v w ⟨-, h | h⟩
    exacts [(hu v w).2 (Or.inl h.1), (hu v w).2 (Or.inr h.1)]
  · rw [disjoint_left]
    rintro v w ⟨-, ⟨rfl, x, h⟩ | ⟨rfl, x, h⟩⟩ ⟨-, ⟨h1, y, h'⟩ | ⟨h1, y, h'⟩⟩
    · exact ne (uni h h').1
    · exact u2 _ h1.symm
    · exact u2 _ h1.symm
    · exact ne (uni h h').1

end perm

/-! ### The exchanges of the layers -/

section around

variable {T : Type u} {m : ℕ} [AddCommGroup T] {s : T} {ι : Type*} {κ : ℕ}
  {C : Fin κ → SimpleGraph T} {π : ι → Fin κ} {e : ι → ℕ → Option (T × T)}
  {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool}

omit [AddCommGroup T] in
/-- The edges that the cycle `r` exchanges, on the lower side of their gap. -/
def rungsAt (m : ℕ) (π : ι → Fin κ) (e : ι → ℕ → Option (T × T)) (r : Fin κ) :
    SimpleGraph (Fin (m + 1) × T) where
  Adj v w := v ≠ w ∧ ∃ i g p q, π i = r ∧ g ≤ m ∧ e i g = some (p, q) ∧
    s(v, w) = s(pt m g p, pt m g q)
  symm := ⟨fun _ _ ⟨h, i, g, p, q, h1, h2, h3, h4⟩ =>
    ⟨h.symm, i, g, p, q, h1, h2, h3, Sym2.eq_swap.trans h4⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem up_ne (hm : 1 ≤ m) (a : Fin (m + 1) × T) : up m s a ≠ a := by
  obtain ⟨g, hg, t, rfl⟩ := exists_pt a
  rcases Nat.lt_or_ge g m with h | h
  · rw [up_pt h]
    exact fun k => by have := ((pt_inj (by omega) hg).1 k).1; omega
  · obtain rfl : g = m := by omega
    rw [up_last]
    exact fun k => by have := ((pt_inj (by omega) hg).1 k).1; omega

theorem up_up_ne (hm : 1 ≤ m) (hs : s ≠ 0 ∨ 2 ≤ m) (a : Fin (m + 1) × T) :
    up m s (up m s a) ≠ a := by
  obtain ⟨g, hg, t, rfl⟩ := exists_pt a
  rcases Nat.lt_or_ge g m with h | h
  · rw [up_pt h]
    rcases Nat.lt_or_ge (g + 1) m with h' | h'
    · rw [up_pt h']
      exact fun k => by have := ((pt_inj (by omega) hg).1 k).1; omega
    · obtain rfl : g + 1 = m := by omega
      rw [up_last]
      refine fun k => hs.elim (fun hs => hs (by simpa using ((pt_inj (by omega) hg).1 k).2)) ?_
      have := ((pt_inj (by omega) hg).1 k).1
      omega
  · obtain rfl : g = m := by omega
    rw [up_last, up_pt (by omega)]
    refine fun k => hs.elim (fun hs => hs (by simpa using ((pt_inj (by omega) hg).1 k).2)) ?_
    have := ((pt_inj (by omega) hg).1 k).1
    omega

theorem steep_iff (hm : 1 ≤ m) (v w : Fin (m + 1) × T) :
    (steep (Equiv.addRight s) (m + 1)).Adj v w ↔ w = up m s v ∨ v = up m s w := by
  have key : ∀ v w : Fin (m + 1) × T, Up (Equiv.addRight s) v w ↔ w = up m s v := by
    rintro ⟨⟨i, hi⟩, t⟩ ⟨⟨j, hj⟩, t'⟩
    rw [← pt_eq hi, ← pt_eq hj]
    rcases Nat.lt_or_ge i m with h | h
    · rw [up_pt h, pt_inj (by omega) (by omega), pt_eq hi, pt_eq hj]
      simp only [Up, Equiv.coe_addRight]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
        exacts [⟨h1.symm, h2.symm⟩, absurd h1 (by omega)]
      · rintro ⟨h1, h2⟩
        exact Or.inl ⟨h1.symm, h2.symm⟩
    · obtain rfl : i = m := by omega
      rw [up_last, pt_inj (by omega) (by omega), pt_eq hi, pt_eq hj]
      simp only [Up, Equiv.coe_addRight]
      constructor
      · rintro (⟨h1, -⟩ | ⟨-, h1, h2⟩)
        exacts [by omega, ⟨h1, h2⟩]
      · rintro ⟨h1, h2⟩
        exact Or.inr ⟨by simp, h1, h2⟩
  rw [steep, fromRel_adj, key, key]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro rfl
  exact up_ne hm v (h.elim Eq.symm Eq.symm)

/-- **All exchanges made, the last gap included, one steep tour**: `κ + 1` Hamilton cycles, if each
of the `κ` first is in one piece. The step `s` takes an edge exchanged in the last gap to an edge of
the same cycle, which is not exchanged in the first gap. -/
theorem State.isHamiltonDecomposableInto_around [Finite T] {G : SimpleGraph T}
    (S : State (fun i => C (π i)) m ∅ e σ)
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) (hm : 1 ≤ m) (hs : s ≠ 0 ∨ 2 ≤ m)
    (turn : ∀ i i' g p q p' q', π i = π i' → e i g = some (p, q) →
      e i' (g + 1) = some (p', q') → s(p, q) ≠ s(p', q'))
    (wadj : ∀ i p q, e i m = some (p, q) → (C (π i)).Adj (p + s) (q + s))
    (wturn : ∀ i i' p q p' q', π i = π i' → e i m = some (p, q) →
      e i' 0 = some (p', q') → s(p + s, q + s) ≠ s(p', q')) (h1 : One (up m s) σ)
    (conn : ∀ r, (flat (C r) (m + 1) \ gaveAt (up m s) (rungsAt m π e r) ⊔
      tookAt (up m s) (rungsAt m π e r)).Connected) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) (κ + 1) := by
  have deg : ∀ r v, ((C r).neighborSet v).encard = 2 := fun r =>
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      (hC r)).2.2.1.2
  have hx : 2 ≤ m + 1 := by omega
  have flat_pt : ∀ {D : SimpleGraph T} {g t t'}, g ≤ m → D.Adj t t' →
      (flat D (m + 1)).Adj (pt m g t) (pt m g t') := fun hg h => ⟨rfl, h⟩
  -- an edge that is exchanged, from one of its ends
  have ex : ∀ {r v w}, (rungsAt m π e r).Adj v w → ∃ i g p q, π i = r ∧ g ≤ m ∧ v = pt m g p ∧
      w = pt m g q ∧ (e i g = some (p, q) ∨ e i g = some (q, p)) := by
    rintro r v w ⟨-, i, g, p, q, h1, h2, h3, h4⟩
    rcases Sym2.eq_iff.1 h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨i, g, p, q, h1, h2, rfl, rfl, Or.inl h3⟩, ⟨i, g, q, p, h1, h2, rfl, rfl, Or.inr h3⟩]
  have pair : ∀ {i g p q}, (e i g = some (p, q) ∨ e i g = some (q, p)) →
      ∃ p' q', e i g = some (p', q') ∧ s(p', q') = s(p, q) := by
    rintro i g p q (h | h)
    exacts [⟨_, _, h, rfl⟩, ⟨_, _, h, Sym2.eq_swap⟩]
  have mk : ∀ {i g p q}, g ≤ m → e i g = some (p, q) →
      (rungsAt m π e (π i)).Adj (pt m g p) (pt m g q) := fun {i g p q} hg h =>
    ⟨fun k => (S.adj h).ne ((pt_inj hg hg).1 k).2, i, g, p, q, rfl, hg, h, rfl⟩
  have add : ∀ {a b a' b' : T}, s(a, b) = s(a', b') → s(a + s, b + s) = s(a' + s, b' + s) :=
    fun h => by rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap]
  refine isHamiltonDecomposableInto_of_perm (u := up m s) (A := fun r => flat (C r) (m + 1))
    (X := rungsAt m π e) (steep_iff hm) (up_up_ne hm hs)
    (encard_steep (τ := Equiv.addRight s) (hs.imp (fun hs t => by simpa using hs) (by omega)) hx)
    (fun r v => (encard_flat v).trans (deg r v.2)) (fun r r' h => ?_)
    (fun r => disjoint_flat_steep hx) (fun r v w h0 => ?_) (fun {r r' v x y} h0 h0' => ?_)
    (fun r v w h0 h0' => ?_) (fun v w => ?_) conn ?_
  · rw [disjoint_left]
    exact fun v w h1 h2 => disjoint_left.1 (hd r r' h) _ _ h1.2 h2.2
  · obtain ⟨i, g, p, q, rfl, hg, rfl, rfl, h⟩ := ex h0
    have a : (C (π i)).Adj p q := h.elim (fun h => S.adj h) fun h => (S.adj h).symm
    refine ⟨flat_pt hg a, ?_⟩
    rcases Nat.lt_or_ge g m with h' | h'
    · rw [up_pt h', up_pt h']
      exact flat_pt h' a
    · obtain rfl : g = m := by omega
      rw [up_last, up_last]
      exact flat_pt (Nat.zero_le _) (h.elim (wadj i p q) fun h => (wadj i q p h).symm)
  · obtain ⟨i, g, p, q, rfl, hg, rfl, rfl, h⟩ := ex h0
    obtain ⟨i', g', p', q', rfl, hg', h3, rfl, h'⟩ := ex h0'
    obtain ⟨rfl, rfl⟩ := (pt_inj hg hg').1 h3
    by_cases ne : i = i'
    · subst ne
      refine ⟨rfl, ?_⟩
      have pq := h.elim (fun h => (S.adj h).ne) fun h => (S.adj h).ne.symm
      rcases h with h | h <;> rcases h' with h' | h' <;> rw [h] at h' <;>
        simp only [Option.some.injEq, Prod.mk.injEq] at h'
      · rw [h'.2]
      · exact absurd h'.2.symm pq
      · exact absurd h'.1.symm pq
      · rw [h'.1]
    · rcases h with h | h <;> rcases h' with h' | h' <;> have := S.apart ne h h' <;> tauto
  · obtain ⟨i, g, p, q, hi, hg, rfl, rfl, h⟩ := ex h0
    obtain ⟨i', g', p', q', hi', hg', h1, h2, h'⟩ := ex h0'
    obtain ⟨a, b, k, ab⟩ := pair h
    obtain ⟨a', b', k', ab'⟩ := pair h'
    rcases Nat.lt_or_ge g m with h3 | h3
    · rw [up_pt h3] at h1 h2
      obtain ⟨rfl, rfl⟩ := (pt_inj h3 hg').1 h1
      obtain ⟨-, rfl⟩ := (pt_inj h3 hg').1 h2
      exact turn i i' g a b a' b' (hi.trans hi'.symm) k k' (ab.trans ab'.symm)
    · obtain rfl : g = m := by omega
      rw [up_last] at h1 h2
      obtain ⟨rfl, rfl⟩ := (pt_inj (Nat.zero_le _) hg').1 h1
      obtain ⟨-, rfl⟩ := (pt_inj (Nat.zero_le _) hg').1 h2
      exact wturn i i' a b a' b' (hi.trans hi'.symm) k k' ((add ab).trans ab'.symm)
  · simp only [flat, sup_adj, iSup_adj, exists_and_left]
  · set K := (steep (Equiv.addRight s) (m + 1) \ ⨆ r, tookAt (up m s) (rungsAt m π e r)) ⊔
      ⨆ r, gaveAt (up m s) (rungsAt m π e r)
    have low : ∀ {i g p q}, g ≤ m → e i g = some (p, q) →
        K.connectedComponentMk (pt m g p) = K.connectedComponentMk (pt m g q) := by
      intro i g p q hg h
      refine ConnectedComponent.sound (Adj.reachable (Or.inr ?_))
      rw [iSup_adj]
      exact ⟨π i, Or.inl (mk hg h)⟩
    have high : ∀ {i g p q}, g ≤ m → e i g = some (p, q) →
        K.connectedComponentMk (up m s (pt m g p)) =
          K.connectedComponentMk (up m s (pt m g q)) := by
      intro i g p q hg h
      refine ConnectedComponent.sound (Adj.reachable (Or.inr ?_))
      rw [iSup_adj]
      exact ⟨π i, Or.inr (by simpa using mk hg h)⟩
    have vert : ∀ g ≤ m, ∀ t, (∀ i p q, e i g = some (p, q) → t ≠ p ∧ t ≠ q) →
        K.connectedComponentMk (pt m g t) = K.connectedComponentMk (up m s (pt m g t)) := by
      intro g hg t ht
      refine ConnectedComponent.sound (Adj.reachable (Or.inl ⟨(steep_iff hm _ _).2
        (Or.inl rfl), ?_⟩))
      rw [iSup_adj]
      rintro ⟨r, -, ⟨-, x, h⟩ | ⟨h, -⟩⟩
      · obtain ⟨i, g', p, q, -, hg', h1, -, h⟩ := ex h
        obtain ⟨rfl, rfl⟩ := (pt_inj hg hg').1 h1
        rcases h with h | h <;> have := ht _ _ _ h <;> tauto
      · exact up_up_ne hm hs _ h.symm
    refine connected_of_const fun i hi t => S.const h1
      (fun g t => K.connectedComponentMk (pt m g t)) (fun g hg t ht => ?_)
      (fun i g hg p q h => ⟨low hg.le h, ?_⟩) (fun t ht => ?_)
      (fun i p q h => ⟨low le_rfl h, ?_⟩) hi t
    · rw [vert g hg.le t ht, up_pt hg]
    · simpa only [up_pt hg] using high hg.le h
    · rw [vert m le_rfl t ht, up_last]
    · simpa only [up_last] using high le_rfl h

/-- A cycle that exchanges nothing in the last gap is in one piece, if it is so without it. -/
theorem connected_around_of {r : Fin κ} (no : ∀ i, π i = r → e i m = none)
    (ne : ∀ i g p q, π i = r → e i g = some (p, q) → p ≠ q)
    (h : (flat (C r) (m + 1) \ gave m π e r ⊔ took m π e r).Connected) :
    (flat (C r) (m + 1) \ gaveAt (up m s) (rungsAt m π e r) ⊔
      tookAt (up m s) (rungsAt m π e r)).Connected := by
  have off : ∀ {i g p q}, π i = r → g ≤ m → e i g = some (p, q) → g < m := fun hi hg h =>
    lt_of_le_of_ne hg fun k => by rw [k, no _ hi] at h; cases h
  -- an edge given at the layer `j`
  have give : ∀ {i g j p q t t'}, π i = r → g < m → j = g ∨ j = g + 1 → t ≠ t' →
      e i g = some (p, q) → s(t, t') = s(p, q) →
        (gave m π e r).Adj (pt m j t) (pt m j t') := by
    intro i g j p q t t' hi hg hj ne h eq
    rw [pt_eq (by omega), pt_eq (by omega)]
    refine ⟨ne, rfl, i, g, hi, hg, hj, ?_⟩
    rcases Sym2.eq_iff.1 eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl h, Or.inr h]
  have low : ∀ {v w}, (rungsAt m π e r).Adj v w → ∃ i g p q t t', π i = r ∧ g < m ∧
      v = pt m g t ∧ w = pt m g t' ∧ t ≠ t' ∧ e i g = some (p, q) ∧ s(t, t') = s(p, q) := by
    rintro v w ⟨ne, i, g, p, q, hi, hg, h3, h4⟩
    have hg := off hi hg h3
    rcases Sym2.eq_iff.1 h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨i, g, p, q, p, q, hi, hg, rfl, rfl, fun k => ne (by rw [k]), h3, rfl⟩,
      ⟨i, g, p, q, q, p, hi, hg, rfl, rfl, fun k => ne (by rw [k]), h3, Sym2.eq_swap⟩]
  refine h.mono fun v w h => ?_
  rcases h with ⟨h1, h2⟩ | h
  · refine Or.inl ⟨h1, fun h => h2 ?_⟩
    rcases h with h | h
    · obtain ⟨i, g, p, q, t, t', hi, hg, rfl, rfl, ne, h3, h4⟩ := low h
      exact give hi hg (Or.inl rfl) ne h3 h4
    · obtain ⟨i, g, p, q, t, t', hi, hg, hv, hw, ne, h3, h4⟩ := low h
      rw [Equiv.symm_apply_eq, up_pt hg] at hv hw
      rw [hv, hw]
      exact give hi hg (Or.inr rfl) ne h3 h4
  · have key : ∀ {i g x t}, π i = r → g < m → e i g = some (t, x) ∨ e i g = some (x, t) →
        ∃ y, (rungsAt m π e r).Adj (pt m g t) y := by
      intro i g x t hi hg h
      refine ⟨pt m g x, fun k => ?_, i, g, ?_⟩
      · have k := ((pt_inj hg.le hg.le).1 k).2
        subst k
        have : e i g = some (t, t) := h.elim id id
        exact absurd rfl (ne _ _ _ _ hi this)
      · rcases h with h | h
        exacts [⟨_, _, hi, hg.le, h, rfl⟩, ⟨_, _, hi, hg.le, h, Sym2.eq_swap⟩]
    obtain ⟨⟨a, ha⟩, t⟩ := v
    obtain ⟨⟨b, hb⟩, t'⟩ := w
    obtain ⟨h1, i, g, x, hi, hg, h2, h3⟩ := h
    simp only at h1 h2 h3
    subst h1
    rw [← pt_eq ha, ← pt_eq hb]
    refine Or.inr ⟨fun k => ?_, ?_⟩
    · have := ((pt_inj (by omega) (by omega)).1 k).1
      omega
    · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Or.inl ⟨(up_pt hg _ _).symm, key hi hg h3⟩,
        Or.inr ⟨(up_pt hg _ _).symm, key hi hg h3⟩]

/-- **One edge in each gap, the last one included**: the cycle stays in one piece if it passes the
edge `u v` of the last gap and its image by `s` in the same direction, and the layers are an odd
number. -/
theorem connected_around_wrap {r : Fin κ} {f : ℕ → T} {N : ℕ} (R : IsRun (C r) f N) (hm : 1 ≤ m)
    (even : m % 2 = 0) (one : ∀ g < m, ∃ p q, (C r).Adj p q ∧ (∃ j, π j = r ∧ e j g = some (p, q)) ∧
      ∀ j p' q', π j = r → e j g = some (p', q') → p' = p ∧ q' = q) {u v : T}
    (w : ∃ j, π j = r ∧ e j m = some (u, v))
    (w' : ∀ j p q, π j = r → e j m = some (p, q) → p = u ∧ q = v) (d1 : Dir f N u v)
    (d2 : Dir f N (u + s) (v + s)) :
    (flat (C r) (m + 1) \ gaveAt (up m s) (rungsAt m π e r) ⊔
      tookAt (up m s) (rungsAt m π e r)).Connected := by
  have uv := R.adj_of_dir d1
  have ex : ∀ g, ∃ p q, (C r).Adj p q ∧ (g < m → (∃ j, π j = r ∧ e j g = some (p, q)) ∧
      ∀ j p' q', π j = r → e j g = some (p', q') → p' = p ∧ q' = q) := fun g => by
    by_cases h : g < m
    · obtain ⟨p, q, h1, h2⟩ := one g h
      exact ⟨p, q, h1, fun _ => h2⟩
    · exact ⟨u, v, uv, fun k => absurd k h⟩
  choose p q adj h using ex
  -- an edge of the cycle that is exchanged, at its layer
  have rung : ∀ {a b}, (rungsAt m π e r).Adj a b →
      (∃ g < m, s(a, b) = s(pt m g (p g), pt m g (q g))) ∨ s(a, b) = s(pt m m u, pt m m v) := by
    rintro a b ⟨-, i, g, p', q', hi, hg, h1, h2⟩
    rcases Nat.lt_or_ge g m with h3 | h3
    · obtain ⟨rfl, rfl⟩ := (h g h3).2 i p' q' hi h1
      exact Or.inl ⟨g, h3, h2⟩
    · obtain rfl : g = m := by omega
      obtain ⟨rfl, rfl⟩ := w' i p' q' hi h1
      exact Or.inr h2
  have mk : ∀ {g}, g < m → (rungsAt m π e r).Adj (pt m g (p g)) (pt m g (q g)) := fun {g} hg => by
    obtain ⟨j, h1, h2⟩ := (h g hg).1
    exact ⟨fun k => (adj g).ne ((pt_inj hg.le hg.le).1 k).2, j, g, _, _, h1, hg.le, h2, rfl⟩
  have mk' : (rungsAt m π e r).Adj (pt m m u) (pt m m v) := by
    obtain ⟨j, h1, h2⟩ := w
    exact ⟨fun k => uv.ne ((pt_inj le_rfl le_rfl).1 k).2, j, m, _, _, h1, le_rfl, h2, rfl⟩
  have giv : ∀ {g i a b}, g < m → i = g ∨ i = g + 1 → s(a, b) = s(pt m i (p g), pt m i (q g)) →
      (given p q (fun g => (adj g).ne) (m + 1)).Adj a b := by
    intro g i a b hg hi k
    have : (given p q (fun g => (adj g).ne) (m + 1)).Adj (pt m i (p g)) (pt m i (q g)) := by
      rw [pt_eq (by omega), pt_eq (by omega)]
      exact ⟨rfl, g, by omega, hi, Or.inl ⟨rfl, rfl⟩⟩
    rwa [← mem_edgeSet, k, mem_edgeSet]
  refine (connected_joined_wrap (n := fun g => (adj g).ne) R adj hm d1
    (Or.inl ⟨even, d2⟩)).mono fun a b k => ?_
  have low : ∀ {t t' : T} {g}, g ≤ m → pt m m t = pt m g t' → g = m := fun hg k =>
    ((pt_inj le_rfl hg).1 k).1.symm
  have took' : ∀ {a x}, (rungsAt m π e r).Adj a x →
      (tookAt (up m s) (rungsAt m π e r)).Adj a (up m s a) := fun h =>
    ⟨(up_ne hm _).symm, Or.inl ⟨rfl, _, h⟩⟩
  rcases k with ⟨⟨h1, h2⟩ | h1, h3⟩ | h1
  · refine Or.inl ⟨h1, fun k => ?_⟩
    have ab : a ≠ b := (flat (C r) (m + 1)).ne_of_adj h1
    rcases k with k | k
    · rcases rung k with ⟨g, hg, k⟩ | k
      · exact h2 (giv hg (Or.inl rfl) k)
      · exact h3 (sq_adj.2 ⟨Or.inl k, ab⟩)
    · have back : ∀ {x y}, s((up m s).symm a, (up m s).symm b) = s(x, y) →
          s(a, b) = s(up m s x, up m s y) := fun h => by
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp
        · simp
      rcases rung k with ⟨g, hg, k⟩ | k
      · have k := back k
        rw [up_pt hg, up_pt hg] at k
        exact h2 (giv hg (Or.inr rfl) k)
      · have k := back k
        rw [up_last, up_last] at k
        exact h3 (sq_adj.2 ⟨Or.inr k, ab⟩)
  · refine Or.inr ?_
    obtain ⟨⟨a, ha⟩, t⟩ := a
    obtain ⟨⟨b, hb⟩, t'⟩ := b
    obtain ⟨h2, g, hg, h4, h5⟩ := h1
    have hg : g < m := by omega
    simp only at h2 h4 h5
    subst h2
    have side : ∃ x, (rungsAt m π e r).Adj (pt m g t) x := by
      rcases h5 with rfl | rfl
      exacts [⟨_, mk hg⟩, ⟨_, (mk hg).symm⟩]
    obtain ⟨x, hx⟩ := side
    have := took' hx
    rw [up_pt hg] at this
    rw [← pt_eq ha, ← pt_eq hb]
    rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [this, this.symm]
  · refine Or.inr ?_
    have k1 := took' mk'
    have k2 := took' mk'.symm
    rw [up_last] at k1 k2
    rcases (sq_adj.1 h1).1 with k | k <;> rw [← mem_edgeSet, k, mem_edgeSet]
    exacts [k1, k2]

end around

/-! ### A zigzag through the last gap -/

section ladder

/-- **Two rungs more.** The connected graph `G` goes through `u₀ u₁ u₂` and `p₀ p₁ p₂`, joined at
`u₀ p₀` only. The graph `K` has `u₀` and `u₁` joined to `q₀` and `q₁`, and `u₁`, `u₂` to `p₁`, `p₂`,
instead of the edges between them. -/
theorem connected_two_more {V : Type*} {G K : SimpleGraph V} (hG : G.Connected)
    {u₀ u₁ u₂ p₀ p₁ p₂ q₀ q₁ : V}
    (old : ∀ v w, G.Adj v w → K.Adj v w ∨ s(v, w) = s(u₀, u₁) ∨ s(v, w) = s(u₁, u₂) ∨
      s(v, w) = s(q₀, q₁) ∨ s(v, w) = s(p₁, p₂))
    (nu₀ : ∀ w, G.Adj u₀ w → w = u₁ ∨ w = p₀) (nu₁ : ∀ w, G.Adj u₁ w → w = u₀ ∨ w = u₂)
    (np₀ : ∀ w, G.Adj p₀ w → w = p₁ ∨ w = u₀) (np₁ : ∀ w, G.Adj p₁ w → w = p₀ ∨ w = p₂)
    (up₀ : K.Adj u₀ p₀) (uq₀ : K.Adj u₀ q₀) (uq₁ : K.Adj u₁ q₁) (up₁ : K.Adj u₁ p₁)
    (up₂ : K.Adj u₂ p₂) (pp : K.Adj p₀ p₁)
    (hq₀ : q₀ ≠ u₀ ∧ q₀ ≠ u₁ ∧ q₀ ≠ p₀ ∧ q₀ ≠ p₁) (hu₂ : u₂ ≠ u₀ ∧ u₂ ≠ u₁ ∧ u₂ ≠ p₀ ∧ u₂ ≠ p₁)
    (hp₂ : p₂ ≠ u₀ ∧ p₂ ≠ u₁ ∧ p₂ ≠ p₀ ∧ p₂ ≠ p₁) : K.Connected := by
  classical
  let c := K.connectedComponentMk
  have con : ∀ {v w}, K.Adj v w → c v = c w := fun h => ConnectedComponent.sound h.reachable
  let S : Set V := {v | v = u₀ ∨ v = u₁ ∨ v = p₀ ∨ v = p₁}
  let c' : V → K.ConnectedComponent := fun v => if v ∈ S then c p₂ else c v
  have inS : ∀ {v}, v ∈ S → c' v = c p₂ := fun h => ite_eq_left h
  have out : ∀ {v}, v ∉ S → c' v = c v := fun h => ite_eq_right h
  have cross : ∀ {v w}, G.Adj v w → v ∈ S → w ∉ S → c' v = c' w := by
    intro v w h hv hw
    rw [inS hv, out hw]
    have : w = u₂ ∨ w = p₂ := by
      simp only [S, Set.mem_ofPred_eq] at hw
      rcases hv with rfl | rfl | rfl | rfl
      · have := nu₀ w h; tauto
      · have := nu₁ w h; tauto
      · have := np₀ w h; tauto
      · have := np₁ w h; tauto
    rcases this with rfl | rfl
    exacts [(con up₂).symm, rfl]
  have qq : c q₀ = c q₁ := (con uq₀).symm.trans ((con up₀).trans ((con pp).trans
    ((con up₁).symm.trans (con uq₁))))
  have step : ∀ {v w}, G.Adj v w → c' v = c' w := by
    intro v w h
    by_cases hv : v ∈ S <;> by_cases hw : w ∈ S
    · rw [inS hv, inS hw]
    · exact cross h hv hw
    · exact (cross h.symm hw hv).symm
    · rw [out hv, out hw]
      simp only [S, Set.mem_ofPred_eq] at hv hw
      rcases old v w h with h | h | h | h | h
      · exact con h
      · rcases Sym2.eq_iff.1 h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> tauto
      · rcases Sym2.eq_iff.1 h with ⟨rfl, -⟩ | ⟨-, rfl⟩ <;> tauto
      · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [qq, qq.symm]
      · rcases Sym2.eq_iff.1 h with ⟨rfl, -⟩ | ⟨-, rfl⟩ <;> tauto
  have same : ∀ v w, c' v = c' w := fun v w => by
    obtain ⟨W⟩ := hG.preconnected v w
    clear old nu₀ nu₁ np₀ np₁
    induction W with
    | nil => rfl
    | cons h _ ih => exact (step h).trans ih
  have all : ∀ v, c' v = c p₂ := fun v =>
    (same v p₂).trans (out (by simp only [S, Set.mem_ofPred_eq]; tauto))
  have q0 : c q₀ = c p₂ := by
    rw [← all q₀, out (by simp only [S, Set.mem_ofPred_eq]; tauto)]
  have hu₀ : c u₀ = c p₂ := (con uq₀).trans q0
  have hp₀ : c p₀ = c p₂ := (con up₀).symm.trans hu₀
  have hp₁ : c p₁ = c p₂ := (con pp).symm.trans hp₀
  have fin : ∀ v, c v = c p₂ := fun v => by
    by_cases hv : v ∈ S
    · rcases hv with rfl | rfl | rfl | rfl
      exacts [hu₀, (con up₁).trans hp₁, hp₀, hp₁]
    · rw [← out hv, all]
  exact (connected_iff _).2 ⟨fun v w => ConnectedComponent.exact ((fin v).trans (fin w).symm),
    ⟨p₂⟩⟩

variable {T : Type u} [AddCommGroup T] {k : ℕ}

/-- The other end of a rung, from the place `t` of the last layer: below it if `i` is even, on the
first layer if `i` is odd. -/
def rail (k : ℕ) (s : T) (i : ℕ) (t : T) : Fin (k + 2) × T :=
  if i % 2 = 0 then pt (k + 1) k t else pt (k + 1) 0 (t + s)

/-- **A zigzag of `z` rungs in the two gaps next to the last layer**, along the path `f`, and one
exchange in each other gap `g < k`, at the edge `p g, q g`: what is left of the copies of the
cycle `D`. -/
def ladder (D : SimpleGraph T) (k : ℕ) (s : T) (p q f : ℕ → T) (z : ℕ) :
    SimpleGraph (Fin (k + 2) × T) where
  Adj v w := (flat D (k + 2)).Adj v w ∧
      (∀ g < k, ∀ j, j = g ∨ j = g + 1 →
        s(v, w) ≠ s(pt (k + 1) j (p g), pt (k + 1) j (q g))) ∧
      (∀ j < z, s(v, w) ≠ s(pt (k + 1) (k + 1) (f j), pt (k + 1) (k + 1) (f (j + 1))) ∧
        s(v, w) ≠ s(rail k s j (f j), rail k s j (f (j + 1)))) ∨
    v ≠ w ∧ ((∃ g < k, ∃ t, (t = p g ∨ t = q g) ∧
        s(v, w) = s(pt (k + 1) g t, pt (k + 1) (g + 1) t)) ∨
      ∃ j < z, ∃ i, (i = j ∨ i = j + 1) ∧
        s(v, w) = s(pt (k + 1) (k + 1) (f i), rail k s j (f i)))
  symm := ⟨fun v w h => by
    rw [Sym2.eq_swap (a := w) (b := v)]
    exact h.imp (fun h => ⟨h.1.symm, h.2⟩) fun h => ⟨h.1.symm, h.2⟩⟩
  loopless := ⟨fun _ h => h.elim (fun h => (flat D (k + 2)).loopless.irrefl _ h.1)
    fun h => h.1 rfl⟩

variable {D : SimpleGraph T} {s : T} {p q f : ℕ → T} {Z : ℕ}

theorem rail_ne (i : ℕ) (t t' : T) : rail k s i t ≠ pt (k + 1) (k + 1) t' := by
  unfold rail
  split_ifs <;> exact fun h => by
    have := ((pt_inj (by omega) (by omega)).1 h).1
    omega

omit [AddCommGroup T] in
/-- The two neighbours of a place on a cycle. -/
theorem eq_or_of_two (deg : ∀ v, (D.neighborSet v).encard = 2) {a b c w : T} (h1 : D.Adj b a)
    (h2 : D.Adj b c) (ac : a ≠ c) (h : D.Adj b w) : w = a ∨ w = c := by
  obtain ⟨x, y, -, hxy⟩ := Set.encard_eq_two.1 (deg b)
  have key : ∀ {w}, D.Adj b w → w = x ∨ w = y := fun h => by
    have : _ ∈ D.neighborSet b := h
    rw [hxy] at this
    simpa using this
  have := key h1
  have := key h2
  have := key h
  grind

/-- The path `f` of `Z` steps on the cycle `D`, on which the zigzag goes: the step `s` takes it to
another path of the cycle, and the other exchanges are not next to its inner places. -/
structure Beside (D : SimpleGraph T) (k : ℕ) (s : T) (p q f : ℕ → T) (Z : ℕ) : Prop where
  deg : ∀ v, (D.neighborSet v).encard = 2
  path : ∀ i < Z, D.Adj (f i) (f (i + 1))
  shift : ∀ i < Z, D.Adj (f i + s) (f (i + 1) + s)
  inj : ∀ i j, i ≤ Z → j ≤ Z → f i = f j → i = j
  apart : ∀ i j, i ≤ Z → j ≤ Z → f i ≠ f j + s
  far : ∀ g < k, ∀ t, (t = p g ∨ t = q g) → ∀ i j, 0 < i → i < Z →
    pt (k + 1) g t ≠ rail k s j (f i) ∧ pt (k + 1) (g + 1) t ≠ rail k s j (f i)

namespace Beside

variable (B : Beside D k s p q f Z)
include B

theorem rail_eq {i j a b : ℕ} (hi : i ≤ Z) (hj : j ≤ Z) (h : rail k s a (f i) = rail k s b (f j)) :
    i = j ∧ a % 2 = b % 2 := by
  unfold rail at h
  split_ifs at h with h1 h2 h2 <;> have h := ((pt_inj (by omega) (by omega)).1 h).2
  · exact ⟨B.inj i j hi hj h, h1.trans h2.symm⟩
  · exact absurd h (B.apart i j hi hj)
  · exact absurd h.symm (B.apart j i hj hi)
  · exact ⟨B.inj i j hi hj (add_right_cancel h), by omega⟩

theorem last_eq {i j : ℕ} (hi : i ≤ Z) (hj : j ≤ Z)
    (h : pt (k + 1) (k + 1) (f i) = pt (k + 1) (k + 1) (f j)) : i = j :=
  B.inj i j hi hj ((pt_inj le_rfl le_rfl).1 h).2

theorem rail_adj (a : ℕ) {i : ℕ} (hi : i < Z) :
    (flat D (k + 2)).Adj (rail k s a (f i)) (rail k s a (f (i + 1))) := by
  unfold rail
  split_ifs
  exacts [⟨rfl, B.path i hi⟩, ⟨rfl, B.shift i hi⟩]

theorem rail_next (a : ℕ) {i : ℕ} (h0 : i + 1 < Z) {w : Fin (k + 2) × T}
    (h : (flat D (k + 2)).Adj (rail k s a (f (i + 1))) w) :
    w = rail k s a (f i) ∨ w = rail k s a (f (i + 2)) := by
  obtain ⟨g, hg, t, rfl⟩ := exists_pt (m := k + 1) w
  have ne : f i ≠ f (i + 2) := fun h => by have := B.inj _ _ (by omega) (by omega) h; omega
  unfold rail at h ⊢
  split_ifs at h ⊢ with h1
  · obtain ⟨h2, h3⟩ := h
    have h2 : g = k := ((pt_inj (m := k + 1) (t := t) (t' := t) hg (by omega)).1
      (Prod.ext h2.symm rfl)).1
    subst h2
    rcases eq_or_of_two B.deg (B.path i (by omega)).symm (B.path (i + 1) h0) ne h3 with h4 | h4
    exacts [Or.inl (congrArg _ h4), Or.inr (congrArg _ h4)]
  · obtain ⟨h2, h3⟩ := h
    have h2 : g = 0 := ((pt_inj (m := k + 1) (t := t) (t' := t) hg (by omega)).1
      (Prod.ext h2.symm rfl)).1
    subst h2
    rcases eq_or_of_two B.deg (B.shift i (by omega)).symm (B.shift (i + 1) h0)
      (fun h => ne (add_right_cancel h)) h3 with h4 | h4
    exacts [Or.inl (congrArg _ h4), Or.inr (congrArg _ h4)]

theorem last_next {i : ℕ} (h0 : i + 1 < Z) {w : Fin (k + 2) × T}
    (h : (flat D (k + 2)).Adj (pt (k + 1) (k + 1) (f (i + 1))) w) :
    w = pt (k + 1) (k + 1) (f i) ∨ w = pt (k + 1) (k + 1) (f (i + 2)) := by
  obtain ⟨g, hg, t, rfl⟩ := exists_pt (m := k + 1) w
  have ne : f i ≠ f (i + 2) := fun h => by have := B.inj _ _ (by omega) (by omega) h; omega
  obtain ⟨h2, h3⟩ := h
  have h2 : g = k + 1 := ((pt_inj (m := k + 1) (t := t) (t' := t) hg le_rfl).1
    (Prod.ext h2.symm rfl)).1
  subst h2
  rcases eq_or_of_two B.deg (B.path i (by omega)).symm (B.path (i + 1) h0) ne h3 with h4 | h4
  exacts [Or.inl (congrArg _ h4), Or.inr (congrArg _ h4)]

/-- A step up of the zigzag at the inner place `i` of the last layer. -/
theorem link_last {z i : ℕ} (hz : z ≤ Z) (hi : i ≤ Z) {w : Fin (k + 2) × T}
    (h0 : (∃ g < k, ∃ t, (t = p g ∨ t = q g) ∧
        s(pt (k + 1) (k + 1) (f i), w) = s(pt (k + 1) g t, pt (k + 1) (g + 1) t)) ∨
      ∃ j < z, ∃ l, (l = j ∨ l = j + 1) ∧
        s(pt (k + 1) (k + 1) (f i), w) = s(pt (k + 1) (k + 1) (f l), rail k s j (f l))) :
    ∃ j < z, (i = j ∨ i = j + 1) ∧ w = rail k s j (f i) := by
  rcases h0 with ⟨g, hg, t, -, h⟩ | ⟨j, hj, l, hl, h⟩
  · rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩ <;>
      have := ((pt_inj (by omega) (by omega)).1 h).1 <;> omega
  · rcases Sym2.eq_iff.1 h with ⟨h1, rfl⟩ | ⟨h1, -⟩
    · obtain rfl := B.last_eq hi (by omega) h1
      exact ⟨j, hj, hl, rfl⟩
    · exact absurd h1.symm (rail_ne _ _ _)

theorem link_rail {z i a : ℕ} (hz : z ≤ Z) (hi : i < Z) (i0 : 0 < i) {w : Fin (k + 2) × T}
    (h0 : (∃ g < k, ∃ t, (t = p g ∨ t = q g) ∧
        s(rail k s a (f i), w) = s(pt (k + 1) g t, pt (k + 1) (g + 1) t)) ∨
      ∃ j < z, ∃ l, (l = j ∨ l = j + 1) ∧
        s(rail k s a (f i), w) = s(pt (k + 1) (k + 1) (f l), rail k s j (f l))) :
    ∃ j < z, (i = j ∨ i = j + 1) ∧ a % 2 = j % 2 ∧ w = pt (k + 1) (k + 1) (f i) := by
  rcases h0 with ⟨g, hg, t, ht, h⟩ | ⟨j, hj, l, hl, h⟩
  · have := B.far g hg t ht i a i0 hi
    rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
    exacts [absurd h.symm this.1, absurd h.symm this.2]
  · rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, rfl⟩
    · exact absurd h1 (rail_ne _ _ _)
    · obtain ⟨rfl, h2⟩ := B.rail_eq hi.le (by omega) h1
      exact ⟨j, hj, hl, h2, rfl⟩

/-- **Two rungs more** leave the zigzag in one piece. -/
theorem connected_succ {z : ℕ} (hz : z + 3 ≤ Z) (h : (ladder D k s p q f (z + 1)).Connected) :
    (ladder D k s p q f (z + 3)).Connected := by
  have r2 : ∀ t, rail k s (z + 2) t = rail k s z t := fun t => by
    simp only [rail, Nat.add_mod_right]
  -- a step up of the zigzag
  have link : ∀ {j i}, j < z + 3 → (i = j ∨ i = j + 1) →
      (ladder D k s p q f (z + 3)).Adj (pt (k + 1) (k + 1) (f i)) (rail k s j (f i)) :=
    fun {j i} hj hi => Or.inr ⟨(rail_ne _ _ _).symm, Or.inr ⟨j, hj, i, hi, rfl⟩⟩
  refine connected_two_more h (u₀ := pt (k + 1) (k + 1) (f (z + 1)))
    (u₁ := pt (k + 1) (k + 1) (f (z + 2))) (u₂ := pt (k + 1) (k + 1) (f (z + 3)))
    (p₀ := rail k s z (f (z + 1))) (p₁ := rail k s z (f (z + 2))) (p₂ := rail k s z (f (z + 3)))
    (q₀ := rail k s (z + 1) (f (z + 1))) (q₁ := rail k s (z + 1) (f (z + 2)))
    (fun v w h => ?_) (fun w h => ?_) (fun w h => ?_) (fun w h => ?_) (fun w h => ?_)
    (link (by omega) (Or.inr rfl)) (link (by omega) (Or.inl rfl)) (link (by omega) (Or.inr rfl))
    (r2 _ ▸ link (by omega) (Or.inl rfl)) (r2 _ ▸ link (by omega) (Or.inr rfl)) ?_ ?_ ?_ ?_
  · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · by_cases k1 : ∃ j < z + 3, s(v, w) = s(pt (k + 1) (k + 1) (f j),
          pt (k + 1) (k + 1) (f (j + 1))) ∨ s(v, w) = s(rail k s j (f j), rail k s j (f (j + 1)))
      · obtain ⟨j, hj, k2⟩ := k1
        have hj' : z + 1 ≤ j := by
          by_contra k3
          have := h3 j (by omega)
          tauto
        obtain rfl | rfl : j = z + 1 ∨ j = z + 2 := by omega
        · tauto
        · rw [r2, r2] at k2
          tauto
      · push Not at k1
        exact Or.inl (Or.inl ⟨h1, h2, k1⟩)
    · refine Or.inl (Or.inr ⟨h1, h2.imp_right ?_⟩)
      rintro ⟨j, hj, h⟩
      exact ⟨j, by omega, h⟩
  · rcases h with ⟨h1, -, h3⟩ | ⟨-, h2⟩
    · rcases B.last_next (by omega) h1 with rfl | rfl
      · exact absurd Sym2.eq_swap (h3 z (by omega)).1
      · exact Or.inl rfl
    · obtain ⟨j, hj, hi, rfl⟩ := B.link_last (by omega) (by omega) h2
      obtain rfl : j = z := by omega
      exact Or.inr rfl
  · rcases h with ⟨h1, -, h3⟩ | ⟨-, h2⟩
    · exact B.last_next (by omega) h1
    · obtain ⟨j, hj, hi, rfl⟩ := B.link_last (by omega) (by omega) h2
      omega
  · rcases h with ⟨h1, -, h3⟩ | ⟨-, h2⟩
    · rcases B.rail_next z (by omega) h1 with rfl | rfl
      · exact absurd Sym2.eq_swap (h3 z (by omega)).2
      · exact Or.inl rfl
    · obtain ⟨j, hj, hi, -, rfl⟩ := B.link_rail (by omega) (by omega) (by omega) h2
      exact Or.inr rfl
  · rcases h with ⟨h1, -, h3⟩ | ⟨-, h2⟩
    · exact B.rail_next z (by omega) h1
    · obtain ⟨j, hj, hi, -, rfl⟩ := B.link_rail (by omega) (by omega) (by omega) h2
      omega
  · refine Or.inl ⟨B.rail_adj z (by omega), fun g hg j hj h => ?_, fun j hj => ⟨fun h => ?_,
      fun h => ?_⟩⟩
    · have a := B.far g hg (p g) (Or.inl rfl) (z + 1) z (by omega) (by omega)
      have b := B.far g hg (q g) (Or.inr rfl) (z + 1) z (by omega) (by omega)
      rcases hj with rfl | rfl <;> rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
      exacts [a.1 h.symm, b.1 h.symm, a.2 h.symm, b.2 h.symm]
    · rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact rail_ne _ _ _ h
    · rcases Sym2.eq_iff.1 h with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        have h := B.rail_eq (by omega) (by omega) h <;>
        have h' := B.rail_eq (by omega) (by omega) h' <;> omega
  · refine ⟨rail_ne _ _ _, rail_ne _ _ _, fun h => ?_, fun h => ?_⟩ <;>
      have := B.rail_eq (by omega) (by omega) h <;> omega
  · refine ⟨fun h => ?_, fun h => ?_, (rail_ne _ _ _).symm, (rail_ne _ _ _).symm⟩ <;>
      have := B.last_eq (by omega) (by omega) h <;> omega
  · refine ⟨rail_ne _ _ _, rail_ne _ _ _, fun h => ?_, fun h => ?_⟩ <;>
      have := B.rail_eq (by omega) (by omega) h <;> omega

/-- One rung: one exchange in each gap but the last. -/
theorem joined_le (adj : ∀ g < k, D.Adj (p g) (q g)) (hZ : 1 ≤ Z) :
    ∃ (p' q' : ℕ → T) (a' : ∀ g, D.Adj (p' g) (q' g)),
      flat D (k + 2) \ given p' q' (fun g => (a' g).ne) (k + 2) ⊔ taken p' q' (k + 2) ≤
        ladder D k s p q f 1 := by
  let p' : ℕ → T := fun g => if g < k then p g else f 0
  let q' : ℕ → T := fun g => if g < k then q g else f 1
  have a' : ∀ g, D.Adj (p' g) (q' g) := fun g => by
    by_cases h : g < k
    · simpa [p', q', h] using adj g h
    · simpa [p', q', h] using B.path 0 hZ
  have lay : ∀ {j : ℕ} {t : T} {v : Fin (k + 2) × T}, j ≤ k + 1 → v = pt (k + 1) j t →
      v.1.val = j ∧ v.2 = t := by
    rintro j t _ hj rfl
    rw [pt_eq (by omega)]
    exact ⟨rfl, rfl⟩
  have cut : ∀ {v w g j}, g ≤ k → j = g ∨ j = g + 1 →
      s(v, w) = s(pt (k + 1) j (p' g), pt (k + 1) j (q' g)) →
        (given p' q' (fun g => (a' g).ne) (k + 2)).Adj v w := by
    intro v w g j hg hj h
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      obtain ⟨h3, h4⟩ := lay (by omega) h1 <;> obtain ⟨h5, h6⟩ := lay (by omega) h2
    exacts [⟨Fin.ext (h3.trans h5.symm), g, by omega, by omega, Or.inl ⟨h4, h6⟩⟩,
      ⟨Fin.ext (h3.trans h5.symm), g, by omega, by omega, Or.inr ⟨h4, h6⟩⟩]
  refine ⟨p', q', a', fun v w h => ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, g, hg, h2, h3⟩
  · refine Or.inl ⟨h1, fun g hg j hj h => h2 (cut hg.le hj ?_), fun j hj => ?_⟩
    · simpa [p', q', hg] using h
    · obtain rfl : j = 0 := by omega
      refine ⟨fun h => h2 (cut le_rfl (Or.inr rfl) ?_), fun h => h2 (cut le_rfl (Or.inl rfl) ?_)⟩
      · simpa [p', q'] using h
      · simpa [p', q', rail] using h
  · obtain ⟨⟨a, ha⟩, t⟩ := v
    obtain ⟨⟨b, hb⟩, t'⟩ := w
    simp only at h1 h2 h3
    subst h1
    rw [← pt_eq ha, ← pt_eq hb]
    have ne : pt (k + 1) a t ≠ pt (k + 1) b t := fun h => by
      have := ((pt_inj (by omega) (by omega)).1 h).1
      omega
    have eq : s(pt (k + 1) a t, pt (k + 1) b t) = s(pt (k + 1) g t, pt (k + 1) (g + 1) t) := by
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap]
    refine Or.inr ⟨ne, ?_⟩
    rw [eq]
    rcases Nat.lt_or_ge g k with h | h
    · exact Or.inl ⟨g, h, t, by simpa [p', q', h] using h3, rfl⟩
    · obtain rfl : g = k := by omega
      refine Or.inr ⟨0, by omega, ?_⟩
      simp only [p', q', lt_irrefl, ite_false] at h3
      rcases h3 with rfl | rfl
      exacts [⟨0, Or.inl rfl, by simp only [rail, Nat.zero_mod, ite_true]; exact Sym2.eq_swap⟩,
        ⟨1, Or.inr rfl, by simp only [rail, Nat.zero_mod, ite_true]; exact Sym2.eq_swap⟩]

/-- Two rungs: one exchange in each gap. The two edges of the last gap are passed the same way round
if the layers are an odd number, and in opposite ways if it is even. -/
theorem connected_two (adj : ∀ g < k, D.Adj (p g) (q g)) (hZ : 2 ≤ Z) {φ : ℕ → T} {N : ℕ}
    (R : IsRun D φ N) (d1 : Dir φ N (f 1) (f 2))
    (d2 : (k + 1) % 2 = 0 ∧ Dir φ N (f 1 + s) (f 2 + s) ∨
      (k + 1) % 2 = 1 ∧ Dir φ N (f 2 + s) (f 1 + s)) : (ladder D k s p q f 2).Connected := by
  obtain ⟨p', q', a', le⟩ := B.joined_le adj (by omega)
  refine (connected_joined_wrap (m := k + 1) (n := fun g => (a' g).ne) R a' (by omega) d1 d2).mono
    fun v w h => ?_
  have r1 : ∀ t, rail k s 1 t = pt (k + 1) 0 (t + s) := fun t => by simp [rail]
  rcases h with ⟨h1, h2⟩ | h
  · rw [sq_adj, not_and'] at h2
    rcases le h1 with ⟨h3, h4, h5⟩ | ⟨h3, h4⟩
    · refine Or.inl ⟨h3, h4, fun j hj => ?_⟩
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · exact h5 0 one_pos
      · have := h2 h3.ne
        rw [r1, r1]
        tauto
    · refine Or.inr ⟨h3, h4.imp_right ?_⟩
      rintro ⟨j, hj, h⟩
      exact ⟨j, by omega, h⟩
  · obtain ⟨h1, h2⟩ := sq_adj.1 h
    refine Or.inr ⟨h2, Or.inr ⟨1, by omega, ?_⟩⟩
    rcases h1 with h1 | h1
    exacts [⟨1, Or.inl rfl, by rw [r1, h1]⟩, ⟨2, Or.inr rfl, by rw [r1, h1]⟩]

/-- **The zigzag is in one piece.** -/
theorem connected {G : SimpleGraph T} (hC : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G D)
    (adj : ∀ g < k, D.Adj (p g) (q g)) {z : ℕ} (z1 : 1 ≤ z) (hz : z ≤ Z)
    (par : z % 2 = 1 ∨ ∃ φ N, IsRun D φ N ∧ Dir φ N (f 1) (f 2) ∧
      ((k + 1) % 2 = 0 ∧ Dir φ N (f 1 + s) (f 2 + s) ∨
        (k + 1) % 2 = 1 ∧ Dir φ N (f 2 + s) (f 1 + s))) :
    (ladder D k s p q f z).Connected := by
  induction z using Nat.strong_induction_on with
  | _ z ih =>
    rcases Nat.lt_or_ge z 3 with h | h
    · obtain rfl | rfl : z = 1 ∨ z = 2 := by omega
      · obtain ⟨p', q', a', le⟩ := B.joined_le adj hz
        exact (connected_joined hC (by omega) a').mono le
      · obtain ⟨φ, N, R, d1, d2⟩ := par.resolve_left (by simp)
        exact B.connected_two adj hz R d1 d2
    · obtain ⟨z, rfl⟩ : ∃ y, z = y + 3 := ⟨z - 3, by omega⟩
      exact B.connected_succ hz (ih (z + 1) (by omega) (by omega) (by omega)
        (par.imp_left (by omega)))

end Beside

variable {ι : Type*} {κ : ℕ} {π : ι → Fin κ} {e : ι → ℕ → Option (T × T)} {r : Fin κ}

/-- What is left of the cycle `r` is the zigzag, if it exchanges the edges of the path `f` in the
two last gaps in turn, and one edge in each other gap. -/
theorem ladder_le {z : ℕ}
    (one : ∀ g < k, (∃ i, π i = r ∧ e i g = some (p g, q g)) ∧
      ∀ i p' q', π i = r → e i g = some (p', q') → p' = p g ∧ q' = q g)
    (zig : ∀ j < z, ∃ i, π i = r ∧ e i (k + j % 2) = some (f j, f (j + 1)))
    (only : ∀ i g p' q', π i = r → k ≤ g → e i g = some (p', q') →
      ∃ j < z, g = k + j % 2 ∧ p' = f j ∧ q' = f (j + 1))
    (ne : ∀ i g p' q', e i g = some (p', q') → p' ≠ q') :
    ladder D k s p q f z ≤ flat D (k + 2) \ gaveAt (up (k + 1) s) (rungsAt (k + 1) π e r) ⊔
      tookAt (up (k + 1) s) (rungsAt (k + 1) π e r) := by
  have r0 : ∀ {j}, j % 2 = 0 → ∀ t, rail k s j t = pt (k + 1) k t := fun h t => by
    simp [rail, h]
  have r1 : ∀ {j}, j % 2 = 1 → ∀ t, rail k s j t = pt (k + 1) 0 (t + s) := fun h t => by
    simp [rail, h]
  have sup : ∀ {i g a b}, π i = r → g ≤ k + 1 → e i g = some (a, b) → ∀ t, t = a ∨ t = b →
      ∃ x, (rungsAt (k + 1) π e r).Adj (pt (k + 1) g t) x := by
    rintro i g a b hi hg h t (rfl | rfl)
    · exact ⟨pt (k + 1) g b, fun h' => ne _ _ _ _ h ((pt_inj hg hg).1 h').2, i, g, _, _, hi, hg,
        h, rfl⟩
    · exact ⟨pt (k + 1) g a, fun h' => ne _ _ _ _ h ((pt_inj hg hg).1 h').2.symm, i, g, _, _, hi,
        hg, h, Sym2.eq_swap⟩
  have took : ∀ {v w a}, (∃ x, (rungsAt (k + 1) π e r).Adj a x) →
      s(v, w) = s(a, up (k + 1) s a) → (tookAt (up (k + 1) s) (rungsAt (k + 1) π e r)).Adj v w := by
    intro v w a h h'
    have := (up_ne (m := k + 1) (s := s) (by omega) a)
    rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨this.symm, Or.inl ⟨rfl, h⟩⟩, ⟨this, Or.inr ⟨rfl, h⟩⟩]
  intro v w h
  rcases h with ⟨h1, h2, h3⟩ | ⟨-, h⟩
  · refine Or.inl ⟨h1, ?_⟩
    rintro (⟨-, i, g, a, b, hi, hg, h4, h5⟩ | ⟨-, i, g, a, b, hi, hg, h4, h5⟩)
    · rcases Nat.lt_or_ge g k with h6 | h6
      · obtain ⟨rfl, rfl⟩ := (one g h6).2 i a b hi h4
        exact h2 g h6 g (Or.inl rfl) h5
      · obtain ⟨j, hj, rfl, rfl, rfl⟩ := only i g a b hi h6 h4
        rcases Nat.mod_two_eq_zero_or_one j with h7 | h7
        · rw [h7] at h5
          exact (h3 j hj).2 (by rw [r0 h7, r0 h7]; exact h5)
        · rw [h7] at h5
          exact (h3 j hj).1 h5
    · have h5 : s(v, w) = s(up (k + 1) s (pt (k + 1) g a), up (k + 1) s (pt (k + 1) g b)) := by
        simpa using congrArg (Sym2.map (up (k + 1) s)) h5
      rcases Nat.lt_or_ge g k with h6 | h6
      · obtain ⟨rfl, rfl⟩ := (one g h6).2 i a b hi h4
        rw [up_pt (by omega), up_pt (by omega)] at h5
        exact h2 g h6 (g + 1) (Or.inr rfl) h5
      · obtain ⟨j, hj, rfl, rfl, rfl⟩ := only i g a b hi h6 h4
        rcases Nat.mod_two_eq_zero_or_one j with h7 | h7
        · rw [h7, up_pt (by omega), up_pt (by omega)] at h5
          exact (h3 j hj).1 h5
        · rw [h7, up_last, up_last] at h5
          exact (h3 j hj).2 (by rw [r1 h7, r1 h7]; exact h5)
  · refine Or.inr ?_
    rcases h with ⟨g, hg, t, ht, h⟩ | ⟨j, hj, i, hi, h⟩
    · obtain ⟨i, hi, h1⟩ := (one g hg).1
      exact took (sup hi (by omega) h1 t ht) (by rw [up_pt (by omega)]; exact h)
    · obtain ⟨l, hl, h1⟩ := zig j hj
      have h1 := sup hl (by omega) h1 (f i) (by rcases hi with rfl | rfl <;> simp)
      rcases Nat.mod_two_eq_zero_or_one j with h7 | h7
      · rw [r0 h7] at h
        rw [h7] at h1
        exact took h1 (by rw [up_pt (by omega), h]; exact Sym2.eq_swap)
      · rw [r1 h7] at h
        rw [h7] at h1
        exact took h1 (by rw [up_last]; exact h)

end ladder

end LayerStages
