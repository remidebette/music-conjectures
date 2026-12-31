module

public import MusicConjectures.Paths.AnyLayers
public import MusicConjectures.Paths.ColumnTours

/-!
# Six neighbours, one exchange more

`AnyLayers.lean` makes one exchange in each gap between two layers. When the steep steps alone make
an even number of tours, a homomorphism to `ZMod 2` can stand in the way: with one exchange in each
gap the number of steep tours then keeps its parity. Here the number of layers is odd, and one
exchange more is made in the last gap, from the last layer back to the first
(`State.isHamiltonDecomposableInto_wrap`).

That exchange cuts the first tour, already joined in one, in two places at once. It stays in one
piece when the two edges, one on the last layer and one on the first, are passed the same way round
(`wrap_const`). `ColumnTours.exists_hasPair` finds two such edges.

* `isHamiltonDecomposableInto_of_layers_wrap`: `a`, `b`, `c` generate a finite commutative group,
  `b` and `c` reach a subgroup of 17 elements or more with an odd number `x ≥ 3` of classes, and
  `a` alone makes an even number of tours, `x + 1` at most.
* `isHamiltonDecomposableInto_clock_wrap`: the case of a note clock.
* `isHamiltonDecomposableInto_clock_all`: with `AnyLayers.lean`, any number of tours up to `x`.

These are cases of Alspach's conjecture (B. Alspach, Research problem 59, Discrete Math. 50 (1984),
p. 115). Joining layers by exchanges is the construction of M. Dean, *On Hamilton cycle
decomposition of 6-regular circulant graphs*, Graphs Combin. 22 (2006) 331–340, Lemmas 3.1 and 3.2
pp. 336–340; the exchange in the last gap is our own. The preprint of Q. Peng and P. Wu, *Hamilton
decompositions of six-regular abelian Cayley graphs* (December 2026), Theorem 1, claims every case
with six neighbours. It is not refereed and we know of no confirmation. Nothing here uses it.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers TourDirection

universe u

/-! ### An exchange on a square -/

section square

variable {V : Type*} {a b c d : V}

/-- The two edges `a b` and `c d`. -/
def sq (a b c d : V) : SimpleGraph V := fromEdgeSet {s(a, b), s(c, d)}

theorem sq_adj {v w : V} :
    (sq a b c d).Adj v w ↔ (s(v, w) = s(a, b) ∨ s(v, w) = s(c, d)) ∧ v ≠ w := by
  simp [sq]

theorem encard_sq (h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) (v : V) [Decidable
    (v = a ∨ v = b ∨ v = c ∨ v = d)] : ((sq a b c d).neighborSet v).encard =
      if v = a ∨ v = b ∨ v = c ∨ v = d then 1 else 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have one : ∀ w, (∀ y, (sq a b c d).Adj v y ↔ y = w) →
      ((sq a b c d).neighborSet v).encard = 1 := fun w hw => by
    rw [show (sq a b c d).neighborSet v = {w} from Set.ext fun y => hw y, Set.encard_singleton]
  split_ifs with h
  · rcases h with rfl | rfl | rfl | rfl
    · exact one b fun y => by rw [sq_adj, Sym2.eq_iff, Sym2.eq_iff]; grind
    · exact one a fun y => by rw [sq_adj, Sym2.eq_iff, Sym2.eq_iff]; grind
    · exact one d fun y => by rw [sq_adj, Sym2.eq_iff, Sym2.eq_iff]; grind
    · exact one c fun y => by rw [sq_adj, Sym2.eq_iff, Sym2.eq_iff]; grind
  · rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    intro y hy
    rw [mem_neighborSet, sq_adj, Sym2.eq_iff, Sym2.eq_iff] at hy
    grind

theorem sq_le {K : SimpleGraph V} (h1 : K.Adj a b) (h2 : K.Adj c d) : sq a b c d ≤ K := by
  intro v w h
  rw [sq_adj] at h
  rcases h.1 with h | h <;> rw [← mem_edgeSet, h] <;> assumption

/-- Three graphs of degree two that share out the edges of a graph, and an exchange of the edges
`a b`, `c d` of the first with the edges `a c`, `b d` of the third: three such graphs again. -/
theorem square_exchange [Finite V] {G K₁ K₂ K₃ : SimpleGraph V}
    (e₁ : ∀ v, (K₁.neighborSet v).encard = 2) (e₃ : ∀ v, (K₃.neighborSet v).encard = 2)
    (D12 : Disjoint K₁ K₂) (D13 : Disjoint K₁ K₃) (D23 : Disjoint K₂ K₃)
    (U : ∀ v w, (K₁.Adj v w ∨ K₂.Adj v w ∨ K₃.Adj v w) ↔ G.Adj v w) (hab : K₁.Adj a b)
    (hcd : K₁.Adj c d) (hac : K₃.Adj a c) (hbd : K₃.Adj b d) (had : a ≠ d) (hbc : b ≠ c) :
    let M₁ := K₁ \ sq a b c d ⊔ sq a c b d
    let M₃ := K₃ \ sq a c b d ⊔ sq a b c d
    (∀ v, (M₁.neighborSet v).encard = 2) ∧ (∀ v, (M₃.neighborSet v).encard = 2) ∧
      Disjoint M₁ K₂ ∧ Disjoint M₁ M₃ ∧ Disjoint K₂ M₃ ∧
      ∀ v w, (M₁.Adj v w ∨ K₂.Adj v w ∨ M₃.Adj v w) ↔ G.Adj v w := by
  classical
  have l1 := sq_le hab hcd
  have l3 := sq_le hac hbd
  have deg : ∀ v, ((sq a b c d).neighborSet v).encard = ((sq a c b d).neighborSet v).encard := by
    intro v
    rw [encard_sq ⟨hab.ne, hac.ne, had, hbc, hbd.ne, hcd.ne⟩,
      encard_sq ⟨hac.ne, hab.ne, had, hbc.symm, hcd.ne, hbd.ne⟩]
    exact if_congr (by tauto) rfl rfl
  have pt : ∀ v w, ((K₁ \ sq a b c d ⊔ sq a c b d).Adj v w ∨ (K₃ \ sq a c b d ⊔ sq a b c d).Adj v w)
      ↔ (K₁.Adj v w ∨ K₃.Adj v w) := fun v w => by
    have := congrArg (fun K : SimpleGraph V => K.Adj v w) (sup_exchange l1 l3)
    simpa only [sup_adj, eq_iff_iff] using this
  refine ⟨fun v => (encard_exchange D13 l1 l3 v (deg v)).trans (e₁ v),
    fun v => (encard_exchange D13.symm l3 l1 v (deg v).symm).trans (e₃ v), ?_,
    disjoint_exchange D13 l1 l3, ?_, fun v w => ?_⟩
  · rw [disjoint_left] at D12 D23 ⊢
    intro v w h h2
    rcases (pt v w).1 (Or.inl h) with h | h
    exacts [D12 v w h h2, D23 v w h2 h]
  · rw [disjoint_left] at D12 D23 ⊢
    intro v w h2 h
    rcases (pt v w).1 (Or.inr h) with h | h
    exacts [D12 v w h h2, D23 v w h2 h]
  · rw [← U v w]
    have := pt v w
    tauto

/-- If the three graphs after the exchange are connected, they are Hamilton cycles. -/
theorem isHamiltonDecomposableInto_square [Finite V] [Nonempty V] {G K₁ K₂ K₃ : SimpleGraph V}
    (e₁ : ∀ v, (K₁.neighborSet v).encard = 2) (e₂ : ∀ v, (K₂.neighborSet v).encard = 2)
    (e₃ : ∀ v, (K₃.neighborSet v).encard = 2) (D12 : Disjoint K₁ K₂) (D13 : Disjoint K₁ K₃)
    (D23 : Disjoint K₂ K₃)
    (U : ∀ v w, (K₁.Adj v w ∨ K₂.Adj v w ∨ K₃.Adj v w) ↔ G.Adj v w) (hab : K₁.Adj a b)
    (hcd : K₁.Adj c d) (hac : K₃.Adj a c) (hbd : K₃.Adj b d) (had : a ≠ d) (hbc : b ≠ c)
    (c₁ : (K₁ \ sq a b c d ⊔ sq a c b d).Connected) (c₂ : K₂.Connected)
    (c₃ : (K₃ \ sq a c b d ⊔ sq a b c d).Connected) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 :=
  let ⟨h₁, h₃, d₁₂, d₁₃, d₂₃, u⟩ := square_exchange e₁ e₃ D12 D13 D23 U hab hcd hac hbd had hbc
  isHamiltonDecomposableInto_three h₁ e₂ h₃ d₁₂ d₁₃ d₂₃ u c₁ c₂ c₃

end square

/-! ### The first colour stays in one piece -/

variable {T : Type u} {m : ℕ}

/-- The layers `0, …, m` each hold a copy of the closed run `f`. The copy on the layer `i` is cut at
the edges `P i, Q i` and `P (i + 1), Q (i + 1)`, and joined to the next at the ends of the latter.
All edges are passed from `P` to `Q`. One join from the last layer back to the first makes all one:
from `P` to `P` with `m` even, from `P` to `Q` with `m` odd. -/
theorem wrap_const {D : SimpleGraph T} {f : ℕ → T} {N : ℕ} (R : IsRun D f N) {P Q : ℕ → T}
    (dir : ∀ j ≤ m + 1, Dir f N (P j) (Q j)) {α : Type*} {F : ℕ → T → α}
    (hflat : ∀ i ≤ m, ∀ t t', D.Adj t t' → s(t, t') ≠ s(P i, Q i) →
      s(t, t') ≠ s(P (i + 1), Q (i + 1)) → F i t = F i t')
    (vP : ∀ i < m, F i (P (i + 1)) = F (i + 1) (P (i + 1)))
    (vQ : ∀ i < m, F i (Q (i + 1)) = F (i + 1) (Q (i + 1)))
    (hw : m % 2 = 0 ∧ F m (P (m + 1)) = F 0 (P 0) ∨ m % 2 = 1 ∧ F m (P (m + 1)) = F 0 (Q 0)) :
    ∀ i ≤ m, ∀ t, F i t = F 0 (P 0) := by
  have p1 : ∀ i ≤ m, F i (Q i) = F i (P (i + 1)) := fun i hi =>
    R.piece (dir i (by omega)) (dir (i + 1) (by omega)) (hflat i hi)
  have p2 : ∀ i ≤ m, F i (Q (i + 1)) = F i (P i) := fun i hi =>
    R.piece (dir (i + 1) (by omega)) (dir i (by omega)) fun t t' h h1 h2 => hflat i hi t t' h h2 h1
  have key : ∀ i ≤ m, (i % 2 = 0 → F i (Q i) = F 0 (Q 0) ∧ F i (P i) = F 0 (P 0)) ∧
      (i % 2 = 1 → F i (Q i) = F 0 (P 0) ∧ F i (P i) = F 0 (Q 0)) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      have a := p1 i (by omega)
      have b := p2 i (by omega)
      have c := vP i (by omega)
      have d := vQ i (by omega)
      constructor <;> intro h
      · obtain ⟨h3, h4⟩ := h2 (by omega)
        exact ⟨by rw [← d, b, h4], by rw [← c, ← a, h3]⟩
      · obtain ⟨h3, h4⟩ := h1 (by omega)
        exact ⟨by rw [← d, b, h4], by rw [← c, ← a, h3]⟩
  have e : F 0 (Q 0) = F 0 (P 0) := by
    rcases hw with ⟨hm, hw⟩ | ⟨hm, hw⟩
    · rw [← ((key m le_rfl).1 hm).1, p1 m le_rfl, hw]
    · rw [← ((key m le_rfl).2 hm).1, p1 m le_rfl, hw]
  intro i hi t
  have h1 : F i (Q i) = F 0 (P 0) ∧ F i (P i) = F 0 (P 0) := by
    obtain ⟨k1, k2⟩ := key i hi
    rw [e] at k1 k2
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    exacts [k1 h, k2 h]
  rcases R.on_piece (dir i (by omega)) (dir (i + 1) (by omega)) (hflat i hi) t with h | h
  · rw [h, h1.1]
  · rw [h, p2 i hi, h1.2]

/-! ### Three tours -/

variable [AddCommGroup T] {C : Bool → SimpleGraph T} {e : Bool → ℕ → Option (T × T)}
  {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} {s : T}

omit [AddCommGroup T] in
theorem pt_eq {i : ℕ} (hi : i < m + 1) (t : T) : pt m i t = (⟨i, hi⟩, t) := by
  simp [pt, Fin.ext_iff, Nat.mod_eq_of_lt hi]

theorem connected_of_const {K : SimpleGraph (Fin (m + 1) × T)}
    {M : K.ConnectedComponent} (h : ∀ i ≤ m, ∀ t, K.connectedComponentMk (pt m i t) = M) :
    K.Connected := by
  have h : ∀ v, K.connectedComponentMk v = M := fun v => by
    obtain ⟨g, hg, t, rfl⟩ := exists_pt v
    exact h g hg t
  exact (connected_iff _).2 ⟨fun v w => ConnectedComponent.exact ((h v).trans (h w).symm),
    ⟨(0, 0)⟩⟩

/-- **One colour, with an exchange in the last gap too**: the copies of a closed run, joined by one
exchange in each gap, stay in one piece when the edge `u v` of the last layer and the edge `x y` of
the first are exchanged with the steps from `u` to `x` and from `v` to `y`. The two edges are passed
the same way round and `m` is even, or in opposite ways and it is odd. -/
theorem connected_joined_wrap {D : SimpleGraph T} {f : ℕ → T} {N : ℕ} (R : IsRun D f N)
    {p q : ℕ → T} {n : ∀ g, p g ≠ q g} (adj : ∀ g, D.Adj (p g) (q g)) (m1 : 1 ≤ m) {u v x y : T}
    (d1 : Dir f N u v) (d2 : m % 2 = 0 ∧ Dir f N x y ∨ m % 2 = 1 ∧ Dir f N y x) :
    ((flat D (m + 1) \ given p q n (m + 1) ⊔ taken p q (m + 1)) \
      sq (pt m m u) (pt m m v) (pt m 0 x) (pt m 0 y) ⊔
        sq (pt m m u) (pt m 0 x) (pt m m v) (pt m 0 y)).Connected := by
  obtain ⟨u', v', d3, e3, d4⟩ : ∃ u' v', Dir f N u' v' ∧ s(u', v') = s(x, y) ∧
      (m % 2 = 0 ∧ x = u' ∨ m % 2 = 1 ∧ x = v') := by
    rcases d2 with ⟨h, d2⟩ | ⟨h, d2⟩
    exacts [⟨_, _, d2, rfl, Or.inl ⟨h, rfl⟩⟩, ⟨_, _, d2, Sym2.eq_swap, Or.inr ⟨h, rfl⟩⟩]
  have m0 : ∀ {t t' : T}, pt m m t ≠ pt m 0 t' := fun h => by
    have := ((pt_inj le_rfl (Nat.zero_le _)).1 h).1; omega
  have keep : ∀ {i : ℕ} (hi : i ≤ m) {t t' : T}, D.Adj t t' →
      (∀ g < m, i = g ∨ i = g + 1 → s(t, t') ≠ s(p g, q g)) →
      (flat D (m + 1) \ given p q n (m + 1) ⊔ taken p q (m + 1)).Adj (pt m i t) (pt m i t') := by
    intro i hi t t' h h'
    refine Or.inl ⟨⟨rfl, h⟩, ?_⟩
    rintro ⟨-, g, hg, h2, h3⟩
    rw [pt_eq (by omega)] at h2
    exact h' g (by omega) h2 (Sym2.eq_iff.2 h3)
  set K := (flat D (m + 1) \ given p q n (m + 1) ⊔ taken p q (m + 1)) \
    sq (pt m m u) (pt m m v) (pt m 0 x) (pt m 0 y) ⊔
      sq (pt m m u) (pt m 0 x) (pt m m v) (pt m 0 y)
  -- the edges, all written in the direction in which they are passed
  have hdir : ∀ g, ∃ P Q, Dir f N P Q ∧ s(P, Q) = s(p g, q g) := fun g => by
    rcases R.dir_or (adj g) with h | h
    exacts [⟨_, _, h, rfl⟩, ⟨_, _, h, Sym2.eq_swap⟩]
  choose P' Q' hD hE using hdir
  let P : ℕ → T := fun j => if j = 0 then u' else if j = m + 1 then u else P' (j - 1)
  let Q : ℕ → T := fun j => if j = 0 then v' else if j = m + 1 then v else Q' (j - 1)
  have P0 : P 0 = u' := by simp [P]
  have Q0 : Q 0 = v' := by simp [Q]
  have Pm : P (m + 1) = u := by simp [P]
  have Qm : Q (m + 1) = v := by simp [Q]
  have Pg : ∀ g < m, P (g + 1) = P' g := fun g hg => by simp [P, hg.ne]
  have Qg : ∀ g < m, Q (g + 1) = Q' g := fun g hg => by simp [Q, hg.ne]
  have vert : ∀ g < m, ∀ t, (t = p g ∨ t = q g) →
      K.connectedComponentMk (pt m g t) = K.connectedComponentMk (pt m (g + 1) t) := by
    intro g hg t ht
    refine ConnectedComponent.sound (Adj.reachable
      (Or.inl ⟨Or.inr ⟨rfl, g, by omega, ?_, ht⟩, ?_⟩))
    · rw [pt_eq (by omega), pt_eq (by omega)]; exact Or.inl ⟨rfl, rfl⟩
    · rw [sq_adj]
      rintro ⟨h | h, -⟩ <;> rcases Sym2.eq_iff.1 h with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
        have h2 := ((pt_inj (by omega) (by omega)).1 h2).1 <;>
        have h3 := ((pt_inj (by omega) (by omega)).1 h3).1 <;> omega
  have ends : ∀ g, (P' g = p g ∨ P' g = q g) ∧ (Q' g = p g ∨ Q' g = q g) :=
    fun g => by rcases Sym2.eq_iff.1 (hE g) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  refine connected_of_const (wrap_const (m := m) R (P := P) (Q := Q) (fun j hj => ?_)
    (F := fun i t => K.connectedComponentMk (pt m i t)) (fun i hi t t' h h2 h3 => ?_)
    (fun i hi => ?_) (fun i hi => ?_) ?_)
  · rcases Nat.eq_zero_or_pos j with rfl | h0
    · rwa [P0, Q0]
    · obtain ⟨g, rfl⟩ : ∃ g, j = g + 1 := ⟨j - 1, by omega⟩
      rcases Nat.lt_or_ge g m with h | h
      · rw [Pg g h, Qg g h]; exact hD g
      · obtain rfl : g = m := by omega
        rwa [Pm, Qm]
  · refine ConnectedComponent.sound (Adj.reachable (Or.inl ⟨keep hi h fun g hg h' => ?_, ?_⟩))
    · rcases h' with rfl | rfl
      · rwa [Pg _ hg, Qg _ hg, hE] at h3
      · rwa [Pg _ hg, Qg _ hg, hE] at h2
    · rw [sq_adj]
      have same : ∀ {j t₁ t₂}, j ≤ m → s(pt m i t, pt m i t') = s(pt m j t₁, pt m j t₂) →
          i = j ∧ s(t, t') = s(t₁, t₂) := fun {j t₁ t₂} hj h => by
        rcases Sym2.eq_iff.1 h with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;>
          obtain ⟨h6, rfl⟩ := (pt_inj hi hj).1 h4 <;> obtain ⟨-, rfl⟩ := (pt_inj hi hj).1 h5
        exacts [⟨h6, rfl⟩, ⟨h6, Sym2.eq_swap⟩]
      rintro ⟨h | h, -⟩
      · obtain ⟨rfl, k⟩ := same le_rfl h
        rw [Pm, Qm] at h3; exact h3 k
      · obtain ⟨rfl, k⟩ := same (Nat.zero_le _) h
        rw [P0, Q0, e3] at h2; exact h2 k
  · rw [Pg i hi]; exact vert i hi _ (ends i).1
  · rw [Qg i hi]; exact vert i hi _ (ends i).2
  · have h : K.connectedComponentMk (pt m m u) = K.connectedComponentMk (pt m 0 x) :=
      ConnectedComponent.sound (Adj.reachable (Or.inr (sq_adj.2 ⟨Or.inl rfl, m0⟩)))
    rw [Pm, P0, Q0]
    exact d4.imp (fun ⟨h1, h2⟩ => ⟨h1, h2 ▸ h⟩) fun ⟨h1, h2⟩ => ⟨h1, h2 ▸ h⟩

/-- **All exchanges made, one more in the last gap, one steep tour**: three Hamilton cycles, if the
two edges of the last exchange are passed the same way round and the number `m + 1` of layers is
odd, or if they are passed in opposite ways and it is even. -/
theorem State.isHamiltonDecomposableInto_wrap [Finite T] [DecidableEq T] {G : SimpleGraph T}
    {u v : T} {f : ℕ → T} {N : ℕ} (S : State C m {u + s, v + s} e σ)
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : Disjoint (C false) (C true)) (hm : Room m s)
    (full : ∀ r, ∀ g < m, e r g ≠ none) (w1 : e false m = some (u, v)) (w2 : e true m = none)
    (h1 : One (up m s) σ) (R : IsRun (C false) f N) (d1 : Dir f N u v)
    (d2 : m % 2 = 0 ∧ Dir f N (u + s) (v + s) ∨ m % 2 = 1 ∧ Dir f N (v + s) (u + s)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (C false ⊔ C true) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) 3 := by
  have m1 := hm.pos
  obtain ⟨p, q, at', adj, turn, apart⟩ := S.exists_edges hm (fun r v =>
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      (hC r)).2.2.1.2 v) full
  have n₁ : ∀ g, p false g ≠ q false g := fun g => (adj _ g).ne
  have n₂ : ∀ g, p true g ≠ q true g := fun g => (adj _ g).ne
  obtain ⟨⟨e₁, e₂, e₃⟩, ⟨D12, D13, D23⟩, U⟩ := colours (h₁ := n₁) (h₂ := n₂) (x := m + 1) (s := s)
    (hC false) (hC true) hd (by omega) hm.moves (adj _) (adj _) (turn _) (turn _) apart
  have uv := R.adj_of_dir d1
  have uv' : (C false).Adj (u + s) (v + s) := by
    rcases d2 with ⟨-, d2⟩ | ⟨-, d2⟩
    exacts [R.adj_of_dir d2, (R.adj_of_dir d2).symm]
  -- the two edges of the last exchange are still in the first colour
  have last : ∀ g < m, g + 1 = m → s(u, v) ≠ s(p false g, q false g) := fun g hg h h' => by
    subst h; exact S.turn (at' false g hg) w1 h'.symm
  have first : s(u + s, v + s) ≠ s(p false 0, q false 0) := fun h => by
    have := S.first (at' false 0 (by omega))
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2] at this <;> simp at this
  have keep : ∀ {i : ℕ} (hi : i ≤ m) {t t' : T}, (C false).Adj t t' →
      (∀ g < m, i = g ∨ i = g + 1 → s(t, t') ≠ s(p false g, q false g)) →
      (flat (C false) (m + 1) \ given (p false) (q false) n₁ (m + 1) ⊔
        taken (p false) (q false) (m + 1)).Adj (pt m i t) (pt m i t') := by
    intro i hi t t' h h'
    refine Or.inl ⟨⟨rfl, h⟩, ?_⟩
    rintro ⟨-, g, hg, h2, h3⟩
    rw [pt_eq (by omega)] at h2
    exact h' g (by omega) h2 (Sym2.eq_iff.2 h3)
  have wr : ∀ t, (steep' s (m + 1) n₁ n₂).Adj (pt m m t) (pt m 0 (t + s)) := fun t => by
    rw [pt_eq (by omega), pt_eq (by omega)]
    exact steep'_wrap (by omega) hm.moves t
  have m0 : ∀ {t t' : T}, pt m m t ≠ pt m 0 t' := fun h => by
    have := ((pt_inj le_rfl (Nat.zero_le _)).1 h).1; omega
  have : Nonempty (Fin (m + 1) × T) := ⟨(0, 0)⟩
  refine isHamiltonDecomposableInto_square (a := pt m m u) (b := pt m m v) (c := pt m 0 (u + s))
    (d := pt m 0 (v + s)) e₁ e₂ e₃ D12 D13 D23 U
    (keep le_rfl uv fun g hg h => last g hg (by omega))
    (keep (Nat.zero_le _) uv' fun g hg h => by obtain rfl : g = 0 := by omega
                                               exact first)
    (wr u) (wr v) m0 m0 ?_ (connected_joined (hC true) (by omega) (adj _)) ?_
  · exact connected_joined_wrap R (adj false) m1 d1 d2
  · -- the steep colour
    set K := steep' s (m + 1) n₁ n₂ \ sq (pt m m u) (pt m 0 (u + s)) (pt m m v) (pt m 0 (v + s)) ⊔
      sq (pt m m u) (pt m m v) (pt m 0 (u + s)) (pt m 0 (v + s))
    have old : ∀ {g g' t t'}, g ≤ m → g' ≤ m →
        (steep' s (m + 1) n₁ n₂).Adj (pt m g t) (pt m g' t') →
        ((g = m ∧ g' = 0 → t ≠ u ∧ t ≠ v) ∧ (g = 0 ∧ g' = m → t ≠ t' + s)) →
        K.connectedComponentMk (pt m g t) = K.connectedComponentMk (pt m g' t') := by
      intro g g' t t' hg hg' h h'
      refine ConnectedComponent.sound (Adj.reachable (Or.inl ⟨h, ?_⟩))
      rw [sq_adj]
      rintro ⟨h | h, -⟩ <;> rcases Sym2.eq_iff.1 h with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
        have h2 := (pt_inj (by omega) (by omega)).1 h2 <;>
        have h3 := (pt_inj (by omega) (by omega)).1 h3 <;> grind
    refine connected_of_const fun i hi t => S.const h1
      (fun i t => K.connectedComponentMk (pt m i t)) (fun g hg t ht => ?_)
      (fun r g hg p' q' h => ?_) (fun t ht => ?_) (fun r p' q' h => ?_) hi t
    · have h1 := ht false _ _ (at' _ g hg)
      have h2 := ht true _ _ (at' _ g hg)
      refine old (by omega) (by omega) ?_ ⟨fun h => by omega, fun h k => ?_⟩
      swap
      · rcases hm.moves with h' | h'
        exacts [h' (by simpa using k), by omega]
      rw [pt_eq (by omega), pt_eq (by omega)]
      exact steep'_vert (by omega) (by omega) h1.1 h1.2 h2.1 h2.2
    · rw [at' r g hg] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases r
      · constructor <;> refine old (by omega) (by omega) ?_
          ⟨fun h => by omega, fun h => by omega⟩ <;> rw [pt_eq (by omega),
          pt_eq (by omega)]
        exacts [steep'_one (by omega) _ (Or.inl rfl), steep'_one (by omega) _ (Or.inr rfl)]
      · constructor <;> refine old (by omega) (by omega) ?_
          ⟨fun h => by omega, fun h => by omega⟩ <;> rw [pt_eq (by omega),
          pt_eq (by omega)]
        exacts [steep'_two (by omega) _ (Or.inl rfl), steep'_two (by omega) _ (Or.inr rfl)]
    · exact old le_rfl (Nat.zero_le _) (wr t) ⟨fun _ => ht false _ _ w1, fun h => by omega⟩
    · cases r
      · rw [w1] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have ne : ∀ {i} {t t' : T}, i ≤ m → t ≠ t' → pt m i t ≠ pt m i t' := fun hi h h' =>
          h ((pt_inj hi hi).1 h').2
        exact ⟨ConnectedComponent.sound (Adj.reachable
            (Or.inr (sq_adj.2 ⟨Or.inl rfl, ne le_rfl uv.ne⟩))),
          ConnectedComponent.sound (Adj.reachable
            (Or.inr (sq_adj.2 ⟨Or.inr rfl, ne (Nat.zero_le _) uv'.ne⟩)))⟩
      · rw [w2] at h; cases h

/-! ### Groups -/

section group

variable {A : Type u} [AddCommGroup A]

open ColourSwitch ColumnTours in
/-- **Layers, one exchange more, from a pair of edges.** An odd number `x ≥ 3` of layers of 17
places or more, each with the steps `p` and `q`, that lead back to the first layer moved by `s`. In
two Hamilton cycles of a layer, `s` takes an edge of the first to one passed the same way round. A
homomorphism to `ZMod 2` sends `p` and `q` to 1 and `s` to 0, and the steep steps alone make an even
number of tours, `x + 1` at most. Then there are three Hamilton cycles. -/
theorem layered_wrap_of_pair [Finite A] {p q s : A} (hp : HasPair p q s) {x : ℕ} (hx : 3 ≤ x)
    (hx2 : Odd x) (hA : 17 ≤ Nat.card A)
    {φ : A →+ ZMod 2} (φp : φ p = 1) (φq : φ q = 1) (φs : φ s = 0)
    (hn : Even (AddSubgroup.zmultiples s).index) (hnx : (AddSubgroup.zmultiples s).index ≤ x + 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (circulantGraph {p, q}) x ⊔ steep (Equiv.addRight s) x) 3 := by
  classical
  have := Fintype.ofFinite A
  obtain ⟨m, rfl⟩ : ∃ m, x = m + 1 := ⟨x - 1, by omega⟩
  rw [Nat.odd_iff] at hx2
  rw [Nat.even_iff] at hn
  have hn0 := AddSubgroup.index_ne_zero_of_finite (H := AddSubgroup.zmultiples s)
  obtain ⟨C, hC, hd, hsup, f, N, u, v, R, d1, d2⟩ := hp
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
  have H := Stage.start_wrap (m := m) (C := C) (by omega)
    (fun t => (hc _ _).2 (exists_nsmul_neg t s)) (fun t t' => (hc t t').1) uv huv
  have e₁ := count_glue huv
  obtain ⟨c', δ', H', e₂⟩ := H.merges (hC false).connected le_rfl (count c - 2) (by omega)
    (by omega)
  rw [Nat.zero_add] at H'
  obtain ⟨e, σ, S, h1, full, w1, w2⟩ := (H'.ready (count_le_one.1 (by omega))).full hC
    (by rwa [← Nat.card_eq_fintype_card]) Finset.card_le_two (by omega) le_rfl (by omega) (by omega)
  rw [← hsup]
  exact S.isHamiltonDecomposableInto_wrap hC hd (Or.inl (by omega)) full w1 w2 h1 R d1
    (Or.inl ⟨by omega, d2⟩)

open ColourSwitch ColumnTours in
/-- **Layers, one exchange more.** The same where the multiples of `p` and of `q` have an odd number
of classes: there is such a pair of edges. -/
theorem layered_wrap [Finite A] {p q s : A} (st : Steps p q)
    (hpq : AddSubgroup.closure {p, q} = ⊤) {x : ℕ} (hx : 3 ≤ x) (hx2 : Odd x) (hA : 17 ≤ Nat.card A)
    (op : Odd (AddSubgroup.zmultiples p).index) (oq : Odd (AddSubgroup.zmultiples q).index)
    {φ : A →+ ZMod 2} (φp : φ p = 1) (φq : φ q = 1) (φs : φ s = 0)
    (hn : Even (AddSubgroup.zmultiples s).index) (hnx : (AddSubgroup.zmultiples s).index ≤ x + 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (circulantGraph {p, q}) x ⊔ steep (Equiv.addRight s) x) 3 :=
  layered_wrap_of_pair (exists_hasPair st hpq op oq φp φq s) hx hx2 hA φp φq φs hn hnx

open ColourSwitch in
/-- **Six neighbours, one exchange more.** `a`, `b`, `c` generate a finite commutative group; `b`
and `c` reach a subgroup `H` of 17 elements or more, with an odd number `x ≥ 3` of classes. In `H`,
the multiples of `b` and those of `c` have an odd number of classes, and a homomorphism to `ZMod 2`
sends `b` and `c` to 1 and `x a` to 0. If `a` alone makes an even number of tours, `x + 1` at most,
the graph splits into three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_layers_wrap [Finite A] {a b c : A} {H : AddSubgroup A}
    (st : Steps b c) (hH : AddSubgroup.closure {b, c} = H)
    (hg : AddSubgroup.closure {a, b, c} = ⊤) (hx : 3 ≤ H.index) (hx2 : Odd H.index)
    (hN : 17 ≤ Nat.card H) (ob : Odd ((AddSubgroup.zmultiples b).relIndex H))
    (oc : Odd ((AddSubgroup.zmultiples c).relIndex H))
    (hφ : ∃ φ : H →+ ZMod 2, (∀ t : H, (t : A) = b ∨ (t : A) = c → φ t = 1) ∧
      ∀ t : H, (t : A) = H.index • a → φ t = 0)
    (hn : Even ((AddSubgroup.zmultiples (H.index • a)).relIndex H))
    (hnx : (AddSubgroup.zmultiples (H.index • a)).relIndex H ≤ H.index + 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
  obtain ⟨φ, f1, f2⟩ := hφ
  obtain ⟨b', c', s, hb, hc, hs, st', cl, hidx, ⟨ψ⟩⟩ := exists_layers st hH hg (by omega)
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1 ?_
  rw [← hs, hidx] at hn hnx
  rw [← hb, hidx] at ob
  rw [← hc, hidx] at oc
  exact layered_wrap st' cl hx hx2 hN ob oc (f1 _ (Or.inl hb)) (f1 _ (Or.inr hc)) (f2 _ hs) hn hnx

open ColourSwitch in
/-- **The same on a note clock of `x N` notes**, `x ≥ 3` odd and `N ≥ 17`: steps `a`, `x p` and
`x q`, `p` and `q` odd, where `a` and `x` have no common factor, nor have `p`, `q` and `N`. Alone,
`a` makes `gcd a N` tours. If that is even and at most `x + 1`, there are three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_clock_wrap {a x N p q : ℕ} (hx : 3 ≤ x) (hx2 : Odd x)
    (hN : 17 ≤ N) (hax : Nat.gcd a x = 1) (hp : 0 < p) (hpq : p < q) (hq : 2 * q < N)
    (hg : Nat.gcd (Nat.gcd p q) N = 1) (op : Odd p) (oq : Odd q) (hn : Even (Nat.gcd a N))
    (hnx : Nat.gcd a N ≤ x + 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {(a : ZMod (x * N)),
      ((x * p : ℕ) : ZMod (x * N)), ((x * q : ℕ) : ZMod (x * N))}) 3 := by
  obtain ⟨ψ⟩ := exists_iso_clock hx (by omega) hax hp hpq hq
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1 ?_
  have : NeZero N := ⟨by omega⟩
  have h2N : 2 ∣ N := hn.two_dvd.trans (Nat.gcd_dvd_right a N)
  have h2a : 2 ∣ a := hn.two_dvd.trans (Nat.gcd_dvd_left a N)
  have one : ∀ {k : ℕ}, Odd k → (ZMod.castHom h2N (ZMod 2)).toAddMonoidHom (k : ZMod N) = 1 :=
    fun {k} hk => by
      simpa using (ZMod.natCast_eq_one_iff_odd).2 hk
  have odd : ∀ {k : ℕ}, Odd k → Odd (AddSubgroup.zmultiples (k : ZMod N)).index := fun {k} hk => by
    rw [index_zmultiples_natCast (by omega)]
    exact Odd.of_dvd_nat hk (Nat.gcd_dvd_left k N)
  refine layered_wrap (steps_natCast hp hpq hq) (closure_natCast (by omega) hg) hx hx2
    (by rwa [Nat.card_zmod]) (odd op) (odd oq) (one op) (one oq) ?_ ?_ ?_
  · simpa using (ZMod.natCast_eq_zero_iff a 2).2 h2a
  all_goals rwa [index_zmultiples_natCast (by omega)]

/-- **Every number of tours up to the number of layers.** On a note clock of `x N` notes, `x ≥ 3`
and `N ≥ 17`, the steps `a`, `x p` and `x q`, where `a` and `x` have no common factor, nor have `p`,
`q` and `N`. If `a` alone makes at most `x` tours (`gcd a N ≤ x`), there are three Hamilton
cycles. -/
theorem isHamiltonDecomposableInto_clock_all {a x N p q : ℕ} (hx : 3 ≤ x) (hN : 17 ≤ N)
    (hax : Nat.gcd a x = 1) (hp : 0 < p) (hpq : p < q) (hq : 2 * q < N)
    (hg : Nat.gcd (Nat.gcd p q) N = 1) (h2 : 2 ≤ Nat.gcd a N) (h : Nat.gcd a N ≤ x) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {(a : ZMod (x * N)),
      ((x * p : ℕ) : ZMod (x * N)), ((x * q : ℕ) : ZMod (x * N))}) 3 := by
  rcases Nat.even_or_odd (Nat.gcd a N) with he | ho
  · have hxo : Odd x := by
      rcases Nat.even_or_odd x with h' | h'
      · have := Nat.dvd_gcd (he.two_dvd.trans (Nat.gcd_dvd_left a N)) h'.two_dvd
        rw [hax] at this; omega
      · exact h'
    by_cases hpq' : Odd p ∧ Odd q
    · exact isHamiltonDecomposableInto_clock_wrap hx hxo hN hax hp hpq hq hg hpq'.1 hpq'.2 he
        (by omega)
    · refine isHamiltonDecomposableInto_clock hx hN hax hp hpq hq hg h2 (Or.inr ⟨?_, ?_⟩)
      · rcases h.lt_or_eq with h | h
        · exact h
        · rw [h] at he; exact absurd he (Nat.not_even_iff_odd.2 hxo)
      · simp only [← Nat.not_odd_iff_even]; tauto
  · exact isHamiltonDecomposableInto_clock hx hN hax hp hpq hq hg h2 (Or.inl ⟨ho, h⟩)

/-- For example steps 2, 3 and 9 on 54 notes: `x = 3`, `N = 18`, two tours, and `p = 1`, `q = 3`
both odd. -/
example : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
    (circulantGraph {(2 : ZMod 54), 3, 9}) 3 := by
  have := isHamiltonDecomposableInto_clock_all (a := 2) (x := 3) (N := 18) (p := 1) (q := 3)
    (by omega) (by omega) (by decide) (by omega) (by omega) (by omega) (by decide) (by decide)
    (by decide)
  exact_mod_cast this

end group

end LayerStages
