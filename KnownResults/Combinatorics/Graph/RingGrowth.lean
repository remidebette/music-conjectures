module

public import KnownResults.Combinatorics.Graph.SpokeRing

/-!
# Growing a cycle by components of a bicirculant

A cycle that visits some cells of a bicirculant (components of its spokes, each with its ring) can be made to visit
more of them. A place of a ring is *free* for a set of edges if the only edges there are the two of the ring.

* `SimpleGraph.CycleOn.rotate`: a rotation. A cycle and an edge between two of its vertices, `x` and `y`, give a path
  through the same vertices, from a neighbour of `x` on the cycle to a neighbour of `y`.
* **`SimpleGraph.SpokeRing.exists_grow`**: two cells next to each other, both free at the same place, let the cycle
  take in the two cells beside them.
* **`SimpleGraph.SpokeRing.exists_corner`**: one cell lets the cycle take in the three other cells of a square.

**Source.** The rotation is L. Pósa's, "Hamiltonian circuits in random graphs", *Discrete Mathematics* 14 (1976),
359–364.
Its use here for the grids of cells of a bicirculant is ours; it stands in for the constructions of S. Bonvicini,
T. Pisanski and A. Žitnik, preprints [arXiv:2510.23420](https://arxiv.org/abs/2510.23420) (v1), Lemma 3.2, pp. 9–10,
and [arXiv:2604.21607](https://arxiv.org/abs/2604.21607) (v1), Lemmas 4.3 and 5.1–5.3, pp. 10–16.
-/

@[expose] public section

namespace SimpleGraph

section General

variable {V : Type*} {G : SimpleGraph V} {X : Set V} {E : Set (Sym2 V)} {x y u : V}

/-- A path cut just before one of its vertices. -/
theorem PathOn.split (h : PathOn G X E x u) (hy : y ∈ X) (hyx : y ≠ x) :
    ∃ v X₁ X₂ E₁ E₂, PathOn G X₁ E₁ x v ∧ PathOn G X₂ E₂ y u ∧ Disjoint X₁ X₂ ∧ X = X₁ ∪ X₂ ∧
      E = E₁ ∪ E₂ ∪ {s(v, y)} ∧ s(v, y) ∉ E₁ ∪ E₂ := by
  obtain ⟨p, hp, hX, hE⟩ := h
  induction p generalizing X E with
  | nil => exact absurd (List.mem_singleton.1 ((hX y).2 hy)) hyx
  | @cons x z u hxz p ih =>
    have hp' := (Walk.cons_isPath_iff _ _).1 hp
    have hXe : X = {x} ∪ {v | v ∈ p.support} := by
      ext v; rw [← hX, Walk.support_cons, List.mem_cons]; rfl
    have hEe : E = {s(x, z)} ∪ {e | e ∈ p.edges} := by
      ext e; rw [← hE, Walk.edges_cons, List.mem_cons]; rfl
    have hxp : ∀ {t}, s(x, t) ∉ p.edges := fun h => hp'.2 (p.fst_mem_support_of_mem_edges h)
    by_cases hyz : y = z
    · subst hyz
      refine ⟨x, {x}, {v | v ∈ p.support}, ∅, {e | e ∈ p.edges}, ⟨.nil, .nil, by simp, by simp⟩,
        ⟨p, hp'.1, fun _ => Iff.rfl, fun _ => Iff.rfl⟩, Set.disjoint_singleton_left.2 hp'.2, hXe, ?_, ?_⟩
      · rw [hEe, Set.empty_union, Set.union_comm]
      · rw [Set.empty_union]; exact hxp
    · have hyp : y ∈ {v | v ∈ p.support} := by
        rw [hXe] at hy; exact hy.resolve_left hyx
      obtain ⟨v, X₁, X₂, E₁, E₂, h1, h2, h3, h4, h5, h6⟩ :=
        ih (X := {v | v ∈ p.support}) (E := {e | e ∈ p.edges}) hyp hyz hp'.1 (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      have hx1 : x ∉ X₁ := fun h => hp'.2 (show x ∈ {v | v ∈ p.support} from h4 ▸ .inl h)
      have hx2 : x ∉ X₂ := fun h => hp'.2 (show x ∈ {v | v ∈ p.support} from h4 ▸ .inr h)
      have h7 : PathOn G {x} ∅ x x := ⟨.nil, .nil, by simp, by simp⟩
      refine ⟨v, _, X₂, _, E₂, h7.join h1 (Set.disjoint_singleton_left.2 hx1) hxz, h2,
        Set.disjoint_union_left.2 ⟨Set.disjoint_singleton_left.2 hx2, h3⟩, ?_, ?_, ?_⟩
      · rw [hXe, h4, Set.union_assoc]
      · rw [hEe, h5]
        ext e
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false]
        tauto
      · rintro ((h | h) | h)
        · exact h.elim (fun h => h.elim) fun h => h6 (.inl h)
        · have h8 : s(v, y) ∈ p.edges := show s(v, y) ∈ {e | e ∈ p.edges} from h5 ▸ .inr rfl
          rw [Set.mem_singleton_iff.1 h] at h8
          exact hxp h8
        · exact h6 (.inr h)

/-- **Rotation.** From a cycle, an edge `x u` of it and a new edge `x y`: a path from `u` to a neighbour of `y`. -/
theorem CycleOn.rotate (h : CycleOn G X E) (he : s(x, u) ∈ E) (hy : y ∈ X) (hxy : G.Adj x y) :
    ∃ v, s(y, v) ∈ E ∧ PathOn G X ((E \ {s(x, u)}) \ {s(y, v)} ∪ {s(x, y)}) u v := by
  obtain ⟨v, X₁, X₂, E₁, E₂, h1, h2, h3, h4, h5, h6⟩ := (h.pathOn he).split hy hxy.ne'
  have hv : s(y, v) ∈ E \ {s(x, u)} := by rw [h5, Sym2.eq_swap]; exact .inr rfl
  refine ⟨v, hv.1, ?_⟩
  have h7 := h2.symm.join h1 h3.symm hxy.symm
  rw [Set.union_comm X₂, ← h4] at h7
  convert h7 using 1
  rw [h5]
  ext e
  have h8 : e ∈ E₁ ∪ E₂ → e ≠ s(v, y) := fun h h' => h6 (h' ▸ h)
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff, Sym2.eq_swap (a := y)] at h8 ⊢
  tauto

end General

variable {n : ℕ} {R S T : Set (ZMod n)} {K : AddSubgroup (ZMod n)} {s : ZMod n} {N : ℕ}
  {w : ℕ → ZMod n ⊕ ZMod n}

/-- The edges of the ring translated by `c`. -/
def ringEdges (w : ℕ → ZMod n ⊕ ZMod n) (c : ZMod n) : Set (Sym2 (ZMod n ⊕ ZMod n)) :=
  {e | ∃ p, e = s(ringAt w c p, ringAt w c (p + 1))}

/-- The place `p` of the ring of `c` is free for `E`: the edges of `E` there are those of the ring. -/
def RingFree (w : ℕ → ZMod n ⊕ ZMod n) (E : Set (Sym2 (ZMod n ⊕ ZMod n))) (c : ZMod n) (p : ℕ) : Prop :=
  ∀ e, ringAt w c p ∈ e → (e ∈ E ↔ e ∈ ringEdges w c)

/-- An edge with both ends in the same copy. -/
def IsStep (e : Sym2 (ZMod n ⊕ ZMod n)) : Prop :=
  (∃ x y, e = s(.inl x, .inl y)) ∨ ∃ x y, e = s(.inr x, .inr y)

namespace SpokeRing

variable {c d c₁ c₂ d₁ d₂ d₃ : ZMod n} {p q x u : ℕ} {U : Set (ZMod n ⊕ ZMod n)} {E : Set (Sym2 (ZMod n ⊕ ZMod n))}

theorem mem_cell_of_mem_ringEdges (h : SpokeRing S K s N w) {e : Sym2 (ZMod n ⊕ ZMod n)} (he : e ∈ ringEdges w c)
    {v : ZMod n ⊕ ZMod n} (hv : v ∈ e) : v ∈ bicirculantCell K s c := by
  obtain ⟨p, rfl⟩ := he
  rcases Sym2.mem_iff.1 hv with rfl | rfl <;> exact h.ringAt_mem _ _

theorem not_isStep (h : SpokeRing S K s N w) {e : Sym2 (ZMod n ⊕ ZMod n)} (he : e ∈ ringEdges w c) : ¬ IsStep e := by
  obtain ⟨p, rfl⟩ := he
  rcases Nat.even_or_odd p with hp | hp
  · obtain ⟨x, hx⟩ := h.exists_inl hp
    obtain ⟨y, hy⟩ := h.exists_inr hp.add_one
    rw [hx, hy]
    rintro (⟨z, t, h1⟩ | ⟨z, t, h1⟩) <;> simp at h1
  · obtain ⟨x, hx⟩ := h.exists_inr hp
    obtain ⟨y, hy⟩ := h.exists_inl hp.add_one
    rw [hx, hy]
    rintro (⟨z, t, h1⟩ | ⟨z, t, h1⟩) <;> simp at h1

/-- The two edges of the ring at a place. -/
theorem mem_ringEdges_iff (h : SpokeRing S K s N w) (z : ZMod n ⊕ ZMod n) :
    s(ringAt w c p, z) ∈ ringEdges w c ↔ z = ringAt w c (p + 1) ∨ z = ringAt w c (p + N - 1) := by
  have h4 := h.four_le
  have hper : ∀ q, ringAt w c (q + N) = ringAt w c q := fun q => (h.ringAt_eq_iff).2 (by simp)
  constructor
  · rintro ⟨q, hq⟩
    rcases Sym2.eq_iff.1 hq with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · refine .inl ((h.ringAt_eq_iff).2 ?_)
      rw [Nat.add_mod, ← (h.ringAt_eq_iff).1 h1, ← Nat.add_mod]
    · refine .inr ((h.ringAt_eq_iff).2 ?_)
      have h2 := (h.ringAt_eq_iff).1 h1
      rw [show p + N - 1 = p + (N - 1) by omega, Nat.add_mod p, h2, ← Nat.add_mod,
        show q + 1 + (N - 1) = q + N by omega, Nat.add_mod_right]
  · rintro (rfl | rfl)
    · exact ⟨p, rfl⟩
    · refine ⟨p + N - 1, ?_⟩
      rw [show p + N - 1 + 1 = p + N by omega, hper]
      exact Sym2.eq_swap

/-- The ring is a cycle through its cell. -/
theorem cycleOn_ring (h : SpokeRing S K s N w) (R T : Set (ZMod n)) (c : ZMod n) :
    CycleOn (bicirculant R S T) (bicirculantCell K s c) (ringEdges w c) := by
  have h4 := h.four_le
  have key : ∀ q, q < N → ∃ E, PathOn (bicirculant R S T) {v | ∃ i, i ≤ q ∧ ringAt w c i = v} E
      (ringAt w c 0) (ringAt w c q) ∧ ∀ e, e ∈ E ↔ ∃ i < q, e = s(ringAt w c i, ringAt w c (i + 1)) := by
    intro q hq
    induction q with
    | zero => exact ⟨∅, ⟨.nil, .nil, fun v => by simp [eq_comm], by simp⟩, by simp⟩
    | succ q ih =>
      obtain ⟨E, h1, h2⟩ := ih (by omega)
      have h3 : PathOn (bicirculant R S T) {ringAt w c (q + 1)} ∅ (ringAt w c (q + 1)) (ringAt w c (q + 1)) :=
        ⟨.nil, .nil, by simp, by simp⟩
      have h5 := h1.join h3 (Set.disjoint_singleton_right.2 fun ⟨i, hi, hi'⟩ => by
        have h6 := (h.ringAt_eq_iff).1 hi'
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hq] at h6
        omega) (h.ringAt_adj R T c q)
      refine ⟨_, h5.congr fun v => ?_, fun e => ?_⟩
      · constructor
        · rintro ⟨i, hi, hi'⟩
          rcases Nat.lt_or_ge q i with h6 | h6
          · obtain rfl : i = q + 1 := by omega
            exact .inr hi'.symm
          · exact .inl ⟨i, h6, hi'⟩
        · rintro (⟨i, hi, hi'⟩ | h6)
          · exact ⟨i, by omega, hi'⟩
          · exact ⟨q + 1, le_rfl, (Set.mem_singleton_iff.1 h6).symm⟩
      · rw [Set.union_empty, Set.mem_union, h2, Set.mem_singleton_iff]
        constructor
        · rintro (⟨i, hi, hi'⟩ | h6)
          · exact ⟨i, by omega, hi'⟩
          · exact ⟨q, by omega, h6⟩
        · rintro ⟨i, hi, hi'⟩
          rcases Nat.lt_or_ge i q with h6 | h6
          · exact .inl ⟨i, h6, hi'⟩
          · obtain rfl : i = q := by omega
            exact .inr hi'
  obtain ⟨E, h1, h2⟩ := key (N - 1) (by omega)
  have hN : ringAt w c (N - 1 + 1) = ringAt w c 0 := (h.ringAt_eq_iff).2 (by
    rw [Nat.sub_add_cancel (by omega)]; simp)
  have hadj := h.ringAt_adj R T c (N - 1)
  rw [hN] at hadj
  have hinj : ∀ {i j}, i < N → j < N → ringAt w c i = ringAt w c j → i = j := fun hi hj h3 => by
    have := (h.ringAt_eq_iff).1 h3
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  have h3 := h1.close hadj (by
    rw [h2]
    rintro ⟨i, hi, hi'⟩
    rcases Sym2.eq_iff.1 hi' with ⟨h5, -⟩ | ⟨h5, h6⟩
    · have := hinj (by omega) (by omega) h5; omega
    · have := hinj (by omega) (by omega) h5
      have := hinj (by omega) (by omega) h6
      omega)
  have hX : {v | ∃ i, i ≤ N - 1 ∧ ringAt w c i = v} = bicirculantCell K s c := by
    ext v
    rw [h.mem_cell_iff]
    constructor
    · rintro ⟨i, -, hi⟩; exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      have := Nat.mod_lt i (show 0 < N by omega)
      exact ⟨i % N, by omega, hi ▸ (h.ringAt_eq_iff).2 (Nat.mod_mod _ _)⟩
  have hE : insert s(ringAt w c (N - 1), ringAt w c 0) E = ringEdges w c := by
    ext e
    rw [Set.mem_insert_iff, h2]
    constructor
    · rintro (rfl | ⟨i, -, hi⟩)
      · exact ⟨N - 1, by rw [hN]⟩
      · exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩
      have h5 := Nat.mod_lt i (show 0 < N by omega)
      have h6 : ringAt w c i = ringAt w c (i % N) := (h.ringAt_eq_iff).2 (Nat.mod_mod _ _).symm
      have h7 : ringAt w c (i + 1) = ringAt w c (i % N + 1) := (h.ringAt_eq_iff).2 (by simp)
      rw [h6, h7]
      rcases Nat.lt_or_ge (i % N) (N - 1) with h8 | h8
      · exact .inr ⟨_, h8, rfl⟩
      · have h9 : i % N = N - 1 := by omega
        rw [h9, hN]
        exact .inl rfl
  rwa [hX, hE] at h3

/-- **Two cells more.** The cells of `c₁` and `c₂` are joined at the place `x`, free in both; the cells of `d₁` and
`d₂` are
beside them, joined at `x` too. The place `u`, next to `x`, can be chosen in the ring of `c₂`; the place `v` is given.
-/
theorem exists_grow (h : SpokeRing S K s N w) (hE : CycleOn (bicirculant R S T) U E)
    (hU₁ : bicirculantCell K s c₁ ⊆ U) (hU₂ : bicirculantCell K s c₂ ⊆ U)
    (hc : Disjoint (bicirculantCell K s c₁) (bicirculantCell K s c₂))
    (hd₁ : Disjoint U (bicirculantCell K s d₁)) (hd₂ : Disjoint U (bicirculantCell K s d₂))
    (hd : Disjoint (bicirculantCell K s d₁) (bicirculantCell K s d₂))
    (hf₁ : RingFree w E c₁ x) (hf₂ : RingFree w E c₂ x) (hu : u = x + 1 ∨ u = x + N - 1)
    (hx : (bicirculant R S T).Adj (ringAt w c₁ x) (ringAt w c₂ x))
    (hx' : (bicirculant R S T).Adj (ringAt w d₁ x) (ringAt w d₂ x))
    (h₁ : ∀ v, v = x + 1 ∨ v = x + N - 1 → (bicirculant R S T).Adj (ringAt w c₁ v) (ringAt w d₁ v))
    (h₂ : (bicirculant R S T).Adj (ringAt w c₂ u) (ringAt w d₂ u)) :
    ∃ E' v, (v = x + 1 ∨ v = x + N - 1) ∧
      CycleOn (bicirculant R S T) (U ∪ (bicirculantCell K s d₁ ∪ bicirculantCell K s d₂)) E' ∧
      (∀ e ∈ E, IsStep e → e ∈ E') ∧
      (∀ c p, ringAt w c p ∈ U → ringAt w c p ≠ ringAt w c₁ x → ringAt w c p ≠ ringAt w c₁ v →
        ringAt w c p ≠ ringAt w c₂ x → ringAt w c p ≠ ringAt w c₂ u → RingFree w E c p → RingFree w E' c p) ∧
      (∀ p, ringAt w d₁ p ≠ ringAt w d₁ x → ringAt w d₁ p ≠ ringAt w d₁ v → RingFree w E' d₁ p) ∧
      ∀ p, ringAt w d₂ p ≠ ringAt w d₂ x → ringAt w d₂ p ≠ ringAt w d₂ u → RingFree w E' d₂ p := by
  have hring : ∀ c v, v = x + 1 ∨ v = x + N - 1 → s(ringAt w c x, ringAt w c v) ∈ ringEdges w c :=
    fun c v hv => (h.mem_ringEdges_iff _).2 (hv.imp (congrArg _) (congrArg _))
  have hA₂ := hring c₂ u hu
  have he : s(ringAt w c₂ x, ringAt w c₂ u) ∈ E := (hf₂ _ (Sym2.mem_mk_left _ _)).2 hA₂
  obtain ⟨v', hv', hP⟩ := hE.rotate he (hU₁ (h.ringAt_mem _ _)) hx.symm
  obtain ⟨v, hv, rfl⟩ : ∃ v, (v = x + 1 ∨ v = x + N - 1) ∧ ringAt w c₁ v = v' := by
    rcases (h.mem_ringEdges_iff _).1 ((hf₁ _ (Sym2.mem_mk_left _ _)).1 hv') with rfl | rfl
    · exact ⟨_, .inl rfl, rfl⟩
    · exact ⟨_, .inr rfl, rfl⟩
  have hA₁ := hring c₁ v hv
  have hB₁ := hring d₁ v hv
  have hB₂ := hring d₂ u hu
  have hQ := ((h.cycleOn_ring R T d₂).pathOn hB₂).symm.join ((h.cycleOn_ring R T d₁).pathOn hB₁) hd.symm hx'.symm
  have hUd : Disjoint U (bicirculantCell K s d₂ ∪ bicirculantCell K s d₁) := Set.disjoint_union_right.2 ⟨hd₂, hd₁⟩
  have hC := hP.cycleOn hQ hUd h₂ (h₁ v hv) (.inl fun h1 =>
    Set.disjoint_left.1 hc (h.ringAt_mem c₁ v) (h1 ▸ h.ringAt_mem c₂ u))
  rw [Set.union_comm (bicirculantCell K s d₂)] at hC
  refine ⟨_, v, hv, hC, fun e h1 h2 => ?_, fun c p hcU h1 h2 h3 h5 h6 e h7 => ?_, fun p h1 h2 e h7 => ?_,
    fun p h1 h2 e h7 => ?_⟩
  · refine .inl (.inl (.inl ⟨⟨h1, fun h3 => ?_⟩, fun h3 => ?_⟩))
    · exact h.not_isStep hA₂ (h3 ▸ h2)
    · exact h.not_isStep hA₁ (h3 ▸ h2)
  all_goals
    have hne : ∀ a b, _ ≠ a → _ ≠ b → e ≠ s(a, b) := fun a b h8 h9 h10 =>
      (Sym2.mem_iff.1 (h10 ▸ h7)).elim h8 h9
  · have k1 : ∀ i, ringAt w c p ≠ ringAt w d₁ i := fun i h8 =>
      Set.disjoint_left.1 hd₁ hcU (h8 ▸ h.ringAt_mem d₁ i)
    have k2 : ∀ i, ringAt w c p ≠ ringAt w d₂ i := fun i h8 =>
      Set.disjoint_left.1 hd₂ hcU (h8 ▸ h.ringAt_mem d₂ i)
    have k3 : e ∉ ringEdges w d₁ := fun h8 => Set.disjoint_left.1 hd₁ hcU (h.mem_cell_of_mem_ringEdges h8 h7)
    have k4 : e ∉ ringEdges w d₂ := fun h8 => Set.disjoint_left.1 hd₂ hcU (h.mem_cell_of_mem_ringEdges h8 h7)
    rw [← h6 e h7]
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff, k3, k4, hne _ _ h3 h5,
      hne _ _ h1 h2, hne _ _ h3 h1, hne _ _ (k2 x) (k1 x), hne _ _ h5 (k2 u), hne _ _ h2 (k1 v)]
    tauto
  · have k1 : ∀ c i, ringAt w c i ∈ U → ringAt w d₁ p ≠ ringAt w c i := fun c i h8 h9 =>
      Set.disjoint_left.1 hd₁ h8 (h9 ▸ h.ringAt_mem d₁ p)
    have k2 : ∀ i, ringAt w d₁ p ≠ ringAt w d₂ i := fun i h8 =>
      Set.disjoint_left.1 hd (h.ringAt_mem d₁ p) (h8 ▸ h.ringAt_mem d₂ i)
    have k3 : e ∉ E := fun h8 => by
      obtain ⟨_, t, -, hX, hD⟩ := hE
      exact Set.disjoint_left.1 hd₁ ((hX _).1 (t.mem_support_of_mem_edges ((hD _).2 h8) h7)) (h.ringAt_mem d₁ p)
    have k4 : e ∉ ringEdges w d₂ := fun h8 =>
      Set.disjoint_left.1 hd (h.ringAt_mem d₁ p) (h.mem_cell_of_mem_ringEdges h8 h7)
    have j1 := k1 _ _ (hU₁ (h.ringAt_mem c₁ x))
    have j2 := k1 _ _ (hU₁ (h.ringAt_mem c₁ v))
    have j3 := k1 _ _ (hU₂ (h.ringAt_mem c₂ x))
    have j4 := k1 _ _ (hU₂ (h.ringAt_mem c₂ u))
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff, k3, k4, hne _ _ j3 j1,
      hne _ _ h1 h2, hne _ _ (k2 x) h1, hne _ _ j4 (k2 u), hne _ _ j2 h2]
    tauto
  · have k1 : ∀ c i, ringAt w c i ∈ U → ringAt w d₂ p ≠ ringAt w c i := fun c i h8 h9 =>
      Set.disjoint_left.1 hd₂ h8 (h9 ▸ h.ringAt_mem d₂ p)
    have k2 : ∀ i, ringAt w d₂ p ≠ ringAt w d₁ i := fun i h8 =>
      Set.disjoint_left.1 hd (h.ringAt_mem d₁ i) (h8 ▸ h.ringAt_mem d₂ p)
    have k3 : e ∉ E := fun h8 => by
      obtain ⟨_, t, -, hX, hD⟩ := hE
      exact Set.disjoint_left.1 hd₂ ((hX _).1 (t.mem_support_of_mem_edges ((hD _).2 h8) h7)) (h.ringAt_mem d₂ p)
    have k4 : e ∉ ringEdges w d₁ := fun h8 =>
      Set.disjoint_left.1 hd (h.mem_cell_of_mem_ringEdges h8 h7) (h.ringAt_mem d₂ p)
    have j1 := k1 _ _ (hU₁ (h.ringAt_mem c₁ x))
    have j2 := k1 _ _ (hU₁ (h.ringAt_mem c₁ v))
    have j3 := k1 _ _ (hU₂ (h.ringAt_mem c₂ x))
    have j4 := k1 _ _ (hU₂ (h.ringAt_mem c₂ u))
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff, k3, k4, hne _ _ j3 j1,
      hne _ _ h1 h2, hne _ _ h1 (k2 x), hne _ _ j4 h2, hne _ _ j2 (k2 v)]
    tauto

/-- **Three cells more.** The ring of `d` has an edge between the places `x` and `u` in the cycle; the cells of `d₁`,
`d₂`, `d₃` make a square with it. -/
theorem exists_corner (h : SpokeRing S K s N w) (hE : CycleOn (bicirculant R S T) U E)
    (hU : bicirculantCell K s d ⊆ U) (hd₁ : Disjoint U (bicirculantCell K s d₁))
    (hd₂ : Disjoint U (bicirculantCell K s d₂)) (hd₃ : Disjoint U (bicirculantCell K s d₃))
    (h₁₂ : Disjoint (bicirculantCell K s d₁) (bicirculantCell K s d₂))
    (h₁₃ : Disjoint (bicirculantCell K s d₁) (bicirculantCell K s d₃))
    (h₂₃ : Disjoint (bicirculantCell K s d₂) (bicirculantCell K s d₃))
    (hu : u = x + 1 ∨ u = x + N - 1) (he : s(ringAt w d x, ringAt w d u) ∈ E)
    (a₁ : (bicirculant R S T).Adj (ringAt w d x) (ringAt w d₁ x))
    (a₂ : (bicirculant R S T).Adj (ringAt w d₁ u) (ringAt w d₂ u))
    (a₃ : (bicirculant R S T).Adj (ringAt w d₂ x) (ringAt w d₃ x))
    (a₄ : (bicirculant R S T).Adj (ringAt w d₃ u) (ringAt w d u)) :
    ∃ E', CycleOn (bicirculant R S T) (U ∪ (bicirculantCell K s d₁ ∪ bicirculantCell K s d₂ ∪ bicirculantCell K s d₃))
      E' ∧
      (∀ e ∈ E, IsStep e → e ∈ E') ∧
      (s(ringAt w d x, ringAt w d₁ x) ∈ E' ∧ s(ringAt w d₁ u, ringAt w d₂ u) ∈ E' ∧
        s(ringAt w d₂ x, ringAt w d₃ x) ∈ E' ∧ s(ringAt w d u, ringAt w d₃ u) ∈ E') ∧
      (∀ c p, ringAt w c p ∈ U → ringAt w c p ≠ ringAt w d x → ringAt w c p ≠ ringAt w d u →
        RingFree w E c p → RingFree w E' c p) ∧
      ∀ c, c = d₁ ∨ c = d₂ ∨ c = d₃ → ∀ p, ringAt w c p ≠ ringAt w c x → ringAt w c p ≠ ringAt w c u →
        RingFree w E' c p := by
  have hring : ∀ c, s(ringAt w c x, ringAt w c u) ∈ ringEdges w c :=
    fun c => (h.mem_ringEdges_iff _).2 (hu.imp (congrArg _) (congrArg _))
  have hQ := (((h.cycleOn_ring R T d₁).pathOn (hring d₁)).join ((h.cycleOn_ring R T d₂).pathOn (hring d₂)).symm h₁₂
    a₂).join ((h.cycleOn_ring R T d₃).pathOn (hring d₃)) (Set.disjoint_union_left.2 ⟨h₁₃, h₂₃⟩) a₃
  have hC := (hE.pathOn he).cycleOn hQ
    (Set.disjoint_union_right.2 ⟨Set.disjoint_union_right.2 ⟨hd₁, hd₂⟩, hd₃⟩) a₁ a₄.symm
    (.inl (h.ringAt_adj_place R T d hu).ne)
  have hdis : ∀ {c c'}, Disjoint (bicirculantCell K s c) (bicirculantCell K s c') →
      ∀ i j, ringAt w c i ≠ ringAt w c' j := fun h1 i j h2 =>
    Set.disjoint_left.1 h1 (h.ringAt_mem _ i) (h2 ▸ h.ringAt_mem _ j)
  have hdU : ∀ {c}, Disjoint U (bicirculantCell K s c) → ∀ i j, ringAt w c i ≠ ringAt w d j := fun h1 i j h2 =>
    Set.disjoint_left.1 h1 (hU (h.ringAt_mem d j)) (h2 ▸ h.ringAt_mem _ i)
  have hEc : ∀ {c}, Disjoint U (bicirculantCell K s c) → ∀ p e, ringAt w c p ∈ e → e ∉ E := fun h1 p e h7 h8 => by
    obtain ⟨_, t, -, hX, hD⟩ := hE
    exact Set.disjoint_left.1 h1 ((hX _).1 (t.mem_support_of_mem_edges ((hD _).2 h8) h7)) (h.ringAt_mem _ p)
  have hre : ∀ {c c'}, Disjoint (bicirculantCell K s c) (bicirculantCell K s c') →
      ∀ p e, ringAt w c p ∈ e → e ∉ ringEdges w c' := fun h1 p e h7 h8 =>
    Set.disjoint_left.1 h1 (h.ringAt_mem _ p) (h.mem_cell_of_mem_ringEdges h8 h7)
  refine ⟨_, hC, fun e h1 h2 => .inl (.inl ⟨h1, fun h3 => h.not_isStep (hring d) (h3 ▸ h2)⟩), ⟨?_, ?_, ?_, ?_⟩,
    fun c p hcU h1 h2 h6 e h7 => ?_, ?_⟩
  · exact .inr (.inl rfl)
  · exact .inl (.inr (.inl (.inl (.inr rfl))))
  · exact .inl (.inr (.inr rfl))
  · exact .inr (.inr rfl)
  · have hne : ∀ a b, ringAt w c p ≠ a → ringAt w c p ≠ b → e ≠ s(a, b) := fun a b h8 h9 h10 =>
      (Sym2.mem_iff.1 (h10 ▸ h7)).elim h8 h9
    have k : ∀ {c'}, Disjoint U (bicirculantCell K s c') → ∀ i, ringAt w c p ≠ ringAt w c' i := fun h8 i h9 =>
      Set.disjoint_left.1 h8 hcU (h9 ▸ h.ringAt_mem _ i)
    have k' : ∀ {c'}, Disjoint U (bicirculantCell K s c') → e ∉ ringEdges w c' := fun h8 h9 =>
      Set.disjoint_left.1 h8 hcU (h.mem_cell_of_mem_ringEdges h9 h7)
    rw [← h6 e h7]
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff, k' hd₁, k' hd₂, k' hd₃,
      hne _ _ h1 h2, hne _ _ (k hd₁ u) (k hd₂ u), hne _ _ (k hd₂ x) (k hd₃ x), hne _ _ h1 (k hd₁ x),
      hne _ _ h2 (k hd₃ u)]
    tauto
  · rintro c (rfl | rfl | rfl) p h1 h2 e h7
    all_goals
      have hne : ∀ a b, _ ≠ a → _ ≠ b → e ≠ s(a, b) := fun a b h8 h9 h10 =>
        (Sym2.mem_iff.1 (h10 ▸ h7)).elim h8 h9
    · simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff, hEc hd₁ p e h7,
        hre h₁₂ p e h7, hre h₁₃ p e h7, hne _ _ h1 h2, hne _ _ h2 (hdis h₁₂ p u),
        hne _ _ (hdis h₁₂ p x) (hdis h₁₃ p x), hne _ _ (hdU hd₁ p x) h1, hne _ _ (hdU hd₁ p u) (hdis h₁₃ p u)]
      tauto
    · simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff, hEc hd₂ p e h7,
        hre h₁₂.symm p e h7, hre h₂₃ p e h7, hne _ _ h1 h2, hne _ _ (hdis h₁₂.symm p u) h2,
        hne _ _ h1 (hdis h₂₃ p x), hne _ _ (hdU hd₂ p x) (hdis h₁₂.symm p x), hne _ _ (hdU hd₂ p u) (hdis h₂₃ p u)]
      tauto
    · simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff, hEc hd₃ p e h7,
        hre h₁₃.symm p e h7, hre h₂₃.symm p e h7, hne _ _ h1 h2, hne _ _ (hdis h₁₃.symm p u) (hdis h₂₃.symm p u),
        hne _ _ (hdis h₂₃.symm p x) h1, hne _ _ (hdU hd₃ p x) (hdis h₁₃.symm p x), hne _ _ (hdU hd₃ p u) h2]
      tauto

end SpokeRing

end SimpleGraph
