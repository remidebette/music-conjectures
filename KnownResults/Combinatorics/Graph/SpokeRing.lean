module

public import KnownResults.Combinatorics.Graph.BicirculantGluing
public import KnownResults.Combinatorics.Graph.StrandRow
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The spokes of a bicirculant: a ring in each component

The spokes `S` join the part of a bicirculant selected by the differences of `S` into one connected graph, a copy of a
cyclic Haar graph. So it has a Hamilton cycle, written here as a sequence `w 0, w 1, …` of period `N`, a *ring*:
the first copy at even places, the second at odd places. Its translate by `c` is a ring in the *cell* of `c`, and pieces
of it are paths.

* `SimpleGraph.PathOn.ofSeq`: the path along a sequence.
* `SimpleGraph.PathOn.close`: a path whose ends are adjacent closes to a cycle.
* `SimpleGraph.PathOn.chain`: paths joined one after the other.
* `SimpleGraph.SpokeRing`: a ring; `SimpleGraph.ringAt`: its translates; `SimpleGraph.SpokeRing.arc`: their pieces.
* **`SimpleGraph.exists_spokeRing`**: two different spokes at each vertex are enough for a ring to exist.

**Source.** The existence is the theorem on cyclic Haar graphs (`SimpleGraph.isHamiltonian_cyclicHaar_of_connected`),
as used by S. Bonvicini, T. Pisanski and A. Žitnik, "On the Hamiltonian bicirculants", preprint,
[arXiv:2510.23420](https://arxiv.org/abs/2510.23420) (v1), pp. 6–7.
-/

@[expose] public section

namespace SimpleGraph

section General

variable {V : Type*} {G : SimpleGraph V}

/-- The path along a sequence, from place `p` to place `q`. -/
theorem PathOn.ofSeq {w : ℕ → V} {p q : ℕ} (hpq : p ≤ q) (hadj : ∀ i, p ≤ i → i < q → G.Adj (w i) (w (i + 1)))
    (hinj : ∀ i j, p ≤ i → i < j → j ≤ q → w i ≠ w j) :
    ∃ E, PathOn G {v | ∃ i, p ≤ i ∧ i ≤ q ∧ w i = v} E (w p) (w q) := by
  induction q, hpq using Nat.le_induction with
  | base =>
    refine ⟨∅, .nil, .nil, fun v => ?_, fun e => by simp⟩
    rw [Walk.support_nil, List.mem_singleton]
    exact ⟨fun h => ⟨p, le_rfl, le_rfl, h.symm⟩, fun ⟨i, h1, h2, h3⟩ => by
      rw [← h3, Nat.le_antisymm h2 h1]⟩
  | succ q hpq ih =>
    obtain ⟨E, h⟩ := ih (fun i h1 h2 => hadj i h1 (by omega)) (fun i j h1 h2 h3 => hinj i j h1 h2 (by omega))
    have h1 : PathOn G {w (q + 1)} ∅ (w (q + 1)) (w (q + 1)) := ⟨.nil, .nil, by simp, by simp⟩
    have h2 := h.join h1 (Set.disjoint_singleton_right.2 fun ⟨i, h1, h2, h3⟩ => hinj i (q + 1) h1 (by omega) le_rfl h3)
      (hadj q hpq (by omega))
    have : {v | ∃ i, p ≤ i ∧ i ≤ q + 1 ∧ w i = v} = {v | ∃ i, p ≤ i ∧ i ≤ q ∧ w i = v} ∪ {w (q + 1)} := by
      ext v
      constructor
      · rintro ⟨i, h1, h2, h3⟩
        rcases Nat.lt_or_ge q i with h | h
        · obtain rfl : i = q + 1 := by omega
          exact .inr h3.symm
        · exact .inl ⟨i, h1, h, h3⟩
      · rintro (⟨i, h1, h2, h3⟩ | h)
        · exact ⟨i, h1, by omega, h3⟩
        · exact ⟨q + 1, by omega, le_rfl, (Set.mem_singleton_iff.1 h).symm⟩
    rw [← this] at h2
    exact ⟨_, h2⟩

/-- A path with adjacent ends closes to a cycle, unless it is that edge. -/
theorem PathOn.close {X : Set V} {E : Set (Sym2 V)} {x y : V} (h : PathOn G X E x y) (hyx : G.Adj y x)
    (hE : s(y, x) ∉ E) : CycleOn G X (insert s(y, x) E) := by
  obtain ⟨p, hp, hX, hpE⟩ := h
  refine ⟨y, .cons hyx p, (Walk.cons_isCycle_iff _ _).2 ⟨hp, fun h => hE ((hpE _).1 h)⟩, fun v => ?_, fun e => ?_⟩
  · rw [Walk.support_cons, List.mem_cons, ← hX]
    exact ⟨fun h => h.elim (fun h => h ▸ p.end_mem_support) id, .inr⟩
  · rw [Walk.edges_cons, List.mem_cons, hpE, Set.mem_insert_iff]

/-- Disjoint paths joined one after the other. All their edges are kept. -/
theorem PathOn.chain {Z : ℕ → Set V} {D : ℕ → Set (Sym2 V)} {x y : ℕ → V} {l : ℕ}
    (hp : ∀ j ≤ l, PathOn G (Z j) (D j) (x j) (y j)) (hZ : ∀ i j, i < j → j ≤ l → Disjoint (Z i) (Z j))
    (hadj : ∀ j < l, G.Adj (y j) (x (j + 1))) :
    ∃ E, PathOn G {v | ∃ j ≤ l, v ∈ Z j} E (x 0) (y l) ∧ (∀ j ≤ l, D j ⊆ E) ∧
      (∀ j < l, s(y j, x (j + 1)) ∈ E) ∧
      ∀ e ∈ E, (∃ j ≤ l, e ∈ D j) ∨ ∃ j < l, e = s(y j, x (j + 1)) := by
  induction l with
  | zero =>
    have : {v | ∃ j ≤ 0, v ∈ Z j} = Z 0 := by ext v; simp
    refine ⟨D 0, this ▸ hp 0 le_rfl, fun j hj => ?_, fun j hj => absurd hj (by omega), fun e he => .inl ⟨0, le_rfl, he⟩⟩
    obtain rfl : j = 0 := by omega
    exact subset_rfl
  | succ l ih =>
    obtain ⟨E, hE, h1, h2, h3⟩ := ih (fun j hj => hp j (by omega)) (fun i j hij hj => hZ i j hij (by omega))
      (fun j hj => hadj j (by omega))
    have hD : Disjoint {v | ∃ j ≤ l, v ∈ Z j} (Z (l + 1)) :=
      Set.disjoint_left.2 fun v ⟨j, hj, hv⟩ hv' => Set.disjoint_left.1 (hZ j (l + 1) (by omega) le_rfl) hv hv'
    have h := hE.join (hp (l + 1) le_rfl) hD (hadj l (by omega))
    have hun : {v | ∃ j ≤ l + 1, v ∈ Z j} = {v | ∃ j ≤ l, v ∈ Z j} ∪ Z (l + 1) := by
      ext v
      constructor
      · rintro ⟨j, hj, hv⟩
        rcases Nat.lt_or_ge l j with h | h
        · obtain rfl : j = l + 1 := by omega
          exact .inr hv
        · exact .inl ⟨j, h, hv⟩
      · rintro (⟨j, hj, hv⟩ | hv)
        · exact ⟨j, by omega, hv⟩
        · exact ⟨l + 1, le_rfl, hv⟩
    rw [← hun] at h
    refine ⟨_, h, fun j hj e he => ?_, fun j hj => ?_, fun e he => ?_⟩
    · rcases Nat.lt_or_ge l j with h | h
      · obtain rfl : j = l + 1 := by omega
        exact .inl (.inr he)
      · exact .inl (.inl (h1 j h he))
    · rcases Nat.lt_or_ge j l with h | h
      · exact .inl (.inl (h2 j h))
      · obtain rfl : j = l := by omega
        exact .inr rfl
    · rcases he with (he | he) | he
      · rcases h3 e he with ⟨j, hj, h⟩ | ⟨j, hj, h⟩
        · exact .inl ⟨j, by omega, h⟩
        · exact .inr ⟨j, by omega, h⟩
      · exact .inl ⟨l + 1, le_rfl, he⟩
      · exact .inr ⟨l, by omega, he⟩

end General

variable {n : ℕ} {S : Set (ZMod n)} {K : AddSubgroup (ZMod n)} {s : ZMod n} {N : ℕ}
  {w : ℕ → ZMod n ⊕ ZMod n}

/-- A ring: a Hamilton cycle by spokes of the part selected by `K` and `s`, as a sequence of period `N`, with the first
copy at even places. -/
structure SpokeRing (S : Set (ZMod n)) (K : AddSubgroup (ZMod n)) (s : ZMod n) (N : ℕ)
    (w : ℕ → ZMod n ⊕ ZMod n) : Prop where
  four_le : 4 ≤ N
  even : Even N
  adj : ∀ i, (cyclicHaar S).Adj (w i) (w (i + 1))
  eq_iff : ∀ i j, w i = w j ↔ i % N = j % N
  mem_iff : ∀ v, v ∈ bicirculantPart K s ↔ ∃ i, w i = v
  isLeft : ∀ i, (w i).isLeft = decide (Even i)

/-- The translate by `c` of the part selected by `K` and `s`. -/
def bicirculantCell (K : AddSubgroup (ZMod n)) (s c : ZMod n) : Set (ZMod n ⊕ ZMod n) :=
  {v | Sum.elim (fun x => x - c ∈ K) (fun y => y - s - c ∈ K) v}

/-- The ring translated by `c`. -/
def ringAt (w : ℕ → ZMod n ⊕ ZMod n) (c : ZMod n) (i : ℕ) : ZMod n ⊕ ZMod n :=
  (w i).map (· + c) (· + c)

theorem bicirculantCell_congr {c d : ZMod n} (h : c - d ∈ K) : bicirculantCell K s c = bicirculantCell K s d := by
  have key : ∀ x, x - c ∈ K ↔ x - d ∈ K := fun x => by
    rw [show x - d = x - c + (c - d) by abel]
    exact (K.add_mem_cancel_right h).symm
  ext v
  rcases v with v | v
  · exact key v
  · exact key (v - s)

theorem disjoint_bicirculantCell {c d : ZMod n} (h : c - d ∉ K) :
    Disjoint (bicirculantCell K s c) (bicirculantCell K s d) := by
  refine Set.disjoint_left.2 fun v hv hv' => h ?_
  rcases v with v | v
  · simpa using K.sub_mem (show v - d ∈ K from hv') (show v - c ∈ K from hv)
  · simpa using K.sub_mem (show v - s - d ∈ K from hv') (show v - s - c ∈ K from hv)

namespace SpokeRing

variable {R T : Set (ZMod n)} {a b c : ZMod n} {i j p q : ℕ}

theorem ringAt_adj (h : SpokeRing S K s N w) (R T : Set (ZMod n)) (c : ZMod n) (i : ℕ) :
    (bicirculant R S T).Adj (ringAt w c i) (ringAt w c (i + 1)) :=
  (bicirculantShift R S T c).map_adj (cyclicHaar_le_bicirculant R S T (h.adj i))

theorem ringAt_eq_iff (h : SpokeRing S K s N w) : ringAt w c i = ringAt w c j ↔ i % N = j % N := by
  rw [← h.eq_iff]
  exact (Function.Injective.sumMap (add_left_injective c) (add_left_injective c)).eq_iff

theorem mem_cell_iff (h : SpokeRing S K s N w) (v : ZMod n ⊕ ZMod n) :
    v ∈ bicirculantCell K s c ↔ ∃ i, ringAt w c i = v := by
  constructor
  · intro hv
    obtain ⟨u, hu, rfl⟩ := (mem_image_shift (R := ∅) (S := ∅) (T := ∅) c v).2 hv
    obtain ⟨i, rfl⟩ := (h.mem_iff u).1 hu
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact (mem_image_shift (R := ∅) (S := ∅) (T := ∅) c _).1 ⟨_, (h.mem_iff _).2 ⟨i, rfl⟩, rfl⟩

theorem ringAt_mem (h : SpokeRing S K s N w) (c : ZMod n) (i : ℕ) : ringAt w c i ∈ bicirculantCell K s c :=
  (h.mem_cell_iff _).2 ⟨i, rfl⟩

theorem exists_inl (h : SpokeRing S K s N w) (hi : Even i) : ∃ x, ∀ c, ringAt w c i = .inl (x + c) := by
  have h1 := h.isLeft i
  unfold ringAt
  rcases hw : w i with x | x
  · exact ⟨x, fun c => rfl⟩
  · simp [hw, hi] at h1

theorem exists_inr (h : SpokeRing S K s N w) (hi : Odd i) : ∃ x, ∀ c, ringAt w c i = .inr (x + c) := by
  have h1 := h.isLeft i
  unfold ringAt
  rcases hw : w i with x | x
  · simp [hw, Nat.not_even_iff_odd.2 hi] at h1
  · exact ⟨x, fun c => rfl⟩

/-- A step in the first copy joins the same even place of two rings. -/
theorem adj_left (h : SpokeRing S K s N w) (hi : Even i) (ha : a ∈ R) (ha0 : a ≠ 0) (c : ZMod n) :
    (bicirculant R S T).Adj (ringAt w c i) (ringAt w (c + a) i) := by
  obtain ⟨x, hx⟩ := h.exists_inl hi
  rw [hx, hx]
  have e : x + (c + a) - (x + c) = a := by abel
  exact ⟨fun h => ha0 (by rw [← e, ← h, sub_self]), .inl (by rwa [e])⟩

/-- A step in the second copy joins the same odd place of two rings. -/
theorem adj_right (h : SpokeRing S K s N w) (hi : Odd i) (hb : b ∈ T) (hb0 : b ≠ 0) (c : ZMod n) :
    (bicirculant R S T).Adj (ringAt w c i) (ringAt w (c + b) i) := by
  obtain ⟨x, hx⟩ := h.exists_inr hi
  rw [hx, hx]
  have e : x + (c + b) - (x + c) = b := by abel
  exact ⟨fun h => hb0 (by rw [← e, ← h, sub_self]), .inl (by rwa [e])⟩

/-- Every place of the ring is found again in any window of length `N`. -/
theorem exists_mem_window (h : SpokeRing S K s N w) (m i : ℕ) :
    ∃ j, m < j ∧ j ≤ m + N ∧ j % N = i % N := by
  have hN : 0 < N := by have := h.four_le; omega
  refine ⟨m + 1 + (i + N * (m + 1) - (m + 1)) % N, by omega, ?_, ?_⟩
  · have := Nat.mod_lt (i + N * (m + 1) - (m + 1)) hN
    omega
  · have h1 : m + 1 ≤ N * (m + 1) := Nat.le_mul_of_pos_left _ hN
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show m + 1 + (i + N * (m + 1) - (m + 1)) = i + N * (m + 1) by omega,
      Nat.add_mul_mod_self_left]

theorem parity (h : SpokeRing S K s N w) (hij : j % N = i % N) : Even j ↔ Even i := by
  have h1 := h.isLeft i
  rw [← (h.eq_iff j i).2 hij, h.isLeft j] at h1
  simpa using h1

/-- Moving by an element of `K` permutes the odd places; the new place can be taken in any window. -/
theorem exists_shift (h : SpokeRing S K s N w) {k : ZMod n} (hk : k ∈ K) (hi : Odd i) (m : ℕ) :
    ∃ j, m < j ∧ j ≤ m + N ∧ Odd j ∧ ∀ c, ringAt w (c + k) i = ringAt w c j := by
  obtain ⟨x, hx⟩ := h.exists_inr hi
  have h1 : ringAt w k i ∈ bicirculantCell K s 0 := by
    have h2 := h.ringAt_mem 0 i
    rw [hx] at h2 ⊢
    have h3 : x + 0 - s - 0 ∈ K := h2
    change x + k - s - 0 ∈ K
    convert K.add_mem h3 hk using 1
    abel
  obtain ⟨j0, hj0⟩ := (h.mem_cell_iff _).1 h1
  obtain ⟨j, h2, h3, h4⟩ := h.exists_mem_window m j0
  have h5 : ringAt w 0 j = .inr (x + k) := by rw [(h.ringAt_eq_iff).2 h4, hj0, hx]
  have hj : Odd j := by
    by_contra hj
    obtain ⟨y, hy⟩ := h.exists_inl (Nat.not_odd_iff_even.1 hj)
    rw [hy] at h5
    exact Sum.inl_ne_inr h5
  refine ⟨j, h2, h3, hj, fun c => ?_⟩
  obtain ⟨y, hy⟩ := h.exists_inr hj
  rw [hy, add_zero] at h5
  rw [hx, hy, Sum.inr_injective h5]
  congr 1
  abel

/-- **A piece of a ring is a path.** -/
theorem arc (h : SpokeRing S K s N w) (R T : Set (ZMod n)) (c : ZMod n) (hpq : p ≤ q) (hq : q < p + N) :
    ∃ E, PathOn (bicirculant R S T) {v | ∃ i, p ≤ i ∧ i ≤ q ∧ ringAt w c i = v} E (ringAt w c p) (ringAt w c q) :=
  PathOn.ofSeq hpq (fun i _ _ => h.ringAt_adj R T c i) fun i j h1 h2 h3 h4 => by
    have h5 := (Nat.modEq_iff_dvd' h2.le).1 ((h.ringAt_eq_iff).1 h4)
    have := Nat.le_of_dvd (by omega) h5
    omega

/-- Two places of one window are the same vertex only if they are equal. -/
theorem eq_of_window (h : SpokeRing S K s N w) (m : ℕ) (hi : m < i) (hi' : i ≤ m + N) (hj : m < j) (hj' : j ≤ m + N)
    (hij : ringAt w c i = ringAt w c j) : i = j := by
  have h1 := (h.ringAt_eq_iff).1 hij
  rcases Nat.lt_trichotomy i j with h2 | h2 | h2
  · have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h2.le).1 h1)
    omega
  · exact h2
  · have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h2.le).1 h1.symm)
    omega

/-- The vertices of a cell are the places of any window. -/
theorem mem_cell_window (h : SpokeRing S K s N w) (m : ℕ) (v : ZMod n ⊕ ZMod n) :
    v ∈ bicirculantCell K s c ↔ ∃ i, m < i ∧ i ≤ m + N ∧ ringAt w c i = v := by
  rw [h.mem_cell_iff]
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨j, h1, h2, h3⟩ := h.exists_mem_window m i
    exact ⟨j, h1, h2, (h.ringAt_eq_iff).2 h3⟩
  · rintro ⟨i, -, -, h1⟩
    exact ⟨i, h1⟩

theorem ringAt_adj_place (h : SpokeRing S K s N w) (R T : Set (ZMod n)) (c : ZMod n) (hj : j = i + 1 ∨ j = i + N - 1) :
    (bicirculant R S T).Adj (ringAt w c i) (ringAt w c j) := by
  rcases hj with rfl | rfl
  · exact h.ringAt_adj R T c i
  · have h4 := h.four_le
    have h1 := (h.ringAt_adj R T c (i + N - 1)).symm
    rwa [show i + N - 1 + 1 = i + N by omega,
      show ringAt w c (i + N) = ringAt w c i from (h.ringAt_eq_iff).2 (by simp)] at h1

theorem isLeft_ringAt (h : SpokeRing S K s N w) (hi : Even i) : (ringAt w c i).isLeft := by
  obtain ⟨x, hx⟩ := h.exists_inl hi
  rw [hx]; rfl

theorem isRight_ringAt (h : SpokeRing S K s N w) (hi : Odd i) : (ringAt w c i).isRight := by
  obtain ⟨x, hx⟩ := h.exists_inr hi
  rw [hx]; rfl

end SpokeRing

/-- Two edges on each side are enough for a rich cycle. -/
theorem CycleOn.hasRichCycle {R T : Set (ZMod n)} {E : Set (Sym2 (ZMod n ⊕ ZMod n))}
    (hE : CycleOn (bicirculant R S T) (bicirculantPart K s) E) {p q p' q' r t r' t' : ZMod n ⊕ ZMod n}
    (h1 : s(p, q) ∈ E) (h2 : s(p', q') ∈ E) (h12 : s(p, q) ≠ s(p', q')) (h3 : s(r, t) ∈ E) (h4 : s(r', t') ∈ E)
    (h34 : s(r, t) ≠ s(r', t')) (hl : p.isLeft ∧ q.isLeft ∧ p'.isLeft ∧ q'.isLeft)
    (hr : r.isRight ∧ t.isRight ∧ r'.isRight ∧ t'.isRight) : HasRichCycle R S T K s := by
  obtain ⟨⟨p, rfl⟩, ⟨q, rfl⟩, ⟨p', rfl⟩, q', rfl⟩ := And.imp Sum.isLeft_iff.1
    (And.imp Sum.isLeft_iff.1 (And.imp Sum.isLeft_iff.1 Sum.isLeft_iff.1)) hl
  obtain ⟨⟨r, rfl⟩, ⟨t, rfl⟩, ⟨r', rfl⟩, t', rfl⟩ := And.imp Sum.isRight_iff.1
    (And.imp Sum.isRight_iff.1 (And.imp Sum.isRight_iff.1 Sum.isRight_iff.1)) hr
  exact ⟨E, hE, ⟨p, q, p', q', h1, h2, h12⟩, r, t, r', t', h3, h4, h34⟩

/-- The cells of the multiples of `a` fill the part of the subgroup generated by `K` and `a`. -/
theorem iUnion_cell_eq {a : ZMod n} {l : ℕ} (hcov : ∀ x, x ∈ K ⊔ AddSubgroup.zmultiples a ↔ ∃ j ≤ l, x - j • a ∈ K) :
    {v | ∃ j ≤ l, v ∈ bicirculantCell K s (j • a)} = bicirculantPart (K ⊔ AddSubgroup.zmultiples a) s := by
  ext v
  rcases v with v | v
  · exact (hcov v).symm
  · exact (hcov (v - s)).symm

/-- Differences of `S` connect the first copy. -/
theorem connected_cyclicHaar_of_closure {S : Set (ZMod n)} {s : ZMod n} (hs : s ∈ S)
    (h : AddSubgroup.closure {d | ∃ x ∈ S, ∃ y ∈ S, d = x - y} = ⊤) : (cyclicHaar S).Connected := by
  have step : ∀ d ∈ AddSubgroup.closure {d | ∃ x ∈ S, ∃ y ∈ S, d = x - y}, ∀ z,
      (cyclicHaar S).Reachable (.inl z) (.inl (z + d)) := by
    intro d hd
    induction hd using AddSubgroup.closure_induction with
    | mem d hd =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hd
      intro z
      have h1 : (cyclicHaar S).Adj (.inl z) (.inr (z + x)) := show z + x - z ∈ S by simpa using hx
      have h2 : (cyclicHaar S).Adj (.inr (z + x)) (.inl (z + (x - y))) :=
        show z + x - (z + (x - y)) ∈ S by rwa [show z + x - (z + (x - y)) = y by abel]
      exact h1.reachable.trans h2.reachable
    | zero => intro z; simp
    | add d e _ _ h1 h2 => intro z; rw [← add_assoc]; exact (h1 z).trans (h2 _)
    | neg d _ h1 =>
      intro z
      have := (h1 (z + -d)).symm
      rwa [neg_add_cancel_right] at this
  have left : ∀ x, (cyclicHaar S).Reachable (.inl 0) (.inl x) := fun x => by
    simpa using step x (h ▸ AddSubgroup.mem_top x) 0
  refine (connected_iff_exists_forall_reachable _).2 ⟨.inl 0, ?_⟩
  rintro (x | x)
  · exact left x
  · exact (left (x - s)).trans (Adj.reachable (show x - (x - s) ∈ S by rwa [sub_sub_cancel]))

/-- **Two different spokes at each vertex give a ring** on the part selected by the differences of the spokes. -/
theorem exists_spokeRing [NeZero n] {s t : ZMod n} (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t) :
    ∃ N w, SpokeRing S (HaarPath.diffSpan S) s N w := by
  classical
  let K := HaarPath.diffSpan S
  let φ : ZMod (Nat.card K) ≃+ K := zmodAddCyclicAddEquiv (inferInstance : IsAddCyclic K)
  have : NeZero (Nat.card K) := ⟨Nat.card_pos.ne'⟩
  have hK2 : 2 ≤ Nat.card K := by
    have : Nontrivial K := ⟨⟨⟨s - t, HaarPath.sub_mem_diffSpan hs ht⟩, 0, fun h => hst
      (sub_eq_zero.1 (congrArg Subtype.val h))⟩⟩
    exact Finite.one_lt_card
  let S' : Set (ZMod (Nat.card K)) := {x | s + φ x ∈ S}
  have h0 : (0 : ZMod (Nat.card K)) ∈ S' := by simpa [S'] using hs
  have hcl : AddSubgroup.closure {d | ∃ x ∈ S', ∃ y ∈ S', d = x - y} = ⊤ := by
    refine top_unique fun x _ => ?_
    have key : ∀ d (hd : d ∈ HaarPath.diffSpan S),
        φ.symm ⟨d, hd⟩ ∈ AddSubgroup.closure {d | ∃ x ∈ S', ∃ y ∈ S', d = x - y} := by
      intro d hd
      induction hd using AddSubgroup.closure_induction with
      | mem d hd =>
        obtain ⟨x, hx, y, hy, rfl⟩ := hd
        refine AddSubgroup.subset_closure ⟨φ.symm ⟨x - s, HaarPath.sub_mem_diffSpan hx hs⟩, ?_,
          φ.symm ⟨y - s, HaarPath.sub_mem_diffSpan hy hs⟩, ?_, ?_⟩
        · simpa [S'] using hx
        · simpa [S'] using hy
        · rw [← map_sub]
          congr 1
          exact Subtype.ext (by simp)
      | zero => convert AddSubgroup.zero_mem _; exact map_zero φ.symm
      | add d e hd he h1 h2 =>
        convert AddSubgroup.add_mem _ h1 h2 using 1
        rw [← map_add]; rfl
      | neg d hd h1 =>
        convert AddSubgroup.neg_mem _ h1 using 1
        rw [← map_neg]; rfl
    simpa using key (φ x) (φ x).2
  obtain ⟨c, hc⟩ := (isHamiltonian_cyclicHaar_of_connected hK2
    (connected_cyclicHaar_of_closure h0 hcl)).exists_isHamiltonianCycle (.inl 0)
  let f : ZMod (Nat.card K) ⊕ ZMod (Nat.card K) → ZMod n ⊕ ZMod n :=
    Sum.map (fun x => (φ x : ZMod n)) (fun y => s + φ y)
  have hf : Function.Injective f := Function.Injective.sumMap
    (fun x y h => φ.injective (Subtype.ext h)) (fun x y h => φ.injective (Subtype.ext (add_left_cancel h)))
  have hfadj : ∀ x y, (cyclicHaar S').Adj x y → (cyclicHaar S).Adj (f x) (f y) := by
    rintro (x | x) (y | y) h
    · exact h
    · change s + (φ y : ZMod n) - φ x ∈ S
      have : s + (φ (y - x) : ZMod n) ∈ S := h
      rwa [map_sub, AddSubgroup.coe_sub, ← add_sub_assoc] at this
    · change s + (φ x : ZMod n) - φ y ∈ S
      have : s + (φ (x - y) : ZMod n) ∈ S := h
      rwa [map_sub, AddSubgroup.coe_sub, ← add_sub_assoc] at this
    · exact h
  have hlen : c.length = 2 * Nat.card K := by
    rw [hc.length_eq, Fintype.card_sum, ZMod.card]; omega
  have hside : ∀ i ≤ c.length, (c.getVert i).isLeft = decide (Even i) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := c.adj_getVert_succ (i := i) (by omega)
      revert h1 h2
      rcases c.getVert i with x | x <;> rcases c.getVert (i + 1) with y | y <;> intro h1 h2
      · exact h2.elim
      · simp_all [Nat.even_add_one]
      · simp_all
      · exact h2.elim
  have hL : 0 < c.length := by omega
  have hNe : Even c.length := hlen ▸ even_two_mul _
  have hinj : ∀ i j, i < c.length → j < c.length → c.getVert i = c.getVert j → i = j := fun i j hi hj h =>
    hc.isCycle.getVert_injOn' (Set.mem_Iio.2 hi) (Set.mem_Iio.2 hj) h
  have hpar : ∀ i, Even (i % c.length) ↔ Even i := fun i => by
    rw [Nat.even_iff, Nat.even_iff, Nat.mod_mod_of_dvd _ hNe.two_dvd]
  refine ⟨c.length, fun i => f (c.getVert (i % c.length)), by omega, hNe, fun i => hfadj _ _ ?_, fun i j => ?_,
    fun v => ?_, fun i => ?_⟩
  · have h1 := c.adj_getVert_succ (Nat.mod_lt i hL)
    rcases Nat.lt_or_ge (i % c.length + 1) c.length with h | h
    · rwa [Nat.add_mod i 1, Nat.mod_eq_of_lt (show 1 < c.length by omega), Nat.mod_eq_of_lt h]
    · have h2 : i % c.length + 1 = c.length := by have := Nat.mod_lt i hL; omega
      rw [h2, c.getVert_length] at h1
      rwa [Nat.add_mod i 1, Nat.mod_eq_of_lt (show 1 < c.length by omega), h2, Nat.mod_self, c.getVert_zero]
  · exact ⟨fun h => hinj _ _ (Nat.mod_lt _ hL) (Nat.mod_lt _ hL) (hf h), fun h => by simp only [h]⟩
  · constructor
    · intro hv
      obtain ⟨x, rfl⟩ : ∃ x, f x = v := by
        rcases v with v | v
        · exact ⟨.inl (φ.symm ⟨v, hv⟩), by simp [f]⟩
        · exact ⟨.inr (φ.symm ⟨v - s, hv⟩), by simp [f]⟩
      obtain ⟨i, hi, hil⟩ := (Walk.mem_support_iff_exists_getVert).1 (hc.mem_support x)
      refine ⟨i, congrArg f ?_⟩
      rcases Nat.lt_or_ge i c.length with h | h
      · rwa [Nat.mod_eq_of_lt h]
      · obtain rfl : i = c.length := by omega
        rw [c.getVert_length] at hi
        rw [Nat.mod_self, c.getVert_zero, hi]
    · rintro ⟨i, -, rfl⟩
      rcases c.getVert (i % c.length) with x | x
      · exact (φ x).2
      · change s + (φ x : ZMod n) - s ∈ K
        simp
  · have h1 := hside (i % c.length) (Nat.mod_lt _ hL).le
    simp only [hpar] at h1
    rw [← h1]
    rcases c.getVert (i % c.length) with x | x <;> rfl

end SimpleGraph
