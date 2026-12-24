module

public import KnownResults.Combinatorics.Graph.IGraphCoprime

/-!
# Generalized Petersen graphs with a fixed step: a Hamilton cycle from repeating strands

Fix `k` and let `n = q * L + g` grow with `q`. A **strand** is a path of outer notes `(false, z)` and inner notes
`(true, z)` that goes from a note to the same note `L` steps higher; repeated `q` times it runs along nearly the whole
graph. A few strands side by side, followed upwards or downwards, and a few fixed notes that join their ends, give a
Hamilton cycle for all `q` at once.

The proof counts: a closed walk of `2 * n` steps that visits all `2 * n` vertices visits each once. So only the steps,
the number of notes and the covering are checked, on finite data, by the kernel.

* **`SimpleGraph.isHamiltonian_of_strands`**: the Hamilton cycle for all large `n` in one class modulo `L`.
* **`SimpleGraph.isHamiltonian_of_list`**: the Hamilton cycle for one `n`, from the list of its notes.

**Source.** Ours. It is used for cases of the theorem of B. Alspach, "The classification of Hamiltonian generalized
Petersen graphs", *J. Combin. Theory Ser. B* 34 (1983), 293–312.
-/

@[expose] public section

namespace SimpleGraph

section Route

variable {V : Type*} {G : SimpleGraph V}

/-- A walk from `u` to `v` through `m` vertices, counted with repetition, that visits all of `S`. -/
def Route (G : SimpleGraph V) (u v : V) (m : ℕ) (S : Set V) : Prop :=
  ∃ p : G.Walk u v, p.length + 1 = m ∧ ∀ x ∈ S, x ∈ p.support

theorem Route.single (u : V) : Route G u u 1 {u} := ⟨.nil, rfl, by simp⟩

theorem Route.symm {u v : V} {m : ℕ} {S : Set V} (h : Route G u v m S) : Route G v u m S := by
  obtain ⟨p, h1, h2⟩ := h
  exact ⟨p.reverse, by simpa using h1, fun x hx => by simpa using h2 x hx⟩

theorem Route.join {u v w x : V} {m m' : ℕ} {S S' : Set V} (h : Route G u v m S) (hvw : G.Adj v w)
    (h' : Route G w x m' S') : Route G u x (m + m') (S ∪ S') := by
  obtain ⟨p, h1, h2⟩ := h
  obtain ⟨p', h1', h2'⟩ := h'
  refine ⟨p.append (.cons hvw p'), by simp only [Walk.length_append, Walk.length_cons]; omega, fun y hy => ?_⟩
  rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons]
  exact hy.elim (fun h => .inl (h2 y h)) fun h => .inr (.inr (h2' y h))

theorem Route.isHamiltonian [Fintype V] [DecidableEq V] {u v : V} {S : Set V} (h : Route G u v (Fintype.card V) S)
    (hS : ∀ x, x ∈ S)
    (huv : G.Adj v u) (h3 : 3 ≤ Fintype.card V) : G.IsHamiltonian := by
  obtain ⟨p, h1, h2⟩ := h
  refine fun _ => ⟨v, .cons huv p, ?_⟩
  rw [Walk.isHamiltonianCycle_iff_isHamiltonian_tail_and_le_card, Nat.card_eq_fintype_card]
  refine ⟨?_, h3⟩
  have hnodup : p.support.Nodup := by
    rw [← Multiset.coe_nodup, ← Multiset.toFinset_card_eq_card_iff_nodup]
    have : (p.support : Multiset V).toFinset = Finset.univ := by ext x; simp [h2 x (hS x)]
    rw [this, Finset.card_univ, Multiset.coe_card, Walk.length_support, h1]
  have : p.IsHamiltonian := fun x => List.count_eq_one_of_mem hnodup (h2 x (hS x))
  simpa using this

/-- The route along a list. -/
theorem Route.ofList {P : Type*} (φ : P → V) {R : P → P → Prop} (hR : ∀ x y, R x y → G.Adj (φ x) (φ y)) (x : P)
    (l : List P) (h : (x :: l).IsChain R) :
    Route G (φ x) (φ (l.getLastD x)) (l.length + 1) {v | ∃ y ∈ x :: l, φ y = v} := by
  induction l generalizing x with
  | nil =>
    refine ⟨.nil, rfl, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [List.mem_singleton.1 hy]
    exact Walk.start_mem_support _
  | cons y l ih =>
    rw [List.isChain_cons_cons] at h
    have := (Route.single (φ x)).join (hR x y h.1) (ih y h.2)
    rw [List.getLastD_cons]
    obtain ⟨p, h1, h2⟩ := this
    refine ⟨p, by rw [h1, List.length_cons]; omega, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h2 _ (.inl rfl)
    · exact h2 _ (.inr ⟨z, hz, rfl⟩)

end Route

/-- One step in a generalized Petersen graph, on whole numbers: a spoke, or `1` on the outer side, `k` on the inner
side. -/
def Step (k : ℤ) (x y : Bool × ℤ) : Prop :=
  (x.1 ≠ y.1 ∧ x.2 = y.2) ∨
    x.1 = y.1 ∧ (y.2 = x.2 + (bif x.1 then k else 1) ∨ x.2 = y.2 + (bif x.1 then k else 1))

instance (k : ℤ) (x y : Bool × ℤ) : Decidable (Step k x y) := by unfold Step; infer_instance

/-- The same note `w` places higher. -/
def up (w : ℤ) (x : Bool × ℤ) : Bool × ℤ := (x.1, x.2 + w)

theorem Step.up {k : ℤ} {x y : Bool × ℤ} (h : Step k x y) (w : ℤ) : Step k (up w x) (up w y) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, by simp [SimpleGraph.up, h2]⟩
  · refine .inr ⟨h1, ?_⟩
    simp only [SimpleGraph.up]
    omega

variable {n : ℕ}

/-- The vertex at a place. -/
def place (a : ZMod n) (x : Bool × ℤ) : ZMod n ⊕ ZMod n := bif x.1 then .inr (x.2 * a) else .inl (x.2 * a)

theorem place_up (a : ZMod n) (w : ℤ) (x : Bool × ℤ) : place a (up (w * n) x) = place a x := by
  simp [place, up]

theorem place_adj [NeZero n] {a b : ZMod n} (ha : IsUnit a) {k : ℤ} (hb : b = k * a) (h1 : 0 < k) (h2 : k < n)
    (hn : 2 ≤ n) (x y : Bool × ℤ) (h : Step k x y) : (bicirculant {a} {0} {b}).Adj (place a x) (place a y) := by
  have ne : ∀ d : ℤ, 0 < d → d < n → (d : ZMod n) * a ≠ 0 := fun d h3 h4 h5 => by
    rw [ha.mul_left_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at h5
    exact absurd (Int.le_of_dvd h3 h5) (by omega)
  obtain ⟨s, z⟩ := x
  obtain ⟨t, y⟩ := y
  rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · obtain rfl : z = y := h4
    cases s <;> cases t
    · exact absurd rfl h3
    · change (z : ZMod n) * a - z * a = 0; ring
    · change (z : ZMod n) * a - z * a = 0; ring
    · exact absurd rfl h3
  · obtain rfl : s = t := h3
    cases s
    · have := ne 1 one_pos (by omega)
      change (z : ZMod n) * a ≠ y * a ∧ ((y : ZMod n) * a - z * a = a ∨ (z : ZMod n) * a - y * a = a)
      rcases h4 with h4 | h4 <;> simp only [Bool.cond_false] at h4 <;> subst h4 <;> push_cast at this ⊢
      · exact ⟨fun h => this (by linear_combination -h), .inl (by ring)⟩
      · exact ⟨fun h => this (by linear_combination h), .inr (by ring)⟩
    · have := ne k h1 h2
      change (z : ZMod n) * a ≠ y * a ∧ ((y : ZMod n) * a - z * a = b ∨ (z : ZMod n) * a - y * a = b)
      rcases h4 with h4 | h4 <;> simp only [Bool.cond_true] at h4 <;> subst h4 hb <;> push_cast at this ⊢
      · exact ⟨fun h => this (by linear_combination -h), .inl (by ring)⟩
      · exact ⟨fun h => this (by linear_combination h), .inr (by ring)⟩

/-- Every vertex is a place in any window of `n` places. -/
theorem exists_place [NeZero n] {a : ZMod n} (ha : IsUnit a) (A : ℤ) (v : ZMod n ⊕ ZMod n) :
    ∃ s y, A ≤ y ∧ y < A + n ∧ place a (s, y) = v := by
  have hn : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
  have key : ∀ x : ZMod n, ∃ y : ℤ, A ≤ y ∧ y < A + n ∧ (y : ZMod n) * a = x := fun x => by
    obtain ⟨u, rfl⟩ := ha
    refine ⟨A + (((x * (u⁻¹ : (ZMod n)ˣ)).val : ℤ) - A) % n, ?_, ?_, ?_⟩
    · have := Int.emod_nonneg (((x * (u⁻¹ : (ZMod n)ˣ)).val : ℤ) - A) hn.ne'; omega
    · have := Int.emod_lt_of_pos (((x * (u⁻¹ : (ZMod n)ˣ)).val : ℤ) - A) hn; omega
    · rw [Int.emod_def]
      push_cast
      rw [ZMod.natCast_self, ZMod.natCast_zmod_val]
      linear_combination x * Units.inv_mul u
  rcases v with x | x <;> obtain ⟨y, h1, h2, rfl⟩ := key x
  · exact ⟨false, y, h1, h2, rfl⟩
  · exact ⟨true, y, h1, h2, rfl⟩

/-- **One graph.** The notes of a Hamilton cycle in order; `w` counts how many times it goes round. -/
theorem isHamiltonian_of_list [NeZero n] {a b : ZMod n} (ha : IsUnit a) {k : ℤ} (hb : b = k * a) (w : ℤ)
    (x : Bool × ℤ) (l : List (Bool × ℤ)) (h : 0 < k ∧ k < n ∧ 2 ≤ n ∧ l.length + 1 = 2 * n ∧ (x :: l).IsChain (Step k) ∧
      Step k (l.getLastD x) (up (w * n) x) ∧
      ∀ s : Bool, ∀ y < n, ∃ z ∈ x :: l, z.1 = s ∧ z.2 % n = y) : (bicirculant {a} {0} {b}).IsHamiltonian := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hadj := place_adj ha hb h1 h2 h3
  have hc : Fintype.card (ZMod n ⊕ ZMod n) = l.length + 1 := by rw [Fintype.card_sum, ZMod.card]; omega
  have h8 := Route.ofList (place a) hadj x l h5
  rw [← hc] at h8
  refine h8.isHamiltonian (fun v => ?_) (by have := hadj _ _ h6; rwa [place_up] at this) (by rw [hc]; omega)
  obtain ⟨s, y, h9, h10, rfl⟩ := exists_place ha 0 v
  obtain ⟨z, hz, rfl, h12⟩ := h7 s y.toNat (by omega)
  refine ⟨z, hz, ?_⟩
  have h13 : z = up (z.2 / n * n) (z.1, y) := by
    have := Int.emod_add_mul_ediv z.2 n
    ext
    · rfl
    · simp only [up]; rw [mul_comm (z.2 / (n : ℤ))]; omega
  exact (congrArg (place a) h13).trans (place_up a _ _)

/-- A strand `first :: rest`, whether it is followed downwards, and the notes that come after it. -/
structure Strand where
  back : Bool
  first : Bool × ℤ
  rest : List (Bool × ℤ)
  tail : List (Bool × ℤ)

namespace Strand

/-- The last note of one period. -/
def last (T : Strand) : Bool × ℤ := T.rest.getLastD T.first

/-- Where the repeated strand starts, when it is followed in its direction; the top is written from the other end. -/
def start (L g : ℤ) (T : Strand) : Bool × ℤ := bif T.back then up (-L - g) T.last else T.first

/-- Where the repeated strand ends. -/
def stop (L g : ℤ) (T : Strand) : Bool × ℤ := bif T.back then T.first else up (-L - g) T.last

/-- The end of the notes that follow. -/
def finish (L g : ℤ) (T : Strand) : Bool × ℤ := T.tail.getLastD (T.stop L g)

/-- The conditions on one strand. -/
def Good (k L g : ℤ) (T : Strand) : Prop :=
  (T.first :: T.rest).IsChain (Step k) ∧ Step k T.last (up L T.first) ∧ (T.stop L g :: T.tail).IsChain (Step k)

instance (k L g : ℤ) (T : Strand) : Decidable (T.Good k L g) := by unfold Good; infer_instance

/-- The vertices of the strand repeated `q` times. -/
def body (a : ZMod n) (L : ℤ) (q : ℕ) (T : Strand) : Set (ZMod n ⊕ ZMod n) :=
  {v | ∃ y ∈ T.first :: T.rest, ∃ j < q, place a (up (j * L) y) = v}

theorem route_body [NeZero n] {a b : ZMod n} {k L g : ℤ}
    (hadj : ∀ x y, Step k x y → (bicirculant {a} {0} {b}).Adj (place a x) (place a y)) {T : Strand} (hT : T.Good k L g)
    (q : ℕ) : Route (bicirculant {a} {0} {b}) (place a T.first) (place a (up (q * L) T.last))
      ((q + 1) * (T.rest.length + 1)) (T.body a L (q + 1)) := by
  have one : ∀ j : ℕ, Route (bicirculant {a} {0} {b}) (place a (up (j * L) T.first)) (place a (up (j * L) T.last))
      (T.rest.length + 1) {v | ∃ y ∈ T.first :: T.rest, place a (up (j * L) y) = v} := fun j =>
    Route.ofList (fun x => place a (up (j * L) x)) (fun x y h => hadj _ _ (h.up _)) T.first T.rest hT.1
  induction q with
  | zero =>
    obtain ⟨p, h1, h2⟩ := one 0
    have h0 : ∀ x : Bool × ℤ, up ((0 : ℕ) * L) x = x := fun x => by simp [up]
    rw [h0] at p
    have h3 := one 0
    rw [h0 T.first] at h3
    obtain ⟨p, h1, h2⟩ := h3
    refine ⟨p, by omega, ?_⟩
    rintro _ ⟨y, hy, j, hj, rfl⟩
    obtain rfl : j = 0 := by omega
    exact h2 _ ⟨y, hy, rfl⟩
  | succ q ih =>
    have h1 : Step k (up (q * L) T.last) (up ((q + 1 : ℕ) * L) T.first) := by
      have := hT.2.1.up (q * L)
      have h2 : up ((q + 1 : ℕ) * L) T.first = up (q * L) (up L T.first) := by
        simp only [up]; push_cast; ring_nf
      rwa [h2]
    obtain ⟨p, h2, h3⟩ := ih.join (hadj _ _ h1) (one (q + 1))
    refine ⟨p, by rw [h2]; ring, ?_⟩
    rintro _ ⟨y, hy, j, hj, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · exact h3 _ (.inl ⟨y, hy, j, h, rfl⟩)
    · exact h3 _ (.inr ⟨y, hy, rfl⟩)

/-- The vertices of the notes that follow. -/
def tailSet (a : ZMod n) (T : Strand) : Set (ZMod n ⊕ ZMod n) := {v | ∃ y ∈ T.tail, place a y = v}

theorem route [NeZero n] {a b : ZMod n} {k L g : ℤ}
    (hadj : ∀ x y, Step k x y → (bicirculant {a} {0} {b}).Adj (place a x) (place a y)) {T : Strand} (hT : T.Good k L g)
    {q : ℕ} (hq : 0 < q) (hn : (n : ℤ) = q * L + g) :
    Route (bicirculant {a} {0} {b}) (place a (T.start L g)) (place a (T.finish L g))
      (q * (T.rest.length + 1) + T.tail.length) (T.body a L q ∪ T.tailSet a) := by
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have h1 := route_body hadj hT q
  have h2 : place a (up (q * L) T.last) = place a (up (-L - g) T.last) := by
    have h3 : up (q * L) T.last = up (1 * n) (up (-L - g) T.last) := by
      simp only [up, hn]; push_cast; ring_nf
    rw [h3, place_up]
  rw [h2] at h1
  have h3 : Route (bicirculant {a} {0} {b}) (place a (T.start L g)) (place a (T.stop L g))
      ((q + 1) * (T.rest.length + 1)) (T.body a L (q + 1)) := by
    unfold start stop
    cases T.back
    · exact h1
    · exact h1.symm
  have h4 := hT.2.2
  unfold finish tailSet
  cases ht : T.tail with
  | nil =>
    obtain ⟨p, h5, h6⟩ := h3
    exact ⟨p, h5, fun x hx => hx.elim (h6 x) (by simp)⟩
  | cons y l =>
    rw [ht, List.isChain_cons_cons] at h4
    rw [List.getLastD_cons, List.length_cons]
    exact h3.join (hadj _ _ h4.1) (Route.ofList (place a) hadj y l h4.2)

end Strand

/-- A chain of strands. -/
theorem route_strands [NeZero n] {a b : ZMod n} {k L g : ℤ}
    (hadj : ∀ x y, Step k x y → (bicirculant {a} {0} {b}).Adj (place a x) (place a y))
    {q : ℕ} (hq : 0 < q) (hn : (n : ℤ) = q * L + g) (T : Strand) (l : List Strand) (h : ∀ U ∈ T :: l, U.Good k L g)
    (h' : (T :: l).IsChain fun U U' => Step k (U.finish L g) (U'.start L g)) :
    Route (bicirculant {a} {0} {b}) (place a (T.start L g)) (place a ((l.getLastD T).finish L g))
      (q * ((T :: l).map fun U => U.rest.length + 1).sum + ((T :: l).map fun U => U.tail.length).sum)
      {v | ∃ U ∈ T :: l, v ∈ U.body a L q ∪ U.tailSet a} := by
  induction l generalizing T with
  | nil =>
    obtain ⟨p, h1, h2⟩ := T.route hadj (h T (by simp)) hq hn
    refine ⟨p, h1.trans (by simp), ?_⟩
    rintro v ⟨U, hU, hv⟩
    rw [List.mem_singleton.1 hU] at hv
    exact h2 v hv
  | cons U l ih =>
    rw [List.isChain_cons_cons] at h'
    obtain ⟨p, h1, h2⟩ := (T.route hadj (h T (by simp)) hq hn).join (hadj _ _ h'.1)
      (ih U (fun U' hU' => h U' (List.mem_cons_of_mem _ hU')) h'.2)
    rw [List.getLastD_cons]
    refine ⟨p, by rw [h1]; simp only [List.map_cons, List.sum_cons]; ring, ?_⟩
    rintro v ⟨U', hU', hv⟩
    rcases List.mem_cons.1 hU' with rfl | hU'
    · exact h2 v (.inl hv)
    · exact h2 v (.inr ⟨U', hU', hv⟩)

/-- What the kernel checks: the steps, the number of notes, and the covering. In the window of `n` places from `-A`, the
places from `B` on are on strands by their residue modulo `L`; each lower one is a joining note, or on a strand counted
from the bottom, or on one counted from the top, at most `Q` periods away. -/
def StrandsGood (k : ℤ) (L g A B Q : ℕ) (T : Strand) (l : List Strand) : Prop :=
  (∀ U ∈ T :: l, U.Good k L g) ∧ ((T :: l).IsChain fun U U' => Step k (U.finish L g) (U'.start L g)) ∧
  Step k ((l.getLastD T).finish L g) (T.start L g) ∧
  ((T :: l).map fun U => U.rest.length + 1).sum = 2 * L ∧ ((T :: l).map fun U => U.tail.length).sum = 2 * g ∧
  (∀ U ∈ T :: l, ∀ y ∈ U.first :: U.rest, y.2 ≤ B ∧ (g : ℤ) ≤ A + y.2) ∧
  (∀ s : Bool, ∀ r < L, ∃ U ∈ T :: l, ∃ y ∈ U.first :: U.rest, y.1 = s ∧ y.2 % L = r) ∧
  ∀ s : Bool, ∀ i < A + B, (∃ U ∈ T :: l, (s, (i : ℤ) - A) ∈ U.tail) ∨
    ∃ U ∈ T :: l, ∃ y ∈ U.first :: U.rest, y.1 = s ∧
      ∃ j < Q, y.2 + j * L = (i : ℤ) - A ∨ y.2 - (j + 1) * L - g = (i : ℤ) - A

instance (k : ℤ) (L g A B Q : ℕ) (T : Strand) (l : List Strand) : Decidable (StrandsGood k L g A B Q T l) := by
  unfold StrandsGood
  refine @instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_
    (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ ?_)))))) <;> infer_instance

/-- **A Hamilton cycle from repeating strands.** -/
theorem isHamiltonian_of_strands [NeZero n] {a b : ZMod n} (ha : IsUnit a) {k : ℤ} (hb : b = k * a) (h1 : 0 < k)
    (h2 : k < n) (h3 : 2 ≤ n) {L g A B Q : ℕ} (T : Strand) (l : List Strand) (h : StrandsGood k L g A B Q T l)
        (hL : 0 < L)
    {q : ℕ} (hq : 0 < q) (hQ : Q ≤ q) (hn : n = q * L + g) : (bicirculant {a} {0} {b}).IsHamiltonian := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := h
  have hadj := place_adj ha hb h1 h2 h3
  have hn' : (n : ℤ) = q * L + g := by exact_mod_cast hn
  have h4 := route_strands (L := L) (g := g) hadj hq hn' T l c1 c2
  have hc : Fintype.card (ZMod n ⊕ ZMod n) = 2 * n := by rw [Fintype.card_sum, ZMod.card]; omega
  rw [c4, c5, show q * (2 * L) + 2 * g = Fintype.card (ZMod n ⊕ ZMod n) by rw [hc, hn]; ring] at h4
  refine h4.isHamiltonian (fun v => ?_) (hadj _ _ c3) (by omega)
  obtain ⟨s, y, h5, h6, rfl⟩ := exists_place ha (-A) v
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  rcases lt_or_ge y B with h7 | h7
  · have h8 : (((y + A).toNat : ℕ) : ℤ) - A = y := by omega
    rcases c8 s (y + A).toNat (by omega) with ⟨U, hU, h9⟩ | ⟨U, hU, x, hx, rfl, j, hj, h9⟩
    · rw [h8] at h9
      exact ⟨U, hU, .inr ⟨_, h9, rfl⟩⟩
    · rw [h8] at h9
      rcases h9 with h9 | h9
      · exact ⟨U, hU, .inl ⟨x, hx, j, by omega, by rw [← h9]; rfl⟩⟩
      · refine ⟨U, hU, .inl ⟨x, hx, q - (j + 1), by omega, ?_⟩⟩
        have h10 : up ((q - (j + 1) : ℕ) * L) x = up (1 * n) (x.1, y) := by
          rw [Nat.cast_sub (by omega)]
          simp only [up, hn', ← h9]
          push_cast
          ring_nf
        rw [h10, place_up]
  · obtain ⟨U, hU, x, hx, rfl, h9⟩ := c7 s (y % L).toNat (by have := Int.emod_lt_of_pos y hL'; omega)
    have h10 := Int.emod_nonneg y hL'.ne'
    obtain ⟨h11, h12⟩ := c6 U hU x hx
    obtain ⟨j, hj⟩ : (L : ℤ) ∣ y - x.2 := (Int.ModEq.dvd (show x.2 % L = y % L by omega))
    have h13 : 0 ≤ j := by nlinarith
    have h14 : j < q := by nlinarith
    refine ⟨U, hU, .inl ⟨x, hx, j.toNat, by omega, ?_⟩⟩
    have h15 : up ((j.toNat : ℕ) * L) x = (x.1, y) := by
      have : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg h13
      simp only [up, this]
      ext
      · rfl
      · simp only; linarith [mul_comm (L : ℤ) j]
    rw [h15]

end SimpleGraph
