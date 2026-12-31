module

public import MusicConjectures.Paths.AnyLayers
public import MusicConjectures.Paths.TourDirection

/-!
# Closed walks modulo a subgroup

`K` is a subgroup of a commutative group `A`, and a set of steps makes a Hamilton cycle of the
classes modulo `K`. Walked in `A`, the cycle is a closed walk modulo `K`: after one round it is
moved by an element `t` of `K`. Moved by all elements of `K`, its edges are the *lift* of the cycle.
When `K` is the multiples of one step, the lift is a bundle of tours (`LiftedTours.lean`).

* `ClassWalks.Walk`, `ClassWalks.lift`: the walk and its lift.
* **`ClassWalks.exists_walk_of_sep`**: each Hamilton cycle of the classes gives a walk.
* **`ClassWalks.exists_walks`**: two steps give two walks whose lifts share no edge.

To lift Hamilton cycles of a quotient is the method of C. Fan, D. R. Lick and J. Liu,
*Pseudo-cartesian product and hamiltonian decompositions of Cayley graphs on abelian groups*,
Discrete Math. 158 (1996) 49–62, Section 3 pp. 55–61.
-/

@[expose] public section

namespace ClassWalks

open SimpleGraph ColourSwitch

variable {A : Type*} [AddCommGroup A] {K : AddSubgroup A} {t : A} {d : ℕ} {q : ℤ → A}

/-- A closed walk modulo the subgroup `K` that meets each class once in `d` steps, and is then moved
by `t`. -/
structure Walk (K : AddSubgroup A) (d : ℕ) (q : ℤ → A) (t : A) : Prop where
  mem : t ∈ K
  shift : ∀ i, q (i + d) = q i + t
  surj : ∀ x, ∃ i, x - q i ∈ K
  inj : ∀ {i j}, q i - q j ∈ K → (d : ℤ) ∣ i - j

/-- The edges of the walk, moved by all elements of `K`. -/
def lift (K : AddSubgroup A) (q : ℤ → A) : SimpleGraph A :=
  fromRel fun x x' => ∃ i, ∃ k ∈ K, x = q i + k ∧ x' = q (i + 1) + k

namespace Walk

variable (W : Walk K d q t)
include W

theorem shift_mul (n i : ℤ) : q (i + n * d) = q i + n • t := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [add_mul, one_mul, ← add_assoc, W.shift, ih, add_smul, one_smul, add_assoc]
  | pred n ih =>
    have := W.shift (i + (-(n : ℤ) - 1) * d)
    rw [show i + (-(n : ℤ) - 1) * d + d = i + -(n : ℤ) * d by ring, ih] at this
    rw [sub_smul, one_smul, ← add_sub_assoc, this, add_sub_cancel_right]

/-- Two names of a place have the same next places. -/
theorem move {i j : ℤ} {k l : A} (hk : k ∈ K) (hl : l ∈ K) (h : q i + k = q j + l) (a : ℤ) :
    q (i + a) + k = q (j + a) + l := by
  obtain ⟨n, hn⟩ := W.inj (i := i) (j := j) (by
    rw [sub_eq_sub_iff_add_eq_add.2 (h.trans (add_comm _ _))]; exact K.sub_mem hl hk)
  obtain rfl : i = j + n * d := by linarith
  rw [W.shift_mul] at h
  rw [show j + n * d + a = j + a + n * d by ring, W.shift_mul, add_assoc, add_left_cancel_iff]
  rwa [add_assoc, add_left_cancel_iff] at h

theorem exists_place (x : A) : ∃ i, ∃ k ∈ K, x = q i + k :=
  (W.surj x).imp fun i h => ⟨_, h, by abel⟩

theorem ne (hd : 3 ≤ d) {i a : ℤ} {k l : A} (hk : k ∈ K) (hl : l ∈ K) (a0 : a ≠ 0) (h1 : -2 ≤ a)
    (h2 : a ≤ 2) : q (i + a) + k ≠ q i + l := fun h => by
  have := W.inj (i := i + a) (j := i) (by
    rw [sub_eq_sub_iff_add_eq_add.2 (h.trans (add_comm _ _))]; exact K.sub_mem hl hk)
  rw [add_sub_cancel_left] at this
  rcases lt_or_gt_of_ne a0 with h' | h'
  · have := Int.le_of_dvd (by omega) ((Int.dvd_neg).2 this); omega
  · have := Int.le_of_dvd h' this; omega

theorem lift_adj (hd : 3 ≤ d) {i : ℤ} {k x : A} (hk : k ∈ K) :
    (lift K q).Adj (q i + k) x ↔ x = q (i + 1) + k ∨ x = q (i - 1) + k := by
  rw [lift, fromRel_adj]
  constructor
  · rintro ⟨-, ⟨j, l, hl, h, rfl⟩ | ⟨j, l, hl, rfl, h⟩⟩
    · exact Or.inl (W.move hk hl h 1).symm
    · have := W.move hk hl h (-1)
      rw [add_neg_cancel_right] at this
      exact Or.inr this.symm
  · rintro (rfl | rfl)
    · exact ⟨(W.ne hd hk hk one_ne_zero (by omega) (by omega)).symm, Or.inl ⟨i, k, hk, rfl, rfl⟩⟩
    · exact ⟨(W.ne hd (a := -1) hk hk (by omega) (by omega) (by omega)).symm,
        Or.inr ⟨i - 1, k, hk, rfl, by rw [sub_add_cancel]⟩⟩

/-- The lift does not change when it is moved by an element of `K`. -/
theorem lift_adj_add (hd : 3 ≤ d) {a x x' : A} (ha : a ∈ K) :
    (lift K q).Adj (x + a) (x' + a) ↔ (lift K q).Adj x x' := by
  obtain ⟨i, k, hk, rfl⟩ := W.exists_place x
  rw [add_assoc, W.lift_adj hd (K.add_mem hk ha), W.lift_adj hd hk, ← add_assoc, ← add_assoc,
    add_left_inj, add_left_inj]

end Walk

/-- **A Hamilton cycle of the classes gives a closed walk modulo `K`**, for any set `U` of steps
with the opposite of each, in different classes, none of them the class of 0. The edges of its lift
are those of `U` whose classes are joined by the cycle. -/
theorem exists_walk_of_sep (hd : 3 ≤ d) (hN : Nat.card (A ⧸ K) = d) {U : Set A}
    (neg : ∀ x ∈ U, -x ∈ U)
    (sep : ∀ {x y : A}, x ∈ U → y ∈ U → (x : A ⧸ K) = y → x = y) (zero : ∀ x ∈ U, (x : A ⧸ K) ≠ 0)
    {C : SimpleGraph (A ⧸ K)}
    (hC : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph
      (circulantGraph ((QuotientAddGroup.mk : A → A ⧸ K) '' U)) C) :
    ∃ q t, Walk K d q t ∧ ∀ x x' : A, (lift K q).Adj x x' ↔
      (circulantGraph U).Adj x x' ∧ C.Adj x x' := by
  obtain ⟨f, N, R⟩ := TourDirection.exists_isRun hC
  have hle : C ≤ circulantGraph ((QuotientAddGroup.mk : A → A ⧸ K) '' U) :=
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1 hC).2.2.1.1
  have cls : ∀ {x y : A}, (x : A ⧸ K) = y ↔ x - y ∈ K := fun {x y} => by
    rw [eq_comm, QuotientAddGroup.eq, neg_add_eq_sub]
  -- the length of the cycle
  obtain rfl : N = d := by
    rw [← hN]
    have b : Function.Bijective fun i : Fin N => f (i + 1) := by
      constructor
      · intro i i' h
        have := R.inj (by omega) (by omega) (by omega) (by omega) h
        exact Fin.ext (by omega)
      · intro x
        obtain ⟨i, h1, h2, h3⟩ := R.surj x
        exact ⟨⟨i - 1, by omega⟩, by simpa [show i - 1 + 1 = i by omega] using h3⟩
    simpa using Nat.card_congr (Equiv.ofBijective _ b)
  have finj : ∀ {i j}, i < N → j < N → f i = f j → i = j := by
    intro i j h1 h2 h
    rcases Nat.eq_zero_or_pos i with rfl | h3 <;> rcases Nat.eq_zero_or_pos j with rfl | h4
    · rfl
    · rw [← R.closed] at h
      have := R.inj (by omega) le_rfl h4 h2.le h; omega
    · rw [← R.closed] at h
      have := R.inj h3 h1.le (by omega) le_rfl h; omega
    · exact R.inj h3 h1.le h4 h2.le h
  -- the steps
  have hδ : ∀ i, ∃ δ, i < N → δ ∈ U ∧ (δ : A ⧸ K) = f (i + 1) - f i := by
    intro i
    by_cases h : i < N
    · have h1 := hle (R.adj.2 ⟨i, h, rfl⟩)
      rw [circulantGraph_adj] at h1
      rcases h1.2 with ⟨u, hu, h2⟩ | ⟨u, hu, h2⟩
      · exact ⟨-u, fun _ => ⟨neg u hu, by rw [← neg_sub, ← h2]; rfl⟩⟩
      · exact ⟨u, fun _ => ⟨hu, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose δ hδ using hδ
  obtain ⟨a₀, ha₀⟩ := QuotientAddGroup.mk_surjective (f 0)
  let P : ℕ → A := fun n => a₀ + ∑ i ∈ Finset.range n, δ i
  have Ps : ∀ n, P (n + 1) = P n + δ n := fun n => by
    simp only [P, Finset.sum_range_succ, add_assoc]
  have Pf : ∀ n ≤ N, (P n : A ⧸ K) = f n := by
    intro n
    induction n with
    | zero => intro _; simpa [P] using ha₀
    | succ n ih =>
      intro hn
      rw [Ps, QuotientAddGroup.mk_add, ih (by omega), (hδ n (by omega)).2]; abel
  have tK : P N - P 0 ∈ K :=
    cls.1 ((Pf N le_rfl).trans (R.closed.trans (Pf 0 (by omega)).symm))
  let q : ℤ → A := fun i => P (i % N).toNat + (i / N) • (P N - P 0)
  have rem : ∀ i : ℤ, (i % N).toNat < N ∧ ((i % N).toNat : ℤ) = i % N := fun i => by
    have h1 := Int.emod_nonneg i (show (N : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos i (show (0 : ℤ) < N by omega)
    omega
  have qf : ∀ i k, k ∈ K → ((q i + k : A) : A ⧸ K) = f (i % N).toNat := fun i k hk => by
    rw [← Pf _ (rem i).1.le, cls]
    simp only [q]
    rw [add_assoc, add_sub_cancel_left]
    exact K.add_mem (K.zsmul_mem tK _) hk
  have qf0 : ∀ i, (q i : A ⧸ K) = f (i % N).toNat := fun i => by simpa using qf i 0 K.zero_mem
  have next : ∀ i, q (i + 1) = q i + δ (i % N).toNat := by
    intro i
    obtain ⟨h1, h2⟩ := rem i
    have h4 := Int.emod_add_mul_ediv i N
    rcases lt_or_ge ((i % N).toNat + 1) N with h5 | h5
    · have e : i + 1 = ((i % N).toNat + 1 : ℕ) + N * (i / N) := by push_cast; linarith
      have e1 : (i + 1) % N = ((i % N).toNat + 1 : ℕ) := by
        rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      have e2 : (i + 1) / N = i / N := by
        conv_lhs => rw [e]
        rw [Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
          zero_add]
      simp only [q]
      rw [e1, e2, Int.toNat_natCast, Ps]; abel
    · have h6 : (i % N).toNat + 1 = N := by omega
      have e : i + 1 = 0 + N * (i / N + 1) := by
        have : i % N = N - 1 := by omega
        linarith
      have e1 : (i + 1) % N = 0 := by rw [e, Int.add_mul_emod_self_left, Int.zero_emod]
      have e2 : (i + 1) / N = i / N + 1 := by
        rw [e, Int.add_mul_ediv_left _ _ (by omega), Int.zero_ediv, zero_add]
      have h7 := Ps (i % N).toNat
      rw [h6] at h7
      simp only [q]
      rw [e1, e2, Int.toNat_zero, add_smul, one_smul, add_right_comm (P (i % N).toNat), ← h7]
      abel
  have W : Walk K N q (P N - P 0) := by
    refine ⟨tK, fun i => ?_, fun x => ?_, fun {i j} h => ?_⟩
    · simp only [q]
      rw [Int.add_emod_right, Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self (by omega),
        add_smul, one_smul, ← add_assoc]
    · obtain ⟨i, h1, h2, h3⟩ := R.surj (x : A ⧸ K)
      rcases eq_or_lt_of_le h2 with rfl | h2
      · refine ⟨0, cls.1 ?_⟩
        rw [qf0, ← h3, R.closed]; simp
      · refine ⟨i, cls.1 ?_⟩
        rw [qf0, ← h3, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
    · have h1 := cls.2 h
      rw [qf0, qf0] at h1
      have h2 := finj (rem i).1 (rem j).1 h1
      have h3 := rem i
      have h4 := rem j
      exact Int.ModEq.dvd (show j % N = i % N by omega)
  refine ⟨q, _, W, ?_⟩
  have inU : ∀ {x x' : A}, (circulantGraph U).Adj x x' → x' - x ∈ U := by
    intro x x' h
    rw [circulantGraph_adj] at h
    exact h.2.elim (fun h => by simpa using neg _ h) id
  have ofU : ∀ {x u : A}, u ∈ U → (circulantGraph U).Adj x (x + u) := by
    intro x u hu
    rw [circulantGraph_adj]
    exact ⟨fun h => zero u hu (by rw [left_eq_add.1 h]; rfl), Or.inr (by simpa using hu)⟩
  have fwd : ∀ i k, k ∈ K → (circulantGraph U).Adj (q i + k) (q (i + 1) + k) ∧
      C.Adj ((q i + k : A) : A ⧸ K) ((q (i + 1) + k : A) : A ⧸ K) := by
    intro i k hk
    obtain ⟨h1, h2⟩ := hδ _ (rem i).1
    have e : q (i + 1) + k = q i + k + δ (i % N).toNat := by rw [next]; abel
    refine ⟨by rw [e]; exact ofU h1, ?_⟩
    rw [e, QuotientAddGroup.mk_add K (q i + k) (δ _), qf i k hk, h2, add_sub_cancel]
    exact R.adj.2 ⟨_, (rem i).1, rfl⟩
  have bwd : ∀ {x x' : A} {j : ℕ}, j < N → (circulantGraph U).Adj x x' → (x : A ⧸ K) = f j →
      (x' : A ⧸ K) = f (j + 1) → (lift K q).Adj x x' := by
    intro x x' j hj h h1 h2
    have ej : ((j : ℤ) % N).toNat = j := by
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
    have hk : x - q j ∈ K := cls.1 (by rw [qf0, ej, h1])
    have ex : x = q j + (x - q j) := by abel
    rw [ex]
    refine (W.lift_adj hd hk).2 (Or.inl ?_)
    have h4 : x' - x = δ j := by
      refine sep (inU h) (hδ j hj).1 ?_
      rw [(hδ j hj).2, ← h1, ← h2]; rfl
    rw [next, ej, ← h4]; abel
  intro x x'
  constructor
  · intro h
    obtain ⟨i, k, hk, rfl⟩ := W.exists_place x
    rcases (W.lift_adj hd hk).1 h with rfl | rfl
    · exact fwd i k hk
    · have := fwd (i - 1) k hk
      rw [sub_add_cancel] at this
      exact ⟨this.1.symm, this.2.symm⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨j, hj, h3⟩ := R.adj.1 h2
    rcases Sym2.eq_iff.1 h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact bwd hj h1 h4 h5
    · exact (bwd hj h1.symm h5 h4).symm

/-- The same for two steps `a` and `b`. -/
theorem exists_walk {a b : A} (hd : 3 ≤ d) (hN : Nat.card (A ⧸ K) = d)
    (st : Steps (a : A ⧸ K) (b : A ⧸ K)) {C : SimpleGraph (A ⧸ K)}
    (hC : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph
      (circulantGraph {(a : A ⧸ K), (b : A ⧸ K)}) C) :
    ∃ q t, Walk K d q t ∧ ∀ x x' : A, (lift K q).Adj x x' ↔
      (circulantGraph {a, b}).Adj x x' ∧ C.Adj x x' := by
  let U : Set A := {a, -a, b, -b}
  have sep : ∀ {x y : A}, x ∈ U → y ∈ U → (x : A ⧸ K) = y → x = y := by
    have a1 : (a : A ⧸ K) ≠ (-a : A) := fun h => st.left (eq_neg_iff_add_eq_zero.1 h)
    have a2 : (b : A ⧸ K) ≠ (-b : A) := fun h => st.right (eq_neg_iff_add_eq_zero.1 h)
    have a3 : (a : A ⧸ K) ≠ b := st.ne
    have a4 : (a : A ⧸ K) ≠ (-b : A) := fun h => st.ne_neg (eq_neg_iff_add_eq_zero.1 h)
    have a5 : ((-a : A) : A ⧸ K) ≠ b := fun h => st.ne_neg (neg_eq_iff_add_eq_zero.1 h)
    have a6 : ((-a : A) : A ⧸ K) ≠ (-b : A) := fun h => st.ne (neg_injective h)
    rintro x y (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) h
    all_goals first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
  have e1 : circulantGraph U = circulantGraph {a, b} := by
    ext x x'
    have h1 : ∀ u : A, x - x' = -u ↔ x' - x = u := fun u => by rw [← neg_sub x' x, neg_inj]
    have h2 : ∀ u : A, x' - x = -u ↔ x - x' = u := fun u => by rw [← neg_sub x x', neg_inj]
    simp only [circulantGraph_adj, U, Set.mem_insert_iff, Set.mem_singleton_iff, h1, h2]
    tauto
  have e2 : circulantGraph ((QuotientAddGroup.mk : A → A ⧸ K) '' U) =
      circulantGraph {(a : A ⧸ K), (b : A ⧸ K)} := by
    ext x x'
    have h1 : ∀ u, x - x' = -u ↔ x' - x = u := fun u => by rw [← neg_sub x' x, neg_inj]
    have h2 : ∀ u, x' - x = -u ↔ x - x' = u := fun u => by rw [← neg_sub x x', neg_inj]
    have e : (QuotientAddGroup.mk : A → A ⧸ K) '' U =
        {(a : A ⧸ K), -(a : A ⧸ K), (b : A ⧸ K), -(b : A ⧸ K)} := by
      simp only [U, Set.image_insert_eq, Set.image_singleton]; rfl
    rw [e]
    simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff, h1, h2]
    tauto
  rw [← e2] at hC
  rw [← e1]
  refine exists_walk_of_sep hd hN ?_ sep ?_ hC
  · rintro x (rfl | rfl | rfl | rfl) <;> simp [U]
  · have z1 : (a : A ⧸ K) ≠ 0 := st.left_ne
    have z2 : (b : A ⧸ K) ≠ 0 := st.symm.left_ne
    rintro x (rfl | rfl | rfl | rfl)
    exacts [z1, fun h => z1 (neg_eq_zero.1 h), z2, fun h => z2 (neg_eq_zero.1 h)]

/-- **Two Hamilton cycles modulo `K` give two walks.** -/
theorem exists_walks_of_cycles {a b : A} (hd : 3 ≤ d) (hN : Nat.card (A ⧸ K) = d)
    (st : Steps (a : A ⧸ K) (b : A ⧸ K)) {C C' : SimpleGraph (A ⧸ K)}
    (hC : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph
      (circulantGraph {(a : A ⧸ K), (b : A ⧸ K)}) C)
    (hC' : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph
      (circulantGraph {(a : A ⧸ K), (b : A ⧸ K)}) C')
    (hD : Disjoint C C') (hS : C ⊔ C' = circulantGraph {(a : A ⧸ K), (b : A ⧸ K)}) :
    ∃ q t q' t', Walk K d q t ∧ Walk K d q' t' ∧
      (∀ x x' : A, (lift K q).Adj x x' ↔ (circulantGraph {a, b}).Adj x x' ∧ C.Adj x x') ∧
      (∀ x x' : A, (lift K q').Adj x x' ↔ (circulantGraph {a, b}).Adj x x' ∧ C'.Adj x x') ∧
      Disjoint (lift K q) (lift K q') ∧ lift K q ⊔ lift K q' = circulantGraph {a, b} := by
  obtain ⟨q, t, W, G₁⟩ := exists_walk hd hN st hC
  obtain ⟨q', t', W', G₂⟩ := exists_walk hd hN st hC'
  refine ⟨q, t, q', t', W, W', G₁, G₂, ?_, ?_⟩
  · rw [disjoint_left] at hD ⊢
    intro x x' h h'
    exact hD _ _ ((G₁ x x').1 h).2 ((G₂ x x').1 h').2
  · ext x x'
    rw [sup_adj, G₁, G₂, ← and_or_left, ← sup_adj, hS]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rw [circulantGraph_adj] at h ⊢
    have h3 : ∀ {x x' : A}, x - x' ∈ ({a, b} : Set A) →
        (x : A ⧸ K) - x' ∈ ({(a : A ⧸ K), (b : A ⧸ K)} : Set _) := by
      rintro x x' (h | h)
      · exact Or.inl (congrArg QuotientAddGroup.mk h)
      · exact Or.inr (congrArg QuotientAddGroup.mk h)
    have h4 := h.2.imp h3 h3
    refine ⟨fun h5 => ?_, h4⟩
    have z1 : (a : A ⧸ K) ≠ 0 := st.left_ne
    have z2 : (b : A ⧸ K) ≠ 0 := st.symm.left_ne
    rw [h5, sub_self] at h4
    rcases h4 with (h | h) | (h | h)
    exacts [z1 h.symm, z2 h.symm, z1 h.symm, z2 h.symm]

/-- **One step gives one walk**, if its class generates the quotient. -/
theorem walk_multiples [Finite A] {u : A} (top : AddSubgroup.zmultiples (u : A ⧸ K) = ⊤) :
    Walk K K.index (fun i => i • u) ((K.index : ℤ) • u) := by
  have ord : addOrderOf (u : A ⧸ K) = K.index := by
    rw [← Nat.card_zmultiples, top, AddSubgroup.card_top]; rfl
  have zero : ∀ i : ℤ, i • u ∈ K ↔ (K.index : ℤ) ∣ i := by
    intro i
    rw [← ord, addOrderOf_dvd_iff_zsmul_eq_zero, ← QuotientAddGroup.eq_zero_iff]; rfl
  exact
    { mem := (zero _).2 (dvd_refl _)
      shift := fun i => add_smul _ _ _
      surj := fun x => by
        obtain ⟨i, hi⟩ : (x : A ⧸ K) ∈ AddSubgroup.zmultiples (u : A ⧸ K) := by rw [top]; trivial
        refine ⟨i, (QuotientAddGroup.eq_zero_iff _).1 ?_⟩
        change (x : A ⧸ K) - i • (u : A ⧸ K) = 0
        simp only at hi; rw [hi, sub_self]
      inj := fun {i j} h => by rwa [← sub_smul, zero] at h }

/-- The lift of a walk along one step is the edges of this step. -/
theorem lift_multiples {u : A} (u0 : u ≠ 0) (hd : 3 ≤ d) (W : Walk K d (fun i => i • u) t) :
    lift K (fun i => i • u) = circulantGraph {u} := by
  ext x x'
  obtain ⟨i, k, hk, rfl⟩ := W.exists_place x
  rw [W.lift_adj hd hk, circulantGraph_adj]
  simp only [add_smul, sub_smul, one_smul, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨fun h => u0 (by simpa [add_right_comm] using h.symm), Or.inr (by abel)⟩
    · refine ⟨fun h => u0 ?_, Or.inl (by abel)⟩
      rwa [add_left_inj, eq_comm, sub_eq_self] at h
  · rintro ⟨-, h | h⟩
    · exact Or.inr (by rw [sub_add_eq_add_sub, sub_eq_iff_eq_add.1 h, add_sub_cancel_left])
    · exact Or.inl (by rw [sub_eq_iff_eq_add.1 h]; abel)

/-- **Two steps give two walks.** The classes of `a` and `b` generate the quotient by `K`, and
neither `2 a` nor `2 b` is in `K`: the edges of `a` and `b` are the lifts of two walks. -/
theorem exists_walks [Finite A] {a b : A}
    (gen : AddSubgroup.closure {(a : A ⧸ K), (b : A ⧸ K)} = ⊤) (h3 : 3 ≤ K.index)
    (ha : a + a ∉ K) (hb : b + b ∉ K) (h1 : a ≠ b) (h2 : a + b ≠ 0) :
    ∃ q t q' t', Walk K K.index q t ∧ Walk K K.index q' t' ∧
      Disjoint (lift K q) (lift K q') ∧ lift K q ⊔ lift K q' = circulantGraph {a, b} := by
  have twice : ∀ {x : A}, x + x ∉ K → (x : A ⧸ K) + x ≠ 0 :=
    fun h h' => h ((QuotientAddGroup.eq_zero_iff _).1 h')
  have a0 : a ≠ 0 := fun h => ha (by simp [h, K.zero_mem])
  have b0 : b ≠ 0 := fun h => hb (by simp [h, K.zero_mem])
  by_cases e : (a : A ⧸ K) = b ∨ (a : A ⧸ K) = -b
  · -- `a` and `b` go round the same tour of classes
    have key : ∀ {u : A}, (u : A ⧸ K) = a ∨ (u : A ⧸ K) = -a →
        AddSubgroup.zmultiples (u : A ⧸ K) = ⊤ := by
      intro u hu
      rw [← gen]
      refine le_antisymm (AddSubgroup.zmultiples_le.2 ?_) ((AddSubgroup.closure_le _).2 ?_)
      · rcases hu with h | h <;> rw [h]
        · exact AddSubgroup.subset_closure (by simp)
        · exact neg_mem (AddSubgroup.subset_closure (by simp))
      · have hr' : (a : A ⧸ K) ∈ AddSubgroup.zmultiples (u : A ⧸ K) := by
          rcases hu with h | h
          · rw [← h]; exact AddSubgroup.mem_zmultiples _
          · rw [← neg_neg (a : A ⧸ K), ← h]; exact neg_mem (AddSubgroup.mem_zmultiples _)
        rintro x (rfl | rfl)
        · exact hr'
        · rcases e with h | h
          · rw [← h]; exact hr'
          · rw [← neg_neg (b : A ⧸ K), ← h]; exact neg_mem hr'
    have W := walk_multiples (key (u := a) (Or.inl rfl))
    have W' := walk_multiples (key (u := b) (e.imp Eq.symm fun h => by rw [h, neg_neg]))
    refine ⟨_, _, _, _, W, W', ?_, ?_⟩ <;> rw [lift_multiples a0 h3 W, lift_multiples b0 h3 W']
    · rw [disjoint_left]
      intro x x' h h'
      rw [circulantGraph_adj] at h h'
      simp only [Set.mem_singleton_iff] at h h'
      have h2' : b + a ≠ 0 := by rwa [add_comm]
      rcases h.2 with h | h <;> rcases h'.2 with h' | h'
      · exact h1 (h.symm.trans h')
      · exact h2 (by rw [← h, ← h']; abel)
      · exact h2 (by rw [← h, ← h']; abel)
      · exact h1 (h.symm.trans h')
    · ext x y
      simp only [sup_adj, circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
  · push Not at e
    have st : Steps (a : A ⧸ K) (b : A ⧸ K) := ⟨twice ha, twice hb, e.1, fun h =>
      e.2 (eq_neg_iff_add_eq_zero.2 h)⟩
    obtain ⟨C, hC, hD, hS⟩ := LayerStages.exists_two_cycles st gen
    obtain ⟨q, t, q', t', W, W', -, -, h⟩ := exists_walks_of_cycles h3 rfl st
      (hC false) (hC true) hD hS
    exact ⟨q, t, q', t', W, W', h⟩

end ClassWalks
