module

public import MusicConjectures.Paths.LiftedEvenIndex

/-!
# A step of even order and even index: two tours by one straight zigzag

**`LiftedTours.isHamiltonDecomposableInto_of_straight`**, in any finite commutative group: the steps
`s`, `r`, `t` generate it, `s` has even order and its multiples have even index 8 or more, and `r`,
`-r`, `t`, `-t` are different modulo `s`. Let `g = r + t`, let `D` be the subgroup of `s` and `g`,
and `k` its index. If `k • r - g` with `s`, and `k • t - g` with `s`, give all of `D`, and the tour
of `r` below has an odd shift, the graph of the three steps splits into three Hamilton cycles. No
step needs an odd index.

When no step has odd index, switching squares (`FourNeighbours.lean`, known results) never gives an
odd shift. Here the two colours are exchanged along the zigzag `r`, `t`, `r`, `t`, … through `D`
instead, and no square is switched. The two bundles then have a formula (`runs`): the place `i` is
`(i + 1) • r - (i / k) • g` in one, `i • t - (i / k) • g` in the other. Each makes `k - 1` steps `r`
(or `t`), then one step `-t` (or `-r`).

* `tour_of_surj`: a walk that meets all classes and closes after as many steps is a tour.
* `tour_runs`: the two walks do so under the conditions on `D`.
* `exists_tours_straight`: they share out the edges of `r` and `t`.

The statement is a case of E. E. Westlund, Discrete Math. 331 (2014) 117–132, Theorem 3.4 p. 119;
the proof is ours.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph

universe v

variable {A : Type v} [AddCommGroup A] {s : A}

/-- A walk that meets every class modulo `s` and comes back after `d` steps, the number of classes,
is a tour. -/
theorem tour_of_surj [Finite A] {d : ℕ} (hd : (AddSubgroup.zmultiples s).index = d) {p : ℤ → A}
    {c : ℤ} (shift : ∀ i, p (i + d) = p i + c • s) (surj : ∀ x, ∃ i y : ℤ, x = p i + y • s) :
    Tour s (addOrderOf s) d p c := by
  have d0 : 0 < d := hd ▸ Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  have shift' : ∀ n i : ℤ, cls s (p (i + n * d)) = cls s (p i) := by
    have h1 : ∀ i, cls s (p (i + d)) = cls s (p i) := fun i => (cls_eq.2 ⟨c, shift i⟩).symm
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro i; rw [add_mul, one_mul, ← add_assoc, h1, ih]
    | pred n ih =>
      intro i
      rw [← h1, show i + (-(n : ℤ) - 1) * d + d = i + -(n : ℤ) * d by ring, ih]
  have red : ∀ i : ℤ, cls s (p (i % d)) = cls s (p i) := fun i => by
    rw [← shift' (i / d) (i % d)]; congr 2; exact Int.emod_add_ediv_mul i d
  have nn : ∀ i : ℤ, 0 ≤ i % d ∧ i % d < d := fun i =>
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  let F : Fin d → A ⧸ AddSubgroup.zmultiples s := fun j => cls s (p (j : ℕ))
  have hF : Function.Surjective F := by
    intro x
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨i, y, h⟩ := surj x
    have := nn i
    refine ⟨⟨(i % d).toNat, by omega⟩, ?_⟩
    simp only [F]
    rw [Int.toNat_of_nonneg this.1, red]
    exact cls_eq.2 ⟨y, h⟩
  have hF' : Function.Injective F := ((Nat.bijective_iff_surjective_and_card F).2
    ⟨hF, by rw [Nat.card_fin, ← hd]; rfl⟩).1
  refine ⟨fun y => addOrderOf_dvd_iff_zsmul_eq_zero.symm, shift, surj, fun {i y i' y'} h => ?_⟩
  have h1 : cls s (p i) = cls s (p i') := cls_eq.2 ⟨y - y', by
    simp only [pt] at h; rw [sub_smul, add_sub, h, add_sub_cancel_right]⟩
  rw [← red i, ← red i'] at h1
  have a := nn i
  have b := nn i'
  have h2 := @hF' ⟨(i % d).toNat, by omega⟩ ⟨(i' % d).toNat, by omega⟩ (by
    simp only [F]; rw [Int.toNat_of_nonneg a.1, Int.toNat_of_nonneg b.1, h1])
  have h3 : (i % d).toNat = (i' % d).toNat := congrArg Fin.val h2
  have e : i % d = i' % d := by omega
  have e1 := Int.emod_add_mul_ediv i d
  have e2 := Int.emod_add_mul_ediv i' d
  exact ⟨i / d - i' / d, by linear_combination -e1 + e2 + e⟩

/-- The walk that takes `k - 1` steps `u`, then goes on by `u - g`. -/
def runs (u g : A) (k : ℕ) (i : ℤ) : A := i • u - (i / k) • g

theorem runs_succ {u g : A} {k : ℕ} (hk : 0 < k) (i : ℤ) :
    runs u g k (i + 1) = if (k : ℤ) ∣ i + 1 then runs u g k i + (u - g) else runs u g k i + u := by
  have k0 : (0 : ℤ) < k := by omega
  unfold runs
  split_ifs with h
  · have : (i + 1) / (k : ℤ) = i / k + 1 := by
      obtain ⟨z, hz⟩ := h
      rw [hz, Int.mul_ediv_cancel_left _ k0.ne', show i = (k : ℤ) * (z - 1) + (k - 1) by linarith,
        Int.mul_add_ediv_left _ _ k0.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega)]
      ring
    rw [this]; module
  · have : (i + 1) / (k : ℤ) = i / k := by
      have e := Int.emod_add_mul_ediv i k
      have a := Int.emod_nonneg i k0.ne'
      have b := Int.emod_lt_of_pos i k0
      have : i % k + 1 ≠ k := fun h' => h ⟨i / k + 1, by linarith⟩
      rw [show i + 1 = (i % k + 1) + (k : ℤ) * (i / k) by linarith,
        Int.add_mul_ediv_left _ _ k0.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
    rw [this]; module

/-- The walk is a tour when `k • u - g` and `s` give all of a subgroup `D` of index `k`, modulo
which `u` has order `k`. -/
theorem tour_runs [Finite A] {u g x₀ : A} {D : AddSubgroup A}
    (hD : D = AddSubgroup.closure {s, D.index • u - g}) (hu : ∀ x, ∃ j : ℤ, x - j • u ∈ D) :
    ∃ c : ℤ, Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index
      (fun i => x₀ + runs u g D.index i) c ∧
        (AddSubgroup.zmultiples s).index • u - (AddSubgroup.zmultiples s).relIndex D • g =
          c • s := by
  set k := D.index with hk
  have k0 : 0 < k := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  have ks : (k : ℤ) ≠ 0 := by omega
  have le : AddSubgroup.zmultiples s ≤ D := by
    rw [AddSubgroup.zmultiples_le, hD]; exact AddSubgroup.subset_closure (by simp)
  set n := (AddSubgroup.zmultiples s).relIndex D with hn
  have nk : n * k = (AddSubgroup.zmultiples s).index := AddSubgroup.relIndex_mul_index le
  have mem : k • u - g ∈ D := by
    have : k • u - g ∈ AddSubgroup.closure {s, k • u - g} := AddSubgroup.subset_closure (by simp)
    rwa [← hD] at this
  have kill : n • (k • u - g) ∈ AddSubgroup.zmultiples s := by
    have := AddSubgroup.nsmul_index_mem ((AddSubgroup.zmultiples s).addSubgroupOf D) ⟨_, mem⟩
    exact AddSubgroup.mem_addSubgroupOf.1 this
  obtain ⟨c, hc⟩ := kill
  refine ⟨c, tour_of_surj rfl (fun i => ?_) fun x => ?_, ?_⟩
  rotate_left 2
  · simp only at hc
    rw [hc, ← nk]; module
  · rw [← nk]
    simp only at hc
    rw [add_assoc, hc]
    unfold runs
    rw [show i + ((n * k : ℕ) : ℤ) = i + (n : ℤ) * k by push_cast; ring,
      Int.add_mul_ediv_right _ _ ks]
    module
  · obtain ⟨j, hj⟩ := hu (x - x₀)
    have kD : k • u ∈ D := AddSubgroup.nsmul_index_mem D u
    have hj' : x - x₀ - (j % k) • u ∈ D := by
      have : x - x₀ - (j % k) • u = x - x₀ - j • u + (j / k) • (k • u) := by
        have e : j • u = (j % k) • u + (j / k) • (k • u) := by
          conv_lhs => rw [← Int.emod_add_mul_ediv j k]
          module
        rw [e]; abel
      rw [this]; exact add_mem hj (zsmul_mem kD _)
    rw [hD, AddSubgroup.mem_closure_pair] at hj'
    obtain ⟨y, m, h⟩ := hj'
    have a := Int.emod_nonneg j ks
    have b := Int.emod_lt_of_pos j (show (0 : ℤ) < k by omega)
    refine ⟨j % k + m * k, y, ?_⟩
    unfold runs
    rw [Int.add_mul_ediv_right _ _ ks, Int.ediv_eq_zero_of_lt a b]
    rw [eq_comm, sub_sub, sub_eq_iff_eq_add] at h
    rw [h]; module

/-- `u` has order `k` modulo a subgroup of index `k` that it generates the group with. -/
theorem zsmul_mem_iff [Finite A] {u : A} {D : AddSubgroup A} (hu : ∀ x, ∃ j : ℤ, x - j • u ∈ D)
    (j : ℤ) : j • u ∈ D ↔ (D.index : ℤ) ∣ j := by
  have h1 : AddSubgroup.zmultiples (u : A ⧸ D) = ⊤ := by
    refine AddSubgroup.eq_top_iff' _ |>.2 fun x => ?_
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨j, hj⟩ := hu x
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨j, ?_⟩
    rw [← QuotientAddGroup.mk_zsmul]
    exact QuotientAddGroup.eq.2 (by rwa [neg_add_eq_sub])
  have h2 : addOrderOf (u : A ⧸ D) = D.index := by
    rw [← Nat.card_zmultiples, h1, AddSubgroup.card_top]; rfl
  rw [← h2, addOrderOf_dvd_iff_zsmul_eq_zero, ← QuotientAddGroup.mk_zsmul,
    QuotientAddGroup.eq_zero_iff]

/-- The edges of a tour whose next place is a function of the place. -/
theorem graph_adj_iff {m d : ℕ} {c : ℤ} {p : ℤ → A} (T : Tour s m d p c) (hd : 3 ≤ d) {f : A → A}
    (hf : ∀ x (y : ℤ), f (x + y • s) = f x + y • s) (hp : ∀ i, p (i + 1) = f (p i)) (x w : A) :
    (graph s p).Adj x w ↔ w = f x ∨ x = f w := by
  have next : ∀ i y, pt s p (i + 1) y = f (pt s p i y) := fun i y => by
    simp only [pt]; rw [hf, hp]
  have one : ∀ x, (graph s p).Adj x (f x) := fun x => by
    obtain ⟨i, y, rfl⟩ := T.surj x
    exact (graph_adj T hd).2 (Or.inl (next i y).symm)
  constructor
  · intro h
    obtain ⟨i, y, rfl⟩ := T.surj x
    rcases (graph_adj T hd).1 h with rfl | rfl
    · exact Or.inl (next i y)
    · exact Or.inr (by rw [← next, sub_add_cancel])
  · rintro (rfl | rfl)
    · exact one x
    · exact (one w).symm

/-- **A straight zigzag gives two tours.** Let `g = r + t`, and let `k` be the index of the subgroup
`D` of `s` and `g`. If `k • r - g` with `s`, and `k • t - g` with `s`, give all of `D`, the edges of
`r` and `t` are two bundles of tours, and the shift of the first is known. -/
theorem exists_tours_straight [Finite A] {r t : A} (gen : AddSubgroup.closure {s, r, t} = ⊤)
    (hd : 3 ≤ (AddSubgroup.zmultiples s).index) (r2 : r + r ≠ 0) (t2 : t + t ≠ 0) (h1 : r ≠ t)
    (h2 : r + t ≠ 0) {D : AddSubgroup A} (hD : D = AddSubgroup.closure {s, r + t})
    (hr : r + t ∈ AddSubgroup.closure {s, D.index • r - (r + t)})
    (ht : r + t ∈ AddSubgroup.closure {s, D.index • t - (r + t)}) :
    ∃ p c q c', Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index p c ∧
      Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index q c' ∧
      Disjoint (graph s p) (graph s q) ∧ graph s p ⊔ graph s q = circulantGraph {r, t} ∧
      (AddSubgroup.zmultiples s).index • r - (AddSubgroup.zmultiples s).relIndex D • (r + t) =
        c • s := by
  classical
  have sD : s ∈ D := hD ▸ AddSubgroup.subset_closure (by simp)
  have gD : r + t ∈ D := hD ▸ AddSubgroup.subset_closure (by simp)
  have k0 : 0 < D.index := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  have eq : ∀ {u : A}, r + t ∈ AddSubgroup.closure {s, D.index • u - (r + t)} →
      D = AddSubgroup.closure {s, D.index • u - (r + t)} := by
    intro u h
    apply le_antisymm
    · conv_lhs => rw [hD]
      rw [AddSubgroup.closure_le]
      rintro x (rfl | rfl)
      · exact AddSubgroup.subset_closure (by simp)
      · exact h
    · rw [AddSubgroup.closure_le]
      rintro x (rfl | rfl)
      · exact sD
      · exact sub_mem (AddSubgroup.nsmul_index_mem D u) gD
  have cover : ∀ {u v : A}, u + v = r + t → AddSubgroup.closure {s, u, v} = ⊤ →
      ∀ x, ∃ j : ℤ, x - j • u ∈ D := by
    intro u v huv h x
    have hx : x ∈ AddSubgroup.closure {s, u, v} := h ▸ AddSubgroup.mem_top x
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simpa using sD⟩
      · exact ⟨1, by simp⟩
      · exact ⟨-1, by rw [neg_one_smul, sub_neg_eq_add, add_comm, huv]; exact gD⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨i, hi⟩ := hx
      obtain ⟨j, hj⟩ := hy
      exact ⟨i + j, by rw [add_smul, add_sub_add_comm]; exact add_mem hi hj⟩
    | neg x _ hx =>
      obtain ⟨i, hi⟩ := hx
      exact ⟨-i, by rw [neg_smul, ← neg_sub']; exact neg_mem hi⟩
  have ur := cover rfl gen
  have ut := cover (add_comm t r) (by rwa [Set.pair_comm])
  obtain ⟨c, T, hc⟩ := tour_runs (x₀ := r) (eq hr) ur
  obtain ⟨c', T', -⟩ := tour_runs (x₀ := 0) (eq ht) ut
  have inD : ∀ x (y : ℤ), x + y • s ∈ D ↔ x ∈ D := fun x y =>
    D.add_mem_cancel_right (zsmul_mem sD y)
  let f : A → A := fun x => if x ∈ D then x - t else x + r
  let f' : A → A := fun x => if x + t ∈ D then x - r else x + t
  have G := graph_adj_iff T hd (f := f) (fun x y => by
    simp only [f, inD]; split_ifs <;> abel) fun i => by
      have h3 : r + runs r (r + t) D.index i ∈ D ↔ (D.index : ℤ) ∣ i + 1 := by
        rw [← zsmul_mem_iff ur, show r + runs r (r + t) D.index i =
          (i + 1) • r - (i / D.index) • (r + t) by unfold runs; module]
        rw [sub_eq_add_neg]; exact D.add_mem_cancel_right (neg_mem (zsmul_mem gD _))
      simp only [f, h3]
      rw [runs_succ k0]
      split_ifs <;> abel
  have G' := graph_adj_iff T' hd (f := f') (fun x y => by
    simp only [f', add_right_comm x (y • s) t, inD]; split_ifs <;> abel) fun i => by
      have h3 : 0 + runs t (r + t) D.index i + t ∈ D ↔ (D.index : ℤ) ∣ i + 1 := by
        rw [← zsmul_mem_iff ut, show 0 + runs t (r + t) D.index i + t =
          (i + 1) • t - (i / D.index) • (r + t) by unfold runs; module]
        rw [sub_eq_add_neg]; exact D.add_mem_cancel_right (neg_mem (zsmul_mem gD _))
      simp only [f', h3]
      rw [runs_succ k0]
      split_ifs <;> abel
  refine ⟨_, c, _, c', T, T', ?_, ?_, hc⟩
  · have n1 : ∀ x, f x ≠ f' x := by
      intro x h
      simp only [f, f'] at h
      split_ifs at h
      · exact h1 (sub_right_injective h).symm
      · exact t2 (by
          have := congrArg (· - x + t) h
          rw [show x - t - x + t = 0 by abel, show x + t - x + t = t + t by abel] at this
          exact this.symm)
      · exact r2 (by
          have := congrArg (· - x + r) h
          rwa [show x - r - x + r = 0 by abel, show x + r - x + r = r + r by abel] at this)
      · exact h1 (add_left_cancel h)
    have n2 : ∀ x, x ≠ f' (f x) := by
      intro x h
      by_cases hx : x ∈ D
      · simp only [f, f', ite_eq_left hx, sub_add_cancel] at h
        exact h2 (by
          have := congrArg (x - ·) h
          rw [sub_self, show x - (x - t - r) = r + t by abel] at this
          exact this.symm)
      · have h3 : x + r + t ∉ D := by rwa [add_assoc, D.add_mem_cancel_right gD]
        simp only [f, f', ite_eq_right hx, ite_eq_right h3] at h
        exact h2 (by rwa [add_assoc, left_eq_add] at h)
    refine disjoint_left.2 fun x w hx hw => ?_
    rcases (G x w).1 hx with a | a <;> rcases (G' x w).1 hw with b | b
    · exact n1 x (a.symm.trans b)
    · exact n2 x (by rw [← a]; exact b)
    · exact n2 w (by rw [← a]; exact b)
    · exact n1 w (a.symm.trans b)
  · have r0 : r ≠ 0 := fun h => r2 (by rw [h, add_zero])
    have t0 : t ≠ 0 := fun h => t2 (by rw [h, add_zero])
    have er : ∀ x, x + r = f x ∨ x = f' (x + r) := by
      intro x
      by_cases hx : x ∈ D
      · have h3 : x + r + t ∈ D := by rw [add_assoc]; exact add_mem hx gD
        exact Or.inr (by simp only [f', ite_eq_left h3, add_sub_cancel_right])
      · exact Or.inl (by simp only [f, ite_eq_right hx])
    have et : ∀ x, x + t = f' x ∨ x = f (x + t) := by
      intro x
      by_cases hx : x + t ∈ D
      · exact Or.inr (by simp only [f, ite_eq_left hx, add_sub_cancel_right])
      · exact Or.inl (by simp only [f', ite_eq_right hx])
    have cr : ∀ x, (circulantGraph {r, t}).Adj x (x + r) := fun x => by
      simp [circulantGraph_adj, r0]
    have ct : ∀ x, (circulantGraph {r, t}).Adj x (x + t) := fun x => by
      simp [circulantGraph_adj, t0]
    have down : ∀ {u x : A}, (∀ x, (circulantGraph {r, t}).Adj x (x + u)) →
        (circulantGraph {r, t}).Adj x (x - u) := fun {u x} h => by
      have := (h (x - u)).symm; rwa [sub_add_cancel] at this
    have cf : ∀ x, (circulantGraph {r, t}).Adj x (f x) := fun x => by
      simp only [f]; split_ifs
      · exact down ct
      · exact cr x
    have cf' : ∀ x, (circulantGraph {r, t}).Adj x (f' x) := fun x => by
      simp only [f']; split_ifs
      · exact down cr
      · exact ct x
    have gr : ∀ x, (graph s (fun i => r + runs r (r + t) D.index i) ⊔
        graph s (fun i => 0 + runs t (r + t) D.index i)).Adj x (x + r) := fun x =>
      (er x).imp (fun h => (G _ _).2 (Or.inl h)) fun h => (G' _ _).2 (Or.inr h)
    have gt : ∀ x, (graph s (fun i => r + runs r (r + t) D.index i) ⊔
        graph s (fun i => 0 + runs t (r + t) D.index i)).Adj x (x + t) := fun x =>
      (et x).symm.imp (fun h => (G _ _).2 (Or.inr h)) fun h => (G' _ _).2 (Or.inl h)
    ext x w
    constructor
    · rintro (h | h)
      · rcases (G x w).1 h with rfl | rfl
        · exact cf x
        · exact (cf w).symm
      · rcases (G' x w).1 h with rfl | rfl
        · exact cf' x
        · exact (cf' w).symm
    · intro h
      rw [circulantGraph_adj] at h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, sub_eq_iff_eq_add'] at h
      rcases h.2 with (rfl | rfl) | (rfl | rfl)
      · exact (gr w).symm
      · exact (gt w).symm
      · exact gr x
      · exact gt x

/-- **A step of even order and even index, by a straight zigzag.** -/
theorem isHamiltonDecomposableInto_of_straight [Finite A] {r t : A}
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (hm : addOrderOf s % 2 = 0)
    (hd : (AddSubgroup.zmultiples s).index % 2 = 0) (h8 : 8 ≤ (AddSubgroup.zmultiples s).index)
    (s2 : s + s ≠ 0) (hr : r + r ∉ AddSubgroup.zmultiples s)
    (ht : t + t ∉ AddSubgroup.zmultiples s) (h1 : r - t ∉ AddSubgroup.zmultiples s)
    (h2 : r + t ∉ AddSubgroup.zmultiples s) {D : AddSubgroup A}
    (hD : D = AddSubgroup.closure {s, r + t})
    (kr : r + t ∈ AddSubgroup.closure {s, D.index • r - (r + t)})
    (kt : r + t ∈ AddSubgroup.closure {s, D.index • t - (r + t)}) {z : ℤ}
    (hz : (AddSubgroup.zmultiples s).index • r - (AddSubgroup.zmultiples s).relIndex D • (r + t) =
      z • s) (oz : z % 2 = 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have z0 := zero_mem (AddSubgroup.zmultiples s)
  obtain ⟨p, c, q, c', T, T', dis, hG, hc⟩ := exists_tours_straight gen (by omega)
    (fun h => hr (h ▸ z0)) (fun h => ht (h ▸ z0))
    (fun h => h1 (by rw [h, sub_self]; exact z0)) (fun h => h2 (h ▸ z0)) hD kr kt
  have m4 : 4 ≤ addOrderOf s := by
    have p := addOrderOf_pos s
    have : addOrderOf s ≠ 2 := fun h => s2 (by
      have := addOrderOf_nsmul_eq_zero s; rwa [h, two_nsmul] at this)
    omega
  have oc : c % 2 = 1 := by
    have h3 := (T.order (c - z)).1 (by rw [sub_smul, ← hc, ← hz, sub_self])
    have h4 := (show (2 : ℤ) ∣ addOrderOf s by
      exact_mod_cast Nat.dvd_of_mod_eq_zero hm).trans h3
    omega
  have hA := apart_of_steps dis hG hr ht h1 h2
  rw [circulantGraph_split]
  rcases Int.emod_two_eq_zero_or_one c' with h | h
  · exact isHamiltonDecomposableInto_of_odd_even' T T' hd (by omega) hm m4 oc h dis hA (by rw [hG])
  · exact isHamiltonDecomposableInto_of_two_odd T T' hd h8 (by omega) (gcd_odd (Or.inr oc))
      (gcd_odd (Or.inr h)) dis hA (by rw [hG])

end LiftedTours
