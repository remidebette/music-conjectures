module

public import KnownResults.Combinatorics.Graph.BicirculantOneSpoke
public import KnownResults.Combinatorics.Graph.IGraphHamiltonian

/-!
# Connected bicirculants are Hamiltonian

A regular graph on two copies of the integers modulo `m`, kept by the rotation of both copies at once, is a
**bicirculant**. The conjecture of S. Bonvicini, T. Pisanski and A. Žitnik says that a connected one of degree 2 or more
has a Hamilton cycle, unless it is a generalized Petersen graph `G(m, 2)` with `m ≡ 5 (mod 6)`.

* `SimpleGraph.petersenTwo`: the graph `G(m, 2)`.
* **`SimpleGraph.exists_isHamiltonianCycle_of_rotation`**: the conjecture. It is stated for any graph on `ZMod m × Fin
  2`, as in the problem [arxiv-2504.16205](https://lefttosolve.com/p/arxiv-2504.16205) of Left to Solve.

**Source.** S. Bonvicini, T. Pisanski and A. Žitnik, "All generalized rose window graphs are hamiltonian", preprint,
[arXiv:2504.16205](https://arxiv.org/abs/2504.16205) (v3), Conjecture 1, p. 2.
-/

@[expose] public section

namespace SimpleGraph

open scoped Pointwise

/-- The generalized Petersen graph `G(m, 2)`: a rim (index 0), spokes, and the step 2 inside (index 1). -/
def petersenTwo (m : ℕ) : SimpleGraph (ZMod m × Fin 2) :=
  SimpleGraph.fromRel fun u v =>
    (u.2 = 0 ∧ v.2 = 0 ∧ v.1 = u.1 + 1) ∨ (u.2 = 0 ∧ v.2 = 1 ∧ v.1 = u.1) ∨
      (u.2 = 1 ∧ v.2 = 1 ∧ v.1 = u.1 + 2)

variable {m : ℕ}

private def sumEquiv (m : ℕ) : ZMod m ⊕ ZMod m ≃ ZMod m × Fin 2 where
  toFun := Sum.elim (·, 0) (·, 1)
  invFun u := if u.2 = 0 then .inl u.1 else .inr u.1
  left_inv := by rintro (x | x) <;> simp
  right_inv := by
    rintro ⟨x, i⟩
    fin_cases i <;> simp

/-- A graph kept by the rotation, seen as a bicirculant. -/
private def rotationIso (G : SimpleGraph (ZMod m × Fin 2))
    (hG : ∀ c u v, G.Adj u v → G.Adj (u.1 + c, u.2) (v.1 + c, v.2)) :
    bicirculant {x | G.Adj (0, 0) (x, 0)} {x | G.Adj (0, 0) (x, 1)} {x | G.Adj (0, 1) (x, 1)} ≃g G where
  toEquiv := sumEquiv m
  map_rel_iff' := by
    have key : ∀ (i j : Fin 2) x y, G.Adj (0, i) (y - x, j) ↔ G.Adj (x, i) (y, j) := fun i j x y => by
      constructor
      · intro h; simpa using hG x _ _ h
      · intro h; simpa [sub_eq_add_neg] using hG (-x) _ _ h
    rintro (x | x) (y | y)
    · change G.Adj (x, 0) (y, 0) ↔ x ≠ y ∧ (G.Adj (0, 0) (y - x, 0) ∨ G.Adj (0, 0) (x - y, 0))
      rw [key, key, G.adj_comm (y, 0), or_self]
      exact ⟨fun h => ⟨fun e => h.ne (by rw [e]), h⟩, fun h => h.2⟩
    · exact (key 0 1 x y).symm
    · exact (G.adj_comm _ _).trans (key 0 1 y x).symm
    · change G.Adj (x, 1) (y, 1) ↔ x ≠ y ∧ (G.Adj (0, 1) (y - x, 1) ∨ G.Adj (0, 1) (x - y, 1))
      rw [key, key, G.adj_comm (y, 1), or_self]
      exact ⟨fun h => ⟨fun e => h.ne (by rw [e]), h⟩, fun h => h.2⟩

/-- Steps `u` and `2u`, with `u` a unit, give `G(m, 2)`. -/
private theorem nonempty_iso_petersenTwo {u s : ZMod m} (hu : IsUnit u) :
    Nonempty (bicirculant {u, -u} {s} {2 • u, -(2 • u)} ≃g petersenTwo m) := by
  have hinj : ∀ {x y : ZMod m}, x * u = y * u ↔ x = y := hu.mul_left_inj
  have e1 : ∀ {x y : ZMod m}, y * u - x * u = u ↔ y = x + 1 := fun {x y} => by
    rw [← sub_mul, ← hinj (x := y) (y := x + 1), add_mul, one_mul, sub_mul, sub_eq_iff_eq_add']
  have e2 : ∀ {x y : ZMod m}, y * u - x * u = 2 • u ↔ y = x + 2 := fun {x y} => by
    rw [← hinj (x := y) (y := x + 2), add_mul, sub_eq_iff_eq_add', two_nsmul, two_mul]
  have n1 : ∀ {x y : ZMod m}, y * u - x * u = -u ↔ x = y + 1 := fun {x y} => by
    rw [← e1, ← neg_sub, neg_inj]
  have n2 : ∀ {x y : ZMod m}, y * u - x * u = -(2 • u) ↔ x = y + 2 := fun {x y} => by
    rw [← e2, ← neg_sub, neg_inj]
  let f : ZMod m × Fin 2 → ZMod m ⊕ ZMod m := fun v => if v.2 = 0 then .inl (v.1 * u) else .inr (v.1 * u + s)
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x, i⟩ ⟨y, j⟩ h
      fin_cases i <;> fin_cases j <;> simp [f, hinj] at h ⊢ <;> exact h
    · obtain ⟨v, hv⟩ := hu.exists_left_inv
      rintro (x | x)
      · exact ⟨(x * v, 0), by simp [f, mul_assoc, hv]⟩
      · exact ⟨((x - s) * v, 1), by simp [f, mul_assoc, hv]⟩
  refine ⟨(RelIso.symm ⟨Equiv.ofBijective f hf, ?_⟩ : bicirculant {u, -u} {s} {2 • u, -(2 • u)} ≃g petersenTwo m)⟩
  rintro ⟨x, i⟩ ⟨y, j⟩
  fin_cases i <;> fin_cases j
  · change (x * u ≠ y * u ∧ ((y * u - x * u = u ∨ y * u - x * u = -u) ∨ (x * u - y * u = u ∨ x * u - y * u = -u))) ↔ _
    rw [e1, n1, e1, n1, ne_eq, hinj]
    simp [petersenTwo]
    tauto
  · change y * u + s - x * u = s ↔ _
    rw [add_sub_right_comm, add_eq_right, sub_eq_zero, hinj]
    simp [petersenTwo]
  · change x * u + s - y * u = s ↔ _
    rw [add_sub_right_comm, add_eq_right, sub_eq_zero, hinj]
    simp [petersenTwo]
  · change (x * u + s ≠ y * u + s ∧ ((y * u + s - (x * u + s) = 2 • u ∨ y * u + s - (x * u + s) = -(2 • u)) ∨
      (x * u + s - (y * u + s) = 2 • u ∨ x * u + s - (y * u + s) = -(2 • u)))) ↔ _
    rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, e2, n2, e2, n2, ne_eq, add_left_inj, hinj]
    simp [petersenTwo]
    tauto

/-- The two copies exchanged. -/
private def swapIso (R T : Set (ZMod m)) (s : ZMod m) : bicirculant R {s} T ≃g bicirculant T {-s} R where
  toEquiv := Equiv.sumComm _ _
  map_rel_iff' := by
    rintro (x | x) (y | y)
    · exact Iff.rfl
    · change x - y = -s ↔ y - x = s
      rw [← neg_sub, neg_inj]
    · change y - x = -s ↔ x - y = s
      rw [← neg_sub, neg_inj]
    · exact Iff.rfl

/-- **The conjecture on bicirculants**: a connected one of degree 2 or more has a Hamilton cycle, apart from `G(m, 2)`
with `m` congruent to 5 modulo 6. -/
theorem exists_isHamiltonianCycle_of_rotation (m : ℕ) [NeZero m] (G : SimpleGraph (ZMod m × Fin 2))
    (d : ℕ) (hrot : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) (hreg : ∀ v, (G.neighborSet v).ncard = d)
    (hd : 2 ≤ d) (hconn : G.Connected)
    (hex : ¬ ∃ m' : ℕ, ∃ _ : NeZero m', m' % 6 = 5 ∧ Nonempty (G ≃g petersenTwo m')) :
    ∃ (a : ZMod m × Fin 2) (p : G.Walk a a), p.IsHamiltonianCycle := by
  have hG : ∀ c u v, G.Adj u v → G.Adj (u.1 + c, u.2) (v.1 + c, v.2) := by
    have h1 : ∀ k : ℕ, ∀ u v, G.Adj u v → G.Adj (u.1 + (k : ZMod m), u.2) (v.1 + (k : ZMod m), v.2) := fun k => by
      induction k with
      | zero => intro u v h; simpa using h
      | succ k ih => intro u v h; simpa [add_assoc] using hrot _ _ (ih u v h)
    intro c u v h
    simpa using h1 c.val u v h
  let e := rotationIso G hG
  set R := {x | G.Adj (0, 0) (x, 0)} with hRdef
  set S := {x | G.Adj (0, 0) (x, 1)} with hSdef
  set T := {x | G.Adj (0, 1) (x, 1)} with hTdef
  have hsymm : ∀ (i : Fin 2) x, G.Adj (0, i) (x, i) → G.Adj (0, i) (-x, i) := fun i x h => by
    simpa using (hG (-x) _ _ h).symm
  have hR0 : (0 : ZMod m) ∉ R := fun h => G.loopless.irrefl _ h
  have hT0 : (0 : ZMod m) ∉ T := fun h => G.loopless.irrefl _ h
  have hi : ∀ i : Fin 2, Function.Injective fun x : ZMod m => (x, i) := fun i x y h => congrArg Prod.fst h
  have hdis : ∀ A B : Set (ZMod m), Disjoint ((fun x => (x, (0 : Fin 2))) '' A) ((fun x => (x, (1 : Fin 2))) '' B) :=
    fun A B => Set.disjoint_left.2 fun v ⟨x, _, hx⟩ ⟨y, _, hy⟩ => by
      have := congrArg Prod.snd (hx.trans hy.symm)
      simp at this
  have hRS : R.ncard + S.ncard = d := by
    rw [← hreg (0, 0), ← Set.ncard_image_of_injective R (hi 0), ← Set.ncard_image_of_injective S (hi 1),
      ← Set.ncard_union_eq (hdis R S) (Set.toFinite _) (Set.toFinite _)]
    congr 1
    ext ⟨x, i⟩
    fin_cases i <;> simp [R, S]
  have hTS : S.ncard + T.ncard = d := by
    have h1 : S.ncard = (-S).ncard := by
      rw [← Set.image_neg_eq_neg, Set.ncard_image_of_injective S neg_injective]
    have h2 : ∀ x, G.Adj (0, 0) (-x, 1) ↔ G.Adj (0, 1) (x, 0) := fun x =>
      ⟨fun h => by simpa using (hG x _ _ h).symm, fun h => by simpa using (hG (-x) _ _ h).symm⟩
    rw [← hreg (0, 1), h1, ← Set.ncard_image_of_injective (-S) (hi 0), ← Set.ncard_image_of_injective T (hi 1),
      ← Set.ncard_union_eq (hdis (-S) T) (Set.toFinite _) (Set.toFinite _)]
    congr 1
    ext ⟨x, i⟩
    fin_cases i <;> simp [S, T, h2]
  have hconn' : (bicirculant R S T).Connected := e.connected_iff.2 hconn
  have hSne : S.Nonempty := by
    by_contra h
    have hS : ∀ x, ¬ G.Adj (0, 0) (x, 1) := fun x hx => h ⟨x, hx⟩
    have h1 : ∀ u v, (bicirculant R S T).Adj u v → u.isLeft = v.isLeft := by
      rintro (x | x) (y | y) h
      exacts [rfl, absurd h (hS _), absurd h (hS _), rfl]
    have h2 : ∀ u v, (bicirculant R S T).Walk u v → u.isLeft = v.isLeft := by
      intro u v p
      induction p with
      | nil => rfl
      | cons h _ ih => exact (h1 _ _ h).trans ih
    obtain ⟨p⟩ := hconn'.preconnected (.inl 0) (.inr 0)
    simpa using h2 _ _ p
  have hH : (bicirculant R S T).IsHamiltonian := by
    rcases hSne.exists_eq_singleton_or_nontrivial with ⟨s, hs⟩ | hS
    · have hRne : R.Nonempty := by
        refine Set.nonempty_of_ncard_ne_zero ?_
        rw [hs, Set.ncard_singleton] at hRS
        omega
      rw [hs] at hconn' ⊢
      refine isHamiltonian_bicirculant_of_igraph iGraphTheorem (hsymm 0) (hsymm 1) hR0 hT0 (by omega) hRne hconn' ?_
      rintro ⟨a, b, hRa, hTb, hm, h⟩
      let e' : bicirculant R {s} T ≃g G := by rw [← hs]; exact e
      -- the smaller step generates everything
      have hunit : ∀ u : ZMod m, R ∪ T ⊆ AddSubgroup.zmultiples u → IsUnit u := fun u hu => by
        have h1 := diffSpan_sup_eq_top (Set.mem_singleton s) hconn'
        have h2 : HaarPath.diffSpan {s} = ⊥ := by
          rw [eq_bot_iff]
          refine HaarPath.diffSpan_le (r := s) ?_
          rintro x rfl; simp
        rw [h2, bot_sup_eq] at h1
        have h3 : (1 : ZMod m) ∈ AddSubgroup.zmultiples u :=
          (AddSubgroup.closure_le _).2 hu (h1 ▸ AddSubgroup.mem_top 1)
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h3
        exact IsUnit.of_mul_eq_one (k : ZMod m) (by rw [mul_comm, ← zsmul_eq_mul]; exact hk)
      have hpair : ∀ {u v : ZMod m}, (v = 2 • u ∨ v = -(2 • u)) → ({v, -v} : Set (ZMod m)) = {2 • u, -(2 • u)} := by
        rintro u v (rfl | rfl)
        · rfl
        · rw [neg_neg, Set.pair_comm]
      have hsub : ∀ u : ZMod m, ({u, -u} : Set (ZMod m)) ⊆ AddSubgroup.zmultiples u ∧
          ({2 • u, -(2 • u)} : Set (ZMod m)) ⊆ AddSubgroup.zmultiples u := fun u => by
        have h1 := AddSubgroup.mem_zmultiples u
        have h2 := AddSubgroup.nsmul_mem_zmultiples u 2
        constructor <;> rintro x (rfl | rfl)
        exacts [h1, AddSubgroup.neg_mem _ h1, h2, AddSubgroup.neg_mem _ h2]
      rcases h with h | h
      · rw [hpair h] at hTb
        obtain ⟨i⟩ := nonempty_iso_petersenTwo (s := s)
          (hunit a (by rw [hRa, hTb]; exact Set.union_subset (hsub a).1 (hsub a).2))
        rw [hRa, hTb] at e'
        exact hex ⟨m, inferInstance, hm, ⟨e'.symm.trans i⟩⟩
      · rw [hpair h] at hRa
        obtain ⟨i⟩ := nonempty_iso_petersenTwo (s := -s)
          (hunit b (by rw [hRa, hTb]; exact Set.union_subset (hsub b).2 (hsub b).1))
        rw [hRa, hTb] at e'
        exact hex ⟨m, inferInstance, hm, ⟨e'.symm.trans ((swapIso _ _ s).trans i)⟩⟩
    · exact isHamiltonian_bicirculant_of_nontrivial (hsymm 0) (hsymm 1) hR0 hT0 (by omega) hS hconn'
  obtain ⟨a, p, hp⟩ := hH (by rw [Fintype.card_sum, ZMod.card]; omega)
  exact ⟨_, p.map e.toHom, hp.map e.bijective⟩

end SimpleGraph
