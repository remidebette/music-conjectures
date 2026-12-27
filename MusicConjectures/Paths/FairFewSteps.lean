module

public import MusicConjectures.Paths.FairLineMix
public import MusicConjectures.Paths.FairSquares

/-!
# Fair traversals from Hamiltonian cycles with few steps in the normal subgroup

Gillibert's question (`notes/problems/gillibert-fair-traversal.md`, "A weaker target") for the
non-abelian groups `G` of order `p q`, `q < p` odd primes, with normal subgroup `N` of order `p`.
Let `n ≠ 1` be in `N` and `c` outside it. A Hamiltonian cycle of `mulCayley {n, c}` with at most
`2 p q / (q + 1)` edges of `n`, mixed with the paths that walk the cosets of `N`, uses the classes of
every generating set equally (`FairLineMix.lean`).

* `isCosetCycle_getVert`: a Hamiltonian cycle of `mulCayley S`, as a sequence of elements.
* `IsPQ.cycle_nonpos`: the weight of a Hamiltonian cycle of `mulCayley {n, c}`.
* `fair_order_pq_of_squareTrees`: if for every `r ≠ 1` modulo `p` with `r ^ q = 1` there is a tree of
  squares over all the cosets for `r` or for `r⁻¹` (`IsSquareTree`, `FairSquares.lean`), every
  generating set of `G` has a fair traversal. Such a tree has `(p - 1) / 3` squares
  (`IsSquareTree.card_eq`), so `4 (p - 1) / 3` edges of `n`, few enough for every `q`; and `p` is
  then `1` modulo `3`.

Ours (no source): the statements and the proofs.
-/

@[expose] public section

namespace FairOrderPQ

open Finset FairCayley SimpleGraph

section Cycles

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- **A Hamiltonian cycle of a Cayley graph as a sequence of elements.** -/
theorem isCosetCycle_getVert {S : Set G} {u : G} {P : (mulCayley S).Walk u u}
    (hP : P.IsHamiltonianCycle) :
    IsCosetCycle (steps S) fun i => P.getVert (i % Fintype.card G) := by
  have hlen := hP.length_eq
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  refine ⟨fun i => ?_, fun i => by simp only [Nat.add_mod_right], fun i hi j hj h => ?_⟩
  · have hi := Nat.mod_lt i hpos
    have h1 : P.getVert ((i + 1) % Fintype.card G) = P.getVert (i % Fintype.card G + 1) := by
      rcases Nat.lt_or_ge (i % Fintype.card G + 1) (Fintype.card G) with h | h
      · rw [(div_mod_succ_of_lt hpos h).2]
      · have h2 : i % Fintype.card G + 1 = Fintype.card G := by omega
        rw [(div_mod_succ_of_eq hpos h2).2, h2, ← hlen, Walk.getVert_length, Walk.getVert_zero]
    have h2 := P.adj_getVert_succ (i := i % Fintype.card G) (by rw [hlen]; exact hi)
    rw [h1]
    rw [mulCayley_adj'] at h2
    obtain ⟨h3, g, hg, h4⟩ := h2
    refine ⟨fun h5 => h3 (inv_mul_eq_one.1 h5), ?_⟩
    rcases h4 with h4 | h4
    · left; rw [← h4, inv_mul_cancel_left]; exact hg
    · right; rw [mul_inv_rev, inv_inv, h4, inv_mul_cancel_left]; exact hg
  · simp only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
    exact hP.isCycle.getVert_injOn' (by simp; omega) (by simp; omega) h

/-- A property of the edges of a walk, counted along its vertices. -/
theorem countP_edges {V : Type*} {Gr : SimpleGraph V} {u v : V} (P : Gr.Walk u v) (f : Sym2 V → Prop)
    [DecidablePred f] : P.edges.countP f =
      ∑ i ∈ range P.length, if f s(P.getVert i, P.getVert (i + 1)) then 1 else 0 := by
  induction P with
  | nil => simp
  | cons h P ih =>
    rw [Walk.edges_cons, List.countP_cons, ih, Walk.length_cons, sum_range_succ']
    simp only [decide_eq_true_eq, Walk.getVert_zero, Walk.getVert_cons_succ]
    congr!

end Cycles

section Few

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ}
  {φ : G →* Multiplicative (ZMod q)} [hq : Fact q.Prime]

open Classical in
/-- **The weight of a Hamiltonian cycle** of `mulCayley {n, c}` with `ν` edges of `n`, when every
Hamiltonian path of `mulCayley S` weighs at most `0`. -/
theorem IsPQ.cycle_nonpos (h : IsPQ p q φ) (hp : p.Prime) {S : Finset G} {F : Finset G → ℚ}
    (hno : ∀ w, IsCosetPath (steps (S : Set G)) ⊤ w →
      ∑ c ∈ colours S, (cnt c w (Fintype.card G - 1) : ℚ) * F c ≤ 0)
    {n c : G} (hnS : n ∈ steps (S : Set G)) (hn : φ n = 1) (hcS : c ∈ steps (S : Set G))
    (hc : φ c ≠ 1) {u : G} {P : (mulCayley ({n, c} : Set G)).Walk u u}
    (hP : P.IsHamiltonianCycle) {ν : ℕ}
    (hν : P.edges.countP (fun e => ∃ g, e = s(g, g * n)) = ν) :
    (ν : ℚ) * F {n, n⁻¹} + (p * q - ν : ℚ) * F {c, c⁻¹} ≤ 0 := by
  set N := Fintype.card G with hN
  have hlen : P.length = N := hP.length_eq
  have hcyc := isCosetCycle_getVert hP
  have hsub : steps ({n, c} : Set G) ⊆ steps (S : Set G) := by
    rintro g ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rcases h2 with (rfl | rfl) | (h2 | h2)
    · exact hnS.2
    · exact hcS.2
    · rw [h2]; rw [← inv_inv g, h2]; exact hnS.2.symm
    · rw [h2]; rw [← inv_inv g, h2]; exact hcS.2.symm
  have hcyc' : IsCosetCycle (steps (S : Set G)) fun i => P.getVert (i % N) :=
    ⟨fun i => hsub (hcyc.step i), hcyc.per, hcyc.inj⟩
  -- the edges of `n` are the steps `n` and `n⁻¹`
  have hstep : ∀ a b : G, (∃ g, s(a, b) = s(g, g * n)) ↔ a⁻¹ * b = n ∨ a⁻¹ * b = n⁻¹ := by
    intro a b
    constructor
    · rintro ⟨g, hg⟩
      rcases Sym2.eq_iff.1 hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; group
      · right; group
    · rintro (h1 | h1)
      · exact ⟨a, by rw [← h1, mul_inv_cancel_left]⟩
      · exact ⟨b, by rw [← inv_inv n, ← h1, Sym2.eq_swap]; congr 2; group⟩
  have hcnt : ∀ x : Finset G, (n⁻¹ ∈ x ↔ n ∈ x) → (c⁻¹ ∈ x ↔ c ∈ x) →
      (cnt x (fun i => P.getVert (i % N)) N : ℚ) =
        ν * (if n ∈ x then 1 else 0) + (p * q - ν : ℚ) * (if c ∈ x then 1 else 0) := by
    intro x hnx hcx
    have h1 : (p * q : ℚ) = ∑ _i ∈ range N, 1 := by
      rw [sum_const, card_range, nsmul_one, hN, h.card]; push_cast; rfl
    rw [cnt, ← hν, countP_edges, hlen, h1]
    push_cast
    rw [← sum_sub_distrib, sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.1 hi
    have h2 := hcyc.step i
    have h3 : P.getVert ((i + 1) % N) = P.getVert (i + 1) := by
      rcases Nat.lt_or_ge (i + 1) N with h4 | h4
      · rw [Nat.mod_eq_of_lt h4]
      · rw [show i + 1 = N by omega, Nat.mod_self, ← hlen, Walk.getVert_length, Walk.getVert_zero]
    rw [← hN] at h2
    simp only [Nat.mod_eq_of_lt hi', h3] at h2 ⊢
    simp only [hstep]
    set g := (P.getVert i)⁻¹ * P.getVert (i + 1)
    by_cases hg : g = n ∨ g = n⁻¹
    · have h4 : g ∈ x ↔ n ∈ x := by rcases hg with h5 | h5 <;> rw [h5]; exact hnx
      simp only [hg, h4, ite_true]; ring
    · have h4 : g = c ∨ g = c⁻¹ := by
        rcases h2.2 with (h5 | h5) | (h5 | h5)
        · exact absurd (Or.inl h5) hg
        · exact Or.inl h5
        · exact absurd (Or.inr (by rw [← h5, inv_inv])) hg
        · right; rw [← (h5 : g⁻¹ = c), inv_inv]
      have h5 : g ∈ x ↔ c ∈ x := by rcases h4 with h5 | h5 <;> rw [h5]; exact hcx
      simp only [hg, h5, ite_false]; ring
  by_contra hcon
  have hG1 : 1 < Fintype.card G := by
    rw [h.card]; nlinarith [hp.two_le, hq.1.two_le]
  obtain ⟨w, hw, hpos⟩ := exists_path_of_cycle hcyc' hG1 (colours S) F (by
    rw [sum_colours_two S F n c ν (p * q - ν) _ (pair_mem_colours hnS) (pair_mem_colours hcS)
      fun x hx => hcnt x (inv_mem_colour hx) (inv_mem_colour hx)]
    exact not_le.1 hcon)
  exact absurd hpos (not_lt.2 (hno w hw))

end Few

/-- A tree of `s` squares has `3 s + 1` cosets. -/
theorem IsSquareTree.card_eq {p q : ℕ} {r : ZMod p} {D : Finset (ZMod p)}
    {C : Finset (ZMod p × ZMod q)} {s : ℕ} (h : IsSquareTree r D C s) : D.card = 3 * s + 1 := by
  induction h with
  | coset a => simp
  | square b k D C s _ _ _ disj ih =>
    rw [card_biUnion fun i _ j _ hij => disj hij]
    simp only [ih, Fin.sum_univ_four]
    ring

/-- `ℤ/p` has **a tree of squares over all the cosets** for `r`. -/
def HasSquareTree (p q : ℕ) (r : ZMod p) : Prop :=
  ∃ (D : Finset (ZMod p)) (C : Finset (ZMod p × ZMod q)) (s : ℕ),
    IsSquareTree r D C s ∧ ∀ a, a ∈ D

/-- **Fair traversals from trees of squares.** Let `G` be a non-abelian group of order `p q`, with
`q < p` primes and `q ≠ 2`, and `S` any set that generates `G`. If for every `r ≠ 1` modulo `p` with
`r ^ q = 1` there is a tree of squares over all the cosets, for `r` or for `r⁻¹`, then `mulCayley S`
has a nonempty list of Hamiltonian paths that use every edge the same positive number of times. -/
theorem fair_order_pq_of_squareTrees {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (hq2 : q ≠ 2) (hG : Fintype.card G = p * q)
    (hnc : ¬ ∀ a b : G, a * b = b * a) (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    (htree : ∀ r : ZMod p, r ≠ 1 → r ^ q = 1 → HasSquareTree p q r ∨ HasSquareTree p q r⁻¹) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  have hq' : Fact q.Prime := ⟨hq⟩
  have hp' : Fact p.Prime := ⟨hp⟩
  have hq1 := hq.two_le
  refine fair_order_pq_of_line hp hq hqp hq2 hG hnc S hS fun φ h H hH hSH hout hin =>
    h.fair_of_pairs hp (by omega) hq2 S H hH hSH hout hin fun F hno n c hnS hn hcS hc => ?_
  have hq3 : (3 : ℚ) ≤ q := by exact_mod_cast (lt_of_le_of_ne hq1 hq2.symm : 2 < q)
  have hp1 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  obtain ⟨r, hr1, hrq, hconj⟩ := h.exists_conj hp hn hnS.1 hc
  -- a tree for one of the two directions of `c`
  have key : ∀ {c : G} {r : ZMod p}, c ∈ steps (S : Set G) → φ c ≠ 1 → r ^ q = 1 →
      (∀ (i : ℕ) (y : ZMod p), c ^ i * zpw n y = zpw n (r ^ i * y) * c ^ i) →
      HasSquareTree p q r →
        ∃ α β : ℚ, 0 < β ∧ α * (q - 1) ≤ 2 * β ∧ α * F {n, n⁻¹} + β * F {c, c⁻¹} ≤ 0 := by
    rintro c r hcS hc hrq hconj ⟨D, C, s, hT, hD⟩
    obtain ⟨u, P, hP, hcount⟩ :=
      hT.exists_isHamiltonianCycle h hp hq2 hn hnS.1 hc hrq hconj hD
    have h1 := hT.card_eq
    rw [eq_univ_of_forall hD, card_univ, ZMod.card] at h1
    have h2 : (p : ℚ) = 3 * s + 1 := by exact_mod_cast h1
    refine ⟨_, _, ?_, ?_, h.cycle_nonpos hp hno hnS hn hcS hc hP (by convert hcount)⟩
    · push_cast; nlinarith
    · push_cast; nlinarith
  rcases htree r hr1 hrq with hT | hT
  · exact key hcS hc hrq hconj hT
  · have hr0 : r ≠ 0 := by
      rintro rfl
      rw [zero_pow hq.ne_zero] at hrq
      exact zero_ne_one hrq
    have h1 := key (c := c⁻¹) (r := r⁻¹) ⟨inv_ne_one.2 hcS.1, by rw [inv_inv]; exact hcS.2.symm⟩
      (by rwa [map_inv, Ne, inv_eq_one]) (by rw [inv_pow, hrq, inv_one]) (fun i y => by
        have h2 := hconj i (r⁻¹ ^ i * y)
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr0, one_pow, one_mul] at h2
        rw [inv_pow, inv_mul_eq_iff_eq_mul, ← mul_assoc, h2, mul_inv_cancel_right]) hT
    rwa [inv_inv, pair_comm c⁻¹ c] at h1

end FairOrderPQ
