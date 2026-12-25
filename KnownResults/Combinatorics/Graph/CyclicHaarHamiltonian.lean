module

public import KnownResults.Combinatorics.Graph.ArcTransitiveHaar
public import KnownResults.Combinatorics.Graph.DihedralHamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-!
# Connected cyclic Haar graphs modulo a number with at most three prime factors are Hamiltonian

The cyclic Haar graph of a set `S` modulo `n` (`SimpleGraph.cyclicHaar S`) has two copies of
`ZMod n` as vertices, `x` in the first being joined to `y` in the second when `y - x ∈ S`.

* **`SimpleGraph.isHamiltonian_cyclicHaar`**: if `n` has at most three distinct prime factors and
  the graph of `S` is connected, it is Hamiltonian (`SimpleGraph.IsHamiltonian`).
* `SimpleGraph.isHamiltonian_cyclicHaar_of_lt`: so for every `n < 210 = 2 * 3 * 5 * 7`.

**Source.** S. Bonvicini, T. Pisanski and A. Žitnik, "All generalized rose window graphs are
hamiltonian", [arXiv:2504.16205](https://arxiv.org/abs/2504.16205) (v3), Proposition 5.1, p. 17
(for at least four elements in `S`), repeated as Lemma 5.1, p. 16 of their "On the hamiltonian
bicirculants", [arXiv:2510.23420](https://arxiv.org/abs/2510.23420) (v1). The bound 210 for even `n`
is in Theorem 1.2 and the remark after it, p. 3 of the latter. For even `n` the statement also
follows, with no condition on the prime factors, from B. Alspach, C. C. Chen and M. Dean, "Hamilton
paths in Cayley graphs on generalized dihedral groups", Ars Math. Contemp. 3 (2010) 29–47,
Theorem 1.8, p. 31 (not formalized here).

**The proof** is theirs. Three elements `x`, `y`, `z` of `S` are found whose differences generate
`ZMod n` (`CyclicHaar.exists_three`): for each prime `p` dividing `n`, connectedness gives an element
of `S` in another class modulo `p` than a fixed one (`CyclicHaar.exists_cast_ne`); of the four
elements obtained, each prime can spoil at most one triple. The graph of `{x, y, z}` is a spanning
subgraph, and the Cayley graph of a dihedral group by three reflections, so it is Hamiltonian by
B. Alspach and C.-Q. Zhang, Ars Combin. 28 (1989), Theorem 3.1, p. 105
(`DihedralGroup.isHamiltonian_mulCayley_three_reflections`). With four primes the triple may not
exist: `{0, 6, 20, 195}` modulo 210.

What differs: `S` may have any number of elements (two or three are covered as well, by the same
argument), and the case of a repeated element needs no separate treatment.
-/

@[expose] public section

namespace DihedralGroup

variable {n : ℕ} [NeZero n]

/-- **Three reflections generate the dihedral group when their differences generate the
rotations** (`a (c 1 - c 0) + b (c 2 - c 0) = 1`): `sr x * sr y = r (y - x)`, so the rotation by `1`
is in the subgroup, hence every rotation, and every reflection `r (c 0 - k) * sr (c 0)`. -/
theorem closure_three_reflections (c : Fin 3 → ZMod n)
    (h : ∃ a b : ZMod n, a * (c 1 - c 0) + b * (c 2 - c 0) = 1) :
    Subgroup.closure ({sr (c 0), sr (c 1), sr (c 2)} : Set (DihedralGroup n)) = ⊤ := by
  set T := Subgroup.closure ({sr (c 0), sr (c 1), sr (c 2)} : Set (DihedralGroup n))
  let K : AddSubgroup (ZMod n) :=
    { carrier := {d | r d ∈ T}
      add_mem' := fun {a b} ha hb => by
        show r (a + b) ∈ T
        rw [← r_mul_r]; exact T.mul_mem ha hb
      zero_mem' := by show r 0 ∈ T; rw [← one_def]; exact T.one_mem
      neg_mem' := fun {a} ha => by
        show r (-a) ∈ T
        rw [← inv_r]; exact T.inv_mem ha }
  have h0 : sr (c 0) ∈ T := Subgroup.subset_closure (by simp)
  have hd : ∀ i, c i - c 0 ∈ K := fun i => by
    show r (c i - c 0) ∈ T
    rw [← sr_mul_sr]
    exact T.mul_mem h0 (Subgroup.subset_closure (by fin_cases i <;> simp))
  have hmul : ∀ (a : ZMod n) {d}, d ∈ K → a * d ∈ K := fun a d hd => by
    rw [← ZMod.natCast_zmod_val a, ← nsmul_eq_mul]; exact K.nsmul_mem hd _
  have hall : ∀ k : ZMod n, k ∈ K := fun k => by
    obtain ⟨a, b, hab⟩ := h
    simpa [hab] using hmul k (K.add_mem (hmul a (hd 1)) (hmul b (hd 2)))
  rw [eq_top_iff]
  rintro (k | k) -
  · exact hall k
  · have : r (c 0 - k) * sr (c 0) = sr k := by simp
    rw [← this]; exact T.mul_mem (hall _) h0

end DihedralGroup

namespace SimpleGraph

variable {n : ℕ}

theorem cyclicHaar_mono {S T : Set (ZMod n)} (h : S ⊆ T) : cyclicHaar S ≤ cyclicHaar T := by
  rintro (x | x) (y | y) hadj
  · exact hadj
  · exact h hadj
  · exact h hadj
  · exact hadj

namespace CyclicHaar

open DihedralGroup

/-- The cyclic Haar graph of `S` is the Cayley graph of the dihedral group by the reflections
`sr s`, `s ∈ S`: `x` in the first copy is the rotation `r (-x)`, `y` in the second the reflection
`sr y`. -/
def isoMulCayley (S : Set (ZMod n)) :
    cyclicHaar S ≃g mulCayley (sr '' S : Set (DihedralGroup n)) where
  toFun
    | .inl x => r (-x)
    | .inr y => sr y
  invFun
    | r x => .inl (-x)
    | sr y => .inr y
  left_inv := by rintro (x | x) <;> simp
  right_inv := by rintro (x | x) <;> simp
  map_rel_iff' := by
    have key : ∀ x y : ZMod n,
        (mulCayley (sr '' S : Set (DihedralGroup n))).Adj (r (-x)) (sr y) ↔ y - x ∈ S := by
      intro x y
      simp only [mulCayley_adj', ne_eq, reduceCtorEq, not_false_eq_true, true_and,
        Set.exists_mem_image, r_mul_sr, sr_mul_sr, sr.injEq, r.injEq]
      constructor
      · rintro ⟨s, hs, h | h⟩
        · rwa [← h, sub_neg_eq_add, add_sub_cancel_right]
        · rwa [show y - x = s by linear_combination h]
      · exact fun h => ⟨_, h, .inl (by ring)⟩
    rintro (x | x) (y | y)
    · simp [cyclicHaar, mulCayley_adj']
    · exact key x y
    · exact (adj_comm _ _ _).trans (key y x)
    · simp [cyclicHaar, mulCayley_adj']

/-- **In a connected cyclic Haar graph, the set `S` meets two classes modulo each prime factor.** If
all of `S` were in the class of `x`, that class, taken off the second copy, would leave the vertices
of a walk in one class. -/
theorem exists_cast_ne {S : Set (ZMod n)} (hconn : (cyclicHaar S).Connected)
    {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (x : ZMod n) :
    ∃ s ∈ S, (s.cast : ZMod p) ≠ x.cast := by
  by_contra! hall
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let f : ZMod n ⊕ ZMod n → ZMod p := Sum.elim (fun a => a.cast) fun b => b.cast - x.cast
  have key : ∀ a b : ZMod n, b - a ∈ S → (a.cast : ZMod p) = b.cast - x.cast := fun a b h => by
    have := hall _ h
    rw [ZMod.cast_sub hpn] at this
    linear_combination -this
  have hadj : ∀ u v, (cyclicHaar S).Adj u v → f u = f v := by
    rintro (a | a) (b | b) h
    · exact h.elim
    · exact key a b h
    · exact (key b a h).symm
    · exact h.elim
  have hwalk : ∀ u v, (cyclicHaar S).Walk u v → f u = f v := fun u v w => by
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  obtain ⟨w⟩ := hconn.preconnected (.inl 0) (.inl 1)
  have := hwalk _ _ w
  simp [f, ZMod.cast_one hpn] at this

/-- Two residues with no common prime factor with `n` have a combination equal to `1`. -/
theorem exists_combination [NeZero n] {d e : ZMod n}
    (h : ∀ p : ℕ, p.Prime → p ∣ n → ¬((d.cast : ZMod p) = 0 ∧ (e.cast : ZMod p) = 0)) :
    ∃ a b : ZMod n, a * d + b * e = 1 := by
  have hcop : IsCoprime ((Nat.gcd d.val e.val : ℕ) : ℤ) (n : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpn hpg => h p hp hpn ?_)
    have hd := hpg.trans (Nat.gcd_dvd_left _ _)
    have he := hpg.trans (Nat.gcd_dvd_right _ _)
    rw [ZMod.cast_eq_val, ZMod.cast_eq_val]
    exact ⟨(ZMod.natCast_eq_zero_iff _ _).2 hd, (ZMod.natCast_eq_zero_iff _ _).2 he⟩
  obtain ⟨u, v, huv⟩ := hcop
  rw [Nat.gcd_eq_gcd_ab] at huv
  refine ⟨u * (Nat.gcdA d.val e.val : ℤ), u * (Nat.gcdB d.val e.val : ℤ), ?_⟩
  have := congrArg (Int.cast : ℤ → ZMod n) huv
  push_cast [ZMod.natCast_zmod_val, ZMod.natCast_self] at this
  linear_combination this

/-- **Three elements are enough**: when `n` has at most three prime factors and the graph of `S` is
connected, `S` has three elements that are not all in one class modulo any prime factor of `n`. -/
theorem exists_three (hn : 2 ≤ n) (hcard : n.primeFactors.card ≤ 3) {S : Set (ZMod n)}
    (hconn : (cyclicHaar S).Connected) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, ∀ p : ℕ, p.Prime → p ∣ n →
      ¬((y.cast : ZMod p) = x.cast ∧ (z.cast : ZMod p) = x.cast) := by
  obtain ⟨P, hP, hPc⟩ : ∃ P : Finset ℕ, n.primeFactors ⊆ P ∧ P.card = 3 :=
    Infinite.exists_superset_card_eq _ _ hcard
  obtain ⟨p, q, r, -, -, -, rfl⟩ := Finset.card_eq_three.1 hPc
  obtain ⟨o, ho, -⟩ := exists_cast_ne hconn (Nat.minFac_prime (by omega)) n.minFac_dvd 0
  have pick : ∀ p : ℕ, ∃ s ∈ S, p.Prime → p ∣ n → (s.cast : ZMod p) ≠ o.cast := fun p => by
    by_cases h : p.Prime ∧ p ∣ n
    · obtain ⟨s, hs, hne⟩ := exists_cast_ne hconn h.1 h.2 o
      exact ⟨s, hs, fun _ _ => hne⟩
    · exact ⟨o, ho, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  obtain ⟨a, ha, hap⟩ := pick p
  obtain ⟨b, hb, hbq⟩ := pick q
  obtain ⟨c, hc, hcr⟩ := pick r
  have cover : ∀ l : ℕ, l.Prime → l ∣ n → l = p ∨ l = q ∨ l = r := fun l hl hln => by
    simpa using hP (Nat.mem_primeFactors.2 ⟨hl, hln, by omega⟩)
  -- `r` can only spoil `o, a, b`, `q` only `o, a, c` and `p` only `o, b, c`.
  by_cases h1 : r.Prime ∧ r ∣ n ∧ (a.cast : ZMod r) = o.cast ∧ (b.cast : ZMod r) = o.cast
  · by_cases h2 : q.Prime ∧ q ∣ n ∧ (a.cast : ZMod q) = o.cast ∧ (c.cast : ZMod q) = o.cast
    · by_cases h3 : p.Prime ∧ p ∣ n ∧ (b.cast : ZMod p) = o.cast ∧ (c.cast : ZMod p) = o.cast
      · refine ⟨a, ha, b, hb, c, hc, fun l hl hln => ?_⟩
        rcases cover l hl hln with rfl | rfl | rfl
        · exact fun h => hap hl hln (h.1.symm.trans h3.2.2.1)
        · exact fun h => hbq hl hln (h.1.trans h2.2.2.1)
        · exact fun h => hcr hl hln (h.2.trans h1.2.2.1)
      · refine ⟨o, ho, b, hb, c, hc, fun l hl hln => ?_⟩
        rcases cover l hl hln with rfl | rfl | rfl
        · exact fun h => h3 ⟨hl, hln, h⟩
        · exact fun h => hbq hl hln h.1
        · exact fun h => hcr hl hln h.2
    · refine ⟨o, ho, a, ha, c, hc, fun l hl hln => ?_⟩
      rcases cover l hl hln with rfl | rfl | rfl
      · exact fun h => hap hl hln h.1
      · exact fun h => h2 ⟨hl, hln, h⟩
      · exact fun h => hcr hl hln h.2
  · refine ⟨o, ho, a, ha, b, hb, fun l hl hln => ?_⟩
    rcases cover l hl hln with rfl | rfl | rfl
    · exact fun h => hap hl hln h.1
    · exact fun h => hbq hl hln h.2
    · exact fun h => h1 ⟨hl, hln, h⟩

end CyclicHaar

open CyclicHaar DihedralGroup

variable [NeZero n]

/-- **Three offsets whose differences have a combination equal to `1` give a Hamiltonian cycle**
(Alspach and Zhang, Theorem 3.1, p. 105, read on cyclic Haar graphs). The three may repeat. -/
theorem isHamiltonian_cyclicHaar_of_combination (hn : 2 ≤ n) {S : Set (ZMod n)} {x y z : ZMod n}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hcomb : ∃ a b : ZMod n, a * (y - x) + b * (z - x) = 1) : (cyclicHaar S).IsHamiltonian := by
  have hC := isHamiltonian_mulCayley_three_reflections hn ![x, y, z]
    (closure_three_reflections ![x, y, z] hcomb)
  have himg : (sr '' {x, y, z} : Set (DihedralGroup n)) = {sr x, sr y, sr z} := by
    simp [Set.image_insert_eq]
  have hT : (cyclicHaar {x, y, z}).IsHamiltonian := by
    obtain ⟨u, w, hw⟩ := hC (by rw [DihedralGroup.card]; omega)
    have e := (isoMulCayley {x, y, z}).symm
    rw [himg] at e
    exact (hw.map (f := e.toHom) e.bijective).isHamiltonian
  exact hT.mono (cyclicHaar_mono (by simp [Set.insert_subset_iff, hx, hy, hz]))

/-- **A connected cyclic Haar graph modulo a number with at most three prime factors is
Hamiltonian** (Bonvicini, Pisanski and Žitnik, arXiv:2504.16205, Proposition 5.1, p. 17). -/
theorem isHamiltonian_cyclicHaar (hn : 2 ≤ n) (hcard : n.primeFactors.card ≤ 3)
    {S : Set (ZMod n)} (hconn : (cyclicHaar S).Connected) : (cyclicHaar S).IsHamiltonian := by
  obtain ⟨x, hx, y, hy, z, hz, h⟩ := exists_three hn hcard hconn
  refine isHamiltonian_cyclicHaar_of_combination hn hx hy hz
    (exists_combination fun p hp hpn ⟨h1, h2⟩ => h p hp hpn ?_)
  rw [ZMod.cast_sub hpn, sub_eq_zero] at h1 h2
  exact ⟨h1, h2⟩

theorem _root_.Nat.card_primeFactors_le_three_of_lt : ∀ n < 210, n.primeFactors.card ≤ 3 := by
  decide +kernel

/-- **Every connected cyclic Haar graph modulo `n < 210` is Hamiltonian**: 210 is the least number
with four prime factors. -/
theorem isHamiltonian_cyclicHaar_of_lt (hn : 2 ≤ n) (h210 : n < 210) {S : Set (ZMod n)}
    (hconn : (cyclicHaar S).Connected) : (cyclicHaar S).IsHamiltonian :=
  isHamiltonian_cyclicHaar hn (Nat.card_primeFactors_le_three_of_lt n h210) hconn

end SimpleGraph
