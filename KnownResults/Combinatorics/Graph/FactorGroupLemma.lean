module

public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Group

/-!
# The Factor Group Lemma for Hamiltonian cycles of Cayley graphs

Let `N` be a normal subgroup of a finite group `G`. If a word of `|G / N|` generators visits
every coset of `N` once and its product generates `N` (so `N` is cyclic), then the word repeated
`|N|` times is a Hamiltonian cycle of the Cayley graph: the `j`-th copy is the first one
translated on the left by the `j`-th power of the product, which runs through `N`.

Source: D. Witte, J. A. Gallian, *A survey: Hamiltonian cycles in Cayley graphs*, Discrete
Mathematics 51 (1984), 293–304, §2.2, p. 294.

* `FactorGroupLemma.lift w L`: the sequence of vertices, for a word given by its partial products
  `w 0 = 1, w 1, …, w L`; its steps (`lift_step`), its period (`lift_add_card`), and that it
  meets no element twice in a period (`lift_injOn`).
* `SimpleGraph.isHamiltonian_mulCayley_of_factorGroup`: the statement for Mathlib's Cayley graph
  `mulCayley S`.

The lemma was not found in Mathlib, Tau Ceti or PaperLib. The proofs in Lean are ours.
-/

@[expose] public section

namespace FactorGroupLemma

variable {G : Type*} [Group G]

/-- The word with partial products `w 0, …, w L`, repeated: the vertex after `k` steps. -/
def lift (w : ℕ → G) (L k : ℕ) : G := w L ^ (k / L) * w (k % L)

theorem lift_zero {w : ℕ → G} (h0 : w 0 = 1) (L : ℕ) : lift w L 0 = 1 := by
  simp [lift, h0]

/-- The steps of the repeated word are those of the word. -/
theorem lift_step {w : ℕ → G} (h0 : w 0 = 1) {L : ℕ} (hL : 0 < L) (k : ℕ) :
    (lift w L k)⁻¹ * lift w L (k + 1) = (w (k % L))⁻¹ * w (k % L + 1) := by
  have hk := Nat.mod_add_div k L
  have hlt := Nat.mod_lt k hL
  rcases Nat.lt_or_ge (k % L + 1) L with h | h
  · have h1 : (k + 1) / L = k / L := by
      rw [← hk, add_right_comm, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt h,
        Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt hlt]
    have h2 : (k + 1) % L = k % L + 1 := by
      conv_lhs => rw [← hk, add_right_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    simp only [lift, h1, h2]
    group
  · have h' : k % L + 1 = L := by omega
    have hk' : k + 1 = L * (k / L + 1) := by rw [Nat.mul_succ]; omega
    have h1 : (k + 1) / L = k / L + 1 := by rw [hk', Nat.mul_div_cancel_left _ hL]
    have h2 : (k + 1) % L = 0 := by rw [hk', Nat.mul_mod_right]
    simp only [lift, h1, h2, h0, h', pow_succ]
    group

variable {N : Subgroup G} {w : ℕ → G}

theorem orderOf_eq_card (hgen : Subgroup.zpowers (w N.index) = N) :
    orderOf (w N.index) = Nat.card N := by
  rw [← Nat.card_zpowers, hgen]

/-- The repeated word is periodic, of period `|G|`. -/
theorem lift_add_card [Finite G] (hgen : Subgroup.zpowers (w N.index) = N) (k : ℕ) :
    lift w N.index (k + Nat.card G) = lift w N.index k := by
  have hL : 0 < N.index := Nat.pos_of_ne_zero N.index_ne_zero_of_finite
  rw [← N.index_mul_card, lift, lift, Nat.add_mul_div_left _ _ hL, Nat.add_mul_mod_self_left,
    pow_add, ← orderOf_eq_card hgen, pow_orderOf_eq_one, mul_one]

/-- The repeated word meets no element twice in a period. -/
theorem lift_injOn [Finite G] [N.Normal]
    (hcos : ∀ i < N.index, ∀ j < N.index, (w i)⁻¹ * w j ∈ N → i = j)
    (hgen : Subgroup.zpowers (w N.index) = N) :
    ∀ i < Nat.card G, ∀ j < Nat.card G, lift w N.index i = lift w N.index j → i = j := by
  have hL : 0 < N.index := Nat.pos_of_ne_zero N.index_ne_zero_of_finite
  intro i hi j hj h
  have hπ : w N.index ∈ N := by
    have := Subgroup.mem_zpowers (w N.index)
    rwa [hgen] at this
  have hmod : i % N.index = j % N.index := by
    refine hcos _ (Nat.mod_lt _ hL) _ (Nat.mod_lt _ hL) ?_
    have h1 : w (i % N.index) * (w (j % N.index))⁻¹ ∈ N := by
      have : w (i % N.index) * (w (j % N.index))⁻¹ =
          (w N.index ^ (i / N.index))⁻¹ * w N.index ^ (j / N.index) := by
        rw [mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq]
        exact h
      rw [this]
      exact N.mul_mem (N.inv_mem (N.pow_mem hπ _)) (N.pow_mem hπ _)
    have h2 := N.inv_mem (Subgroup.Normal.mem_comm ‹_› h1)
    simpa using h2
  have hdiv : i / N.index = j / N.index := by
    simp only [lift, hmod] at h
    refine pow_injOn_Iio_orderOf ?_ ?_ (mul_right_cancel h) <;>
      rw [Set.mem_Iio, orderOf_eq_card hgen, Nat.div_lt_iff_lt_mul hL, N.card_mul_index]
    exacts [hi, hj]
  rw [← Nat.mod_add_div i N.index, ← Nat.mod_add_div j N.index, hmod, hdiv]

end FactorGroupLemma

namespace SimpleGraph

open FactorGroupLemma

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- **The Factor Group Lemma** (Witte and Gallian 1984, §2.2, p. 294). Let `w 0 = 1, w 1, …, w L` be the
partial products of a word in the generators `S` and their inverses, with `L` the index of a
normal subgroup `N`. If `w 0, …, w (L - 1)` lie in different cosets of `N` and `w L` generates
`N`, then the Cayley graph of `S` is Hamiltonian. -/
theorem isHamiltonian_mulCayley_of_factorGroup {S : Set G} {N : Subgroup G} [N.Normal]
    (hG : 3 ≤ Fintype.card G) {w : ℕ → G} (h0 : w 0 = 1)
    (hstep : ∀ i < N.index, (w i)⁻¹ * w (i + 1) ∈ S ∨ ((w i)⁻¹ * w (i + 1))⁻¹ ∈ S)
    (hcos : ∀ i < N.index, ∀ j < N.index, (w i)⁻¹ * w j ∈ N → i = j)
    (hgen : Subgroup.zpowers (w N.index) = N) : (mulCayley S).IsHamiltonian := by
  have hL : 0 < N.index := Nat.pos_of_ne_zero N.index_ne_zero_of_finite
  have hcard : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
  have hinj := lift_injOn hcos hgen
  rw [hcard] at hinj
  have hper := lift_add_card hgen 0
  rw [zero_add, hcard] at hper
  have hadj : ∀ i, i < Fintype.card G →
      (mulCayley S).Adj (lift w N.index i) (lift w N.index (i + 1)) := by
    intro i hi
    rw [mulCayley_adj']
    refine ⟨fun h => ?_, ?_⟩
    · rcases Nat.lt_or_ge (i + 1) (Fintype.card G) with h1 | h1
      · have := hinj i hi (i + 1) h1 h; omega
      · rw [show i + 1 = Fintype.card G by omega, hper] at h
        have := hinj i hi 0 (by omega) h; omega
    · rcases (lift_step h0 hL i) ▸ hstep _ (Nat.mod_lt i hL) with h | h
      · exact ⟨_, h, Or.inl (by group)⟩
      · exact ⟨_, h, Or.inr (by group)⟩
  rw [isHamiltonian_iff_cycleGraph_isContained hG]
  refine ⟨⟨fun i => lift w N.index i, fun {i j} h => ?_⟩,
    fun i j h => Fin.ext (hinj i i.2 j j.2 h)⟩
  wlog hij : i < j
  · exact (this hG h0 hstep hcos hgen hL hcard hinj hper hadj h.symm
      (lt_of_le_of_ne (not_lt.1 hij) h.ne')).symm
  rcases cycleGraph_adj'.mp h with h | h
  · obtain ⟨hi, hj⟩ : i.val = 0 ∧ j.val + 1 = Fintype.card G := by lia [Fin.coe_sub_iff_lt]
    have := hadj j j.2
    rw [hj, hper] at this
    rw [hi]; exact this.symm
  · rw [show j.val = i.val + 1 by lia [Fin.sub_val_of_le]]
    exact hadj i i.2

end SimpleGraph
