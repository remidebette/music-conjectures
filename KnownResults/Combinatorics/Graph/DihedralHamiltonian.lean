module

public import KnownResults.Combinatorics.Graph.BrickHamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Connected cubic Cayley graphs on dihedral groups are Hamiltonian

Formalization of **Theorem 3.1 of Alspach and Zhang (1989)**: every connected cubic Cayley
graph `SimpleGraph.mulCayley (S : Set (DihedralGroup n))` on a finite dihedral group `DihedralGroup n`
with `S` symmetric, `1 ∉ S`, and `|S| = 3` is Hamiltonian (`SimpleGraph.IsHamiltonian`).

Since `S = S⁻¹` has cardinality `3` and does not contain `1`, the number of reflections `sr _`
in `S` is `1`, `2`, or `3` (`|S_r| + |S_sr| = 3`, with `r (-x) = (r x)⁻¹`, `r 0 = 1 ∉ S`, at most
one involution rotation `r x` with `x = -x`, and at least one reflection since reflections must be
generated):

1. **Three reflections** (`S = {sr (c 0), sr (c 1), sr (c 2)}`,
   `DihedralGroup.isHamiltonian_mulCayley_three_reflections`): realized as a brick-product graph
   `B(d, m, q)` (`BrickHamiltonian.exists_brickCycle`) via `m = addOrderOf (c 1 - c 0)` and
   `d = n / m`.
2. **Two rotations and one reflection** (`S = {r a, r (-a), sr b}` with `a ≠ -a`,
   `DihedralGroup.isHamiltonian_mulCayley_two_rot_one_refl`): explicit cycle of length `2n`
   traversing the rotations in `+a` order followed by the reflections in `+a` order.
3. **One involution rotation and two reflections** (`S = {r h, sr a, sr b}` with `h = -h`, `h ≠ 0`,
   `a ≠ b`, `DihedralGroup.isHamiltonian_mulCayley_one_inv_two_refl`): either `b - a` has additive
   order `n` (alternating `sr a` and `sr b`) or `n / 2` (two `(a, b)`-alternating cycles of length `n`
   spliced by two `r h` edges).

## Sources

* B. Alspach and C.-Q. Zhang, "Hamilton cycles in cubic Cayley graphs on dihedral groups",
  *Ars Combinatoria* 28 (1989), 101–108, Theorem 3.1 (p. 105).
* S. Bonvicini, T. Pisanski, and A. Žitnik, "All generalized rose window graphs are hamiltonian",
  [arXiv:2504.16205](https://arxiv.org/abs/2504.16205) (v3), p. 2 (identifying connected cubic
  bicirculants / cyclic Haar graphs with cubic Cayley graphs of dihedral groups).

What differs / is ours: our Mathlib statement on `DihedralGroup n` (`2 ≤ n`,
`DihedralGroup.isHamiltonian_mulCayley_of_card_three`) routes the three-reflection case through
our constructive `BrickHamiltonian.exists_brickCycle`.

## Lean: what exists

* Mathlib provides `SimpleGraph.mulCayley` (`Mathlib/Combinatorics/SimpleGraph/Cayley.lean`)
  and `SimpleGraph.IsHamiltonian` (`Mathlib/Combinatorics/SimpleGraph/Hamiltonian.lean`), with
  no dihedral Cayley Hamiltonicity theorem; Tau Ceti has no Cayley Hamiltonicity theorem.
* PaperLib (Google DeepMind's `formal-papers` v4.36.0, AI-written and agent-reviewed, not
  importable from `KnownResults`) covers finite abelian Cayley graphs only
  (`PaperLib/Combinatorics/SimpleGraph/CayleyHamiltonian.lean`), not dihedral groups.
-/

@[expose] public section

namespace DihedralHamiltonian

open SimpleGraph DihedralGroup

/-! ### Generic helpers for cyclic vertex lists and connected Cayley graphs -/

section Helpers

private def walkOfChainAux {V : Type*} {G : SimpleGraph V} :
    ∀ (L : List V) (u v : V), L.IsChain G.Adj → L.head? = some u → L.getLast? = some v →
      { w : G.Walk u v // w.support = L }
  | [], _, _, _, hu, _ => by simp at hu
  | [a], u, v, _, hu, hv => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    simp only [List.getLast?_singleton, Option.some.injEq] at hv
    subst hu hv
    exact ⟨Walk.nil, rfl⟩
  | a :: b :: rest, u, v, hc, hu, hv => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    have hadj : G.Adj a b := (List.isChain_cons_cons.mp hc).1
    have hrest : (b :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp hc).2
    have hv' : (b :: rest).getLast? = some v := by simpa [List.getLast?_cons_cons] using hv
    have ⟨w, hw⟩ := walkOfChainAux (b :: rest) b v hrest rfl hv'
    exact ⟨Walk.cons hadj w, by simp [Walk.support_cons, hw]⟩

theorem isChain_and_last_of_zip_rotate {α : Type*} (R : α → α → Prop)
    {L : List α} (hne : L ≠ []) (h : ∀ p ∈ L.zip (L.rotate 1), R p.1 p.2) :
    L.IsChain R ∧ R (L.getLast hne) (L.head hne) := by
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
  refine ⟨List.isChain_iff_getElem.mpr fun i hi => ?_, ?_⟩
  · have := h _ (BrickHamiltonian.mem_zip_rotate_iff_exists_getElem.mpr ⟨i, by omega, rfl⟩)
    simpa [Nat.mod_eq_of_lt hi] using this
  · have := h _ (BrickHamiltonian.mem_zip_rotate_iff_exists_getElem.mpr ⟨L.length - 1, by omega, rfl⟩)
    have hm : ((L.length - 1) + 1) % L.length = 0 := by
      rw [Nat.sub_add_cancel hpos, Nat.mod_self]
    simpa [hm, List.head_eq_getElem_zero, List.getLast_eq_getElem] using this

/-- A graph `G` with a cyclic list visiting every vertex once is Hamiltonian. -/
theorem isHamiltonian_of_cyclicList {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : List V) (hnd : L.Nodup) (hlen : L.length = Fintype.card V) (h3 : 3 ≤ L.length)
    (hadj : ∀ p ∈ L.zip (L.rotate 1), G.Adj p.1 p.2) : G.IsHamiltonian := by
  have hne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨hchain, hwrap⟩ := isChain_and_last_of_zip_rotate G.Adj hne hadj
  obtain ⟨w, hw⟩ := walkOfChainAux L (L.head hne) (L.getLast hne) hchain
    (List.head?_eq_some_head hne) (List.getLast?_eq_some_getLast hne)
  let p : G.Walk (L.getLast hne) (L.getLast hne) := Walk.cons hwrap w
  have hw_path : w.IsPath := by rw [Walk.isPath_def, hw]; exact hnd
  have hw_len : w.length = Fintype.card V - 1 := by
    have hsup := w.length_support
    rw [hw, hlen] at hsup
    omega
  have hw_ham : w.IsHamiltonian :=
    Walk.isHamiltonian_iff_isPath_and_length_eq.mpr ⟨hw_path, hw_len⟩
  have hp_ham : p.IsHamiltonianCycle :=
    Walk.isHamiltonianCycle_iff_isHamiltonian_tail_and_le_card.mpr
      ⟨by simpa [p] using hw_ham, by rw [Nat.card_eq_fintype_card]; omega⟩
  exact hp_ham.isHamiltonian

private theorem walk_mem_closure {G : Type*} [Group G] {S : Set G} :
    ∀ {u v : G}, (SimpleGraph.mulCayley S).Walk u v → u⁻¹ * v ∈ Subgroup.closure S
  | _, _, .nil => by simp
  | a, c, .cons (v := b) hadj w => by
    rw [mulCayley_adj] at hadj
    have hab : a⁻¹ * b ∈ Subgroup.closure S := by
      rcases hadj.2 with h | h
      · exact Subgroup.subset_closure h
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure h)
    have hbc := walk_mem_closure w
    have hmul : a⁻¹ * c = (a⁻¹ * b) * (b⁻¹ * c) := by simp [mul_assoc]
    rw [hmul]
    exact Subgroup.mul_mem _ hab hbc

/-- In a connected Cayley graph `SimpleGraph.mulCayley S`, the set `S` generates the group. -/
theorem closure_eq_top_of_connected_mulCayley {G : Type*} [Group G] {S : Set G}
    (hconn : (SimpleGraph.mulCayley S).Connected) : Subgroup.closure S = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨w⟩ := hconn 1 g
  simpa using walk_mem_closure w

private theorem addOrderOf_mul_inj {n : ℕ} [NeZero n] (s : ZMod n) :
    ∀ k₁ k₂ : Fin (addOrderOf s), (k₁.val : ZMod n) * s = (k₂.val : ZMod n) * s → k₁ = k₂ := by
  intro k₁ k₂ heq
  apply Fin.ext
  have hk₁ := k₁.isLt
  have hk₂ := k₂.isLt
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hd : ((k₂.val - k₁.val : ℕ) : ZMod n) * s = 0 := by
      rw [Nat.cast_sub (by omega)]; linear_combination -heq
    have hns : (k₂.val - k₁.val) • s = 0 := by rwa [nsmul_eq_mul]
    have hle := addOrderOf_le_of_nsmul_eq_zero (by omega) hns
    omega
  · have hd : ((k₁.val - k₂.val : ℕ) : ZMod n) * s = 0 := by
      rw [Nat.cast_sub (by omega)]; linear_combination heq
    have hns : (k₁.val - k₂.val) • s = 0 := by rwa [nsmul_eq_mul]
    have hle := addOrderOf_le_of_nsmul_eq_zero (by omega) hns
    omega

end Helpers

/-! ### Type I: Three reflections `{sr (c 0), sr (c 1), sr (c 2)}` -/

section ThreeReflections

private theorem exists_linear_comb_one_of_three_reflections {n : ℕ} [NeZero n]
    (c : Fin 3 → ZMod n)
    (hgen : Subgroup.closure ({sr (c 0), sr (c 1), sr (c 2)} : Set (DihedralGroup n)) = ⊤) :
    ∃ a b : ZMod n, a * (c 1 - c 0) + b * (c 2 - c 0) = 1 := by
  let s := c 1 - c 0
  let t := c 2 - c 0
  let H : Subgroup (DihedralGroup n) :=
    { carrier := {g | match g with
        | r x => ∃ a b : ZMod n, x = a * s + b * t
        | sr x => ∃ a b : ZMod n, x - c 0 = a * s + b * t}
      one_mem' := ⟨0, 0, by simp⟩
      mul_mem' := by
        rintro (x | x) (y | y) ⟨ax, bx, hx⟩ ⟨ay, by_, hy⟩
        · exact ⟨ax + ay, bx + by_, by linear_combination hx + hy⟩
        · exact ⟨ay - ax, by_ - bx, by linear_combination hy - hx⟩
        · exact ⟨ax + ay, bx + by_, by linear_combination hx + hy⟩
        · exact ⟨ay - ax, by_ - bx, by linear_combination hy - hx⟩
      inv_mem' := by
        rintro (x | x) ⟨a, b, hx⟩
        · exact ⟨-a, -b, by linear_combination -hx⟩
        · exact ⟨a, b, hx⟩ }
  have hsub : ({sr (c 0), sr (c 1), sr (c 2)} : Set (DihedralGroup n)) ⊆ H := by
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨0, 0, by simp⟩
    · exact ⟨1, 0, by simp [s]⟩
    · exact ⟨0, 1, by simp [t]⟩
  have htop : H = ⊤ := eq_top_iff.mpr (hgen ▸ (Subgroup.closure_le H).mpr hsub)
  have h1 : (r (1 : ZMod n) : DihedralGroup n) ∈ H := htop ▸ Subgroup.mem_top _
  rcases h1 with ⟨a, b, hab⟩
  exact ⟨a, b, hab.symm⟩

private theorem ring_inj_brick {n d : ℕ} [NeZero n] {s t : ZMod n}
    (hmd : addOrderOf s * d = n) (hst : ∃ a b : ZMod n, a * s + b * t = 1)
    {k k' j j' : ℕ} (hk : k < d) (hk' : k' < d)
    (hj : j < addOrderOf s) (hj' : j' < addOrderOf s)
    (heq : (k : ZMod n) * t + (j : ZMod n) * s = (k' : ZMod n) * t + (j' : ZMod n) * s) :
    k = k' ∧ j = j' := by
  set m := addOrderOf s
  have hms : (m : ZMod n) * s = 0 := by rw [← nsmul_eq_mul]; exact addOrderOf_nsmul_eq_zero s
  have : NeZero m := ⟨by omega⟩
  have : NeZero d := ⟨by omega⟩
  obtain ⟨a, b, hab⟩ := hst
  set K : ℤ := (k : ℤ) - k'
  set J : ℤ := (j : ℤ) - j'
  have hKJ : (K : ZMod n) * t = -(J : ZMod n) * s := by
    simp only [K, J]; push_cast; linear_combination heq
  have hK : (K : ZMod n) = ((K : ZMod n) * a - b * J) * s := by
    calc (K : ZMod n) = (K : ZMod n) * 1 := (mul_one _).symm
      _ = (K : ZMod n) * (a * s + b * t) := by rw [hab]
      _ = (K : ZMod n) * a * s + b * ((K : ZMod n) * t) := by ring
      _ = (K : ZMod n) * a * s + b * (-(J : ZMod n) * s) := by rw [hKJ]
      _ = ((K : ZMod n) * a - b * J) * s := by ring
  have hmK : ((m * K : ℤ) : ZMod n) = 0 := by
    push_cast; rw [hK]; linear_combination ((K : ZMod n) * a - b * J) * hms
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← hmd] at hmK
  push_cast at hmK
  obtain ⟨c, hc⟩ := mul_dvd_mul_iff_left (by omega : (m : ℤ) ≠ 0) |>.mp hmK
  have hk_eq : k = k' := by
    have : K = 0 := by
      by_contra hK0
      have hc0 : c ≠ 0 := fun hc0 => hK0 (by simp [hc, hc0])
      have h1 : (d : ℤ) ≤ |K| := by
        rw [hc, abs_mul, Nat.abs_cast]
        exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hc0)
      have h2 : |K| < d := abs_lt.mpr ⟨by omega, by omega⟩
      omega
    omega
  refine ⟨hk_eq, ?_⟩
  subst hk_eq
  have hj_eq : (j : ZMod n) * s = (j' : ZMod n) * s := by linear_combination heq
  exact congrArg Fin.val (addOrderOf_mul_inj s ⟨j, hj⟩ ⟨j', hj'⟩ hj_eq)

/-- **Type I (Alspach–Zhang):** any connected Cayley graph of `DihedralGroup n` (`2 ≤ n`)
generated by three reflections `sr (c 0)`, `sr (c 1)`, `sr (c 2)` is Hamiltonian. -/
theorem _root_.DihedralGroup.isHamiltonian_mulCayley_three_reflections {n : ℕ} [NeZero n]
    (hn : 2 ≤ n) (c : Fin 3 → ZMod n)
    (hgen : Subgroup.closure ({sr (c 0), sr (c 1), sr (c 2)} : Set (DihedralGroup n)) = ⊤) :
    (SimpleGraph.mulCayley ({sr (c 0), sr (c 1), sr (c 2)} : Set (DihedralGroup n))).IsHamiltonian := by
  set s := c 1 - c 0
  set t := c 2 - c 0
  have hst := exists_linear_comb_one_of_three_reflections c hgen
  set m := addOrderOf s
  set d := n / m
  have hm_pos : 0 < m := addOrderOf_pos s
  have hm_dvd : m ∣ n := by simpa [ZMod.card] using addOrderOf_dvd_card (x := s)
  have hmd : m * d = n := Nat.mul_div_cancel' hm_dvd
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with hd0 | hd
    · rw [hd0, mul_zero] at hmd; omega
    · exact hd
  have hms : (m : ZMod n) * s = 0 := by rw [← nsmul_eq_mul]; exact addOrderOf_nsmul_eq_zero s
  have : NeZero m := ⟨by omega⟩
  have : NeZero d := ⟨by omega⟩
  let φ : Fin d × Fin m → ZMod n := fun p => (p.1.val : ZMod n) * t + (p.2.val : ZMod n) * s
  have hφ_inj : Function.Injective φ := by
    rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ heq
    obtain ⟨hk, hj⟩ := ring_inj_brick hmd hst k₁.isLt k₂.isLt j₁.isLt j₂.isLt heq
    exact Prod.ext (Fin.ext hk) (Fin.ext hj)
  have hφ_surj : Function.Surjective φ :=
    ((Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hφ_inj, by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card, mul_comm,
        hmd]⟩).2
  obtain ⟨⟨k₀, j₀⟩, hk₀j₀⟩ := hφ_surj ((d : ZMod n) * t)
  have hk₀0 : k₀.val = 0 := by
    obtain ⟨a, b, hab⟩ := hst
    have hm_mul : (m : ZMod n) * ((d : ZMod n) * t) =
        (m : ZMod n) * ((k₀.val : ZMod n) * t + (j₀.val : ZMod n) * s) :=
      congrArg ((m : ZMod n) * ·) hk₀j₀.symm
    have hmd0 : (m : ZMod n) * (d : ZMod n) = 0 := by
      rw [← Nat.cast_mul, hmd, ZMod.natCast_self]
    have hmk_t : (m : ZMod n) * (k₀.val : ZMod n) * t = 0 := by
      calc (m : ZMod n) * (k₀.val : ZMod n) * t
          = (m : ZMod n) * ((k₀.val : ZMod n) * t + (j₀.val : ZMod n) * s) -
              (j₀.val : ZMod n) * ((m : ZMod n) * s) := by ring
        _ = ((m : ZMod n) * (d : ZMod n)) * t - (j₀.val : ZMod n) * ((m : ZMod n) * s) := by
            rw [← hm_mul]; ring
        _ = 0 := by rw [hmd0, hms, zero_mul, mul_zero, sub_zero]
    have hmk_1 : ((m * k₀.val : ℕ) : ZMod n) = 0 := by
      push_cast
      calc (m : ZMod n) * (k₀.val : ZMod n)
          = (m : ZMod n) * (k₀.val : ZMod n) * 1 := (mul_one _).symm
        _ = (m : ZMod n) * (k₀.val : ZMod n) * (a * s + b * t) := by rw [hab]
        _ = (k₀.val : ZMod n) * a * ((m : ZMod n) * s) +
              b * ((m : ZMod n) * (k₀.val : ZMod n) * t) := by ring
        _ = 0 := by rw [hms, hmk_t, mul_zero, mul_zero, add_zero]
    have hdvd : n ∣ m * k₀.val := (ZMod.natCast_eq_zero_iff _ _).mp hmk_1
    have hlt : m * k₀.val < m * d := Nat.mul_lt_mul_of_pos_left k₀.isLt hm_pos
    rw [hmd] at hlt
    have hmul0 : m * k₀.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact (Nat.mul_eq_zero.mp hmul0).resolve_left (by omega)
  set q : ZMod m := (j₀.val : ZMod m)
  have hq_val : q.val = j₀.val := ZMod.val_natCast_of_lt j₀.isLt
  have hqt : (d : ZMod n) * t = (q.val : ZMod n) * s := by
    dsimp only [φ] at hk₀j₀
    rw [hk₀0, Nat.cast_zero, zero_mul, zero_add] at hk₀j₀
    rw [hq_val, hk₀j₀]
  let toDihedral : BrickHamiltonian.BrickVertex d m → DihedralGroup n := fun (k, j, b) =>
    let x := (k.val : ZMod n) * t + (j.val : ZMod n) * s
    if b then r (-x) else sr (c 0 + x)
  have htoDihedral_inj : Function.Injective toDihedral := by
    intro ⟨k₁, j₁, b₁⟩ ⟨k₂, j₂, b₂⟩ heq
    cases b₁ <;> cases b₂
    · simp only [toDihedral, ↓reduceIte, Bool.false_eq_true, sr.injEq] at heq
      have heq' : (k₁.val : ZMod n) * t + (j₁.val : ZMod n) * s =
          (k₂.val : ZMod n) * t + (j₂.val : ZMod n) * s := by linear_combination heq
      obtain ⟨hk, hj⟩ := ring_inj_brick hmd hst k₁.isLt k₂.isLt (ZMod.val_lt j₁)
        (ZMod.val_lt j₂) heq'
      exact Prod.ext (Fin.ext hk) (Prod.ext (ZMod.val_injective m hj) rfl)
    · simp [toDihedral] at heq
    · simp [toDihedral] at heq
    · simp only [toDihedral, ↓reduceIte, r.injEq] at heq
      have heq' : (k₁.val : ZMod n) * t + (j₁.val : ZMod n) * s =
          (k₂.val : ZMod n) * t + (j₂.val : ZMod n) * s := by linear_combination -heq
      obtain ⟨hk, hj⟩ := ring_inj_brick hmd hst k₁.isLt k₂.isLt (ZMod.val_lt j₁)
        (ZMod.val_lt j₂) heq'
      exact Prod.ext (Fin.ext hk) (Prod.ext (ZMod.val_injective m hj) rfl)
  have hzadd_mul_s : ∀ x y : ZMod m, (((x + y).val : ℕ) : ZMod n) * s =
      (x.val : ZMod n) * s + (y.val : ZMod n) * s := by
    intro x y
    have hdiv := Nat.div_add_mod (x.val + y.val) m
    have hval : (x + y).val = (x.val + y.val) % m := ZMod.val_add x y
    have hnat : ((x + y).val : ZMod n) + (((x.val + y.val) / m : ℕ) : ZMod n) * (m : ZMod n) =
        (x.val : ZMod n) + (y.val : ZMod n) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, hval, add_comm, mul_comm, hdiv, Nat.cast_add]
    calc (((x + y).val : ℕ) : ZMod n) * s
        = ((x.val : ZMod n) + (y.val : ZMod n) -
            (((x.val + y.val) / m : ℕ) : ZMod n) * (m : ZMod n)) * s := by
          rw [show ((x + y).val : ZMod n) = (x.val : ZMod n) + (y.val : ZMod n) -
            (((x.val + y.val) / m : ℕ) : ZMod n) * (m : ZMod n) by linear_combination hnat]
      _ = (x.val : ZMod n) * s + (y.val : ZMod n) * s := by
          linear_combination -(((x.val + y.val) / m : ℕ) : ZMod n) * hms
  have h1_mul_s : ((1 : ZMod m).val : ZMod n) * s = s := by
    by_cases hm1 : m = 1
    · have hs0 : s = 0 := by simpa [hm1] using hms
      have h10 : (1 : ZMod m) = 0 := by
        have : Subsingleton (ZMod m) := by rw [hm1]; infer_instance
        exact Subsingleton.elim 1 0
      rw [h10, ZMod.val_zero, Nat.cast_zero, zero_mul, hs0]
    · have hgt : 1 < m := by omega
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hgt, Nat.cast_one, one_mul]
  have hstep : ∀ (v : BrickHamiltonian.BrickVertex d m) (i : Fin 3),
      toDihedral (BrickHamiltonian.brickStep d m q v i) = toDihedral v * sr (c i) := by
    intro ⟨k, j, b⟩ i
    have hj_add : (((j + 1 : ZMod m).val : ℕ) : ZMod n) * s = (j.val : ZMod n) * s + s := by
      rw [hzadd_mul_s j 1, h1_mul_s]
    have hj_sub : (((j - 1 : ZMod m).val : ℕ) : ZMod n) * s = (j.val : ZMod n) * s - s := by
      have h := hzadd_mul_s (j - 1) 1
      rw [show j - 1 + 1 = j by ring, h1_mul_s] at h
      linear_combination -h
    have hj_q : (((j + q : ZMod m).val : ℕ) : ZMod n) * s =
        (j.val : ZMod n) * s + (q.val : ZMod n) * s := hzadd_mul_s j q
    have hj_sub_q : (((j - q : ZMod m).val : ℕ) : ZMod n) * s =
        (j.val : ZMod n) * s - (q.val : ZMod n) * s := by
      have h := hzadd_mul_s (j - q) q
      rw [show j - q + q = j by ring] at h
      linear_combination -h
    have hc1 : c 1 = c 0 + s := by dsimp [s]; ring
    have hc2 : c 2 = c 0 + t := by dsimp [t]; ring
    fin_cases i
    · cases b
      · simp [toDihedral, BrickHamiltonian.brickStep]
      · simp [toDihedral, BrickHamiltonian.brickStep]; ring
    · change toDihedral (BrickHamiltonian.brickStep d m q (k, j, b) 1) =
        toDihedral (k, j, b) * sr (c 1)
      cases b
      · dsimp only [toDihedral, BrickHamiltonian.brickStep]
        simp only [hj_sub, ↓reduceIte, Bool.false_eq_true, sr_mul_sr, r.injEq]
        rw [hc1]; ring
      · dsimp only [toDihedral, BrickHamiltonian.brickStep]
        simp only [hj_add, ↓reduceIte, Bool.false_eq_true, r_mul_sr, sr.injEq]
        rw [hc1]; ring
    · change toDihedral (BrickHamiltonian.brickStep d m q (k, j, b) 2) =
        toDihedral (k, j, b) * sr (c 2)
      cases b
      · by_cases hk : 0 < k.val
        · dsimp only [toDihedral, BrickHamiltonian.brickStep]
          simp only [hk, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, sr_mul_sr, r.injEq]
          rw [Nat.cast_sub hk, Nat.cast_one, hc2]; ring
        · have hk0 : k.val = 0 := by omega
          dsimp only [toDihedral, BrickHamiltonian.brickStep]
          simp only [hk0, lt_irrefl, ↓reduceDIte, hj_sub_q, ↓reduceIte, Bool.false_eq_true,
            sr_mul_sr, r.injEq, Nat.cast_zero, zero_mul, zero_add]
          rw [← hqt, Nat.cast_sub hd_pos, Nat.cast_one, hc2]; ring
      · by_cases hk : k.val + 1 < d
        · dsimp only [toDihedral, BrickHamiltonian.brickStep]
          simp only [hk, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, r_mul_sr, sr.injEq,
            Nat.cast_add, Nat.cast_one]
          rw [hc2]; ring
        · have hkd : k.val + 1 = d := by omega
          have hkd' : (k.val : ZMod n) + 1 = (d : ZMod n) := by
            rw [← Nat.cast_one (R := ZMod n), ← Nat.cast_add, hkd]
          dsimp only [toDihedral, BrickHamiltonian.brickStep]
          simp only [hk, ↓reduceDIte, hj_q, Bool.false_eq_true, ↓reduceIte, r_mul_sr, sr.injEq,
            Nat.cast_zero, zero_mul, zero_add]
          rw [← hqt, hc2]
          linear_combination -hkd' * t
  obtain ⟨C⟩ := BrickHamiltonian.exists_brickCycle d m q
  let L : List (DihedralGroup n) := C.entries.map fun e => toDihedral e.1
  refine isHamiltonian_of_cyclicList L ?_ ?_ ?_ ?_
  · rw [show L = (C.entries.map Prod.fst).map toDihedral by simp [L, List.map_map]]
    exact C.nodup.map htoDihedral_inj
  · rw [List.length_map, C.length_eq, DihedralGroup.card]
    calc 2 * d * m = 2 * (m * d) := by ring
      _ = 2 * n := by rw [hmd]
  · rw [List.length_map, C.length_eq]
    calc 3 ≤ 2 * 2 := by omega
      _ ≤ 2 * n := by omega
      _ = 2 * (m * d) := by rw [hmd]
      _ = 2 * d * m := by ring
  · intro p hp
    obtain ⟨idx, hidx, rfl⟩ := BrickHamiltonian.mem_zip_rotate_iff_exists_getElem.mp hp
    simp only [L, List.length_map] at hidx
    have hlen_pos : 0 < C.entries.length := Nat.zero_lt_of_lt hidx
    simp only [L, List.length_map, List.getElem_map]
    set e := C.entries[idx]
    have hchain := C.chain _ (BrickHamiltonian.mem_zip_rotate_iff_exists_getElem.mpr ⟨idx, hidx, rfl⟩)
    dsimp only at hchain
    rw [hchain, hstep]
    have hne : toDihedral e.1 ≠ toDihedral e.1 * sr (c e.2) := by
      rw [← hstep]
      intro heq
      have hveq : e.1 = BrickHamiltonian.brickStep d m q e.1 e.2 := htoDihedral_inj heq
      have hb : e.1.2.2 = (BrickHamiltonian.brickStep d m q e.1 e.2).2.2 :=
        congrArg (Prod.snd ∘ Prod.snd) hveq
      rw [BrickHamiltonian.brickStep_snd_snd] at hb
      cases he : e.1.2.2 <;> simp [he] at hb
    rw [mulCayley_adj']
    refine ⟨hne, sr (c e.2), ?_, Or.inl rfl⟩
    rcases (show e.2 = 0 ∨ e.2 = 1 ∨ e.2 = 2 by
      rcases e.2 with ⟨k, hk⟩
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp) with h | h | h <;>
      simp [h]

end ThreeReflections

/-! ### Type II: Two rotations and one reflection `{r a, r (-a), sr b}` -/

section TwoRotOneRefl

private theorem exists_mul_eq_one_of_two_rot_one_refl {n : ℕ} [NeZero n] (a b : ZMod n)
    (hgen : Subgroup.closure ({r a, r (-a), sr b} : Set (DihedralGroup n)) = ⊤) :
    ∃ u : ZMod n, u * a = 1 := by
  let H : Subgroup (DihedralGroup n) :=
    { carrier := {g | match g with
        | r x => ∃ u : ZMod n, x = u * a
        | sr x => ∃ u : ZMod n, x - b = u * a}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := by
        rintro (x | x) (y | y) ⟨ux, hx⟩ ⟨uy, hy⟩
        · exact ⟨ux + uy, by linear_combination hx + hy⟩
        · exact ⟨uy - ux, by linear_combination hy - hx⟩
        · exact ⟨ux + uy, by linear_combination hx + hy⟩
        · exact ⟨uy - ux, by linear_combination hy - hx⟩
      inv_mem' := by
        rintro (x | x) ⟨u, hx⟩
        · exact ⟨-u, by linear_combination -hx⟩
        · exact ⟨u, hx⟩ }
  have hsub : ({r a, r (-a), sr b} : Set (DihedralGroup n)) ⊆ H := by
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
    · exact ⟨0, by simp⟩
  have htop : H = ⊤ := eq_top_iff.mpr (hgen ▸ (Subgroup.closure_le H).mpr hsub)
  have h1 : (r (1 : ZMod n) : DihedralGroup n) ∈ H := htop ▸ Subgroup.mem_top _
  rcases h1 with ⟨u, hu⟩
  exact ⟨u, hu.symm⟩

/-- **Type II (Alspach–Zhang):** any connected Cayley graph of `DihedralGroup n` (`3 ≤ n`)
generated by two rotations `r a`, `r (-a)` (`a ≠ -a`) and one reflection `sr b` is Hamiltonian. -/
theorem _root_.DihedralGroup.isHamiltonian_mulCayley_two_rot_one_refl {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) (a b : ZMod n) (ha : a ≠ -a)
    (hgen : Subgroup.closure ({r a, r (-a), sr b} : Set (DihedralGroup n)) = ⊤) :
    (SimpleGraph.mulCayley ({r a, r (-a), sr b} : Set (DihedralGroup n))).IsHamiltonian := by
  have ha0 : a ≠ 0 := fun h => ha (by simp [h])
  obtain ⟨u, hu⟩ := exists_mul_eq_one_of_two_rot_one_refl a b hgen
  have hinj_nat : ∀ k₁ k₂ : ℕ, k₁ < n → k₂ < n →
      (k₁ : ZMod n) * a = (k₂ : ZMod n) * a → k₁ = k₂ := by
    intro k₁ k₂ hk₁ hk₂ heq
    have hm := congrArg (u * ·) heq
    have hcast : (k₁ : ZMod n) = (k₂ : ZMod n) := by
      calc (k₁ : ZMod n) = (k₁ : ZMod n) * 1 := (mul_one _).symm
        _ = (k₁ : ZMod n) * (u * a) := by rw [hu]
        _ = u * ((k₁ : ZMod n) * a) := by ring
        _ = u * ((k₂ : ZMod n) * a) := hm
        _ = (k₂ : ZMod n) * (u * a) := by ring
        _ = (k₂ : ZMod n) * 1 := by rw [hu]
        _ = (k₂ : ZMod n) := mul_one _
    have hv := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt hk₁, ZMod.val_natCast_of_lt hk₂] at hv
  let A : List (DihedralGroup n) := List.ofFn fun i : Fin n => r ((i.val : ZMod n) * a)
  let B : List (DihedralGroup n) :=
    List.ofFn fun j : Fin n => sr (b + ((j.val + 1 : ℕ) : ZMod n) * a)
  let L : List (DihedralGroup n) := A ++ B
  have hA_len : A.length = n := by simp [A]
  have hB_len : B.length = n := by simp [B]
  have hL_len : L.length = Fintype.card (DihedralGroup n) := by
    simp [L, hA_len, hB_len, DihedralGroup.card, two_mul]
  have hnd : L.Nodup := by
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · rw [List.nodup_ofFn]
      intro i₁ i₂ heq
      exact Fin.ext (hinj_nat i₁.val i₂.val i₁.isLt i₂.isLt (r.inj heq))
    · rw [List.nodup_ofFn]
      intro j₁ j₂ heq
      have hs := sr.inj heq
      have hcast : (j₁.val : ZMod n) * a = (j₂.val : ZMod n) * a := by
        push_cast at hs; linear_combination hs
      exact Fin.ext (hinj_nat j₁.val j₂.val j₁.isLt j₂.isLt hcast)
    · intro x hxA y hyB heq
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hxA
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hyB
      cases heq
  refine isHamiltonian_of_cyclicList L hnd hL_len (by rw [hL_len, DihedralGroup.card]; omega) ?_
  intro p hp
  obtain ⟨idx, hidx, rfl⟩ := BrickHamiltonian.mem_zip_rotate_iff_exists_getElem.mp hp
  have hL2n : L.length = 2 * n := by simp [L, hA_len, hB_len, two_mul]
  have hidx2 : idx < 2 * n := hL2n ▸ hidx
  have hmod_lt : (idx + 1) % L.length < L.length := Nat.mod_lt _ (by omega)
  have hgetA : ∀ (m : ℕ) (hm : m < n),
      L[m]'(by rw [hL2n]; omega) = r ((m : ZMod n) * a) := fun m hm => by
    simp only [L, List.getElem_append_left (by rw [hA_len]; exact hm), A, List.getElem_ofFn]
  have hgetB : ∀ (m : ℕ) (hm : m < n),
      L[n + m]'(by rw [hL2n]; omega) = sr (b + ((m + 1 : ℕ) : ZMod n) * a) := fun m hm => by
    dsimp only [L]
    rw [List.getElem_append_right (by rw [hA_len]; exact Nat.le_add_right n m)]
    simp only [hA_len, Nat.add_sub_cancel_left, B, List.getElem_ofFn]
  rw [mulCayley_adj']
  by_cases hi1 : idx + 1 < n
  · have hget1 : L[idx] = r ((idx : ZMod n) * a) := hgetA idx (by omega)
    have hget2 : L[(idx + 1) % L.length] = r (((idx + 1 : ℕ) : ZMod n) * a) := by
      simp only [Nat.mod_eq_of_lt (by omega : idx + 1 < L.length)]
      exact hgetA (idx + 1) hi1
    rw [hget1, hget2]
    refine ⟨fun h => ha0 ?_, r a, by simp, Or.inl ?_⟩
    · have h1 := r.inj h
      push_cast at h1; linear_combination -h1
    · simp only [r_mul_r, r.injEq]; push_cast; ring
  · by_cases hin : idx = n - 1
    · have hget1 : L[idx] = r (((n - 1 : ℕ) : ZMod n) * a) := by
        simpa [hin] using hgetA (n - 1) (by omega)
      have hget2 : L[(idx + 1) % L.length] = sr (b + a) := by
        simp only [show (idx + 1) % L.length = n by
          rw [hin, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by rw [hL2n]; omega)]]
        simpa using hgetB 0 (by omega)
      rw [hget1, hget2]
      refine ⟨by simp, sr b, by simp, Or.inl ?_⟩
      simp only [r_mul_sr, sr.injEq]
      have hn1 : ((n - 1 : ℕ) : ZMod n) + 1 = 0 := by
        rw [← Nat.cast_one (R := ZMod n), ← Nat.cast_add, Nat.sub_add_cancel (by omega),
          ZMod.natCast_self]
      linear_combination -a * hn1
    · by_cases hi2 : idx + 1 < 2 * n
      · have hidx_eq : idx = n + (idx - n) := by omega
        have hget1 : L[idx] = sr (b + ((idx - n + 1 : ℕ) : ZMod n) * a) := by
          simpa [← hidx_eq] using hgetB (idx - n) (by omega)
        have hget2 : L[(idx + 1) % L.length] = sr (b + ((idx - n + 2 : ℕ) : ZMod n) * a) := by
          simp only [Nat.mod_eq_of_lt (by omega : idx + 1 < L.length)]
          have h := hgetB (idx - n + 1) (by omega)
          simp only [show n + (idx - n + 1) = idx + 1 by omega] at h
          rw [h]
        rw [hget1, hget2]
        refine ⟨fun h => ha0 ?_, r a, by simp, Or.inl ?_⟩
        · have h1 := sr.inj h
          push_cast at h1; linear_combination -h1
        · simp only [sr_mul_r, sr.injEq]; push_cast; ring
      · have hi_last : idx = 2 * n - 1 := by omega
        have hget1 : L[idx] = sr b := by
          have h := hgetB (n - 1) (by omega)
          have hn1 : (n - 1 + 1 : ℕ) = n := Nat.sub_add_cancel (by omega)
          rw [hn1, ZMod.natCast_self, zero_mul, add_zero] at h
          simpa [show n + (n - 1) = idx by omega] using h
        have hget2 : L[(idx + 1) % L.length] = r 0 := by
          simp only [show (idx + 1) % L.length = 0 by
            rw [hL2n, hi_last, Nat.sub_add_cancel (by omega), Nat.mod_self]]
          simpa using hgetA 0 (by omega)
        rw [hget1, hget2]
        refine ⟨(by intro he; cases he), sr b, by simp, Or.inl (by simp)⟩

end TwoRotOneRefl

/-! ### Type III: One involution rotation and two reflections `{r h, sr a, sr b}` -/

section OneInvTwoRefl

private theorem zmod_decomp_of_one_inv_two_refl {n : ℕ} [NeZero n] (h a b : ZMod n)
    (hh : h = -h)
    (hgen : Subgroup.closure ({r h, sr a, sr b} : Set (DihedralGroup n)) = ⊤) :
    ∀ x : ZMod n, ∃ (ε : Bool) (j : Fin (addOrderOf (b - a))),
      x = (if ε then h else 0) + (j.val : ZMod n) * (b - a) := by
  let s := b - a
  let m := addOrderOf s
  have hm_pos : 0 < m := addOrderOf_pos s
  have hms : (m : ZMod n) * s = 0 := by rw [← nsmul_eq_mul]; exact addOrderOf_nsmul_eq_zero s
  have hh2 : h + h = 0 := by linear_combination hh
  have hneg_j : ∀ j : ℕ, ∃ k : ℕ, -((j : ZMod n) * s) = (k : ZMod n) * s := by
    intro j
    refine ⟨m - j % m, ?_⟩
    have hdiv := Nat.div_add_mod j m
    have hle : j % m ≤ m := (Nat.mod_lt j hm_pos).le
    have hj_mod : (j : ZMod n) * s = ((j % m : ℕ) : ZMod n) * s := by
      calc (j : ZMod n) * s
          = (((m * (j / m) + j % m : ℕ) : ZMod n)) * s := by rw [hdiv]
        _ = ((j / m : ℕ) : ZMod n) * ((m : ZMod n) * s) + ((j % m : ℕ) : ZMod n) * s := by
            push_cast; ring
        _ = ((j % m : ℕ) : ZMod n) * s := by rw [hms, mul_zero, zero_add]
    rw [Nat.cast_sub hle, sub_mul, hms, zero_sub, ← hj_mod]
  let H : Subgroup (DihedralGroup n) :=
    { carrier := {g | match g with
        | r x => ∃ (ε : Bool) (j : ℕ), x = (if ε then h else 0) + (j : ZMod n) * s
        | sr x => ∃ (ε : Bool) (j : ℕ), x - a = (if ε then h else 0) + (j : ZMod n) * s}
      one_mem' := ⟨false, 0, by simp⟩
      mul_mem' := by
        rintro (x | x) (y | y) ⟨εx, jx, hx⟩ ⟨εy, jy, hy⟩
        · refine ⟨xor εx εy, jx + jy, ?_⟩
          cases εx <;> cases εy <;> simp at hx hy ⊢
          · linear_combination hx + hy
          · linear_combination hx + hy
          · linear_combination hx + hy
          · linear_combination hx + hy + hh2
        · obtain ⟨kx, hkx⟩ := hneg_j jx
          refine ⟨xor εx εy, jy + kx, ?_⟩
          cases εx <;> cases εy <;> simp at hx hy ⊢
          · linear_combination hy - hx + hkx
          · linear_combination hy - hx + hkx
          · linear_combination hy - hx + hkx - hh
          · linear_combination hy - hx + hkx
        · refine ⟨xor εx εy, jx + jy, ?_⟩
          cases εx <;> cases εy <;> simp at hx hy ⊢
          · linear_combination hx + hy
          · linear_combination hx + hy
          · linear_combination hx + hy
          · linear_combination hx + hy + hh2
        · obtain ⟨kx, hkx⟩ := hneg_j jx
          refine ⟨xor εx εy, jy + kx, ?_⟩
          cases εx <;> cases εy <;> simp at hx hy ⊢
          · linear_combination hy - hx + hkx
          · linear_combination hy - hx + hkx
          · linear_combination hy - hx + hkx - hh
          · linear_combination hy - hx + hkx
      inv_mem' := by
        rintro (x | x) ⟨ε, j, hx⟩
        · obtain ⟨k, hk⟩ := hneg_j j
          refine ⟨ε, k, ?_⟩
          cases ε <;> simp at hx ⊢
          · linear_combination -hx + hk
          · linear_combination -hx + hk - hh
        · exact ⟨ε, j, hx⟩ }
  have hsub : ({r h, sr a, sr b} : Set (DihedralGroup n)) ⊆ H := by
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨true, 0, by simp⟩
    · exact ⟨false, 0, by simp⟩
    · exact ⟨false, 1, by simp [s]⟩
  have htop : H = ⊤ := eq_top_iff.mpr (hgen ▸ (Subgroup.closure_le H).mpr hsub)
  intro x
  have hx : (r x : DihedralGroup n) ∈ H := htop ▸ Subgroup.mem_top _
  rcases hx with ⟨ε, j, hj⟩
  refine ⟨ε, ⟨j % m, Nat.mod_lt j hm_pos⟩, ?_⟩
  have hdiv := Nat.div_add_mod j m
  have hj_mod : (j : ZMod n) * s = ((j % m : ℕ) : ZMod n) * s := by
    calc (j : ZMod n) * s
        = (((m * (j / m) + j % m : ℕ) : ZMod n)) * s := by rw [hdiv]
      _ = ((j / m : ℕ) : ZMod n) * ((m : ZMod n) * s) + ((j % m : ℕ) : ZMod n) * s := by
          push_cast; ring
      _ = ((j % m : ℕ) : ZMod n) * s := by rw [hms, mul_zero, zero_add]
  simpa [hj_mod] using hj

/-- **Type III (Alspach–Zhang):** any connected Cayley graph of `DihedralGroup n` (`2 ≤ n`)
generated by an involution rotation `r h` (`h ≠ 0`, `h = -h`) and two reflections `sr a`,
`sr b` (`a ≠ b`) is Hamiltonian. -/
theorem _root_.DihedralGroup.isHamiltonian_mulCayley_one_inv_two_refl {n : ℕ} [NeZero n]
    (hn : 2 ≤ n) (h a b : ZMod n) (hh0 : h ≠ 0) (hh : h = -h) (_hab : a ≠ b)
    (hgen : Subgroup.closure ({r h, sr a, sr b} : Set (DihedralGroup n)) = ⊤) :
    (SimpleGraph.mulCayley ({r h, sr a, sr b} : Set (DihedralGroup n))).IsHamiltonian := by
  set s := b - a
  set m := addOrderOf s
  have hm_pos : 0 < m := addOrderOf_pos s
  have hm_dvd : m ∣ n := by simpa [ZMod.card] using addOrderOf_dvd_card (x := s)
  have hms : (m : ZMod n) * s = 0 := by rw [← nsmul_eq_mul]; exact addOrderOf_nsmul_eq_zero s
  have hh2 : h + h = 0 := by linear_combination hh
  have hdecomp := zmod_decomp_of_one_inv_two_refl h a b hh hgen
  have hn_le : n ≤ 2 * m := by
    let φ : Bool × Fin m → ZMod n := fun p => (if p.1 then h else 0) + (p.2.val : ZMod n) * s
    have hsurj : Function.Surjective φ := fun x => by
      obtain ⟨ε, j, hj⟩ := hdecomp x
      exact ⟨(ε, j), hj.symm⟩
    simpa [ZMod.card] using Fintype.card_le_of_surjective φ hsurj
  obtain ⟨d, hd⟩ := hm_dvd
  have hd_cases : d = 1 ∨ d = 2 := by
    rcases Nat.eq_zero_or_pos d with rfl | hdp
    · rw [mul_zero] at hd; omega
    · have hle2 : m * d ≤ m * 2 := by rw [← hd]; omega
      have : d ≤ 2 := Nat.le_of_mul_le_mul_left hle2 hm_pos
      omega
  rcases hd_cases with rfl | rfl
  · -- Case IIIa: `m = n`, alternating `sr a` and `sr b`
    have hm_eq : m = n := by omega
    have hinj : ∀ k₁ k₂ : ℕ, k₁ < n → k₂ < n →
        (k₁ : ZMod n) * s = (k₂ : ZMod n) * s → k₁ = k₂ := fun k₁ k₂ hk₁ hk₂ heq =>
      congrArg Fin.val (addOrderOf_mul_inj s ⟨k₁, by omega⟩ ⟨k₂, by omega⟩ heq)
    let f : Fin (2 * n) → DihedralGroup n := fun idx =>
      let t := idx.val / 2
      if idx.val % 2 = 0 then r ((t : ZMod n) * s) else sr (a - (t : ZMod n) * s)
    let L : List (DihedralGroup n) := List.ofFn f
    have hnd : L.Nodup := by
      rw [List.nodup_ofFn]
      intro idx₁ idx₂ heq
      rcases Nat.mod_two_eq_zero_or_one idx₁.val with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one idx₂.val with h2 | h2
      · simp only [f, h1, h2, ↓reduceIte, r.injEq] at heq
        have ht := hinj _ _ (by omega) (by omega) heq
        exact Fin.ext (by omega)
      · simp [f, h1, h2] at heq
      · simp [f, h1, h2] at heq
      · simp only [f, h1, h2, Nat.one_ne_zero, ↓reduceIte, sr.injEq] at heq
        have heq' : ((idx₁.val / 2 : ℕ) : ZMod n) * s = ((idx₂.val / 2 : ℕ) : ZMod n) * s := by
          linear_combination -heq
        have ht := hinj _ _ (by omega) (by omega) heq'
        exact Fin.ext (by omega)
    have hlen : L.length = Fintype.card (DihedralGroup n) := by simp [L, DihedralGroup.card]
    refine isHamiltonian_of_cyclicList L hnd hlen (by rw [hlen, DihedralGroup.card]; omega) ?_
    intro p hp
    obtain ⟨idx, hidx, rfl⟩ := BrickHamiltonian.mem_zip_rotate_iff_exists_getElem.mp hp
    simp only [L, List.length_ofFn] at hidx
    simp only [L, List.length_ofFn, List.getElem_ofFn]
    rw [mulCayley_adj']
    rcases Nat.mod_two_eq_zero_or_one idx with hb0 | hb1
    · have hlt : idx + 1 < 2 * n := by omega
      have hdiv : (idx + 1) / 2 = idx / 2 := by omega
      have hmod : (idx + 1) % 2 = 1 := by omega
      simp only [Nat.mod_eq_of_lt hlt, f, hb0, hdiv, hmod, Nat.one_ne_zero, ↓reduceIte]
      refine ⟨by simp, sr a, by simp, Or.inl (by simp)⟩
    · by_cases htn : idx / 2 + 1 < n
      · have hlt : idx + 1 < 2 * n := by omega
        have hdiv : (idx + 1) / 2 = idx / 2 + 1 := by omega
        have hmod : (idx + 1) % 2 = 0 := by omega
        simp only [Nat.mod_eq_of_lt hlt, f, hb1, hdiv, hmod, Nat.one_ne_zero, ↓reduceIte]
        refine ⟨by simp, sr b, by simp, Or.inl ?_⟩
        simp only [sr_mul_sr, r.injEq]; dsimp [s]; push_cast; ring
      · have hlast : idx + 1 = 2 * n := by omega
        have hmod0 : (idx + 1) % (2 * n) = 0 := by simp [hlast]
        have ht_eq : idx / 2 = n - 1 := by omega
        simp only [hmod0, f, hb1, ht_eq, Nat.zero_mod, Nat.zero_div, Nat.cast_zero, zero_mul,
          Nat.one_ne_zero, ↓reduceIte]
        refine ⟨(by intro he; cases he), sr b, by simp, Or.inl ?_⟩
        simp only [sr_mul_sr, r.injEq]
        have hn1 : ((n - 1 : ℕ) : ZMod n) + 1 = 0 := by
          rw [← Nat.cast_one (R := ZMod n), ← Nat.cast_add, Nat.sub_add_cancel (by omega),
            ZMod.natCast_self]
        calc b - (a - ((n - 1 : ℕ) : ZMod n) * s)
            = (((n - 1 : ℕ) : ZMod n) + 1) * s := by dsimp [s]; ring
          _ = 0 := by rw [hn1, zero_mul]
  · -- Case IIIb: `n = m * 2`, two alternating cycles spliced by `r h`
    have hh_not_s : ∀ j : ℕ, h ≠ (j : ZMod n) * s := by
      intro j₀ hj₀
      have hn_le_m : n ≤ m := by
        let ψ : Fin m → ZMod n := fun k => (k.val : ZMod n) * s
        have hsurj : Function.Surjective ψ := fun x => by
          obtain ⟨ε, j, hj⟩ := hdecomp x
          cases ε
          · exact ⟨j, by simpa [ψ] using hj.symm⟩
          · have hsum : (j₀ + j.val : ZMod n) * s = x := by
              simp only [hj, ↓reduceIte, hj₀]; ring
            have hdiv := Nat.div_add_mod (j₀ + j.val) m
            refine ⟨⟨(j₀ + j.val) % m, Nat.mod_lt _ hm_pos⟩, ?_⟩
            dsimp only [ψ]
            rw [← hsum]
            calc (((j₀ + j.val) % m : ℕ) : ZMod n) * s
                = (((m * ((j₀ + j.val) / m) + (j₀ + j.val) % m : ℕ) : ZMod n)) * s -
                    ((j₀ + j.val) / m : ℕ) * ((m : ZMod n) * s) := by push_cast; ring
              _ = ((j₀ + j.val : ℕ) : ZMod n) * s := by rw [hdiv, hms, mul_zero, sub_zero]
              _ = (j₀ + j.val : ZMod n) * s := by push_cast; ring
        simpa [ZMod.card] using Fintype.card_le_of_surjective ψ hsurj
      omega
    have hinj_m : ∀ k₁ k₂ : ℕ, k₁ < m → k₂ < m →
        (k₁ : ZMod n) * s = (k₂ : ZMod n) * s → k₁ = k₂ := fun k₁ k₂ hk₁ hk₂ heq =>
      congrArg Fin.val (addOrderOf_mul_inj s ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ heq)
    let L₁ : List (DihedralGroup n) := List.ofFn fun idx : Fin (2 * m) =>
      let t := idx.val / 2
      if idx.val % 2 = 0 then r (-((t : ZMod n) * s)) else sr (b + (t : ZMod n) * s)
    let L₂ : List (DihedralGroup n) := List.ofFn fun idx : Fin (2 * m) =>
      let t := idx.val / 2
      if idx.val % 2 = 0 then sr (a + h - (t : ZMod n) * s)
      else r (h + ((t + 1 : ℕ) : ZMod n) * s)
    let L : List (DihedralGroup n) := L₁ ++ L₂
    have hL₁_len : L₁.length = 2 * m := by simp [L₁]
    have hL₂_len : L₂.length = 2 * m := by simp [L₂]
    have hL_len : L.length = Fintype.card (DihedralGroup n) := by
      simp only [L, List.length_append, hL₁_len, hL₂_len, DihedralGroup.card]
      omega
    have hnd : L.Nodup := by
      refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
      · rw [List.nodup_ofFn]
        intro i₁ i₂ heq
        rcases Nat.mod_two_eq_zero_or_one i₁.val with h1 | h1 <;>
          rcases Nat.mod_two_eq_zero_or_one i₂.val with h2 | h2
        · simp only [h1, h2, ↓reduceIte, r.injEq] at heq
          have heq' : ((i₁.val / 2 : ℕ) : ZMod n) * s = ((i₂.val / 2 : ℕ) : ZMod n) * s := by
            linear_combination -heq
          have ht := hinj_m _ _ (by omega) (by omega) heq'
          exact Fin.ext (by omega)
        · simp [h1, h2] at heq
        · simp [h1, h2] at heq
        · simp only [h1, h2, Nat.one_ne_zero, ↓reduceIte, sr.injEq] at heq
          have heq' : ((i₁.val / 2 : ℕ) : ZMod n) * s = ((i₂.val / 2 : ℕ) : ZMod n) * s := by
            linear_combination heq
          have ht := hinj_m _ _ (by omega) (by omega) heq'
          exact Fin.ext (by omega)
      · rw [List.nodup_ofFn]
        intro i₁ i₂ heq
        rcases Nat.mod_two_eq_zero_or_one i₁.val with h1 | h1 <;>
          rcases Nat.mod_two_eq_zero_or_one i₂.val with h2 | h2
        · simp only [h1, h2, ↓reduceIte, sr.injEq] at heq
          have heq' : ((i₁.val / 2 : ℕ) : ZMod n) * s = ((i₂.val / 2 : ℕ) : ZMod n) * s := by
            linear_combination -heq
          have ht := hinj_m _ _ (by omega) (by omega) heq'
          exact Fin.ext (by omega)
        · simp [h1, h2] at heq
        · simp [h1, h2] at heq
        · simp only [h1, h2, Nat.one_ne_zero, ↓reduceIte, r.injEq] at heq
          have heq' : ((i₁.val / 2 : ℕ) : ZMod n) * s = ((i₂.val / 2 : ℕ) : ZMod n) * s := by
            push_cast at heq; linear_combination heq
          have ht := hinj_m _ _ (by omega) (by omega) heq'
          exact Fin.ext (by omega)
      · intro x hx₁ y hy₂ heq
        obtain ⟨i₁, rfl⟩ := List.mem_ofFn.mp hx₁
        obtain ⟨i₂, rfl⟩ := List.mem_ofFn.mp hy₂
        rcases Nat.mod_two_eq_zero_or_one i₁.val with h1 | h1 <;>
          rcases Nat.mod_two_eq_zero_or_one i₂.val with h2 | h2
        · simp [h1, h2] at heq
        · simp only [h1, h2, Nat.one_ne_zero, ↓reduceIte, r.injEq] at heq
          have hbad : h = (((i₁.val / 2 + (i₂.val / 2 + 1) : ℕ) : ZMod n)) * s := by
            calc h = -h := hh
              _ = ((i₁.val / 2 : ℕ) : ZMod n) * s + ((i₂.val / 2 + 1 : ℕ) : ZMod n) * s := by
                  push_cast at heq ⊢; linear_combination heq
              _ = (((i₁.val / 2 + (i₂.val / 2 + 1) : ℕ) : ZMod n)) * s := by push_cast; ring
          exact hh_not_s _ hbad
        · simp only [h1, h2, Nat.one_ne_zero, ↓reduceIte, sr.injEq] at heq
          have hbad : h = (((i₁.val / 2 + i₂.val / 2 + 1 : ℕ) : ZMod n)) * s := by
            dsimp [s] at heq ⊢; push_cast; linear_combination -heq
          exact hh_not_s _ hbad
        · simp [h1, h2] at heq
    refine isHamiltonian_of_cyclicList L hnd hL_len (by rw [hL_len, DihedralGroup.card]; omega) ?_
    intro p hp
    obtain ⟨idx, hidx, rfl⟩ := BrickHamiltonian.mem_zip_rotate_iff_exists_getElem.mp hp
    have hL4m : L.length = 4 * m := by simp [L, hL₁_len, hL₂_len]; omega
    have hidx4 : idx < 4 * m := hL4m ▸ hidx
    have hmod_lt : (idx + 1) % L.length < L.length := Nat.mod_lt _ (by omega)
    have hgetL1 : ∀ (k : ℕ) (hk : k < 2 * m), L[k]'(by rw [hL4m]; omega) =
        if k % 2 = 0 then r (-(((k / 2 : ℕ) : ZMod n) * s))
        else sr (b + ((k / 2 : ℕ) : ZMod n) * s) := fun k hk => by
      dsimp only [L]
      rw [List.getElem_append_left (by rw [hL₁_len]; exact hk)]
      simp only [L₁, List.getElem_ofFn]
    have hgetL2 : ∀ (k : ℕ) (hk : k < 2 * m), L[2 * m + k]'(by rw [hL4m]; omega) =
        if k % 2 = 0 then sr (a + h - ((k / 2 : ℕ) : ZMod n) * s)
        else r (h + (((k / 2 + 1 : ℕ) : ZMod n) * s)) := fun k hk => by
      dsimp only [L]
      rw [List.getElem_append_right (by rw [hL₁_len]; exact Nat.le_add_right _ _)]
      simp only [hL₁_len, Nat.add_sub_cancel_left, L₂, List.getElem_ofFn]
    rw [mulCayley_adj']
    by_cases hhalf : idx < 2 * m
    · have hget1 := hgetL1 idx hhalf
      rcases Nat.mod_two_eq_zero_or_one idx with hb0 | hb1
      · have hget2 : L[(idx + 1) % L.length] = sr (b + ((idx / 2 : ℕ) : ZMod n) * s) := by
          simp only [Nat.mod_eq_of_lt (by omega : idx + 1 < L.length)]
          have h := hgetL1 (idx + 1) (by omega)
          have hdiv : (idx + 1) / 2 = idx / 2 := by omega
          have hmod : (idx + 1) % 2 = 1 := by omega
          simpa [hdiv, hmod] using h
        simp only [hb0, ↓reduceIte] at hget1
        rw [hget1, hget2]
        refine ⟨by simp, sr b, by simp, Or.inl (by simp)⟩
      · by_cases htm : idx / 2 + 1 < m
        · have hget2 : L[(idx + 1) % L.length] = r (-(((idx / 2 + 1 : ℕ) : ZMod n) * s)) := by
            simp only [Nat.mod_eq_of_lt (by omega : idx + 1 < L.length)]
            have h := hgetL1 (idx + 1) (by omega)
            have hdiv : (idx + 1) / 2 = idx / 2 + 1 := by omega
            have hmod : (idx + 1) % 2 = 0 := by omega
            simpa [hdiv, hmod] using h
          simp only [hb1, Nat.one_ne_zero, ↓reduceIte] at hget1
          rw [hget1, hget2]
          refine ⟨by simp, sr a, by simp, Or.inl ?_⟩
          simp only [sr_mul_sr, r.injEq]; dsimp [s]; push_cast; ring
        · have ht_eq : idx / 2 = m - 1 := by omega
          have hget2 : L[(idx + 1) % L.length] = sr (a + h) := by
            simp only [show (idx + 1) % L.length = 2 * m by
              rw [Nat.mod_eq_of_lt (by rw [hL4m]; omega)]; omega]
            simpa using hgetL2 0 (by omega)
          simp only [hb1, Nat.one_ne_zero, ↓reduceIte, ht_eq] at hget1
          rw [hget1, hget2]
          refine ⟨fun heq => ?_, r h, by simp, Or.inl ?_⟩
          · have h1 := sr.inj heq
            have hbad : h = (m : ZMod n) * s := by
              rw [hms]
              have hm1 : ((m - 1 : ℕ) : ZMod n) + 1 = (m : ZMod n) := by
                rw [← Nat.cast_one (R := ZMod n), ← Nat.cast_add, Nat.sub_add_cancel hm_pos]
              have hs_m1 : ((m - 1 : ℕ) : ZMod n) * s = -s := by
                calc ((m - 1 : ℕ) : ZMod n) * s = (((m - 1 : ℕ) : ZMod n) + 1) * s - s := by ring
                  _ = (m : ZMod n) * s - s := by rw [hm1]
                  _ = -s := by rw [hms, zero_sub]
              rw [hs_m1] at h1
              dsimp [s] at h1
              linear_combination -h1
            exact hh_not_s m hbad
          · simp only [sr_mul_r, sr.injEq]
            have hm1 : ((m - 1 : ℕ) : ZMod n) + 1 = (m : ZMod n) := by
              rw [← Nat.cast_one (R := ZMod n), ← Nat.cast_add, Nat.sub_add_cancel hm_pos]
            have hs_m1 : ((m - 1 : ℕ) : ZMod n) * s = -s := by
              calc ((m - 1 : ℕ) : ZMod n) * s = (((m - 1 : ℕ) : ZMod n) + 1) * s - s := by ring
                _ = (m : ZMod n) * s - s := by rw [hm1]
                _ = -s := by rw [hms, zero_sub]
            rw [hs_m1]
            dsimp [s]; ring
    · have hsub_eq : 2 * m + (idx - 2 * m) = idx := by omega
      have hget1 := hgetL2 (idx - 2 * m) (by omega)
      simp only [hsub_eq] at hget1
      rcases Nat.mod_two_eq_zero_or_one (idx - 2 * m) with hb0 | hb1
      · have hget2 : L[(idx + 1) % L.length] =
            r (h + (((idx - 2 * m) / 2 + 1 : ℕ) : ZMod n) * s) := by
          simp only [Nat.mod_eq_of_lt (by omega : idx + 1 < L.length)]
          have h := hgetL2 ((idx - 2 * m) + 1) (by omega)
          have hdiv : ((idx - 2 * m) + 1) / 2 = (idx - 2 * m) / 2 := by omega
          have hmod : ((idx - 2 * m) + 1) % 2 = 1 := by omega
          have hs : 2 * m + ((idx - 2 * m) + 1) = idx + 1 := by omega
          simpa [hs, hdiv, hmod] using h
        simp only [hb0, ↓reduceIte] at hget1
        rw [hget1, hget2]
        refine ⟨by simp, sr b, by simp, Or.inl ?_⟩
        simp only [sr_mul_sr, r.injEq]
        dsimp [s]; push_cast
        linear_combination -hh
      · by_cases htm : (idx - 2 * m) / 2 + 1 < m
        · have hget2 : L[(idx + 1) % L.length] =
              sr (a + h - (((idx - 2 * m) / 2 + 1 : ℕ) : ZMod n) * s) := by
            simp only [Nat.mod_eq_of_lt (by omega : idx + 1 < L.length)]
            have h := hgetL2 ((idx - 2 * m) + 1) (by omega)
            have hdiv : ((idx - 2 * m) + 1) / 2 = (idx - 2 * m) / 2 + 1 := by omega
            have hmod : ((idx - 2 * m) + 1) % 2 = 0 := by omega
            have hs : 2 * m + ((idx - 2 * m) + 1) = idx + 1 := by omega
            simpa [hs, hdiv, hmod] using h
          simp only [hb1, Nat.one_ne_zero, ↓reduceIte] at hget1
          rw [hget1, hget2]
          refine ⟨by simp, sr a, by simp, Or.inl ?_⟩
          simp only [r_mul_sr, sr.injEq]; push_cast; linear_combination -hh
        · have ht_eq : (idx - 2 * m) / 2 = m - 1 := by omega
          have hget2 : L[(idx + 1) % L.length] = r 0 := by
            simp only [show (idx + 1) % L.length = 0 by
              rw [hL4m, show idx + 1 = 4 * m by omega, Nat.mod_self]]
            simpa using hgetL1 0 (by omega)
          simp only [hb1, Nat.one_ne_zero, ↓reduceIte, ht_eq] at hget1
          rw [hget1, hget2]
          have hm1 : ((m - 1 + 1 : ℕ) : ZMod n) * s = 0 := by
            rw [Nat.sub_add_cancel hm_pos, hms]
          rw [hm1, add_zero]
          refine ⟨fun he => hh0 (r.inj he), r h, by simp, Or.inl (by simp [hh2])⟩

end OneInvTwoRefl

/-! ### Alspach–Zhang (1989) Theorem 3.1 -/

section MainTheorem

private theorem two_val_eq_of_neg_eq_self {n : ℕ} [NeZero n] {x : ZMod n}
    (hx0 : x ≠ 0) (hx : x = -x) : 2 * x.val = n := by
  have hsum : x + x = 0 := by calc x + x = x + -x := by rw [← hx]
    _ = 0 := add_neg_cancel x
  have hv : (x.val + x.val) % n = 0 := by rw [← ZMod.val_add, hsum, ZMod.val_zero]
  have hxpos : 0 < x.val := Nat.pos_of_ne_zero fun h =>
    hx0 (by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero])
  have hlt : x.val + x.val < 2 * n := by have := ZMod.val_lt x; omega
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hv
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · have hk' : k = 0 := by omega
    rw [hk', Nat.mul_zero] at hk
    omega
  · omega
  · have hle : n * 2 ≤ n * k := Nat.mul_le_mul_left n hk2
    rw [← hk] at hle
    omega

private theorem eq_of_neg_eq_self_of_ne_zero {n : ℕ} [NeZero n] {x y : ZMod n}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx : x = -x) (hy : y = -y) : x = y := by
  have hx2 := two_val_eq_of_neg_eq_self hx0 hx
  have hy2 := two_val_eq_of_neg_eq_self hy0 hy
  exact ZMod.val_injective n (by omega)

/-- **Theorem 3.1 of Alspach and Zhang (1989)** (generating-set version): every connected
cubic Cayley graph on `DihedralGroup n` with `S = S⁻¹`, `1 ∉ S`, `|S| = 3`, and
`Subgroup.closure (S : Set (DihedralGroup n)) = ⊤` is Hamiltonian. -/
theorem _root_.DihedralGroup.isHamiltonian_mulCayley_of_card_three_of_closure {n : ℕ} [NeZero n]
    (S : Finset (DihedralGroup n)) (hcard : S.card = 3) (h1 : (1 : DihedralGroup n) ∉ S)
    (hsym : ∀ g ∈ S, g⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set (DihedralGroup n)) = ⊤) :
    (SimpleGraph.mulCayley (S : Set (DihedralGroup n))).IsHamiltonian := by
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by have := Nat.pos_of_ne_zero (NeZero.ne n); omega
    have hle : S.card ≤ 2 * n := (Finset.card_le_univ S).trans_eq DihedralGroup.card
    omega
  let Sr : Finset (ZMod n) := Finset.univ.filter fun x : ZMod n => r x ∈ S
  let Ssr : Finset (ZMod n) := Finset.univ.filter fun x : ZMod n => sr x ∈ S
  have hpart : S = Sr.image r ∪ Ssr.image sr := by
    ext g
    cases g <;> simp [Sr, Ssr]
  have hdisj : Disjoint (Sr.image r) (Ssr.image sr) := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hg1
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hg2
    cases hy
  have hcard_sum : Sr.card + Ssr.card = 3 := by
    have h := congrArg Finset.card hpart
    rw [hcard, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => r.inj h),
      Finset.card_image_of_injective _ (fun _ _ h => sr.inj h)] at h
    exact h.symm
  have hSr_zero : (0 : ZMod n) ∉ Sr := by
    simp only [Sr, Finset.mem_filter, Finset.mem_univ, true_and, r_zero]
    exact h1
  have hSr_sym : ∀ x ∈ Sr, -x ∈ Sr := by
    intro x hx
    simp only [Sr, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    simpa [inv_r] using hsym (r x) hx
  have hSsr_ne : Ssr.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    let Hrot : Subgroup (DihedralGroup n) :=
      { carrier := {g | ∃ x : ZMod n, g = r x}
        one_mem' := ⟨0, rfl⟩
        mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, rfl⟩
        inv_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, rfl⟩ }
    have hsub : (S : Set (DihedralGroup n)) ⊆ Hrot := by
      intro g hg
      rw [hpart, he, Finset.image_empty, Finset.union_empty] at hg
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hg
      exact ⟨x, rfl⟩
    have htop : Hrot = ⊤ := eq_top_iff.mpr (hgen ▸ (Subgroup.closure_le Hrot).mpr hsub)
    have hsr : (sr (0 : ZMod n) : DihedralGroup n) ∈ Hrot := htop ▸ Subgroup.mem_top _
    obtain ⟨x, hx⟩ := hsr
    cases hx
  have hSsr_pos : 1 ≤ Ssr.card := Finset.Nonempty.card_pos hSsr_ne
  rcases (by omega : Ssr.card = 3 ∨ Ssr.card = 2 ∨ Ssr.card = 1) with hc3 | hc2 | hc1
  · have hSr0 : Sr = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨x, y, z, _, _, _, hSsr_eq⟩ := Finset.card_eq_three.mp hc3
    let c : Fin 3 → ZMod n := ![x, y, z]
    have hS_eq : (S : Set (DihedralGroup n)) = {sr (c 0), sr (c 1), sr (c 2)} := by
      rw [hpart, hSr0, Finset.image_empty, Finset.empty_union, hSsr_eq]
      ext g; simp [c, Set.mem_insert_iff]
    rw [hS_eq] at hgen ⊢
    exact DihedralGroup.isHamiltonian_mulCayley_three_reflections hn2 c hgen
  · have hSr1 : Sr.card = 1 := by omega
    obtain ⟨h, hSr_eq⟩ := Finset.card_eq_one.mp hSr1
    obtain ⟨a, b, hab, hSsr_eq⟩ := Finset.card_eq_two.mp hc2
    have hh_mem : h ∈ Sr := by rw [hSr_eq]; exact Finset.mem_singleton_self h
    have hh_neg : -h = h := by
      have := hSr_sym h hh_mem
      rw [hSr_eq, Finset.mem_singleton] at this
      exact this
    have hh0 : h ≠ 0 := fun h0 => hSr_zero (h0 ▸ hh_mem)
    have hS_eq : (S : Set (DihedralGroup n)) = {r h, sr a, sr b} := by
      rw [hpart, hSr_eq, hSsr_eq]
      ext g; simp [Set.mem_insert_iff, or_left_comm]
    rw [hS_eq] at hgen ⊢
    exact DihedralGroup.isHamiltonian_mulCayley_one_inv_two_refl hn2 h a b hh0 hh_neg.symm hab hgen
  · have hSr2 : Sr.card = 2 := by omega
    obtain ⟨a, a', haa', hSr_eq⟩ := Finset.card_eq_two.mp hSr2
    obtain ⟨b, hSsr_eq⟩ := Finset.card_eq_one.mp hc1
    have ha_mem : a ∈ Sr := by rw [hSr_eq]; simp
    have ha'_mem : a' ∈ Sr := by rw [hSr_eq]; simp
    have ha0 : a ≠ 0 := fun h0 => hSr_zero (h0 ▸ ha_mem)
    have ha'0 : a' ≠ 0 := fun h0 => hSr_zero (h0 ▸ ha'_mem)
    have ha_neq : a ≠ -a := by
      intro heq
      have hna' := hSr_sym a' ha'_mem
      rw [hSr_eq, Finset.mem_insert, Finset.mem_singleton] at hna'
      rcases hna' with h1' | h1'
      · exact haa' (by linear_combination h1' + heq)
      · exact haa' (eq_of_neg_eq_self_of_ne_zero ha0 ha'0 heq h1'.symm)
    have ha'_eq : a' = -a := by
      have hna := hSr_sym a ha_mem
      rw [hSr_eq, Finset.mem_insert, Finset.mem_singleton] at hna
      rcases hna with h1' | h1'
      · exact absurd h1'.symm ha_neq
      · exact h1'.symm
    have hn3 : 3 ≤ n := by
      have hcard3 : ({0, a, -a} : Finset (ZMod n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using ha_neq
        · simp [ha0.symm, (show (-a : ZMod n) ≠ 0 from fun h => ha0 (neg_eq_zero.mp h)).symm]
      have hle : ({0, a, -a} : Finset (ZMod n)).card ≤ Fintype.card (ZMod n) := Finset.card_le_univ _
      simpa [hcard3, ZMod.card] using hle
    have hS_eq : (S : Set (DihedralGroup n)) = {r a, r (-a), sr b} := by
      rw [hpart, hSr_eq, hSsr_eq, ha'_eq]
      ext g; simp [Set.mem_insert_iff, or_comm]
    rw [hS_eq] at hgen ⊢
    exact DihedralGroup.isHamiltonian_mulCayley_two_rot_one_refl hn3 a b ha_neq hgen

/-- **Theorem 3.1 of Alspach and Zhang (1989)**: every connected cubic Cayley graph
`SimpleGraph.mulCayley (S : Set (DihedralGroup n))` with `S = S⁻¹`, `1 ∉ S`, and `|S| = 3`
is Hamiltonian. -/
theorem _root_.DihedralGroup.isHamiltonian_mulCayley_of_card_three {n : ℕ} [NeZero n]
    (S : Finset (DihedralGroup n)) (hcard : S.card = 3) (h1 : (1 : DihedralGroup n) ∉ S)
    (hsym : ∀ g ∈ S, g⁻¹ ∈ S)
    (hconn : (SimpleGraph.mulCayley (S : Set (DihedralGroup n))).Connected) :
    (SimpleGraph.mulCayley (S : Set (DihedralGroup n))).IsHamiltonian :=
  DihedralGroup.isHamiltonian_mulCayley_of_card_three_of_closure S hcard h1 hsym
    (closure_eq_top_of_connected_mulCayley hconn)

end MainTheorem

end DihedralHamiltonian
