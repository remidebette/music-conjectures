module

public import KnownResults.Combinatorics.Graph.FactorGroupLemma
public import Mathlib.Algebra.Field.ZMod
public import MusicConjectures.Paths.FairCayleyDual

/-!
# Hamiltonian cycles and paths on the groups of order `pq`

`G` is a group of order `p q` (`p`, `q` primes, `q` odd) with a map `φ` onto `ℤ/q` whose kernel
`N` has order `p`, in which an element outside `N` commutes with no element of `N` but `1`
(`IsPQ`): these are the non-abelian groups of order `p q`, `q < p`, as `FairOrderPQ.lean` shows.
An element outside `N` has order `q` (`IsPQ.pow_eq_one`).

For `d`, `s` outside `N` in different subgroups of order `q`, the Factor Group Lemma
(`KnownResults/Combinatorics/Graph/FactorGroupLemma.lean`; D. Witte, J. A. Gallian, Discrete Math.
51 (1984) 293–304, §2.2, p. 294) lifts two words of `q` generators to Hamiltonian cycles:

* `exists_cycle_two`: with `s ≡ dᵏ` modulo `N`, `1 ≤ k ≤ q - 1`, the word
  `d^(q-1-k) s d^-(k-1) s`; it uses `d` or `d⁻¹` `q - 2` times and `s` twice;
* `exists_cycle_one`: with `s ≡ d` modulo `N`, the word `d^(q-1) s`; it uses `d` `q - 1` times and
  `s` once.

* `exists_path_ker`: for `n ≠ 1` in `N`, the path that walks each coset of `N` by `n` and steps by
  `s` between cosets; it uses `n` `q (p - 1)` times and `s` `q - 1` times.

The paper proof is in `notes/problems/gillibert-fair-traversal.md` ("Groups of order pq"). Ours (no
source): the words, the statements in Lean and the proofs.
-/

@[expose] public section

namespace FairOrderPQ

open Finset FairCayley FactorGroupLemma

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ}

/-- `φ` maps a group of order `p q` onto `ℤ/q` with a kernel of order `p`, and an element outside
the kernel commutes with no element of the kernel but `1`. -/
structure IsPQ (p q : ℕ) (φ : G →* Multiplicative (ZMod q)) : Prop where
  card_ker : Nat.card φ.ker = p
  card : Fintype.card G = p * q
  free : ∀ d ν, φ d ≠ 1 → φ ν = 1 → d * ν = ν * d → ν = 1

section Residues

variable {φ : G →* Multiplicative (ZMod q)} [hq : Fact q.Prime]

omit [Fintype G] [DecidableEq G] in
theorem map_pow_q (x : G) : φ x ^ q = 1 := by
  simpa using pow_card_eq_one' (x := φ x)

theorem orderOf_residue {z : Multiplicative (ZMod q)} (hz : z ≠ 1) : orderOf z = q :=
  orderOf_eq_prime (by simpa using pow_card_eq_one' (x := z)) hz

/-- Powers of a residue other than `1`, below `q`, are different. -/
theorem pow_inj {z : Multiplicative (ZMod q)} (hz : z ≠ 1) {i j : ℕ} (hi : i < q) (hj : j < q)
    (h : z ^ i = z ^ j) : i = j :=
  pow_injOn_Iio_orderOf (by rwa [orderOf_residue hz]) (by rwa [orderOf_residue hz]) h

/-- Every residue is a power of a residue other than `1`. -/
theorem exists_pow_eq {z : Multiplicative (ZMod q)} (hz : z ≠ 1) (y : Multiplicative (ZMod q)) :
    ∃ k < q, z ^ k = y := by
  have h := mem_powers_iff_mem_range_orderOf.1 (mem_powers_of_prime_card (p := q) (g' := y)
    (by simp) hz)
  simpa [orderOf_residue hz] using h

omit [DecidableEq G] in
/-- An element outside the kernel has `q`-th power `1`. -/
theorem IsPQ.pow_eq_one (h : IsPQ p q φ) {d : G} (hd : φ d ≠ 1) : d ^ q = 1 :=
  h.free d _ hd (by rw [map_pow, map_pow_q]) (by rw [← pow_succ, pow_succ'])

omit [DecidableEq G] in
theorem IsPQ.index_ker (h : IsPQ p q φ) (hp : p.Prime) : φ.ker.index = q := by
  have := φ.ker.index_mul_card
  rw [h.card_ker, Nat.card_eq_fintype_card, h.card, mul_comm] at this
  exact Nat.eq_of_mul_eq_mul_left hp.pos this

omit [Fintype G] [DecidableEq G] in
/-- An element other than `1` of a subgroup of prime order generates it. -/
theorem zpowers_eq_of_prime_card {H : Subgroup G} (hc : Nat.card H = p) (hp : p.Prime) {g : G}
    (hg : g ∈ H) (h1 : g ≠ 1) : Subgroup.zpowers g = H := by
  have : Fact p.Prime := ⟨hp⟩
  have h := congrArg (Subgroup.map H.subtype) (zpowers_eq_top_of_prime_card hc (g := ⟨g, hg⟩)
    fun h => h1 (congrArg Subtype.val h))
  rwa [MonoidHom.map_zpowers, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h

omit [Fintype G] [DecidableEq G] in
/-- A nontrivial element of the kernel generates it. -/
theorem zpowers_eq_ker (hc : Nat.card φ.ker = p) (hp : p.Prime) {ν : G} (hν : φ ν = 1)
    (h1 : ν ≠ 1) : Subgroup.zpowers ν = φ.ker :=
  zpowers_eq_of_prime_card hc hp hν h1

omit [DecidableEq G] in
theorem IsPQ.orderOf_ker (h : IsPQ p q φ) (hp : p.Prime) {n : G} (hn : φ n = 1) (hn1 : n ≠ 1) :
    orderOf n = p := by
  rw [← Nat.card_zpowers, zpowers_eq_ker h.card_ker hp hn hn1, h.card_ker]

omit [DecidableEq G] in
/-- For `d` outside the kernel and `ν ≠ 1` in it, `d⁻¹ ν d ν ≠ 1`: otherwise `d²` commutes
with `ν`, and `q` is odd. -/
theorem IsPQ.conj_mul_ne_one (h : IsPQ p q φ) (hq2 : q ≠ 2) {d ν : G} (hd : φ d ≠ 1)
    (hν : φ ν = 1) (h1 : ν ≠ 1) : d⁻¹ * ν * d * ν ≠ 1 := by
  intro he
  have e1 : ν * d * ν = d := by
    have : d * (d⁻¹ * ν * d * ν) = d := by rw [he, mul_one]
    simpa [mul_assoc] using this
  have e2 : d * ν = ν⁻¹ * d := by rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, e1]
  have e3 : ν * d = d * ν⁻¹ := by rw [eq_mul_inv_iff_mul_eq, e1]
  refine h1 (h.free (d ^ 2) ν ?_ hν ?_)
  · intro h2
    rw [map_pow] at h2
    have h3 : 2 < q := lt_of_le_of_ne hq.1.two_le hq2.symm
    have := pow_inj hd h3 hq.1.pos (h2.trans (pow_zero _).symm)
    omega
  · rw [pow_two, mul_assoc, e2, ← mul_assoc, ← e3, mul_assoc]

end Residues

/-! ### Lifting a word -/

section Lift

variable {φ : G →* Multiplicative (ZMod q)} [hq : Fact q.Prime]

/-- Summing over `p` turns of a word of `q` steps. -/
theorem sum_range_mod (g : ℕ → ℕ) (q p : ℕ) :
    ∑ k ∈ range (p * q), g (k % q) = p * ∑ k ∈ range q, g k := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.succ_mul]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (mem_range.1 hk)]

/-- **The lifted cycle.** A word of `q` steps in `Γ`, given by its partial products `w`, that
meets every coset of the kernel once and whose product is in the kernel and not `1`, repeated `p`
times, is a Hamiltonian cycle, and uses each colour `p` times as often as the word. -/
theorem IsPQ.isCosetCycle_lift (h : IsPQ p q φ) (hp : p.Prime) {Γ : Set G} {w : ℕ → G}
    (h0 : w 0 = 1) (hstep : ∀ i < q, (w i)⁻¹ * w (i + 1) ∈ Γ)
    (hcos : ∀ i < q, ∀ j < q, φ (w i) = φ (w j) → i = j) (hwq : φ (w q) = 1) (hw1 : w q ≠ 1) :
    IsCosetCycle Γ (lift w q) ∧
      ∀ c : Finset G, cnt c (lift w q) (Fintype.card G) = p * cnt c w q := by
  have hidx := h.index_ker hp
  have hgen : Subgroup.zpowers (w φ.ker.index) = φ.ker := by
    rw [hidx]; exact zpowers_eq_ker h.card_ker hp hwq hw1
  have hcos' : ∀ i < φ.ker.index, ∀ j < φ.ker.index, (w i)⁻¹ * w j ∈ φ.ker → i = j := by
    rw [hidx]
    intro i hi j hj hij
    refine hcos i hi j hj ?_
    rwa [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hij
  have hper := lift_add_card (G := G) hgen
  have hinj := lift_injOn hcos' hgen
  rw [hidx, Nat.card_eq_fintype_card] at hper hinj
  refine ⟨⟨fun i => ?_, hper, hinj⟩, fun c => ?_⟩
  · rw [lift_step h0 hq.1.pos]
    exact hstep _ (Nat.mod_lt _ hq.1.pos)
  · simp only [cnt, lift_step h0 hq.1.pos]
    rw [h.card, sum_range_mod (fun i => if (w i)⁻¹ * w (i + 1) ∈ c then 1 else 0)]

/-- The partial products of the word `d^a s d^-b s`. -/
def word (d s : G) (a b i : ℕ) : G :=
  if i ≤ a then d ^ i else if i ≤ a + 1 + b then d ^ a * s * d⁻¹ ^ (i - (a + 1))
  else d ^ a * s * d⁻¹ ^ b * s

omit [Fintype G] [DecidableEq G] in
theorem word_step (d s : G) (a b i : ℕ) (hi : i < a + 1 + b + 1) :
    (word d s a b i)⁻¹ * word d s a b (i + 1) =
      if i < a then d else if i = a then s else if i < a + 1 + b then d⁻¹ else s := by
  rcases lt_trichotomy i a with h | rfl | h
  · rw [word, word, ite_eq_left h.le, ite_eq_left (by omega), ite_eq_left h, pow_succ,
      inv_mul_cancel_left]
  · rw [word, word, ite_eq_left le_rfl, ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega), ite_eq_left rfl, Nat.sub_self, pow_zero, mul_one,
      inv_mul_cancel_left]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [word, ite_eq_right (by omega), ite_eq_left (by omega)]
    rcases Nat.lt_or_ge i (a + 1 + b) with h' | h'
    · rw [word, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left h',
        show i + 1 - (a + 1) = i - (a + 1) + 1 by omega, pow_succ]
      group
    · rw [word, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        show i - (a + 1) = b by omega, inv_mul_cancel_left]

/-- **The cycle with `q - 2` steps of `d` and two of `s` in each turn.** -/
theorem IsPQ.exists_cycle_two (h : IsPQ p q φ) (hp : p.Prime) (hq2 : q ≠ 2) {Γ : Set G} {d s : G}
    (hd : φ d ≠ 1) (hs : φ s ≠ 1) (hds : s ∉ Subgroup.zpowers d) (hdΓ : d ∈ Γ) (hdΓ' : d⁻¹ ∈ Γ)
    (hsΓ : s ∈ Γ) :
    ∃ c, IsCosetCycle Γ c ∧ ∀ x : Finset G, (d⁻¹ ∈ x ↔ d ∈ x) →
      cnt x c (Fintype.card G) =
        p * ((q - 2) * (if d ∈ x then 1 else 0) + 2 * (if s ∈ x then 1 else 0)) := by
  obtain ⟨k, hkq, hk⟩ := exists_pow_eq hd (φ s)
  have hk0 : k ≠ 0 := by rintro rfl; exact hs (by rw [← hk, pow_zero])
  obtain ⟨a, b, hab, rfl⟩ : ∃ a b, a + 1 + b + 1 = q ∧ k = b + 1 :=
    ⟨q - 1 - k, k - 1, by omega, by omega⟩
  have hφ : ∀ i, i < q → φ (word d s a b i) = φ d ^ (if i ≤ a then i else q + a - i) := by
    intro i hi
    rcases Nat.lt_or_ge a i with h' | h'
    · rw [word, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), map_mul,
        map_mul, map_pow, map_pow, map_inv, ← hk, ← pow_add, inv_pow, mul_inv_eq_iff_eq_mul,
        ← pow_add]
      congr 1; omega
    · rw [word, ite_eq_left h', ite_eq_left h', map_pow]
  have hwq : word d s a b q = d⁻¹ * (d⁻¹ ^ (b + 1) * s) * d * (d⁻¹ ^ (b + 1) * s) := by
    have e1 : d ^ a = d⁻¹ * d⁻¹ ^ (b + 1) := by
      rw [← pow_succ', inv_pow, eq_inv_iff_mul_eq_one, ← pow_add,
        show a + (b + 1 + 1) = q by omega, h.pow_eq_one hd]
    rw [word, ite_eq_right (by omega), ite_eq_right (by omega), e1, pow_succ' d⁻¹ b]
    group
  have hν : φ (d⁻¹ ^ (b + 1) * s) = 1 := by
    rw [map_mul, map_pow, map_inv, inv_pow, hk, inv_mul_cancel]
  have hν1 : d⁻¹ ^ (b + 1) * s ≠ 1 := by
    intro h1
    rw [inv_pow, inv_mul_eq_one] at h1
    exact hds (h1 ▸ Subgroup.npow_mem_zpowers d _)
  have hst : ∀ i < q, (word d s a b i)⁻¹ * word d s a b (i + 1) =
      if i < a then d else if i = a then s else if i < a + 1 + b then d⁻¹ else s :=
    fun i hi => word_step d s a b i (by omega)
  obtain ⟨hc, hcnt⟩ := h.isCosetCycle_lift hp (Γ := Γ) (w := word d s a b) (by simp [word])
    (fun i hi => by rw [hst i hi]; split_ifs <;> assumption)
    (fun i hi j hj hij => by
      rw [hφ i hi, hφ j hj] at hij
      have := pow_inj hd (by split_ifs <;> omega) (by split_ifs <;> omega) hij
      split_ifs at this <;> omega)
    (by rw [hwq, map_mul, map_mul, map_mul, hν, mul_one, mul_one, map_inv, inv_mul_cancel])
    (by rw [hwq]; exact h.conj_mul_ne_one hq2 hd hν hν1)
  refine ⟨_, hc, fun x hx => ?_⟩
  rw [hcnt x, cnt]
  congr 1
  rw [sum_congr rfl fun i hi => by rw [hst i (mem_range.1 hi)], ← hab, sum_range_succ,
    sum_range_add, sum_range_succ]
  have s1 : ∑ i ∈ range a, (if (if i < a then d else if i = a then s else
      if i < a + 1 + b then d⁻¹ else s) ∈ x then 1 else 0) = a * (if d ∈ x then 1 else 0) := by
    rw [sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.1 hi)]]
    simp
  have s2 : ∑ i ∈ range b, (if (if a + 1 + i < a then d else if a + 1 + i = a then s else
      if a + 1 + i < a + 1 + b then d⁻¹ else s) ∈ x then 1 else 0) =
      b * (if d ∈ x then 1 else 0) := by
    have : ∀ i ∈ range b, (if (if a + 1 + i < a then d else if a + 1 + i = a then s else
        if a + 1 + i < a + 1 + b then d⁻¹ else s) ∈ x then 1 else 0) =
        if d ∈ x then 1 else 0 := by
      intro i hi
      have := mem_range.1 hi
      have e : (if a + 1 + i < a then d else if a + 1 + i = a then s else
          if a + 1 + i < a + 1 + b then d⁻¹ else s) = d⁻¹ := by
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [e]
      simp only [hx]
    rw [sum_congr rfl this]
    simp
  have e1 : (if a + 1 + b < a then d else if a + 1 + b = a then s else
      if a + 1 + b < a + 1 + b then d⁻¹ else s) = s := by
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (lt_irrefl _)]
  have e2 : (if a < a then d else if a = a then s else if a < a + 1 + b then d⁻¹ else s) = s := by
    rw [ite_eq_right (lt_irrefl a), ite_eq_left rfl]
  rw [s1, s2, e1, e2, show a + 1 + b + 1 - 2 = a + b by omega]
  ring

/-- **The cycle with `q - 1` steps of `d` and one of `s` in each turn**, when `s ≡ d` modulo the
kernel. -/
theorem IsPQ.exists_cycle_one (h : IsPQ p q φ) (hp : p.Prime) {Γ : Set G} {d s : G}
    (hd : φ d ≠ 1) (hs : φ s = φ d) (hds : s ≠ d) (hdΓ : d ∈ Γ) (hsΓ : s ∈ Γ) :
    ∃ c, IsCosetCycle Γ c ∧ ∀ x : Finset G, cnt x c (Fintype.card G) =
      p * ((q - 1) * (if d ∈ x then 1 else 0) + (if s ∈ x then 1 else 0)) := by
  obtain ⟨a, rfl⟩ : ∃ a, q = a + 1 := ⟨q - 1, by have := hq.1.pos; omega⟩
  let w : ℕ → G := fun i => if i ≤ a then d ^ i else d ^ a * s
  have hst : ∀ i < a + 1, (w i)⁻¹ * w (i + 1) = if i < a then d else s := by
    intro i hi
    simp only [w]
    rcases Nat.lt_or_ge i a with h' | h'
    · rw [ite_eq_left h'.le, ite_eq_left (by omega), ite_eq_left h', pow_succ,
        inv_mul_cancel_left]
    · obtain rfl : i = a := by omega
      rw [ite_eq_left le_rfl, ite_eq_right (by omega), ite_eq_right (by omega),
        inv_mul_cancel_left]
  have hwq : w (a + 1) = d⁻¹ * s := by
    simp only [w]
    rw [ite_eq_right (by omega), mul_left_inj, eq_inv_iff_mul_eq_one, ← pow_succ, h.pow_eq_one hd]
  obtain ⟨hc, hcnt⟩ := h.isCosetCycle_lift hp (Γ := Γ) (w := w) (by simp [w])
    (fun i hi => by rw [hst i hi]; split_ifs <;> assumption)
    (fun i hi j hj hij => by
      simp only [w] at hij
      rw [ite_eq_left (by omega), ite_eq_left (by omega), map_pow, map_pow] at hij
      exact pow_inj hd hi hj hij)
    (by rw [hwq, map_mul, map_inv, hs, inv_mul_cancel])
    (by rw [hwq, Ne, inv_mul_eq_one]; exact hds.symm)
  refine ⟨_, hc, fun x => ?_⟩
  rw [hcnt x, cnt]
  congr 1
  rw [sum_congr rfl fun i hi => by rw [hst i (mem_range.1 hi)], sum_range_succ,
    sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.1 hi)], ite_eq_right (lt_irrefl a)]
  simp

/-- **The path that walks each coset of the kernel by `n`** and steps by `s` between cosets. -/
theorem IsPQ.exists_path_ker (h : IsPQ p q φ) (hp : p.Prime) {Γ : Set G} {n s : G}
    (hn : φ n = 1) (hn1 : n ≠ 1) (hs : φ s ≠ 1) (hnΓ : n ∈ Γ) (hsΓ : s ∈ Γ) :
    ∃ c, IsCosetPath Γ ⊤ c ∧ ∀ x : Finset G, cnt x c (Fintype.card G - 1) =
      q * (p - 1) * (if n ∈ x then 1 else 0) + (q - 1) * (if s ∈ x then 1 else 0) := by
  have hord := h.orderOf_ker hp hn hn1
  have hpath : IsCosetPath Γ φ.ker (fun i => n ^ i) := by
    refine ⟨pow_zero n, fun i _ => ?_, fun i _ => φ.ker.pow_mem hn i, fun i hi j hj hij => ?_⟩
    · simpa [pow_succ] using hnΓ
    · rw [h.card_ker, ← hord] at hi hj
      exact pow_injOn_Iio_orderOf hi hj hij
  have hcard : q * Nat.card φ.ker = Nat.card (⊤ : Subgroup G) := by
    rw [h.card_ker, card_top, h.card, mul_comm]
  have hφ : ∀ i, φ (tr (n ^ (Nat.card φ.ker - 1)) (fun _ => s) i) = φ s ^ i := by
    intro i
    rw [tr_const, map_pow, map_mul, map_pow, hn, one_pow, one_mul]
  refine ⟨_, ext_isCosetPath hpath le_top (t := fun _ => s) (fun _ => hsΓ) hcard
    (fun _ _ => Subgroup.mem_top _) (fun i hi j hj hij => ?_), fun x => ?_⟩
  · rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, hφ, hφ] at hij
    exact pow_inj hs hi hj hij
  · rw [h.card, h.card_ker, mul_comm p q]
    rw [cnt_ext x (p := fun i => n ^ i) (pow_zero n) (fun _ => s) hp.pos q hq.1.pos]
    congr 1
    · rw [mul_assoc]
      congr 1
      simp [cnt, pow_succ]
    · split_ifs with hx <;> simp [hx]

end Lift

end FairOrderPQ
