module

public import KnownResults.Combinatorics.Graph.BicirculantFive

/-!
# Bicirculants: grids of components

Two steps `a`, of the first copy, and `b`, of the second copy, both leave the cell of `0` of a bicirculant, and
neither goes
where the other or its opposite goes. The cells they reach together have a cycle through them all, with two edges inside
each copy.

* `SimpleGraph.Grown.full`: `μ` full rows of `l` cells and `ρ < l` cells of one more row, when `ρ` is even or `μ = 2`.
* `SimpleGraph.Grown.shifted`: the same number of cells when `ρ` is odd and `μ ≥ 3`, with the rows after the first two
  moved by one column.
* **`SimpleGraph.SpokeRing.hasRichCycle_of_grid`**: the result.

**Source.** S. Bonvicini, T. Pisanski and A. Žitnik, preprints [arXiv:2510.23420](https://arxiv.org/abs/2510.23420)
(v1),
Lemma 3.2, pp. 7–10, and [arXiv:2604.21607](https://arxiv.org/abs/2604.21607) (v1), Lemmas 5.1–5.6, pp. 13–18. They go
through the theorem on Hamiltonian rose window graphs and an induction on the number of spokes; the proof here fills the
grid directly, and uses neither.
-/

@[expose] public section

namespace SimpleGraph

open scoped Pointwise

variable {n : ℕ} {R S T : Set (ZMod n)} {K : AddSubgroup (ZMod n)} {s a b : ZMod n} {N : ℕ}
  {w : ℕ → ZMod n ⊕ ZMod n} {B : ℕ → ℕ → Prop} {l μ ρ : ℕ}

namespace Grown

/-- The rows after a row free at an outer place, then `2 * m` cells of one more row. -/
theorem finish {A : ℕ → ℕ → Prop} {F : ℕ → ℕ → ℕ → Prop} {x r t k m : ℕ} (h : Grid R S T K s N w a b)
    (hB : GridInj K a b B) (g : Grown R S T K s w a b A F) (hAB : ∀ i j, A i j → B i j) (hl : 2 ≤ l)
    (hk : l % 2 = 0 ∨ k % 2 = 0) (hx : x = 0 ∨ x = 2) (hF : ∀ j, t ≤ j → j < t + l → F r j x) (hm : 2 * m ≤ l)
    (h₁ : ∀ i j, r < i → i ≤ r + k → t ≤ j → j < t + l → B i j ∧ ¬ A i j)
    (h₂ : ∀ j, t ≤ j → j < t + 2 * m → B (r + k + 1) j ∧ ¬ A (r + k + 1) j) :
    ∃ F', Grown R S T K s w a b (fun i j => A i j ∨ (r < i ∧ i ≤ r + k ∧ t ≤ j ∧ j < t + l) ∨
      (i = r + k + 1 ∧ t ≤ j ∧ j < t + 2 * m)) F' := by
  obtain ⟨x', hx', g1⟩ := rows h hB hl k hk g hAB hx hF h₁
  refine ⟨_, (g1.pairs h hB (fun i j h1 => ?_) (r := r + k) (t := t) hx' (.inl rfl) (.inr rfl) m
    fun c h1 h2 => ⟨⟨rfl, h1, by omega, rfl⟩, (h₂ c h1 h2).1, ?_⟩).mono (fun i j => or_assoc) fun _ _ _ h1 => h1⟩
  · rcases h1 with h1 | ⟨h1, h2, h3, h4⟩
    exacts [hAB _ _ h1, (h₁ _ _ h1 h2 h3 h4).1]
  · rintro (h3 | h3)
    exacts [(h₂ c h1 h2).2 h3, by omega]

/-- Three rows, or two rows and a part of the third one, from the nine cells. -/
theorem wide (h : Grid R S T K s N w a b) (hB : GridInj K a b B) (hl : 3 ≤ l) {m : ℕ} (hm : 3 + 2 * m ≤ l)
    (h₀ : ∀ i j, (i < 2 ∧ j < l) ∨ (i = 2 ∧ j < 3 + 2 * m) → B i j) :
    Grown R S T K s w a b (fun i j => (i < 2 ∧ j < l) ∨ (i = 2 ∧ j < 3 + 2 * m))
      (fun i j p => i = 2 ∧ j < 3 + 2 * m ∧ p = 0) := by
  have g := Grown.nine h hB fun i j hi hj => h₀ i j (by omega)
  obtain ⟨q, -, -, g1⟩ := g.widen h hB (fun i j h1 => h₀ i j (by omega)) (c := 2) (q := 3) (.inr rfl)
    (fun i hi => .inl ⟨hi, rfl, rfl⟩) (l - 3) fun i j h1 h2 h3 => ⟨h₀ i j (by omega), by omega⟩
  exact (g1.pairs h hB (fun i j h1 => h₀ i j (by omega)) (r := 1) (t := 3) (x := 2) (.inr rfl) (.inl rfl) (.inr rfl) m
    fun c h1 h2 => ⟨.inr (.inl ⟨rfl, by omega, by omega, rfl⟩), h₀ _ _ (by omega), by omega⟩).mono
    (fun i j => by omega) fun i j p h1 => by
      rcases Nat.lt_or_ge j 3 with h2 | h2
      · exact .inl ⟨.inl ⟨.inr ⟨h1.1, h2, h1.2.2⟩, by omega⟩, by omega⟩
      · exact .inr ⟨h1.1, h2, by omega, .inl (by omega)⟩

/-- Two full rows. -/
theorem two (h : Grid R S T K s N w a b) (hB : GridInj K a b B) (hl : 2 ≤ l) (h₀ : ∀ i j, i < 2 → j < l → B i j) :
    ∃ q, (q = 1 ∨ q = 3) ∧ (q + 2 * l) % 4 = 3 ∧ Grown R S T K s w a b (fun i j => i < 2 ∧ j < l)
      (fun i j p => (i = 1 ∧ j < l ∧ p = 2) ∨ (i < 2 ∧ j + 1 = l ∧ p = q)) := by
  have g := Grown.square h hB fun i j hi hj => h₀ i j hi (by omega)
  obtain ⟨q, h1, h2, g1⟩ := g.widen h hB (fun i j h1 => h₀ i j (by omega) (by omega)) (c := 1) (q := 3) (.inr rfl)
    (fun i hi => ⟨hi, by omega, .inr rfl⟩) (l - 2) fun i j h1 h2 h3 => ⟨h₀ i j h1 (by omega), by omega⟩
  refine ⟨q, h1, by omega, g1.mono (fun i j => by omega) fun i j p h1 => by omega⟩

theorem full (h : Grid R S T K s N w a b) (hl : 2 ≤ l) (hμ : 2 ≤ μ) (hρ : ρ < l)
    (hB : GridInj K a b fun i j => (i < μ ∧ j < l) ∨ (i = μ ∧ j < ρ)) (hp : ρ % 2 = 0 ∨ (μ = 2 ∧ ρ ≠ 1)) :
    ∃ F, Grown R S T K s w a b (fun i j => (i < μ ∧ j < l) ∨ (i = μ ∧ j < ρ)) F := by
  rcases Nat.mod_two_eq_zero_or_one ρ with h1 | h1
  · by_cases h2 : l % 2 = 0 ∨ μ % 2 = 0
    · obtain ⟨q, -, -, g⟩ := two h hB hl fun i j hi hj => .inl (by omega)
      obtain ⟨F, g1⟩ := g.finish h hB (fun i j h1 => .inl (by omega)) (r := 1) (t := 0) (k := μ - 2) (m := ρ / 2) hl
        (by omega) (x := 2) (.inr rfl) (fun j _ h2 => .inl ⟨rfl, by omega, rfl⟩) (by omega)
        (fun i j h1 h2 h3 h4 => by omega) (fun j h1 h2 => by omega)
      exact ⟨_, g1.mono (fun i j => by omega) fun _ _ _ h => h⟩
    · have g := wide h hB (l := l) (m := (l - 3) / 2) (by omega) (by omega) fun i j h1 => .inl (by omega)
      obtain ⟨F, g1⟩ := g.finish h hB (fun i j h1 => .inl (by omega)) (r := 2) (t := 0) (k := μ - 3) (m := ρ / 2) hl
        (by omega) (x := 0) (.inl rfl) (fun j _ h2 => ⟨rfl, by omega, rfl⟩) (by omega)
        (fun i j h1 h2 h3 h4 => by omega) (fun j h1 h2 => by omega)
      exact ⟨_, g1.mono (fun i j => by omega) fun _ _ _ h => h⟩
  · have g := wide h hB (l := l) (m := (ρ - 3) / 2) (by omega) (by omega) fun i j h1 => by omega
    exact ⟨_, g.mono (fun i j => by omega) fun _ _ _ h => h⟩

/-- An odd number of rows of odd length. -/
private theorem shifted₁ (h : Grid R S T K s N w a b) (hl : 2 ≤ l) (hμ : 3 ≤ μ) (hρ : ρ < l) (hp : ρ % 2 = 1)
    (hlo : l % 2 = 1) (hμo : μ % 2 = 1)
    (hB : GridInj K a b fun i j => (i < 2 ∧ j < l) ∨ (i = 1 ∧ j = l) ∨ (2 ≤ i ∧ i < μ ∧ 1 ≤ j ∧ j ≤ l) ∨
      (i = μ ∧ 1 ≤ j ∧ j < ρ)) :
    ∃ F, Grown R S T K s w a b (fun i j => (i < 2 ∧ j < l) ∨ (i = 1 ∧ j = l) ∨
      (2 ≤ i ∧ i < μ ∧ 1 ≤ j ∧ j ≤ l) ∨ (i = μ ∧ 1 ≤ j ∧ j < ρ)) F := by
  obtain ⟨q, hq, hql, g⟩ := two h hB hl fun i j hi hj => .inl ⟨hi, hj⟩
  obtain ⟨c, rfl⟩ : ∃ c, l = c + 1 := ⟨l - 1, by omega⟩
  have g1 := g.pairs h hB (fun i j h1 => by omega) (r := 1) (t := 1) (x := 2) (.inr rfl) (.inr rfl) (.inr rfl) (c / 2)
    fun j h1 h2 => ⟨.inl ⟨rfl, by omega, rfl⟩, by omega, by omega⟩
  have g2 := g1.beside h hB (fun i j h1 => by omega) (i := 1) (j := c) (x := 1) (u₀ := 2) (.inl rfl) (.inr rfl)
    (.inl ⟨.inr (by omega), by omega⟩) (.inr (by omega)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  obtain ⟨F, g3⟩ := g2.finish h hB (fun i j h1 => by omega) (r := 2) (t := 1) (k := μ - 3) (m := ρ / 2) hl
    (by omega) (x := 0) (.inl rfl) (fun j h1 h2 => by
      rcases Nat.lt_or_ge c j with h3 | h3
      · exact .inr (.inr (by omega))
      · exact .inl ⟨.inr (by omega), by omega, by omega⟩) (by omega)
    (fun i j h1 h2 h3 h4 => by omega) (fun j h1 h2 => by omega)
  exact ⟨_, g3.mono (fun i j => by omega) fun _ _ _ h => h⟩

/-- An even number of rows of odd length. -/
private theorem shifted₂ (h : Grid R S T K s N w a b) (hl : 2 ≤ l) (hμ : 3 ≤ μ) (hρ : ρ < l) (hp : ρ % 2 = 1)
    (hlo : l % 2 = 1) (hμo : μ % 2 = 0)
    (hB : GridInj K a b fun i j => (i < 2 ∧ j < l) ∨ (i = 1 ∧ j = l) ∨ (2 ≤ i ∧ i < μ ∧ 1 ≤ j ∧ j ≤ l) ∨
      (i = μ ∧ 1 ≤ j ∧ j < ρ)) :
    ∃ F, Grown R S T K s w a b (fun i j => (i < 2 ∧ j < l) ∨ (i = 1 ∧ j = l) ∨
      (2 ≤ i ∧ i < μ ∧ 1 ≤ j ∧ j ≤ l) ∨ (i = μ ∧ 1 ≤ j ∧ j < ρ)) F := by
  obtain ⟨q, hq, hql, g⟩ := two h hB hl fun i j hi hj => .inl ⟨hi, hj⟩
  obtain ⟨c, rfl⟩ : ∃ c, l = c + 1 := ⟨l - 1, by omega⟩
  have g1 := g.corner h hB (fun i j h1 => by omega) (i := 1) (j := c) (.inl ⟨rfl, by omega, rfl⟩)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have g2 := g1.pairs h hB (fun i j h1 => by omega) (r := 1) (t := 2) (x := 2) (u₀ := 1) (ε := 0) (.inr rfl) (.inl rfl)
    (.inl rfl) (c / 2 - 1) fun j h1 h2 => ⟨.inl ⟨.inl ⟨rfl, by omega, rfl⟩, by omega⟩, by omega, by omega⟩
  have g3 := g2.pairs h hB (fun i j h1 => by omega) (r := 2) (t := 2) (x := 0) (u₀ := 1) (ε := 0) (.inl rfl) (.inl rfl)
    (.inl rfl) (c / 2) fun j h1 h2 => ⟨by
      rcases Nat.lt_or_ge j c with h3 | h3
      · exact .inr (by omega)
      · exact .inl ⟨.inr (by omega), by omega⟩, by omega, by omega⟩
  have g4 := g3.beside' h hB (fun i j h1 => by omega) (i := 2) (j := 1) (x := 3) (u₀ := 0) (.inr rfl) (.inl rfl)
    (.inl ⟨by
      rcases Nat.lt_or_ge 2 c with h3 | h3
      · exact .inr (by omega)
      · exact .inl ⟨.inr (by omega), by omega⟩, by omega⟩)
    (.inr (by omega)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  obtain ⟨F, g5⟩ := g4.finish h hB (fun i j h1 => by omega) (r := 3) (t := 1) (k := μ - 4) (m := ρ / 2) hl
    (by omega) (x := 2) (.inr rfl) (fun j h1 h2 => by
      rcases Nat.lt_or_ge 1 j with h3 | h3
      · exact .inl ⟨.inr (by omega), by omega, by omega⟩
      · exact .inr (.inr (by omega))) (by omega)
    (fun i j h1 h2 h3 h4 => by omega) (fun j h1 h2 => by omega)
  exact ⟨_, g5.mono (fun i j => by omega) fun _ _ _ h => h⟩

/-- Rows of even length. -/
private theorem shifted₃ (h : Grid R S T K s N w a b) (hl : 2 ≤ l) (hμ : 3 ≤ μ) (hρ : ρ < l) (hp : ρ % 2 = 1)
    (hlo : l % 2 = 0)
    (hB : GridInj K a b fun i j => (i < 2 ∧ j < l) ∨ (i = 1 ∧ j = l) ∨ (2 ≤ i ∧ i < μ ∧ 1 ≤ j ∧ j ≤ l) ∨
      (i = μ ∧ 1 ≤ j ∧ j < ρ)) :
    ∃ F, Grown R S T K s w a b (fun i j => (i < 2 ∧ j < l) ∨ (i = 1 ∧ j = l) ∨
      (2 ≤ i ∧ i < μ ∧ 1 ≤ j ∧ j ≤ l) ∨ (i = μ ∧ 1 ≤ j ∧ j < ρ)) F := by
  obtain ⟨q, hq, hql, g⟩ := two h hB hl fun i j hi hj => .inl ⟨hi, hj⟩
  obtain ⟨c, rfl⟩ : ∃ c, l = c + 1 := ⟨l - 1, by omega⟩
  have g1 := g.corner h hB (fun i j h1 => by omega) (i := 1) (j := c) (.inl ⟨rfl, by omega, rfl⟩)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have g2 := g1.pairs h hB (fun i j h1 => by omega) (r := 1) (t := 1) (x := 2) (.inr rfl) (.inl rfl)
    (.inr rfl) (c / 2) fun j h1 h2 => ⟨.inl ⟨.inl ⟨rfl, by omega, rfl⟩, by omega⟩, by omega, by omega⟩
  obtain ⟨F, g3⟩ := g2.finish h hB (fun i j h1 => by omega) (r := 2) (t := 1) (k := μ - 3) (m := ρ / 2) hl
    (by omega) (x := 0) (.inl rfl) (fun j h1 h2 => by
      rcases Nat.lt_or_ge j c with h3 | h3
      · exact .inr (by omega)
      · exact .inl ⟨.inr (by omega), by omega⟩) (by omega)
    (fun i j h1 h2 h3 h4 => by omega) (fun j h1 h2 => by omega)
  exact ⟨_, g3.mono (fun i j => by omega) fun _ _ _ h => h⟩

theorem shifted (h : Grid R S T K s N w a b) (hl : 2 ≤ l) (hμ : 3 ≤ μ) (hρ : ρ < l) (hp : ρ % 2 = 1)
    (hB : GridInj K a b fun i j => (i < 2 ∧ j < l) ∨ (i = 1 ∧ j = l) ∨ (2 ≤ i ∧ i < μ ∧ 1 ≤ j ∧ j ≤ l) ∨
      (i = μ ∧ 1 ≤ j ∧ j < ρ)) :
    ∃ F, Grown R S T K s w a b (fun i j => (i < 2 ∧ j < l) ∨ (i = 1 ∧ j = l) ∨
      (2 ≤ i ∧ i < μ ∧ 1 ≤ j ∧ j ≤ l) ∨ (i = μ ∧ 1 ≤ j ∧ j < ρ)) F := by
  rcases Nat.mod_two_eq_zero_or_one l with h1 | h1
  · exact shifted₃ h hl hμ hρ hp h1 hB
  rcases Nat.mod_two_eq_zero_or_one μ with h2 | h2
  · exact shifted₂ h hl hμ hρ hp h1 h2 hB
  · exact shifted₁ h hl hμ hρ hp h1 h2 hB

theorem hasRichCycle {A : ℕ → ℕ → Prop} {F : ℕ → ℕ → ℕ → Prop} {L : AddSubgroup (ZMod n)}
    (g : Grown R S T K s w a b A F) (hL : ∀ x, x ∈ L ↔ ∃ i j, A i j ∧ x - (i • b + j • a) ∈ K) :
    HasRichCycle R S T L s := by
  obtain ⟨E, hE, hr, -⟩ := g
  refine ⟨E, ?_, hr⟩
  convert hE using 1
  ext v
  rcases v with v | v
  · exact hL v
  · exact (hL (v - s)).trans (by simp only [bicirculantCell, Set.mem_ofPred_eq]; rfl)

end Grown

namespace SpokeRing

/-- The multiples of `a` in `K`. -/
private theorem nsmul_mem_iff (k : ℕ) : k • a ∈ K ↔ addOrderOf (a : ZMod n ⧸ K) ∣ k := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]

private theorem sub_mem_iff {i j : ℕ} (hij : i ≤ j) : j • a - i • a ∈ K ↔ addOrderOf (a : ZMod n ⧸ K) ∣ j - i := by
  rw [← nsmul_mem_iff, sub_nsmul _ hij, sub_eq_add_neg]

private theorem mem_sup_iff [NeZero n] (x : ZMod n) :
    x ∈ K ⊔ AddSubgroup.zmultiples a ↔ ∃ k < addOrderOf (a : ZMod n ⧸ K), x - k • a ∈ K := by
  have hg : 0 < addOrderOf (a : ZMod n ⧸ K) := addOrderOf_pos _
  obtain ⟨l, -, hcov⟩ := exists_translates K a
  rw [hcov]
  constructor
  · rintro ⟨j, -, hj⟩
    refine ⟨j % addOrderOf (a : ZMod n ⧸ K), Nat.mod_lt _ hg, ?_⟩
    have h1 := (sub_mem_iff (K := K) (a := a) (Nat.mod_le j (addOrderOf (a : ZMod n ⧸ K)))).2 (Nat.dvd_sub_mod j)
    have h2 := K.add_mem hj h1
    rwa [sub_add_sub_cancel] at h2
  · rintro ⟨k, -, hk⟩
    refine (hcov x).1 ?_
    have h1 := AddSubgroup.add_mem_sup hk (AddSubgroup.nsmul_mem_zmultiples a k)
    rwa [sub_add_cancel] at h1

/-- The second step goes `l` cells further than the first one, in a ring of cells: all lengths but `2 * l + 1`. -/
private theorem hasRichCycle_of_multiple [NeZero n] (h : SpokeRing S K s N w) (ha : a ∈ R) (hb : b ∈ T) (hbK : b ∉ K)
    (hl : 2 ≤ l) (hab : b - l • a ∈ K) (hg : 2 * l ≤ addOrderOf (a : ZMod n ⧸ K))
    (hne : addOrderOf (a : ZMod n ⧸ K) ≠ 2 * l + 1) : HasRichCycle R S T (K ⊔ AddSubgroup.zmultiples a) s := by
  set g := addOrderOf (a : ZMod n ⧸ K) with hgdef
  have hG : Grid R S T K s N w a b := ⟨h, ha, by
    rintro rfl
    have := (nsmul_mem_iff (K := K) (a := (0 : ZMod n)) 1).1 (by simp)
    have := Nat.le_of_dvd one_pos this
    omega, hb, by rintro rfl; exact hbK K.zero_mem⟩
  -- the cell of `(i, j)` is the one of the multiple `i * l + j`
  have hcell : ∀ i j : ℕ, i • b + j • a - (i * l + j) • a ∈ K := fun i j => by
    have h1 := K.nsmul_mem hab i
    rwa [nsmul_sub, smul_smul, ← add_sub_add_right_eq_sub _ _ (j • a), ← add_nsmul] at h1
  have hinj : ∀ {A : ℕ → ℕ → Prop}, (∀ i j, A i j → i * l + j < g) →
      (∀ i j i' j', A i j → A i' j' → i * l + j = i' * l + j' → i = i' ∧ j = j') → GridInj K a b A := by
    intro A h1 h2 i j i' j' h3 h4 h5
    refine h2 i j i' j' h3 h4 ?_
    have h6 : (i * l + j) • a - (i' * l + j') • a ∈ K := by
      have := K.add_mem (K.sub_mem h5 (hcell i j)) (hcell i' j')
      convert this using 1
      abel
    have h7 := h1 _ _ h3
    have h8 := h1 _ _ h4
    rcases Nat.le_total (i * l + j) (i' * l + j') with h9 | h9
    · have h10 := (sub_mem_iff (K := K) (a := a) h9).1 (by rw [← neg_sub]; exact K.neg_mem h6)
      have := Nat.eq_zero_of_dvd_of_lt h10 (by omega)
      omega
    · have h10 := (sub_mem_iff h9).1 h6
      have := Nat.eq_zero_of_dvd_of_lt h10 (by omega)
      omega
  have hcov : ∀ {A : ℕ → ℕ → Prop}, (∀ i j, A i j → i * l + j < g) → (∀ k < g, ∃ i j, A i j ∧ i * l + j = k) →
      ∀ x, x ∈ K ⊔ AddSubgroup.zmultiples a ↔ ∃ i j, A i j ∧ x - (i • b + j • a) ∈ K := by
    intro A h1 h2 x
    rw [mem_sup_iff]
    constructor
    · rintro ⟨k, hk, hx⟩
      obtain ⟨i, j, h3, rfl⟩ := h2 k hk
      refine ⟨i, j, h3, ?_⟩
      have := K.sub_mem hx (hcell i j)
      rwa [sub_sub_sub_cancel_right] at this
    · rintro ⟨i, j, h3, hx⟩
      refine ⟨_, h1 i j h3, ?_⟩
      have := K.add_mem hx (hcell i j)
      rwa [sub_add_sub_cancel] at this
  have hdiv := Nat.div_add_mod' g l
  have hmod := Nat.mod_lt g (show 0 < l by omega)
  have hμ : 2 ≤ g / l := (Nat.le_div_iff_mul_le (by omega)).2 hg
  set μ := g / l with hμdef
  set ρ := g % l with hρdef
  have hrow : ∀ {i i' : ℕ}, i < i' → i * l + l ≤ i' * l := fun {i i'} h1 => by
    have := Nat.mul_le_mul_right l h1
    rwa [Nat.succ_mul] at this
  by_cases hp : ρ % 2 = 0 ∨ (μ = 2 ∧ ρ ≠ 1)
  · have h1 : ∀ i j, (i < μ ∧ j < l) ∨ (i = μ ∧ j < ρ) → i * l + j < g := by
      rintro i j (⟨h1, h2⟩ | ⟨rfl, h2⟩)
      · have := hrow h1; omega
      · omega
    obtain ⟨F, g1⟩ := Grown.full hG hl hμ hmod (hinj h1 fun i j i' j' h2 h3 h4 => by
      rcases Nat.lt_trichotomy i i' with h5 | rfl | h5
      · have := hrow h5; omega
      · omega
      · have := hrow h5; omega) hp
    refine g1.hasRichCycle (hcov h1 fun k hk => ⟨k / l, k % l, ?_, Nat.div_add_mod' k l⟩)
    have h2 := Nat.div_add_mod' k l
    have h3 := Nat.mod_lt k (show 0 < l by omega)
    rcases Nat.lt_trichotomy (k / l) μ with h5 | h5 | h5
    · exact .inl ⟨h5, h3⟩
    · rw [h5] at h2 ⊢; omega
    · have := hrow h5; omega
  · have hμ3 : 3 ≤ μ := by
      rcases Nat.lt_or_ge 2 μ with h1 | h1
      · exact h1
      · have h2 : μ = 2 := by omega
        rw [h2] at hdiv
        omega
    have h1 : ∀ i j, (i < 2 ∧ j < l) ∨ (i = 1 ∧ j = l) ∨ (2 ≤ i ∧ i < μ ∧ 1 ≤ j ∧ j ≤ l) ∨ (i = μ ∧ 1 ≤ j ∧ j < ρ) →
        i * l + j < g := by
      rintro i j (⟨h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, h3, h4⟩ | ⟨rfl, h2, h3⟩)
      · have := hrow (show i < μ by omega); omega
      · have := hrow (show 1 < 2 by omega); have := hrow (show 2 < μ by omega); omega
      · have := hrow h2; omega
      · omega
    obtain ⟨F, g1⟩ := Grown.shifted hG hl hμ3 hmod (by omega) (hinj h1 fun i j i' j' h2 h3 h4 => by
      rcases Nat.lt_trichotomy i i' with h5 | rfl | h5
      · have := hrow h5; omega
      · omega
      · have := hrow h5; omega)
    refine g1.hasRichCycle (hcov h1 fun k hk => ?_)
    rcases Nat.lt_trichotomy k l with h2 | h2 | h2
    · exact ⟨0, k, .inl ⟨by omega, h2⟩, by omega⟩
    · exact ⟨1, 0, .inl ⟨by omega, by omega⟩, by omega⟩
    · have h3 := Nat.div_add_mod' (k - 1) l
      have h4 := Nat.mod_lt (k - 1) (show 0 < l by omega)
      refine ⟨(k - 1) / l, (k - 1) % l + 1, ?_, by omega⟩
      have h5 : 1 ≤ (k - 1) / l := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
      rcases Nat.lt_trichotomy ((k - 1) / l) μ with h6 | h6 | h6
      · omega
      · rw [h6] at h3 ⊢; omega
      · have := hrow h6; omega

/-- The second step goes `l` cells further than the first one. For `2 * l + 1` cells the two copies are exchanged. -/
private theorem hasRichCycle_of_multiple' [NeZero n] {N' : ℕ} {w' : ℕ → ZMod n ⊕ ZMod n} (h : SpokeRing S K s N w)
    (h' : SpokeRing (-S) K (-s) N' w') (ha : a ∈ R) (ha' : -a ∈ R) (hb : b ∈ T) (hbK : b ∉ K)
    (hl : 2 ≤ l) (hab : b - l • a ∈ K) (hg : 2 * l ≤ addOrderOf (a : ZMod n ⧸ K)) :
    HasRichCycle R S T (K ⊔ AddSubgroup.zmultiples a) s := by
  by_cases hne : addOrderOf (a : ZMod n ⧸ K) = 2 * l + 1
  swap
  · exact h.hasRichCycle_of_multiple ha hb hbK hl hab hg hne
  rcases Nat.lt_or_ge 2 l with hl3 | hl3
  · -- twice `b` goes where `-a` goes
    have hla : (2 * l + 1) • a ∈ K := by rw [nsmul_mem_iff, hne]
    have h2 : -a - 2 • b ∈ K := by
      have := K.neg_mem (K.add_mem (K.nsmul_mem hab 2) hla)
      convert this using 1
      rw [nsmul_sub, smul_smul, add_nsmul, one_nsmul]
      abel
    have hk : ∀ k : ℕ, k • b ∈ K ↔ k • a ∈ K := fun k => by
      constructor
      · intro h3
        have := K.neg_mem (K.add_mem (K.nsmul_mem h2 k) (K.nsmul_mem h3 2))
        convert this using 1
        rw [nsmul_sub, smul_neg, smul_smul, smul_smul, Nat.mul_comm k 2]
        abel
      · intro h3
        have := K.add_mem (K.nsmul_mem hab k) (K.nsmul_mem h3 l)
        convert this using 1
        rw [nsmul_sub, smul_smul, smul_smul, Nat.mul_comm k l]
        abel
    have hord : addOrderOf (b : ZMod n ⧸ K) = addOrderOf (a : ZMod n ⧸ K) :=
      Nat.dvd_antisymm ((nsmul_mem_iff _).1 ((hk _).2 ((nsmul_mem_iff _).2 dvd_rfl)))
        ((nsmul_mem_iff _).1 ((hk _).1 ((nsmul_mem_iff _).2 dvd_rfl)))
    have hsup : K ⊔ AddSubgroup.zmultiples b = K ⊔ AddSubgroup.zmultiples a := by
      refine le_antisymm (sup_le le_sup_left (AddSubgroup.zmultiples_le_of_mem ?_))
        (sup_le le_sup_left (AddSubgroup.zmultiples_le_of_mem ?_))
      · have := AddSubgroup.add_mem_sup hab (AddSubgroup.nsmul_mem_zmultiples a l)
        rwa [sub_add_cancel] at this
      · have := AddSubgroup.neg_mem _ (AddSubgroup.add_mem_sup h2 (AddSubgroup.nsmul_mem_zmultiples b 2))
        rwa [sub_add_cancel, neg_neg] at this
    have haK : -a ∉ K := fun h3 => by
      have := (nsmul_mem_iff (K := K) (a := a) 1).1 (by simpa using h3)
      have := Nat.le_of_dvd one_pos this
      omega
    have h3 := (h'.hasRichCycle_of_multiple (R := T) (T := R) hb ha' haK le_rfl h2 (by omega) (by omega)).swap
    rwa [neg_neg, neg_neg, hsup] at h3
  · obtain rfl : l = 2 := by omega
    refine h.hasRichCycle_of_five ha hb (by rintro rfl; exact hbK K.zero_mem) hab (fun i j hij hj x h1 h2 => ?_)
      fun x => ?_
    · have h3 := (sub_mem_iff (K := K) (a := a) hij.le).1 (by simpa using K.sub_mem h1 h2)
      rw [hne] at h3
      have := Nat.le_of_dvd (by omega) h3
      omega
    · rw [mem_sup_iff, hne]
      exact ⟨fun ⟨k, hk, h1⟩ => ⟨k, by omega, h1⟩, fun ⟨k, hk, h1⟩ => ⟨k, by omega, h1⟩⟩

/-- **A grid of cells.** Neither step stays in the cell of `0`, and the second one does not go where the first one or
its
opposite goes. -/
theorem hasRichCycle_of_grid [NeZero n] {N' : ℕ} {w' : ℕ → ZMod n ⊕ ZMod n} (h : SpokeRing S K s N w)
    (h' : SpokeRing (-S) K (-s) N' w') (ha : a ∈ R) (ha' : -a ∈ R) (hb : b ∈ T) (hb' : -b ∈ T) (haK : a ∉ K)
    (hbK : b ∉ K) (hsub : b - a ∉ K) (hadd : b + a ∉ K) :
    HasRichCycle R S T (K ⊔ AddSubgroup.zmultiples a ⊔ AddSubgroup.zmultiples b) s := by
  by_cases hmem : b ∈ K ⊔ AddSubgroup.zmultiples a
  · rw [sup_eq_left.2 (AddSubgroup.zmultiples_le_of_mem hmem)]
    obtain ⟨k, hk, hbk⟩ := (mem_sup_iff b).1 hmem
    have hga : addOrderOf (a : ZMod n ⧸ K) • a ∈ K := (nsmul_mem_iff _).2 dvd_rfl
    set g := addOrderOf (a : ZMod n ⧸ K) with hgdef
    have k0 : k ≠ 0 := by rintro rfl; exact hbK (by simpa using hbk)
    have k1 : k ≠ 1 := by rintro rfl; exact hsub (by simpa using hbk)
    have hneg : -b - (g - k) • a ∈ K := by
      have := K.neg_mem (K.add_mem hbk hga)
      convert this using 1
      rw [sub_nsmul _ hk.le]
      abel
    have k2 : g - k ≠ 1 := fun h1 => hadd (by
      rw [h1, one_nsmul] at hneg
      have := K.neg_mem hneg
      rwa [neg_sub, sub_neg_eq_add, add_comm] at this)
    rcases Nat.le_total (2 * k) g with h1 | h1
    · exact h.hasRichCycle_of_multiple' h' ha ha' hb hbK (by omega) hbk h1
    · exact h.hasRichCycle_of_multiple' h' ha ha' hb' (fun h2 => hbK (by simpa using h2)) (l := g - k) (by omega) hneg
        (by omega)
  · obtain ⟨l, hdis, hcov⟩ := exists_translates K a
    obtain ⟨m, hdis', hcov'⟩ := exists_translates (K ⊔ AddSubgroup.zmultiples a) b
    have hl : 1 ≤ l := by
      refine Nat.pos_of_ne_zero fun hl => haK ?_
      obtain ⟨j, hj, h1⟩ := (hcov a).1 (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples a))
      obtain rfl : j = 0 := by omega
      simpa using h1
    have hm : 1 ≤ m := by
      refine Nat.pos_of_ne_zero fun hm => hmem ?_
      obtain ⟨j, hj, h1⟩ := (hcov' b).1 (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples b))
      obtain rfl : j = 0 := by omega
      simpa using h1
    have hG : Grid R S T K s N w a b :=
      ⟨h, ha, by rintro rfl; exact haK K.zero_mem, hb, by rintro rfl; exact hbK K.zero_mem⟩
    have hle : K ≤ K ⊔ AddSubgroup.zmultiples a := le_sup_left
    have hja : ∀ j : ℕ, j • a ∈ K ⊔ AddSubgroup.zmultiples a := fun j =>
      AddSubgroup.mem_sup_right (AddSubgroup.nsmul_mem_zmultiples a j)
    have hne : ∀ i j i' j' : ℕ, i < i' → i' ≤ m → i • b + j • a - (i' • b + j' • a) ∉ K := by
      intro i j i' j' h1 h2 h3
      refine hdis' i i' h1 h2 (i • b + j • a) (by simpa using hja j) ?_
      have := AddSubgroup.add_mem _ (hle h3) (hja j')
      convert this using 1
      abel
    obtain ⟨F, g⟩ := Grown.full (l := l + 1) (μ := m + 1) (ρ := 0) hG (by omega) (by omega) (by omega) (by
      intro i j i' j' h1 h2 h3
      rcases Nat.lt_trichotomy i i' with h4 | rfl | h4
      · exact absurd h3 (hne _ _ _ _ h4 (by omega))
      · refine ⟨rfl, ?_⟩
        rw [add_sub_add_left_eq_sub] at h3
        rcases Nat.lt_trichotomy j j' with h5 | h5 | h5
        · exact absurd h3 (hdis j j' h5 (by omega) (j • a) (by simp))
        · exact h5
        · exact absurd (by simpa using K.neg_mem h3) (hdis j' j h5 (by omega) (j' • a) (by simp))
      · exact absurd (by simpa using K.neg_mem h3) (hne _ j' _ j h4 (by omega))) (.inl rfl)
    refine g.hasRichCycle fun x => ?_
    rw [hcov']
    constructor
    · rintro ⟨i, hi, hx⟩
      obtain ⟨j, hj, hx⟩ := (hcov _).1 hx
      exact ⟨i, j, by omega, by rwa [← sub_sub]⟩
    · rintro ⟨i, j, hij, hx⟩
      exact ⟨i, by omega, (hcov _).2 ⟨j, by omega, by rwa [sub_sub]⟩⟩

end SpokeRing

end SimpleGraph
