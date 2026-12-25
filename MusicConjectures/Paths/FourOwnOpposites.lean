module

public import MusicConjectures.Paths.FourOwnStocks1
public import MusicConjectures.Paths.FourOwnStocks2
public import MusicConjectures.Paths.FourOwnStocks3
public import MusicConjectures.Paths.FourOwnStocks4
public import MusicConjectures.Paths.FourOwnStocks5

/-!
# Six neighbours, four of them their own opposites

**`isHamiltonDecomposableInto_of_four_own_opposites`**: `s`, `a`, `b`, `c` and `d` generate a
finite commutative group, with `2 a = 2 b = 2 c = 2 d = 0`, and `s`, `-s`, `a`, `b`, `c`, `d`
are six different elements other than 0. The graph splits into three Hamilton cycles. The size
of the group does not matter.

The four reach a layer of 8 or 16 places, and `s` climbs from layer to layer. Up to the names,
the four have the sum 0, or one of them is the sum of two others, or they have no relation. For
each of these three kinds, each closing and each parity of the number of layers, the kernel has
checked a start and a block of two layers (`FourOwnStocks1.lean` to `FourOwnStocks5.lean`).
-/

@[expose] public section

namespace TurnBlocks

open SimpleGraph

universe v

namespace Four

theorem exists_sum (c : Eight) {n : ℕ} (hn : 2 ≤ n) (h : n = 2 → c ≠ 0) :
    ∃ T : Turn, T.Good (twoRounds sumOne sumTwo) climbFirst (Equiv.addRight c) 0 sumRank ∧
      ∃ k, n = T.n + k * T.d := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 + k * 2 ∨ n = 3 + k * 2 := ⟨(n - 2) / 2, by omega⟩
  obtain ⟨c1, c2, c3⟩ := c
  fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;> rcases hk with hk | hk
  · obtain _ | k := k
    · exact absurd rfl (h hk)
    · exact ⟨sum0even, sum0even_good, k, hk.trans (by change _ = 4 + k * 2; omega)⟩
  · exact ⟨sum0odd, sum0odd_good, k, hk⟩
  · exact ⟨sum4even, sum4even_good, k, hk⟩
  · exact ⟨sum4odd, sum4odd_good, k, hk⟩
  · exact ⟨sum2even, sum2even_good, k, hk⟩
  · exact ⟨sum2odd, sum2odd_good, k, hk⟩
  · exact ⟨sum6even, sum6even_good, k, hk⟩
  · exact ⟨sum6odd, sum6odd_good, k, hk⟩
  · exact ⟨sum1even, sum1even_good, k, hk⟩
  · exact ⟨sum1odd, sum1odd_good, k, hk⟩
  · exact ⟨sum5even, sum5even_good, k, hk⟩
  · exact ⟨sum5odd, sum5odd_good, k, hk⟩
  · exact ⟨sum3even, sum3even_good, k, hk⟩
  · exact ⟨sum3odd, sum3odd_good, k, hk⟩
  · exact ⟨sum7even, sum7even_good, k, hk⟩
  · exact ⟨sum7odd, sum7odd_good, k, hk⟩

theorem exists_pair (c : Eight) {n : ℕ} (hn : 2 ≤ n) (h : n = 2 → c ≠ 0) :
    ∃ T : Turn, T.Good (twoRounds pairOne pairTwo) climbFirst (Equiv.addRight c) 0 pairRank ∧
      ∃ k, n = T.n + k * T.d := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 + k * 2 ∨ n = 3 + k * 2 := ⟨(n - 2) / 2, by omega⟩
  obtain ⟨c1, c2, c3⟩ := c
  fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;> rcases hk with hk | hk
  · obtain _ | k := k
    · exact absurd rfl (h hk)
    · exact ⟨pair0even, pair0even_good, k, hk.trans (by change _ = 4 + k * 2; omega)⟩
  · exact ⟨pair0odd, pair0odd_good, k, hk⟩
  · exact ⟨pair4even, pair4even_good, k, hk⟩
  · exact ⟨pair4odd, pair4odd_good, k, hk⟩
  · exact ⟨pair2even, pair2even_good, k, hk⟩
  · exact ⟨pair2odd, pair2odd_good, k, hk⟩
  · exact ⟨pair6even, pair6even_good, k, hk⟩
  · exact ⟨pair6odd, pair6odd_good, k, hk⟩
  · exact ⟨pair1even, pair1even_good, k, hk⟩
  · exact ⟨pair1odd, pair1odd_good, k, hk⟩
  · exact ⟨pair5even, pair5even_good, k, hk⟩
  · exact ⟨pair5odd, pair5odd_good, k, hk⟩
  · exact ⟨pair3even, pair3even_good, k, hk⟩
  · exact ⟨pair3odd, pair3odd_good, k, hk⟩
  · exact ⟨pair7even, pair7even_good, k, hk⟩
  · exact ⟨pair7odd, pair7odd_good, k, hk⟩

theorem exists_free (c : Sixteen) {n : ℕ} (hn : 2 ≤ n) (h : n = 2 → c ≠ 0) :
    ∃ T : Turn, T.Good (twoRounds freeOne freeTwo) climbFirst (Equiv.addRight c) 0 freeRank ∧
      ∃ k, n = T.n + k * T.d := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 + k * 2 ∨ n = 3 + k * 2 := ⟨(n - 2) / 2, by omega⟩
  obtain ⟨c1, c2, c3, c4⟩ := c
  fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;> fin_cases c4 <;> rcases hk with hk | hk
  · obtain _ | k := k
    · exact absurd rfl (h hk)
    · exact ⟨free0even, free0even_good, k, hk.trans (by change _ = 4 + k * 2; omega)⟩
  · exact ⟨free0odd, free0odd_good, k, hk⟩
  · exact ⟨free8even, free8even_good, k, hk⟩
  · exact ⟨free8odd, free8odd_good, k, hk⟩
  · exact ⟨free4even, free4even_good, k, hk⟩
  · exact ⟨free4odd, free4odd_good, k, hk⟩
  · exact ⟨free12even, free12even_good, k, hk⟩
  · exact ⟨free12odd, free12odd_good, k, hk⟩
  · exact ⟨free2even, free2even_good, k, hk⟩
  · exact ⟨free2odd, free2odd_good, k, hk⟩
  · exact ⟨free10even, free10even_good, k, hk⟩
  · exact ⟨free10odd, free10odd_good, k, hk⟩
  · exact ⟨free6even, free6even_good, k, hk⟩
  · exact ⟨free6odd, free6odd_good, k, hk⟩
  · exact ⟨free14even, free14even_good, k, hk⟩
  · exact ⟨free14odd, free14odd_good, k, hk⟩
  · exact ⟨free1even, free1even_good, k, hk⟩
  · exact ⟨free1odd, free1odd_good, k, hk⟩
  · exact ⟨free9even, free9even_good, k, hk⟩
  · exact ⟨free9odd, free9odd_good, k, hk⟩
  · exact ⟨free5even, free5even_good, k, hk⟩
  · exact ⟨free5odd, free5odd_good, k, hk⟩
  · exact ⟨free13even, free13even_good, k, hk⟩
  · exact ⟨free13odd, free13odd_good, k, hk⟩
  · exact ⟨free3even, free3even_good, k, hk⟩
  · exact ⟨free3odd, free3odd_good, k, hk⟩
  · exact ⟨free11even, free11even_good, k, hk⟩
  · exact ⟨free11odd, free11odd_good, k, hk⟩
  · exact ⟨free7even, free7even_good, k, hk⟩
  · exact ⟨free7odd, free7odd_good, k, hk⟩
  · exact ⟨free15even, free15even_good, k, hk⟩
  · exact ⟨free15odd, free15odd_good, k, hk⟩

end Four

variable {A : Type v} [AddCommGroup A]

theorem zero_or_one : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

/-- `1` goes to `a`, an element with `2 a = 0`. -/
def ofTwo (a : A) (ha : a + a = 0) : ZMod 2 →+ A :=
  AddMonoidHom.mk' (fun x => if x = 0 then 0 else a) (by
    intro x y
    rcases zero_or_one x with rfl | rfl <;> rcases zero_or_one y with rfl | rfl <;>
      simp [ha, show (1 : ZMod 2) + 1 = 0 from rfl])

@[simp] theorem ofTwo_one (a : A) (ha : a + a = 0) : ofTwo a ha 1 = a := rfl

/-- A kind of layer with its pieces settles each group cut into such layers. -/
theorem isHamiltonDecomposableInto_of_kind [Finite A] {H : Type*} [AddCommGroup H] [Finite H]
    {g : H →+ A} (inj : ∀ p, g p = 0 → p = 0) {s : A} {α β γ δ : H} {ρ ρ' : Equiv.Perm H}
    (h1 : Rounds ρ α β) (h2 : Rounds ρ' γ δ) (na : ∀ p : H, p + p = 0)
    (six : [s, -s, g α, g β, g γ, g δ].Nodup)
    (nz : g α ≠ 0 ∧ g β ≠ 0 ∧ g γ ≠ 0 ∧ g δ ≠ 0) {num : H → ℕ}
    (piece : ∀ (c : H) {n : ℕ}, 2 ≤ n → (n = 2 → c ≠ 0) → ∃ T : Turn,
      T.Good (twoRounds ρ ρ') climbFirst (Equiv.addRight c) 0 num ∧ ∃ k, n = T.n + k * T.d)
    (gen : AddSubgroup.closure {s, g α, g β, g γ, g δ} = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, g α, g β, g γ, g δ}) 3 := by
  have gen' : AddSubgroup.zmultiples s ⊔ g.range = ⊤ := by
    rw [eq_top_iff, ← gen, AddSubgroup.closure_le]
    rintro _ (rfl | rfl | rfl | rfl | rfl)
    · exact AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples _)
    all_goals exact AddSubgroup.mem_sup_right ⟨_, rfl⟩
  obtain ⟨n, card, ⟨c, hc⟩, bij⟩ := layers_of ((injective_iff_map_eq_zero g).2 inj) gen'
  have s2 : s + s ≠ 0 := fun h => by
    have : s = -s := eq_neg_of_add_eq_zero_left h
    simp only [List.nodup_cons, List.mem_cons, not_or] at six
    exact six.1.1 this
  have two : 2 ≤ n := by
    have n0 : n ≠ 0 := by
      rintro rfl
      rw [zero_mul] at card
      exact Nat.card_pos.ne' card
    have n1 : n ≠ 1 := by
      rintro rfl
      rw [one_nsmul] at hc
      exact s2 (by rw [hc, ← map_add, na, map_zero])
    omega
  obtain ⟨T, good, m, rfl⟩ := piece c two (by
    intro h h0
    rw [h, h0, map_zero, two_nsmul] at hc
    exact s2 hc)
  exact isHamiltonDecomposableInto_of_rounds h1 h2 na six nz good m hc bij

section kinds

variable [Finite A] {s a b c d : A}

/-- The sum of the four is 0. -/
theorem isHamiltonDecomposableInto_of_sum (ha : a + a = 0) (hb : b + b = 0) (hc : c + c = 0)
    (a0 : a ≠ 0) (b0 : b ≠ 0) (c0 : c ≠ 0) (d0 : d ≠ 0) (six : [s, -s, a, b, c, d].Nodup)
    (hd : d = a + (b + c)) (gen : AddSubgroup.closure {s, a, b, c, d} = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, a, b, c, d}) 3 := by
  subst hd
  have e : ∀ {x y : A}, y + y = 0 → x + y = 0 → x = y := fun h1 h2 =>
    add_right_cancel (h2.trans h1.symm)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at six
  let g : Four.Eight →+ A := (ofTwo a ha).coprod ((ofTwo b hb).coprod (ofTwo c hc))
  have g1 : g (1, 0, 0) = a := by simp [g]
  have g2 : g (0, 1, 0) = b := by simp [g]
  have g3 : g (0, 0, 1) = c := by simp [g]
  have g4 : g (1, 1, 1) = a + (b + c) := by simp [g]
  have inj : ∀ p, g p = 0 → p = 0 := by
    rintro ⟨x, y, z⟩ h
    rcases zero_or_one x with rfl | rfl <;> rcases zero_or_one y with rfl | rfl <;>
      rcases zero_or_one z with rfl | rfl <;> simp [g] at h ⊢
    exacts [c0 h, b0 h, six.2.2.2.1.1 (e hc h), a0 h, six.2.2.1.2.1 (e hc h), six.2.2.1.1 (e hb h),
      d0 h]
  have := isHamiltonDecomposableInto_of_kind (g := g) (s := s) (α := (1, 0, 0)) (β := (0, 1, 0))
    (γ := (0, 0, 1)) (δ := (1, 1, 1)) inj (ρ := Four.sumOne) (ρ' := Four.sumTwo) (by decide)
    (by decide) (by decide) (by rw [g1, g2, g3, g4]; simpa using six)
    (by rw [g1, g2, g3, g4]; exact ⟨a0, b0, c0, d0⟩) Four.exists_sum
    (by rw [g1, g2, g3, g4]; exact gen)
  rwa [g1, g2, g3, g4] at this

/-- One of the four is the sum of two others. -/
theorem isHamiltonDecomposableInto_of_pair (ha : a + a = 0) (hb : b + b = 0) (hc : c + c = 0)
    (a0 : a ≠ 0) (b0 : b ≠ 0) (c0 : c ≠ 0) (d0 : d ≠ 0) (six : [s, -s, a, b, c, d].Nodup)
    (hd : d = a + b) (gen : AddSubgroup.closure {s, a, b, c, d} = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, a, b, c, d}) 3 := by
  subst hd
  have e : ∀ {x y : A}, y + y = 0 → x + y = 0 → x = y := fun h1 h2 =>
    add_right_cancel (h2.trans h1.symm)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at six
  let g : Four.Eight →+ A := (ofTwo a ha).coprod ((ofTwo b hb).coprod (ofTwo c hc))
  have g1 : g (1, 0, 0) = a := by simp [g]
  have g2 : g (0, 1, 0) = b := by simp [g]
  have g3 : g (0, 0, 1) = c := by simp [g]
  have g4 : g (1, 1, 0) = a + b := by simp [g]
  have inj : ∀ p, g p = 0 → p = 0 := by
    rintro ⟨x, y, z⟩ h
    rcases zero_or_one x with rfl | rfl <;> rcases zero_or_one y with rfl | rfl <;>
      rcases zero_or_one z with rfl | rfl <;> simp [g] at h ⊢
    exacts [c0 h, b0 h, six.2.2.2.1.1 (e hc h), a0 h, six.2.2.1.2.1 (e hc h), six.2.2.1.1 (e hb h),
      six.2.2.2.2.1 (e hc (by rw [← h]; abel)).symm]
  have := isHamiltonDecomposableInto_of_kind (g := g) (s := s) (α := (1, 0, 0)) (β := (0, 1, 0))
    (γ := (0, 0, 1)) (δ := (1, 1, 0)) inj (ρ := Four.pairOne) (ρ' := Four.pairTwo) (by decide)
    (by decide) (by decide) (by rw [g1, g2, g3, g4]; simpa using six)
    (by rw [g1, g2, g3, g4]; exact ⟨a0, b0, c0, d0⟩) Four.exists_pair
    (by rw [g1, g2, g3, g4]; exact gen)
  rwa [g1, g2, g3, g4] at this

/-- **Six neighbours, four of them their own opposites**: three Hamilton cycles in every finite
commutative group. -/
theorem isHamiltonDecomposableInto_of_four_own_opposites (ha : a + a = 0) (hb : b + b = 0)
    (hc : c + c = 0) (hd : d + d = 0) (a0 : a ≠ 0) (b0 : b ≠ 0) (c0 : c ≠ 0) (d0 : d ≠ 0)
    (six : [s, -s, a, b, c, d].Nodup) (gen : AddSubgroup.closure {s, a, b, c, d} = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, a, b, c, d}) 3 := by
  have e : ∀ {x y : A}, y + y = 0 → x + y = 0 → x = y := fun h1 h2 =>
    add_right_cancel (h2.trans h1.symm)
  by_cases h1 : d = a + (b + c)
  · exact isHamiltonDecomposableInto_of_sum ha hb hc a0 b0 c0 d0 six h1 gen
  by_cases h2 : d = a + b
  · exact isHamiltonDecomposableInto_of_pair ha hb hc a0 b0 c0 d0 six h2 gen
  by_cases h3 : d = a + c
  · have k : ({s, a, b, c, d} : Set A) = {s, a, c, b, d} := by ext; simp; tauto
    rw [k] at gen ⊢
    exact isHamiltonDecomposableInto_of_pair ha hc hb a0 c0 b0 d0
      ((((((List.Perm.swap _ _ _).cons _).cons _).cons _).nodup_iff).1 six) h3 gen
  by_cases h4 : d = b + c
  · have k : ({s, a, b, c, d} : Set A) = {s, b, c, a, d} := by ext; simp; tauto
    rw [k] at gen ⊢
    refine isHamiltonDecomposableInto_of_pair hb hc ha b0 c0 a0 d0 ?_ h4 gen
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at six ⊢
    tauto
  by_cases h5 : c = a + b
  · have k : ({s, a, b, c, d} : Set A) = {s, a, b, d, c} := by ext; simp; tauto
    rw [k] at gen ⊢
    refine isHamiltonDecomposableInto_of_pair ha hb hd a0 b0 d0 c0 ?_ h5 gen
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at six ⊢
    tauto
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at six
  let g : Four.Sixteen →+ A :=
    (ofTwo a ha).coprod ((ofTwo b hb).coprod ((ofTwo c hc).coprod (ofTwo d hd)))
  have g1 : g (1, 0, 0, 0) = a := by simp [g]
  have g2 : g (0, 1, 0, 0) = b := by simp [g]
  have g3 : g (0, 0, 1, 0) = c := by simp [g]
  have g4 : g (0, 0, 0, 1) = d := by simp [g]
  have inj : ∀ p, g p = 0 → p = 0 := by
    rintro ⟨x, y, z, w⟩ h
    rcases zero_or_one x with rfl | rfl <;> rcases zero_or_one y with rfl | rfl <;>
      rcases zero_or_one z with rfl | rfl <;> rcases zero_or_one w with rfl | rfl <;>
      simp [g] at h ⊢
    exacts [d0 h, c0 h, six.2.2.2.2.1 (e hd h), b0 h, six.2.2.2.1.2 (e hd h),
      six.2.2.2.1.1 (e hc h), h4 (e hd (by rw [← h]; abel)).symm, a0 h, six.2.2.1.2.2 (e hd h),
      six.2.2.1.2.1 (e hc h), h3 (e hd (by rw [← h]; abel)).symm, six.2.2.1.1 (e hb h),
      h2 (e hd (by rw [← h]; abel)).symm, h5 (e hc (by rw [← h]; abel)).symm,
      h1 (e hd (by rw [← h]; abel)).symm]
  have := isHamiltonDecomposableInto_of_kind (g := g) (s := s) (α := (1, 0, 0, 0))
    (β := (0, 1, 0, 0)) (γ := (0, 0, 1, 0)) (δ := (0, 0, 0, 1)) inj (ρ := Four.freeOne)
    (ρ' := Four.freeTwo) (by decide) (by decide) (by decide)
    (by rw [g1, g2, g3, g4]; simpa using six)
    (by rw [g1, g2, g3, g4]; exact ⟨a0, b0, c0, d0⟩) Four.exists_free
    (by rw [g1, g2, g3, g4]; exact gen)
  rwa [g1, g2, g3, g4] at this

end kinds

end TurnBlocks
