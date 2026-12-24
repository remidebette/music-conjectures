module

public import MusicConjectures.Paths.OppositePair
public import MusicConjectures.Paths.WrapLayers

/-!
# Six neighbours, an even number of layers and two steep tours

`WrapLayers.lean` makes one exchange more than there are gaps, for an odd number of layers. Here the
number of layers is even and the steep steps alone make two tours. A homomorphism to `ZMod 2` can
then stand in the way of every set of exchanges with one of each colour in each gap: each exchange
changes the number of tours by one, up or down.

* The exchange in the last gap joins the two steep tours. The first colour stays in one piece when
  the two edges, one on the last layer and one on the first, are passed in opposite ways
  (`State.isHamiltonDecomposableInto_wrap`).
* Two crossed exchanges in the first gap, one of each colour, cut the steep tour and join it again
  (`one_of_crossed`). An even number of gaps is then left for each colour, and they are filled two
  at a time.

* `layered_even`: an even number of layers of 17 places or more, or two layers of 8 places or more,
  from a pair of edges of the first colour that are passed in opposite ways.
* **`isHamiltonDecomposableInto_of_layers_even`**: `a`, `b`, `c` generate a finite commutative
  group, `b` and `c` reach a subgroup of that size with an even number of classes, where they make
  one tour each, or two each, and `a` alone makes two tours. `OppositePair.lean` finds the edges.

The construction is that of `WrapLayers.lean`, which names its sources; the crossed exchanges are
our own. The preprint of Q. Peng and P. Wu (December 2026, zenodo.25071137), unconfirmed, claims
these cases.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers TourDirection

universe u

/-! ### Two crossed exchanges -/

section chain

variable {α : Type*} {L H : ℕ → α} {i j : ℕ}

/-- From the upper end of the place `i` to the lower end of the place `j`. -/
theorem climb (hij : i < j) (up : ∀ n, i ≤ n → n < j → H n = L (n + 1))
    (whole : ∀ n, i < n → n < j → L n = H n) : ∀ n, i < n → n ≤ j → L n = H i := by
  intro n h1
  induction n, h1 using Nat.le_induction with
  | base => intro _; exact (up i le_rfl hij).symm
  | succ n hn ih => intro h; rw [← up n (by omega) h, ← whole n hn (by omega), ih (by omega)]

/-- One of the two steep tours, cut at the places `0` and `i`, up to its last place `N`. -/
theorem two_arcs {N : ℕ} (hi : 0 < i) (hN : i ≤ N) (up : ∀ n < N, H n = L (n + 1))
    (whole : ∀ n ≤ N, n ≠ 0 → n ≠ i → L n = H n) :
    L i = H 0 ∧ H N = H i ∧ ∀ n ≤ N, n ≠ 0 → n ≠ i →
      (L n = H 0 ∧ H n = H 0) ∨ (L n = H i ∧ H n = H i) := by
  have c1 := climb hi (fun n _ h => up n (by omega)) fun n h1 h2 => whole n (by omega) (by omega)
    (by omega)
  have c2 : ∀ n, i < n → n ≤ N → L n = H i := fun n h1 h2 =>
    climb h1 (fun k _ h => up k (by omega)) (fun k h3 h4 => whole k (by omega) (by omega)
      (by omega)) n h1 le_rfl
  refine ⟨c1 i hi le_rfl, ?_, fun n h1 h2 h3 => ?_⟩
  · rcases hN.eq_or_lt with rfl | h
    · rfl
    · rw [← whole N le_rfl (by omega) (by omega), c2 N h le_rfl]
  · rw [← whole n h1 h2 h3]
    rcases Nat.lt_or_ge n i with h | h
    · exact Or.inl ⟨c1 n (by omega) h.le, c1 n (by omega) h.le⟩
    · exact Or.inr ⟨c2 n (by omega) h1, c2 n (by omega) h1⟩

end chain

variable {T : Type u} [AddCommGroup T] {m : ℕ} {C : Bool → SimpleGraph T}
  {e : Bool → ℕ → Option (T × T)} {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool}
  {s : T} {B : Finset T}

/-- **Two crossed exchanges.** The places are `u + (n + 1) s` and `v + (n + 1) s` for `n ≤ N`, and
`u`, `v` are the last ones. The exchanges are `u v` in the last gap and, in the first one, `u + s`
with `b` and `a` with `v + s`. There is one steep tour. -/
theorem one_of_crossed (S : State C m B e σ) (hm : 1 ≤ m) {u v a b : T} {N i j : ℕ}
    (hu : u + (N + 1) • s = u) (hv : v + (N + 1) • s = v) (hi : 0 < i) (hiN : i ≤ N) (hj : 0 < j)
    (hjN : j ≤ N) (ha : a = u + (i + 1) • s) (hb : b = v + (j + 1) • s)
    (inj : ∀ n ≤ N, ∀ n' ≤ N, (n + 1) • s = (n' + 1) • s → n = n')
    (apart : ∀ n n' : ℕ, u + n • s ≠ v + n' • s)
    (cover : ∀ t, ∃ n ≤ N, t = u + (n + 1) • s ∨ t = v + (n + 1) • s)
    (e1 : e false m = some (u, v)) (e2 : e true m = none) (e3 : e false 0 = some (u + s, b))
    (e4 : e true 0 = some (a, v + s)) (e5 : ∀ r g, 0 < g → g < m → e r g = none) :
    One (up m s) σ := by
  intro P ⟨hP, hS⟩
  have vert : ∀ g < m, ∀ t, P (pt m (g + 1) t, false) = P (pt m g t, true) := fun g hg t => by
    have := hP (pt m g t, true)
    rwa [tie, ite_eq_left rfl, up_pt hg] at this
  have wrap : ∀ t, P (pt m 0 (t + s), false) = P (pt m m t, true) := fun t => by
    have := hP (pt m m t, true)
    rwa [tie, ite_eq_left rfl, up_last] at this
  have wh : ∀ {g t}, g ≤ m → (∀ r p q, e r g = some (p, q) → t ≠ p ∧ t ≠ q) →
      P (pt m g t, false) = P (pt m g t, true) := fun {g t} hg h => by
    have := hS (pt m g t, true)
    rwa [S.whole hg h true] at this
  -- the lower and the upper end of a strand in the first gap
  obtain ⟨L, hL⟩ : ∃ L : T → Bool, ∀ t, L t = P (pt m 0 t, false) := ⟨_, fun _ => rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : T → Bool, ∀ t, H t = P (pt m 0 t, true) := ⟨_, fun _ => rfl⟩
  have low : ∀ t g, 1 ≤ g → g ≤ m → P (pt m g t, false) = H t := by
    intro t g h1
    induction g, h1 using Nat.le_induction with
    | base => intro h; rw [hH, ← vert 0 h]
    | succ g hg ih =>
      intro h
      rw [vert g h, ← wh (by omega) (fun r p q h' => by rw [e5 r g hg h] at h'; cases h'),
        ih (by omega)]
  have next : ∀ t, t ≠ u → t ≠ v → H t = L (t + s) := fun t h1 h2 => by
    rw [hL, wrap, ← wh le_rfl, low t m hm le_rfl]
    rintro (_ | _) p q h
    · rw [e1] at h; cases h; exact ⟨h1, h2⟩
    · rw [e2] at h; cases h
  have whole : ∀ t, t ≠ u + s → t ≠ v + s → t ≠ a → t ≠ b → L t = H t := fun t h1 h2 h3 h4 => by
    rw [hL, hH, wh (Nat.zero_le _)]
    rintro (_ | _) p q h
    · rw [e3] at h; cases h; exact ⟨h1, h4⟩
    · rw [e4] at h; cases h; exact ⟨h3, h2⟩
  have j1 : H u = H v := by
    rw [← low u m hm le_rfl, ← low v m hm le_rfl, ← (S.done e1 false).1, hS]
  have j2 : L (u + s) = L (v + s) := by
    rw [hL, hL, wrap, wrap, ← (S.done e1 true).1, hS]
  have j3 : L (u + s) = L b ∧ H (u + s) = H b := by
    rw [hL, hL, hH, hH, ← (S.done e3 false).1, ← (S.done e3 true).1, hS, hS]; exact ⟨rfl, rfl⟩
  have j4 : L a = L (v + s) ∧ H a = H (v + s) := by
    rw [hL, hL, hH, hH, ← (S.done e4 false).1, ← (S.done e4 true).1, hS, hS]; exact ⟨rfl, rfl⟩
  have x0 : u + (0 + 1) • s = u + s := by simp
  have y0 : v + (0 + 1) • s = v + s := by simp
  have ne : ∀ (w : T) {n n'}, n ≤ N → n' ≤ N → n ≠ n' → w + (n + 1) • s ≠ w + (n' + 1) • s :=
    fun w {n n'} h1 h2 h3 h => h3 (inj n h1 n' h2 (add_left_cancel h))
  have uu := two_arcs (L := fun n => L (u + (n + 1) • s)) (H := fun n => H (u + (n + 1) • s)) hi hiN
    (fun n h => by
      have := next (u + (n + 1) • s) (by nth_rw 2 [← hu]; exact ne u h.le le_rfl h.ne)
        (by nth_rw 1 [← hv]; exact apart _ _)
      rw [this, add_assoc, ← succ_nsmul])
    fun n h1 h2 h3 => whole _ (by rw [← x0]; exact ne u h1 (Nat.zero_le _) h2)
      (by rw [← y0]; exact apart _ _) (by rw [ha]; exact ne u h1 hiN h3)
      (by rw [hb]; exact apart _ _)
  have vv := two_arcs (L := fun n => L (v + (n + 1) • s)) (H := fun n => H (v + (n + 1) • s)) hj hjN
    (fun n h => by
      have := next (v + (n + 1) • s) (by nth_rw 1 [← hu]; exact (apart _ _).symm)
        (by nth_rw 2 [← hv]; exact ne v h.le le_rfl h.ne)
      rw [this, add_assoc, ← succ_nsmul])
    fun n h1 h2 h3 => whole _ (by rw [← x0]; exact (apart _ _).symm)
      (by rw [← y0]; exact ne v h1 (Nat.zero_le _) h2) (by rw [ha]; exact (apart _ _).symm)
      (by rw [hb]; exact ne v h1 hjN h3)
  simp only [x0, y0, hu, hv, ← ha, ← hb] at uu vv
  obtain ⟨u1, u2, u3⟩ := uu
  obtain ⟨v1, v2, v3⟩ := vv
  -- all the values are that of the upper end of `u + s`
  have k1 : H (v + s) = H (u + s) := by rw [← v1, ← j3.1, j2, ← j4.1, u1]
  have k2 : H a = H (u + s) := j4.2.trans k1
  have k3 : H b = H (u + s) := j3.2.symm
  have all : ∀ t, L t = H (u + s) ∧ H t = H (u + s) := by
    intro t
    obtain ⟨n, hn, rfl | rfl⟩ := cover t
    · rcases eq_or_ne n 0 with rfl | h0
      · rw [x0]; exact ⟨by rw [j2, ← j4.1, u1], rfl⟩
      rcases eq_or_ne n i with rfl | h1
      · rw [← ha]; exact ⟨u1, k2⟩
      rcases u3 n hn h0 h1 with h | h
      exacts [h, ⟨h.1.trans k2, h.2.trans k2⟩]
    · rcases eq_or_ne n 0 with rfl | h0
      · rw [y0]; exact ⟨by rw [← j4.1, u1], k1⟩
      rcases eq_or_ne n j with rfl | h1
      · rw [← hb]; exact ⟨v1.trans k1, k3⟩
      rcases v3 n hn h0 h1 with h | h
      exacts [⟨h.1.trans k1, h.2.trans k1⟩, ⟨h.1.trans k3, h.2.trans k3⟩]
  have fin : ∀ x, P x = H (u + s) := by
    rintro ⟨x, β⟩
    obtain ⟨g, hg, t, rfl⟩ := exists_pt x
    rcases Nat.eq_zero_or_pos g with rfl | h0
    · cases β
      · rw [← hL]; exact (all t).1
      · rw [← hH]; exact (all t).2
    · cases β
      · rw [low t g h0 hg]; exact (all t).2
      · rcases hg.lt_or_eq with h | rfl
        · rw [← vert g h, low t (g + 1) (by omega) h]; exact (all t).2
        · rw [← wrap, ← hL]; exact (all _).1
  intro x y
  rw [fin x, fin y]

/-! ### The theorem in the layers -/

/-- **An even number of layers**, of 17 places or more, or two layers of 8 places or more, that
lead back to the first layer moved by `s`; the multiples of `s` have two classes. The four
neighbours in the layer change the class, and split in two Hamilton cycles; the first has an edge
`u v` that `s` takes to an edge passed in the opposite way. Then there are three Hamilton cycles.
-/
theorem layered_even [Finite T] {G : SimpleGraph T} (hm2 : m % 2 = 1)
    (hm : 3 ≤ m ∧ 17 ≤ Nat.card T ∨ m = 1 ∧ 8 ≤ Nat.card T)
    (hs : (AddSubgroup.zmultiples s).index = 2)
    (cross : ∀ {x y}, G.Adj x y → y - x ∉ AddSubgroup.zmultiples s)
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : Disjoint (C false) (C true)) {f : ℕ → T} {N : ℕ} {u v : T} (R : IsRun (C false) f N)
    (d1 : Dir f N u v) (d2 : Dir f N (v + s) (u + s)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (C false ⊔ C true) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) 3 := by
  classical
  have := Fintype.ofFinite T
  have hk := fun r =>
    PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1 (hC r)
  have hD : ∀ r v, ((C r).neighborSet v).encard = 2 := fun r v => (hk r).2.2.1.2 v
  have cr : ∀ {r x y}, (C r).Adj x y → y - x ∉ AddSubgroup.zmultiples s := fun {r x y} h =>
    cross ((hk r).2.2.1.1 h)
  have uv := R.adj_of_dir d1
  have uv' := (R.adj_of_dir d2).symm
  -- the places
  have o0 : 0 < addOrderOf s := addOrderOf_pos s
  obtain ⟨M, hM⟩ : ∃ M, addOrderOf s = M + 1 := ⟨addOrderOf s - 1, by omega⟩
  have hMs : (M + 1) • s = 0 := by rw [← hM]; exact addOrderOf_nsmul_eq_zero s
  have mem : ∀ {x}, x ∈ AddSubgroup.zmultiples s → ∃ n ≤ M, x = (n + 1) • s := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := (mem_zmultiples_iff_mem_range_addOrderOf (x := s)).1 hx |> fun h => by
      simpa using h
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact ⟨M, le_rfl, by rw [hMs, zero_smul]⟩
    · exact ⟨n - 1, by omega, by rw [Nat.sub_add_cancel h]⟩
  have inj : ∀ n ≤ M, ∀ n' ≤ M, (n + 1) • s = (n' + 1) • s → n = n' := by
    intro n h1 n' h2 h
    have h3 := nsmul_eq_nsmul_iff_modEq.1 h
    rw [hM] at h3
    have := Nat.ModEq.add_right_cancel' 1 h3
    exact this.eq_of_lt_of_lt (by omega) (by omega)
  have two : ∀ {x y}, x ∉ AddSubgroup.zmultiples s → y ∉ AddSubgroup.zmultiples s →
      x - y ∈ AddSubgroup.zmultiples s := fun {x y} h1 h2 => by
    have := (AddSubgroup.add_mem_iff_of_index_two hs (a := x) (b := -y)).2
      (by simp [h1, h2])
    rwa [← sub_eq_add_neg] at this
  have hvu := cr uv
  have s0 : s ≠ 0 := by
    rintro rfl
    rw [AddSubgroup.zmultiples_zero_eq_bot, AddSubgroup.index_bot] at hs
    omega
  -- the two exchanges in the first gap
  obtain ⟨b, hb, hbv⟩ : ∃ b, (C false).Adj (u + s) b ∧ b ≠ v + s := by
    obtain ⟨x, y, hxy, h⟩ := Set.encard_eq_two.1 (hD false (u + s))
    have hx : (C false).Adj (u + s) x := by rw [← mem_neighborSet, h]; simp
    have hy : (C false).Adj (u + s) y := by rw [← mem_neighborSet, h]; simp
    by_cases h' : x = v + s
    exacts [⟨y, hy, fun k => hxy (h'.trans k.symm)⟩, ⟨x, hx, h'⟩]
  obtain ⟨a, ha⟩ : ∃ a, (C true).Adj a (v + s) := by
    obtain ⟨x, y, hxy, h⟩ := Set.encard_eq_two.1 (hD true (v + s))
    exact ⟨x, by rw [adj_comm, ← mem_neighborSet, h]; simp⟩
  have hau : a ≠ u + s := by
    rintro rfl
    exact (disjoint_left.1 hd) _ _ uv' ha
  have mb : b - v ∈ AddSubgroup.zmultiples s := by
    have h1 := two (cr hb) hvu
    have : b - v = b - (u + s) - (v - u) + s := by abel
    rw [this]; exact add_mem h1 (AddSubgroup.mem_zmultiples s)
  have ma : a - u ∈ AddSubgroup.zmultiples s := by
    have h1 := two hvu (cr ha)
    have : a - u = v - u - (v + s - a) + s := by abel
    rw [this]; exact add_mem h1 (AddSubgroup.mem_zmultiples s)
  obtain ⟨i, hi, hi'⟩ := mem ma
  obtain ⟨j, hj, hj'⟩ := mem mb
  have ea : a = u + (i + 1) • s := by rw [← hi']; abel
  have eb : b = v + (j + 1) • s := by rw [← hj']; abel
  have i0 : 0 < i := Nat.pos_of_ne_zero fun h => hau (by rw [ea, h]; simp)
  have j0 : 0 < j := Nat.pos_of_ne_zero fun h => hbv (by rw [eb, h]; simp)
  have apart : ∀ n n' : ℕ, u + n • s ≠ v + n' • s := fun n n' h => hvu (by
    have : v - u = n • s - n' • s := by rw [sub_eq_sub_iff_add_eq_add, ← h]; abel
    rw [this]
    exact sub_mem (AddSubgroup.nsmul_mem_zmultiples s n) (AddSubgroup.nsmul_mem_zmultiples s n'))
  have us : u + s ≠ v + s := uv'.ne
  have hab : a ≠ b := by rw [ea, eb]; exact apart _ _
  -- the three exchanges
  have S0 : State C m {u + s, v + s} (fun _ _ => none) fun a => (a.1, !a.2) := State.start
  have S1 := S0.put (r := false) (g := m) rfl (by simp) le_rfl uv (by omega) (by simp)
  have S2 := S1.put (r := false) (g := 0) (p := u + s) (q := b)
    (by simp [put, show (0 : ℕ) ≠ m by omega]) (by simp [put]) (Nat.zero_le _) hb
    (fun _ _ => by simp [hbv, hb.ne'])
    (fun g' p' q' _ h => by
      have h : g' = m ∧ u = p' ∧ v = q' := by simpa [put] using h
      rw [← h.2.1, ← h.2.2]
      intro h'
      rcases Sym2.eq_iff.1 h' with ⟨k, -⟩ | ⟨k, -⟩
      · exact s0 (by simpa using k)
      · exact hvu (by rw [← k, add_sub_cancel_left]; exact AddSubgroup.mem_zmultiples s))
  have S3 := S2.put (r := true) (g := 0) (p := a) (q := v + s) (by simp [put])
    (fun p' q' h => by
      have h : u + s = p' ∧ b = q' := by simpa [put] using h
      rw [← h.1, ← h.2]
      exact ⟨hau, hab, us.symm, hbv.symm⟩) (Nat.zero_le _) ha
    (fun _ h => by simp [hau, ha.ne] at h) (by simp [put])
  have h3 := one_of_crossed S3 (by omega) (u := u) (v := v) (a := a) (b := b) (N := M) (i := i)
    (j := j) (by rw [hMs, add_zero]) (by rw [hMs, add_zero]) i0 hi j0 hj ea eb inj apart
    (fun t => by
      by_cases h : t - u ∈ AddSubgroup.zmultiples s
      · obtain ⟨n, hn, h⟩ := mem h
        exact ⟨n, hn, Or.inl (by rw [← h]; abel)⟩
      · have h1 := two h hvu
        rw [sub_sub_sub_cancel_right] at h1
        obtain ⟨n, hn, h⟩ := mem h1
        exact ⟨n, hn, Or.inr (by rw [← h]; abel)⟩)
    (by simp [put, show m ≠ 0 by omega]) (by simp [put, show m ≠ 0 by omega])
    (by simp [put]) (by simp [put])
    (fun r g h1 h2 => by simp [put, h1.ne', h2.ne])
  rcases hm with ⟨hm, hT⟩ | ⟨rfl, hT⟩
  swap
  · refine S3.isHamiltonDecomposableInto_wrap hC hd (Or.inr ⟨rfl, s0, hT⟩) (fun r g hg => ?_)
      (by simp [put]) (by simp [put]) h3 R d1 (Or.inr ⟨rfl, d2⟩)
    obtain rfl : g = 0 := by omega
    cases r <;> simp [put]
  -- the other gaps
  have hT' : 17 ≤ Fintype.card T := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨e₁, σ₁, S₁, h₁, f₁, o₁⟩ := S3.fill (hD false) hT' Finset.card_le_two ((m - 1) / 2) 1 h3
    (by omega) fun g h1 h2 => by
      simp [put, show g ≠ 0 by omega, show g ≠ m by omega]
  obtain ⟨e₂, σ₂, S₂, h₂, f₂, o₂⟩ := S₁.fill (hD true) hT' Finset.card_le_two ((m - 1) / 2) 1 h₁
    (by omega) fun g h1 h2 => by
      rw [o₁ _ _ (by simp)]
      simp [put, show g ≠ 0 by omega]
  refine S₂.isHamiltonDecomposableInto_wrap hC hd (Or.inl (by omega)) (fun r g hg => ?_) ?_ ?_ h₂
    R d1 (Or.inr ⟨hm2, d2⟩)
  · rcases Nat.eq_zero_or_pos g with rfl | h0
    · rw [o₂ _ _ (by omega), o₁ _ _ (by omega)]
      cases r <;> simp [put]
    · cases r
      · rw [o₂ _ _ (by simp)]; exact f₁ g h0 (by omega)
      · exact f₂ g h0 (by omega)
  · rw [o₂ _ _ (by simp), o₁ _ _ (by omega)]
    simp [put, show m ≠ 0 by omega]
  · rw [o₂ _ _ (by omega), o₁ _ _ (by simp)]
    simp [put, show m ≠ 0 by omega]

/-! ### Groups -/

open ColourSwitch ColumnTours in
/-- **Six neighbours, an even number of layers, two steep tours.** `a`, `b`, `c` generate a finite
commutative group. `b` and `c` reach a subgroup `H` with an even number `x` of classes: 17
elements or more, or 8 or more if `x = 2`. In `H`, the multiples of `b` and those of `c` have one
class each, or two each. The multiples of `x a` have two classes in `H`, and hold neither `b` nor
`c`. Then the graph splits into three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_layers_even {A : Type u} [AddCommGroup A] [Finite A]
    {a b c : A} {H : AddSubgroup A} (st : Steps b c) (hH : AddSubgroup.closure {b, c} = H)
    (hg : AddSubgroup.closure {a, b, c} = ⊤) (hx2 : Even H.index)
    (hx : 4 ≤ H.index ∧ 17 ≤ Nat.card H ∨ H.index = 2 ∧ 8 ≤ Nat.card H)
    (hbc : (AddSubgroup.zmultiples b).relIndex H = 1 ∧ (AddSubgroup.zmultiples c).relIndex H = 1 ∨
      (AddSubgroup.zmultiples b).relIndex H = 2 ∧ (AddSubgroup.zmultiples c).relIndex H = 2)
    (hs : (AddSubgroup.zmultiples (H.index • a)).relIndex H = 2)
    (nb : b ∉ AddSubgroup.zmultiples (H.index • a))
    (nc : c ∉ AddSubgroup.zmultiples (H.index • a)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
  obtain ⟨b', c', s, eb, ec, es, st', cl, hidx, ⟨ψ⟩⟩ := exists_layers st hH hg (by omega)
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1 ?_
  rw [← es, hidx] at hs
  have back : ∀ t : H, (t : A) ∉ AddSubgroup.zmultiples (H.index • a) →
      t ∉ AddSubgroup.zmultiples s := by
    rintro t h ⟨k, hk⟩
    exact h ⟨k, by simpa [es] using congrArg (Subtype.val) hk⟩
  have nb' := back b' (by rwa [eb])
  have nc' := back c' (by rwa [ec])
  have cross : ∀ {x y}, (circulantGraph {b', c'}).Adj x y → y - x ∉ AddSubgroup.zmultiples s := by
    intro x y h
    rw [circulantGraph_adj] at h
    rcases h.2 with h | h <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    · rw [← neg_sub, neg_mem_iff]
      rcases h with h | h <;> rw [h] <;> assumption
    · rcases h with h | h <;> rw [h] <;> assumption
  have ms := AddSubgroup.mem_zmultiples s
  rw [← eb, ← ec, hidx, hidx] at hbc
  obtain ⟨C, hC, hd, hsup, f, N, u, v, R, d1, d2⟩ : ∃ C : Bool → SimpleGraph H,
      (∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (circulantGraph {b', c'}) (C r)) ∧
      Disjoint (C false) (C true) ∧ C false ⊔ C true = circulantGraph {b', c'} ∧
      ∃ f N u v, IsRun (C false) f N ∧ Dir f N u v ∧ Dir f N (v + s) (u + s) := by
    rcases hbc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine exists_opposite st' (AddSubgroup.index_eq_one.1 h1) (AddSubgroup.index_eq_one.1 h2) ?_
        (fun h => nb' (h ▸ ms)) (fun h => nb' (neg_mem_iff.1 (h ▸ ms)))
      rintro rfl
      rw [AddSubgroup.zmultiples_zero_eq_bot, AddSubgroup.index_bot] at hs
      omega
    · refine exists_opposite_two st' cl h1 h2 fun h => nb' ?_
      have le : AddSubgroup.zmultiples s ≤ AddSubgroup.zmultiples b' :=
        AddSubgroup.zmultiples_le.2 h
      have h3 := AddSubgroup.relIndex_mul_index le
      rw [h1, hs] at h3
      exact AddSubgroup.relIndex_eq_one.1 (by omega) (AddSubgroup.mem_zmultiples b')
  obtain ⟨m, hm⟩ : ∃ m, H.index = m + 1 := ⟨H.index - 1, by omega⟩
  rw [Nat.even_iff] at hx2
  rw [hm, ← hsup]
  exact layered_even (by omega) (by omega) hs cross hC hd R d1 d2

end LayerStages
