module

public import MusicConjectures.Paths.StrandTrees

/-!
# Making two colours agree

After the first round of trades (`StrandTrees.lean`) the colours 2 and 3 may have joined different
classes: a class `w` is joined to `w - s 0` by one and to `w - s 1` by the other, and nothing else
is joined. This file makes them agree, with trades two at a time.

* `said`: the functions that come from functions on the classes with a given property.
* **`State.level_plane`**: neither step is a multiple of the other, modulo `K`: join the lines
  through `w - s 0 - s 1`.
* **`State.level_ring`**: one step goes through all classes and the other is a multiple of it: join
  the classes one after the other.
-/

@[expose] public section

namespace HostLayers

open SimpleGraph EdgeColours Strands

variable {A : Type*} [AddCommGroup A] {G : SimpleGraph A} {s : Fin 4 → A}
  {N : Fin 4 → AddSubgroup A → ℕ}
  {R : Fin 4 → Set (A → Bool)} {i j : Fin 4} {K : AddSubgroup A}
  {D D' : (A ⧸ K → Bool) → Prop}

/-- The functions that come from functions on the classes of `K` with the property `D`. -/
def said (D : (A ⧸ K → Bool) → Prop) : Set (A → Bool) :=
  {Z | ∃ Y, D Y ∧ ∀ x : A, Z x = Y x}

theorem said_and (x y : A) :
    {Z ∈ said D | Z x = Z y} = said fun Y => D Y ∧ Y (x : A ⧸ K) = Y (y : A ⧸ K) := by
  ext Z
  constructor
  · rintro ⟨⟨Y, h, e⟩, h'⟩
    exact ⟨Y, ⟨h, by rw [← e, ← e, h']⟩, e⟩
  · rintro ⟨Y, ⟨h, h'⟩, e⟩
    exact ⟨⟨Y, h, e⟩, by rw [e, e, h']⟩

theorem said_level (a x : A) :
    {Z ∈ said D | Level a x Z} =
      said fun Y => D Y ∧ ∀ n : ℕ, Y ((x : A ⧸ K) + n • (a : A ⧸ K)) = Y (x : A ⧸ K) := by
  ext Z
  constructor
  · rintro ⟨⟨Y, h, e⟩, h'⟩
    exact ⟨Y, ⟨h, fun n => by have := h' n; rw [e, e] at this; exact this⟩, e⟩
  · rintro ⟨Y, ⟨h, h'⟩, e⟩
    exact ⟨⟨Y, h, e⟩, fun n => by rw [e, e]; exact h' n⟩

theorem mem_said {Y : A ⧸ K → Bool} (h : D Y) : (fun x : A => Y x) ∈ said D := ⟨Y, h, fun _ => rfl⟩

theorem said_congr (h : ∀ Y, D Y ↔ D' Y) : said D = said D' := by
  have : D = D' := funext fun Y => propext (h Y)
  rw [this]

variable [DecidableEq A]

/-- The colours 2 and 3 agree when neither step is a multiple of the other. -/
theorem State.level_plane [Finite A] (S : State G s K N R) (B : Ground s K N) {w : A ⧸ K}
    (r2 : R 2 = said fun Y => Y w = Y (w - (s 0 : A ⧸ K)))
    (r3 : R 3 = said fun Y => Y w = Y (w - (s 1 : A ⧸ K)))
    (h01 : ∀ n : ℕ, (s 1 : A ⧸ K) ≠ n • (s 0 : A ⧸ K))
    (h10 : ∀ n : ℕ, (s 0 : A ⧸ K) ≠ n • (s 1 : A ⧸ K)) :
    ∃ R', State G s K N R' ∧ R' 2 = R' 3 := by
  classical
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (w - (s 0 : A ⧸ K) - (s 1 : A ⧸ K))
  set a : A ⧸ K := (s 0 : A ⧸ K) with ha
  set b : A ⧸ K := (s 1 : A ⧸ K) with hb
  have na : a ≠ 0 := fun h => h10 0 (by rw [h, zero_smul])
  have nb : b ≠ 0 := fun h => h01 0 (by rw [h, zero_smul])
  -- a multiple, up to the order
  have pre : ∀ (n : ℕ) (c d : A ⧸ K), c + d = n • c → ∃ n' : ℕ, d = n' • c := by
    intro n c d h
    have h0 : 0 < addOrderOf c := addOrderOf_pos c
    refine ⟨n + (addOrderOf c - 1), ?_⟩
    have h1 : addOrderOf c • c = 0 := addOrderOf_nsmul_eq_zero c
    obtain ⟨r, hr⟩ : ∃ r, addOrderOf c = r + 1 := ⟨addOrderOf c - 1, by omega⟩
    rw [hr, Nat.add_sub_cancel]
    rw [hr, add_smul, one_smul] at h1
    rw [add_smul, ← h, add_right_comm, add_comm c, h1, zero_add]
  have wa : ∀ n : ℕ, (v : A ⧸ K) + n • a ≠ w := by
    intro n h
    rw [hv, sub_sub, sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj] at h
    obtain ⟨n', h'⟩ := pre n a b h.symm
    exact h01 n' h'
  have wb : ∀ n : ℕ, (v : A ⧸ K) + n • b ≠ w := by
    intro n h
    rw [hv, sub_sub, sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj, add_comm a b] at h
    obtain ⟨n', h'⟩ := pre n b a h.symm
    exact h10 n' h'
  have e1 : (v : A ⧸ K) + 1 • a = w - b := by rw [hv, one_smul]; abel
  have e2 : (v : A ⧸ K) + 1 • b = w - a := by rw [hv, one_smul]; abel
  have n1 : w - a ≠ w := fun h => na (by simpa using h)
  have n2 : w - b ≠ w := fun h => nb (by simpa using h)
  -- the same function but at `w`
  let f : (A ⧸ K → Bool) → A ⧸ K → A ⧸ K → Bool := fun Y c => Function.update Y w (Y c)
  have fo : ∀ Y c t, t ≠ w → f Y c t = Y t := fun Y c t h => Function.update_of_ne h _ _
  have fw : ∀ Y c, f Y c w = Y c := fun Y c => Function.update_self _ _ _
  have mk : ∀ (n : ℕ) (c : A), ((v + n • c : A) : A ⧸ K) = (v : A ⧸ K) + n • (c : A ⧸ K) :=
    fun n c => rfl
  obtain ⟨R₁, S₁, q2, q3⟩ := S.line B (Or.inl rfl) v (by
      rw [r2, r3]
      rintro Z ⟨Y, -, e⟩
      exact ⟨_, mem_said (Y := f Y (w - b)) (by rw [fw, fo _ _ _ n2]), fun n => by
        rw [e]; exact (fo _ _ _ (wa n)).symm⟩) (by
      rw [r2, r3]
      rintro Z ⟨Y, -, e⟩
      exact ⟨_, mem_said (Y := f Y (w - a)) (by rw [fw, fo _ _ _ n1]), fun n => by
        rw [e]; exact (fo _ _ _ (wa n)).symm⟩)
  rw [r2, said_level] at q2
  rw [r3, said_level] at q3
  have v0 : (v : A ⧸ K) ≠ w := by simpa using wa 0
  obtain ⟨R₂, S₂, t2, t3⟩ := S₁.line B (Or.inr rfl) v (by
      rw [q2, q3]
      rintro Z ⟨Y, ⟨-, l⟩, e⟩
      exact ⟨_, mem_said (Y := f Y (w - b)) ⟨by rw [fw, fo _ _ _ n2], fun n => by
        rw [fo _ _ _ (wa n), fo _ _ _ v0, l]⟩, fun n => by
        rw [e]; exact (fo _ _ _ (wb n)).symm⟩) (by
      rw [q2, q3]
      rintro Z ⟨Y, ⟨-, l⟩, e⟩
      exact ⟨_, mem_said (Y := f Y (w - a)) ⟨by rw [fw, fo _ _ _ n1], fun n => by
        rw [fo _ _ _ (wa n), fo _ _ _ v0, l]⟩, fun n => by
        rw [e]; exact (fo _ _ _ (wb n)).symm⟩)
  refine ⟨R₂, S₂, ?_⟩
  rw [t2, t3, q2, q3, said_level, said_level]
  refine said_congr fun Y => ?_
  constructor
  all_goals
    rintro ⟨⟨h, l⟩, l'⟩
    refine ⟨⟨?_, l⟩, l'⟩
    have k1 := l 1
    have k2 := l' 1
    rw [← ha, e1] at k1
    rw [← hb, e2] at k2
    rw [h, k1, k2]

/-- The colours 2 and 3 agree when the step `s i` goes through all classes. The colour `j` has
joined `w` to its neighbour, and the colour `j'` to `w - μ s i`. -/
theorem State.level_ring [Finite A] (S : State G s K N R) (B : Ground s K N)
    (hi : i = 0 ∨ i = 1) {j' : Fin 4} (hj : (j = 2 ∧ j' = 3) ∨ (j = 3 ∧ j' = 2)) {w : A ⧸ K} {μ : ℕ}
    (m1 : 2 ≤ μ) (m2 : μ + 2 ≤ addOrderOf (s i : A ⧸ K))
    (gen : ∀ x : A ⧸ K, x ∈ AddSubgroup.zmultiples (s i : A ⧸ K))
    (r : R j = said fun Y => Y w = Y (w - (s i : A ⧸ K)))
    (r' : R j' = said fun Y => Y w = Y (w - μ • (s i : A ⧸ K))) :
    ∃ R', State G s K N R' ∧ R' 2 = R' 3 := by
  classical
  set e : A ⧸ K := (s i : A ⧸ K) with he
  set m := addOrderOf e with hm
  have jj : j ≠ j' := by rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have t1 : j = 2 ∨ j = 3 := by tauto
  have t2 : j' = 2 ∨ j' = 3 := by tauto
  -- how far below `w`
  obtain ⟨pos, hpos⟩ : ∃ pos : A ⧸ K → ℕ, ∀ n < m, pos (w - n • e) = n := by
    have h : ∀ x : A ⧸ K, ∃ n, n < m ∧ w - n • e = x := fun x => by
      have := gen (w - x)
      rw [mem_zmultiples_iff_mem_range_addOrderOf, Finset.mem_image] at this
      obtain ⟨n, hn, h⟩ := this
      exact ⟨n, Finset.mem_range.1 hn, by rw [h]; abel⟩
    choose pos h1 h2 using h
    refine ⟨pos, fun n hn => nsmul_injOn_Iio_addOrderOf (x := e) (h1 _) hn ?_⟩
    have := h2 (w - n • e)
    rwa [sub_right_inj] at this
  have nw : ∀ n, 1 ≤ n → n < m → w - n • e ≠ w := by
    intro n h1 h2 h
    have h3 := hpos n h2
    have h4 := hpos 0 (by omega)
    rw [zero_smul, sub_zero] at h4
    rw [h, h4] at h3
    omega
  -- a cut at the height `c`, with the value of `w` given
  let f : ℕ → Bool → A ⧸ K → Bool := fun c β x => if x = w then β else decide (c ≤ pos x)
  have f1 : ∀ c β n, 1 ≤ n → n < m → f c β (w - n • e) = decide (c ≤ n) := fun c β n h1 h2 => by
    simp only [f, nw n h1 h2, ite_false, hpos n h2]
  have f0 : ∀ c β, f c β w = β := fun c β => by simp [f]
  let D : ℕ → ℕ → (A ⧸ K → Bool) → Prop := fun ν c Y => Y w = Y (w - ν • e) ∧
    ∀ n, 1 ≤ n → n < c → Y (w - n • e) = Y (w - (n + 1) • e)
  have fD : ∀ ν c c', 1 ≤ ν → ν < m → c < m → c < c' →
      D ν c (f c' (decide (c' ≤ ν))) := by
    intro ν c c' h1 h2 h3 h4
    refine ⟨by rw [f0, f1 _ _ _ h1 h2], fun n h5 h6 => ?_⟩
    rw [f1 _ _ _ h5 (by omega), f1 _ _ _ (by omega) (by omega)]
    have : ¬ c' ≤ n := by omega
    have : ¬ c' ≤ n + 1 := by omega
    simp [*]
  -- two more classes
  have more : ∀ (R₀ : Fin 4 → Set (A → Bool)) (t : Fin 4) (ν c : ℕ), State G s K N R₀ →
      t = 2 ∨ t = 3 → 1 ≤ ν → ν < m → 1 ≤ c → c + 2 < m → R₀ t = said (D ν c) →
      ∃ R', State G s K N R' ∧ R' t = said (D ν (c + 2)) ∧ ∀ t', t' ≠ t → R' t' = R₀ t' := by
    intro R₀ t ν c S₀ ht h1 h2 h3 h4 h5
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (w - (c + 2) • e)
    have x1 : ((x + s i : A) : A ⧸ K) = w - (c + 1) • e := by
      change (x : A ⧸ K) + e = _
      rw [hx, add_smul c 2, add_smul c 1, two_smul, one_smul]; abel
    have x1' : ((x + 1 • s i : A) : A ⧸ K) = w - (c + 1) • e := by rw [one_smul]; exact x1
    have x2 : ((x + 1 • s i + s i : A) : A ⧸ K) = w - c • e := by
      change ((x + 1 • s i : A) : A ⧸ K) + e = _
      rw [x1', add_smul c 1, one_smul]; abel
    have T := S₀.same B hi ht (x := x) (p := 1) le_rfl (by rw [← he]; omega) (by
        rw [h5]
        refine ⟨_, mem_said (fD ν c (c + 2) h1 h2 (by omega) (by omega)), ?_⟩
        simp only [hx, x1]
        rw [f1 _ _ _ (by omega) (by omega), f1 _ _ _ (by omega) (by omega)]
        simp) (by
        rw [h5]
        refine ⟨_, mem_said (fD ν c (c + 1) h1 h2 (by omega) (by omega)), ?_⟩
        simp only [hx, x1, x1', x2]
        rw [f1 _ _ _ (by omega) (by omega), f1 _ _ _ (by omega) (by omega),
          f1 _ _ _ (by omega) (by omega)]
        simp)
    refine ⟨_, T, ?_, fun t' h => by rw [closed_ne h, closed_ne h]⟩
    rw [closed_self, closed_self, h5, said_and, said_and, hx, x1, x1', x2]
    refine said_congr fun Y => ⟨?_, ?_⟩
    · rintro ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩
      refine ⟨k1, fun n h h' => ?_⟩
      by_cases n1 : n < c
      · exact k2 n h n1
      by_cases n2 : n = c
      · rw [n2]; exact k4.symm
      have n3 : n = c + 1 := by omega
      rw [n3]; exact k3.symm
    · rintro ⟨k1, k2⟩
      exact ⟨⟨⟨k1, fun n h h' => k2 n h (by omega)⟩, (k2 (c + 1) (by omega) (by omega)).symm⟩,
        (k2 c h3 (by omega)).symm⟩
  have chain : ∀ n, 2 * n + 1 < m → ∃ R', State G s K N R' ∧ R' j = said (D 1 (2 * n + 1)) ∧
      R' j' = said (D μ (2 * n + 1)) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨R, S, ?_, ?_⟩
      · rw [r]
        refine said_congr fun Y => ⟨fun h => ⟨by rw [one_smul]; exact h, fun n _ _ => by omega⟩,
          fun h => by have := h.1; rwa [one_smul] at this⟩
      · rw [r']
        exact said_congr fun Y => ⟨fun h => ⟨h, fun n _ _ => by omega⟩, fun h => h.1⟩
    | succ n ih =>
      intro hn
      obtain ⟨R₁, S₁, a1, a2⟩ := ih (by omega)
      obtain ⟨R₂, S₂, b1, b2⟩ := more R₁ j 1 _ S₁ t1 le_rfl (by omega) (by omega) (by omega) a1
      obtain ⟨R₃, S₃, c1, c2⟩ := more R₂ j' μ _ S₂ t2 (by omega) (by omega) (by omega) (by omega)
        ((b2 j' jj.symm).trans a2)
      exact ⟨R₃, S₃, (c2 j jj).trans b1, c1⟩
  obtain ⟨n, h1, h2⟩ : ∃ n, μ ≤ 2 * n + 1 ∧ 2 * n + 1 < m := ⟨μ / 2, by omega, by omega⟩
  obtain ⟨R', S', a1, a2⟩ := chain n h2
  refine ⟨R', S', ?_⟩
  have same : R' j = R' j' := by
    rw [a1, a2]
    have go : ∀ Y : A ⧸ K → Bool, (∀ n', 1 ≤ n' → n' < 2 * n + 1 →
        Y (w - n' • e) = Y (w - (n' + 1) • e)) → ∀ ν, 1 ≤ ν → ν ≤ 2 * n + 1 →
        Y (w - ν • e) = Y (w - 1 • e) := by
      intro Y l ν k1 k2
      induction ν, k1 using Nat.le_induction with
      | base => rfl
      | succ ν k1 ih => rw [← l ν k1 (by omega), ih (by omega)]
    refine said_congr fun Y => ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    · rw [h.1, go Y h.2 μ (by omega) h1]
    · rw [h.1, go Y h.2 μ (by omega) h1]
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [same, same.symm]

end HostLayers
