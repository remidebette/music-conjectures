module

public import MusicConjectures.Paths.WalkSwitch
public import MusicConjectures.Paths.ZigzagWalks

/-!
# Three steps, three closed walks modulo a subgroup with known moves

`K` is a subgroup of a finite commutative group `A`, and the class of each of three steps `a`,
`b`, `c` generates the quotient. The edges of each step are the lift of a closed walk modulo `K`
(`ClassWalks.walk_multiples`), which is moved by `n • a` after one round, where `n` is the index
of `K`: the lift is one cycle only if `n • a` generates `K`.

Here the three walks exchange two squares. The walk of `a` gives two edges to that of `b` and
takes two of its edges; then it gives two other edges to the walk of `c` and takes two of its
edges. Each exchange is a stretch walked the other way (`WalkSwitch.lean`), so the three new walks
are closed walks modulo `K` whose lifts share out the edges of the three steps, and their moves
after one round are known:

* that of `a` is moved by `n • a + 2 • (b - u • a) + 2 • (c - v • a)`, where `b` is in the class
  of `u • a` and `c` in that of `v • a`;
* that of `b` by `n • b + 2 • (a - j • b)`, where `a` is in the class of `j • b`;
* that of `c` by `n • c + 2 • (a - j' • c)`, where `a` is in the class of `j' • c`.

* `ClassWalks.Walk.square`: one exchange of a square.
* **`ClassWalks.exists_three_walks`**: the three walks.

To lift Hamilton cycles of a quotient is the method of C. Fan, D. R. Lick and J. Liu,
*Pseudo-cartesian product and hamiltonian decompositions of Cayley graphs on abelian groups*,
Discrete Math. 158 (1996) 49–62, Section 3 pp. 55–61.
-/

@[expose] public section

namespace ClassWalks

open SimpleGraph

variable {A : Type*} [AddCommGroup A] {K : AddSubgroup A} {t : A} {d : ℕ} {q : ℤ → A}

/-- The copies of an edge are those of the same edge moved by an element of `K`. -/
theorem rung_eq {y y' z z' : A} (h : z - y ∈ K) (e : z' - z = y' - y) :
    rung K z z' = rung K y y' := by
  have key : ∀ {y y' z z' : A}, z - y ∈ K → z' - z = y' - y → rung K z z' ≤ rung K y y' := by
    intro y y' z z' h e x x' hx
    rw [rung, fromRel_adj] at hx ⊢
    obtain ⟨ne, hx⟩ := hx
    refine ⟨ne, hx.imp ?_ ?_⟩ <;>
    · rintro ⟨k, hk, rfl, rfl⟩
      refine ⟨z - y + k, K.add_mem h hk, by abel, ?_⟩
      rw [show z' = z + (y' - y) by rw [← e]; abel]
      abel
  refine le_antisymm (key h e) (key ?_ ?_)
  · have := K.neg_mem h
    rwa [neg_sub] at this
  · exact e.symm

/-- The copies of an edge of the step `g` are edges of this step. -/
theorem rung_le (y g : A) : rung K y (y + g) ≤ circulantGraph {g} := by
  intro x x' hx
  rw [rung, fromRel_adj] at hx
  rw [circulantGraph_adj]
  obtain ⟨ne, ⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩⟩ := hx
  · exact ⟨ne, Or.inr (by rw [Set.mem_singleton_iff]; abel)⟩
  · exact ⟨ne, Or.inl (by rw [Set.mem_singleton_iff]; abel)⟩

/-- The copies of two edges of one step in different classes have no common edge. -/
theorem disjoint_rung {y z g : A} (h : y - z ∉ K) (hg : g + g ≠ 0) :
    Disjoint (rung K y (y + g)) (rung K z (z + g)) := by
  rw [SimpleGraph.disjoint_left]
  intro x x' hx hx'
  rw [rung, fromRel_adj] at hx hx'
  obtain ⟨-, hx⟩ := hx
  obtain ⟨-, hx'⟩ := hx'
  have same : ∀ {k k' : A}, k ∈ K → k' ∈ K → y + k = z + k' → False := fun {k k'} hk hk' e =>
    h (by rw [show y - z = k' - k by rw [sub_eq_sub_iff_add_eq_add, e]; abel]
          exact K.sub_mem hk' hk)
  have cross : ∀ {k k' : A}, y + k = z + g + k' → y + g + k = z + k' → False :=
    fun {k k'} e e' => hg (by
      have : g + g = (y + g + k) - (z + k') + ((z + g + k') - (y + k)) := by abel
      rw [this, e, e', sub_self, sub_self, add_zero])
  rcases hx with ⟨k, hk, e, e'⟩ | ⟨k, hk, e, e'⟩ <;>
    rcases hx' with ⟨k', hk', e₁, e₂⟩ | ⟨k', hk', e₁, e₂⟩
  · exact same hk hk' (e.symm.trans e₁)
  · exact cross (e.symm.trans e₂) (e'.symm.trans e₁)
  · exact cross (e.symm.trans e₂) (e'.symm.trans e₁)
  · exact same hk hk' (e.symm.trans e₁)

/-- The edges of two steps that are neither equal nor opposite. -/
theorem circulantGraph_singleton_disjoint {g h : A} (h1 : g ≠ h) (h2 : g + h ≠ 0) :
    Disjoint (circulantGraph {g}) (circulantGraph ({h} : Set A)) := by
  rw [SimpleGraph.disjoint_left]
  intro x x' hx hx'
  rw [circulantGraph_adj, Set.mem_singleton_iff, Set.mem_singleton_iff] at hx hx'
  rcases hx.2 with e | e <;> rcases hx'.2 with e' | e'
  · exact h1 (e.symm.trans e')
  · exact h2 (by rw [← e, ← e']; abel)
  · exact h2 (by rw [← e, ← e']; abel)
  · exact h1 (e.symm.trans e')

/-- The lift of a walk along one step, from any place, is the edges of this step. -/
theorem lift_multiples_add {u x : A} (u0 : u ≠ 0) (hd : 3 ≤ d)
    (W : Walk K d (fun i => i • u + x) t) :
    lift K (fun i : ℤ => i • u + x) = circulantGraph {u} := by
  ext y y'
  obtain ⟨i, k, hk, rfl⟩ := W.exists_place y
  rw [W.lift_adj hd hk, circulantGraph_adj]
  simp only [add_smul, sub_smul, one_smul, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl)
    · refine ⟨fun h => u0 ?_, Or.inr (by abel)⟩
      have h' := sub_eq_zero.2 h.symm
      rw [← h']
      abel
    · refine ⟨fun h => u0 ?_, Or.inl (by abel)⟩
      have h' := sub_eq_zero.2 h
      rw [← h']
      abel
  · rintro ⟨-, h | h⟩
    · have h' := sub_eq_iff_eq_add.1 h
      exact Or.inr (by rw [show i • u - u + x + k = i • u + x + k - u by abel, h']; abel)
    · exact Or.inl (by rw [sub_eq_iff_eq_add.1 h]; abel)

omit [AddCommGroup A] in
/-- Three graphs without common edge, after two exchanges: the first gives `R` to the second and
takes `S`, then gives `R'` to the third and takes `T`. The first two share no edge. -/
theorem shared_first {Ca Cb Cc R R' S T : SimpleGraph A} (dab : Disjoint Ca Cb)
    (dac : Disjoint Ca Cc) (dbc : Disjoint Cb Cc) (dR : Disjoint R R') (lR : R ≤ Ca) (lR' : R' ≤ Ca)
    (lS : S ≤ Cb) (lT : T ≤ Cc) :
    Disjoint ((Ca \ R ⊔ S) \ R' ⊔ T) (Cb \ S ⊔ R) := by
  rw [SimpleGraph.disjoint_left] at dab dac dbc dR
  rw [SimpleGraph.disjoint_left]
  intro x x'
  have := dab x x'; have := dac x x'; have := dbc x x'; have := dR x x'
  have := @lR x x'; have := @lR' x x'; have := @lS x x'; have := @lT x x'
  simp only [sup_adj, sdiff_adj]
  tauto

omit [AddCommGroup A] in
/-- After the two exchanges, the first and the third graph share no edge. -/
theorem shared_second {Ca Cb Cc R R' S T : SimpleGraph A} (dab : Disjoint Ca Cb)
    (dac : Disjoint Ca Cc) (dbc : Disjoint Cb Cc) (dR : Disjoint R R') (lR : R ≤ Ca) (lR' : R' ≤ Ca)
    (lS : S ≤ Cb) (lT : T ≤ Cc) :
    Disjoint ((Ca \ R ⊔ S) \ R' ⊔ T) (Cc \ T ⊔ R') := by
  rw [SimpleGraph.disjoint_left] at dab dac dbc dR
  rw [SimpleGraph.disjoint_left]
  intro x x'
  have := dab x x'; have := dac x x'; have := dbc x x'; have := dR x x'
  have := @lR x x'; have := @lR' x x'; have := @lS x x'; have := @lT x x'
  simp only [sup_adj, sdiff_adj]
  tauto

omit [AddCommGroup A] in
/-- After the two exchanges, the second and the third graph share no edge. -/
theorem shared_third {Ca Cb Cc R R' S T : SimpleGraph A} (dab : Disjoint Ca Cb)
    (dac : Disjoint Ca Cc) (dbc : Disjoint Cb Cc) (dR : Disjoint R R') (lR : R ≤ Ca) (lR' : R' ≤ Ca)
    (lS : S ≤ Cb) (lT : T ≤ Cc) :
    Disjoint (Cb \ S ⊔ R) (Cc \ T ⊔ R') := by
  rw [SimpleGraph.disjoint_left] at dab dac dbc dR
  rw [SimpleGraph.disjoint_left]
  intro x x'
  have := dab x x'; have := dac x x'; have := dbc x x'; have := dR x x'
  have := @lR x x'; have := @lR' x x'; have := @lS x x'; have := @lT x x'
  simp only [sup_adj, sdiff_adj]
  tauto

omit [AddCommGroup A] in
/-- After the two exchanges, the three graphs have the same edges as before. -/
theorem shared_sup {Ca Cb Cc R R' S T : SimpleGraph A} (dab : Disjoint Ca Cb) (lR : R ≤ Ca)
    (lR' : R' ≤ Ca) (lS : S ≤ Cb) (lT : T ≤ Cc) :
    (Ca \ R ⊔ S) \ R' ⊔ T ⊔ (Cb \ S ⊔ R) ⊔ (Cc \ T ⊔ R') = Ca ⊔ Cb ⊔ Cc := by
  rw [SimpleGraph.disjoint_left] at dab
  ext x x'
  simp only [sup_adj, sdiff_adj]
  constructor
  · rintro (((⟨⟨h, -⟩ | h, -⟩ | h) | (⟨h, -⟩ | h)) | (⟨h, -⟩ | h))
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr (lS h)), Or.inr (lT h), Or.inl (Or.inr h),
      Or.inl (Or.inl (lR h)), Or.inr h, Or.inl (Or.inl (lR' h))]
  · rintro ((h | h) | h)
    · by_cases hr : R.Adj x x'
      · exact Or.inl (Or.inr (Or.inr hr))
      by_cases hr' : R'.Adj x x'
      · exact Or.inr (Or.inr hr')
      · exact Or.inl (Or.inl (Or.inl ⟨Or.inl ⟨h, hr⟩, hr'⟩))
    · by_cases hs : S.Adj x x'
      · exact Or.inl (Or.inl (Or.inl ⟨Or.inr hs, fun h' => dab x x' (lR' h') h⟩))
      · exact Or.inl (Or.inr (Or.inl ⟨h, hs⟩))
    · by_cases ht : T.Adj x x'
      · exact Or.inl (Or.inl (Or.inr ht))
      · exact Or.inr (Or.inl ⟨h, ht⟩)

/-- **One exchange of a square.** The walk takes the step `h` after the places `i` and `j`, and
the step `g` leads from the place `i` to the class of the place `j`. The new walk takes the step
`g` after the two ends of the first edge instead. -/
theorem Walk.square (W : Walk K d q t) (hd : 3 ≤ d) {i j : ℤ} (hi : 0 ≤ i) (hij : i < j)
    (hj : j < d) {g h κ : A} (hκ : κ ∈ K) (e : q j + κ = q i + g) (ei : q (i + 1) = q i + h)
    (ej : q (j + 1) = q j + h) :
    Walk K d (ClassWalks.switch q d i j κ (κ + κ) t) (t + (κ + κ)) ∧
      lift K (ClassWalks.switch q d i j κ (κ + κ) t) =
        (lift K q \ (rung K (q i) (q i + h) ⊔ rung K (q j) (q j + h))) ⊔
          (rung K (q i) (q i + g) ⊔ rung K (q i + h + κ) (q i + h + κ + g)) := by
  refine ⟨W.switch hi hij hj hκ (K.add_mem hκ hκ), ?_⟩
  rw [W.lift_switch hd hi hij hj hκ (K.add_mem hκ hκ), ei, ej, e]
  congr 3
  rw [show q j = q i + g - κ by rw [← e]; abel]
  abel

/-- **Three steps give three walks with known moves.** The class of each step generates the
quotient by `K`; `b` is in the class of `u • a` and `c` in that of `v • a`, with `u`, `v` from 2
on, different, and `u + v + 2` at most the index of `K`. -/
theorem exists_three_walks [Finite A] {a b c : A} {u v : ℤ}
    (ta : AddSubgroup.zmultiples (a : A ⧸ K) = ⊤) (tb : AddSubgroup.zmultiples (b : A ⧸ K) = ⊤)
    (tc : AddSubgroup.zmultiples (c : A ⧸ K) = ⊤) (hu : 2 ≤ u) (hv : 2 ≤ v) (ne : u ≠ v)
    (huv : u + v + 2 ≤ K.index) (hb : b - u • a ∈ K) (hc : c - v • a ∈ K) :
    ∃ (j j' : ℤ) (q₀ q₁ q₂ : ℤ → A), 0 < j ∧ j < K.index ∧ 0 < j' ∧ j' < K.index ∧
      a - j • b ∈ K ∧ a - j' • c ∈ K ∧
      Walk K K.index q₀
        ((K.index : ℤ) • a + (b - u • a + (b - u • a)) + (c - v • a + (c - v • a))) ∧
      Walk K K.index q₁ ((K.index : ℤ) • b + (a - j • b + (a - j • b))) ∧
      Walk K K.index q₂ ((K.index : ℤ) • c + (a - j' • c + (a - j' • c))) ∧
      Disjoint (lift K q₀) (lift K q₁) ∧ Disjoint (lift K q₀) (lift K q₂) ∧
      Disjoint (lift K q₁) (lift K q₂) ∧
      lift K q₀ ⊔ lift K q₁ ⊔ lift K q₂ = circulantGraph {a, b, c} := by
  obtain ⟨n, hn⟩ : ∃ n, n = K.index := ⟨_, rfl⟩
  rw [← hn] at huv ⊢
  have n3 : 3 ≤ n := by omega
  have Wa := walk_multiples ta
  have Wb := walk_multiples tb
  have Wc := walk_multiples tc
  rw [← hn] at Wa Wb Wc
  -- multiples of `a` in `K`
  have za : ∀ {x : ℤ}, x • a ∈ K → x ≠ 0 → -n < x → x < n → False := by
    intro x h x0 h1 h2
    have h3 := Wa.inj (i := x) (j := 0) (by simpa using h)
    rw [sub_zero] at h3
    exact x0 (Int.eq_zero_of_abs_lt_dvd h3 (abs_lt.2 ⟨h1, h2⟩))
  have a0 : a ≠ 0 := fun h => za (x := 1) (by simp [h, K.zero_mem]) one_ne_zero (by omega)
    (by omega)
  have nb : ∀ {x : ℤ}, x - u ≠ 0 → -n < x - u → x - u < n → b ≠ x • a := fun h0 h1 h2 e =>
    za (by rw [e, ← sub_smul] at hb; exact hb) h0 h1 h2
  have nc : ∀ {x : ℤ}, x - v ≠ 0 → -n < x - v → x - v < n → c ≠ x • a := fun h0 h1 h2 e =>
    za (by rw [e, ← sub_smul] at hc; exact hc) h0 h1 h2
  have b0 : b ≠ 0 := fun h => nb (x := 0) (by omega) (by omega) (by omega) (by simp [h])
  have c0 : c ≠ 0 := fun h => nc (x := 0) (by omega) (by omega) (by omega) (by simp [h])
  have dab : Disjoint (circulantGraph {a}) (circulantGraph ({b} : Set A)) :=
    circulantGraph_singleton_disjoint
      (fun h => nb (x := 1) (by omega) (by omega) (by omega) (by simp [h]))
      fun h => nb (x := -1) (by omega) (by omega) (by omega)
        (by rw [neg_smul, one_smul]; exact (neg_eq_of_add_eq_zero_right h).symm)
  have dac : Disjoint (circulantGraph {a}) (circulantGraph ({c} : Set A)) :=
    circulantGraph_singleton_disjoint
      (fun h => nc (x := 1) (by omega) (by omega) (by omega) (by simp [h]))
      fun h => nc (x := -1) (by omega) (by omega) (by omega)
        (by rw [neg_smul, one_smul]; exact (neg_eq_of_add_eq_zero_right h).symm)
  have dbc : Disjoint (circulantGraph {b}) (circulantGraph ({c} : Set A)) :=
    circulantGraph_singleton_disjoint
      (fun h => za (x := v - u) (by
        have := K.sub_mem hb hc
        rw [h] at this
        convert this using 1
        module) (by omega) (by omega) (by omega))
      fun h => za (x := u + v) (by
        have := K.neg_mem (K.add_mem hb hc)
        convert this using 1
        rw [show b = -c from eq_neg_of_add_eq_zero_left h]
        module) (by omega) (by omega) (by omega)
  -- the place of the class of `a` on the walks of `b` and of `c`
  have place : ∀ {g : A}, Walk K n (fun i : ℤ => i • g) ((n : ℤ) • g) →
      ∃ j : ℤ, 0 < j ∧ j < n ∧ a - j • g ∈ K := by
    intro g W
    obtain ⟨i, hi⟩ := W.surj a
    have d0 : (0 : ℤ) < n := by omega
    have h1 : a - (i % n) • g ∈ K := by
      have := K.add_mem hi (W.sub_emod_mem i)
      rwa [sub_add_sub_cancel] at this
    refine ⟨i % n, lt_of_le_of_ne (Int.emod_nonneg i d0.ne') fun h => ?_,
      Int.emod_lt_of_pos i d0, h1⟩
    rw [← h, zero_smul, sub_zero] at h1
    exact za (x := 1) (by simpa using h1) one_ne_zero (by omega) (by omega)
  obtain ⟨j, j0, jn, hj⟩ := place Wb
  obtain ⟨j', j0', jn', hj'⟩ := place Wc
  have hbK := K.add_mem hb hb
  -- the walk of `a` gives two edges to that of `b`
  obtain ⟨W₁, L₁⟩ := Wa.square n3 (i := 0) (j := u) le_rfl (by omega) (by omega) (g := b)
    (h := a) hb (by module) (by module) (by module)
  obtain ⟨W₁', L₁'⟩ := Wb.square n3 (i := 0) (j := j) le_rfl j0 jn (g := a) (h := b) hj
    (by module) (by module) (by module)
  -- then two edges to that of `c`
  have e₁ : ∀ r : ℤ, u < r → r ≤ n → switch (fun i : ℤ => i • a) n 0 u (b - u • a)
      (b - u • a + (b - u • a)) ((n : ℤ) • a) r = r • a + (b - u • a + (b - u • a)) :=
    fun r h1 h2 => Wa.switch_of_gt le_rfl (by omega) h1 h2
  obtain ⟨W₂, L₂⟩ := W₁.square n3 (i := u + 1) (j := u + 1 + v) (by omega) (by omega)
    (by omega) (g := c) (h := a) hc
    (by rw [e₁ _ (by omega) (by omega), e₁ _ (by omega) (by omega)]; module)
    (by rw [e₁ _ (by omega) (by omega), e₁ _ (by omega) (by omega)]; module)
    (by rw [e₁ _ (by omega) (by omega), e₁ _ (by omega) (by omega)]; module)
  rw [e₁ _ (by omega) (by omega), e₁ _ (by omega) (by omega)] at L₂
  have Wc' := Wc.add_right ((u + 1) • a + (b - u • a + (b - u • a)))
  obtain ⟨W₂', L₂'⟩ := Wc'.square n3 (i := 0) (j := j') le_rfl j0' jn' (g := a) (h := c) hj'
    (by module) (by module) (by module)
  rw [lift_multiples a0 n3 Wa] at L₁
  rw [lift_multiples b0 n3 Wb] at L₁'
  rw [lift_multiples_add c0 n3 Wc'] at L₂'
  -- the same edges, named once
  have r₁ : rung K ((0 : ℤ) • b) ((0 : ℤ) • b + b) = rung K ((0 : ℤ) • a) ((0 : ℤ) • a + b) := by
    rw [zero_smul, zero_smul]
  have r₂ : rung K (j • b) (j • b + b) =
      rung K ((0 : ℤ) • a + a + (b - u • a)) ((0 : ℤ) • a + a + (b - u • a) + b) :=
    (rung_eq (by
      have := K.add_mem hj hb
      convert this using 1
      module) (by abel)).symm
  have r₃ : rung K ((0 : ℤ) • b) ((0 : ℤ) • b + a) = rung K ((0 : ℤ) • a) ((0 : ℤ) • a + a) := by
    rw [zero_smul, zero_smul]
  have r₄ : rung K ((0 : ℤ) • b + b + (a - j • b)) ((0 : ℤ) • b + b + (a - j • b) + a) =
      rung K (u • a) (u • a + a) :=
    rung_eq (by
      have := K.add_mem hj hb
      convert this using 1
      module) (by abel)
  have r₅ : rung K (j' • c + ((u + 1) • a + (b - u • a + (b - u • a))))
      (j' • c + ((u + 1) • a + (b - u • a + (b - u • a))) + c) =
      rung K ((u + 1) • a + (b - u • a + (b - u • a)) + a + (c - v • a))
        ((u + 1) • a + (b - u • a + (b - u • a)) + a + (c - v • a) + c) :=
    (rung_eq (by
      have := K.add_mem hj' hc
      convert this using 1
      module) (by abel)).symm
  have r₆ : rung K ((0 : ℤ) • c + ((u + 1) • a + (b - u • a + (b - u • a))) + c + (a - j' • c))
      ((0 : ℤ) • c + ((u + 1) • a + (b - u • a + (b - u • a))) + c + (a - j' • c) + a) =
      rung K ((u + 1 + v) • a + (b - u • a + (b - u • a)))
        ((u + 1 + v) • a + (b - u • a + (b - u • a)) + a) :=
    rung_eq (by
      have := K.add_mem hj' hc
      convert this using 1
      module) (by abel)
  have r₇ : rung K ((0 : ℤ) • c + ((u + 1) • a + (b - u • a + (b - u • a))))
      ((0 : ℤ) • c + ((u + 1) • a + (b - u • a + (b - u • a))) + c) =
      rung K ((u + 1) • a + (b - u • a + (b - u • a)))
        ((u + 1) • a + (b - u • a + (b - u • a)) + c) := by
    rw [zero_smul, zero_add]
  have r₈ : rung K ((0 : ℤ) • c + ((u + 1) • a + (b - u • a + (b - u • a))))
      ((0 : ℤ) • c + ((u + 1) • a + (b - u • a + (b - u • a))) + a) =
      rung K ((u + 1) • a + (b - u • a + (b - u • a)))
        ((u + 1) • a + (b - u • a + (b - u • a)) + a) := by
    rw [zero_smul, zero_add]
  rw [r₁, r₂, r₃, r₄] at L₁'
  rw [r₇, r₅, r₈, r₆] at L₂'
  -- the edges given by the walk of `a` twice are different
  have a2 : a + a ≠ 0 := fun h => za (x := 2) (by
    rw [show (2 : ℤ) • a = a + a by module, h]; exact K.zero_mem) (by omega) (by omega) (by omega)
  have out : ∀ {x y : ℤ} {k : A}, k ∈ K → x - y ≠ 0 → -n < x - y → x - y < n →
      x • a - (y • a + k) ∉ K := fun {x y k} hk h0 h1 h2 h =>
    za (x := x - y) (by
      have := K.add_mem h hk
      convert this using 1
      module) h0 h1 h2
  have dR : Disjoint (rung K ((0 : ℤ) • a) ((0 : ℤ) • a + a) ⊔ rung K (u • a) (u • a + a))
      (rung K ((u + 1) • a + (b - u • a + (b - u • a)))
          ((u + 1) • a + (b - u • a + (b - u • a)) + a) ⊔
        rung K ((u + 1 + v) • a + (b - u • a + (b - u • a)))
          ((u + 1 + v) • a + (b - u • a + (b - u • a)) + a)) :=
    disjoint_sup_left.2
      ⟨disjoint_sup_right.2 ⟨disjoint_rung (out hbK (by omega) (by omega) (by omega)) a2,
          disjoint_rung (out hbK (by omega) (by omega) (by omega)) a2⟩,
        disjoint_sup_right.2 ⟨disjoint_rung (out hbK (by omega) (by omega) (by omega)) a2,
          disjoint_rung (out hbK (by omega) (by omega) (by omega)) a2⟩⟩
  -- the edges are shared out
  have lR := sup_le (rung_le (K := K) ((0 : ℤ) • a) a) (rung_le (K := K) (u • a) a)
  have lR' := sup_le (rung_le (K := K) ((u + 1) • a + (b - u • a + (b - u • a))) a)
    (rung_le (K := K) ((u + 1 + v) • a + (b - u • a + (b - u • a))) a)
  have lS := sup_le (rung_le (K := K) ((0 : ℤ) • a) b)
    (rung_le (K := K) ((0 : ℤ) • a + a + (b - u • a)) b)
  have lT := sup_le (rung_le (K := K) ((u + 1) • a + (b - u • a + (b - u • a))) c)
    (rung_le (K := K) ((u + 1) • a + (b - u • a + (b - u • a)) + a + (c - v • a)) c)
  have h1 := shared_first dab dac dbc dR lR lR' lS lT
  have h2 := shared_second dab dac dbc dR lR lR' lS lT
  have h3 := shared_third dab dac dbc dR lR lR' lS lT
  have h4 := shared_sup dab lR lR' lS lT
  rw [← L₁, ← L₁', ← L₂, ← L₂'] at h4
  rw [← L₁, ← L₁'] at h1
  rw [← L₁, ← L₂'] at h2
  rw [← L₁', ← L₂'] at h3
  rw [← L₂] at h1 h2
  refine ⟨j, j', _, _, _, j0, jn, j0', jn', hj, hj', W₂, W₁', W₂', h1, h2, h3, h4.trans ?_⟩
  ext x x'
  simp only [sup_adj, circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

end ClassWalks
