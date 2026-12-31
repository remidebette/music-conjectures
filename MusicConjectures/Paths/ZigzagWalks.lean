module

public import MusicConjectures.Paths.EdgeColours
public import MusicConjectures.Paths.HalfSteps

/-!
# Eight neighbours: two steps, one of them doubled modulo the subgroup

`K` is a subgroup of a finite commutative group `A`, and `a`, `b` are two steps whose classes
generate the quotient. `ClassWalks.exists_walks` shares out the edges of `a` and `b` between the
lifts of two closed walks modulo `K` when neither `2 a` nor `2 b` is in `K`. Here `2 b` is in `K`:
the classes modulo `K` then make a ladder, with the class of `b` as rungs, and the two Hamilton
cycles of the classes use each rung twice. In the group itself the two edges of a rung are
different, as `2 b ≠ 0`, and the two walks are explicit.

* `ClassWalks.zigzag`: the walk `0, b, a + b, a + 2 b, 2 a + 2 b, ...`, which takes the steps `b`
  and `a` in turn. `ClassWalks.zigzag'` is the same walk moved by `b`.
* **`ClassWalks.exists_walks_zigzag`**: when `b` is not in the subgroup of `K` and `a + b`, the two
  walks are closed walks modulo `K` and their lifts share out the edges of `a` and `b`. Both are
  moved by `n • (a + b)` after one round, where `2 n` is the index of `K`.
* **`LiftedTours.exists_tours_zigzag`**: the same for the multiples of a step `s`, as two bundles of
  tours with the same shift.
* **`EightSteps.isHamiltonDecomposableInto_of_zigzag_same_multiples`**: eight neighbours, two steps
  `s` and `y` with the same multiples, and two steps `r`, `t` with `2 t` among them. On the product
  of a note clock of 78 notes and one of 2, the steps `(6, 0)`, `(60, 0)`, `(13, 1)` and `(9, 0)`
  are such a set: the multiples of `(6, 0)` have 12 classes, and twice `(9, 0)` is `(18, 0)`.
* **`EightSteps.isHamiltonDecomposableInto_of_zigzag_half`**: the same when the multiples of `y`
  are one half of those of `s`, with 9 classes or more.

To lift Hamilton cycles of a quotient is the method of C. Fan, D. R. Lick and J. Liu,
*Pseudo-cartesian product and hamiltonian decompositions of Cayley graphs on abelian groups*,
Discrete Math. 158 (1996) 49–62, Section 3 pp. 55–61.
-/

@[expose] public section

namespace ClassWalks

open SimpleGraph

variable {A : Type*} [AddCommGroup A] {K : AddSubgroup A}

/-- A walk modulo `K` meets as many classes as it has steps. -/
theorem Walk.card_eq {d : ℕ} {q : ℤ → A} {t : A} (W : Walk K d q t) (d0 : 0 < d) :
    Nat.card (A ⧸ K) = d := by
  have cls : ∀ {x y : A}, (x : A ⧸ K) = y ↔ x - y ∈ K := fun {x y} => by
    rw [eq_comm, QuotientAddGroup.eq, neg_add_eq_sub]
  have b : Function.Bijective fun i : Fin d => ((q ((i : ℕ) : ℤ) : A) : A ⧸ K) := by
    constructor
    · intro i j h
      have h1 := W.inj (cls.1 h)
      have hi := i.2
      have hj := j.2
      have h2 := Int.eq_zero_of_abs_lt_dvd h1 (abs_lt.2 ⟨by omega, by omega⟩)
      exact Fin.ext (by omega)
    · intro x
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨i, hi⟩ := W.surj x
      have h1 := Int.emod_nonneg i (show (d : ℤ) ≠ 0 by omega)
      have h2 := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega)
      refine ⟨⟨(i % d).toNat, by omega⟩, (cls.2 ?_).symm⟩
      have e : i = i % d + i / d * d := by
        have := Int.emod_add_mul_ediv i d
        linarith
      have h3 := W.shift_mul (i / d) (i % d)
      rw [← e] at h3
      rw [h3] at hi
      have h4 := K.add_mem hi (K.zsmul_mem W.mem (i / d))
      rw [Int.toNat_of_nonneg h1]
      convert h4 using 1
      abel
  simpa using (Nat.card_congr (Equiv.ofBijective _ b)).symm

/-- A walk moved by any element is a walk. -/
theorem Walk.add_right {d : ℕ} {q : ℤ → A} {t : A} (W : Walk K d q t) (b : A) :
    Walk K d (fun i => q i + b) t where
  mem := W.mem
  shift := fun i => by
    rw [W.shift]; abel
  surj := fun x => by
    obtain ⟨i, hi⟩ := W.surj (x - b)
    exact ⟨i, by convert hi using 1; abel⟩
  inj := fun {i j} h => W.inj (by convert h using 1; abel)

/-- The zigzag of two steps: `0, b, a + b, a + 2 b, 2 a + 2 b, ...`, the steps `b` and `a` in
turn. -/
def zigzag (a b : A) (i : ℤ) : A := (i / 2) • (a + b) + (i % 2) • b

/-- The zigzag moved by `b`. -/
def zigzag' (a b : A) (i : ℤ) : A := zigzag a b i + b

theorem zigzag_succ_even {a b : A} {i : ℤ} (h : i % 2 = 0) :
    zigzag a b (i + 1) = zigzag a b i + b := by
  have h1 : (i + 1) / 2 = i / 2 := by omega
  have h2 : (i + 1) % 2 = 1 := by omega
  rw [zigzag, zigzag, h1, h2, h]; module

theorem zigzag_succ_odd {a b : A} {i : ℤ} (h : i % 2 = 1) :
    zigzag a b (i + 1) = zigzag a b i + a := by
  have h1 : (i + 1) / 2 = i / 2 + 1 := by omega
  have h2 : (i + 1) % 2 = 0 := by omega
  rw [zigzag, zigzag, h1, h2, h]; module

/-- **The zigzag is a closed walk modulo `K`**, of `2 n` steps, when the multiples of `a + b` in `K`
are those of `n • (a + b)`, twice `b` is in `K`, and `b` differs from every multiple of `a + b` by
more than an element of `K`. -/
theorem walk_zigzag {a b : A} {n : ℕ}
    (gen : AddSubgroup.closure {(a : A ⧸ K), (b : A ⧸ K)} = ⊤)
    (hn : ∀ j : ℤ, j • (a + b) ∈ K ↔ (n : ℤ) ∣ j) (hb : b + b ∈ K)
    (out : ∀ j : ℤ, j • (a + b) + b ∉ K) :
    Walk K (2 * n) (zigzag a b) ((n : ℤ) • (a + b)) where
  mem := (hn n).2 (dvd_refl _)
  shift := fun i => by
    have h1 : (i + ((2 * n : ℕ) : ℤ)) / 2 = i / 2 + n := by push_cast; omega
    have h2 : (i + ((2 * n : ℕ) : ℤ)) % 2 = i % 2 := by push_cast; omega
    rw [zigzag, zigzag, h1, h2]; module
  surj := fun x => by
    have hx : (x : A ⧸ K) ∈ AddSubgroup.closure {(a : A ⧸ K), (b : A ⧸ K)} := by
      rw [gen]; trivial
    obtain ⟨m, l, h⟩ := AddSubgroup.mem_closure_pair.1 hx
    have hk : x - (m • a + l • b) ∈ K := by
      rw [← neg_add_eq_sub, ← QuotientAddGroup.eq]
      exact h
    obtain ⟨r, hr⟩ : ∃ r, r = (l - m) % 2 := ⟨_, rfl⟩
    obtain ⟨c, rfl⟩ : ∃ c, l = m + r + 2 * c := ⟨(l - m) / 2, by omega⟩
    have h1 : (2 * m + r) / 2 = m := by omega
    have h2 : (2 * m + r) % 2 = r := by omega
    refine ⟨2 * m + r, ?_⟩
    have := K.add_mem hk (K.zsmul_mem hb c)
    convert this using 1
    rw [zigzag, h1, h2]; module
  inj := fun {i j} h => by
    have hi := Int.emod_add_mul_ediv i 2
    have hj := Int.emod_add_mul_ediv j 2
    have same : i % 2 = j % 2 → ((2 * n : ℕ) : ℤ) ∣ i - j := fun e => by
      have h' : (i / 2 - j / 2) • (a + b) ∈ K := by
        convert h using 1
        rw [zigzag, zigzag, e]; module
      obtain ⟨c, hc⟩ := (hn _).1 h'
      exact ⟨c, by push_cast; linarith⟩
    rcases Int.emod_two_eq_zero_or_one i with ei | ei <;>
      rcases Int.emod_two_eq_zero_or_one j with ej | ej
    · exact same (ei.trans ej.symm)
    · refine absurd ?_ (out (j / 2 - i / 2))
      convert K.neg_mem h using 1
      rw [zigzag, zigzag, ei, ej]; module
    · refine absurd ?_ (out (i / 2 - j / 2))
      convert h using 1
      rw [zigzag, zigzag, ei, ej]; module
    · exact same (ei.trans ej.symm)

/-- The neighbours of an element along two steps. -/
theorem circulantGraph_pair_adj {a b x x' : A} (a0 : a ≠ 0) (b0 : b ≠ 0) :
    (circulantGraph {a, b}).Adj x x' ↔ x' = x + a ∨ x' = x - a ∨ x' = x + b ∨ x' = x - b := by
  rw [circulantGraph_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, (h | h) | (h | h)⟩
    · exact Or.inr (Or.inl (by rw [← h]; abel))
    · exact Or.inr (Or.inr (Or.inr (by rw [← h]; abel)))
    · exact Or.inl (by rw [← h]; abel)
    · exact Or.inr (Or.inr (Or.inl (by rw [← h]; abel)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨fun h => a0 (left_eq_add.1 h), Or.inr (Or.inl (add_sub_cancel_left _ _))⟩
    · exact ⟨fun h => a0 (by rwa [eq_comm, sub_eq_self] at h),
        Or.inl (Or.inl (sub_sub_cancel _ _))⟩
    · exact ⟨fun h => b0 (left_eq_add.1 h), Or.inr (Or.inr (add_sub_cancel_left _ _))⟩
    · exact ⟨fun h => b0 (by rwa [eq_comm, sub_eq_self] at h),
        Or.inl (Or.inr (sub_sub_cancel _ _))⟩

/-- **Two steps, one of them doubled modulo `K`, give two walks.** The classes of `a` and `b`
generate the quotient by `K`, which has 3 classes or more; `2 b` is in `K`, and `b` is not in the
subgroup of `K` and `a + b`. Neither `2 a` nor `2 b` is 0. The edges of `a` and `b` are the lifts of
the zigzag and of the zigzag moved by `b`. -/
theorem exists_walks_zigzag [Finite A] {a b : A}
    (gen : AddSubgroup.closure {(a : A ⧸ K), (b : A ⧸ K)} = ⊤) (h3 : 3 ≤ K.index)
    (hb : b + b ∈ K) (out : b ∉ K ⊔ AddSubgroup.zmultiples (a + b)) (a2 : a + a ≠ 0)
    (b2 : b + b ≠ 0) (h1 : a ≠ b) :
    ∃ n : ℕ, K.index = 2 * n ∧ Walk K K.index (zigzag a b) ((n : ℤ) • (a + b)) ∧
      Walk K K.index (zigzag' a b) ((n : ℤ) • (a + b)) ∧
      Disjoint (lift K (zigzag a b)) (lift K (zigzag' a b)) ∧
      lift K (zigzag a b) ⊔ lift K (zigzag' a b) = circulantGraph {a, b} := by
  have a0 : a ≠ 0 := fun h => a2 (by simp [h])
  have b0 : b ≠ 0 := fun h => b2 (by simp [h])
  have hn : ∀ j : ℤ, j • (a + b) ∈ K ↔ ((addOrderOf ((a + b : A) : A ⧸ K) : ℕ) : ℤ) ∣ j := by
    intro j
    rw [addOrderOf_dvd_iff_zsmul_eq_zero, ← QuotientAddGroup.eq_zero_iff]; rfl
  have out' : ∀ j : ℤ, j • (a + b) + b ∉ K := fun j h => out (by
    have := AddSubgroup.add_mem_sup h (AddSubgroup.zsmul_mem_zmultiples (a + b) (-j))
    convert this using 1
    module)
  have W₀ := walk_zigzag gen hn hb out'
  have n0 := addOrderOf_pos ((a + b : A) : A ⧸ K)
  have e : K.index = 2 * addOrderOf ((a + b : A) : A ⧸ K) := W₀.card_eq (by omega)
  refine ⟨_, e, ?_⟩
  rw [e]
  have hd : 3 ≤ 2 * addOrderOf ((a + b : A) : A ⧸ K) := e ▸ h3
  have W : Walk K (2 * addOrderOf ((a + b : A) : A ⧸ K)) (zigzag a b) _ := W₀
  have W' : Walk K (2 * addOrderOf ((a + b : A) : A ⧸ K)) (zigzag' a b) _ := W₀.add_right b
  -- the neighbours of a place, on an even and on an odd class
  have even : ∀ {i : ℤ} {k : A} (x' : A), i % 2 = 0 → k ∈ K →
      ((lift K (zigzag a b)).Adj (zigzag a b i + k) x' ↔
        x' = zigzag a b i + k + b ∨ x' = zigzag a b i + k - a) ∧
      ((lift K (zigzag' a b)).Adj (zigzag a b i + k) x' ↔
        x' = zigzag a b i + k + a ∨ x' = zigzag a b i + k - b) := by
    intro i k x' hi hk
    have e1 : zigzag a b (i + 1) = zigzag a b i + b := zigzag_succ_even hi
    have e2 : zigzag a b (i - 1) = zigzag a b i - a := by
      have := zigzag_succ_odd (a := a) (b := b) (i := i - 1) (by omega)
      rw [sub_add_cancel] at this
      rw [this, add_sub_cancel_right]
    have e3 : zigzag a b (i + 1 + 1) = zigzag a b (i + 1) + a := zigzag_succ_odd (by omega)
    constructor
    · rw [W.lift_adj hd hk, e1, e2, add_right_comm, sub_add_eq_add_sub]
    · have hk' : k - (b + b) ∈ K := K.sub_mem hk hb
      have ex : zigzag a b i + k = zigzag' a b (i + 1) + (k - (b + b)) := by
        rw [zigzag', e1]; abel
      have f1 : zigzag' a b (i + 1 + 1) + (k - (b + b)) = zigzag a b i + k + a := by
        rw [zigzag', e3, e1]; abel
      have f2 : zigzag' a b (i + 1 - 1) + (k - (b + b)) = zigzag a b i + k - b := by
        rw [add_sub_cancel_right, zigzag']; abel
      rw [ex, W'.lift_adj hd hk', f1, f2, ← ex]
  have odd : ∀ {i : ℤ} {k : A} (x' : A), i % 2 = 1 → k ∈ K →
      ((lift K (zigzag a b)).Adj (zigzag a b i + k) x' ↔
        x' = zigzag a b i + k + a ∨ x' = zigzag a b i + k - b) ∧
      ((lift K (zigzag' a b)).Adj (zigzag a b i + k) x' ↔
        x' = zigzag a b i + k + b ∨ x' = zigzag a b i + k - a) := by
    intro i k x' hi hk
    have e1 : zigzag a b (i + 1) = zigzag a b i + a := zigzag_succ_odd hi
    have e2 : zigzag a b (i - 1) = zigzag a b i - b := by
      have := zigzag_succ_even (a := a) (b := b) (i := i - 1) (by omega)
      rw [sub_add_cancel] at this
      rw [this, add_sub_cancel_right]
    have e3 : zigzag a b (i - 1 - 1) = zigzag a b (i - 1) - a := by
      have := zigzag_succ_odd (a := a) (b := b) (i := i - 1 - 1) (by omega)
      rw [sub_add_cancel] at this
      rw [this, add_sub_cancel_right]
    constructor
    · rw [W.lift_adj hd hk, e1, e2, add_right_comm, sub_add_eq_add_sub]
    · have ex : zigzag a b i + k = zigzag' a b (i - 1) + k := by
        rw [zigzag', e2]; abel
      have f1 : zigzag' a b (i - 1 + 1) + k = zigzag a b i + k + b := by
        rw [sub_add_cancel, zigzag']; abel
      have f2 : zigzag' a b (i - 1 - 1) + k = zigzag a b i + k - a := by
        rw [zigzag', e3, e2]; abel
      rw [ex, W'.lift_adj hd hk, f1, f2, ← ex]
  have ab : ∀ {x : A}, x + b = x + a → False := fun h => h1 (add_left_cancel h).symm
  have bb : ∀ {x : A}, x + b = x - b → False := fun h => by
    rw [sub_eq_add_neg] at h
    exact b2 (eq_neg_iff_add_eq_zero.1 (add_left_cancel h))
  have aa : ∀ {x : A}, x - a = x + a → False := fun h => by
    rw [sub_eq_add_neg] at h
    exact a2 (neg_eq_iff_add_eq_zero.1 (add_left_cancel h))
  have ba : ∀ {x : A}, x - a = x - b → False := fun h => h1 (sub_right_injective h)
  refine ⟨W, W', ?_, ?_⟩
  · rw [disjoint_left]
    intro x x' h h'
    obtain ⟨i, k, hk, rfl⟩ := W.exists_place x
    rcases Int.emod_two_eq_zero_or_one i with hi | hi
    · rw [(even x' hi hk).1] at h
      rw [(even x' hi hk).2] at h'
      rcases h with rfl | rfl <;> rcases h' with h' | h'
      exacts [ab h', bb h', aa h', ba h']
    · rw [(odd x' hi hk).1] at h
      rw [(odd x' hi hk).2] at h'
      rcases h with rfl | rfl <;> rcases h' with h' | h'
      exacts [ab h'.symm, aa h'.symm, bb h'.symm, ba h'.symm]
  · ext x x'
    obtain ⟨i, k, hk, rfl⟩ := W.exists_place x
    rw [sup_adj, circulantGraph_pair_adj a0 b0]
    rcases Int.emod_two_eq_zero_or_one i with hi | hi
    · rw [(even x' hi hk).1, (even x' hi hk).2]; tauto
    · rw [(odd x' hi hk).1, (odd x' hi hk).2]; tauto

end ClassWalks

namespace LiftedTours

open SimpleGraph PaperLib.SimpleGraph

variable {A : Type*} [AddCommGroup A] {s : A}

/-- **Two steps, one of them doubled modulo `s`, give two bundles.** Three steps `s`, `r`, `t` that
generate the group; the multiples of `s` have 3 classes or more, `2 t` is among them, and `t` is not
in the subgroup of `s` and `r + t`. Neither `2 r` nor `2 t` is 0. The edges of `r` and `t` are two
bundles of tours modulo `s`, with the same shift `c`: `n • (r + t) = c • s`, where `2 n` is the
number of classes. -/
theorem exists_tours_zigzag [Finite A] {r t : A} (gen : AddSubgroup.closure {s, r, t} = ⊤)
    (h3 : 3 ≤ (AddSubgroup.zmultiples s).index) (tt : t + t ∈ AddSubgroup.zmultiples s)
    (out : t ∉ AddSubgroup.closure {s, r + t}) (r2 : r + r ≠ 0) (t2 : t + t ≠ 0) (h1 : r ≠ t) :
    ∃ (n : ℕ) (c : ℤ), (AddSubgroup.zmultiples s).index = 2 * n ∧ (n : ℤ) • (r + t) = c • s ∧
      Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index (ClassWalks.zigzag r t) c ∧
      Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index (ClassWalks.zigzag' r t) c ∧
      Disjoint (graph s (ClassWalks.zigzag r t)) (graph s (ClassWalks.zigzag' r t)) ∧
      graph s (ClassWalks.zigzag r t) ⊔ graph s (ClassWalks.zigzag' r t) =
        circulantGraph {r, t} := by
  have gen' : AddSubgroup.closure {cls s r, cls s t} = ⊤ := by
    have h3 := congrArg (AddSubgroup.map (QuotientAddGroup.mk' (AddSubgroup.zmultiples s))) gen
    rw [AddMonoidHom.map_closure, AddSubgroup.map_top_of_surjective _
      (QuotientAddGroup.mk'_surjective _), Set.image_insert_eq, Set.image_pair] at h3
    have h4 : (QuotientAddGroup.mk' (AddSubgroup.zmultiples s)) s = 0 :=
      (QuotientAddGroup.eq_zero_iff s).2 (AddSubgroup.mem_zmultiples s)
    rw [h4, AddSubgroup.closure_insert_zero] at h3
    exact h3
  have order : ∀ y : ℤ, y • s = 0 ↔ ((addOrderOf s : ℕ) : ℤ) ∣ y := fun y =>
    addOrderOf_dvd_iff_zsmul_eq_zero.symm
  have out' : t ∉ AddSubgroup.zmultiples s ⊔ AddSubgroup.zmultiples (r + t) := by
    rwa [Set.insert_eq, AddSubgroup.closure_union, ← AddSubgroup.zmultiples_eq_closure,
      ← AddSubgroup.zmultiples_eq_closure] at out
  obtain ⟨n, e, W, W', D, hG⟩ := ClassWalks.exists_walks_zigzag gen' h3 tt out' r2 t2 h1
  obtain ⟨c, hc⟩ := W.mem
  have T : Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index (ClassWalks.zigzag r t) c :=
    tour_of_classes order (fun i => by rw [W.shift, ← hc]) W.surj fun i j h => W.inj h
  have T' : Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index (ClassWalks.zigzag' r t) c :=
    tour_of_classes order (fun i => by rw [W'.shift, ← hc]) W'.surj fun i j h => W'.inj h
  rw [T.lift_eq h3, T'.lift_eq h3] at D hG
  exact ⟨n, c, e, hc.symm, T, T', D, hG⟩

variable {r t y : A}

/-- **Two steps with the same multiples, a third step doubled modulo them.** Four steps `s`, `y`,
`r`, `t`: `y` has the same multiples as `s`, `2 t` is among them, and `t` is not in the subgroup of
`s` and `r + t`. -/
theorem isHamiltonDecomposableInto_of_zigzag_same_multiples [Finite A]
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (h3 : 3 ≤ (AddSubgroup.zmultiples s).index)
    (tt : t + t ∈ AddSubgroup.zmultiples s) (out : t ∉ AddSubgroup.closure {s, r + t})
    (r2 : r + r ≠ 0) (t2 : t + t ≠ 0) (h1 : r ≠ t) (hy : y ∈ AddSubgroup.zmultiples s)
    (same : addOrderOf s = addOrderOf y) (y3 : 3 ≤ addOrderOf y) (n1 : y ≠ s) (n2 : y ≠ -s) :
    IsHamiltonDecomposableInto (circulantGraph {s, y, r, t}) 4 := by
  obtain ⟨n, c, -, -, T, T', D, hG⟩ := exists_tours_zigzag gen h3 tt out r2 t2 h1
  obtain ⟨w, rfl, hw⟩ := exists_gcd (u := 1) hy (by rw [one_mul, same])
  rw [← circulantGraph_twins hG]
  exact isHamiltonDecomposableInto_of_twins T T' h3 (by rw [one_mul, same]) one_pos hw
    (by simp) y3 n1 n2 D

/-- **A step with half the multiples of another, a third step doubled modulo them.** Four steps
`s`, `y`, `r`, `t`: the multiples of `y`, of order 5 or more, are one half of those of `s`, which
have 9 classes or more; `2 t` is among them, and `t` is not in the subgroup of `s` and `r + t`. -/
theorem isHamiltonDecomposableInto_of_zigzag_half [Finite A]
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (h9 : 9 ≤ (AddSubgroup.zmultiples s).index)
    (tt : t + t ∈ AddSubgroup.zmultiples s) (out : t ∉ AddSubgroup.closure {s, r + t})
    (r2 : r + r ≠ 0) (t2 : t + t ≠ 0) (h1 : r ≠ t) (hy : y ∈ AddSubgroup.zmultiples s)
    (half : addOrderOf s = 2 * addOrderOf y) (y5 : 5 ≤ addOrderOf y) :
    IsHamiltonDecomposableInto (circulantGraph {s, y, r, t}) 4 := by
  obtain ⟨n, c, -, -, T, T', D, hG⟩ := exists_tours_zigzag gen (by omega) tt out r2 t2 h1
  obtain ⟨w, rfl, hw⟩ := exists_gcd hy half
  have n1 : w • s ≠ s := fun h => by rw [h] at half y5; omega
  have n2 : w • s ≠ -s := fun h => by rw [h, addOrderOf_neg] at half y5; omega
  by_cases e : c % 2 = 0
  · have := isHamiltonDecomposableInto_of_even_twins T T' rfl h9 hw y5 e e n1 n2 D
    rwa [sup_sup_sup_comm, sup_comm (circulantGraph {s}), ← sup_sup_sup_comm,
      circulantGraph_twins hG] at this
  · rw [← circulantGraph_twins hG]
    exact isHamiltonDecomposableInto_of_twins T T' (by omega) half two_pos hw
      (Nat.coprime_two_right.2 (Int.natAbs_odd.2 (Int.odd_iff.2 (by omega)))) (by omega) n1 n2 D

end LiftedTours

namespace EightSteps

open SimpleGraph PaperLib.SimpleGraph ColourSwitch

variable {A : Type*} [AddCommGroup A] {s y r t : A}

/-- The steps `s`, `r`, `t` generate the group, and the graph is that of the four steps, when `y`
is a multiple of `s` and `t` is not in the subgroup of `s` and `r + t`. -/
theorem four_steps_zigzag [DecidableEq A] {S : Finset A} (eight : S.card = 8)
    (neg : ∀ x ∈ S, -x ∈ S) (gen : AddSubgroup.closure (S : Set A) = ⊤) (hs : s ∈ S) (hy : y ∈ S)
    (hr : r ∈ S) (ht : t ∈ S) (hy' : y ∈ AddSubgroup.zmultiples s) (s2 : s + s ≠ 0)
    (y2 : y + y ≠ 0) (n1 : y ≠ s) (n2 : y ≠ -s) (out : t ∉ AddSubgroup.closure {s, r + t})
    (r2 : r + r ≠ 0) (t2 : t + t ≠ 0) (h1 : r ≠ t) (h2 : r + t ≠ 0) :
    AddSubgroup.closure {s, r, t} = ⊤ ∧
      circulantGraph (S : Set A) = circulantGraph {s, y, r, t} := by
  have sub : AddSubgroup.zmultiples s ≤ AddSubgroup.closure {s, r + t} :=
    AddSubgroup.zmultiples_le_of_mem (AddSubgroup.subset_closure (Set.mem_insert _ _))
  have tn : t ∉ AddSubgroup.zmultiples s := fun h => out (sub h)
  have rn : r ∉ AddSubgroup.zmultiples s := fun h => out (by
    have h' : r + t ∈ AddSubgroup.closure {s, r + t} := AddSubgroup.subset_closure (Or.inr rfl)
    have := sub_mem h' (sub h)
    rwa [add_sub_cancel_left] at this)
  have st : ∀ {x z : A}, x ∈ AddSubgroup.zmultiples s → z ∉ AddSubgroup.zmultiples s →
      x + x ≠ 0 → z + z ≠ 0 → Steps x z := fun {x z} hx hz x2 z2 =>
    ⟨x2, z2, fun e => hz (e ▸ hx), fun e => hz (by
      rw [eq_neg_of_add_eq_zero_right e]; exact neg_mem hx)⟩
  have hs' := AddSubgroup.mem_zmultiples s
  have S1 : Steps s y := ⟨s2, y2, n1.symm, fun e => n2 (eq_neg_of_add_eq_zero_right e)⟩
  have S2 : Steps r t := ⟨r2, t2, h1, h2⟩
  have e := EdgeColours.circulantGraph_eq eight neg hs hy hr ht S1 S2 (st hs' rn s2 r2)
    (st hs' tn s2 t2) (st hy' rn y2 r2) (st hy' tn y2 t2)
  have m := EdgeColours.mem_iff_of_eight eight neg hs hy hr ht S1 S2 (st hs' rn s2 r2)
    (st hs' tn s2 t2) (st hy' rn y2 r2) (st hy' tn y2 t2)
  refine ⟨top_unique (gen ▸ (AddSubgroup.closure_le _).2 ?_), e⟩
  have four : ∀ z : A, z = s ∨ z = y ∨ z = r ∨ z = t → z ∈ AddSubgroup.closure {s, r, t} := by
    have cs := AddSubgroup.subset_closure (k := {s, r, t}) (Set.mem_insert s _)
    rintro z (rfl | rfl | rfl | rfl)
    · exact cs
    · exact AddSubgroup.zmultiples_le_of_mem cs hy'
    · exact AddSubgroup.subset_closure (Or.inr (Or.inl rfl))
    · exact AddSubgroup.subset_closure (Or.inr (Or.inr rfl))
  intro x hx
  rcases (m x).1 hx with h | h
  · exact four x h
  · exact neg_mem_iff.1 (four (-x) h)

/-- **Eight neighbours, two steps with the same multiples, a third step doubled modulo them.** The
steps `s` and `y` have the same multiples, with 3 classes or more; `2 t` is among them and is not 0,
and `t` is not in the subgroup of `s` and `r + t`. The graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_zigzag_same_multiples [Finite A] [DecidableEq A]
    {S : Finset A} (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) (hs : s ∈ S) (hy : y ∈ S) (hr : r ∈ S) (ht : t ∈ S)
    (same : AddSubgroup.zmultiples y = AddSubgroup.zmultiples s) (y3 : 3 ≤ addOrderOf y)
    (n1 : y ≠ s) (n2 : y ≠ -s) (h3 : 3 ≤ (AddSubgroup.zmultiples s).index)
    (tt : t + t ∈ AddSubgroup.zmultiples s) (out : t ∉ AddSubgroup.closure {s, r + t})
    (r2 : r + r ≠ 0) (t2 : t + t ≠ 0) (h1 : r ≠ t) (h2 : r + t ≠ 0) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  have two : ∀ {x : A}, 3 ≤ addOrderOf x → x + x ≠ 0 := fun {x} h h' => by
    have := addOrderOf_le_of_nsmul_eq_zero (x := x) two_pos (by rw [two_nsmul, h'])
    omega
  have hy' : y ∈ AddSubgroup.zmultiples s := same ▸ AddSubgroup.mem_zmultiples y
  have e : addOrderOf s = addOrderOf y := by rw [← Nat.card_zmultiples, ← same, Nat.card_zmultiples]
  obtain ⟨g, h⟩ := four_steps_zigzag eight neg gen hs hy hr ht hy' (two (e ▸ y3)) (two y3) n1 n2
    out r2 t2 h1 h2
  rw [h]
  exact LiftedTours.isHamiltonDecomposableInto_of_zigzag_same_multiples g h3 tt out r2 t2 h1 hy' e
    y3 n1 n2

/-- **Eight neighbours, a step with half the multiples of another, a third step doubled modulo
them.** The multiples of `y`, of order 5 or more, are one half of those of `s`, which have 9 classes
or more; `2 t` is among them and is not 0, and `t` is not in the subgroup of `s` and `r + t`. The
graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_zigzag_half [Finite A] [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) (gen : AddSubgroup.closure (S : Set A) = ⊤)
    (hs : s ∈ S) (hy : y ∈ S) (hr : r ∈ S) (ht : t ∈ S)
    (hy' : y ∈ AddSubgroup.zmultiples s) (half : addOrderOf s = 2 * addOrderOf y)
    (y5 : 5 ≤ addOrderOf y) (h9 : 9 ≤ (AddSubgroup.zmultiples s).index)
    (tt : t + t ∈ AddSubgroup.zmultiples s) (out : t ∉ AddSubgroup.closure {s, r + t})
    (r2 : r + r ≠ 0) (t2 : t + t ≠ 0) (h1 : r ≠ t) (h2 : r + t ≠ 0) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  have two : ∀ {x : A}, 3 ≤ addOrderOf x → x + x ≠ 0 := fun {x} h h' => by
    have := addOrderOf_le_of_nsmul_eq_zero (x := x) two_pos (by rw [two_nsmul, h'])
    omega
  have n1 : y ≠ s := fun h => by rw [h] at half y5; omega
  have n2 : y ≠ -s := fun h => by rw [h, addOrderOf_neg] at half y5; omega
  obtain ⟨g, h⟩ := four_steps_zigzag eight neg gen hs hy hr ht hy' (two (by omega))
    (two (by omega)) n1 n2 out r2 t2 h1 h2
  rw [h]
  exact LiftedTours.isHamiltonDecomposableInto_of_zigzag_half g h9 tt out r2 t2 h1 hy' half y5

end EightSteps
