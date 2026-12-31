module

public import MusicConjectures.Paths.TowerBundles

/-!
# A bundle with squares at neighbouring heights

A bundle has a square in each column of a set `K`, which holds most of the columns. In
`TowerBundles.lean` nothing is said of the heights. Here they go up by one step from a column to the
next one, along the cycle of the classes, until there are as many squares as tours; after that they
go down and up in turn. So in a class between two columns of `K` the squares touch two places next
to one another. Then a stack of another bundle, over three classes, has to avoid three pairs of
neighbouring tours, and not six tours anywhere.

* `Numbered.iterate`: the number of a class is how far it is along the cycle.
* `rank`: how many places of `K` come before a place.
* **`exists_first_tower_near`**: the bundle with a square in most columns, with heights such that
  in given classes the squares touch one place or two neighbours.
-/

@[expose] public section

namespace LiftedTours

open Strands

section rank

variable {Q : Type*} [Fintype Q] {f : Equiv.Perm Q} {b : Q} {idx : Q → ℕ}

theorem Numbered.idx_iterate (num : Numbered f b idx) (q : Q) {i : ℕ}
    (h : idx q + i < Fintype.card Q) : idx (f^[i] q) = idx q + i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have := ih (by omega)
    rw [Function.iterate_succ_apply', num.succ _ (by omega)]; omega

/-- The number of a class is how far it is along the cycle. -/
theorem Numbered.iterate (num : Numbered f b idx) {q q' : Q} (h : idx q ≤ idx q') :
    f^[idx q' - idx q] q = q' :=
  num.inj (by have := num.lt q'; rw [num.idx_iterate q (by omega)]; omega)

/-- How many places of `K` come before a place. -/
def rank (idx : Q → ℕ) (K : Finset Q) (q : Q) : ℕ := (K.filter fun q' => idx q' < idx q).card

variable {K : Finset Q}

omit [Fintype Q] in
theorem rank_lt {q q' : Q} (hq : q ∈ K) (h : idx q < idx q') : rank idx K q < rank idx K q' :=
  Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun y hy => by
    rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.trans h⟩) |>.2
    ⟨q, Finset.mem_filter.2 ⟨hq, h⟩, by simp⟩)

omit [Fintype Q] in
theorem rank_lt_card {q : Q} (hq : q ∈ K) : rank idx K q < K.card :=
  Finset.card_lt_card (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.2
    ⟨q, hq, by simp⟩)

omit [Fintype Q] in
theorem idx_lt_of_rank {q q' : Q} (inj : Function.Injective idx) (hq' : q' ∈ K)
    (h : rank idx K q < rank idx K q') : idx q < idx q' := by
  rcases lt_trichotomy (idx q) (idx q') with l | l | l
  · exact l
  · rw [inj l] at h; omega
  · have := rank_lt (K := K) hq' l; omega

omit [Fintype Q] in
theorem rank_inj (inj : Function.Injective idx) : Set.InjOn (rank idx K) K := by
  intro q hq q' hq' e
  rcases lt_trichotomy (idx q) (idx q') with l | l | l
  · have := rank_lt (K := K) hq l; omega
  · exact inj l
  · have := rank_lt (K := K) hq' l; omega

omit [Fintype Q] in
theorem exists_rank [DecidableEq Q] (inj : Function.Injective idx) {i : ℕ} (hi : i < K.card) :
    ∃ q ∈ K, rank idx K q = i := by
  have : K.image (rank idx K) = Finset.range K.card :=
    Finset.eq_of_subset_of_card_le (fun i hi => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hi; exact Finset.mem_range.2 (rank_lt_card hq))
      (by rw [Finset.card_image_of_injOn (rank_inj inj), Finset.card_range])
  have h : i ∈ K.image (rank idx K) := by rw [this]; exact Finset.mem_range.2 hi
  simpa using h

theorem rank_succ [DecidableEq Q] (num : Numbered f b idx) {q : Q} (hq : q ≠ b)
    (h : f.symm q ∈ K) : rank idx K q = rank idx K (f.symm q) + 1 := by
  have e := num.pred hq
  have : (K.filter fun q' => idx q' < idx q) =
      insert (f.symm q) (K.filter fun q' => idx q' < idx (f.symm q)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert]
    refine ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩
    · by_cases hy : idx y = idx (f.symm q)
      · exact Or.inl (num.inj hy)
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (rfl | ⟨h1, h2⟩)
      exacts [⟨h, by omega⟩, ⟨h1, by omega⟩]
  rw [rank, this, Finset.card_insert_of_notMem (by simp), rank]

end rank

/-- The height of the square number `i`: up to `c`, then down and up in turn. -/
def zigzag (c i : ℕ) : ℕ := if i < c then i else c - (i - c) % 2

section first

variable {A : Type*} [AddCommGroup A] {s : A}

variable [Finite A] [DecidableEq A] [DecidableEq (A ⧸ AddSubgroup.zmultiples s)]
  [Fintype (A ⧸ AddSubgroup.zmultiples s)]
  {ν : Equiv.Perm A} {μ : Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)} {g : ℕ} [NeZero g]
  {L : A → ZMod g}

/-- **Squares at neighbouring heights.** One square in each column of `K`, which holds most of the
columns, and a stack above `a`, maybe empty, leave one tour. In each class of `R` the squares touch
at most two places, and these are neighbours. If there are as many columns as tours, there is no
stack. -/
theorem exists_first_tower_near (H : Bundle s ν g L) (hm : 3 ≤ addOrderOf s)
    (gm : g ≤ addOrderOf s) (hμ : ∀ a, cls s (ν a) = μ (cls s a)) (round : Round μ)
    (move : ∀ q, μ q ≠ q) {K R : Finset (A ⧸ AddSubgroup.zmultiples s)}
    (big : Fintype.card (A ⧸ AddSubgroup.zmultiples s) + R.card + 3 < 2 * K.card)
    (par : 2 ≤ g ∧ Odd (K.card + g) ∨ Odd g ∧ Odd K.card) (p : A ⧸ AddSubgroup.zmultiples s) :
    ∃ (x : A ⧸ AddSubgroup.zmultiples s → A) (a : A) (k : ℕ), cls s a = p ∧
      2 * k < addOrderOf s ∧ (g ≤ K.card → k = 0) ∧ (∀ q, cls s (x q) = q) ∧
      (∀ i < 2 * k, ∀ q ∈ K, L (x q) ≠ L a + i) ∧
      (∀ q ∈ R, ∃ y, ∀ a ∈ places ν K x, cls s a = q → a = y ∨ a = y + s) ∧
      ∀ h : ℕ → Bool, (∀ i, i + 1 < 2 * k → h i ≠ h (i + 1)) →
        Free s (K.image x ∪ tower s a (ν a) (twoByTwo 0 (fun _ => true) k) h) ∧
        One ν (sw s (K.image x ∪ tower s a (ν a) (twoByTwo 0 (fun _ => true) k) h)) := by
  have g0 := NeZero.pos g
  have s0 : s ≠ 0 := by rintro rfl; simp at hm
  have s2 : s + s ≠ 0 := fun h => by
    have := addOrderOf_dvd_of_nsmul_eq_zero (x := s) (n := 2) (by rw [two_nsmul, h])
    have := Nat.le_of_dvd (by omega) this
    omega
  -- where to begin: the class before is in `K` too
  obtain ⟨b, b1, b2, b3, b4⟩ : ∃ b ∈ K, μ.symm b ∈ K ∧ b ∉ R ∧
      b ∉ ({p, μ p, μ (μ p)} : Finset _) := by
    have h1 := Finset.card_union_add_card_inter K (K.image μ)
    have h2 := Finset.card_le_univ (K ∪ K.image μ)
    rw [Finset.card_image_of_injective _ μ.injective] at h1
    have h3 := Finset.card_union_le R {p, μ p, μ (μ p)}
    have h4 : ({p, μ p, μ (μ p)} : Finset (A ⧸ AddSubgroup.zmultiples s)).card ≤ 3 :=
      Finset.card_le_three
    obtain ⟨b, h5, h6⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := R ∪ {p, μ p, μ (μ p)}) (t := K ∩ K.image μ) (by omega)
    rw [Finset.mem_union, not_or] at h6
    obtain ⟨h7, h8⟩ := Finset.mem_inter.1 h5
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h8
    exact ⟨_, h7, by simpa using hq, h6.1, h6.2⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at b4
  obtain ⟨idx, num⟩ := round.exists_numbered b
  have rb : rank idx K b = 0 := by simp [rank, num.zero]
  have rl : ∀ q ∈ K, q ≠ μ.symm b → rank idx K q + 1 < K.card := fun q hq h => by
    have h1 := rank_lt_card (idx := idx) b2
    have h2 : idx (μ.symm b) + 1 = Fintype.card (A ⧸ AddSubgroup.zmultiples s) := by
      by_contra hh
      have := num.succ (μ.symm b) (by have := num.lt (μ.symm b); omega)
      rw [Equiv.apply_symm_apply, num.zero] at this; omega
    have h3 := rank_lt (idx := idx) hq (q' := μ.symm b) (by
      have := num.lt q
      have : idx q ≠ idx (μ.symm b) := fun e => h (num.inj e)
      omega)
    omega
  have rp : ∀ q ∈ K, q ≠ b → 0 < rank idx K q := fun q hq h => by
    have := rank_lt (idx := idx) b1 (q' := q) (by
      have : idx q ≠ idx b := fun e => h (num.inj e)
      rw [num.zero] at this ⊢; omega)
    omega
  -- the places
  have shift : ∀ (y : A) (n : ℕ), ν (y + n • s) = ν y + n • s := fun y n => by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, ← add_assoc, H.comm, ih, add_assoc]
  have shifts : ∀ (i n : ℕ) (y : A), ν^[i] (y + n • s) = ν^[i] y + n • s := fun i n y => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, shift]
  have it : ∀ (i : ℕ) (y : A), cls s (ν^[i] y) = μ^[i] (cls s y) := fun i y => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hμ, ih]
  have lit : ∀ (i : ℕ) (y : A), L (ν^[i] y) = L y := fun i y => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', H.next, ih]
  have cast : ∀ {i j : ℕ}, i < g → j < g → (i : ZMod g) = j → i = j := fun hi hj h => by
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective b
  have hz : cls s z = b := hz
  let x : ℕ → A ⧸ AddSubgroup.zmultiples s → A := fun c q =>
    ν^[idx q] z + zigzag c (rank idx K q) • s
  have x1 : ∀ c q, cls s (x c q) = q := fun c q => by
    simp only [x]
    rw [cls_height, it, hz]
    have := num.iterate (q := b) (q' := q) (by rw [num.zero]; omega)
    rwa [num.zero, Nat.sub_zero] at this
  have x2 : ∀ c q, L (x c q) = L z + zigzag c (rank idx K q) := fun c q => by
    simp only [x]; rw [H.add_nsmul, lit]
  have xi : ∀ c, Function.Injective (x c) := fun c q q' e => by rw [← x1 c q, e, x1]
  -- neighbours
  have near : ∀ c, 0 < c → ∀ q ∈ R, ∃ y,
      ∀ a ∈ places ν K (x c), cls s a = q → a = y ∨ a = y + s := by
    intro c c0 q hq
    have only : ∀ a ∈ places ν K (x c), cls s a = q →
        q ∈ K ∧ a = x c q ∨ μ.symm q ∈ K ∧ a = ν (x c (μ.symm q)) := by
      intro a ha e
      rcases Finset.mem_union.1 ha with h | h <;> obtain ⟨q', h1, rfl⟩ := Finset.mem_image.1 h
      · rw [x1] at e; exact Or.inl ⟨e ▸ h1, by rw [e]⟩
      · rw [hμ, x1] at e
        rw [← e, Equiv.symm_apply_apply]; exact Or.inr ⟨h1, rfl⟩
    by_cases h : μ.symm q ∈ K
    · have qb : q ≠ b := fun e => b3 (e ▸ hq)
      have e1 := rank_succ num qb h
      have e2 : x c q = ν^[idx q] z + zigzag c (rank idx K (μ.symm q) + 1) • s := by
        simp only [x]; rw [e1]
      have e3 : ν (x c (μ.symm q)) = ν^[idx q] z + zigzag c (rank idx K (μ.symm q)) • s := by
        simp only [x]
        rw [shift, ← Function.iterate_succ_apply' ν, Nat.succ_eq_add_one, num.pred qb]
      have e4 : zigzag c (rank idx K (μ.symm q) + 1) = zigzag c (rank idx K (μ.symm q)) + 1 ∨
          zigzag c (rank idx K (μ.symm q)) = zigzag c (rank idx K (μ.symm q) + 1) + 1 := by
        unfold zigzag; split_ifs <;> omega
      rcases e4 with e4 | e4
      · refine ⟨ν (x c (μ.symm q)), fun a ha e => ?_⟩
        rcases only a ha e with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · right; rw [e2, e3, e4, succ_nsmul, add_assoc]
        · exact Or.inl rfl
      · refine ⟨x c q, fun a ha e => ?_⟩
        rcases only a ha e with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact Or.inl rfl
        · right; rw [e2, e3, e4, succ_nsmul, add_assoc]
    · exact ⟨x c q, fun a ha e => (only a ha e).elim (fun h1 => Or.inl h1.2)
        fun h1 => absurd h1.1 h⟩
  -- the number of squares
  obtain ⟨c, c1, hc, ev⟩ : ∃ c, 1 ≤ c ∧ (c + 1 = g ∨ c = g ∧ Odd g) ∧ Even (K.card + c) := by
    rcases par with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨g - 1, by omega, Or.inl (by omega), ?_⟩
      rw [Nat.odd_iff] at h2; rw [Nat.even_iff]; omega
    · exact ⟨g, g0, Or.inr ⟨rfl, h1⟩, h2.add_odd h1⟩
  have low : ∀ {i}, i < c → zigzag c i = i := fun h => by simp [zigzag, h]
  rcases Nat.lt_or_ge K.card c with lt | le
  · -- a stack
    obtain ⟨k, hk⟩ : ∃ k, K.card + 2 * k = c := by
      rw [Nat.even_iff] at ev; exact ⟨(c - K.card) / 2, by omega⟩
    obtain ⟨a, ha, la⟩ := exists_lift H p (L z + (K.card : ZMod g))
    have lx : ∀ q ∈ K, L (x c q) = L z + (rank idx K q : ZMod g) := fun q hq => by
      have := rank_lt_card (idx := idx) hq
      rw [x2, low (by omega)]
    have new : ∀ i < 2 * k, ∀ q ∈ K, L (x c q) ≠ L a + i := fun i hi q hq h => by
      rw [lx q hq, la, add_assoc, ← Nat.cast_add] at h
      have := rank_lt_card (idx := idx) hq
      have := cast (by omega) (by omega) (add_left_cancel h)
      omega
    refine ⟨x c, a, k, ha, by omega, fun _ => by omega, x1 c, new, near c c1, fun h alt => ?_⟩
    refine H.one_of_tower s0 gm (free_image s0 (x1 c)) (fun y hy y' hy' h => ?_)
      (by rw [hμ]; exact (move _).symm) (fun i hi => ?_) (fun i hi => ?_)
      (fun i _ hi => alt i (mem_all.1 hi)) (fun i hi y hy => ?_) (fun i hi y hy hc => ?_) ?_
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hy'
      rw [lx q hq, lx q' hq'] at h
      have := rank_lt_card (idx := idx) hq
      have := rank_lt_card (idx := idx) hq'
      rw [rank_inj num.inj hq hq' (cast (by omega) (by omega) (add_left_cancel h))]
    · have := mem_all.1 hi; omega
    · have := mem_all.1 hi; omega
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
      exact new i (mem_all.1 hi) q hq
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
      have hi := mem_all.1 hi
      rw [x1, hμ, ha] at hc
      have n1 := rp q hq (by rintro rfl; tauto)
      have n2 := rl q hq (by rintro rfl; simp only [Equiv.symm_apply_eq] at hc; tauto)
      rw [lx q hq, la]
      constructor <;> intro h
      · have := cast (i := rank idx K q + 1) (j := K.card + i) (by omega) (by omega)
          (add_left_cancel (a := L z) (by push_cast; rw [← add_assoc, ← add_assoc]; exact h))
        omega
      · have h' : (rank idx K q : ZMod g) = ((K.card + i + 1 : ℕ) : ZMod g) :=
          add_left_cancel (a := L z) (by
            push_cast; rw [← add_assoc, ← add_assoc]; exact h)
        by_cases w : K.card + i + 1 = g
        · rw [w, ZMod.natCast_self, ← Nat.cast_zero] at h'
          have := cast (by omega) g0 h'
          omega
        · have := cast (by omega) (by omega) h'
          omega
    · have c1 : (K.image (x c)).card = K.card := Finset.card_image_of_injective _ (xi c)
      have c2 : (twoByTwo 0 (fun _ => true) k).card = 2 * k := by
        rw [show twoByTwo 0 (fun _ => true) k = Finset.range (2 * k) by
          ext i; rw [mem_all, Finset.mem_range], Finset.card_range]
      rw [c1, c2]
      rcases hc with hc | ⟨hc, odd⟩
      exacts [Or.inl (by omega), Or.inr ⟨by omega, odd⟩]
  · -- two squares at a time
    let S : ℕ → Finset (A ⧸ AddSubgroup.zmultiples s) := fun i => K.filter fun q => rank idx K q < i
    have cS : ∀ i ≤ K.card, (S i).card = i := fun i hi => by
      rw [← Finset.card_image_of_injOn ((rank_inj num.inj).mono (Finset.filter_subset _ _)),
        show (S i).image (rank idx K) = Finset.range i from ?_, Finset.card_range]
      ext j
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      refine ⟨fun ⟨q, h1, h2⟩ => h2 ▸ h1.2, fun hj => ?_⟩
      obtain ⟨q, h1, rfl⟩ := exists_rank (K := K) num.inj (by omega : j < K.card)
      exact ⟨q, ⟨h1, hj⟩, rfl⟩
    have ones : ∀ j, c + 2 * j ≤ K.card → One ν (sw s ((S (c + 2 * j)).image (x c))) := by
      intro j
      induction j with
      | zero =>
        intro _
        rw [mul_zero, add_zero]
        have free := free_image (E := S c) s0 (x1 c)
        have inj : Set.InjOn L ((S c).image (x c) : Finset A) := fun u hu v hv e => by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hu
          obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hv
          obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hq
          obtain ⟨q3, q4⟩ := Finset.mem_filter.1 hq'
          rw [x2, x2, low q2, low q4] at e
          rw [rank_inj num.inj q1 q3 (cast (by omega) (by omega) (add_left_cancel e))]
        have card : ((S c).image (x c)).card = c := by
          rw [Finset.card_image_of_injective _ (xi c), cS c le]
        rcases hc with hc | ⟨hc, odd⟩
        exacts [H.one_of_injOn s0 free inj (by omega), H.one_of_full s0 free inj (by omega) odd]
      | succ j ih =>
        intro hj
        obtain ⟨q, q1, q2⟩ := exists_rank (K := K) num.inj (by omega : c + 2 * j - 1 < K.card)
        obtain ⟨u, u1, u2⟩ := exists_rank (K := K) num.inj (by omega : c + 2 * j < K.card)
        obtain ⟨v, v1, v2⟩ := exists_rank (K := K) num.inj (by omega : c + 2 * j + 1 < K.card)
        have l1 := idx_lt_of_rank (K := K) num.inj u1 (q := q) (by omega)
        have l2 := idx_lt_of_rank (K := K) num.inj v1 (q := u) (by omega)
        have eu := num.iterate l1.le
        have ev := num.iterate (l1.trans l2).le
        have at' : ∀ w, idx q < idx w → ν^[idx w - idx q] (ν^[idx q] z) = ν^[idx w] z :=
          fun w h => by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]
        have z1 : zigzag c (rank idx K q) + 1 = c := by rw [q2]; unfold zigzag; split_ifs <;> omega
        have z2 : zigzag c (rank idx K u) = c := by rw [u2]; unfold zigzag; split_ifs <;> omega
        have z3 : zigzag c (rank idx K v) + 1 = c := by rw [v2]; unfold zigzag; split_ifs <;> omega
        have := One.add_two H.comm hμ move s0 s2 (K := S (c + 2 * j)) (x := x c) (fun q _ => x1 c q)
          (q := q) (Finset.mem_filter.2 ⟨q1, by omega⟩) (p := idx u - idx q) (n := idx v - idx q)
          (by omega) (by omega) (fun i i0 hi h => by
            obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
            have := num.lt v
            have h3 := num.idx_iterate q (i := i) (by omega)
            have := rank_lt (K := K) (idx := idx) q1 (q' := μ^[i] q) (by omega)
            omega)
          (by
            rw [eu]; simp only [x]
            rw [shifts, at' u l1, add_assoc, ← succ_nsmul, z1, z2])
          (by
            rw [ev]; simp only [x]
            rw [shifts, at' v (l1.trans l2), show zigzag c (rank idx K v) =
              zigzag c (rank idx K q) by omega])
          (ih (by omega))
        rw [eu, ev] at this
        rwa [show S (c + 2 * (j + 1)) = insert u (insert v (S (c + 2 * j))) from ?_]
        ext w
        simp only [S, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨w1, w2⟩
          rcases (by omega : rank idx K w = c + 2 * j ∨ rank idx K w = c + 2 * j + 1 ∨
            rank idx K w < c + 2 * j) with h | h | h
          · exact Or.inl (rank_inj num.inj w1 u1 (h.trans u2.symm))
          · exact Or.inr (Or.inl (rank_inj num.inj w1 v1 (h.trans v2.symm)))
          · exact Or.inr (Or.inr ⟨w1, h⟩)
        · rintro (rfl | rfl | ⟨w1, w2⟩)
          exacts [⟨u1, by omega⟩, ⟨v1, by omega⟩, ⟨w1, by omega⟩]
    obtain ⟨j, hj⟩ : ∃ j, c + 2 * j = K.card := by
      rw [Nat.even_iff] at ev; exact ⟨(K.card - c) / 2, by omega⟩
    have all := ones j hj.le
    rw [hj, show S K.card = K from Finset.filter_true_of_mem fun q hq => rank_lt_card hq] at all
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective p
    refine ⟨x c, a, 0, ha, by omega, fun _ => rfl, x1 c, by simp, near c c1, fun h _ => ?_⟩
    rw [show tower s a (ν a) (twoByTwo 0 (fun _ => true) 0) h = ∅ by simp [tower, twoByTwo],
      Finset.union_empty]
    exact ⟨free_image s0 (x1 c), all⟩

end first

end LiftedTours
