module

public import MusicConjectures.Paths.BundleTree

/-!
# Filling a bundle two squares at a time

Squares are to be put in given columns of a bundle. If they are in fewer columns, and these make
one tour, the other columns can be filled two by two (`BundleChain.lean`), for any order `m ≥ 3` of
the step.

* `GrownAlong f S K`: from the places `S` one comes to `K` by adding, again and again, the next two
  places after one that is there, along the cycle `f`.
* **`Round.exists_grown`**: any set `K` is grown from a smaller one of given size, with the same
  parity. A few given places can be kept in it.
* **`Frame.good_of_grown`**: if the squares of the classes `E'` are good, and the columns of `E` are
  grown from those of `E'`, there are good squares for `E` that do not change those of `E'`.
-/

@[expose] public section

namespace LiftedTours

open Strands

section cycle

variable {X : Type*} [DecidableEq X] {f : Equiv.Perm X}

/-- `K` comes from `S` by adding the next two places after one that is there, again and again. -/
inductive GrownAlong (f : Equiv.Perm X) (S : Finset X) : Finset X → Prop
  | base : GrownAlong f S S
  | two {K : Finset X} {x : X} {p n : ℕ} (h : GrownAlong f S K) (hx : x ∈ K) (hp : 0 < p)
      (hn : p < n) (out : ∀ i, 0 < i → i ≤ n → f^[i] x ∉ K) :
      GrownAlong f S (insert (f^[p] x) (insert (f^[n] x) K))

theorem GrownAlong.sub {S K : Finset X} (h : GrownAlong f S K) : S ⊆ K := by
  induction h with
  | base => exact subset_rfl
  | two _ _ _ _ _ ih =>
    exact ih.trans ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))

/-- **Two places less.** The places of `M` stay. -/
theorem Round.exists_two [Finite X] (h : Round f) {K M : Finset X} (hM : M ⊆ K)
    (c3 : 3 ≤ K.card) (cM : 2 * M.card < K.card) :
    ∃ (K' : Finset X) (x : X) (p n : ℕ), M ⊆ K' ∧ K'.card + 2 = K.card ∧ x ∈ K' ∧ 0 < p ∧ p < n ∧
      (∀ i, 0 < i → i ≤ n → f^[i] x ∉ K') ∧ K = insert (f^[p] x) (insert (f^[n] x) K') := by
  classical
  -- the next place of `K`
  have ret : ∀ x, ∃ i, x ∈ K → 0 < i ∧ f^[i] x ∈ K ∧ ∀ j, 0 < j → j < i → f^[j] x ∉ K := by
    intro x
    by_cases hx : x ∈ K
    · have ex : ∃ i, 0 < i ∧ f^[i] x ∈ K := by
        obtain ⟨n, h0, hn⟩ := f.injective.mem_periodicPts x
        exact ⟨n, h0, by rw [hn.eq]; exact hx⟩
      exact ⟨Nat.find ex, fun _ => ⟨(Nat.find_spec ex).1, (Nat.find_spec ex).2,
        fun j j0 hj hh => Nat.find_min ex hj ⟨j0, hh⟩⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose r hr using ret
  let nx : X → X := fun x => f^[r x] x
  have nK : ∀ {x}, x ∈ K → nx x ∈ K := fun hx => (hr _ hx).2.1
  have inj' : ∀ {x y}, x ∈ K → y ∈ K → r x ≤ r y → nx x = nx y → x = y := by
    intro x y hx hy le e
    have e' : f^[r x] x = f^[r x] (f^[r y - r x] y) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' le]; exact e
    have e2 := f.injective.iterate _ e'
    rcases Nat.eq_zero_or_pos (r y - r x) with h0 | h0
    · rwa [h0] at e2
    · exact absurd (e2 ▸ hx) ((hr y hy).2.2 _ h0 (by have := (hr x hx).1; omega))
  have inj : ∀ {x y}, x ∈ K → y ∈ K → nx x = nx y → x = y := fun {x y} hx hy e => by
    rcases le_total (r x) (r y) with le | le
    exacts [inj' hx hy le e, (inj' hy hx le e.symm).symm]
  have all : ∀ C : Finset X, C ⊆ K → C.Nonempty → (∀ x ∈ C, nx x ∈ C) → K ⊆ C := by
    intro C sub ⟨a, ha⟩ cl
    have go : ∀ i : ℕ, ∀ x ∈ C, f^[i] x ∈ K → f^[i] x ∈ C := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro x hx hi
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · exact hx
        obtain ⟨r1, -, r3⟩ := hr x (sub hx)
        have le : r x ≤ i := by
          by_contra hh
          exact r3 i h0 (by omega) hi
        have e : f^[i] x = f^[i - r x] (nx x) := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel le]
        rw [e] at hi ⊢
        exact ih _ (by omega) _ (cl x hx) hi
    intro b hb
    obtain ⟨i, rfl⟩ := h a b
    exact go i a ha hb
  obtain ⟨x, hx, m1, m2⟩ : ∃ x ∈ K, nx x ∉ M ∧ nx (nx x) ∉ M := by
    by_contra hh
    push Not at hh
    have sub : K ⊆ (K.filter fun x => nx x ∈ M) ∪ K.filter fun x => nx (nx x) ∈ M := by
      intro x hx
      by_cases h1 : nx x ∈ M
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, hh x hx h1⟩)
    have k1 : (K.filter fun x => nx x ∈ M).card ≤ M.card :=
      Finset.card_le_card_of_injOn nx (fun x hx => (Finset.mem_filter.1 hx).2) fun x hx y hy e =>
        inj (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hy).1 e
    have k2 : (K.filter fun x => nx (nx x) ∈ M).card ≤ M.card :=
      Finset.card_le_card_of_injOn (fun x => nx (nx x)) (fun x hx => (Finset.mem_filter.1 hx).2)
        fun x hx y hy e => by
          have hx := (Finset.mem_filter.1 hx).1
          have hy := (Finset.mem_filter.1 hy).1
          exact inj hx hy (inj (nK hx) (nK hy) e)
    have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    omega
  have hy := nK hx
  have hw := nK hy
  have yx : nx x ≠ x := fun e => by
    have := Finset.card_le_card (all {x} (by simpa using hx) (by simp) (by simp [e]))
    rw [Finset.card_singleton] at this
    omega
  have wy : nx (nx x) ≠ nx x := fun e => yx (inj hy hx e)
  have wx : nx (nx x) ≠ x := fun e => by
    have := Finset.card_le_card (all {x, nx x} (by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      exacts [hx, Finset.mem_singleton.1 hz ▸ hy]) (by simp) (by simp [e]))
    have := Finset.card_le_two (a := x) (b := nx x)
    omega
  obtain ⟨p0, -, p2⟩ := hr x hx
  obtain ⟨q0, -, q2⟩ := hr _ hy
  have e2 : f^[r (nx x) + r x] x = nx (nx x) := Function.iterate_add_apply _ _ _ _
  have wK : nx (nx x) ∈ K.erase (nx x) := Finset.mem_erase.2 ⟨wy, hw⟩
  refine ⟨(K.erase (nx x)).erase (nx (nx x)), x, r x, r (nx x) + r x, fun z hz => ?_, ?_, ?_, p0,
    by omega, fun i i0 hi => ?_, ?_⟩
  · exact Finset.mem_erase.2 ⟨fun e => m2 (e ▸ hz), Finset.mem_erase.2 ⟨fun e => m1 (e ▸ hz),
      hM hz⟩⟩
  · have := Finset.card_erase_add_one wK
    have := Finset.card_erase_add_one hy
    omega
  · exact Finset.mem_erase.2 ⟨wx.symm, Finset.mem_erase.2 ⟨yx.symm, hx⟩⟩
  · simp only [Finset.mem_erase, not_and]
    intro n1 n2 hK
    rcases lt_trichotomy i (r x) with hh | hh | hh
    · exact p2 i i0 hh hK
    · exact n2 (by rw [hh])
    · have e : f^[i] x = f^[i - r x] (nx x) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hh.le]
      rcases Nat.lt_or_ge (i - r x) (r (nx x)) with h3 | h3
      · exact q2 _ (by omega) h3 (e ▸ hK)
      · exact n1 (by rw [← e2, show i = r (nx x) + r x by omega])
  · rw [e2, Finset.insert_erase wK]
    exact (Finset.insert_erase hy).symm

/-- **GrownAlong from a small set.** -/
theorem Round.exists_grown [Finite X] (h : Round f) {K M : Finset X} (hM : M ⊆ K) {t : ℕ}
    (t1 : 1 ≤ t) (ht : t ≤ K.card) (ev : Even (K.card + t)) (cM : 2 * M.card ≤ t + 1) :
    ∃ S, M ⊆ S ∧ S.card = t ∧ GrownAlong f S K := by
  obtain ⟨k, hk⟩ : ∃ k, K.card = t + 2 * k := by
    obtain ⟨j, hj⟩ := ev
    exact ⟨j - t, by omega⟩
  induction k generalizing K with
  | zero => exact ⟨K, hM, by omega, .base⟩
  | succ k ih =>
    obtain ⟨K', x, p, n, h1, h2, h3, h4, h5, h6, h7⟩ := h.exists_two hM (by omega) (by omega)
    obtain ⟨S, s1, s2, s3⟩ := ih h1 (by omega) ⟨t + k, by omega⟩ (by omega)
    exact ⟨S, s1, s2, by rw [h7]; exact s3.two h3 h4 h5 h6⟩

end cycle

variable {A : Type*} [AddCommGroup A] {s : A}

theorem cls_shift (a : A) (z : ℤ) : cls s (a + z • s) = cls s a := (cls_eq.2 ⟨z, rfl⟩).symm

theorem sep_image [DecidableEq A] {K : Finset (A ⧸ AddSubgroup.zmultiples s)}
    {z : A ⧸ AddSubgroup.zmultiples s → A} (hz : ∀ k ∈ K, cls s (z k) = k) :
    Sep s (K.image z) := by
  intro b hb b' hb' y e
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hb
  obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hb'
  have := congrArg (cls s) e
  rw [cls_shift, hz k hk, hz k' hk'] at this
  rw [this]

section two

variable [DecidableEq A] [DecidableEq (A ⧸ AddSubgroup.zmultiples s)]
  {ν : Equiv.Perm A} {μ : Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)}

/-- **Two more columns**, after a column `q` of `K`: their squares are next to the way of the one of
`q`, the first one a height above. -/
theorem One.add_two (comm : ∀ a, ν (a + s) = ν a + s) (hc : ∀ a, cls s (ν a) = μ (cls s a))
    (move : ∀ k, μ k ≠ k) (s0 : s ≠ 0) (s2 : s + s ≠ 0)
    {K : Finset (A ⧸ AddSubgroup.zmultiples s)} {x : A ⧸ AddSubgroup.zmultiples s → A}
    (hx : ∀ k ∈ K, cls s (x k) = k) {q : A ⧸ AddSubgroup.zmultiples s} (hq : q ∈ K) {p n : ℕ}
    (hp : 0 < p) (hn : p < n) (out : ∀ i, 0 < i → i ≤ n → μ^[i] q ∉ K)
    (at_p : x (μ^[p] q) = ν^[p] (x q) + s) (at_n : x (μ^[n] q) = ν^[n] (x q))
    (one : One ν (sw s (K.image x))) :
    One ν (sw s ((insert (μ^[p] q) (insert (μ^[n] q) K)).image x)) := by
  have it : ∀ i : ℕ, cls s (ν^[i] (x q)) = μ^[i] q := fun i => by
    induction i with
    | zero => exact hx q hq
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hc, ih]
  have lt : ∀ i j, i < j → j ≤ n → μ^[i] q ≠ μ^[j] q := fun i j hij hj e => by
    have e' : μ^[i] q = μ^[i] (μ^[j - i] q) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hij.le]; exact e
    have := μ.injective.iterate _ e'
    exact out (j - i) (by omega) (by omega) (this ▸ hq)
  have ne : ∀ i ≤ n, ∀ j ≤ n, i ≠ j → μ^[i] q ≠ μ^[j] q := fun i hi j hj ij =>
    (lt_or_gt_of_ne ij).elim (fun h => lt i j h hj) fun h => (lt j i h hi).symm
  have eB : insert (x q) ((K.erase q).image x) = K.image x := by
    rw [← Finset.image_insert, Finset.insert_erase hq]
  rw [← eB] at one
  have grow := one.grow comm s0 s2 (sep_image fun k hk => hx k (Finset.mem_of_mem_erase hk)) hp hn
    (fun i hi b hb y e => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨k1, k2⟩ := Finset.mem_erase.1 hk
      have := congrArg (cls s) e
      rw [cls_shift, hx k k2, it] at this
      rcases Nat.eq_zero_or_pos i with rfl | i0
      · exact k1 this
      · exact out i i0 hi (this ▸ k2))
    (fun y w e => move (cls s y) (by rw [← hc, e, cls_shift]))
    (fun i hi j hj ij w e => ne i hi j hj ij (by
      have := congrArg (cls s) e
      rwa [cls_shift, it, it] at this))
  rw [eB] at grow
  rwa [Finset.image_insert, Finset.image_insert, at_p, at_n]

/-- Heights for the columns that are added. -/
theorem GrownAlong.exists_heights (comm : ∀ a, ν (a + s) = ν a + s)
    (hc : ∀ a, cls s (ν a) = μ (cls s a)) (move : ∀ k, μ k ≠ k) (s0 : s ≠ 0) (s2 : s + s ≠ 0)
    {S K : Finset (A ⧸ AddSubgroup.zmultiples s)} (h : GrownAlong μ S K)
    {z : A ⧸ AddSubgroup.zmultiples s → A} (hz : ∀ k ∈ S, cls s (z k) = k)
    (one : One ν (sw s (S.image z))) :
    ∃ z', (∀ k ∈ K, cls s (z' k) = k) ∧ One ν (sw s (K.image z')) ∧ ∀ k ∈ S, z' k = z k := by
  induction h with
  | base => exact ⟨z, hz, one, fun _ _ => rfl⟩
  | @two K x p n h hx hp hn out ih =>
    obtain ⟨z₁, z1, z2, z3⟩ := ih
    have it : ∀ i : ℕ, cls s (ν^[i] (z₁ x)) = μ^[i] x := fun i => by
      induction i with
      | zero => exact z1 x hx
      | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hc, ih]
    have ne : μ^[n] x ≠ μ^[p] x := fun e => by
      have e' : μ^[p] x = μ^[p] (μ^[n - p] x) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hn.le]; exact e.symm
      have := μ.injective.iterate _ e'
      exact out (n - p) (by omega) (by omega) (this ▸ hx)
    let z' := Function.update (Function.update z₁ (μ^[n] x) (ν^[n] (z₁ x))) (μ^[p] x)
      (ν^[p] (z₁ x) + s)
    have old : ∀ k ∈ K, z' k = z₁ k := fun k hk => by
      have n1 : k ≠ μ^[p] x := fun e => out p hp hn.le (e ▸ hk)
      have n2 : k ≠ μ^[n] x := fun e => out n (by omega) le_rfl (e ▸ hk)
      simp only [z']
      rw [Function.update_of_ne n1, Function.update_of_ne n2]
    have at_p : z' (μ^[p] x) = ν^[p] (z₁ x) + s := by simp [z']
    have at_n : z' (μ^[n] x) = ν^[n] (z₁ x) := by
      simp only [z']
      rw [Function.update_of_ne ne, Function.update_self]
    refine ⟨z', fun k hk => ?_, One.add_two comm hc move s0 s2
      (fun k hk => by rw [old k hk, z1 k hk]) hx hp hn out (by rw [at_p, old x hx])
      (by rw [at_n, old x hx]) (by rwa [Finset.image_congr old]),
      fun k hk => (old k (h.sub hk)).trans (z3 k hk)⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · rw [at_p, ← it]
      exact (cls_eq.2 ⟨1, by rw [one_smul]⟩).symm
    rcases Finset.mem_insert.1 hk with rfl | hk
    · rw [at_n, it]
    · rw [old k hk, z1 k hk]

end two

variable {ν : Fin 3 → Equiv.Perm A} {μ : Fin 3 → Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)}
  {o : A ⧸ AddSubgroup.zmultiples s} {col : A ⧸ AddSubgroup.zmultiples s → Fin 3}
  {up : A ⧸ AddSubgroup.zmultiples s → Bool} {ρ : A ⧸ AddSubgroup.zmultiples s → ℕ}

/-- **More good squares in one bundle**, for a step of any order `m ≥ 3`. -/
theorem Frame.good_of_grown [DecidableEq A] [DecidableEq (A ⧸ AddSubgroup.zmultiples s)]
    (R : Frame s ν μ o col up ρ) {r : Fin 3} (move : ∀ k, μ r k ≠ k) (s0 : s ≠ 0)
    (s2 : s + s ≠ 0) {E E' : Finset (A ⧸ AddSubgroup.zmultiples s)} (sub : E' ⊆ E)
    (hE : ∀ q ∈ E, q ≠ o ∧ col q = r) {x : A ⧸ AddSubgroup.zmultiples s → A}
    (G : Good s ν col up r E' x)
    (gr : GrownAlong (μ r) (E'.image (base μ col up id)) (E.image (base μ col up id))) :
    ∃ x', Good s ν col up r E x' ∧ ∀ q ∈ E', x' q = x q := by
  classical
  have inj : Set.InjOn (base μ col up id) (E : Set (A ⧸ AddSubgroup.zmultiples s)) :=
    fun q hq q' hq' e => R.single (hE q hq).1 (hE q' hq').1
      ((hE q hq).2.trans (hE q' hq').2.symm) e
  have li := (inj.mono (Finset.coe_subset.2 sub)).leftInvOn_invFunOn
  let z : A ⧸ AddSubgroup.zmultiples s → A := fun k =>
    base ν col up x (Function.invFunOn (base μ col up id) E' k)
  have hz : ∀ q ∈ E', z (base μ col up id q) = base ν col up x q := fun q hq => by
    simp only [z]; rw [li hq]
  obtain ⟨z', z1, z2, z3⟩ := gr.exists_heights (R.comm r) (R.cls r) move s0 s2 (z := z)
    (fun k hk => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hk
      rw [hz q hq, R.cls_base (G.cls q hq)])
    (by
      rw [Finset.image_image, Finset.image_congr (f := z ∘ _) (g := base ν col up x)
        fun q hq => hz q hq]
      exact G.one)
  let x' : A ⧸ AddSubgroup.zmultiples s → A := fun q =>
    if up q then z' (base μ col up id q) else ν r (z' (base μ col up id q))
  have bx : ∀ q ∈ E, base ν col up x' q = z' (base μ col up id q) := fun q hq => by
    obtain ⟨-, rfl⟩ := hE q hq
    cases h : up q <;> simp [x', base, h]
  have im : E.image (base ν col up x') = (E.image (base μ col up id)).image z' := by
    rw [Finset.image_image]; exact Finset.image_congr fun q hq => bx q hq
  have one : One (ν r) (sw s (E.image (base ν col up x'))) := by rw [im]; exact z2
  have free : Free s (E.image (base ν col up x')) := by rw [im]; exact (sep_image z1).free s0
  have cb : ∀ q ∈ E, LiftedTours.cls s (z' (base μ col up id q)) = base μ col up id q :=
    fun q hq => z1 _ (Finset.mem_image_of_mem _ hq)
  have touch : ∀ q ∈ E, ∀ q' ∈ E, ν r (base ν col up x' q) ≠ base ν col up x' q' :=
    fun q hq q' hq' e => one.no_touch (R.comm r) free
      (fun y w e => move (LiftedTours.cls s y) (by rw [← R.cls, e, cls_shift]))
      (Finset.mem_image_of_mem _ hq) (e ▸ Finset.mem_image_of_mem _ hq')
  refine ⟨x', ⟨fun q hq => ?_, one, fun q hq q' hq' ne => ?_⟩, fun q hq => ?_⟩
  · have := cb q hq
    obtain ⟨-, rfl⟩ := hE q hq
    cases h : up q
    · simp only [x', h, Bool.false_eq_true, ite_false]
      rw [R.cls, this]; simp [base, h]
    · simp only [x', h, ite_true]
      rw [this]; simp [base, h]
  · have c := (hE q hq).2
    refine apart_of_base (c.trans (hE q' hq').2.symm) (fun e => ne (inj hq hq' ?_)) ?_ ?_
    · rw [bx q hq, bx q' hq'] at e
      rw [← cb q hq, e, cb q' hq']
    · rw [c]; exact touch q hq q' hq'
    · rw [c]; exact touch q' hq' q hq
  · have e := (z3 _ (Finset.mem_image_of_mem _ hq)).trans (hz q hq)
    obtain ⟨-, rfl⟩ := hE q (sub hq)
    change (if up q then z' (base μ col up id q) else ν _ (z' (base μ col up id q))) = x q
    rw [e]
    cases h : up q <;> simp [base, h]

end LiftedTours
