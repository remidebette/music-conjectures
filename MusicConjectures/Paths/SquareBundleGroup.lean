module

public import MusicConjectures.Paths.SquareBundle
public import MusicConjectures.Paths.FibreOdd

/-!
# Two steps equal to their own opposite: from the quotient to the group

`±s`, `±r`, `a`, `b` are six neighbours in a finite commutative group, with `2 a = 0` and `2 b = 0`,
and `K` is `0`, `a`, `b`, `a + b`. When the classes of `s` and `r` modulo `K` are neither their own
opposites nor equal or opposite, the quotient has four neighbours, and its edges split into two
Hamilton cycles (Bermond, Favaron and Maheo, `FourNeighbours.lean`). Each is lifted
(`exists_wheels`).

**`FibreSwitches.isHamiltonDecomposableInto_of_classes`**: then there are three Hamilton cycles.

Cut one edge of the second cycle. The rest of its lift is four paths, and the edges along `a` in the
fibre at one end and along `b` in the fibre at the other end make them one tour. All the other edges
are a strip along the first cycle, which `SquareBundle.exists_good` splits in two.

This is the step from Lemma 6 to Theorem 7, pp. 6-8, of the preprint of Q. Peng and P. Wu (December
2026, zenodo.25071137), not refereed, of which we know no confirmation; the formal proof is our own.
-/

@[expose] public section

namespace FibreSwitches

open SimpleGraph TurnBlocks SquareBundle

universe v

variable {A : Type v} [AddCommGroup A] {a b : A} {n : ℕ} {P : Equiv.Perm A} {f : ℕ → Fin 4 → A}
  {h : Fin 4}

/-- A tour, started one fibre later. -/
theorem Wheel.succ (W : Wheel a b n P f h) : Wheel a b n P (fun i => f (i + 1)) h := by
  have pos := W.pos
  refine ⟨pos, ?_, fun i k => by rw [← W.turn]; congr 1; omega, fun i k => W.step (i + 1) k,
    fun i k v => W.add (i + 1) k v⟩
  have : Finite A := Finite.of_surjective _ W.bij.2
  refine (Nat.bijective_iff_surjective_and_card _).2
    ⟨fun z => ?_, Nat.card_congr (Equiv.ofBijective _ W.bij)⟩
  obtain ⟨i, hi, k, rfl⟩ := W.exists_at z
  rcases Nat.eq_zero_or_pos i with rfl | h1
  · refine ⟨(⟨n - 1, by omega⟩, plus h k), ?_⟩
    change f (n - 1 + 1) (plus h k) = f 0 k
    rw [show n - 1 + 1 = 0 + n by omega, W.turn, plus_twice]
  · exact ⟨(⟨i - 1, by omega⟩, k), by change f (i - 1 + 1) k = f i k; congr 1; omega⟩

/-- A tour, started later. -/
theorem Wheel.shift (W : Wheel a b n P f h) (m : ℕ) : Wheel a b n P (fun i => f (i + m)) h := by
  induction m with
  | zero => exact W
  | succ m ih =>
    have := ih.succ
    simpa only [Nat.add_assoc, Nat.add_comm 1 m] using this

theorem Wheel.inj (W : Wheel a b n P f h) {i j : ℕ} (hi : i < n) (hj : j < n) {x y : Fin 4}
    (e : f i x = f j y) : i = j ∧ x = y := by
  have := W.bij.1 (a₁ := (⟨i, hi⟩, x)) (a₂ := (⟨j, hj⟩, y)) e
  simpa using this

/-- The colour of a strip, as one of three. -/
def third (c : Bool) : Fin 3 := bif c then 0 else 1

/-- The six colours at a place: two of each. -/
theorem six_colours : ∀ (x y z w : Bool) (c : Fin 3), Two x y z w →
    (if third x = c then 1 else 0) + (if third y = c then 1 else 0) +
      ((if third z = c then 1 else 0) + (if third w = c then 1 else 0)) +
      (if 2 = c then 2 else 0) = 2 := by
  decide

/-- **A strip and a cut tour.** The first tour `f` and the second tour `g` meet the same fibre, `f`
at its start and `g` at its end; the next fibre of `g` is the fibre `k` of `f`. -/
theorem isHamiltonDecomposableInto_of_strip [Finite A] {G : SimpleGraph A} {P' Q : Equiv.Perm A}
    {g : ℕ → Fin 4 → A} {h' u : Fin 4} {k : ℕ} {T : Strip} (ha : a + a = 0) (hb : b + b = 0)
    (ab : a ≠ b) (W : Wheel a b n P f h) (W' : Wheel a b n P' g h') (hk : k < n) (k0 : k ≠ 0)
    (meet : ∃ v, g (n - 1) v = f 0 0) (cut : P' (f 0 0) = f k u) (S : Good n k u h T)
    (turn : ∀ y, (Q y = y + a ∧ Q.symm y = y + b) ∨ (Q y = y + b ∧ Q.symm y = y + a))
    (hG : ∀ x y, G.Adj x y ↔ ∃ m, y = move ![P, P', Q] x m)
    (inj : ∀ x, Function.Injective (move ![P, P', Q] x)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  classical
  have pos := W.pos
  have at0 : ∀ i x, f i x = f i 0 + spot a b x := fun i x => by rw [← W.add, plus_right_zero]
  -- the cut edges
  have cut' : ∀ x, P' (f 0 x) = f k (plus u x) := fun x => by
    rw [at0 0 x, W'.comm, cut, ← W.add]
    congr 1
    exact (by decide : ∀ u x : Fin 4, plus x u = plus u x) u x
  have back0 : ∀ x, P'.symm (f k x) = f 0 (plus u x) := fun x => by
    rw [Equiv.symm_apply_eq, cut', plus_twice]
  -- the fibre and the label of a place
  let E := Equiv.ofBijective _ W.bij
  let i_ : A → ℕ := fun z => (E.symm z).1
  let x_ : A → Fin 4 := fun z => (E.symm z).2
  have co : ∀ {i} (_ : i < n) (x), i_ (f i x) = i ∧ x_ (f i x) = x := fun {i} hi x => by
    have : E.symm (f i x) = (⟨i, hi⟩, x) := E.symm_apply_eq.2 rfl
    simp [i_, x_, this]
  -- the colours along `a` and along `b`
  let ca : A → Fin 3 := fun z => if i_ z = k then 2 else third (T.p (i_ z) (x_ z))
  let cb : A → Fin 3 := fun z => if i_ z = 0 then 2 else third (T.q (i_ z) (x_ z))
  let R : Fin 3 → Equiv.Perm A := ![P, P', Q]
  let col : Fin 3 → A → Fin 3 := ![fun z => third (T.m (i_ z + 1) (x_ z)),
    fun z => if i_ z = 0 then third (T.q 0 (x_ z)) else 2,
    fun z => if Q z = z + a then ca z else cb z]
  have ca_at : ∀ {i} (_ : i < n) (x), ca (f i x) = if i = k then 2 else third (T.p i x) :=
    fun hi x => by simp only [ca, co hi]
  have cb_at : ∀ {i} (_ : i < n) (x), cb (f i x) = if i = 0 then 2 else third (T.q i x) :=
    fun hi x => by simp only [cb, co hi]
  have fa : ∀ i x, f i x + a = f i (plus 1 x) := fun i x => (W.add i x 1).symm
  have fb : ∀ i x, f i x + b = f i (plus 2 x) := fun i x => (W.add i x 2).symm
  have cas : ∀ z, ca (z + a) = ca z := fun z => by
    obtain ⟨i, hi, x, rfl⟩ := W.exists_at z
    rw [fa, ca_at hi, ca_at hi]
    split_ifs with h1
    exacts [rfl, by rw [S.left i hi h1]]
  have cbs : ∀ z, cb (z + b) = cb z := fun z => by
    obtain ⟨i, hi, x, rfl⟩ := W.exists_at z
    rw [fb, cb_at hi, cb_at hi]
    split_ifs with h1
    exacts [rfl, by rw [S.right i hi h1]]
  have c2 : ∀ z, col 2 z = if Q z = z + a then ca z else cb z := fun _ => rfl
  -- the two moves round the fibre
  have round_ : ∀ z, (move R z (2, true) = z + a ∧ hue R col z (2, true) = ca z ∧
      move R z (2, false) = z + b ∧ hue R col z (2, false) = cb z) ∨
      (move R z (2, true) = z + b ∧ hue R col z (2, true) = cb z ∧
      move R z (2, false) = z + a ∧ hue R col z (2, false) = ca z) := by
    intro z
    change (Q z = z + a ∧ col 2 z = _ ∧ Q.symm z = z + b ∧ col 2 (Q.symm z) = _) ∨
      (Q z = z + b ∧ col 2 z = _ ∧ Q.symm z = z + a ∧ col 2 (Q.symm z) = _)
    rcases turn z with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨h1, by rw [c2, ite_eq_left h1], h2, ?_⟩
      have h3 : Q (z + b) = z := by rw [← h2, Equiv.apply_symm_apply]
      rw [h2, c2, ite_eq_right, cbs]
      rw [h3, add_assoc]
      intro h
      have h4 : b + a = 0 := by simpa using h.symm
      exact ab ((eq_neg_of_add_eq_zero_right h4).trans (neg_eq_of_add_eq_zero_left hb))
    · refine Or.inr ⟨h1, ?_, h2, ?_⟩
      · rw [c2, ite_eq_right]
        rw [h1]
        exact fun h => ab (add_left_cancel h).symm
      · have h3 : Q (z + a) = z := by rw [← h2, Equiv.apply_symm_apply]
        rw [h2, c2, ite_eq_left, cas]
        rw [h3, add_assoc, ha, add_zero]
  have ne : ∀ x m, move R x m ≠ x := fun x m h => (G.ne_of_adj ((hG x _).2 ⟨m, rfl⟩)) h.symm
  -- the edges of each colour
  have e0 : ∀ z, (graph R col (col 0 z)).Adj z (P z) := fun z =>
    (graph_adj ne).2 ⟨(0, true), rfl, rfl⟩
  have e1 : ∀ z, (graph R col (col 1 z)).Adj z (P' z) := fun z =>
    (graph_adj ne).2 ⟨(1, true), rfl, rfl⟩
  have ea : ∀ z, (graph R col (ca z)).Adj z (z + a) := fun z => by
    rcases round_ z with ⟨h1, h2, -, -⟩ | ⟨-, -, h1, h2⟩
    exacts [(graph_adj ne).2 ⟨_, h1.symm, h2⟩, (graph_adj ne).2 ⟨_, h1.symm, h2⟩]
  have eb : ∀ z, (graph R col (cb z)).Adj z (z + b) := fun z => by
    rcases round_ z with ⟨-, -, h1, h2⟩ | ⟨h1, h2, -, -⟩
    exacts [(graph_adj ne).2 ⟨_, h1.symm, h2⟩, (graph_adj ne).2 ⟨_, h1.symm, h2⟩]
  have col0 : ∀ {i} (_ : i < n) (x), col 0 (f i x) = third (T.m (i + 1) x) := fun hi x => by
    change third (T.m (i_ _ + 1) (x_ _)) = _
    rw [(co hi x).1, (co hi x).2]
  have col1 : ∀ {i} (_ : i < n) (x), col 1 (f i x) = if i = 0 then third (T.q 0 x) else 2 :=
    fun hi x => by
      change (if i_ _ = 0 then third (T.q 0 (x_ _)) else 2) = _
      rw [(co hi x).1, (co hi x).2]
  -- a property that is constant along the edges of a colour
  have con : ∀ c : Fin 3, (∀ F : A → Bool, (∀ x y, (graph R col c).Adj x y → F y = F x) →
      ∀ z, F z = F (f 0 0)) → (graph R col c).Connected := by
    intro c h
    have key : ∀ x, (graph R col c).Reachable (f 0 0) x := fun x => by
      have := h (fun z => decide ((graph R col c).Reachable (f 0 0) z)) (fun z z' h => by
        simp only [decide_eq_decide]
        exact ⟨fun h1 => h1.trans h.symm.reachable, fun h1 => h1.trans h.reachable⟩) x
      simpa using this
    exact (connected_iff _).2 ⟨fun x y => (key x).symm.trans (key y), ⟨f 0 0⟩⟩
  have strip : ∀ (c : Bool) (F : A → Bool), (∀ x y, (graph R col (third c)).Adj x y → F y = F x) →
      ∀ z, F z = F (f 0 0) := by
    intro c F hF z
    obtain ⟨i, hi, x, rfl⟩ := W.exists_at z
    refine S.one c (fun i x => F (f i x)) ⟨fun x => ?_, fun j hj x hx => ?_,
      fun j hj hjk x hx => ?_, fun j hj hj0 x hx => ?_, fun x hx => ?_⟩ i hi x
    · have := W.turn 0 x
      rw [Nat.zero_add] at this
      exact congrArg F this
    · have := e0 (f j x)
      rw [col0 hj, hx, W.step] at this
      exact hF _ _ this
    · have := ea (f j x)
      rw [ca_at hj, ite_eq_right hjk, hx, fa] at this
      exact hF _ _ this
    · have := eb (f j x)
      rw [cb_at hj, ite_eq_right hj0, hx, fb] at this
      exact hF _ _ this
    · have := e1 (f 0 (plus u x))
      rw [col1 pos, ite_eq_left rfl, ← S.chord, hx, cut', plus_twice] at this
      exact hF _ _ this
  have : Nonempty A := ⟨0⟩
  refine isHamiltonDecomposableInto_of_colours (P := R) (col := col) hG inj (fun z c => ?_)
    fun c => con c fun F hF => ?_
  · -- two edges of each colour
    obtain ⟨i, hi, x, rfl⟩ := W.exists_at z
    rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [Fintype.sum_bool]
    have r0 : hue R col (f i x) (0, true) = third (T.m (i + 1) x) := col0 hi x
    have r0' : hue R col (f i x) (0, false) = third (T.m i x) := by
      change col 0 (P.symm (f i x)) = _
      rcases Nat.eq_zero_or_pos i with rfl | h1
      · have h3 : f 0 x = f (n - 1 + 1) (plus h x) := by
          rw [show n - 1 + 1 = 0 + n by omega, W.turn, plus_twice]
        rw [h3, W.back, col0 (by omega), show n - 1 + 1 = n by omega, S.turn, plus_twice]
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [W.back, col0 (by omega)]
    have r1 : hue R col (f i x) (1, true) = if i = 0 then third (T.q 0 x) else 2 := col1 hi x
    have r1' : hue R col (f i x) (1, false) = if i = k then third (T.p k x) else 2 := by
      change col 1 (P'.symm (f i x)) = _
      split_ifs with h1
      · rw [h1, back0, col1 pos, ite_eq_left rfl, S.chord]
      · obtain ⟨j, hj, y, h2⟩ := W.exists_at (P'.symm (f i x))
        rw [h2, col1 hj, ite_eq_right]
        rintro rfl
        rw [Equiv.symm_apply_eq, cut'] at h2
        exact h1 (W.inj hi hk h2).1
    have last : (if hue R col (f i x) (2, true) = c then 1 else 0) +
        (if hue R col (f i x) (2, false) = c then 1 else 0) =
        (if ca (f i x) = c then 1 else 0) + (if cb (f i x) = c then 1 else 0) := by
      rcases round_ (f i x) with ⟨-, h2, -, h4⟩ | ⟨-, h2, -, h4⟩ <;> rw [h2, h4]
      exact add_comm _ _
    rw [last, r0, r0', r1, r1', ca_at hi, cb_at hi]
    have t := six_colours _ _ _ _ c (S.two i hi x)
    by_cases h0 : i = 0
    · subst h0
      simp only [k0.symm, ite_true, ite_false]
      split_ifs at t ⊢ <;> omega
    · by_cases h1 : i = k
      · subst h1
        simp only [h0, ite_true, ite_false]
        split_ifs at t ⊢ <;> omega
      · simp only [h0, h1, ite_false]
        split_ifs at t ⊢ <;> omega
  · -- one piece
    by_cases h0 : c = 0
    · subst h0; exact strip true F hF
    by_cases h1 : c = 1
    · subst h1; exact strip false F hF
    obtain rfl : c = 2 := by omega
    obtain ⟨v, hv⟩ := meet
    -- the two ends of the cut tour
    have start : ∀ x, ∃ y, g (n - 1) x = f 0 y := fun x => by
      refine ⟨plus v x, ?_⟩
      rw [at0 0, ← hv, ← W'.add]
      congr 1
      exact (by decide : ∀ v x : Fin 4, x = plus (plus v x) v) v x
    have stop : ∀ x, ∃ y, g 0 x = f k y := fun x => by
      obtain ⟨y, hy⟩ := start (plus h' x)
      refine ⟨plus u y, ?_⟩
      rw [← cut', ← hy, W'.step, show n - 1 + 1 = 0 + n by omega, W'.turn, plus_twice]
    have go : ∀ x, ∀ i < n, F (g i x) = F (g 0 x) := by
      intro x i
      induction i with
      | zero => exact fun _ => rfl
      | succ i ih =>
        intro h2
        obtain ⟨j, hj, y, h3⟩ := W.exists_at (g i x)
        have h4 := e1 (g i x)
        rw [h3, col1 hj, ite_eq_right, ← h3, W'.step] at h4
        · rw [hF _ _ h4, ih (by omega)]
        · rintro rfl
          have h5 : g i x = g (n - 1) (plus v y) := by
            rw [h3, at0 0 y, ← hv, ← W'.add]
            congr 1
            exact (by decide : ∀ v y : Fin 4, plus y v = plus v y) v y
          have := (W'.inj (by omega) (by omega) h5).1
          omega
    have low : ∀ x, F (g 0 (plus 1 x)) = F (g 0 x) := fun x => by
      obtain ⟨y, hy⟩ := stop x
      have h4 := ea (f k y)
      rw [ca_at hk, ite_eq_left rfl, ← hy] at h4
      rw [W'.add]
      exact hF _ _ h4
    have high : ∀ x, F (g 0 (plus 2 x)) = F (g 0 x) := fun x => by
      obtain ⟨y, hy⟩ := start x
      have h4 := eb (f 0 y)
      rw [cb_at pos, ite_eq_left rfl, ← hy] at h4
      rw [← go _ (n - 1) (by omega), ← go x (n - 1) (by omega), W'.add]
      exact hF _ _ h4
    have all : ∀ x, F (g 0 x) = F (g 0 0) := by
      intro x
      fin_cases x
      exacts [rfl, low 0, high 0, (high 1).trans (low 0)]
    intro z
    obtain ⟨i, hi, x, rfl⟩ := W'.exists_at z
    rw [go x i hi, all x, ← hv, go v _ (by omega), all v]

/-- Four neighbours need five places. -/
theorem _root_.ColourSwitch.Steps.five_le_card {B : Type*} [AddCommGroup B] [Finite B] {s r : B}
    (st : ColourSwitch.Steps s r) : 5 ≤ Nat.card B := by
  have ⟨h1, h2, h3, h4⟩ := st
  have s0 : s ≠ 0 := fun h => h1 (by rw [h, add_zero])
  have r0 : r ≠ 0 := fun h => h2 (by rw [h, add_zero])
  have ss : s ≠ -s := fun h => h1 (eq_neg_iff_add_eq_zero.1 h)
  have rr : r ≠ -r := fun h => h2 (eq_neg_iff_add_eq_zero.1 h)
  have sr : s ≠ -r := fun h => h4 (eq_neg_iff_add_eq_zero.1 h)
  have rs : -s ≠ r := fun h => sr (by rw [← h, neg_neg])
  have nd : [0, s, -s, r, -r].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, neg_inj,
      not_false_eq_true, List.nodup_nil, and_true, zero_eq_neg]
    exact ⟨⟨s0.symm, s0, r0.symm, r0⟩, ⟨ss, h3, sr⟩, ⟨rs, h3⟩, rr⟩
  have := Nat.card_le_card_of_injective _ (List.nodup_iff_injective_get.1 nd)
  simpa using this

/-- **Two steps equal to their own opposite, four neighbours in the quotient**: three Hamilton
cycles. -/
theorem isHamiltonDecomposableInto_of_classes [Finite A] {s r : A} (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart ![s, r] a b) (gen : AddSubgroup.closure {s, r, a, b} = ⊤)
    (st : ColourSwitch.Steps (s : A ⧸ fibreGroup ha hb) (r : A ⧸ fibreGroup ha hb)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 := by
  let K := fibreGroup ha hb
  have hK : Fibre K a b := fibre_fibreGroup ha hb six.a0 six.b0 six.ne
  -- the number of classes
  obtain ⟨n, card⟩ : ∃ n, Nat.card A = 4 * n := by
    exact card_fibreGroup hK ▸ K.card_addSubgroup_dvd_card
  have hn : 5 ≤ n := by
    rw [← card_quotient hK card]
    exact st.five_le_card
  obtain ⟨-, P, P', Q, f, g, h, h', -, W, W', add, -, turn, hG, inj, -⟩ :=
    exists_wheels hK six gen st card (by omega)
  have mk0 : ∀ v, ((spot a b v : A) : A ⧸ K) = 0 := fun v =>
    (QuotientAddGroup.eq_zero_iff _).2 ((hK.mem _).2 ⟨v, rfl⟩)
  -- the moves of the two tours are the ordinary steps
  have out : ∀ z m, m.1 ≠ 2 → ∃ t ∈ ({s, -s, r, -r} : Set A), move ![P, P', Q] z m = z + t := by
    intro z m hm
    have other : ∀ d, move ![P, P', Q] z m ≠ move ![P, P', Q] z (2, d) := fun d e =>
      hm (congrArg Prod.fst (inj z e))
    have h1 : move ![P, P', Q] z (2, true) = Q z := rfl
    have h2 : move ![P, P', Q] z (2, false) = Q.symm z := rfl
    rcases (adj_iff ha hb six z _).1 ((hG z _).2 ⟨m, rfl⟩) with h3 | h3 | h3
    · exact h3
    · rcases turn z with ⟨h4, -⟩ | ⟨-, h4⟩
      exacts [absurd (h3.trans (h4.symm.trans h1.symm)) (other true),
        absurd (h3.trans (h4.symm.trans h2.symm)) (other false)]
    · rcases turn z with ⟨-, h4⟩ | ⟨h4, -⟩
      exacts [absurd (h3.trans (h4.symm.trans h2.symm)) (other false),
        absurd (h3.trans (h4.symm.trans h1.symm)) (other true)]
  -- a move of one tour and a move of the other one never lead to the same fibre
  have cross : ∀ (z : A) (d : Bool) (v : Fin 4),
      P' z ≠ move ![P, P', Q] z (0, d) + spot a b v := by
    intro z d v e
    obtain ⟨t, ht, h1⟩ := out z (0, d) (by simp)
    obtain ⟨t', ht', h2⟩ := out z (1, true) (by simp)
    have h3 : t = t' := class_inj st t ht t' ht' (by
      have h4 := congrArg (fun y : A => (y : A ⧸ K)) (h2.symm.trans (e.trans (congrArg (· + _) h1)))
      simp only [QuotientAddGroup.mk_add, mk0, add_zero] at h4
      exact (add_left_cancel h4).symm)
    have := inj z (h1.trans ((congrArg (z + ·) h3).trans h2.symm))
    simp at this
  -- the second tour, started where its last fibre is the first one of the first tour
  obtain ⟨j, hj, v, hv⟩ := W'.exists_at (f 0 0)
  have W₂ := W'.shift (j + 1)
  have meet : g (n - 1 + (j + 1)) (plus h' v) = f 0 0 := by
    rw [show n - 1 + (j + 1) = j + n by omega, W'.turn, plus_twice, hv]
  obtain ⟨k, hk, u, hu⟩ := W.exists_at (P' (f 0 0))
  have at0 : ∀ i x, f i x = f i 0 + spot a b x := fun i x => by rw [← W.add, plus_right_zero]
  have k0 : k ≠ 0 := by
    rintro rfl
    obtain ⟨t, ht, h1⟩ := out (f 0 0) (1, true) (by simp)
    have h2 : spot a b u = t := add_left_cancel ((at0 0 u).symm.trans (hu.symm.trans h1))
    have h3 : (t : A ⧸ K) = 0 := h2 ▸ mk0 u
    have h4 : (t : A ⧸ K) + t = 0 := by rw [h3, add_zero]
    rcases ht with rfl | rfl | rfl | rfl
    · exact st.left h4
    · exact st.left (by rw [QuotientAddGroup.mk_neg, neg_eq_zero] at h3; rw [h3, add_zero])
    · exact st.right h4
    · exact st.right (by rw [QuotientAddGroup.mk_neg, neg_eq_zero] at h3; rw [h3, add_zero])
  have k1 : k ≠ 1 := by
    rintro rfl
    refine cross (f 0 0) true u ?_
    rw [hu, at0]
    exact congrArg (· + _) (W.step 0 0).symm
  have k2 : k ≠ n - 1 := by
    rintro rfl
    refine cross (f 0 0) false (plus h u) ?_
    change _ = P.symm (f 0 0) + _
    have h3 : f 0 0 = f (n - 1 + 1) (plus h 0) := by
      rw [show n - 1 + 1 = 0 + n by omega, W.turn, plus_twice]
    rw [hu, h3, W.back, ← W.add]
    congr 1
    exact (by decide : ∀ h u : Fin 4, u = plus (plus h u) (plus h 0)) h u
  obtain ⟨T, S⟩ := exists_good u h (by omega : 2 ≤ k) (by omega : k + 2 ≤ n) hn
  exact isHamiltonDecomposableInto_of_strip ha hb six.ne W W₂ hk k0 ⟨_, meet⟩ hu S turn hG inj

end FibreSwitches
