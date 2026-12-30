module

public import MusicConjectures.Paths.HostSwitches
public import MusicConjectures.Paths.StrandRound

/-!
# Two pairs of steps, none in the subgroup of the other pair

`a`, `b`, `c`, `d` are four steps that generate a finite commutative group. The steps `a` and `b`
generate a subgroup `H`, and `c` and `d` a subgroup `K`. Here `a` and `b` are not in `K`, and `c`
and `d` are not in `H`.

At the start `a` and `b` give two cycles in each class of `H`, and `c` and `d` two cycles in each
class of `K`, by switching two colours on a few squares (`ColourSwitch.lean`). The trades of
`StrandRound.lean` make one tour of each of the first two colours, and the two others then have the
same tours. The trades of `StrandLines.lean` join these.

These theorems are parts of the case of eight neighbours of a question of B. Alspach (Research
problem 59, *Discrete Math.* 50 (1984) p. 115, doi:10.1016/0012-365X(84)90041-4).

* `spread`: the same switched squares in each class.
* `bill`: a bound on the spoiled places of each colour in one class of a subgroup.
* `exists_start_can`: the start.
* **`isHamiltonDecomposableInto_of_crossed`**: if the classes are large enough for the numbers of
  tours, the graph of the four steps splits into four Hamilton cycles.
-/

@[expose] public section

namespace HostLayers

open SimpleGraph EdgeColours Strands ColourSwitch

variable {A : Type*} [AddCommGroup A] {a b c d : A} {H K : AddSubgroup A}

/-! ### The same squares in each class -/

/-- The set `R` moved to each class. -/
def spread (R : Set K) : Set A := {x | ∃ k ∈ R, x = (x : A ⧸ K).out + k}

theorem mk_out_add (q : A ⧸ K) (k : K) : ((q.out + k : A) : A ⧸ K) = q := by
  rw [QuotientAddGroup.mk_add_of_mem _ k.2, QuotientAddGroup.out_eq']

theorem mem_spread {R : Set K} {q : A ⧸ K} {k : K} : q.out + (k : A) ∈ spread R ↔ k ∈ R := by
  constructor
  · rintro ⟨k', h, e⟩
    rw [mk_out_add, add_right_inj] at e
    rwa [Subtype.ext e]
  · exact fun h => ⟨k, h, by rw [mk_out_add]⟩

theorem exists_out_add (x : A) (K : AddSubgroup A) : ∃ (q : A ⧸ K) (k : K), x = q.out + k := by
  obtain ⟨k, hk⟩ := QuotientAddGroup.mk_out_eq_add K x
  exact ⟨x, -k, by rw [hk]; simp⟩

theorem spread_valid {c d : K} {R : Set K} (h : Valid c d R) :
    Valid (c : A) (d : A) (spread R) := by
  intro x hx
  obtain ⟨q, k, rfl⟩ := exists_out_add x K
  have h' := h k (mem_spread.1 hx)
  rw [add_assoc, add_assoc, ← AddSubgroup.coe_add, ← AddSubgroup.coe_add, mem_spread, mem_spread]
  exact h'

/-- In a class of `M`, the copies of `R` have at most `R.ncard` points for each class of `K` that
it meets. -/
theorem few_spread [Finite A] (R : Set K) (u : A) (F : Finset A)
    (hF : ∀ y ∈ F, y - u ∈ spread R) : Few F fun M => R.ncard * K.relIndex M := by
  classical
  have := Fintype.ofFinite A
  intro M x
  refine (Finset.card_le_mul_card_image (f := fun y => ((y - u : A) : A ⧸ K)) _ R.ncard
    fun q _ => ?_).trans (Nat.mul_le_mul_left _ ?_)
  · rw [Set.ncard_eq_toFinset_card']
    refine Finset.card_le_card_of_surjOn (fun k : K => q.out + k + u) ?_
    intro y hy
    simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq] at hy
    obtain ⟨k, hk, e⟩ := hF y hy.1.1
    rw [hy.2] at e
    exact ⟨k, by simpa using hk, by simp only []; rw [← e]; abel⟩
  · rw [AddSubgroup.relIndex, AddSubgroup.index, Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_le_card_of_surjOn
      (fun q : M ⧸ K.addSubgroupOf M => ((x + (q.out : M) - u : A) : A ⧸ K)) ?_
    intro q hq
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter] at hq
    obtain ⟨y, ⟨-, hy⟩, rfl⟩ := hq
    refine ⟨((⟨y - x, hy⟩ : M) : M ⧸ K.addSubgroupOf M), by simp, ?_⟩
    simp only []
    rw [QuotientAddGroup.eq]
    have h : -(((⟨y - x, hy⟩ : M) : M ⧸ K.addSubgroupOf M).out) + (⟨y - x, hy⟩ : M) ∈
        K.addSubgroupOf M := by
      rw [← QuotientAddGroup.eq, QuotientAddGroup.out_eq']
    rw [AddSubgroup.mem_addSubgroupOf] at h
    convert h using 1
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
    abel

theorem Steps.of_coe {c d : K} (h : Steps (c : A) d) : Steps c d :=
  ⟨fun h' => h.left (congrArg Subtype.val h'), fun h' => h.right (congrArg Subtype.val h'),
    fun h' => h.ne (congrArg Subtype.val h'), fun h' => h.ne_neg (congrArg Subtype.val h')⟩

/-- **One tour in each class.** -/
theorem tours_spread {c d : K} (cd : Steps (c : A) d) {R : Set K}
    (conn : (switched c d R).Connected) :
    Tours (Equiv.addRight (c : A)) (strands (d : A) (spread R)) (told K ∅) := by
  constructor
  · rintro Z ⟨f, -⟩
    have f' : ∀ x, ∀ l ∈ K, Z (x - l) = Z x := fun x l hl => by
      rw [sub_eq_add_neg]; exact f x _ (K.neg_mem hl)
    constructor
    · rintro ⟨x, _ | _⟩
      · simpa [tie, ← sub_eq_add_neg] using f' x c c.2
      · simpa [tie] using f x c c.2
    · rintro ⟨x, β⟩
      rcases strands_cases (b := (d : A)) (S := spread R) x β with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
      · simp only [h]; exact f x d d.2
      · simp only [h]; exact f' x d d.2
      · simp only [h]
  · intro P hP
    have key : ∀ (q : A ⧸ K) (k k' : K) (β β' : Bool), P (q.out + k, β) = P (q.out + k', β') := by
      intro q
      let Q : K × Bool → Bool := fun e => P (q.out + (e.1 : A), e.2)
      have hQ : Inv (Equiv.addRight c) (strands d R) Q := by
        constructor
        · rintro ⟨k, _ | _⟩
          · have := hP.1 (q.out + (k : A), false)
            simp only [tie, Bool.false_eq_true, ite_false, Equiv.addRight_symm,
              Equiv.coe_addRight] at this
            simpa [Q, tie, add_assoc] using this
          · have := hP.1 (q.out + (k : A), true)
            simpa [Q, tie, add_assoc] using this
        · rintro ⟨k, β⟩
          have := hP.2 (q.out + (k : A), β)
          have e : q.out + (k : A) - d = q.out + ((k - d : K) : A) := by
            rw [AddSubgroup.coe_sub, add_sub_assoc]
          simp only [Q]
          rw [← this]
          have m1 : q.out + (k : A) ∈ spread R ↔ k ∈ R := mem_spread
          have m2 : q.out + (k : A) - d ∈ spread R ↔ k - d ∈ R := by rw [e]; exact mem_spread
          by_cases h1 : k ∈ R
          · simp [strands, m1, h1, add_assoc]
          · by_cases h2 : k - d ∈ R
            · simp only [strands, m1, h1, m2, h2, ite_true, ite_false]
              rw [e]
            · simp only [strands, m1, h1, m2, h2, ite_false]
      exact fun k k' β β' => strands_one (Steps.of_coe cd) conn Q hQ (k, β) (k', β')
    refine ⟨fun x => P (x, false), ⟨fun x l hl => ?_, by simp⟩, ?_⟩
    · obtain ⟨q, k, rfl⟩ := exists_out_add x K
      have := key q (k + ⟨l, hl⟩) k false false
      rwa [AddSubgroup.coe_add, ← add_assoc] at this
    · rintro ⟨x, β⟩
      obtain ⟨q, k, rfl⟩ := exists_out_add x K
      exact key q k k β false

/-- There are few functions on the classes. -/
theorem ncard_told [Finite A] : (told K ∅).ncard ≤ 2 ^ K.index := by
  classical
  have := Fintype.ofFinite (A ⧸ K)
  have h : (told K ∅).ncard ≤ (Set.univ : Set (A ⧸ K → Bool)).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun Z q => Z q.out) (fun _ _ => Set.mem_univ _) ?_
      (Set.toFinite _)
    rintro Z ⟨f, -⟩ Z' ⟨f', -⟩ h
    funext x
    obtain ⟨q, k, rfl⟩ := exists_out_add x K
    rw [f _ _ k.2, f' _ _ k.2]
    exact congrFun h q
  rwa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    ← Nat.card_eq_fintype_card, ← AddSubgroup.index] at h

/-! ### The start -/

/-- A bound on the spoiled places. In each class of `H` the colours 0 and 1 have `2 p` of them at
the start, in each class of `K` the colours 2 and 3 have `2 r`, and there are `e` more. -/
noncomputable def bill (H K : AddSubgroup A) (p r e : ℕ) (t : Fin 4) (M : AddSubgroup A) : ℕ :=
  (if t = 0 ∨ t = 1 then 2 * p * H.relIndex M else 2 * r * K.relIndex M) + e

theorem bill_low (top : H ⊔ K = ⊤) {p r e : ℕ} {i : Fin 4} (hi : i = 0 ∨ i = 1) :
    bill H K p r e i (H ⊓ K) = 2 * p + e ∧ bill H K p r e i H = 2 * p + e ∧
      bill H K p r e i K = 2 * p * H.index + e := by
  have h : H.relIndex K = H.index := by
    rw [← AddSubgroup.relIndex_sup_right, sup_comm, top, AddSubgroup.relIndex_top_right]
  simp [bill, hi, AddSubgroup.relIndex_eq_one.2 (inf_le_left : H ⊓ K ≤ H), h]

theorem bill_high (top : H ⊔ K = ⊤) {p r e : ℕ} {j : Fin 4} (hj : j = 2 ∨ j = 3) :
    bill H K p r e j (H ⊓ K) = 2 * r + e ∧ bill H K p r e j H = 2 * r * K.index + e ∧
      bill H K p r e j K = 2 * r + e := by
  have h : K.relIndex H = K.index := by
    rw [← AddSubgroup.relIndex_sup_right, top, AddSubgroup.relIndex_top_right]
  have h' : ¬ (j = 0 ∨ j = 1) := by rcases hj with rfl | rfl <;> decide
  simp [bill, h', AddSubgroup.relIndex_eq_one.2 (inf_le_right : H ⊓ K ≤ K), h]

theorem bill_mono {p r p' r' e : ℕ} (hp : p ≤ p') (hr : r ≤ r') (t : Fin 4) (M : AddSubgroup A) :
    bill H K p r 0 t M + e ≤ bill H K p' r' e t M := by
  unfold bill
  split_ifs <;> simp only [add_zero] <;> gcongr

variable [DecidableEq A]

/-- **The start.** -/
theorem exists_start_can [Finite A] {a b : H} {c d : K} (ab : Steps (a : A) b)
    (cd : Steps (c : A) d) (ac : Steps (a : A) c) (ad : Steps (a : A) d) (bc : Steps (b : A) c)
    (bd : Steps (b : A) d) {S : Set H} (hS : Valid a b S) (s1 : (switched a b S).Connected)
    (s2 : (switched b a S).Connected) {R : Set K} (hR : Valid c d R)
    (r1 : (switched c d R).Connected) (r2 : (switched d c R).Connected) :
    Can (circulantGraph {(a : A), (b : A), (c : A), (d : A)}) ![(a : A), b, c, d]
      (bill H K S.ncard R.ncard 0)
      fun t => if t = 0 ∨ t = 1 then told H ∅ else told K ∅ := by
  classical
  have := Fintype.ofFinite A
  have vS := spread_valid hS
  have vR := spread_valid hR
  obtain ⟨κ, k0, k1, k2, k3⟩ := exists_colour_of_pairs ac ad bc bd
    (disjoint_switched (S := spread S) ab) (sup_switched ab) (disjoint_switched (S := spread R) cd)
    (sup_switched cd)
  let σ : Fin 4 → A × Bool → A × Bool := ![strands (b : A) (spread S), strands (a : A) (spread S),
    strands (d : A) (spread R), strands (c : A) (spread R)]
  let X : Finset A := (spread S).toFinset
  let Y : Finset A := (spread R).toFinset
  let F : Fin 4 → Finset A := ![X ∪ X.image (· + (b : A)), X ∪ X.image (· + (a : A)),
    Y ∪ Y.image (· + (d : A)), Y ∪ Y.image (· + (c : A))]
  have wh : ∀ (T : Set A) (u v : A), v ∉ T → v - u ∉ T → Whole (strands u T) v :=
    fun T u v h h' β => by simp [strands, h, h']
  have W : Web (circulantGraph {(a : A), (b : A), (c : A), (d : A)}) ![(a : A), b, c, d] κ σ F := by
    refine ⟨fun i v => ?_, fun i => ?_, fun i e => ?_, fun i => ?_, fun i v hv => ?_⟩
    · fin_cases i
      · change ((part _ κ 0).neighborSet v).encard = 2
        rw [k0]; exact encard_neighborSet ab vS v
      · change ((part _ κ 1).neighborSet v).encard = 2
        rw [k1]; exact encard_neighborSet ab.symm vS.symm v
      · change ((part _ κ 2).neighborSet v).encard = 2
        rw [k2]; exact encard_neighborSet cd vR v
      · change ((part _ κ 3).neighborSet v).encard = 2
        rw [k3]; exact encard_neighborSet cd.symm vR.symm v
    · fin_cases i
      exacts [strands_joining ab vS, strands_joining ab.symm vS.symm, strands_joining cd vR,
        strands_joining cd.symm vR.symm]
    · fin_cases i
      · change (part _ κ 0).Adj _ _
        rw [k0]; exact strands_link ab e
      · change (part _ κ 1).Adj _ _
        rw [k1]; exact strands_link ab.symm e
      · change (part _ κ 2).Adj _ _
        rw [k2]; exact strands_link cd e
      · change (part _ κ 3).Adj _ _
        rw [k3]; exact strands_link cd.symm e
    · fin_cases i
      exacts [strands_shape ab, strands_shape ab.symm, strands_shape cd, strands_shape cd.symm]
    · fin_cases i
      all_goals
        simp only [F, X, Y, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
          Finset.mem_union, Set.mem_toFinset, Finset.mem_image, not_or, not_exists, not_and] at hv
        exact wh _ _ _ hv.1 fun h => hv.2 _ h (sub_add_cancel _ _)
  have two : ∀ {M : AddSubgroup A} (R : Set M) (u : A) (Y : Finset A), (∀ y ∈ Y, y ∈ spread R) →
      Few (Y ∪ Y.image (· + u)) fun L => 2 * R.ncard * M.relIndex L := fun R u Y hY =>
    ((few_spread R 0 Y fun y hy => by simpa using hY y hy).add
      (few_spread R u (Y.image (· + u)) fun y hy => by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
        simpa using hY z hz)).mono fun M => by ring_nf; rfl
  have hX : ∀ y ∈ X, y ∈ spread S := fun y hy => by simpa [X] using hy
  have hY : ∀ y ∈ Y, y ∈ spread R := fun y hy => by simpa [Y] using hy
  refine ⟨κ, σ, F, W, fun i => ?_, fun i => ?_⟩
  · fin_cases i
    exacts [two S _ X hX, two S _ X hX, two R _ Y hY, two R _ Y hY]
  fin_cases i
  exacts [tours_spread ab s1, tours_spread ab.symm s2, tours_spread cd r1, tours_spread cd.symm r2]

/-! ### The direction of a step -/

omit [DecidableEq A] in
/-- The same graph from the opposite step. -/
theorem switched_neg (st : Steps a b) (S : Set A) :
    switched (-a) b {x | x - a ∈ S} = switched a b S ∧
      switched b (-a) {x | x - a ∈ S} = switched b a S := by
  have st' : Steps (-a) b := st.symm.neg.symm
  constructor
  · ext x y
    rw [switched_adj st', switched_adj st]
    simp only [Set.mem_ofPred_eq, sub_neg_eq_add, ← sub_eq_add_neg, add_sub_cancel_right,
      show x - b - a = x - a - b by abel, show x + a - b - a = x - b by abel,
      show x - b + a - a = x - b by abel]
    tauto
  · ext x y
    rw [switched_adj st'.symm, switched_adj st.symm]
    simp only [Set.mem_ofPred_eq, sub_neg_eq_add, ← sub_eq_add_neg, add_sub_cancel_right,
      show x - b - a = x - a - b by abel, show x + a - b - a = x - b by abel]
    tauto

omit [DecidableEq A] in
/-- The direction of the first step may be chosen. -/
theorem flip_switches [Finite A] (st : Steps a b) {S : Set A} (h : Valid a b S)
    (h1 : (switched a b S).Connected) (h2 : (switched b a S).Connected) {a' : A}
    (ha : a' = a ∨ a' = -a) : ∃ S' : Set A, Valid a' b S' ∧ (switched a' b S').Connected ∧
      (switched b a' S').Connected ∧ S'.ncard ≤ S.ncard := by
  rcases ha with rfl | rfl
  · exact ⟨S, h, h1, h2, le_rfl⟩
  · obtain ⟨e1, e2⟩ := switched_neg st S
    refine ⟨{x | x - a ∈ S}, fun x hx => ?_, by rwa [e1], by rwa [e2], ?_⟩
    · obtain ⟨k1, k2⟩ := h _ hx
      simp only [Set.mem_ofPred_eq, ← sub_eq_add_neg]
      refine ⟨fun h' => ?_, by rwa [← sub_add_eq_add_sub]⟩
      have := (h _ h').1
      rw [sub_add_cancel] at this
      exact this hx
    · exact Set.ncard_le_ncard_of_injOn (· - a) (fun x hx => hx)
        (fun x _ y _ h => sub_left_injective h) (Set.toFinite _)

omit [DecidableEq A] in
/-- The two steps of one pair, with directions that suit the switched squares. -/
theorem exists_pair_switches [Finite A] (ab : Steps a b) (hH : H = AddSubgroup.closure {a, b}) :
    ∃ a' b' : H, ((a' : A) = a ∨ (a' : A) = -a) ∧ ((b' : A) = b ∨ (b' : A) = -b) ∧
      ∃ S : Set H, Valid a' b' S ∧ (switched a' b' S).Connected ∧ (switched b' a' S).Connected ∧
        S.ncard * H.index ≤
          max (AddSubgroup.zmultiples a).index (AddSubgroup.zmultiples b).index := by
  subst hH
  have aH : a ∈ AddSubgroup.closure {a, b} := AddSubgroup.subset_closure (by simp)
  have bH : b ∈ AddSubgroup.closure {a, b} := AddSubgroup.subset_closure (by simp)
  obtain ⟨a₁, b₁, ha, hb, S, h1, h2, h3, h4⟩ :=
    exists_few_switches (ab.restrict aH bH) (closure_pair_eq_top a b)
  refine ⟨a₁, b₁, by rcases ha with rfl | rfl <;> simp, by rcases hb with rfl | rfl <;> simp,
    S, h1, h2, h3, (Nat.mul_le_mul_right _ h4).trans ?_⟩
  have ia := AddSubgroup.relIndex_mul_index (AddSubgroup.zmultiples_le.2 aH)
  have ib := AddSubgroup.relIndex_mul_index (AddSubgroup.zmultiples_le.2 bH)
  rw [index_zmultiples, index_zmultiples, ← ia, ← ib, Nat.mul_max_mul_right]

omit [DecidableEq A] in
/-- The two steps generate the classes of the other subgroup. -/
theorem closure_mk (hH : H = AddSubgroup.closure {a, b}) (top : H ⊔ K = ⊤) {a' b' : A}
    (ha : a' = a ∨ a' = -a) (hb : b' = b ∨ b' = -b) :
    AddSubgroup.closure {(a' : A ⧸ K), (b' : A ⧸ K)} = ⊤ := by
  have h : AddSubgroup.map (QuotientAddGroup.mk' K) H = ⊤ := by
    have h' := congrArg (AddSubgroup.map (QuotientAddGroup.mk' K)) top
    rw [AddSubgroup.map_sup, AddSubgroup.map_top_of_surjective _
      (QuotientAddGroup.mk'_surjective K), (AddSubgroup.map_eq_bot_iff K).2
      (by rw [QuotientAddGroup.ker_mk']), sup_bot_eq] at h'
    exact h'
  rw [hH, ← closure_signs ha hb, AddMonoidHom.map_closure, Set.image_pair] at h
  exact h

omit [DecidableEq A] in
/-- The two steps of one pair, with directions that suit both the switched squares and the numbering
of the classes of the other subgroup. -/
theorem exists_pair_start [Finite A] (ab : Steps a b) (hH : H = AddSubgroup.closure {a, b})
    (top : H ⊔ K = ⊤) (aK : a ∉ K) (bK : b ∉ K) :
    ∃ a' b' : H, ((a' : A) = a ∨ (a' : A) = -a) ∧ ((b' : A) = b ∨ (b' : A) = -b) ∧
      (∃ S : Set H, Valid a' b' S ∧ (switched a' b' S).Connected ∧ (switched b' a' S).Connected ∧
        S.ncard * H.index ≤
          max (AddSubgroup.zmultiples a).index (AddSubgroup.zmultiples b).index) ∧
      AddSubgroup.closure {((a' : A) : A ⧸ K), ((b' : A) : A ⧸ K)} = ⊤ ∧
      ∃ num P P' w, Order ((a' : A) : A ⧸ K) ((b' : A) : A ⧸ K) num P P' w := by
  obtain ⟨a₁, b₁, ha, hb, S, h1, h2, h3, h4⟩ := exists_pair_switches ab hH
  have nz : ∀ {u v : A}, v ∉ K → (u = v ∨ u = -v) → (u : A ⧸ K) ≠ 0 := by
    rintro u v h (rfl | rfl) h'
    · exact h ((QuotientAddGroup.eq_zero_iff _).1 h')
    · exact h (neg_mem_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 h'))
  obtain ⟨x, hx, num, P, P', w, O⟩ :=
    exists_order (closure_mk hH top ha hb) (nz aK ha) (nz bK hb)
  obtain ⟨a₂, h5, h6⟩ : ∃ a₂ : H, (a₂ = a₁ ∨ a₂ = -a₁) ∧ ((a₂ : A) : A ⧸ K) = x := by
    rcases hx with rfl | rfl
    exacts [⟨a₁, Or.inl rfl, rfl⟩, ⟨-a₁, Or.inr rfl, rfl⟩]
  have st : Steps a₁ b₁ := Steps.of_coe (steps_signs ha hb ab)
  obtain ⟨S', k1, k2, k3, k4⟩ := flip_switches st h1 h2 h3 h5
  have h7 : (a₂ : A) = a₁ ∨ (a₂ : A) = -a₁ := by rcases h5 with rfl | rfl <;> simp
  have h8 : (a₂ : A) = a ∨ (a₂ : A) = -a := by
    rcases h7 with h | h <;> rcases ha with h' | h' <;> rw [h, h'] <;> simp
  exact ⟨a₂, b₁, h8, hb, ⟨S', k1, k2, k3, (Nat.mul_le_mul_right _ k4).trans h4⟩,
    closure_mk hH top h8 hb, num, P, P', w, h6 ▸ O⟩

omit [DecidableEq A] in
/-- Four steps, in the form that the trades use. -/
theorem apart_of_steps (ab : Steps a b) (cd : Steps c d) (ac : Steps a c) (ad : Steps a d)
    (bc : Steps b c) (bd : Steps b d) : Apart ![a, b, c, d] := by
  refine ⟨fun i => ?_, fun i j h => ?_, fun i j h => ?_⟩
  · fin_cases i
    exacts [ab.left, ab.right, cd.left, cd.right]
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl h
      | exact ab.ne | exact ab.ne.symm | exact ac.ne | exact ac.ne.symm | exact ad.ne
      | exact ad.ne.symm | exact bc.ne | exact bc.ne.symm | exact bd.ne | exact bd.ne.symm
      | exact cd.ne | exact cd.ne.symm
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl h
      | exact ab.ne_neg | exact ab.symm.ne_neg | exact ac.ne_neg | exact ac.symm.ne_neg
      | exact ad.ne_neg | exact ad.symm.ne_neg | exact bc.ne_neg | exact bc.symm.ne_neg
      | exact bd.ne_neg | exact bd.symm.ne_neg | exact cd.ne_neg | exact cd.symm.ne_neg

/-! ### The theorem -/

/-- **Two pairs of steps, none in the subgroup of the other pair.** -/
theorem isHamiltonDecomposableInto_of_crossed [Finite A] (ab : Steps a b) (cd : Steps c d)
    (ac : Steps a c) (ad : Steps a d) (bc : Steps b c) (bd : Steps b d)
    (hH : H = AddSubgroup.closure {a, b}) (hK : K = AddSubgroup.closure {c, d}) (top : H ⊔ K = ⊤)
    (aK : a ∉ K) (bK : b ∉ K) (cH : c ∉ H) (dH : d ∉ H) (le : H.index ≤ K.index)
    {p r : ℕ}
    (hp : max (AddSubgroup.zmultiples a).index (AddSubgroup.zmultiples b).index ≤ p * H.index)
    (hr : max (AddSubgroup.zmultiples c).index (AddSubgroup.zmultiples d).index ≤ r * K.index)
    (room : 4 * p + 4 * r + 16 * K.index < Nat.card (H ⊓ K : AddSubgroup A))
    (room' : ∀ u, u = a ∨ u = b → 3 * (addOrderOf (u : A ⧸ K) + 1) * (2 * p * H.index +
      4 * K.index) + 16 * r + 32 * K.index < Nat.card K) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c, d}) 4 := by
  obtain ⟨a', b', ha, hb, ⟨S, s0, s1, s2, s3⟩, gT, nT, PT, PT', w', OT⟩ :=
    exists_pair_start ab hH top aK bK
  obtain ⟨c', d', hc, hd, ⟨R, r0, r1, r2, r3⟩, -, nU, PU, PU', w, OU⟩ :=
    exists_pair_start cd hK (sup_comm H K ▸ top) cH dH
  rw [circulantGraph_signs ha hb hc hd]
  have ab' := steps_signs ha hb ab
  have cd' := steps_signs hc hd cd
  have ac' := steps_signs ha hc ac
  have ad' := steps_signs ha hd ad
  have bc' := steps_signs hb hc bc
  have bd' := steps_signs hb hd bd
  have cS : S.ncard ≤ p := Nat.le_of_mul_le_mul_right (s3.trans hp)
    (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite)
  have cR : R.ncard ≤ r := Nat.le_of_mul_le_mul_right (r3.trans hr)
    (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite)
  have W : Within (circulantGraph {(a' : A), (b' : A), (c' : A), (d' : A)})
      ![(a' : A), b', c', d'] (bill H K p r (4 * K.index))
      fun t => if t = 0 ∨ t = 1 then told H ∅ else told K ∅ := by
    refine ⟨_, K.index, K.index, exists_start_can ab' cd' ac' ad' bc' bd' s0 s1 s2 r0 r1 r2,
      by simpa using ncard_told, by simpa using ncard_told, fun t M => ?_⟩
    have := bill_mono (H := H) (K := K) (e := 4 * K.index) cS cR t M
    refine le_trans (le_of_eq ?_) this
    ring
  have hs := apart_of_steps ab' cd' ac' ad' bc' bd'
  have out : ∀ {u v : A}, v ∉ K → u = v ∨ u = -v → u ∉ K := by
    rintro u v h (rfl | rfl)
    exacts [h, fun h' => h (neg_mem_iff.1 h')]
  have ord : ∀ {u v : A}, u = v ∨ u = -v → addOrderOf (u : A ⧸ K) = addOrderOf (v : A ⧸ K) := by
    rintro u v (rfl | rfl)
    exacts [rfl, by rw [QuotientAddGroup.mk_neg, addOrderOf_neg]]
  have B : Ground ![(a' : A), b', c', d'] K (bill H K p r (4 * K.index)) := by
    refine ⟨hs, ?_, ?_, ?_⟩
    · rintro j (rfl | rfl)
      exacts [c'.2, d'.2]
    · rintro i (rfl | rfl)
      exacts [out aK ha, out bK hb]
    · intro i hi j j' hj hj'
      rw [(bill_low top hi).2.2, (bill_high top hj).2.2, (bill_high top hj').2.2]
      obtain ⟨u, hu, e⟩ : ∃ u, (u = a ∨ u = b) ∧
          addOrderOf ((![(a' : A), b', c', d'] i : A) : A ⧸ K) = addOrderOf (u : A ⧸ K) := by
        rcases hi with rfl | rfl
        exacts [⟨a, Or.inl rfl, ord ha⟩, ⟨b, Or.inr rfl, ord hb⟩]
      have := room' u hu
      rw [e]
      omega
  obtain ⟨R', S', e⟩ := exists_state hs top (fun i j hi hj => by
    rw [(bill_low top hi).1, (bill_high top hj).1]; omega) W B OU OT gT le
  obtain ⟨κ, f, o⟩ := S'.all B e fun L hL h0 h1 => by
    refine top_le_iff.1 (top ▸ sup_le ?_ hL)
    rw [hH, ← closure_signs ha hb, AddSubgroup.closure_le]
    rintro x (rfl | rfl)
    exacts [h0, h1]
  exact EdgeColours.isHamiltonDecomposableInto f o

end HostLayers
