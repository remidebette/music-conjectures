module

public import MusicConjectures.Paths.HostTurn
public import MusicConjectures.Paths.StrandTours

/-!
# Several colours, each along its own step

The edges of a graph on a finite commutative group are coloured, and each colour `i` follows its own
step `s i` almost everywhere: it is made of strands (`Strands.lean`), one for each edge from `x` to
`x + s i`.
Two colours `i` and `j` can trade the edges of the square `x`, `x + s i`, `x + s j`,
`x + s i + s j` where the strands are whole: each of them joins two of its own strands. So all that
happens to a colour is seen on its strands.

* `Web`: the colours, their strands, and for each colour `i` the finite set `F i` of *spoiled
  places*, outside which its strands are whole.
* `Few`: how many places of a set there are in one class of each subgroup.
* `Web.trade`: a trade between two colours.
* `Can`: a colouring exists with given tours (`Tours`) and few spoiled places.
* **`Can.join`**: a trade that joins two tours for each of the two colours.
* **`Can.pair`**: two trades with a colour that is one tour, and that stays one tour.
-/

@[expose] public section

namespace HostLayers

open SimpleGraph EdgeColours Strands

variable {A ι : Type*} [AddCommGroup A] {G : SimpleGraph A} {κ : Sym2 A → ι} {s : ι → A}
  {i j : ι} {σ : ι → A × Bool → A × Bool} {F : ι → Finset A} {x : A}
  {n : ι → AddSubgroup A → ℕ}
  {R : ι → Set (A → Bool)}

/-- No two of the steps are equal or opposite, and none is its own opposite. -/
structure Apart (s : ι → A) : Prop where
  two : ∀ i, s i + s i ≠ 0
  ne : ∀ i j, i ≠ j → s i ≠ s j
  neg : ∀ i j, i ≠ j → s i + s j ≠ 0

theorem Apart.zero (h : Apart s) (i : ι) : s i ≠ 0 := fun h' => h.two i (by rw [h', add_zero])

/-- Each colour is made of strands along its step, joined by `σ i`. Those of the colour `i`
are whole outside `F i`. -/
structure Web (G : SimpleGraph A) (s : ι → A) (κ : Sym2 A → ι) (σ : ι → A × Bool → A × Bool)
    (F : ι → Finset A) : Prop where
  fair : Fair G κ
  join : ∀ i, Joining (σ i)
  link : ∀ i e, (part G κ i).Adj (pt (s i) e) (pt (s i) (σ i e))
  shape : ∀ i y β, σ i (y, β) = (y, !β) ∨
    ∃ z, σ i (y, β) = (z, β) ∧ z ≠ y + s i ∧ y ≠ z + s i
  whole : ∀ i, ∀ v ∉ F i, Whole (σ i) v

/-- Only the strand from `v` has the edge from `v` to `v + s i`. -/
theorem Web.eq_of_edge (C : Web G s κ σ F) (hs : Apart s) {e : A × Bool} {v : A}
    (h : s(pt (s i) e, pt (s i) (σ i e)) = s(v, v + s i)) : e.1 = v := by
  have ha := hs.two i
  obtain ⟨y, β⟩ := e
  rcases C.shape i y β with h' | ⟨z, h', h1, h2⟩
  · rw [h', Sym2.eq_iff] at h
    cases β <;> simp only [pt, Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true,
      ite_false] at h ⊢
    · rcases h with ⟨h, -⟩ | ⟨h, h3⟩
      · exact h
      · exact absurd (by rw [h, add_assoc] at h3; simpa using h3) ha
    · rcases h with ⟨h, h3⟩ | ⟨-, h3⟩
      · exact absurd (by rw [h3, add_assoc] at h; simpa using h) ha
      · exact h3
  · rw [h', Sym2.eq_iff] at h
    exfalso
    cases β <;> simp only [pt, ite_true, Bool.false_eq_true, ite_false, add_left_inj] at h
    · rcases h with ⟨rfl, h⟩ | ⟨h, rfl⟩
      exacts [h1 h, h2 h]
    · rcases h with ⟨h, rfl⟩ | ⟨rfl, h⟩
      exacts [h1 h.symm, h2 h.symm]

/-- Whole strands make a square. -/
theorem Web.square (C : Web G s κ σ F) (hs : Apart s) (hij : i ≠ j) (w1 : Whole (σ i) x)
    (w2 : Whole (σ i) (x + s j)) (w3 : Whole (σ j) x) (w4 : Whole (σ j) (x + s i)) :
    Square G κ i j x (x + s i) (x + s j) (x + s i + s j) := by
  refine ⟨by simpa [pt, w1 false] using C.link i (x, false), ?_,
    by simpa [pt, w3 false] using C.link j (x, false),
    by simpa [pt, w4 false] using C.link j (x + s i, false), ?_, ?_⟩
  · rw [add_right_comm]
    simpa [pt, w2 false] using C.link i (x + s j, false)
  · exact fun h => hs.neg i j hij (by rw [add_assoc] at h; simpa using h.symm)
  · exact fun h => hs.ne i j hij (add_left_cancel h)

variable [DecidableEq A] [DecidableEq ι]

omit [DecidableEq ι] in
/-- One of the two colours of a trade. -/
theorem Web.half (C : Web G s κ σ F) (hs : Apart s) (hij : i ≠ j) (w1 : Whole (σ i) x)
    (w2 : Whole (σ i) (x + s j)) (w3 : Whole (σ j) x) (w4 : Whole (σ j) (x + s i)) :
    (∀ e, (part G (EdgeColours.trade κ i j x (x + s i) (x + s j) (x + s i + s j)) i).Adj
      (pt (s i) e) (pt (s i) (exch (σ i) x (x + s j) e))) ∧
    ∀ y β, exch (σ i) x (x + s j) (y, β) = (y, !β) ∨
      ∃ z, exch (σ i) x (x + s j) (y, β) = (z, β) ∧ z ≠ y + s i ∧ y ≠ z + s i := by
  have S := C.square hs hij w1 w2 w3 w4
  have hx : x ≠ x + s j := fun h => hs.zero j (by simpa using h.symm)
  have u1 := hs.ne i j hij
  have u2 := hs.neg i j hij
  constructor
  · rintro ⟨y, β⟩
    rw [S.part_trade hij]
    by_cases h1 : y = x
    · subst h1
      rw [exch_left]
      cases β
      · simp [pt]
      · exact Or.inr (Or.inr (by simp [pt, add_right_comm]))
    by_cases h2 : y = x + s j
    · subst h2
      rw [exch_right hx]
      cases β
      · simp [pt]
      · exact Or.inr (Or.inr (by simp [pt, add_right_comm]))
    rw [exch_of_ne (e := (y, β)) h1 h2]
    refine Or.inl ⟨C.link i _, fun h => h1 (C.eq_of_edge hs h),
      fun h => h2 (C.eq_of_edge (e := (y, β)) hs (i := i) ?_)⟩
    rw [h, add_right_comm]
  · intro y β
    by_cases h1 : y = x
    · subst h1
      exact Or.inr ⟨_, exch_left β, fun h => u1 (add_left_cancel h).symm,
        fun h => u2 (by rw [add_assoc] at h; rw [add_comm]; simpa using h.symm)⟩
    by_cases h2 : y = x + s j
    · subst h2
      exact Or.inr ⟨_, exch_right hx β,
        fun h => u2 (by rw [add_assoc] at h; rw [add_comm]; simpa using h.symm),
        fun h => u1 (add_left_cancel h).symm⟩
    rw [exch_of_ne (e := (y, β)) h1 h2]
    exact C.shape i y β

/-- How the strands are joined after a trade. -/
def swap (s : ι → A) (σ : ι → A × Bool → A × Bool) (i j : ι) (x : A) : ι → A × Bool → A × Bool :=
  fun t => if t = i then exch (σ i) x (x + s j) else if t = j then exch (σ j) x (x + s i) else σ t

/-- The spoiled places after a trade: two more for each of the two colours. -/
def spoil (s : ι → A) (F : ι → Finset A) (i j : ι) (x : A) : ι → Finset A :=
  fun t => if t = i then F i ∪ {x, x + s j} else if t = j then F j ∪ {x, x + s i} else F t

/-- **A trade between two colours.** -/
theorem Web.trade (C : Web G s κ σ F) (hs : Apart s) (hij : i ≠ j) (w1 : Whole (σ i) x)
    (w2 : Whole (σ i) (x + s j)) (w3 : Whole (σ j) x) (w4 : Whole (σ j) (x + s i)) :
    Web G s (EdgeColours.trade κ i j x (x + s i) (x + s j) (x + s i + s j)) (swap s σ i j x)
      (spoil s F i j x) := by
  have S := C.square hs hij w1 w2 w3 w4
  have h1 := C.half hs hij w1 w2 w3 w4
  have h2 := C.half hs hij.symm w3 w4 w1 w2
  have e : EdgeColours.trade κ j i x (x + s j) (x + s i) (x + s j + s i) =
      EdgeColours.trade κ i j x (x + s i) (x + s j) (x + s i + s j) := by
    rw [S.trade_symm, add_right_comm]
  rw [e] at h2
  have n1 : x ≠ x + s j := fun h => hs.zero j (by simpa using h.symm)
  have n2 : x ≠ x + s i := fun h => hs.zero i (by simpa using h.symm)
  refine ⟨C.fair.trade S hij, fun t => ?_, fun t => ?_, fun t => ?_, fun t v hv => ?_⟩
  all_goals
    unfold swap
    try unfold spoil at hv
    by_cases t1 : t = i
    · subst t1
      simp only [ite_true] at *
      first
      | exact (C.join t).exch n1 w1 w2
      | exact h1.1
      | exact h1.2
      | exact (C.whole t v (by grind)).exch (by grind) (by grind)
    by_cases t2 : t = j
    · subst t2
      simp only [t1, ite_false, ite_true]
      first
      | exact (C.join t).exch n2 w3 w4
      | exact h2.1
      | exact h2.2
      | exact (C.whole t v (by grind)).exch (by grind) (by grind)
    simp only [t1, t2, ite_false]
    first
    | exact C.join t
    | (rw [part_trade_other t1 t2 S]; exact C.link t)
    | exact C.shape t
    | exact C.whole t v (by grind)

/-! ### Counting the spoiled places -/

open Classical in
/-- Each class of a subgroup `M` has at most `n M` points of `F`. -/
def Few (F : Finset A) (n : AddSubgroup A → ℕ) : Prop :=
  ∀ (M : AddSubgroup A) (x : A), (F.filter fun y => y - x ∈ M).card ≤ n M

omit [DecidableEq A] in
theorem Few.mono {F : Finset A} {n n' : AddSubgroup A → ℕ} (h : Few F n) (hn : ∀ M, n M ≤ n' M) :
    Few F n' := fun M x => (h M x).trans (hn M)

theorem Few.union {F D : Finset A} {n : AddSubgroup A → ℕ} (h : Few F n) {c : ℕ} (hD : D.card ≤ c) :
    Few (F ∪ D) fun M => n M + c := by
  classical
  intro M x
  rw [Finset.filter_union]
  exact (Finset.card_union_le _ _).trans
    (add_le_add (h M x) ((Finset.card_filter_le _ _).trans hD))

theorem Few.add {F D : Finset A} {n m : AddSubgroup A → ℕ} (h : Few F n) (h' : Few D m) :
    Few (F ∪ D) fun M => n M + m M := by
  classical
  intro M x
  rw [Finset.filter_union]
  exact (Finset.card_union_le _ _).trans (add_le_add (h M x) (h' M x))

/-- A trade spoils at most two more places for each colour. -/
theorem Few.spoil (h : ∀ t, Few (F t) (n t)) (t : ι) :
    Few (HostLayers.spoil s F i j x t) fun M => n t M + 2 := by
  unfold HostLayers.spoil
  split_ifs with h1 h2
  · subst h1; exact (h t).union Finset.card_le_two
  · subst h2; exact (h t).union Finset.card_le_two
  · exact (h t).mono fun M => Nat.le_add_right _ _

/-- There are colours along the steps whose tours are given by `R`, with at most `n i M` spoiled
places for the colour `i` in each class of a subgroup `M`. -/
def Can (G : SimpleGraph A) (s : ι → A) (n : ι → AddSubgroup A → ℕ) (R : ι → Set (A → Bool)) :
    Prop :=
  ∃ κ σ F, Web G s κ σ F ∧ (∀ i, Few (F i) (n i)) ∧ ∀ i, Tours (Equiv.addRight (s i)) (σ i) (R i)

omit [DecidableEq A] [DecidableEq ι] in
theorem Can.one (h : Can G s n R) (c : ∀ i, ∀ Z ∈ R i, ∀ x y, Z x = Z y) :
    ∃ κ : Sym2 A → ι, Fair G κ ∧ ∀ i, EdgeColours.One G κ i := by
  obtain ⟨κ, σ, F, C, -, T⟩ := h
  refine ⟨κ, C.fair, fun i β hβ v w => ?_⟩
  refine (T i).one (c i) (fun e => β (pt (s i) e)) ⟨?_, fun e => (hβ _ _ (C.link i e)).symm⟩
    (v, false) (w, false)
  rintro ⟨y, _ | _⟩ <;> simp [tie, pt]

omit [DecidableEq A] [DecidableEq ι] in
theorem Can.mono (h : Can G s n R) {n' : ι → AddSubgroup A → ℕ} (hn : ∀ i M, n i M ≤ n' i M) :
    Can G s n' R := by
  obtain ⟨κ, σ, F, C, c, T⟩ := h
  exact ⟨κ, σ, F, C, fun i => (c i).mono (hn i), T⟩

/-- Two tours are joined, for the colours `i` and `j`. -/
def joined (s : ι → A) (R : ι → Set (A → Bool)) (i j : ι) (x : A) : ι → Set (A → Bool) :=
  fun t => if t = i then {Z ∈ R i | Z x = Z (x + s j)} else
    if t = j then {Z ∈ R j | Z x = Z (x + s i)} else R t

omit [DecidableEq A] [DecidableEq ι] in
/-- A place in a class of `L` whose neighbours are not spoiled: `P` lists each neighbour with the
colour that needs it. -/
theorem exists_place [Finite A] (L : AddSubgroup A) (few : ∀ t, Few (F t) (n t))
    (P : Finset (A × ι)) (x : A) (room : ∑ p ∈ P, n p.2 L < Nat.card L) :
    ∃ l ∈ L, ∀ p ∈ P, x + l + p.1 ∉ F p.2 := by
  classical
  have := Fintype.ofFinite A
  by_contra h
  push Not at h
  have : (Finset.univ.filter fun l => l ∈ L) ⊆
      P.biUnion fun p => ((F p.2).filter fun y => y - (x + p.1) ∈ L).image fun y =>
        y - (x + p.1) := by
    intro l hl
    have hl := (Finset.mem_filter.1 hl).2
    obtain ⟨p, hp, h'⟩ := h l hl
    have e : x + l + p.1 - (x + p.1) = l := by abel
    exact Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image.2
      ⟨_, Finset.mem_filter.2 ⟨h', by rwa [e]⟩, e⟩⟩
  have h1 := (Finset.card_le_card this).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun p _ => Finset.card_image_le.trans (few p.2 L (x + p.1))))
  have h2 : (Finset.univ.filter fun l => l ∈ L).card = Nat.card L := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  omega

omit [AddCommGroup A] in
/-- The places that some colours need, counted. -/
theorem sum_places_union_le (P : Finset (A × ι)) (E : Finset A) (j : ι) (m : ι → ℕ) :
    ∑ p ∈ P ∪ E ×ˢ {j}, m p.2 ≤ ∑ p ∈ P, m p.2 + E.card * m j := by
  have h : ∑ p ∈ E ×ˢ ({j} : Finset ι), m p.2 = E.card * m j := by
    rw [Finset.sum_product]; simp
  rw [← h, ← Finset.sum_union_inter]
  exact Nat.le_add_right _ _

omit [AddCommGroup A] in
theorem sum_places_le (D E E' : Finset A) (i j j' : ι) (m : ι → ℕ) :
    ∑ p ∈ (D ×ˢ {i} ∪ E ×ˢ {j}) ∪ E' ×ˢ {j'}, m p.2 ≤
      D.card * m i + E.card * m j + E'.card * m j' := by
  refine (sum_places_union_le _ _ _ _).trans (Nat.add_le_add_right ?_ _)
  refine (sum_places_union_le _ _ _ _).trans (Nat.add_le_add_right (le_of_eq ?_) _)
  rw [Finset.sum_product]; simp

/-- **One trade, two joins.** -/
theorem Can.join [Finite A] (h : Can G s n R) (hs : Apart s) (hij : i ≠ j) (L : AddSubgroup A)
    (hi : ∀ Z ∈ R i, ∀ x, ∀ l ∈ L, Z (x + l) = Z x) (hj : ∀ Z ∈ R j, ∀ x, ∀ l ∈ L, Z (x + l) = Z x)
    (room : 2 * n i L + 2 * n j L < Nat.card L) {x : A} (h1 : ∃ Z ∈ R i, Z x ≠ Z (x + s j))
    (h2 : ∃ Z ∈ R j, Z x ≠ Z (x + s i)) : 
    Can G s (fun t M => n t M + 2) (joined s R i j x) := by
  obtain ⟨κ, σ, F, C, c, T⟩ := h
  obtain ⟨l, hl, far⟩ := exists_place L c
    ((({0, s j} : Finset A) ×ˢ {i} ∪ ({0, s i} : Finset A) ×ˢ {j}) ∪ (∅ : Finset A) ×ˢ {j}) x
    (lt_of_le_of_lt ((sum_places_le _ _ _ i j j fun t => n t L).trans (by
      rw [Finset.card_empty, zero_mul, add_zero]
      exact add_le_add (Nat.mul_le_mul_right _ Finset.card_le_two)
        (Nat.mul_le_mul_right _ Finset.card_le_two))) room)
  have f0 : x + l ∉ F i := by simpa using far (0, i) (by simp)
  have f0' : x + l ∉ F j := by simpa using far (0, j) (by simp)
  have f1 : x + l + s i ∉ F j := far (s i, j) (by simp)
  have f2 : x + l + s j ∉ F i := far (s j, i) (by simp)
  obtain ⟨Z, hZ, z⟩ := h1
  obtain ⟨Z', hZ', z'⟩ := h2
  have mi : ∀ Z ∈ R i, ∀ u, Z (x + l + u) = Z (x + u) := fun Z hZ u => by
    rw [add_right_comm, hi Z hZ _ l hl]
  have mj : ∀ Z ∈ R j, ∀ u, Z (x + l + u) = Z (x + u) := fun Z hZ u => by
    rw [add_right_comm, hj Z hZ _ l hl]
  have w := C.whole
  refine ⟨_, _, _, C.trade hs hij (w i _ f0) (w i _ f2) (w j _ f0') (w j _ f1),
    Few.spoil c, fun t => ?_⟩
  unfold swap joined
  by_cases t1 : t = i
  · subst t1
    simp only [ite_true]
    have := (T t).merge (C.join t) (w t _ f0) (w t _ f2) hZ (by rwa [hi Z hZ _ l hl, mi Z hZ])
    convert this using 1
    ext Y
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun hY => by rw [hi Y hY _ l hl, mi Y hY]
  by_cases t2 : t = j
  · subst t2
    simp only [t1, ite_false, ite_true]
    have := (T t).merge (C.join t) (w t _ f0') (w t _ f1) hZ' (by rwa [hj Z' hZ' _ l hl, mj Z' hZ'])
    convert this using 1
    ext Y
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun hY => by rw [hj Y hY _ l hl, mj Y hY]
  simp only [t1, t2, ite_false]
  exact T t

/-! ### Two trades with a colour that is one tour -/

/-- The colour `j` joins its tours at `x` and `x + s i`. -/
def closed (s : ι → A) (R : ι → Set (A → Bool)) (i j : ι) (x : A) : ι → Set (A → Bool) :=
  fun t => if t = j then {Z ∈ R j | Z x = Z (x + s i)} else R t

omit [DecidableEq A] in
theorem closed_self : closed s R i j x j = {Z ∈ R j | Z x = Z (x + s i)} := by
  simp [closed]

omit [DecidableEq A] in
theorem closed_ne {t : ι} (h : t ≠ j) : closed s R i j x t = R t := by simp [closed, h]

omit [DecidableEq A] in
theorem closed_subset (t : ι) : closed s R i j x t ⊆ R t := by
  by_cases h : t = j
  · subst h; rw [closed_self]; exact fun Z hZ => hZ.1
  · rw [closed_ne h]

/-- One trade, with the strands of the colour `i` at `x` and `x + f`, where `f` is the step of the
colour `j` or its opposite. -/
theorem Web.step (C : Web G s κ σ F) (hs : Apart s) (hij : i ≠ j) {f : A}
    (hf : f = s j ∨ f = -s j) (w1 : Whole (σ i) x) (w2 : Whole (σ i) (x + f))
    (w3 : ∀ y, (f = s j ∧ y = x ∨ f = -s j ∧ y = x + f) → Whole (σ j) y ∧ Whole (σ j) (y + s i)) :
    ∃ κ' σ' F' y, Web G s κ' σ' F' ∧
      (∀ n : ι → AddSubgroup A → ℕ, (∀ t, Few (F t) (n t)) →
        ∀ t, Few (F' t) fun M => n t M + 2) ∧
      σ' i = exch (σ i) x (x + f) ∧
      (f = s j ∧ y = x ∨ f = -s j ∧ y = x + f) ∧ σ' j = exch (σ j) y (y + s i) ∧
      ∀ t, t ≠ i → t ≠ j → σ' t = σ t := by
  have key : ∀ y, (f = s j ∧ y = x ∨ f = -s j ∧ y = x + f) → Whole (σ i) y →
      Whole (σ i) (y + s j) → exch (σ i) y (y + s j) = exch (σ i) x (x + f) → _ :=
    fun y hy v1 v2 e =>
    (⟨_, _, _, y, C.trade hs hij v1 v2 (w3 y hy).1 (w3 y hy).2, fun _ h => Few.spoil h,
      by simp [swap, e], hy,
      by simp [swap, hij.symm], fun t h1 h2 => by simp [swap, h1, h2]⟩ :
      ∃ κ' σ' F' y, Web G s κ' σ' F' ∧
      (∀ n : ι → AddSubgroup A → ℕ, (∀ t, Few (F t) (n t)) →
        ∀ t, Few (F' t) fun M => n t M + 2) ∧
      σ' i = exch (σ i) x (x + f) ∧
      (f = s j ∧ y = x ∨ f = -s j ∧ y = x + f) ∧ σ' j = exch (σ j) y (y + s i) ∧
      ∀ t, t ≠ i → t ≠ j → σ' t = σ t)
  rcases hf with hf | hf
  · exact key x (Or.inl ⟨hf, rfl⟩) w1 (hf ▸ w2) (by rw [hf])
  · have e : x + f + s j = x := by rw [hf]; abel
    refine key (x + f) (Or.inr ⟨hf, rfl⟩) w2 (e.symm ▸ w1) ?_
    rw [e]
    exact exch_comm fun h => hs.zero j (by simpa [hf] using h)

omit [DecidableEq ι] in
/-- The tours of the colour `j` after the trade of `Web.step`. -/
theorem tours_step [Finite A] {M : AddSubgroup A} (mj : s j ∈ M)
    (inv : ∀ Z ∈ R j, ∀ x, ∀ l ∈ M, Z (x + l) = Z x) {f y : A}
    (hy : f = s j ∧ y = x ∨ f = -s j ∧ y = x + f) {τ : A × Bool → A × Bool} (hj : Joining τ)
    (T : Tours (Equiv.addRight (s j)) τ (R j)) (w1 : Whole τ y) (w2 : Whole τ (y + s i))
    (sep : ∃ Z ∈ R j, Z x ≠ Z (x + s i)) :
    Tours (Equiv.addRight (s j)) (exch τ y (y + s i)) {Z ∈ R j | Z x = Z (x + s i)} := by
  have e : ∀ Z ∈ R j, Z y = Z x ∧ Z (y + s i) = Z (x + s i) := by
    intro Z hZ
    rcases hy with ⟨-, rfl⟩ | ⟨hf, rfl⟩
    · exact ⟨rfl, rfl⟩
    · rw [add_right_comm, hf]
      exact ⟨inv Z hZ _ _ (M.neg_mem mj), inv Z hZ _ _ (M.neg_mem mj)⟩
  obtain ⟨Z, hZ, z⟩ := sep
  have := T.merge hj w1 w2 hZ (by rwa [(e Z hZ).1, (e Z hZ).2])
  convert this using 1
  ext Y
  simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun hY => by rw [(e Y hY).1, (e Y hY).2]

/-- **Two trades with the colour `i`**, when it is known to stay one tour. -/
theorem Web.pair [Finite A] (C : Web G s κ σ F) (hs : Apart s) (c : ∀ t, Few (F t) (n t))
    (T : ∀ t, Tours (Equiv.addRight (s t)) (σ t) (R t)) (hij : i ≠ j) {j' : ι} (hij' : i ≠ j')
    {M : AddSubgroup A} (mj : s j ∈ M) (mj' : s j' ∈ M)
    (inv : ∀ Z ∈ R j, ∀ x, ∀ l ∈ M, Z (x + l) = Z x)
    (inv' : ∀ Z ∈ R j', ∀ x, ∀ l ∈ M, Z (x + l) = Z x) (one : ∀ Z ∈ R i, ∀ x y, Z x = Z y)
    {p : ℕ} (p1 : 1 ≤ p) (hp : ∀ q, 1 ≤ q → q ≤ p → q • s i ∉ M)
    (hp' : j = j' → (p + 1) • s i ∉ M) {f h : A} (hf : f = s j ∨ f = -s j)
    (hh : h = s j' ∨ h = -s j') (hfh : f ≠ h)
    (far : ∀ u ∈ ({0, f, h} : Finset A), ∀ q ≤ p + 1, x + u + q • s i ∉ F i)
    (gj : ∀ y, (f = s j ∧ y = x ∨ f = -s j ∧ y = x + f) → y ∉ F j ∧ y + s i ∉ F j)
    (gj' : ∀ y, (h = s j' ∧ y = x + p • s i ∨ h = -s j' ∧ y = x + p • s i + h) →
      y ∉ F j' ∧ y + s i ∉ F j')
    (o : Strands.One (Equiv.addRight (s i))
      (exch (exch (σ i) x (x + f)) (x + p • s i) (x + h + p • s i)))
    (sep : ∃ Z ∈ R j, Z x ≠ Z (x + s i))
    (sep' : ∃ Z ∈ closed s R i j x j', Z (x + p • s i) ≠ Z (x + p • s i + s i)) :
    Can G s (fun t M => n t M + 4) (closed s (closed s R i j x) i j' (x + p • s i)) := by
  have mf : f ∈ M := by rcases hf with rfl | rfl; exacts [mj, M.neg_mem mj]
  have mh : h ∈ M := by rcases hh with rfl | rfl; exacts [mj', M.neg_mem mj']
  have w : ∀ u ∈ ({0, f, h} : Finset A), ∀ q ≤ p + 1, Whole (σ i) (x + u + q • s i) :=
    fun u hu q hq => C.whole i _ (far u hu q hq)
  have wx : Whole (σ i) x := by simpa using w 0 (by simp) 0 (by omega)
  have wf : Whole (σ i) (x + f) := by simpa using w f (by simp) 0 (by omega)
  have w3 : ∀ y, (f = s j ∧ y = x ∨ f = -s j ∧ y = x + f) →
      Whole (σ j) y ∧ Whole (σ j) (y + s i) := fun y hy =>
    ⟨C.whole j _ (gj y hy).1, C.whole j _ (gj y hy).2⟩
  obtain ⟨κ₁, σ₁, F₁, y, C₁, c₁, e1, hy, e2, e3⟩ := C.step hs hij hf wx wf w3
  have T1 := tours_step (i := i) mj inv hy (C.join j) (T j) (w3 y hy).1 (w3 y hy).2 sep
  have up : ∀ z, z + p • s i + s i = z + (p + 1) • s i := fun z => by
    rw [add_smul, one_smul, add_assoc]
  -- a point of the second trade is not one of the first
  have no : ∀ {u v : A}, u ∈ M → v ∈ M → ∀ q, 1 ≤ q → q ≤ p → x + u + q • s i ≠ x + v := by
    intro u v hu hv q h1 h2 h'
    refine hp q h1 h2 ?_
    have : q • s i = v - u := by
      rw [add_assoc, add_right_inj] at h'
      rw [← h']; abel
    exact this ▸ M.sub_mem hv hu
  have hyM : ∃ v ∈ M, y = x + v := by
    rcases hy with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [⟨0, M.zero_mem, by simp⟩, ⟨f, mf, rfl⟩]
  have v1 : Whole (σ₁ i) (x + p • s i) := by
    rw [e1]
    refine Whole.exch (by simpa using w 0 (by simp) p (by omega)) ?_ ?_
    · simpa using no M.zero_mem M.zero_mem p p1 le_rfl
    · simpa using no M.zero_mem mf p p1 le_rfl
  have v2 : Whole (σ₁ i) (x + p • s i + h) := by
    rw [e1, add_right_comm]
    refine Whole.exch (w h (by simp) p (by omega)) ?_ (no mh mf p p1 le_rfl)
    simpa using no mh M.zero_mem p p1 le_rfl
  have v3 : ∀ y', (h = s j' ∧ y' = x + p • s i ∨ h = -s j' ∧ y' = x + p • s i + h) →
      Whole (σ₁ j') y' ∧ Whole (σ₁ j') (y' + s i) := by
    intro y' hy'
    obtain ⟨u, hu, uM, rfl⟩ : ∃ u ∈ ({0, f, h} : Finset A), u ∈ M ∧ y' = x + u + p • s i := by
      rcases hy' with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [⟨0, by simp, M.zero_mem, by simp⟩, ⟨h, by simp, mh, by abel⟩]
    have g1 := C.whole j' _ (gj' _ hy').1
    have g2 := C.whole j' _ (gj' _ hy').2
    rw [up] at g2 ⊢
    by_cases jj : j' = j
    · subst jj
      rw [e2]
      obtain ⟨v, hv, rfl⟩ := hyM
      have a1 : x + u + p • s i ≠ x + v + s i := by
        intro h'
        rcases Nat.eq_or_lt_of_le p1 with p2 | p2
        · subst p2
          rw [one_smul, add_left_inj, add_right_inj] at h'
          rcases hy with ⟨hf, hy⟩ | ⟨hf, hy⟩ <;> rcases hy' with ⟨hh, hy'⟩ | ⟨hh, hy'⟩
          · exact hfh (hf.trans hh.symm)
          all_goals
            have := hs.zero j'
            clear gj gj' g1 g2
            simp_all
        · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
          refine no uM hv p' (by omega) (by omega) ?_
          rw [add_smul, one_smul, ← add_assoc] at h'
          exact add_right_cancel h'
      have a2 : x + u + (p + 1) • s i ≠ x + v := by
        intro h'
        refine hp' rfl ?_
        have : (p + 1) • s i = v - u := by
          rw [add_assoc, add_right_inj] at h'
          rw [← h']; abel
        exact this ▸ M.sub_mem hv uM
      refine ⟨g1.exch (no uM hv p p1 le_rfl) a1, g2.exch a2 fun h' => ?_⟩
      rw [← up] at h'
      exact no uM hv p p1 le_rfl (add_right_cancel h')
    · rw [e3 j' hij'.symm jj]
      exact ⟨g1, g2⟩
  obtain ⟨κ₂, σ₂, F₂, y', C₂, c₂, e1', hy', e2', e3'⟩ := C₁.step hs hij' hh v1 v2 v3
  have T2 : Tours (Equiv.addRight (s j')) (σ₁ j') (closed s R i j x j') := by
    unfold closed
    by_cases jj : j' = j
    · subst jj
      rw [e2]
      simpa using T1
    · rw [e3 j' hij'.symm jj]
      simpa [jj] using T j'
  have T3 := tours_step (i := i) (R := closed s R i j x) mj'
    (fun Z hZ => inv' Z (closed_subset _ hZ)) hy' (C₁.join j') T2 (v3 y' hy').1 (v3 y' hy').2 sep'
  refine ⟨κ₂, σ₂, F₂, C₂, c₂ _ (c₁ n c), fun t => ?_⟩
  by_cases t1 : t = i
  · subst t1
    have r : closed s (closed s R t j x) t j' (x + p • s t) t = R t := by
      simp [closed, hij, hij']
    rw [r, e1', e1, show x + p • s t + h = x + h + p • s t from add_right_comm _ _ _]
    refine ⟨fun Z hZ => ⟨fun _ => one Z hZ _ _, fun _ => one Z hZ _ _⟩, fun P hP => ?_⟩
    have c := o P hP
    obtain ⟨Z, hZ, h'⟩ := (T t).2 P ⟨hP.1, fun _ => c _ _⟩
    exact ⟨Z, hZ, h'⟩
  by_cases t2 : t = j'
  · subst t2
    rw [e2']
    simpa [closed] using T3
  rw [e3' t t1 t2]
  by_cases t3 : t = j
  · subst t3
    rw [e2]
    simpa [closed, t2] using T1
  rw [e3 t t1 t3]
  simpa [closed, t2, t3] using T t

omit [DecidableEq A] in
/-- A place for two trades with the colour `i`, along `a`. -/
theorem exists_free_place [Finite A] (M : AddSubgroup A) (few : ∀ t, Few (F t) (n t)) {j' : ι}
    {p : ℕ} (a f h : A) (room : 3 * (p + 2) * n i M + 4 * n j M + 4 * n j' M < Nat.card M) :
    ∃ l ∈ M, (∀ u, (u = 0 ∨ u = f ∨ u = h) → ∀ q ≤ p + 1, x + l + u + q • a ∉ F i) ∧
      ∀ q, (q = 0 ∨ q = 1 ∨ q = p ∨ q = p + 1) → x + l + q • a ∉ F j ∧ x + l + q • a ∉ F j' ∧
        (j = j' → x + l + f + q • a ∉ F j) := by
  classical
  let D : Finset A := (({0, f, h} : Finset A) ×ˢ Finset.range (p + 2)).image
    fun v => v.1 + v.2 • a
  let E : A → Finset A := fun u => ({0, 1, p, p + 1} : Finset ℕ).image fun q => u + q • a
  have cD : D.card ≤ 3 * (p + 2) := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range]
    exact Nat.mul_le_mul_right _ Finset.card_le_three
  have cE : ∀ u, (E u).card ≤ 4 := fun u => Finset.card_image_le.trans Finset.card_le_four
  have inE : ∀ u q, (q = 0 ∨ q = 1 ∨ q = p ∨ q = p + 1) → u + q • a ∈ E u := fun u q hq =>
    Finset.mem_image.2 ⟨q, by simpa using hq, rfl⟩
  obtain ⟨l, hl, all⟩ := exists_place M few
    ((D ×ˢ {i} ∪ E 0 ×ˢ {j}) ∪ E (if j = j' then f else 0) ×ˢ {j'}) x (by
      refine lt_of_le_of_lt (sum_places_le _ _ _ _ _ _ fun t => n t M) (lt_of_le_of_lt ?_ room)
      exact add_le_add (add_le_add (Nat.mul_le_mul_right _ cD) (Nat.mul_le_mul_right _ (cE _)))
        (Nat.mul_le_mul_right _ (cE _)))
  refine ⟨l, hl, fun u hu q hq => ?_, fun q hq => ?_⟩
  · rw [add_assoc]
    exact all (u + q • a, i) (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨(u, q), Finset.mem_product.2
        ⟨by simpa using hu, Finset.mem_range.2 (by omega)⟩, rfl⟩, Finset.mem_singleton_self _⟩)))
  · have k1 : x + l + (0 + q • a) ∉ F j := all (0 + q • a, j) (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_product.2 ⟨inE 0 q hq, Finset.mem_singleton_self _⟩)))
    have k2 := all ((if j = j' then f else 0) + q • a, j') (Finset.mem_union_right _
      (Finset.mem_product.2 ⟨inE _ q hq, Finset.mem_singleton_self _⟩))
    rw [zero_add] at k1
    by_cases jj : j = j'
    · subst jj
      rw [ite_eq_left rfl] at k2
      exact ⟨k1, k1, fun _ => by rw [add_assoc (x + l)]; exact k2⟩
    · rw [ite_eq_right jj, zero_add] at k2
      exact ⟨k1, k2, fun h => absurd h jj⟩

/-- **Two trades with a colour that is one tour, in one of the two orders.** -/
theorem Can.pair [Finite A] (H : Can G s n R) (hs : Apart s) (hij : i ≠ j) {j' : ι} (hij' : i ≠ j')
    {M : AddSubgroup A} (mj : s j ∈ M) (mj' : s j' ∈ M)
    (inv : ∀ Z ∈ R j, ∀ x, ∀ l ∈ M, Z (x + l) = Z x)
    (inv' : ∀ Z ∈ R j', ∀ x, ∀ l ∈ M, Z (x + l) = Z x) (one : ∀ Z ∈ R i, ∀ x y, Z x = Z y)
    {p : ℕ} (p1 : 1 ≤ p) (hp : ∀ q, 1 ≤ q → q ≤ p → q • s i ∉ M)
    (hp' : j = j' → (p + 1) • s i ∉ M) 
    (room : 3 * (p + 2) * n i M + 4 * n j M + 4 * n j' M < Nat.card M)
    (sep : ∃ Z ∈ R j, Z x ≠ Z (x + s i))
    (sep' : ∃ Z ∈ closed s R i j x j', Z (x + p • s i) ≠ Z (x + p • s i + s i))
    (sep₂ : ∃ Z ∈ R j', Z x ≠ Z (x + s i))
    (sep₂' : ∃ Z ∈ closed s R i j' x j, Z (x + p • s i) ≠ Z (x + p • s i + s i)) :
    Can G s (fun t M => n t M + 4) (closed s (closed s R i j x) i j' (x + p • s i)) ∨
      Can G s (fun t M => n t M + 4) (closed s (closed s R i j' x) i j (x + p • s i)) := by
  obtain ⟨κ, σ, F, C, c, T⟩ := H
  -- the two steps next to the middle strand
  obtain ⟨f, h, hf, hh, hfh, mf, mh, hf', hh'⟩ : ∃ f h, (f = s j ∨ f = -s j) ∧
      (h = s j' ∨ h = -s j') ∧ f ≠ h ∧ f ∈ M ∧ h ∈ M ∧ (f = s j ∨ j = j' ∧ f = -s j) ∧
      h = s j' := by
    by_cases jj : j = j'
    · subst jj
      refine ⟨-s j, s j, Or.inr rfl, Or.inl rfl, fun h => hs.two j ?_, M.neg_mem mj, mj,
        Or.inr ⟨rfl, rfl⟩, rfl⟩
      nth_rw 1 [← h]
      simp
    · exact ⟨s j, s j', Or.inl rfl, Or.inl rfl, hs.ne _ _ jj, mj, mj', Or.inl rfl, rfl⟩
  have f0 : f ≠ 0 := by rcases hf with rfl | rfl <;> simpa using hs.zero j
  have h0 : h ≠ 0 := by rcases hh with rfl | rfl <;> simpa using hs.zero j'
  have a1 : s i ∉ M := by simpa using hp 1 le_rfl p1
  have far' : ∀ u ∈ M, u ≠ 0 → u ≠ 0 ∧ u ≠ s i ∧ u + s i ≠ 0 := fun u hu hu0 =>
    ⟨hu0, fun h => a1 (h ▸ hu), fun h => a1 (by
      rw [add_eq_zero_iff_neg_eq] at h
      exact h ▸ M.neg_mem hu)⟩
  have zM : ∀ u ∈ ({0, f, h} : Finset A), u ∈ M := by simp [mf, mh]
  -- a free place
  obtain ⟨l, hl, far, free⟩ := exists_free_place M c (x := x) (i := i) (j := j) (j' := j')
    (s i) f h room
  have far2 : ∀ u ∈ ({0, h, f} : Finset A), ∀ q ≤ p + 1, x + l + u + q • s i ∉ F i :=
    fun u hu => far u (by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; tauto)
  have far : ∀ u ∈ ({0, f, h} : Finset A), ∀ q ≤ p + 1, x + l + u + q • s i ∉ F i :=
    fun u hu => far u (by simpa using hu)
  have two : ∀ {t}, s t ≠ -s t := fun {t} h => hs.two t (by nth_rw 1 [h]; simp)
  -- the four places for the colours `j` and `j'`, in each of the two orders
  have low : ∀ q, (q = 0 ∨ q = p) → (∀ y, (f = s j ∧ y = x + l + q • s i ∨
      f = -s j ∧ y = x + l + q • s i + f) → y ∉ F j ∧ y + s i ∉ F j) ∧
      ∀ y, (h = s j' ∧ y = x + l + q • s i ∨ h = -s j' ∧ y = x + l + q • s i + h) →
        y ∉ F j' ∧ y + s i ∉ F j' := by
    intro q hq
    have q1 := free q (by tauto)
    have q2 := free (q + 1) (by rcases hq with rfl | rfl <;> simp)
    simp only [add_smul, one_smul, ← add_assoc] at q2
    refine ⟨?_, ?_⟩
    · rintro y (⟨-, rfl⟩ | ⟨h1, rfl⟩)
      · exact ⟨q1.1, q2.1⟩
      · rcases hf' with h2 | ⟨jj, -⟩
        · exact absurd (h2.symm.trans h1) two
        · rw [add_right_comm (x + l)]
          exact ⟨q1.2.2 jj, q2.2.2 jj⟩
    · rintro y (⟨-, rfl⟩ | ⟨h1, -⟩)
      · exact ⟨q1.2.1, q2.2.1⟩
      · exact absurd (hh'.symm.trans h1) two
  have l0 := low 0 (Or.inl rfl)
  simp only [zero_smul, add_zero] at l0
  have lp := low p (Or.inr rfl)
  -- the functions do not see the change of place
  have ins : ∀ {u}, u ∈ insert 0 ({f, h} : Finset A) ↔ u ∈ ({0, f, h} : Finset A) := Iff.rfl
  have apart : ∀ u ∈ insert 0 ({f, h} : Finset A), ∀ v ∈ insert 0 ({f, h} : Finset A), ∀ q, 1 ≤ q →
      q ≤ p → x + l + u + q • s i ≠ x + l + v := by
    intro u hu v hv q h1 h2 h'
    refine hp q h1 h2 ?_
    have : q • s i = v - u := by
      rw [add_assoc, add_right_inj] at h'
      rw [← h']; abel
    exact this ▸ M.sub_mem (zM v hv) (zM u hu)
  have slide := fun {f' h'} (hf' : f' ∈ ({f, h} : Finset A)) (hh' : h' ∈ ({f, h} : Finset A)) =>
    slide_turn (hs.two i) (U := {f, h}) (x := x + l) (m := p) (σ := σ i)
      (by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        exacts [far' _ mf f0, far' _ mh h0]) (C.join i) p1 hf' hh'
      (fun u hu q hq => C.whole i _ (far u hu q hq)) apart
  have w : ∀ u ∈ ({0, f, h} : Finset A), Whole (σ i) (x + l + u) ∧
      Whole (σ i) (Equiv.addRight (s i) (x + l + u)) := fun u hu =>
    ⟨by simpa using C.whole i _ (far u hu 0 (by omega)),
      by simpa using C.whole i _ (far u hu 1 (by omega))⟩
  have w0 := w 0 (by simp)
  rw [add_zero] at w0
  have or := one_or_one (C.join i) ((T i).one one) (a := x + l + f) (b := x + l) (c := x + l + h)
    (by simpa using f0) (by simpa using hfh) (by simpa using h0) (w f (by simp)) w0
    (w h (by simp)) (by
      have key : ∀ u ∈ ({0, f, h} : Finset A), ∀ v ∈ ({0, f, h} : Finset A),
          x + l + u + s i ≠ x + l + v := fun u hu v hv => by
        simpa using apart u hu v hv 1 le_rfl p1
      intro y hy z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false, Equiv.coe_addRight] at hy hz ⊢
      have k0 := fun u hu => key u hu 0 (by simp)
      have k1 := key 0 (by simp)
      simp only [add_zero] at k0 k1
      have k2 := k1 0 (by simp)
      rw [add_zero] at k2
      rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
      exacts [key f (by simp) f (by simp), k0 f (by simp), key f (by simp) h (by simp),
        k1 f (by simp), k2, k1 h (by simp), key h (by simp) f (by simp), k0 h (by simp),
        key h (by simp) h (by simp)])
  have mvl : ∀ {t}, (∀ Z ∈ R t, ∀ x, ∀ l ∈ M, Z (x + l) = Z x) → ∀ Z ∈ R t, ∀ u,
      Z (x + l + u) = Z (x + u) := fun inv Z hZ u => by rw [add_right_comm, inv Z hZ _ l hl]
  have back : ∀ t, (∀ Z ∈ R t, ∀ x, ∀ l ∈ M, Z (x + l) = Z x) →
      closed s R i t (x + l) = closed s R i t x := by
    intro t inv
    funext t'
    unfold closed
    split_ifs
    · ext Z
      simp only [Set.mem_ofPred_eq]
      exact and_congr_right fun hZ => by rw [mvl inv Z hZ, inv Z hZ _ l hl]
    · rfl
  have back' : ∀ t t', (∀ Z ∈ R t, ∀ x, ∀ l ∈ M, Z (x + l) = Z x) →
      (∀ Z ∈ R t', ∀ x, ∀ l ∈ M, Z (x + l) = Z x) →
      closed s (closed s R i t (x + l)) i t' (x + l + p • s i) =
        closed s (closed s R i t x) i t' (x + p • s i) := by
    intro t t' inv inv'
    rw [back t inv]
    funext t''
    by_cases tt : t'' = t'
    · subst tt
      ext Z
      rw [closed_self, closed_self]
      simp only [Set.mem_ofPred_eq]
      refine and_congr_right fun hZ => ?_
      have hZ := closed_subset _ hZ
      rw [mvl inv' Z hZ, add_assoc (x + l), mvl inv' Z hZ, add_assoc x]
    · rw [closed_ne tt, closed_ne tt]
  have sepl : ∀ t, (∀ Z ∈ R t, ∀ x, ∀ l ∈ M, Z (x + l) = Z x) → (∃ Z ∈ R t, Z x ≠ Z (x + s i)) →
      ∃ Z ∈ R t, Z (x + l) ≠ Z (x + l + s i) := fun t inv ⟨Z, hZ, z⟩ =>
    ⟨Z, hZ, by rwa [mvl inv Z hZ, inv Z hZ _ l hl]⟩
  have sepl' : ∀ t t', (∀ Z ∈ R t, ∀ x, ∀ l ∈ M, Z (x + l) = Z x) →
      (∀ Z ∈ R t', ∀ x, ∀ l ∈ M, Z (x + l) = Z x) →
      (∃ Z ∈ closed s R i t x t', Z (x + p • s i) ≠ Z (x + p • s i + s i)) →
      ∃ Z ∈ closed s R i t (x + l) t', Z (x + l + p • s i) ≠ Z (x + l + p • s i + s i) :=
    fun t t' inv inv' ⟨Z, hZ, z⟩ => ⟨Z, (back t inv).symm ▸ hZ, by
      have hZ := closed_subset _ hZ
      rwa [mvl inv' Z hZ, add_assoc (x + l), mvl inv' Z hZ, ← add_assoc x]⟩
  rcases or with o | o
  · left
    rw [← back' j j' inv inv']
    exact C.pair hs c T hij hij' mj mj' inv inv' one p1 hp hp' hf hh hfh far
      l0.1 lp.2
      (slide (by simp) (by simp) o).1 (sepl j inv sep) (sepl' j j' inv inv' sep')
  · right
    rw [← back' j' j inv' inv]
    exact C.pair hs c T hij' hij mj' mj inv' inv one p1 hp (fun h => hp' h.symm) hh hf hfh.symm
      far2 l0.2 lp.1
      (slide (by simp) (by simp) o).1 (sepl j' inv' sep₂) (sepl' j' j inv' inv sep₂')

end HostLayers
