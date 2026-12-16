module

public import MusicConjectures.Chords.PairCounts
public import MusicConjectures.Chords.TetradClasses
public import MusicConjectures.Chords.TetradPatterns

/-!
# The names of the notes around a chord

Let a nerve isomorphism send the chords of a cover `C` to those of the cover of `A`, where `A` has
four notes. In each chord it gives the notes of `C` the names of notes of `A`. How can the names
change from a chord `x` to its neighbour `x - a + b`?

* The names keep the numbers of walks of one and two steps between two notes (`keeps`).
* The chords `x`, `x - a + b` and `x - c + b` share degrees two by two, and go round a ring of six.
  Its image is a ring of six, so the six names on it satisfy an equality between two sums of three
  notes of `A` (`ring`).

Both depend only on the pattern of `A`, so they can be tried on a model. `steady W l` says that all
the names allowed keep the label `l`. The label is then the same in all the chords that can be
reached (`label_stays`). When each note has its own label the names never change, and the nerve
determines `A` (`settled_of_steady`).
-/

@[expose] public section

open Finset

namespace OrbitCover

/-! ### The test on a model -/

/-- The walks of one step between the notes `i` and `j`, counted on a model. -/
def count₁ (W : ℕ × (Fin 4 → ℕ)) (i j : Fin 4) : ℕ :=
  ∑ a, ∑ b, if (W.2 b + W.2 j) % W.1 = (W.2 a + W.2 i) % W.1 then 1 else 0

/-- The walks of two steps between the notes `i` and `j`, counted on a model. -/
def count₂ (W : ℕ × (Fin 4 → ℕ)) (i j : Fin 4) : ℕ :=
  ∑ a, ∑ b, ∑ c, ∑ d,
    if (W.2 b + W.2 d + W.2 j) % W.1 = (W.2 a + W.2 c + W.2 i) % W.1 then 1 else 0

/-- The value `f i`, where the kernel first finds which of the four notes `i` is. It then computes
each value once. -/
def look {α : Type*} (f : Fin 4 → α) (i : Fin 4) : α :=
  match i with
  | 0 => f 0
  | 1 => f 1
  | 2 => f 2
  | 3 => f 3

theorem look_eq {α : Type*} (f : Fin 4 → α) (i : Fin 4) : look f i = f i := by
  fin_cases i <;> rfl

/-- The numbers of walks of one and two steps between two notes. -/
def counts (W : ℕ × (Fin 4 → ℕ)) (i j : Fin 4) : ℕ :=
  look (fun i => look (fun j => count₁ W i j + 1000 * count₂ W i j) j) i

/-- The ways to rename the notes that keep the numbers of walks. -/
def keeps (W : ℕ × (Fin 4 → ℕ)) : List (Fin 4 → Fin 4) :=
  orders.filter fun p =>
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)].all fun i : Fin 4 × Fin 4 =>
      counts W (p i.1) (p i.2) == counts W i.1 i.2

/-- The names on the ring of six through the chords `x`, `x - a + b` and `x - c + b`, when the notes
are renamed by `p` in the second and by `q` in the third. -/
def ring (W : ℕ × (Fin 4 → ℕ)) (a b c : Fin 4) (p q : Fin 4 → Fin 4) : Bool :=
  (look W.2 (p c) + look W.2 (q b) + W.2 a) % W.1 ==
      (look W.2 (q a) + W.2 c + look W.2 (p b)) % W.1 &&
    !(p c == q a) && !(q b == c) && !(p b == a)

/-- All the names allowed in the neighbours `x - a + d`, `x - b + d` and `x - c + d` of a chord `x`
keep the label `l`. -/
def corner (W : ℕ × (Fin 4 → ℕ)) (l : Fin 4 → Fin 4) (a b c d : Fin 4) : Bool :=
  (keeps W).all fun p => (keeps W).all fun q => !ring W a d b p q ||
    (keeps W).all fun r => !ring W a d c p r || !ring W b d c q r ||
      [0, 1, 2, 3].all fun i => l (p i) == l i && l (q i) == l i && l (r i) == l i

/-- All the names allowed in the neighbours of a chord keep the label `l`. -/
def steady (W : ℕ × (Fin 4 → ℕ)) (l : Fin 4 → Fin 4) : Bool :=
  corner W l 1 2 3 0 && corner W l 0 2 3 1 && corner W l 0 1 3 2 && corner W l 0 1 2 3

theorem mem_orders : ∀ p : Fin 4 → Fin 4, Function.Injective p → p ∈ orders := by decide +kernel

theorem counts_eq (W : ℕ × (Fin 4 → ℕ)) (i j : Fin 4) :
    counts W i j = count₁ W i j + 1000 * count₂ W i j := by
  simp only [counts, look_eq]

/-- What `steady` says of the neighbour `x - a + d`, for any two notes `a` and `d`. -/
theorem steady_iff {W : ℕ × (Fin 4 → ℕ)} {l : Fin 4 → Fin 4} (h : steady W l = true) (a d : Fin 4)
    (had : a ≠ d) (P : Fin 4 → Fin 4 → Fin 4) (hP : ∀ a, P a ∈ keeps W)
    (hr : ∀ a b, a ≠ d → b ≠ d → a ≠ b → ring W a d b (P a) (P b) = true) (i : Fin 4) :
    l (P a i) = l i := by
  have key : ∀ a b c, a ≠ d → b ≠ d → c ≠ d → a ≠ b → a ≠ c → b ≠ c → corner W l a b c d = true →
      l (P a i) = l i ∧ l (P b i) = l i ∧ l (P c i) = l i := by
    intro a b c ha hb hc hab hac hbc h
    simp only [corner, List.all_eq_true] at h
    have h := h _ (hP a) _ (hP b)
    rw [hr a b ha hb hab, Bool.not_true, Bool.false_or, List.all_eq_true] at h
    have h := h _ (hP c)
    rw [hr a c ha hc hac, hr b c hb hc hbc, Bool.not_true, Bool.false_or, Bool.false_or,
      List.all_eq_true] at h
    have h := h i (by fin_cases i <;> simp)
    simpa [and_assoc] using h
  simp only [steady, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩ := h
  fin_cases d
  · have := key 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h₀
    fin_cases a
    exacts [absurd rfl had, this.1, this.2.1, this.2.2]
  · have := key 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h₁
    fin_cases a
    exacts [this.1, absurd rfl had, this.2.1, this.2.2]
  · have := key 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h₂
    fin_cases a
    exacts [this.1, this.2.1, absurd rfl had, this.2.2]
  · have := key 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h₃
    fin_cases a
    exacts [this.1, this.2.1, this.2.2, absurd rfl had]

/-! ### Walks counted on the pattern -/

section Transfer

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- The number of degrees shared by the chords `0` and `d`, counted on pairs of notes. -/
theorem sum_share_indicator (A : Finset (ZMod n)) (d : ZMod n) :
    share A 0 d = ∑ a ∈ A, ∑ b ∈ A, if b - a = d then 1 else 0 := by
  have : share A 0 d = (A.filter fun a => a + d ∈ A).card := by
    unfold share
    refine (card_bij (fun a _ => 0 - a) (fun a ha => ?_) (fun a _ b _ hab => ?_)
      (fun v hv => ?_)).symm
    · obtain ⟨h₁, h₂⟩ := mem_filter.mp ha
      exact mem_inter.mpr ⟨mem_image_of_mem _ h₁, mem_image.mpr ⟨a + d, h₂, by ring⟩⟩
    · exact sub_right_injective hab
    · obtain ⟨h₁, h₂⟩ := mem_inter.mp hv
      obtain ⟨a, ha, rfl⟩ := mem_image.mp h₁
      obtain ⟨b, hb, hbe⟩ := mem_image.mp h₂
      refine ⟨a, mem_filter.mpr ⟨ha, ?_⟩, rfl⟩
      have : a + d = b := by linear_combination hbe
      rwa [this]
  rw [this, card_filter]
  refine sum_congr rfl fun a _ => ?_
  have e1 : ∀ b, (b - a = d) ↔ (a + d = b) := fun b =>
    ⟨fun h => by rw [← h]; ring, fun h => by rw [← h]; ring⟩
  simp only [e1, sum_ite_eq]

theorem walks_one (A : Finset (ZMod n)) (d : ZMod n) : walks A 1 0 d = share A 0 d := by
  simp [walks]

theorem walks_two (A : Finset (ZMod n)) (d : ZMod n) :
    walks A 2 0 d = ∑ z, share A 0 z * share A 0 (d - z) := by
  rw [walks]
  refine sum_congr rfl fun z _ => ?_
  rw [walks_one]
  congr 1
  have := share_add A 0 (d - z) z
  rwa [zero_add, sub_add_cancel] at this

omit [NeZero n] in
/-- The degrees shared by the chords `0` and `d`, counted on the notes. -/
theorem share_image {s : Fin 4 → ZMod n} (hs : Function.Injective s) (d : ZMod n) :
    share (univ.image s) 0 d = ∑ a, ∑ b, if s b - s a = d then 1 else 0 := by
  have h := sum_share_indicator (univ.image s) d
  rw [h, sum_image fun _ _ _ _ h => hs h]
  exact sum_congr rfl fun a _ => sum_image fun _ _ _ _ h => hs h

variable {s : Fin 4 → ZMod n} {W : ℕ × (Fin 4 → ℕ)}

theorem walks_one_eq (hs : Function.Injective s) (h : SamePattern s W) (i j : Fin 4) :
    walks (univ.image s) 1 0 (s i - s j) = count₁ W i j := by
  rw [walks_one, share_image hs, count₁]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => if_congr ?_ rfl rfl
  have h' := h b j 0 a i 0
  have cancel : (W.2 b + W.2 j + W.2 0) % W.1 = (W.2 a + W.2 i + W.2 0) % W.1 ↔
      (W.2 b + W.2 j) % W.1 = (W.2 a + W.2 i) % W.1 :=
    ⟨fun e => Nat.ModEq.add_right_cancel' (W.2 0) e, fun e => Nat.ModEq.add_right (W.2 0) e⟩
  rw [← cancel, ← h']
  constructor
  · intro e; linear_combination e
  · intro e; linear_combination e

theorem walks_two_eq (hs : Function.Injective s) (h : SamePattern s W) (i j : Fin 4) :
    walks (univ.image s) 2 0 (s i - s j) = count₂ W i j := by
  rw [walks_two, count₂]
  simp only [share_image hs, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => if_congr ?_ rfl rfl
  rw [← h b d j a c i]
  constructor
  · intro e; linear_combination e
  · intro e; linear_combination e

end Transfer

/-! ### The names given by a nerve isomorphism -/

section Names

variable {n : ℕ} [NeZero n] {C : Finset (ZMod n)} {e : Equiv.Perm (ZMod n)} {Y : ZMod n → ZMod n}
  {s : Fin 4 → ZMod n} {W : ℕ × (Fin 4 → ℕ)}

omit [NeZero n] in
/-- The notes of `C`, in the order of their names in the chord `x`. -/
theorem exists_names (hY : ∀ x, (C.image (x - ·)).map e.toEmbedding =
      (univ.image s).image (Y x - ·))
    (hs : Function.Injective s) (x : ZMod n) :
    ∃ t : Fin 4 → ZMod n, Function.Injective t ∧ (∀ c, c ∈ C ↔ ∃ i, t i = c) ∧
      ∀ i, Y x - e (x - t i) = s i := by
  choose t ht hts using fun i => rename_surj hY x (mem_image_of_mem s (mem_univ i))
  refine ⟨t, fun i j h => hs (by rw [← hts, ← hts, h]), fun c => ⟨fun hc => ?_, ?_⟩, hts⟩
  · obtain ⟨i, -, hi⟩ := mem_image.mp (rename_mem hY x hc)
    exact ⟨i, rename_inj (e := e) (Y := Y) x ((hts i).trans hi)⟩
  · rintro ⟨i, rfl⟩; exact ht i

/-- From a chord to another one the names change by a permutation that keeps the numbers of
walks. -/
theorem exists_keeps (hY : ∀ x, (C.image (x - ·)).map e.toEmbedding =
      (univ.image s).image (Y x - ·))
    (hinj : Function.Injective Y) (hs : Function.Injective s) (h : SamePattern s W) {x : ZMod n}
    {t : Fin 4 → ZMod n} (ht : Function.Injective t) (htC : ∀ c, c ∈ C ↔ ∃ i, t i = c)
    (hts : ∀ i, Y x - e (x - t i) = s i) (y : ZMod n) :
    ∃ p ∈ keeps W, ∀ i, Y y - e (y - t i) = s (p i) := by
  choose p hp using fun i => by
    simpa using rename_mem hY y ((htC (t i)).mpr ⟨i, rfl⟩)
  refine ⟨p, List.mem_filter.mpr ⟨mem_orders p fun i j hij => ht ?_, List.all_eq_true.mpr ?_⟩,
    fun i => (hp i).symm⟩
  · exact rename_inj (e := e) (Y := Y) y (by rw [← hp, ← hp, hij])
  · have walk : ∀ m i j, walks (univ.image s) m 0 (s (p i) - s (p j)) =
        walks (univ.image s) m 0 (s i - s j) := by
      intro m i j
      rw [hp, hp, walks_rename_chord hY hinj, ← hts i, ← hts j, walks_rename_chord hY hinj]
    intro i _
    rw [beq_iff_eq, counts_eq, counts_eq, ← walks_one_eq hs h, ← walks_one_eq hs h,
      ← walks_two_eq hs h, ← walks_two_eq hs h, walk, walk]

omit [NeZero n] in
/-- The ring of six through three neighbours. -/
theorem ring_names (hinj : Function.Injective Y) (h : SamePattern s W) {x : ZMod n}
    {t : Fin 4 → ZMod n} (ht : Function.Injective t) (hts : ∀ i, Y x - e (x - t i) = s i)
    {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {p q : Fin 4 → Fin 4}
    (hp : ∀ i, Y (x - t a + t b) - e (x - t a + t b - t i) = s (p i))
    (hq : ∀ i, Y (x - t c + t b) - e (x - t c + t b - t i) = s (q i)) :
    ring W a b c p q = true := by
  have p₁ : x - t a + t b - t b = x - t a := by ring
  have p₂ : x - t c + t b - t a = x - t a + t b - t c := by ring
  have p₃ : x - t c + t b - t b = x - t c := by ring
  simp only [ring, look_eq, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne]
  refine ⟨⟨⟨(h _ _ _ _ _ _).mp ?_, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩
  · have h₁ := hp b
    have h₂ := hq a
    have h₃ := hq b
    rw [p₁] at h₁
    rw [p₂] at h₂
    rw [p₃] at h₃
    linear_combination -hp c - h₃ - hts a + h₂ + hts c + h₁
  · have := (hp c).trans ((congrArg s h).trans (hq a).symm)
    rw [p₂] at this
    exact hac (ht (by linear_combination -hinj (sub_left_injective this)))
  · have := (hq b).trans ((congrArg s h).trans (hts c).symm)
    rw [p₃] at this
    exact hbc (ht (by linear_combination hinj (sub_left_injective this)))
  · have := (hp b).trans ((congrArg s h).trans (hts a).symm)
    rw [p₁] at this
    exact hab (ht (by linear_combination -hinj (sub_left_injective this)))

/-- The names in the neighbours of a chord keep the label. -/
theorem label_step (hY : ∀ x, (C.image (x - ·)).map e.toEmbedding = (univ.image s).image (Y x - ·))
    (hinj : Function.Injective Y) (hs : Function.Injective s) (h : SamePattern s W)
    {l : Fin 4 → Fin 4} (hl : steady W l) {x : ZMod n} {t : Fin 4 → ZMod n}
    (ht : Function.Injective t) (htC : ∀ c, c ∈ C ↔ ∃ i, t i = c)
    (hts : ∀ i, Y x - e (x - t i) = s i) {a b : Fin 4} (hab : a ≠ b) (i j : Fin 4)
    (hj : Y (x - t a + t b) - e (x - t a + t b - t i) = s j) : l i = l j := by
  choose P hP hPs using fun a => exists_keeps hY hinj hs h ht htC hts (x - t a + t b)
  have e : P a i = j := hs ((hPs a i).symm.trans hj)
  rw [← e]
  exact (steady_iff hl a b hab P hP (fun a c ha hc hac =>
    ring_names hinj h ht hts ha hac hc.symm (hPs a) (hPs c)) i).symm

/-- **The label of the name of a note is the same in all the chords that can be reached.** -/
theorem label_stays (hY : ∀ x, (C.image (x - ·)).map e.toEmbedding = (univ.image s).image (Y x - ·))
    (hinj : Function.Injective Y) (hs : Function.Injective s) (h : SamePattern s W)
    {l : Fin 4 → Fin 4} (hl : steady W l) (h0 : (0 : ZMod n) ∈ C) {d : ZMod n}
    (hd : d ∈ AddSubgroup.closure (C : Set (ZMod n))) : ∀ (x : ZMod n), ∀ c ∈ C, ∀ i j,
      Y x - e (x - c) = s i → Y (x + d) - e (x + d - c) = s j → l i = l j := by
  induction hd using AddSubgroup.closure_induction with
  | mem a ha =>
    intro x c hc i j hi hj
    obtain ⟨t, ht, htC, hts⟩ := exists_names hY hs x
    obtain ⟨k, hk⟩ := (htC 0).mp h0
    obtain ⟨m, rfl⟩ := (htC a).mp (mem_coe.mp ha)
    obtain ⟨i', rfl⟩ := (htC c).mp hc
    obtain rfl : i' = i := hs ((hts i').symm.trans hi)
    rcases eq_or_ne k m with rfl | hkm
    · rw [hk, add_zero] at hj
      rw [hs (hi.symm.trans hj)]
    · exact label_step hY hinj hs h hl ht htC hts hkm i' j (by rw [hk, sub_zero]; exact hj)
  | zero =>
    intro x c _ i j hi hj
    rw [add_zero] at hj
    rw [hs (hi.symm.trans hj)]
  | add d d' _ _ ih ih' =>
    intro x c hc i j hi hj
    obtain ⟨k, -, hk⟩ := mem_image.mp (rename_mem hY (x + d) hc)
    exact (ih x c hc i k hi hk.symm).trans (ih' (x + d) c hc k j hk.symm (by rwa [add_assoc]))
  | neg d _ ih =>
    intro x c hc i j hi hj
    exact (ih (x + -d) c hc j i hj (by rwa [neg_add_cancel_right])).symm

/-- **When the names cannot change, the nerve determines the chord.** -/
theorem settled_of_steady (hs : Function.Injective s) (h : SamePattern s W) (hl : steady W id)
    (hper : Function.Injective fun x : ZMod n => (univ.image s).image (x - ·)) :
    Settled (univ.image s) := by
  have hcard : (univ.image s).card = 4 := by rw [card_image_of_injective _ hs]; rfl
  intro B hB hN
  refine affineEquiv_of_forall_zero (hcard.trans hB.symm) hper hN fun C h0 hCA hperC ⟨e, he⟩ => ?_
  choose Y hY using blocks_of_nerveIso hCA e he
  have hinj := rename_injective hperC hY
  refine affineEquiv_of_rename_const (Y := Y) he h0 fun x hx c hc => ?_
  obtain ⟨i, -, hi⟩ := mem_image.mp (rename_mem hY 0 hc)
  obtain ⟨j, -, hj⟩ := mem_image.mp (rename_mem hY x hc)
  rw [← hi, ← hj]
  exact congrArg s (label_stays hY hinj hs h hl h0 hx 0 c hc i j hi.symm
    (by rw [zero_add]; exact hj.symm)).symm

end Names

/-! ### The check -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- In 129 of the models the names cannot change. -/
theorem steady_rigid : ∀ W ∈ rigidModels, steady W id = true := by
  decide +kernel

end OrbitCover
