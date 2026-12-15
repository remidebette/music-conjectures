module

public import MusicConjectures.Chords.RingRigidity
public import MusicConjectures.Chords.TetradPrime

/-!
# Four-note chords on every prime number of notes

**On every prime number of degrees, two chords of four notes whose orbit covers have isomorphic
nerves are affinely equivalent** (`tetradNerveConverse_prime`). More generally this holds on every
number of degrees that no prime number up to 23 divides (`tetradNerveConverse_of_primes`).

These are cases of the theorem of H. Koike and I. Kovács ("Isomorphic tetravalent cyclic Haar
graphs", Ars Math. Contemp. 7 (2014), 215–235, arXiv:1212.3208, Theorem 1.1, p. 2). The proof is
another one, and it treats all these numbers of degrees at once:

* walks of one and two steps, and rings of six, only depend on which sums of three notes of the
  chord are equal (`SameSums`);
* when the numbers from 1 to 27 are invertible, these equalities are those of one of 26 chords of
  integers, from `{0, 1, 2, 3}` to `{0, 1, 7, 11}` (`exists_sameSums`). An equality between sums of
  three is a linear relation between the three intervals of the chord. Two independent relations
  fix the intervals up to a factor, and there are 73 relations up to sign, so the check is finite;
* each of the 26 passes the test of `PairCounts` or the test of `RingRigidity` (`models_check`).

The primes below 29 are done one by one, in `TetradPrime` and here for 13.
-/

@[expose] public section

open Finset

namespace OrbitCover

/-! ### The criteria read on integer chords -/

/-- The walks of one step between the notes `i` and `j`, counted on integers. -/
def count₁ (W : Fin 4 → ℕ) (i j : Fin 4) : ℕ :=
  ∑ a, ∑ b, if W b + W j = W a + W i then 1 else 0

/-- The walks of two steps between the notes `i` and `j`, counted on integers. -/
def count₂ (W : Fin 4 → ℕ) (i j : Fin 4) : ℕ :=
  ∑ a, ∑ b, ∑ c, ∑ d, if W b + W d + W j = W a + W c + W i then 1 else 0

/-- No exchange of two notes keeps the numbers of walks. -/
def PairCheck (W : Fin 4 → ℕ) : Prop :=
  ∀ i l j k : Fin 4, i ≠ l → i ≠ j → i ≠ k → l ≠ j → l ≠ k → j ≠ k →
    count₁ W i j = count₁ W i k → count₂ W i j = count₂ W i k →
      count₁ W l j = count₁ W l k → count₂ W l j ≠ count₂ W l k

/-- Opposite steps use the same note in the rings of six with equal numbers of walks. -/
def RingCheck (W : Fin 4 → ℕ) : Prop :=
  ∀ a b c d e f : Fin 4, a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ f → f ≠ a → a ≠ d →
    W a + W c + W e = W b + W d + W f →
      count₁ W a b = count₁ W d e → count₁ W b c = count₁ W e f → count₁ W c d = count₁ W f a →
      count₂ W a b = count₂ W d e → count₂ W b c = count₂ W e f → count₂ W c d = count₂ W f a →
      (∑ t, count₂ W t a) = (∑ t, count₂ W t d) → (∑ t, count₂ W t b) = (∑ t, count₂ W t e) →
      (∑ t, count₂ W t c) ≠ ∑ t, count₂ W t f

instance (W : Fin 4 → ℕ) : Decidable (PairCheck W) := by unfold PairCheck; infer_instance
instance (W : Fin 4 → ℕ) : Decidable (RingCheck W) := by unfold RingCheck; infer_instance

section Transfer

variable {n : ℕ} [NeZero n]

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

/-- The notes `s` and the integers `W` satisfy the same equalities between sums of three. -/
def SameSums (s : Fin 4 → ZMod n) (W : Fin 4 → ℕ) : Prop :=
  ∀ i j k i' j' k', s i + s j + s k = s i' + s j' + s k' ↔ W i + W j + W k = W i' + W j' + W k'

variable {s : Fin 4 → ZMod n} {W : Fin 4 → ℕ}

theorem walks_one_eq (hs : Function.Injective s) (h : SameSums s W) (i j : Fin 4) :
    walks (univ.image s) 1 0 (s i - s j) = count₁ W i j := by
  rw [walks_one, share_image hs, count₁]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => if_congr ?_ rfl rfl
  have h' := h b j 0 a i 0
  constructor
  · intro e
    have := h'.mp (by linear_combination e)
    omega
  · intro e
    have := h'.mpr (by omega)
    linear_combination this

theorem walks_two_eq (hs : Function.Injective s) (h : SameSums s W) (i j : Fin 4) :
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

theorem noteCount_two_eq (hs : Function.Injective s) (h : SameSums s W) (i : Fin 4) :
    noteCount (univ.image s) 2 (s i) = ∑ t, count₂ W t i := by
  simp only [← walks_two_eq hs h]
  rw [noteCount, countAt, ← sum_filter]
  refine (sum_bij (fun t _ => s t - s i) ?_ ?_ ?_ ?_).symm
  · exact fun t _ => mem_filter.mpr ⟨mem_univ _, mem_image.mpr
      ⟨s t, mem_image_of_mem _ (mem_univ _), by ring⟩⟩
  · exact fun t _ t' _ e => hs (sub_left_injective e)
  · intro z hz
    obtain ⟨y, hy, hye⟩ := mem_image.mp (mem_filter.mp hz).2
    obtain ⟨t, -, rfl⟩ := mem_image.mp hy
    exact ⟨t, mem_univ _, by linear_combination -hye⟩
  · exact fun _ _ => rfl

theorem pairRigid_of_check (hs : Function.Injective s) (h : SameSums s W) (hW : PairCheck W) :
    PairRigid (univ.image s) := by
  refine pairRigid_of_swaps (by rw [card_image_of_injective _ hs]; rfl) ?_
  intro i hi l hl j hj k hk hil hij hik hlj hlk hjk h₁ h₂
  obtain ⟨i, -, rfl⟩ := mem_image.mp hi
  obtain ⟨l, -, rfl⟩ := mem_image.mp hl
  obtain ⟨j, -, rfl⟩ := mem_image.mp hj
  obtain ⟨k, -, rfl⟩ := mem_image.mp hk
  have ne : ∀ {x y : Fin 4}, s x ≠ s y → x ≠ y := fun h e => h (congrArg s e)
  have a₁ := h₁ 1
  have a₂ := h₁ 2
  have b₁ := h₂ 1
  have b₂ := h₂ 2
  rw [walks_one_eq hs h, walks_one_eq hs h] at a₁ b₁
  rw [walks_two_eq hs h, walks_two_eq hs h] at a₂ b₂
  exact hW i l j k (ne hil) (ne hij) (ne hik) (ne hlj) (ne hlk) (ne hjk) a₁ a₂ b₁ b₂

theorem ringRigid_of_check (hs : Function.Injective s) (h : SameSums s W) (hW : RingCheck W) :
    RingRigid (univ.image s) := by
  intro a ha b hb c hc d hd e he f hf n₁ n₂ n₃ n₄ n₅ n₆ hsum k₁ k₂ k₃ w₁ w₂ w₃
  obtain ⟨a, -, rfl⟩ := mem_image.mp ha
  obtain ⟨b, -, rfl⟩ := mem_image.mp hb
  obtain ⟨c, -, rfl⟩ := mem_image.mp hc
  obtain ⟨d, -, rfl⟩ := mem_image.mp hd
  obtain ⟨e, -, rfl⟩ := mem_image.mp he
  obtain ⟨f, -, rfl⟩ := mem_image.mp hf
  by_contra had
  have ne : ∀ {x y : Fin 4}, s x ≠ s y → x ≠ y := fun h e => h (congrArg s e)
  have one := fun {x y z t : Fin 4}
    (H : ∀ m, walks (univ.image s) m 0 (s x - s y) = walks (univ.image s) m 0 (s z - s t)) => by
      have := H 1
      rwa [walks_one_eq hs h, walks_one_eq hs h] at this
  have two := fun {x y z t : Fin 4}
    (H : ∀ m, walks (univ.image s) m 0 (s x - s y) = walks (univ.image s) m 0 (s z - s t)) => by
      have := H 2
      rwa [walks_two_eq hs h, walks_two_eq hs h] at this
  have nc := fun {x y : Fin 4}
    (H : ∀ m, noteCount (univ.image s) m (s x) = noteCount (univ.image s) m (s y)) => by
      have := H 2
      rwa [noteCount_two_eq hs h, noteCount_two_eq hs h] at this
  exact hW a b c d e f (ne n₁) (ne n₂) (ne n₃) (ne n₄) (ne n₅) (ne n₆) (ne had)
    ((h a c e b d f).mp hsum) (one w₁) (one w₂) (one w₃) (two w₁) (two w₂) (two w₃)
    (nc k₁) (nc k₂) (nc k₃)

end Transfer

/-! ### The 26 integer chords -/

/-- The 26 integer chords. -/
def models : List (Fin 4 → ℕ) :=
  [![0, 1, 2, 3], ![0, 1, 2, 4], ![0, 1, 3, 4], ![0, 1, 2, 5], ![0, 1, 3, 5], ![0, 1, 4, 5],
   ![0, 2, 3, 5], ![0, 1, 2, 6], ![0, 1, 3, 6], ![0, 1, 4, 6], ![0, 2, 3, 6], ![0, 1, 2, 7],
   ![0, 1, 3, 7], ![0, 1, 5, 7], ![0, 2, 3, 7], ![0, 1, 3, 8], ![0, 1, 5, 8], ![0, 2, 3, 8],
   ![0, 1, 3, 9], ![0, 1, 6, 9], ![0, 2, 3, 9], ![0, 2, 6, 9], ![0, 3, 4, 9], ![0, 3, 5, 9],
   ![0, 1, 4, 11], ![0, 1, 7, 11]]

/-- The 24 orders of four notes. -/
def orders : List (Fin 4 → Fin 4) :=
  [![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3], ![0, 2, 3, 1], ![0, 3, 1, 2], ![0, 3, 2, 1],
   ![1, 0, 2, 3], ![1, 0, 3, 2], ![1, 2, 0, 3], ![1, 2, 3, 0], ![1, 3, 0, 2], ![1, 3, 2, 0],
   ![2, 0, 1, 3], ![2, 0, 3, 1], ![2, 1, 0, 3], ![2, 1, 3, 0], ![2, 3, 0, 1], ![2, 3, 1, 0],
   ![3, 0, 1, 2], ![3, 0, 2, 1], ![3, 1, 0, 2], ![3, 1, 2, 0], ![3, 2, 0, 1], ![3, 2, 1, 0]]

/-- Each of the 26 integer chords passes one of the two checks. -/
theorem models_check : ∀ W ∈ models, PairCheck W ∨ RingCheck W := by
  decide +kernel

theorem orders_bijective : ∀ τ ∈ orders, Function.Bijective τ := by
  decide +kernel

/-! ### Every chord has the sums of one of them -/

/-- A triple of integers: the coefficients of the first three notes in a relation between
intervals, the fourth note being the origin. -/
abbrev Vec := ℤ × ℤ × ℤ

/-- The product of a relation with three integers. -/
def dot (u v : Vec) : ℤ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- The three intervals of an integer chord, in the order `τ`, from its last note. -/
def gaps (W : Fin 4 → ℕ) (τ : Fin 4 → Fin 4) : Vec :=
  ((W (τ 0) : ℤ) - W (τ 3), (W (τ 1) : ℤ) - W (τ 3), (W (τ 2) : ℤ) - W (τ 3))

/-- The intervals of the 26 integer chords, in all orders. -/
def allGaps : List Vec := models.flatMap fun W => orders.map (gaps W)

/-- The relation given by an equality between two sums of three notes. -/
def relation (i j k i' j' k' : Fin 4) : Vec :=
  let c : Fin 4 → ℤ := fun t =>
    (if i = t then 1 else 0) + (if j = t then 1 else 0) + (if k = t then 1 else 0) -
      (if i' = t then 1 else 0) - (if j' = t then 1 else 0) - (if k' = t then 1 else 0)
  (c 0, c 1, c 2)

/-- Half of the non-zero relations: each is one of these or the opposite of one. -/
def halfRelations : List Vec :=
  (((List.range 4).flatMap fun x => (List.range 7).flatMap fun y => (List.range 7).map fun z =>
    (((x : ℤ), (y : ℤ) - 3, (z : ℤ) - 3) : Vec)).filter fun v =>
      |v.1| + |v.2.1| + |v.2.2| + |v.1 + v.2.1 + v.2.2| ≤ 6 ∧
        (0 < v.1 ∨ v.1 = 0 ∧ (0 < v.2.1 ∨ v.2.1 = 0 ∧ 0 < v.2.2)))

/-- The differences of two notes. -/
def differences : List Vec :=
  [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, -1, 0), (1, 0, -1), (0, 1, -1)]

theorem relation_mem : ∀ i j k i' j' k' : Fin 4, relation i j k i' j' k' = (0, 0, 0) ∨
    relation i j k i' j' k' ∈ halfRelations ∨ -relation i j k i' j' k' ∈ halfRelations := by
  decide +kernel

theorem length_halfRelations : halfRelations.length = 73 := by decide +kernel

/-- The vector product. -/
def vecProd (u v : Vec) : Vec :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1, u.2.2 * v.1 - u.1 * v.2.2, u.1 * v.2.1 - u.2.1 * v.1)

/-- Two independent relations: either they force two notes to be equal, or they are those of one
of the 26 integer chords. -/
theorem plane_cover : ∀ u ∈ halfRelations, ∀ v ∈ halfRelations, vecProd u v ≠ (0, 0, 0) →
    (∃ d ∈ differences, dot (vecProd u v) d = 0) ∨
      ∃ l ∈ allGaps.filter (fun l => dot l u = 0 ∧ ∀ x ∈ halfRelations, |dot l x| ≤ 27),
        dot l v = 0 := by
  decide +kernel

/-- One relation: either it forces two notes to be equal, or it is the only one of some of the 26
integer chords. -/
theorem line_cover : ∀ u ∈ halfRelations, (∃ d ∈ differences, vecProd u d = (0, 0, 0)) ∨
    ∃ l ∈ allGaps, dot l u = 0 ∧ ∀ x ∈ halfRelations, dot l x = 0 → vecProd u x = (0, 0, 0) := by
  decide +kernel

/-- No relation: one of the 26 integer chords has none. -/
theorem empty_cover : ∃ l ∈ allGaps, ∀ x ∈ halfRelations, dot l x ≠ 0 := by
  decide +kernel

theorem bounds : ∀ u ∈ halfRelations, (|u.1| ≤ 27 ∧ |u.2.1| ≤ 27 ∧ |u.2.2| ≤ 27) ∧
    ∀ v ∈ halfRelations, |(vecProd u v).1| ≤ 27 ∧ |(vecProd u v).2.1| ≤ 27 ∧
      |(vecProd u v).2.2| ≤ 27 := by
  decide +kernel

theorem gaps_ne : ∀ l ∈ allGaps, l ≠ (0, 0, 0) := by decide +kernel

theorem relations_ne : ∀ u ∈ halfRelations, u ≠ (0, 0, 0) := by decide +kernel

/-! ### The theorem -/

section Uniform

variable {n : ℕ}

/-- A relation evaluated on three intervals of the note clock. -/
def eval (a : Fin 4 → ZMod n) (x : Vec) : ZMod n := x.1 * a 0 + x.2.1 * a 1 + x.2.2 * a 2

theorem eval_neg (a : Fin 4 → ZMod n) (x : Vec) : eval a (-x) = -eval a x := by
  simp only [eval, Prod.fst_neg, Prod.snd_neg]; push_cast; ring

theorem dot_neg (l x : Vec) : dot l (-x) = -dot l x := by
  simp only [dot, Prod.fst_neg, Prod.snd_neg]; ring

/-- A relation, read on numbers attached to the four notes, the last one being zero. -/
theorem relation_sum {R : Type*} [CommRing R] (f : Fin 4 → R) (h3 : f 3 = 0)
    (i j k i' j' k' : Fin 4) :
    ((relation i j k i' j' k').1 : R) * f 0 + ((relation i j k i' j' k').2.1 : R) * f 1 +
      ((relation i j k i' j' k').2.2 : R) * f 2 = f i + f j + f k - f i' - f j' - f k' := by
  have one : ∀ i : Fin 4, (if i = 0 then (1 : R) else 0) * f 0 +
      (if i = 1 then (1 : R) else 0) * f 1 + (if i = 2 then (1 : R) else 0) * f 2 = f i := by
    intro i
    fin_cases i <;> simp [h3]
  simp only [relation]
  push_cast
  linear_combination one i + one j + one k - one i' - one j' - one k'

/-- If the numbers from 1 to 27 are invertible, the relations between the notes of a chord of four
notes are those of one of the 26 integer chords. -/
theorem exists_model (hU : ∀ k : ℤ, k ≠ 0 → |k| ≤ 27 → IsUnit (k : ZMod n)) (a : Fin 4 → ZMod n)
    (hd : ∀ d ∈ differences, eval a d ≠ 0) :
    ∃ l ∈ allGaps, ∀ x ∈ halfRelations, eval a x = 0 ↔ dot l x = 0 := by
  have cancel : ∀ {k : ℤ} {z : ZMod n}, k ≠ 0 → |k| ≤ 27 → (k : ZMod n) * z = 0 → z = 0 :=
    fun h0 hk h => (hU _ h0 hk).mul_right_eq_zero.mp h
  have ha0 : a 0 ≠ 0 := fun h => hd (1, 0, 0) (by simp [differences]) (by simp [eval, h])
  have ha1 : a 1 ≠ 0 := fun h => hd (0, 1, 0) (by simp [differences]) (by simp [eval, h])
  have ha2 : a 2 ≠ 0 := fun h => hd (0, 0, 1) (by simp [differences]) (by simp [eval, h])
  by_cases hP : ∃ u ∈ halfRelations, ∃ v ∈ halfRelations, vecProd u v ≠ (0, 0, 0) ∧
      eval a u = 0 ∧ eval a v = 0
  · -- two independent relations
    obtain ⟨u, hu, v, hv, hc, eu, ev⟩ := hP
    obtain ⟨b₁, b₂, b₃⟩ := (bounds u hu).2 v hv
    set c := vecProd u v with hcdef
    simp only [eval] at eu ev
    -- the intervals are proportional to `c`
    have p01 : (c.1 : ZMod n) * a 1 = c.2.1 * a 0 := by
      rw [hcdef]; simp only [vecProd]; push_cast
      linear_combination (v.2.2 : ZMod n) * eu - (u.2.2 : ZMod n) * ev
    have p02 : (c.1 : ZMod n) * a 2 = c.2.2 * a 0 := by
      rw [hcdef]; simp only [vecProd]; push_cast
      linear_combination -(v.2.1 : ZMod n) * eu + (u.2.1 : ZMod n) * ev
    have p12 : (c.2.1 : ZMod n) * a 2 = c.2.2 * a 1 := by
      rw [hcdef]; simp only [vecProd]; push_cast
      linear_combination (v.1 : ZMod n) * eu - (u.1 : ZMod n) * ev
    have q0 : ∀ x, (c.1 : ZMod n) * eval a x = (dot c x : ℤ) * a 0 := by
      intro x; simp only [eval, dot]; push_cast
      linear_combination (x.2.1 : ZMod n) * p01 + (x.2.2 : ZMod n) * p02
    have q1 : ∀ x, (c.2.1 : ZMod n) * eval a x = (dot c x : ℤ) * a 1 := by
      intro x; simp only [eval, dot]; push_cast
      linear_combination -(x.1 : ZMod n) * p01 + (x.2.2 : ZMod n) * p12
    have q2 : ∀ x, (c.2.2 : ZMod n) * eval a x = (dot c x : ℤ) * a 2 := by
      intro x; simp only [eval, dot]; push_cast
      linear_combination -(x.1 : ZMod n) * p02 - (x.2.1 : ZMod n) * p12
    -- one coordinate of `c` is not zero
    obtain ⟨k, z, hk, hkb, hz, hq⟩ : ∃ (k : ℤ) (z : ZMod n), k ≠ 0 ∧ |k| ≤ 27 ∧ z ≠ 0 ∧
        ∀ x, (k : ZMod n) * eval a x = (dot c x : ℤ) * z := by
      by_cases h0 : c.1 = 0
      · by_cases h1 : c.2.1 = 0
        · have h2 : c.2.2 ≠ 0 := fun h2 => hc (Prod.ext h0 (Prod.ext h1 h2))
          exact ⟨_, _, h2, b₃, ha2, q2⟩
        · exact ⟨_, _, h1, b₂, ha1, q1⟩
      · exact ⟨_, _, h0, b₁, ha0, q0⟩
    rcases plane_cover u hu v hv hc with ⟨d, hdm, hd0⟩ | ⟨l, hl, hlv⟩
    · refine absurd (cancel hk hkb ?_) (hd d hdm)
      rw [hq d, hcdef, hd0]; simp
    obtain ⟨hlA, hl'⟩ := List.mem_filter.mp hl
    obtain ⟨hlu, hlb⟩ := of_decide_eq_true hl'
    refine ⟨l, hlA, fun x hx => ?_⟩
    -- `l` is proportional to `c`
    simp only [dot] at hlu hlv
    have r01 : c.1 * l.2.1 = c.2.1 * l.1 := by
      rw [hcdef]; simp only [vecProd]
      linear_combination v.2.2 * hlu - u.2.2 * hlv
    have r02 : c.1 * l.2.2 = c.2.2 * l.1 := by
      rw [hcdef]; simp only [vecProd]
      linear_combination -v.2.1 * hlu + u.2.1 * hlv
    have r12 : c.2.1 * l.2.2 = c.2.2 * l.2.1 := by
      rw [hcdef]; simp only [vecProd]
      linear_combination v.1 * hlu - u.1 * hlv
    have t0 : c.1 * dot l x = dot c x * l.1 := by
      simp only [dot]; linear_combination x.2.1 * r01 + x.2.2 * r02
    have t1 : c.2.1 * dot l x = dot c x * l.2.1 := by
      simp only [dot]; linear_combination -x.1 * r01 + x.2.2 * r12
    have t2 : c.2.2 * dot l x = dot c x * l.2.2 := by
      simp only [dot]; linear_combination -x.1 * r02 - x.2.1 * r12
    constructor
    · intro hx0
      by_contra hne
      have key : ∀ (m w : ℤ) (y : ZMod n), m * dot l x = dot c x * w → m ≠ 0 → |m| ≤ 27 →
          (m : ZMod n) * eval a x = (dot c x : ℤ) * y → y = 0 := by
        intro m w y h₁ hm hmb h₂
        rw [hx0, mul_zero] at h₂
        have h₃ := congrArg (fun t : ℤ => (t : ZMod n) * y) h₁
        simp only [Int.cast_mul] at h₃
        refine cancel hm hmb (cancel hne (hlb x hx) ?_)
        linear_combination h₃ - (w : ZMod n) * h₂
      by_cases h0 : c.1 = 0
      · by_cases h1 : c.2.1 = 0
        · have h2 : c.2.2 ≠ 0 := fun h2 => hc (Prod.ext h0 (Prod.ext h1 h2))
          exact ha2 (key _ _ _ t2 h2 b₃ (q2 x))
        · exact ha1 (key _ _ _ t1 h1 b₂ (q1 x))
      · exact ha0 (key _ _ _ t0 h0 b₁ (q0 x))
    · intro hx0
      rw [hx0, mul_zero] at t0 t1 t2
      refine cancel hk hkb ?_
      have : dot c x = 0 := by
        by_contra hne
        have l0 : l.1 = 0 := (mul_eq_zero.mp t0.symm).resolve_left hne
        have l1 : l.2.1 = 0 := (mul_eq_zero.mp t1.symm).resolve_left hne
        have l2 : l.2.2 = 0 := (mul_eq_zero.mp t2.symm).resolve_left hne
        exact gaps_ne l hlA (Prod.ext l0 (Prod.ext l1 l2))
      rw [hq x, this]; simp
  by_cases hL : ∃ u ∈ halfRelations, eval a u = 0
  · -- one relation
    obtain ⟨u, hu, eu⟩ := hL
    have hu0 : u ≠ (0, 0, 0) := relations_ne u hu
    obtain ⟨b₁, b₂, b₃⟩ := (bounds u hu).1
    have par : ∀ x, vecProd u x = (0, 0, 0) → eval a x = 0 := by
      intro x hx
      have e1 : u.2.1 * x.2.2 - u.2.2 * x.2.1 = 0 := congrArg (fun v : Vec => v.1) hx
      have e2 : u.2.2 * x.1 - u.1 * x.2.2 = 0 := congrArg (fun v : Vec => v.2.1) hx
      have e3 : u.1 * x.2.1 - u.2.1 * x.1 = 0 := congrArg (fun v : Vec => v.2.2) hx
      have e1' := congrArg (Int.cast : ℤ → ZMod n) e1
      have e2' := congrArg (Int.cast : ℤ → ZMod n) e2
      have e3' := congrArg (Int.cast : ℤ → ZMod n) e3
      push_cast at e1' e2' e3'
      simp only [eval] at eu ⊢
      by_cases h0 : u.1 = 0
      · by_cases h1 : u.2.1 = 0
        · have h2 : u.2.2 ≠ 0 := fun h2 => hu0 (Prod.ext h0 (Prod.ext h1 h2))
          refine cancel h2 b₃ ?_
          linear_combination (x.2.2 : ZMod n) * eu + a 0 * e2' - a 1 * e1'
        · refine cancel h1 b₂ ?_
          linear_combination (x.2.1 : ZMod n) * eu - a 0 * e3' + a 2 * e1'
      · refine cancel h0 b₁ ?_
        linear_combination (x.1 : ZMod n) * eu + a 1 * e3' - a 2 * e2'
    rcases line_cover u hu with ⟨d, hdm, hd0⟩ | ⟨l, hlA, hlu, hl⟩
    · exact absurd (par d hd0) (hd d hdm)
    refine ⟨l, hlA, fun x hx => ⟨fun hx0 => ?_, fun hx0 => par x (hl x hx hx0)⟩⟩
    have hx' : vecProd u x = (0, 0, 0) := by
      by_contra hne
      exact hP ⟨u, hu, x, hx, hne, eu, hx0⟩
    have e1 : u.2.1 * x.2.2 - u.2.2 * x.2.1 = 0 := congrArg (fun v : Vec => v.1) hx'
    have e2 : u.2.2 * x.1 - u.1 * x.2.2 = 0 := congrArg (fun v : Vec => v.2.1) hx'
    have e3 : u.1 * x.2.1 - u.2.1 * x.1 = 0 := congrArg (fun v : Vec => v.2.2) hx'
    simp only [dot] at hlu ⊢
    by_cases h0 : u.1 = 0
    · by_cases h1 : u.2.1 = 0
      · have h2 : u.2.2 ≠ 0 := fun h2 => hu0 (Prod.ext h0 (Prod.ext h1 h2))
        refine (mul_eq_zero.mp ?_).resolve_left h2
        linear_combination x.2.2 * hlu + l.1 * e2 - l.2.1 * e1
      · refine (mul_eq_zero.mp ?_).resolve_left h1
        linear_combination x.2.1 * hlu - l.1 * e3 + l.2.2 * e1
    · refine (mul_eq_zero.mp ?_).resolve_left h0
      linear_combination x.1 * hlu + l.2.1 * e3 - l.2.2 * e2
  · -- no relation
    obtain ⟨l, hlA, hl⟩ := empty_cover
    exact ⟨l, hlA, fun x hx => ⟨fun h => absurd ⟨x, hx, h⟩ hL, fun h => absurd h (hl x hx)⟩⟩

/-- If the numbers from 1 to 27 are invertible, four notes satisfy the same equalities between sums
of three as one of the 26 integer chords, in some order. -/
theorem exists_sameSums (hU : ∀ k : ℤ, k ≠ 0 → |k| ≤ 27 → IsUnit (k : ZMod n))
    {s : Fin 4 → ZMod n} (hs : Function.Injective s) :
    ∃ W ∈ models, ∃ τ ∈ orders, SameSums s (W ∘ τ) := by
  have ne : ∀ i j : Fin 4, i ≠ j → s i - s j ≠ 0 := fun i j h => sub_ne_zero.mpr (hs.ne h)
  obtain ⟨l, hl, hrel⟩ := exists_model hU (fun i => s i - s 3) (by
    intro d hd
    simp only [differences, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [eval] <;> push_cast <;>
      intro h
    · exact ne 0 3 (by decide) (by linear_combination h)
    · exact ne 1 3 (by decide) (by linear_combination h)
    · exact ne 2 3 (by decide) (by linear_combination h)
    · exact ne 0 1 (by decide) (by linear_combination h)
    · exact ne 0 2 (by decide) (by linear_combination h)
    · exact ne 1 2 (by decide) (by linear_combination h))
  obtain ⟨W, hW, hl'⟩ := List.mem_flatMap.mp hl
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hl'
  refine ⟨W, hW, τ, hτ, fun i j k i' j' k' => ?_⟩
  set x := relation i j k i' j' k' with hx
  have h₁ : eval (fun i => s i - s 3) x = 0 ↔ dot (gaps W τ) x = 0 := by
    rcases relation_mem i j k i' j' k' with h | h | h
    · rw [← hx] at h; rw [h]; simp [eval, dot]
    · exact hrel x h
    · have := hrel (-x) h
      rwa [eval_neg, dot_neg, neg_eq_zero, neg_eq_zero] at this
  have h₂ := relation_sum (fun i => s i - s 3) (sub_self _) i j k i' j' k'
  have h₃ := relation_sum (fun i => (W (τ i) : ℤ) - W (τ 3)) (sub_self _) i j k i' j' k'
  rw [← hx] at h₂ h₃
  have h₄ : dot (gaps W τ) x = x.1 * ((W (τ 0) : ℤ) - W (τ 3)) + x.2.1 * ((W (τ 1) : ℤ) - W (τ 3))
      + x.2.2 * ((W (τ 2) : ℤ) - W (τ 3)) := by
    simp only [dot, gaps]; ring
  simp only [Int.cast_id] at h₃
  simp only [eval] at h₁
  rw [h₂, h₄, h₃] at h₁
  simp only [Function.comp]
  constructor
  · intro e
    have := h₁.mp (by linear_combination e)
    omega
  · intro e
    have := h₁.mpr (by omega)
    linear_combination this

/-- **Four notes on every number of degrees on which the numbers from 1 to 27 are invertible: two
chords with isomorphic nerves are affinely equivalent.** -/
theorem tetradNerveConverse_of_isUnit [NeZero n]
    (hU : ∀ k : ℤ, k ≠ 0 → |k| ≤ 27 → IsUnit (k : ZMod n)) : TetradNerveConverse n := by
  intro A B hA hB hAB
  obtain ⟨s, hs, rfl⟩ : ∃ s : Fin 4 → ZMod n, Function.Injective s ∧ univ.image s = A := by
    let f := A.equivFinOfCardEq hA
    refine ⟨fun i => (f.symm i : ZMod n), fun i j h => f.symm.injective (Subtype.ext h), ?_⟩
    ext x
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (f.symm i).2, fun hx => ⟨f ⟨x, hx⟩, by simp⟩⟩
  obtain ⟨W, hW, τ, hτ, hsum⟩ := exists_sameSums hU hs
  -- put the notes in the order of the integer chord
  let t : Equiv.Perm (Fin 4) := Equiv.ofBijective τ (orders_bijective τ hτ)
  have hs' : Function.Injective (s ∘ t.symm) := hs.comp t.symm.injective
  have himg : univ.image (s ∘ t.symm) = univ.image s := by
    rw [← image_image, image_univ_of_surjective t.symm.surjective]
  have hsum' : SameSums (s ∘ t.symm) W := by
    intro i j k i' j' k'
    have key : ∀ i, τ (t.symm i) = i := fun i => t.apply_symm_apply i
    have := hsum (t.symm i) (t.symm j) (t.symm k) (t.symm i') (t.symm j') (t.symm k')
    simpa only [Function.comp, key] using this
  have hper : Function.Injective fun x : ZMod n => (univ.image s).image (x - ·) :=
    injective_blocks_of_isUnit (by exact_mod_cast hU 4 (by norm_num) (by norm_num)) hA
  rcases models_check W hW with h | h
  · exact affineEquiv_of_nerveIso_pairRigid (hA.trans hB.symm)
      (himg ▸ pairRigid_of_check hs' hsum' h) hper hAB
  · exact affineEquiv_of_nerveIso_ringRigid (hA.trans hB.symm)
      (himg ▸ ringRigid_of_check hs' hsum' h) hper hAB

/-- **If no prime number up to 23 divides the number of degrees, the nerve determines every chord
of four notes** up to an affine map. -/
theorem tetradNerveConverse_of_primes [NeZero n] (h : ∀ q : ℕ, q.Prime → q ∣ n → 29 ≤ q) :
    TetradNerveConverse n := by
  refine tetradNerveConverse_of_isUnit fun k hk hkb => ?_
  rw [ZMod.isUnit_intCast_iff_isCoprime, Int.isCoprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨q, hq, hqn, hqk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hne
  have h₁ := h q hq (by simpa using hqn)
  have h₂ := Nat.le_of_dvd (Int.natAbs_pos.mpr hk) hqk
  rw [Int.abs_eq_natAbs] at hkb
  omega

end Uniform

/-! ### Thirteen degrees, and every prime -/

local instance : Fact (Nat.Prime 13) := ⟨by decide +kernel⟩

/-- On 13 degrees the chord `{0, 1, 3, 11}` passes the test on rings of six. -/
theorem ringRigid_thirteen : RingRigid ({0, 1, 3, 11} : Finset (ZMod 13)) := by
  let T : Finset (ZMod 13) := {0, 1, 3, 11}
  have h : ∀ s₁ ∈ T, ∀ s₂ ∈ T, ∀ s₃ ∈ T, ∀ s₄ ∈ T, ∀ s₅ ∈ T, s₁ ≠ s₂ ∧ s₂ ≠ s₃ ∧ s₃ ≠ s₄ ∧ s₄ ≠ s₅ ∧
      s₅ ≠ s₁ + s₃ + s₅ - s₂ - s₄ ∧ s₁ + s₃ + s₅ - s₂ - s₄ ≠ s₁ ∧ s₁ + s₃ + s₅ - s₂ - s₄ ∈ T ∧
      noteCount T 1 s₁ = noteCount T 1 s₄ ∧ noteCount T 1 s₂ = noteCount T 1 s₅ ∧
      noteCount T 1 s₃ = noteCount T 1 (s₁ + s₃ + s₅ - s₂ - s₄) ∧
      walks T 1 0 (s₁ - s₂) = walks T 1 0 (s₄ - s₅) ∧
      walks T 1 0 (s₂ - s₃) = walks T 1 0 (s₅ - (s₁ + s₃ + s₅ - s₂ - s₄)) ∧
      walks T 1 0 (s₃ - s₄) = walks T 1 0 (s₁ + s₃ + s₅ - s₂ - s₄ - s₁) → s₁ = s₄ := by
    decide +kernel
  intro s₁ h₁ s₂ h₂ s₃ h₃ s₄ h₄ s₅ h₅ s₆ h₆ n₁ n₂ n₃ n₄ n₅ n₆ hs k₁ k₂ k₃ w₁ w₂ w₃
  obtain rfl : s₆ = s₁ + s₃ + s₅ - s₂ - s₄ := by linear_combination -hs
  exact h s₁ h₁ s₂ h₂ s₃ h₃ s₄ h₄ s₅ h₅ ⟨n₁, n₂, n₃, n₄, n₅, n₆, h₆, k₁ 1, k₂ 1, k₃ 1, w₁ 1, w₂ 1,
    w₃ 1⟩

/-- On 13 degrees the nerve determines every chord of four notes up to an affine map. -/
theorem tetradNerveConverse_thirteen : TetradNerveConverse 13 := by
  have h : ∀ b c : ZMod 13, ({0, 1, b, c} : Finset (ZMod 13)).card = 4 →
      noSwap (2 ^ 17) (walkCodes {0, 1, b, c} (2 ^ 17) 4) 0 1 b c = true ∨
        (∃ u t : ZMod 13, u ≠ 0 ∧
          ({0, 1, b, c} : Finset (ZMod 13)).image (fun x => u * x + t) = {0, 1, 3, 11}) ∨
        ∃ u t : ZMod 13, u ≠ 0 ∧
          ({0, 1, b, c} : Finset (ZMod 13)).image (fun x => u * x + t) = {0, 1, 3, 9} := by
    decide +kernel
  -- a chord is determined by its nerve, or it is an image of `{0, 1, 3, 9}`
  have key : ∀ A : Finset (ZMod 13), A.card = 4 →
      (∀ B : Finset (ZMod 13), B.card = 4 → NerveIso A B → AffineEquiv A B) ∨
        AffineEquiv A {0, 1, 3, 9} := by
    intro A hA
    obtain ⟨b, c, hAD, hD⟩ := exists_affineEquiv_zero_one hA
    rcases h b c hD with h₁ | ⟨u, t, hu, hT⟩ | ⟨u, t, hu, hT⟩
    · refine .inl fun B hB hN => hAD.trans ?_
      exact affineEquiv_of_nerveIso_pairRigid (hD.trans hB.symm)
        (pairRigid_of_noSwap (by norm_num) _ 4 (by norm_num) hD h₁)
        (injective_blocks_of_prime (by norm_num) hD) (hAD.symm.nerveIso.trans hN)
    · have hAT : AffineEquiv A {0, 1, 3, 11} := hAD.trans ⟨u, u⁻¹, t, mul_inv_cancel₀ hu, hT⟩
      have hT4 : ({0, 1, 3, 11} : Finset (ZMod 13)).card = 4 := by decide +kernel
      refine .inl fun B hB hN => hAT.trans ?_
      exact affineEquiv_of_nerveIso_ringRigid (hT4.trans hB.symm) ringRigid_thirteen
        (injective_blocks_of_prime (by norm_num) hT4) (hAT.symm.nerveIso.trans hN)
    · exact .inr (hAD.trans ⟨u, u⁻¹, t, mul_inv_cancel₀ hu, hT⟩)
  intro A B hA hB hAB
  rcases key A hA with h₁ | h₁
  · exact h₁ B hB hAB
  rcases key B hB with h₂ | h₂
  · exact (h₂ A hA hAB.symm).symm
  · exact h₁.trans h₂.symm

/-- **On every prime number of degrees the nerve determines every chord of four notes** up to an
affine map. -/
theorem tetradNerveConverse_prime {p : ℕ} (hp : p.Prime) : TetradNerveConverse p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases h : 29 ≤ p
  · exact tetradNerveConverse_of_primes fun q hq hqp =>
      ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm ▸ h
  have small : p < 4 → TetradNerveConverse p := fun hlt A _ hA _ _ => by
    have := card_le_univ A
    rw [ZMod.card, hA] at this
    omega
  have hlt : p < 29 := not_le.mp h
  have cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 := by
    have : ∀ q < 29, q.Prime → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨
      q = 23 := by decide +kernel
    exact this p hlt hp
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by norm_num)
  · exact small (by norm_num)
  · exact tetradNerveConverse_five
  · exact tetradNerveConverse_seven
  · exact tetradNerveConverse_eleven
  · exact tetradNerveConverse_thirteen
  · exact tetradNerveConverse_seventeen
  · exact tetradNerveConverse_nineteen
  · exact tetradNerveConverse_twentyThree

end OrbitCover
