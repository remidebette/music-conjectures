module

public import MusicConjectures.Chords.RingRigidity
public import MusicConjectures.Chords.TetradFifth
public import MusicConjectures.Chords.TetradPatterns
public import MusicConjectures.Chords.TetradQuarter
public import MusicConjectures.Chords.TetradThirdLine
public import Mathlib.Tactic.NormNum.Prime

/-!
# Each pattern of a four-note chord is settled

`TetradPatterns` gives the 63 patterns of a chord of four notes: which sums of three notes are
equal. The numbers of walks of one and two steps between the notes depend on the pattern only, and
are counted on its model (`count₁`, `count₂`). This file proves that the nerve determines the chord
whatever its pattern (`settled_of_samePattern`): the model passes the test of `PairCounts`, or the
test of `RingRigidity`, or it has one of nine special forms (`patterns_check`), each settled by its
own theorem:

* a chord with a period;
* two notes half the note clock apart, or a third apart, that the numbers of walks recognise;
* the three thirds, three of the four quarters, a line of sevenths, two pairs of fifths;
* a third and two notes in line with it;
* an interval of order eight, which needs a number of degrees that 8 divides.

It is a step towards the theorem of H. Koike and I. Kovács ("Isomorphic tetravalent cyclic Haar
graphs", Ars Math. Contemp. 7 (2014), 215–235, arXiv:1212.3208, Theorem 1.1, p. 2), by another
proof.
-/

@[expose] public section

open Finset

namespace OrbitCover

/-! ### Walks counted on a model -/

/-- The walks of one step between the notes `i` and `j`, counted on a model. -/
def count₁ (W : ℕ × (Fin 4 → ℕ)) (i j : Fin 4) : ℕ :=
  ∑ a, ∑ b, if (W.2 b + W.2 j) % W.1 = (W.2 a + W.2 i) % W.1 then 1 else 0

/-- The walks of two steps between the notes `i` and `j`, counted on a model. -/
def count₂ (W : ℕ × (Fin 4 → ℕ)) (i j : Fin 4) : ℕ :=
  ∑ a, ∑ b, ∑ c, ∑ d,
    if (W.2 b + W.2 d + W.2 j) % W.1 = (W.2 a + W.2 c + W.2 i) % W.1 then 1 else 0

/-- No exchange of two notes keeps the numbers of walks. -/
def PairCheck (W : ℕ × (Fin 4 → ℕ)) : Prop :=
  ∀ i l j k : Fin 4, i ≠ l → i ≠ j → i ≠ k → l ≠ j → l ≠ k → j ≠ k →
    count₁ W i j = count₁ W i k → count₂ W i j = count₂ W i k →
      count₁ W l j = count₁ W l k → count₂ W l j ≠ count₂ W l k

/-- Opposite steps use the same note in the rings of six with equal numbers of walks. -/
def RingCheck (W : ℕ × (Fin 4 → ℕ)) : Prop :=
  ∀ a b c d e f : Fin 4, a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ f → f ≠ a → a ≠ d →
    (W.2 a + W.2 c + W.2 e) % W.1 = (W.2 b + W.2 d + W.2 f) % W.1 →
      count₁ W a b = count₁ W d e → count₁ W b c = count₁ W e f → count₁ W c d = count₁ W f a →
      count₂ W a b = count₂ W d e → count₂ W b c = count₂ W e f → count₂ W c d = count₂ W f a →
      (∑ t, count₂ W t a) = (∑ t, count₂ W t d) → (∑ t, count₂ W t b) = (∑ t, count₂ W t e) →
      (∑ t, count₂ W t c) ≠ ∑ t, count₂ W t f

instance (W : ℕ × (Fin 4 → ℕ)) : Decidable (PairCheck W) := by unfold PairCheck; infer_instance
instance (W : ℕ × (Fin 4 → ℕ)) : Decidable (RingCheck W) := by unfold RingCheck; infer_instance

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

theorem noteCount_two_eq (hs : Function.Injective s) (h : SamePattern s W) (i : Fin 4) :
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

theorem pairRigid_of_check (hs : Function.Injective s) (h : SamePattern s W) (hW : PairCheck W) :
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

theorem ringRigid_of_check (hs : Function.Injective s) (h : SamePattern s W) (hW : RingCheck W) :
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

/-! ### The special forms -/

/-- An equality between two sums of three notes of the model. -/
def Rel (W : ℕ × (Fin 4 → ℕ)) (i j k i' j' k' : Fin 4) : Prop :=
  (W.2 i + W.2 j + W.2 k) % W.1 = (W.2 i' + W.2 j' + W.2 k') % W.1

instance (W : ℕ × (Fin 4 → ℕ)) (i j k i' j' k' : Fin 4) : Decidable (Rel W i j k i' j' k') := by
  unfold Rel; infer_instance

/-- The numbers of walks tell the interval between the notes `0` and `1` from the others. -/
def Told (W : ℕ × (Fin 4 → ℕ)) : Prop :=
  ∀ i j, count₁ W i j = count₁ W 1 0 → count₂ W i j = count₂ W 1 0 →
    (i, j) = (1, 0) ∨ (i, j) = (0, 1)

/-- The pairs of notes that walks of one and two steps confuse with the notes `1` and `0`, in a
chord with a third and two notes in line with it. -/
def linePairs : List (Fin 4 × Fin 4) := [(1, 0), (0, 1), (0, 3), (3, 0), (1, 3), (3, 1)]

/-- The nine special forms, for the notes in this order. -/
def Special (W : ℕ × (Fin 4 → ℕ)) : Prop :=
  -- a period
  (Rel W 0 0 2 1 1 2 ∧ Rel W 2 2 0 3 3 0) ∨
  -- the three thirds
  (Rel W 0 0 0 1 1 1 ∧ Rel W 0 0 0 2 2 2) ∨
  -- three of the four quarters
  (Rel W 0 0 3 1 2 3 ∧ Rel W 1 1 0 2 2 0) ∨
  -- two pairs of fifths
  (Rel W 3 0 0 2 1 1 ∧ Rel W 3 3 1 2 2 0) ∨
  -- a line of sevenths
  (Rel W 1 1 1 2 0 0 ∧ Rel W 1 2 2 0 0 0) ∨
  -- an interval of order eight
  (Rel W 1 2 2 0 0 0 ∧ Rel W 1 1 1 0 2 2 ∧ ¬ Rel W 1 1 2 0 0 2) ∨
  -- a third and two notes in line with it
  (Rel W 1 1 1 0 0 0 ∧ Rel W 3 2 2 0 0 0 ∧ count₁ W 1 0 ≤ 2 ∧
    ∀ i j, (count₁ W i j = count₁ W 1 0 ∧ count₂ W i j = count₂ W 1 0) ↔ (i, j) ∈ linePairs) ∨
  -- two notes half the note clock apart
  (Rel W 0 0 2 1 1 2 ∧ Told W) ∨
  -- two notes a third apart
  (Rel W 1 1 1 0 0 0 ∧ Told W ∧ count₁ W 1 0 ≤ 2 ∧ ¬ Rel W 2 2 0 3 3 0 ∧ ¬ Rel W 2 2 2 3 3 3)

instance (W : ℕ × (Fin 4 → ℕ)) : Decidable (Told W) := by unfold Told; infer_instance
instance (W : ℕ × (Fin 4 → ℕ)) : Decidable (Special W) := by unfold Special; infer_instance

set_option maxRecDepth 100000 in
/-- **Each of the 63 models passes one of the checks.** -/
theorem patterns_check : ∀ W ∈ patterns,
    (∃ τ ∈ orders, Special (W.1, W.2 ∘ τ)) ∨ PairCheck W ∨ RingCheck W := by
  decide +kernel

/-! ### The special forms are settled -/

section Families

variable {n : ℕ}

theorem image_four (s : Fin 4 → ZMod n) : univ.image s = {s 0, s 1, s 2, s 3} := by
  ext x
  simp only [mem_image, mem_univ, true_and, Fin.exists_fin_succ, mem_insert, mem_singleton]
  simp [eq_comm]

/-- It is enough to settle the chord read from another degree. -/
theorem settled_of_translate {s : Fin 4 → ZMod n} (o : ZMod n)
    (h : Settled ({s 0 - o, s 1 - o, s 2 - o, s 3 - o} : Finset (ZMod n))) :
    Settled (univ.image s) := by
  refine Settled.of_affineEquiv ⟨1, 1, -o, one_mul 1, ?_⟩ h
  rw [image_four]
  simp only [image_insert, image_singleton, one_mul, ← sub_eq_add_neg]

/-- A prime number that kills a non-zero degree divides the number of degrees. -/
theorem dvd_of_mul_eq_zero {q : ℕ} (hq : q.Prime) {x : ZMod n} (h : (q : ZMod n) * x = 0)
    (hx : x ≠ 0) : q ∣ n := by
  by_contra hn
  have hu := (ZMod.isUnit_iff_coprime q n).mpr ((hq.coprime_iff_not_dvd).mpr hn)
  exact hx (hu.mul_right_eq_zero.mp h)

variable [NeZero n]

/-- A degree killed by `2 ^ (k + 1)` and not by `2 ^ k`. -/
theorem two_pow_dvd {k : ℕ} {x : ZMod n} (h₁ : (2 ^ k : ZMod n) * x ≠ 0)
    (h₂ : (2 ^ (k + 1) : ZMod n) * x = 0) : 2 ^ (k + 1) ∣ n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ho : addOrderOf x = 2 ^ (k + 1) := by
    refine addOrderOf_eq_prime_pow (p := 2) (n := k) ?_ ?_
    · rw [nsmul_eq_mul]; push_cast; exact h₁
    · rw [nsmul_eq_mul]; push_cast; exact h₂
  have := addOrderOf_dvd_card (x := x)
  rwa [ho, ZMod.card] at this

omit [NeZero n] in
/-- The multiples of a degree of prime order. -/
theorem exists_hom {q : ℕ} [hq : Fact q.Prime] {k : ZMod n} (hk : (q : ZMod n) * k = 0)
    (hk0 : k ≠ 0) : ∃ φ : ZMod q →+ ZMod n, Function.Injective φ ∧ (∀ a : ℕ, φ a = a * k) ∧
      ∀ x ∈ φ.range, (q : ZMod n) * x = 0 := by
  let φ : ZMod q →+ ZMod n := ZMod.lift q ⟨zmultiplesHom (ZMod n) k, by simpa using hk⟩
  have hφ : ∀ a : ℕ, φ a = a * k := fun a => by
    have := ZMod.lift_coe q ⟨zmultiplesHom (ZMod n) k, by simpa using hk⟩ (a : ℤ)
    simpa using this
  have hval : ∀ x, φ x = x.val * k := fun x => by
    rw [← hφ, ZMod.natCast_zmod_val]
  refine ⟨φ, (injective_iff_map_eq_zero φ).mpr fun x hx => ?_, hφ, ?_⟩
  · by_contra hx0
    rw [hval] at hx
    have ho : addOrderOf k = q := addOrderOf_eq_prime (by rw [nsmul_eq_mul]; exact hk) hk0
    have hd := addOrderOf_dvd_of_nsmul_eq_zero (x := k) (n := x.val) (by
      rw [nsmul_eq_mul]; exact hx)
    rw [ho] at hd
    exact hx0 ((ZMod.val_eq_zero x).mp (Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt x)))
  · rintro _ ⟨x, rfl⟩
    rw [hval]
    linear_combination (x.val : ZMod n) * hk

variable {s : Fin 4 → ZMod n} {W : ℕ × (Fin 4 → ℕ)}

omit [NeZero n] in
theorem FewNotes.of_first (k : ℕ) (hk : k ≠ 0) (hk' : k ≤ 27)
    (h : ∀ i, (k : ZMod n) * (s i - s 0) = 0) : FewNotes s :=
  ⟨k, hk, hk', fun i j => by linear_combination h i - h j⟩

/-- A degree with as many walks of one step as a difference of two notes is such a difference. -/
theorem exists_sub_of_walks (hs : Function.Injective s) {i j : Fin 4} {d : ZMod n}
    (h : walks (univ.image s) 1 0 d = walks (univ.image s) 1 0 (s i - s j)) :
    ∃ k l, d = s k - s l := by
  by_contra hd
  have h0 : walks (univ.image s) 1 0 d = 0 := by
    rw [walks_one, share_image hs]
    exact sum_eq_zero fun a _ => sum_eq_zero fun b _ => ite_eq_right fun e => hd ⟨b, a, e.symm⟩
  rw [h0, walks_one, share_image hs, eq_comm, sum_eq_zero_iff] at h
  have := sum_eq_zero_iff.mp (h j (mem_univ _)) i (mem_univ _)
  simp at this

/-- The check `Told`, read on the chord. -/
theorem Told.eq (hT : Told W) (hs : Function.Injective s) (h : SamePattern s W) {d : ZMod n}
    (hd : ∀ m, walks (univ.image s) m 0 d = walks (univ.image s) m 0 (s 1 - s 0)) :
    d = s 1 - s 0 ∨ d = s 0 - s 1 := by
  obtain ⟨i, j, rfl⟩ := exists_sub_of_walks hs (hd 1)
  have h₁ := hd 1
  have h₂ := hd 2
  rw [walks_one_eq hs h, walks_one_eq hs h] at h₁
  rw [walks_two_eq hs h, walks_two_eq hs h] at h₂
  rcases hT i j h₁ h₂ with e | e <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  · exact .inl rfl
  · exact .inr rfl

omit [NeZero n] in
theorem SamePattern.sub_const (h : SamePattern s W) (o : ZMod n) :
    SamePattern (fun i => s i - o) W := by
  intro i j k i' j' k'
  rw [← h i j k i' j' k']
  constructor <;> intro e <;> linear_combination e

omit [NeZero n] in
theorem SamePattern.neg (h : SamePattern s W) : SamePattern (fun i => -s i) W := by
  intro i j k i' j' k'
  rw [← h i j k i' j' k']
  constructor <;> intro e <;> linear_combination -e

omit [NeZero n] in
/-- It is enough to settle the opposite chord. -/
theorem settled_of_neg (h : Settled (univ.image fun i => -s i)) : Settled (univ.image s) := by
  refine Settled.of_affineEquiv ⟨-1, -1, 0, by ring, ?_⟩ h
  rw [image_image]
  refine image_congr fun i _ => ?_
  simp

omit [NeZero n] in
theorem FewNotes.of_neg (h : FewNotes fun i => -s i) : FewNotes s := by
  obtain ⟨k, h0, hk, h⟩ := h
  exact ⟨k, h0, hk, fun i j => by linear_combination -(h i j)⟩

omit [NeZero n] in
theorem FewNotes.of_sub (o : ZMod n) (h : FewNotes fun i => s i - o) : FewNotes s := by
  obtain ⟨k, h0, hk, h⟩ := h
  exact ⟨k, h0, hk, fun i j => by linear_combination h i j⟩

/-- A chord that a transposition leaves in place. -/
theorem settled_of_transposition (hs : Function.Injective s) {t : ZMod n} (ht : t ≠ 0)
    (h : ∀ i, ∃ j, s i + t = s j) : Settled (univ.image s) := by
  refine settled_of_period (by rw [card_image_of_injective _ hs]; rfl) fun hinj => ht ?_
  have hsub : (univ.image s).image (· + t) ⊆ univ.image s := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hy
    obtain ⟨j, hj⟩ := h i
    exact hj ▸ mem_image_of_mem s (mem_univ j)
  have heq := eq_of_subset_of_card_le hsub
    (card_image_of_injective _ (add_left_injective t)).ge
  refine hinj (a₁ := t) (a₂ := 0) ?_
  change (univ.image s).image (t - ·) = (univ.image s).image (0 - ·)
  conv_lhs => rw [← heq]
  rw [image_image]
  refine image_congr fun x _ => ?_
  simp only [Function.comp]; ring

theorem share_le (hs : Function.Injective s) (h : SamePattern s W) (hW : count₁ W 1 0 ≤ 2) :
    share (univ.image s) 0 (s 1 - s 0) ≤ 2 := by
  rw [← walks_one, walks_one_eq hs h]; exact hW

/-- Two notes half the note clock apart, that the numbers of walks recognise. -/
theorem settled_of_half (h8 : ¬ 8 ∣ n) (hs : Function.Injective s) (h : SamePattern s W)
    (hfew : ¬ FewNotes s) (h0 : s 0 = 0) (hr : Rel W 0 0 2 1 1 2) (hT : Told W) :
    Settled (univ.image s) := by
  have hcard : (univ.image s).card = 4 := by rw [card_image_of_injective _ hs]; rfl
  by_cases hper : Function.Injective fun x : ZMod n => (univ.image s).image (x - ·)
  swap
  · exact settled_of_period hcard hper
  have r := (h 0 0 2 1 1 2).mpr hr
  have n10 : s 1 ≠ 0 := h0 ▸ hs.ne (by decide)
  have d1 : 2 * s 1 = 0 := by rw [h0] at r; linear_combination -r
  obtain ⟨m, hm⟩ := dvd_of_mul_eq_zero Nat.prime_two (by exact_mod_cast d1) n10
  have e1 : s 1 = m := (eq_zero_or_half hm (by linear_combination d1)).resolve_left n10
  have hA : univ.image s = {0, (m : ZMod n), s 2, s 3} := by rw [image_four, h0, e1]
  have opp : s 0 - s 1 = s 1 - s 0 := by rw [h0]; linear_combination -d1
  have told : ∀ d : ZMod n, (∀ k, walks (univ.image s) k 0 d = walks (univ.image s) k 0 m) →
      d = m := by
    intro d hd
    have := hT.eq hs h (d := d) (by rw [h0, sub_zero, e1]; exact hd)
    rw [opp, or_self, h0, sub_zero, e1] at this
    exact this
  by_cases h4 : 4 * (s 3 - s 2) = 0
  swap
  · rw [hA] at hcard hper told ⊢
    exact fun B hB hN => affineEquiv_of_nerveIso_tetrad_half_walks hm h8 hcard hper told h4 hB hN
  -- the two other notes are a quarter apart
  have h2 : 2 * (s 3 - s 2) ≠ 0 := by
    intro h2
    have e : s 3 - s 2 = m := (eq_zero_or_half hm (by linear_combination h2)).resolve_left
      (sub_ne_zero.mpr (hs.ne (by decide)))
    have c₁ := walks_one_eq hs h 3 2
    have c₂ := walks_two_eq hs h 3 2
    have e' : s 3 - s 2 = s 1 - s 0 := by rw [e, e1, h0, sub_zero]
    rw [e', walks_one_eq hs h] at c₁
    rw [e', walks_two_eq hs h] at c₂
    rcases hT 3 2 c₁.symm c₂.symm with e | e <;> simp at e
  obtain ⟨k, hk⟩ : 2 ^ (1 + 1) ∣ n :=
    two_pow_dvd (k := 1) (by rw [pow_one]; exact h2) (by linear_combination h4)
  have hk4 : n = 4 * k := by omega
  have hmk : m = 2 * k := by omega
  have hodd : Odd k := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨j, hj⟩
    exact h8 ⟨j, by omega⟩
  have k4 := four_mul_quarter hk4
  have few8 : ∀ i, (i = 2 ∨ i = 3) → 8 * s i ≠ 0 := by
    intro i hi h'
    have both : 8 * s 2 = 0 ∧ 8 * s 3 = 0 := by
      rcases hi with rfl | rfl
      · exact ⟨h', by linear_combination h' + 2 * h4⟩
      · exact ⟨by linear_combination h' - 2 * h4, h'⟩
    refine hfew (FewNotes.of_first 8 (by norm_num) (by norm_num) fun i => ?_)
    rw [h0, sub_zero]
    push_cast
    fin_cases i
    · exact (by rw [h0, mul_zero] : 8 * s 0 = 0)
    · exact (by linear_combination 4 * d1 : 8 * s 1 = 0)
    · exact both.1
    · exact both.2
  rw [hA, hmk]
  push_cast
  rcases quarters hk4 h4 with e | e | e | e
  · exact absurd (by rw [e, mul_zero]) h2
  · rw [show s 3 = s 2 + k by linear_combination e]
    exact settled_half_and_quarter hk4 hodd (few8 2 (.inl rfl))
  · exact absurd (by rw [e]; linear_combination k4) h2
  · rw [show s 2 = s 3 + k by linear_combination -e - k4, swap_last]
    exact settled_half_and_quarter hk4 hodd (few8 3 (.inr rfl))

/-- Two notes a third apart, that the numbers of walks recognise. -/
theorem settled_of_third {t : ℕ} (hn : n = 3 * t) (hs : Function.Injective s)
    (h : SamePattern s W) (h0 : s 0 = 0) (h1 : s 1 = t) (hT : Told W) (hc : count₁ W 1 0 ≤ 2)
    (h₂ : ¬ Rel W 2 2 0 3 3 0) (h₃ : ¬ Rel W 2 2 2 3 3 3) : Settled (univ.image s) := by
  have hcard : (univ.image s).card = 4 := by rw [card_image_of_injective _ hs]; rfl
  by_cases hper : Function.Injective fun x : ZMod n => (univ.image s).image (x - ·)
  swap
  · exact settled_of_period hcard hper
  have t3 := three_mul_third hn
  have hA : univ.image s = {0, (t : ZMod n), s 2, s 3} := by rw [image_four, h0, h1]
  have hsh := share_le hs h hc
  rw [h0, sub_zero, h1] at hsh
  have told : ∀ d : ZMod n, (∀ k, walks (univ.image s) k 0 d = walks (univ.image s) k 0 t) →
      d = t ∨ d = 2 * t := by
    intro d hd
    rcases hT.eq hs h (d := d) (by rw [h0, sub_zero, h1]; exact hd) with e | e
    · exact .inl (by rw [e, h0, h1, sub_zero])
    · exact .inr (by rw [e, h0, h1]; linear_combination -t3)
  have n₂ : 2 * (s 3 - s 2) ≠ 0 := fun e => h₂ ((h 2 2 0 3 3 0).mp (by linear_combination -e))
  have n₃ : 3 * (s 3 - s 2) ≠ 0 := fun e => h₃ ((h 2 2 2 3 3 3).mp (by linear_combination -e))
  rw [hA] at hcard hper told hsh ⊢
  exact fun B hB hN => affineEquiv_of_nerveIso_thirdPair hn hcard hper hsh told n₂ n₃ hB hN

/-- A third, and two notes in line with it. -/
theorem settled_of_line {t : ℕ} (hn : n = 3 * t) (hs : Function.Injective s)
    (h : SamePattern s W) (hfew : ¬ FewNotes s) (h0 : s 0 = 0) (h1 : s 1 = t)
    (hr : Rel W 3 2 2 0 0 0) (hc : count₁ W 1 0 ≤ 2)
    (hP : ∀ i j, (count₁ W i j = count₁ W 1 0 ∧ count₂ W i j = count₂ W 1 0) ↔
      (i, j) ∈ linePairs) : Settled (univ.image s) := by
  have hcard : (univ.image s).card = 4 := by rw [card_image_of_injective _ hs]; rfl
  have t3 := three_mul_third hn
  have h3 : s 3 = -(2 * s 2) := by
    have := (h 3 2 2 0 0 0).mpr hr
    rw [h0] at this; linear_combination this
  have hA : univ.image s = {0, (t : ZMod n), s 2, -(2 * s 2)} := by rw [image_four, h0, h1, h3]
  have few : ∀ k : ℕ, k ≠ 0 → k ≤ 27 → (k : ZMod n) * t = 0 → (k : ZMod n) * s 2 ≠ 0 := by
    intro k hk hk' ht hx
    refine hfew (FewNotes.of_first k hk hk' fun i => ?_)
    rw [h0, sub_zero]
    fin_cases i
    · exact (by rw [h0, mul_zero] : (k : ZMod n) * s 0 = 0)
    · exact (by rw [h1, ht] : (k : ZMod n) * s 1 = 0)
    · exact hx
    · exact (by rw [h3]; linear_combination -2 * hx : (k : ZMod n) * s 3 = 0)
  have hsh := share_le hs h hc
  rw [h0, sub_zero, h1] at hsh
  have near : ∀ d, Near (univ.image s) t d ↔
      ∃ p ∈ nearCoeffs, d = (p.1 : ZMod n) * t + p.2 * s 2 := by
    have key : ∀ i j, Near (univ.image s) t (s i - s j) ↔ (i, j) ∈ linePairs := by
      intro i j
      rw [← hP, Near, show (t : ZMod n) = s 1 - s 0 by rw [h0, h1, sub_zero], walks_one_eq hs h,
        walks_one_eq hs h, walks_two_eq hs h, walks_two_eq hs h]
    intro d
    constructor
    · intro hd
      obtain ⟨i, j, rfl⟩ := exists_sub_of_walks hs (i := 1) (j := 0) (d := d)
        (by rw [h0, h1, sub_zero]; exact hd.1)
      have := (key i j).mp hd
      simp only [linePairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(1, 0), by decide, by rw [h0, h1]; push_cast; ring⟩
      · exact ⟨(-1, 0), by decide, by rw [h0, h1]; push_cast; ring⟩
      · exact ⟨(0, 2), by decide, by rw [h0, h3]; push_cast; ring⟩
      · exact ⟨(0, -2), by decide, by rw [h0, h3]; push_cast; ring⟩
      · exact ⟨(1, 2), by decide, by rw [h1, h3]; push_cast; ring⟩
      · exact ⟨(-1, -2), by decide, by rw [h1, h3]; push_cast; ring⟩
    · rintro ⟨p, hp, rfl⟩
      simp only [nearCoeffs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · convert (key 1 0).mpr (by decide) using 1; rw [h0, h1]; push_cast; ring
      · convert (key 0 1).mpr (by decide) using 1; rw [h0, h1]; push_cast; ring
      · convert (key 0 3).mpr (by decide) using 1; rw [h0, h3]; push_cast; ring
      · convert (key 3 0).mpr (by decide) using 1; rw [h0, h3]; push_cast; ring
      · convert (key 1 3).mpr (by decide) using 1; rw [h1, h3]; push_cast; ring
      · convert (key 3 1).mpr (by decide) using 1; rw [h1, h3]; push_cast; ring
  have x12 : 12 * s 2 ≠ 0 := by
    have := few 12 (by norm_num) (by norm_num) (by push_cast; linear_combination 4 * t3)
    exact_mod_cast this
  have x18 : 18 * s 2 ≠ 0 := by
    have := few 18 (by norm_num) (by norm_num) (by push_cast; linear_combination 6 * t3)
    exact_mod_cast this
  rw [hA] at hcard hsh near ⊢
  exact settled_third_line hn x12 x18 hcard hsh near

/-- **A chord whose pattern has one of the special forms is settled**, when the number of degrees is
not a multiple of 8 and the intervals are not all killed by a number up to 27. -/
theorem settled_of_special (h8 : ¬ 8 ∣ n) (hs : Function.Injective s) (h : SamePattern s W)
    (hfew : ¬ FewNotes s) (hW : Special W) : Settled (univ.image s) := by
  -- read the chord from its first note
  wlog h0 : s 0 = 0 generalizing s
  · have := this (s := fun i => s i - s 0) (fun i j e => hs (sub_left_injective e))
      (h.sub_const _) (fun hf => hfew (hf.of_sub _)) (sub_self _)
    rw [image_four] at this
    exact settled_of_translate _ this
  have n10 : s 1 ≠ 0 := h0 ▸ hs.ne (by decide)
  -- if the first interval has order three, it is a third, for the chord or its opposite
  have third : Rel W 1 1 1 0 0 0 → (∀ {s : Fin 4 → ZMod n} {t : ℕ}, n = 3 * t →
      Function.Injective s → SamePattern s W → ¬ FewNotes s → s 0 = 0 → s 1 = t →
      Settled (univ.image s)) → Settled (univ.image s) := by
    intro hr H
    have r : 3 * s 1 = 0 := by
      have := (h 1 1 1 0 0 0).mpr hr
      rw [h0] at this; linear_combination this
    obtain ⟨t, ht⟩ := dvd_of_mul_eq_zero Nat.prime_three (by exact_mod_cast r) n10
    rcases (eq_third ht r).resolve_left n10 with e | e
    · exact H ht hs h hfew h0 e
    · exact settled_of_neg (H ht (fun i j e => hs (neg_injective e)) h.neg
        (fun hf => hfew hf.of_neg) (by simp [h0])
        (by rw [e]; linear_combination -three_mul_third ht))
  -- an element killed by `k` in all four notes
  have few : ∀ k : ℕ, k ≠ 0 → k ≤ 27 → (k : ZMod n) * s 1 = 0 → (k : ZMod n) * s 2 = 0 →
      (k : ZMod n) * s 3 = 0 → False := by
    intro k hk hk' h₁ h₂ h₃
    refine hfew (FewNotes.of_first k hk hk' fun i => ?_)
    rw [h0, sub_zero]
    fin_cases i
    · exact (by rw [h0, mul_zero] : (k : ZMod n) * s 0 = 0)
    · exact h₁
    · exact h₂
    · exact h₃
  rcases hW with ⟨r₁, r₂⟩ | ⟨r₁, r₂⟩ | ⟨r₁, r₂⟩ | ⟨r₁, r₂⟩ | ⟨r₁, r₂⟩ | ⟨r₁, r₂, r₃⟩ |
    ⟨r₁, r₂, hc, hP⟩ | ⟨r₁, hT⟩ | ⟨r₁, hT, hc, r₂, r₃⟩
  · -- a period
    have e₁ := (h 0 0 2 1 1 2).mpr r₁
    have e₂ := (h 2 2 0 3 3 0).mpr r₂
    rw [h0] at e₁
    have d₁ : 2 * s 1 = 0 := by linear_combination -e₁
    have e : s 3 - s 2 = s 1 := eq_of_double_eq_zero (by linear_combination -e₂) d₁
      (sub_ne_zero.mpr (hs.ne (by decide))) n10
    refine settled_of_transposition hs n10 fun i => ?_
    fin_cases i
    · exact ⟨1, (by rw [h0, zero_add] : s 0 + s 1 = s 1)⟩
    · exact ⟨0, (by rw [h0]; linear_combination d₁ : s 1 + s 1 = s 0)⟩
    · exact ⟨3, (by linear_combination -e : s 2 + s 1 = s 3)⟩
    · exact ⟨2, (by linear_combination d₁ + e : s 3 + s 1 = s 2)⟩
  · -- the three thirds
    have e₁ : 3 * s 1 = 0 := by
      have := (h 0 0 0 1 1 1).mpr r₁; rw [h0] at this; linear_combination -this
    have e₂ : 3 * s 2 = 0 := by
      have := (h 0 0 0 2 2 2).mpr r₂; rw [h0] at this; linear_combination -this
    obtain ⟨t, ht⟩ := dvd_of_mul_eq_zero Nat.prime_three (by exact_mod_cast e₁) n10
    have h3 : 3 * s 3 ≠ 0 := fun e₃ => few 3 (by norm_num) (by norm_num) (by exact_mod_cast e₁)
      (by exact_mod_cast e₂) (by exact_mod_cast e₃)
    have n20 : s 2 ≠ 0 := h0 ▸ hs.ne (by decide)
    have n12 : s 1 ≠ s 2 := hs.ne (by decide)
    have := settled_triangle ht h3
    rw [image_four, h0]
    rcases (eq_third ht e₁).resolve_left n10 with a | a <;>
      rcases (eq_third ht e₂).resolve_left n20 with b | b
    · exact absurd (a.trans b.symm) n12
    · rw [a, b]; exact this
    · rw [a, b, insert_comm (2 * (t : ZMod n))]; exact this
    · exact absurd (a.trans b.symm) n12
  · -- three of the four quarters
    have e₁ : s 2 = -s 1 := by
      have := (h 0 0 3 1 2 3).mpr r₁; rw [h0] at this; linear_combination -this
    have e₂ := (h 1 1 0 2 2 0).mpr r₂
    have d₄ : 4 * s 1 = 0 := by rw [e₁] at e₂; linear_combination e₂
    have d₂ : 2 * s 1 ≠ 0 := fun e => hs.ne (show (1 : Fin 4) ≠ 2 by decide)
      (by rw [e₁]; linear_combination e)
    obtain ⟨k, hk⟩ : 2 ^ (1 + 1) ∣ n :=
      two_pow_dvd (k := 1) (by rw [pow_one]; exact d₂) (by linear_combination d₄)
    have hk4 : n = 4 * k := by omega
    have k4 := four_mul_quarter hk4
    have h3 : 8 * (s 3 + 2 * k) ≠ 0 := fun e => few 8 (by norm_num) (by norm_num)
      (by push_cast; linear_combination 2 * d₄)
      (by push_cast; rw [e₁]; linear_combination -2 * d₄)
      (by push_cast; linear_combination e - 4 * k4)
    refine settled_of_translate (-(2 * (k : ZMod n))) ?_
    have := settled_three_quarters hk4 h3
    rcases quarters hk4 d₄ with a | a | a | a
    · exact absurd a n10
    · rw [show s 0 - -(2 * (k : ZMod n)) = 2 * k by rw [h0]; ring,
        show s 1 - -(2 * (k : ZMod n)) = 3 * k by rw [a]; ring,
        show s 2 - -(2 * (k : ZMod n)) = k by rw [e₁, a]; ring, sub_neg_eq_add]
      convert this using 1
      ext x; simp only [mem_insert, mem_singleton]; tauto
    · exact absurd (by rw [a]; linear_combination k4) d₂
    · rw [show s 0 - -(2 * (k : ZMod n)) = 2 * k by rw [h0]; ring,
        show s 1 - -(2 * (k : ZMod n)) = k by rw [a]; linear_combination k4,
        show s 2 - -(2 * (k : ZMod n)) = 3 * k by rw [e₁, a]; linear_combination -k4,
        sub_neg_eq_add]
      convert this using 1
      ext x; simp only [mem_insert, mem_singleton]; tauto
  · -- two pairs of fifths
    have e₁ := (h 3 0 0 2 1 1).mpr r₁
    have e₂ := (h 3 3 1 2 2 0).mpr r₂
    rw [h0] at e₁ e₂
    have d₅ : 5 * s 1 = 0 := by linear_combination e₂ - 2 * e₁
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    obtain ⟨φ, hφ, hφk, hrange⟩ := exists_hom (q := 5) (by exact_mod_cast d₅) n10
    have p1 : φ 1 = s 1 := by have := hφk 1; push_cast at this; rw [this, one_mul]
    have p2 : φ 2 = 2 * s 1 := by have := hφk 2; push_cast at this; exact this
    have e₃ : s 3 = s 2 + φ 2 := by rw [p2]; linear_combination e₁
    rw [image_four, h0, e₃, ← p1]
    refine settled_fifth φ hφ (fun hm => ?_) fun hm => ?_
    · have := hrange _ hm
      push_cast at this
      exact few 10 (by norm_num) (by norm_num) (by push_cast; linear_combination 2 * d₅)
        (by push_cast; linear_combination this)
        (by push_cast; rw [e₃, p2]; linear_combination this + 4 * d₅)
    · have := hrange _ hm
      push_cast at this
      exact few 15 (by norm_num) (by norm_num) (by push_cast; linear_combination 3 * d₅)
        (by push_cast; linear_combination this)
        (by push_cast; rw [e₃, p2]; linear_combination this + 6 * d₅)
  · -- a line of sevenths
    have e₁ := (h 1 1 1 2 0 0).mpr r₁
    have e₂ := (h 1 2 2 0 0 0).mpr r₂
    rw [h0] at e₁ e₂
    have d₇ : 7 * s 1 = 0 := by linear_combination e₂ + 2 * e₁
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    obtain ⟨φ, hφ, hφk, hrange⟩ := exists_hom (q := 7) (by exact_mod_cast d₇) n10
    have p1 : φ 1 = s 1 := by have := hφk 1; push_cast at this; rw [this, one_mul]
    have p3 : φ 3 = 3 * s 1 := by have := hφk 3; push_cast at this; exact this
    have e₃ : s 2 = φ 3 := by rw [p3]; linear_combination -e₁
    rw [image_four, h0, e₃, ← p1]
    refine settled_seventh φ hφ (fun hm => ?_) fun hm => ?_
    · have := hrange _ hm
      push_cast at this
      exact few 14 (by norm_num) (by norm_num) (by push_cast; linear_combination 2 * d₇)
        (by push_cast; rw [e₃, p3]; linear_combination 6 * d₇)
        (by push_cast; linear_combination this)
    · have := hrange _ hm
      push_cast at this
      exact few 21 (by norm_num) (by norm_num) (by push_cast; linear_combination 3 * d₇)
        (by push_cast; rw [e₃, p3]; linear_combination 9 * d₇)
        (by push_cast; linear_combination this)
  · -- an interval of order eight
    have e₁ := (h 1 2 2 0 0 0).mpr r₁
    have e₂ := (h 1 1 1 0 2 2).mpr r₂
    rw [h0] at e₁ e₂
    refine absurd (two_pow_dvd (k := 2) (x := s 2) (fun e => r₃ ((h 1 1 2 0 0 2).mp ?_)) ?_) h8
    · rw [h0]; linear_combination 2 * e₁ - e
    · linear_combination 3 * e₁ - e₂
  · -- a third and two notes in line with it
    exact third r₁ fun ht hs h hfew h0 h1 => settled_of_line ht hs h hfew h0 h1 r₂ hc hP
  · exact settled_of_half h8 hs h hfew h0 r₁ hT
  · exact third r₁ fun ht hs h _ h0 h1 => settled_of_third ht hs h h0 h1 hT hc r₂ r₃

/-- **A chord with the pattern of one of the 63 models is settled**, when the number of degrees is
not a multiple of 8 and the intervals are not all killed by a number up to 27. -/
theorem settled_of_samePattern (h8 : ¬ 8 ∣ n) (hs : Function.Injective s) (hfew : ¬ FewNotes s)
    (hW : W ∈ patterns) (h : SamePattern s W) : Settled (univ.image s) := by
  have hcard : (univ.image s).card = 4 := by rw [card_image_of_injective _ hs]; rfl
  by_cases hper : Function.Injective fun x : ZMod n => (univ.image s).image (x - ·)
  swap
  · exact settled_of_period hcard hper
  rcases patterns_check W hW with ⟨τ, hτ, hS⟩ | hP | hR
  · have bij := orders_bijective τ hτ
    have := settled_of_special h8 (s := s ∘ τ) (hs.comp bij.1)
      (fun i j k i' j' k' => by
        simpa only [Function.comp] using h (τ i) (τ j) (τ k) (τ i') (τ j') (τ k'))
      (fun hf => hfew (hf.of_comp bij.2)) hS
    rwa [← image_image, image_univ_of_surjective bij.2] at this
  · exact fun B hB hN => affineEquiv_of_nerveIso_pairRigid (hcard.trans hB.symm)
      (pairRigid_of_check hs h hP) hper hN
  · exact fun B hB hN => affineEquiv_of_nerveIso_ringRigid (hcard.trans hB.symm)
      (ringRigid_of_check hs h hR) hper hN

end Families

end OrbitCover
