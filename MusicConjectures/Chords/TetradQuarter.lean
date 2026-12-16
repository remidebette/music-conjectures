module

public import MusicConjectures.Chords.CoverLayers
public import MusicConjectures.Chords.TetradHalf

/-!
# Four-note chords built on the quarters of the note clock

Let `n = 4 * k`. Two families of chords of four notes are determined by the nerve of their cover up
to an affine map, for every such `n`:

* `settled_three_quarters` : three quarters of the note clock and one more note `s`, when
  `8 * s ≠ 0`. It is a case of `affineEquiv_of_nerveIso_punctured`, on a subgroup without its zero
  and one more note, for chords of any size.
* `settled_half_and_quarter` : two notes half the note clock apart and two notes a quarter apart,
  when `k` is odd and `8 * b ≠ 0`.

These are cases of the theorem of H. Koike and I. Kovács ("Isomorphic tetravalent cyclic Haar
graphs", Ars Math. Contemp. 7 (2014), 215–235, arXiv:1212.3208, Theorem 1.1, p. 2), by another
proof: a nerve isomorphism keeps the layers of the cover (`CoverLayers.lean`).
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n : ℕ} [NeZero n]

section Punctured

/-- **A subgroup of the note clock without its zero, and one more note.** Such a chord is determined
by the nerve of its cover up to an affine map, when the subgroup has at least four elements and does
not contain the double of the other note. There is no condition on the number of degrees, nor on
the number of notes. -/
theorem affineEquiv_of_nerveIso_punctured (H : AddSubgroup (ZMod n)) (hH : 4 ≤ Nat.card H)
    {s : ZMod n} (hs : 2 * s ∉ H) {A B : Finset (ZMod n)}
    (hA : ∀ a, a ∈ A ↔ (a ∈ H ∧ a ≠ 0) ∨ a = s) (hAB : A.card = B.card) (hN : NerveIso A B) :
    AffineEquiv A B := by
  classical
  have hs' : s ∉ H := fun h => hs (by rw [two_mul]; exact add_mem h h)
  have more : ∀ t : Finset (ZMod n), t.card ≤ 3 → ∃ a ∈ H, a ∉ t := by
    intro t ht
    by_contra hne
    push Not at hne
    have h₁ : (H : Set (ZMod n)).ncard ≤ (t : Set (ZMod n)).ncard :=
      Set.ncard_le_ncard (fun z hz => hne z hz) t.finite_toSet
    rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq] at h₁
    exact absurd (hH.trans (h₁.trans ht)) (by norm_num)
  have twice : ∀ d, Twice A d ↔ d ∈ H := by
    intro d
    constructor
    · rintro ⟨a, ha, a', ha', hne, h₁, h₂⟩
      rw [hA] at ha ha' h₁ h₂
      by_contra hd
      have up : ∀ {c}, c ∈ H → c + d ∈ H → False := fun hc h => hd (by simpa using sub_mem h hc)
      rcases ha with ⟨ha, -⟩ | rfl <;> rcases ha' with ⟨ha', -⟩ | rfl
      · rcases h₁ with ⟨h₁, -⟩ | h₁
        · exact up ha h₁
        · rcases h₂ with ⟨h₂, -⟩ | h₂
          · exact up ha' h₂
          · exact hne (by linear_combination h₁ - h₂)
      · rcases h₁ with ⟨h₁, -⟩ | h₁
        · exact up ha h₁
        · rcases h₂ with ⟨h₂, -⟩ | h₂
          · exact hs (by convert add_mem ha h₂ using 1; linear_combination -h₁)
          · exact hd (by rw [show d = 0 by linear_combination h₂]; exact zero_mem _)
      · rcases h₂ with ⟨h₂, -⟩ | h₂
        · exact up ha' h₂
        · rcases h₁ with ⟨h₁, -⟩ | h₁
          · exact hs (by convert add_mem ha' h₁ using 1; linear_combination -h₂)
          · exact hd (by rw [show d = 0 by linear_combination h₁]; exact zero_mem _)
      · exact hne rfl
    · intro hd
      obtain ⟨a, ha, hat⟩ := more {0, -d} (card_le_two.trans (by norm_num))
      obtain ⟨a', ha', hat'⟩ := more {0, -d, a} card_le_three
      simp only [mem_insert, mem_singleton, not_or] at hat hat'
      exact ⟨a, (hA a).mpr (.inl ⟨ha, hat.1⟩), a', (hA a').mpr (.inl ⟨ha', hat'.1⟩),
        Ne.symm hat'.2.2, (hA _).mpr (.inl ⟨add_mem ha hd, fun h => hat.2 (by
          linear_combination h)⟩), (hA _).mpr (.inl ⟨add_mem ha' hd, fun h => hat'.2.1 (by
          linear_combination h)⟩)⟩
  have hper : Function.Injective fun x : ZMod n => A.image (x - ·) := by
    intro x x' hxx
    have shift : ∀ a ∈ A, a + (x' - x) ∈ A := by
      intro a ha
      have : x - a ∈ A.image (x' - ·) := by
        rw [← show A.image (x - ·) = A.image (x' - ·) from hxx]; exact mem_image_of_mem _ ha
      obtain ⟨c, hc, hce⟩ := mem_image.mp this
      rwa [show a + (x' - x) = c by linear_combination hce]
    obtain ⟨a, ha, hat⟩ := more {0} (by simp)
    obtain ⟨a', ha', hat'⟩ := more {0, a} (card_le_two.trans (by norm_num))
    simp only [mem_insert, mem_singleton, not_or] at hat hat'
    have hd : x' - x ∈ H := (twice _).mp ⟨a, (hA a).mpr (.inl ⟨ha, hat⟩), a',
      (hA a').mpr (.inl ⟨ha', hat'.1⟩), Ne.symm hat'.2, shift _ ((hA a).mpr (.inl ⟨ha, hat⟩)),
      shift _ ((hA a').mpr (.inl ⟨ha', hat'.1⟩))⟩
    rcases (hA _).mp (shift s ((hA s).mpr (.inr rfl))) with ⟨h, -⟩ | h
    · exact absurd (by simpa using sub_mem h hd) hs'
    · linear_combination -h
  obtain ⟨e, he⟩ := hN
  choose Y hY using blocks_of_nerveIso hAB e he
  have hinj := rename_injective hper hY
  have hcl := sub_mem_iff_of_twice H twice hinj hY
  have hsurj := Finite.injective_iff_surjective.mp hinj
  have ms : s ∈ A := (hA s).mpr (.inr rfl)
  -- the second chord, seen from a degree `y`
  have mem : ∀ y b, b ∈ B ↔
      (b - (Y y - e y) ∈ H ∧ b ≠ Y y - e y) ∨ b = Y (y + s) - e y := by
    intro y b
    rw [← link hAB hinj hY y, mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases (hA a).mp ha with ⟨h, h0⟩ | rfl
      · refine .inl ⟨?_, fun h' => h0 ?_⟩
        · convert (hcl y (y + a)).mpr (by simpa using h) using 1; ring
        · simpa using hinj (sub_left_injective h')
      · exact .inr rfl
    · rintro (⟨h, h0⟩ | rfl)
      · obtain ⟨z, hz⟩ := hsurj (b + e y)
        have hb : b = Y z - e y := by rw [hz, add_sub_cancel_right]
        subst hb
        refine ⟨z - y, (hA _).mpr (.inl ⟨(hcl y z).mp ?_, fun h' => h0 ?_⟩), ?_⟩
        · convert h using 1; ring
        · rw [sub_eq_zero.mp h']
        · simp
      · exact ⟨s, ms, rfl⟩
  have out : ∀ y, Y (y + s) - Y y ∉ H := fun y h => hs' (by simpa using (hcl y (y + s)).mp h)
  -- the missing note of the class is the same from every degree
  have miss : ∀ y, Y y - e y = Y 0 - e 0 := by
    intro y
    set m := Y y - e y with hm
    set m₀ := Y 0 - e 0 with hm₀
    have hmm : m₀ - m ∈ H := by
      by_contra hne
      obtain ⟨a, ha, hat⟩ := more {0} (by simp)
      obtain ⟨a', ha', hat'⟩ := more {0, a} (card_le_two.trans (by norm_num))
      simp only [mem_insert, mem_singleton, not_or] at hat hat'
      have key : ∀ c ∈ H, c ≠ 0 → m₀ + c = Y (y + s) - e y := by
        intro c hc hc0
        have : m₀ + c ∈ B := (mem 0 _).mpr (.inl ⟨by simpa [← hm₀] using hc, by simpa [← hm₀]⟩)
        refine ((mem y _).mp this).resolve_left fun h => hne ?_
        convert sub_mem h.1 hc using 1; ring
      exact hat'.2 (by linear_combination key a' ha' hat'.1 - key a ha hat)
    by_contra hne
    have h₁ : m₀ ∈ B := (mem y _).mpr (.inl ⟨hmm, fun h => hne h.symm⟩)
    rcases (mem 0 _).mp h₁ with ⟨-, h⟩ | h
    · exact h rfl
    · refine out 0 ?_
      rw [show Y (0 + s) - Y 0 = 0 by linear_combination -h + hm₀]
      exact zero_mem _
  have step : ∀ y, Y (y + s) = Y y + (Y s - Y 0) := by
    intro y
    have h₁ : Y (y + s) - e y ∈ B := (mem y _).mpr (.inr rfl)
    rcases (mem 0 _).mp h₁ with ⟨h, -⟩ | h
    · refine absurd ?_ (out y)
      convert h using 1; linear_combination -miss y
    · rw [zero_add] at h
      linear_combination h - miss y
  set s' := Y s - Y 0 with hs'def
  let Yp : Equiv.Perm (ZMod n) := Equiv.ofBijective Y ⟨hinj, hsurj⟩
  have le₁ : addOrderOf s ≤ addOrderOf s' := addOrderOf_le_of_steps Y hinj s s' fun x => by
    rw [step, add_sub_cancel_left]; exact AddSubgroup.mem_zmultiples _
  have le₂ : addOrderOf s' ≤ addOrderOf s :=
    addOrderOf_le_of_steps Yp.symm Yp.symm.injective s' s fun x => by
      obtain ⟨z, rfl⟩ := Yp.surjective x
      have : Yp z + s' = Yp (z + s) := (step z).symm
      rw [this, Equiv.symm_apply_apply, Equiv.symm_apply_apply, add_sub_cancel_left]
      exact AddSubgroup.mem_zmultiples _
  obtain ⟨u, v, huv, hus⟩ := exists_unit_mul_eq s s' (fun k => by
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← addOrderOf_dvd_iff_nsmul_eq_zero,
      ← addOrderOf_dvd_iff_nsmul_eq_zero, le_antisymm le₁ le₂])
  have huinj : Function.Injective fun x => u * x + (Y 0 - e 0) := fun x x' h => by
    linear_combination v * h - (x - x') * huv
  refine ⟨u, v, Y 0 - e 0, huv, eq_of_subset_of_card_le (fun b hb => ?_) ?_⟩
  · obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    rcases (hA a).mp ha with ⟨h, h0⟩ | rfl
    · refine (mem 0 _).mpr (.inl ⟨?_, fun h' => h0 ?_⟩)
      · rw [add_sub_cancel_right, ← ZMod.natCast_zmod_val u, ← nsmul_eq_mul]
        exact nsmul_mem h _
      · linear_combination v * h' - a * huv
    · refine (mem 0 _).mpr (.inr ?_)
      rw [zero_add]; linear_combination hus + hs'def
  · rw [card_image_of_injective _ huinj, hAB]

end Punctured

section Quarter

variable {k : ℕ}

omit [NeZero n] in
theorem four_mul_quarter (hn : n = 4 * k) : 4 * (k : ZMod n) = 0 := by
  have : ((4 * k : ℕ) : ZMod n) = 0 := by rw [← hn]; exact ZMod.natCast_self n
  simpa using this

theorem two_mul_quarter_ne_zero (hn : n = 4 * k) : 2 * (k : ZMod n) ≠ 0 := by
  have := half_ne_zero (n := n) (h := 2 * k) (by omega)
  simpa using this

theorem eq_zero_or_two_mul_quarter (hn : n = 4 * k) {x : ZMod n} (hx : 2 * x = 0) :
    x = 0 ∨ x = 2 * k := by
  have := eq_zero_or_half (n := n) (h := 2 * k) (by omega) (x := x) (by linear_combination hx)
  simpa using this

/-- The four quarters. -/
theorem quarters (hn : n = 4 * k) {x : ZMod n} (hx : 4 * x = 0) :
    x = 0 ∨ x = k ∨ x = 2 * k ∨ x = 3 * k := by
  rcases eq_zero_or_two_mul_quarter hn (x := 2 * x) (by linear_combination hx) with h | h
  · rcases eq_zero_or_two_mul_quarter hn h with h | h
    · exact .inl h
    · exact .inr (.inr (.inl h))
  · rcases eq_zero_or_two_mul_quarter hn (x := x - k) (by linear_combination h) with h | h
    · exact .inr (.inl (by linear_combination h))
    · exact .inr (.inr (.inr (by linear_combination h)))

/-- The indices killed by 4. -/
def killedByFour (n : ℕ) : AddSubgroup (ZMod n) := (AddMonoidHom.mulLeft (4 : ZMod n)).ker

/-- The indices killed by 2. -/
def killedByTwo (n : ℕ) : AddSubgroup (ZMod n) := (AddMonoidHom.mulLeft (2 : ZMod n)).ker

omit [NeZero n] in
theorem mem_killedByFour {x : ZMod n} : x ∈ killedByFour n ↔ 4 * x = 0 := Iff.rfl

omit [NeZero n] in
theorem mem_killedByTwo {x : ZMod n} : x ∈ killedByTwo n ↔ 2 * x = 0 := Iff.rfl

theorem card_quarters (hn : n = 4 * k) :
    ({0, (k : ZMod n), 2 * (k : ZMod n), 3 * (k : ZMod n)} : Finset (ZMod n)).card = 4 := by
  have k4 := four_mul_quarter hn
  have k2 := two_mul_quarter_ne_zero hn
  have k1 : (k : ZMod n) ≠ 0 := fun h => k2 (by rw [h, mul_zero])
  have k3 : 3 * (k : ZMod n) ≠ 0 := fun h => k1 (by linear_combination k4 - h)
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
    simp only [mem_insert, mem_singleton, not_or]
  · exact fun h => k1 (by linear_combination -h)
  · exact ⟨fun h => k1 (by linear_combination -h), fun h => k2 (by linear_combination -h)⟩
  · exact ⟨k1.symm, k2.symm, k3.symm⟩

/-- **Three quarters of the note clock and one more note** are determined by the nerve of their
cover up to an affine map, when `8 * s ≠ 0`. -/
theorem settled_three_quarters (hn : n = 4 * k) {s : ZMod n} (hs : 8 * s ≠ 0) :
    Settled ({(k : ZMod n), 2 * (k : ZMod n), 3 * (k : ZMod n), s} : Finset (ZMod n)) := by
  have k4 := four_mul_quarter hn
  have k2 := two_mul_quarter_ne_zero hn
  have k1 : (k : ZMod n) ≠ 0 := fun h => k2 (by rw [h, mul_zero])
  have k3 : 3 * (k : ZMod n) ≠ 0 := fun h => k1 (by linear_combination k4 - h)
  have hcard : 4 ≤ Nat.card (killedByFour n) := by
    have h : (({0, (k : ZMod n), 2 * (k : ZMod n), 3 * (k : ZMod n)} : Finset (ZMod n)) :
        Set (ZMod n)).ncard ≤ (killedByFour n : Set (ZMod n)).ncard := by
      refine Set.ncard_le_ncard (fun x hx => ?_) (Set.toFinite _)
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      change 4 * x = 0
      rcases hx with rfl | rfl | rfl | rfl
      · ring
      · exact k4
      · linear_combination 2 * k4
      · linear_combination 3 * k4
    rw [Set.ncard_coe_finset, card_quarters hn, ← Nat.card_coe_set_eq] at h
    exact h
  have s4 : 4 * s ≠ 0 := fun h => hs (by linear_combination 2 * h)
  have cA : ({(k : ZMod n), 2 * (k : ZMod n), 3 * (k : ZMod n), s} : Finset (ZMod n)).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
      simp only [mem_insert, mem_singleton, not_or]
    · exact fun h => s4 (by rw [← h]; linear_combination 3 * k4)
    · exact ⟨fun h => k1 (by linear_combination -h),
        fun h => s4 (by rw [← h]; linear_combination 2 * k4)⟩
    · exact ⟨fun h => k1 (by linear_combination -h), fun h => k2 (by linear_combination -h),
        fun h => s4 (by rw [← h]; exact k4)⟩
  refine fun B hB hN => affineEquiv_of_nerveIso_punctured (killedByFour n) hcard (s := s)
    (fun h => hs (by linear_combination mem_killedByFour.mp h)) (fun a => ?_) (cA.trans hB.symm) hN
  simp only [mem_insert, mem_singleton, mem_killedByFour]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact .inl ⟨k4, k1⟩
    · exact .inl ⟨by linear_combination 2 * k4, k2⟩
    · exact .inl ⟨by linear_combination 3 * k4, k3⟩
    · exact .inr rfl
  · rintro (⟨h, h0⟩ | rfl)
    · rcases quarters hn h with e | e | e | e
      · exact absurd e h0
      · exact .inl e
      · exact .inr (.inl e)
      · exact .inr (.inr (.inl e))
    · exact .inr (.inr (.inr rfl))

omit [NeZero n] in
theorem swap_last (p q r s : ZMod n) : ({p, q, r, s} : Finset (ZMod n)) = {p, q, s, r} := by
  rw [pair_comm r s]

omit [NeZero n] in
theorem swap_first (p q r s : ZMod n) : ({p, q, r, s} : Finset (ZMod n)) = {q, p, r, s} :=
  insert_comm _ _ _

/-- Two notes half the note clock apart and two notes a quarter apart: the second pair can be moved
by quarters. This is where `k` has to be odd. -/
theorem affineEquiv_half_and_quarter (hn : n = 4 * k) (hk : Odd k) {b b' q q' : ZMod n}
    (hb : 4 * (b - b') = 0) (hq : 2 * q = 2 * k) (hq' : 2 * q' = 2 * k) :
    AffineEquiv ({0, 2 * (k : ZMod n), b, b + q} : Finset (ZMod n))
      {0, 2 * (k : ZMod n), b', b' + q'} := by
  have k4 := four_mul_quarter hn
  -- the second pair goes up
  have norm : ∀ {b q : ZMod n}, 2 * q = 2 * k → ∃ c, 4 * (b - c) = 0 ∧
      ({0, 2 * (k : ZMod n), b, b + q} : Finset (ZMod n)) = {0, 2 * (k : ZMod n), c, c + k} := by
    intro b q hq
    rcases eq_zero_or_two_mul_quarter hn (x := q - k) (by linear_combination hq) with e | e
    · exact ⟨b, by ring, by rw [show q = k by linear_combination e]⟩
    · refine ⟨b + q, by linear_combination -2 * hq - k4, ?_⟩
      rw [swap_last, show b + q + k = b by linear_combination e + k4]
  obtain ⟨c, hc, eA⟩ := norm (b := b) hq
  obtain ⟨c', hc', eB⟩ := norm (b := b') hq'
  rw [eA, eB]
  have up : ∀ c : ZMod n, AffineEquiv ({0, 2 * (k : ZMod n), c, c + k} : Finset (ZMod n))
      {0, 2 * (k : ZMod n), c + 2 * k, c + 2 * k + k} := by
    intro c
    refine ⟨1, 1, 2 * k, by ring, ?_⟩
    simp only [image_insert, image_singleton]
    rw [swap_first]
    congr 1
    · linear_combination k4
    · congr 1
      · ring
      · congr 1
        · ring
        · congr 1; ring
  -- the slope `1 + 2 k` turns the quarters over
  have kk : 2 * (k : ZMod n) * k = 2 * k := by
    obtain ⟨j, hj⟩ := hk
    have hj' : (k : ZMod n) = 2 * j + 1 := by rw [hj]; push_cast; ring
    calc 2 * (k : ZMod n) * k = 2 * k * (2 * j + 1) := by rw [← hj']
      _ = 2 * k := by linear_combination (j : ZMod n) * k4
  have turn : ∀ c : ZMod n, AffineEquiv ({0, 2 * (k : ZMod n), c, c + k} : Finset (ZMod n))
      {0, 2 * (k : ZMod n), c + k, c + k + k} := by
    intro c
    have base : ({0, 2 * (k : ZMod n), c, c + k} : Finset (ZMod n)).image
        (fun x => (1 + 2 * (k : ZMod n)) * x + 0) =
          {0, 2 * (k : ZMod n), c + 2 * k * c, c + 2 * k * c + 3 * k} := by
      simp only [image_insert, image_singleton]
      rw [show (1 + 2 * (k : ZMod n)) * 0 + 0 = 0 by ring,
        show (1 + 2 * (k : ZMod n)) * (2 * k) + 0 = 2 * k by linear_combination (k : ZMod n) * k4,
        show (1 + 2 * (k : ZMod n)) * c + 0 = c + 2 * k * c by ring,
        show (1 + 2 * (k : ZMod n)) * (c + k) + 0 = c + 2 * k * c + 3 * k by
          linear_combination kk]
    have h₁ : AffineEquiv ({0, 2 * (k : ZMod n), c, c + k} : Finset (ZMod n))
        {0, 2 * (k : ZMod n), c + 2 * k * c, c + 2 * k * c + 3 * k} :=
      ⟨_, 1 + 2 * k, 0, by linear_combination (1 + (k : ZMod n)) * k4, base⟩
    refine h₁.trans ?_
    rcases eq_zero_or_two_mul_quarter hn (x := 2 * k * c) (by linear_combination c * k4) with e | e
    · rw [e, add_zero, swap_last]
      have h₂ := up (c + 3 * k)
      rwa [show c + 3 * k + 2 * k = c + k by linear_combination k4,
        show c + 3 * k + k = c by linear_combination k4] at h₂
    · rw [e, swap_last]
      rw [show c + 2 * k + 3 * k = c + k by linear_combination k4,
        show c + 2 * (k : ZMod n) = c + k + k by ring]
      exact .refl _
  rcases quarters hn (x := c' - c) (by linear_combination hc - hc' - hb) with e | e | e | e
  · rw [show c' = c by linear_combination e]; exact .refl _
  · rw [show c' = c + k by linear_combination e]; exact turn c
  · rw [show c' = c + 2 * k by linear_combination e]; exact up c
  · rw [show c' = c + k + 2 * k by linear_combination e]; exact (turn c).trans (up _)

/-- **Two notes half the note clock apart and two notes a quarter apart** are determined by the
nerve of their cover up to an affine map, when the quarter `k` is odd and `8 * b ≠ 0`. -/
theorem settled_half_and_quarter (hn : n = 4 * k) (hk : Odd k) {b : ZMod n} (hb : 8 * b ≠ 0) :
    Settled ({0, 2 * (k : ZMod n), b, b + k} : Finset (ZMod n)) := by
  have k4 := four_mul_quarter hn
  have k2 := two_mul_quarter_ne_zero hn
  have k1 : (k : ZMod n) ≠ 0 := fun h => k2 (by rw [h, mul_zero])
  have b4 : 4 * b ≠ 0 := fun h => hb (by linear_combination 2 * h)
  set A : Finset (ZMod n) := {0, 2 * (k : ZMod n), b, b + k} with hAdef
  have memA : ∀ a, a ∈ A ↔ a = 0 ∨ a = 2 * k ∨ a = b ∨ a = b + k := fun a => by simp [hAdef]
  have m0 : (0 : ZMod n) ∈ A := (memA _).mpr (.inl rfl)
  have m1 : 2 * (k : ZMod n) ∈ A := (memA _).mpr (.inr (.inl rfl))
  have m2 : b ∈ A := (memA _).mpr (.inr (.inr (.inl rfl)))
  have m3 : b + k ∈ A := (memA _).mpr (.inr (.inr (.inr rfl)))
  have cA : A.card = 4 := by
    rw [hAdef, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
      card_singleton] <;> simp only [mem_insert, mem_singleton, not_or]
    · exact fun h => k1 (by linear_combination -h)
    · exact ⟨fun h => b4 (by rw [← h]; linear_combination 2 * k4),
        fun h => b4 (by linear_combination k4 - 4 * h)⟩
    · exact ⟨k2.symm, fun h => b4 (by rw [← h, mul_zero]),
        fun h => b4 (by linear_combination -4 * h - k4)⟩
  -- the notes are of two kinds
  have kind : ∀ a ∈ A, 2 * a = 0 ∨ (4 * a = 4 * b ∧ (a = b ∨ a = b + k)) := by
    intro a ha
    rcases (memA a).mp ha with h | h | h | h
    · exact .inl (by rw [h, mul_zero])
    · exact .inl (by rw [h]; linear_combination k4)
    · exact .inr ⟨by rw [h], .inl h⟩
    · exact .inr ⟨by rw [h]; linear_combination k4, .inr h⟩
  have twice : ∀ d, Twice A d ↔ d ∈ killedByTwo n := by
    intro d
    rw [mem_killedByTwo]
    constructor
    · rintro ⟨a, ha, a', ha', hne, h₁, h₂⟩
      by_contra hd
      rcases kind a ha with l | ⟨u, p⟩ <;> rcases kind a' ha' with l' | ⟨u', p'⟩ <;>
        rcases kind _ h₁ with m | ⟨v, q⟩ <;> rcases kind _ h₂ with m' | ⟨v', q'⟩
      · exact hd (by linear_combination m - l)
      · exact hd (by linear_combination m - l)
      · exact hd (by linear_combination m' - l')
      · have h : 2 * (a - a') = 0 := by linear_combination l - l'
        rcases q with q | q <;> rcases q' with q' | q'
        · exact hne (by linear_combination q - q')
        · exact k2 (by linear_combination 2 * q - 2 * q' - h)
        · exact k2 (by linear_combination h - 2 * q + 2 * q')
        · exact hne (by linear_combination q - q')
      · exact hd (by linear_combination m - l)
      · exact hd (by linear_combination m - l)
      · exact hb (by linear_combination 2 * l - u' - v + 2 * m')
      · exact b4 (by linear_combination 2 * l - u' - v + v')
      · exact hd (by linear_combination m' - l')
      · exact hb (by linear_combination 2 * l' - u - v' + 2 * m)
      · exact hd (by linear_combination m' - l')
      · exact b4 (by linear_combination 2 * l' - u - v' + v)
      · have h : 2 * (a - a') = 0 := by linear_combination m - m'
        rcases p with p | p <;> rcases p' with p' | p'
        · exact hne (by linear_combination p - p')
        · exact k2 (by linear_combination 2 * p - 2 * p' - h)
        · exact k2 (by linear_combination h - 2 * p + 2 * p')
        · exact hne (by linear_combination p - p')
      · exact b4 (by linear_combination 2 * m - v' - u + u')
      · exact b4 (by linear_combination 2 * m' - v - u' + u)
      · rcases p with p | p <;> rcases p' with p' | p' <;> rcases q with q | q <;>
          rcases q' with q' | q' <;>
          first
          | exact hd (by linear_combination 2 * q - 2 * p)
          | exact hne (by linear_combination p - p')
          | exact hne (by linear_combination q - q')
          | exact k2 (by linear_combination p - p' - q + q')
          | exact k2 (by linear_combination q - q' - p + p')
    · intro hd
      refine ⟨0, m0, 2 * k, m1, k2.symm, ?_⟩
      rcases eq_zero_or_two_mul_quarter hn hd with rfl | rfl
      · exact ⟨by simpa using m0, by simpa using m1⟩
      · exact ⟨by simpa using m1, by
          rw [show 2 * (k : ZMod n) + 2 * k = 0 by linear_combination k4]; exact m0⟩
  have hper : Function.Injective fun x : ZMod n => A.image (x - ·) := by
    intro x x' hxx
    have shift : ∀ a ∈ A, a + (x' - x) ∈ A := by
      intro a ha
      have : x - a ∈ A.image (x' - ·) := by
        rw [← show A.image (x - ·) = A.image (x' - ·) from hxx]; exact mem_image_of_mem _ ha
      obtain ⟨c, hc, hce⟩ := mem_image.mp this
      rwa [show a + (x' - x) = c by linear_combination hce]
    have hd : 2 * (x' - x) = 0 :=
      (twice _).mp ⟨0, m0, _, m1, k2.symm, shift _ m0, shift _ m1⟩
    rcases eq_zero_or_two_mul_quarter hn hd with h | h
    · linear_combination -h
    · have hb2 := shift b m2
      rw [h] at hb2
      rcases (memA _).mp hb2 with h' | h' | h' | h'
      · exact absurd (by linear_combination 4 * h' - 2 * k4) b4
      · exact absurd (by linear_combination 4 * h') b4
      · exact absurd (by linear_combination h') k2
      · exact absurd (by linear_combination h') k1
  intro B hB hN
  have hAB := cA.trans hB.symm
  obtain ⟨e, he⟩ := hN
  choose Y hY using blocks_of_nerveIso hAB e he
  have hinj := rename_injective hper hY
  have hcl : ∀ x y, 2 * (Y y - Y x) = 0 ↔ 2 * (y - x) = 0 :=
    sub_mem_iff_of_twice (killedByTwo n) twice hinj hY
  have half : ∀ y, Y (y + 2 * k) = Y y + 2 * k := by
    intro y
    rcases eq_zero_or_two_mul_quarter hn
      ((hcl y (y + 2 * k)).mpr (by linear_combination k4)) with h | h
    · exact absurd (by linear_combination hinj (sub_eq_zero.mp h)) k2
    · linear_combination h
  have mem : ∀ y c, c ∈ B ↔ c = Y y - e y ∨ c = Y y - e y + 2 * k ∨ c = Y (y + b) - e y ∨
      c = Y (y + b + k) - e y := by
    intro y c
    rw [← link hAB hinj hY y]
    simp only [hAdef, image_insert, image_singleton, mem_insert, mem_singleton, add_zero, half,
      ← add_assoc, add_sub_right_comm]
  have gap : ∀ z, 2 * (Y (z + k) - Y z) ≠ 0 := fun z h =>
    k2 (by linear_combination (hcl z (z + k)).mp h)
  have far : ∀ y, 2 * (Y (y + b) - Y y) ≠ 0 := fun y h =>
    b4 (by linear_combination 2 * (hcl y (y + b)).mp h)
  have far' : ∀ y, 2 * (Y (y + b + k) - Y y) ≠ 0 := fun y h =>
    b4 (by linear_combination 2 * (hcl y (y + b + k)).mp h - k4)
  -- the two notes half the note clock apart are the same from every degree
  have low : ∀ y y', 2 * (Y y - e y - (Y y' - e y')) = 0 := by
    intro y y'
    have h₁ := (mem y' _).mp ((mem y _).mpr (.inl rfl))
    have h₂ := (mem y' _).mp ((mem y _).mpr (.inr (.inl rfl)))
    rcases h₁ with h | h | h | h
    · linear_combination 2 * h
    · linear_combination 2 * h + k4
    · rw [h] at h₂
      rcases h₂ with h' | h' | h' | h'
      · exact absurd (by linear_combination 2 * h' - k4) (far y')
      · exact absurd (by linear_combination 2 * h') (far y')
      · exact absurd (by linear_combination h') k2
      · exact absurd (by linear_combination k4 - 2 * h') (gap (y' + b))
    · rw [h] at h₂
      rcases h₂ with h' | h' | h' | h'
      · exact absurd (by linear_combination 2 * h' - k4) (far' y')
      · exact absurd (by linear_combination 2 * h') (far' y')
      · exact absurd (by linear_combination 2 * h' - k4) (gap (y' + b))
      · exact absurd (by linear_combination h') k2
  -- so are the two others, up to their exchange
  have high : ∀ y y', Y (y + b) - e y = Y (y' + b) - e y' ∨
      Y (y + b) - e y = Y (y' + b + k) - e y' := by
    intro y y'
    rcases (mem y' _).mp ((mem y _).mpr (.inr (.inr (.inl rfl)))) with h | h | h | h
    · exact absurd (by linear_combination 2 * h - low y y') (far y)
    · exact absurd (by linear_combination 2 * h - low y y' + k4) (far y)
    · exact .inl h
    · exact .inr h
  have high' : ∀ y y', Y (y + b + k) - e y = Y (y' + b) - e y' ∨
      Y (y + b + k) - e y = Y (y' + b + k) - e y' := by
    intro y y'
    rcases (mem y' _).mp ((mem y _).mpr (.inr (.inr (.inr rfl)))) with h | h | h | h
    · exact absurd (by linear_combination 2 * h - low y y') (far' y)
    · exact absurd (by linear_combination 2 * h - low y y' + k4) (far' y)
    · exact .inl h
    · exact .inr h
  -- quarters go to quarters
  have quarter : ∀ z, 4 * (Y (z + k) - Y z) = 0 := by
    intro z
    have h₁ := high (z - b + k) (z - b)
    have h₂ := high' (z - b + k) (z - b)
    rw [show z - b + k + b = z + k by ring, show z - b + b = z by ring] at h₁ h₂
    rw [show z + (k : ZMod n) + k = z + 2 * k by ring, half] at h₂
    have ne : e (z - b + k) ≠ e (z - b) := fun h => k1 (by linear_combination e.injective h)
    rcases h₁ with h₁ | h₁
    · rcases h₂ with h₂ | h₂
      · exact absurd (by linear_combination 2 * h₁ - 2 * h₂ + k4) (gap z)
      · linear_combination 2 * h₁ - 2 * h₂ + k4
    · exact absurd (by linear_combination -h₁) ne
  set β := Y b - Y 0 with hβ
  have step : ∀ y, 4 * (Y (y + b) - Y y) = 4 * β := by
    intro y
    have h₁ := low y 0
    have h₂ := quarter b
    rcases high y 0 with h | h
    · rw [zero_add] at h
      linear_combination 4 * h - 2 * h₁
    · rw [zero_add] at h
      linear_combination 4 * h - 2 * h₁ + h₂
  have steps : ∀ m : ℕ, 4 * (Y (0 + m * b) - Y 0) = m * (4 * β) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h := step (0 + m * b)
      rw [show 0 + ((m + 1 : ℕ) : ZMod n) * b = 0 + m * b + b by push_cast; ring]
      push_cast
      linear_combination h + ih
  have hcl4 : ∀ x y, 4 * (Y y - Y x) = 0 ↔ 4 * (y - x) = 0 := by
    refine sub_mem_iff_of_steps (killedByFour n) hinj fun x z hz => ?_
    rw [mem_killedByFour]
    rcases quarters hn hz with rfl | rfl | rfl | rfl
    · rw [add_zero, sub_self, mul_zero]
    · exact quarter x
    · rw [half]; linear_combination 2 * k4
    · rw [show x + 3 * (k : ZMod n) = x + k + 2 * k by ring, half]
      linear_combination quarter x + 2 * k4
  obtain ⟨u, v, huv, hu⟩ := exists_unit_mul_eq (4 * b) (4 * β) (fun m => by
    rw [← steps, hcl4, zero_add, sub_zero]
    constructor <;> intro h <;> linear_combination h)
  set δ := Y (b + k) - Y b with hδ
  have hδ2 : 2 * δ = 2 * k :=
    (eq_zero_or_two_mul_quarter hn (by linear_combination quarter b)).resolve_left (gap b)
  have huk : u * (2 * k) = 2 * k :=
    (eq_zero_or_two_mul_quarter hn (by linear_combination u * k4)).resolve_left fun h =>
      k2 (by linear_combination v * h - 2 * k * huv)
  have h₁ : AffineEquiv A {0, 2 * (k : ZMod n), u * b, u * b + u * k} := by
    refine ⟨u, v, 0, huv, ?_⟩
    simp only [hAdef, image_insert, image_singleton, add_zero, mul_zero, huk, mul_add]
  have h₂ : AffineEquiv ({0, 2 * (k : ZMod n), β, β + δ} : Finset (ZMod n)) B := by
    refine ⟨1, 1, Y 0 - e 0, one_mul 1, ?_⟩
    ext c
    rw [mem 0]
    simp only [image_insert, image_singleton, mem_insert, mem_singleton, zero_add, one_mul]
    rw [show 2 * (k : ZMod n) + (Y 0 - e 0) = Y 0 - e 0 + 2 * k by ring,
      show β + (Y 0 - e 0) = Y b - e 0 by rw [hβ]; ring,
      show β + δ + (Y 0 - e 0) = Y (b + k) - e 0 by rw [hβ, hδ]; ring]
  exact h₁.trans ((affineEquiv_half_and_quarter hn hk (by linear_combination hu)
    (by linear_combination huk) hδ2).trans h₂)

end Quarter

end OrbitCover
