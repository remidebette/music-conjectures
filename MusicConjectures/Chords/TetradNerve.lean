module

public import MusicConjectures.Chords.TetradModels
public import MusicConjectures.Chords.TetradTo27

/-!
# The nerve determines every four-note chord, when 8 does not divide the number of degrees

**On every number `n` of degrees that is not a multiple of 8, two chords of four notes whose orbit
covers have isomorphic nerves are affinely equivalent** (`tetradNerveConverse`).

This is one half of the theorem of H. Koike and I. Kovács ("Isomorphic tetravalent cyclic Haar
graphs", Ars Math. Contemp. 7 (2014), 215–235, arXiv:1212.3208, Theorem 1.1, p. 2); their other half
describes the exceptions when 8 divides `n`. They go through the group of symmetries of the graph,
and one of their cases rests on a classification of symmetric graphs. The proof here is another one,
by the equalities between sums of three notes:

* on at most 27 degrees, by a finite check (`TetradTo27`);
* for a chord whose intervals are all multiples of one step, with at most 27 multiples, by the chord
  on fewer degrees (`settled_of_fewNotes`);
* every other chord has one of 63 patterns (`TetradPatterns`), and each is settled
  (`TetradModels`).
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n : ℕ} [NeZero n]

/-- The degrees `spread n k j`, as a homomorphism. -/
def spreadHom {k m : ℕ} [NeZero m] (hn : n = k * m) : ZMod m →+ ZMod n where
  toFun := spread n k
  map_zero' := by simp [spread]
  map_add' := spread_add hn

/-- **A chord whose intervals are all killed by a number up to 27 is settled**, when 8 does not
divide the number of degrees: it is a chord on at most 27 degrees, spread out. -/
theorem settled_of_fewNotes (h8 : ¬ 8 ∣ n) {s : Fin 4 → ZMod n} (hs : Function.Injective s)
    (hfew : FewNotes s) : Settled (univ.image s) := by
  -- read the chord from its first note
  wlog h0 : s 0 = 0 generalizing s
  · have := this (s := fun i => s i - s 0) (fun i j e => hs (sub_left_injective e))
      (by
        obtain ⟨K, hK0, hK, h⟩ := hfew
        exact ⟨K, hK0, hK, fun i j => by linear_combination h i j⟩) (sub_self _)
    rw [image_four] at this
    exact settled_of_translate _ this
  obtain ⟨K, hK0, hK, hkill⟩ := hfew
  -- the degrees reached by the chord
  set H := AddSubgroup.closure (Set.range s) with hH
  set m := Nat.card H with hm
  have hm0 : m ≠ 0 := Nat.card_pos.ne'
  have : NeZero m := ⟨hm0⟩
  have hdvd : m ∣ n := by
    have := AddSubgroup.card_addSubgroup_dvd_card H
    rwa [Nat.card_zmod] at this
  have killH : ∀ x ∈ H, K • x = 0 := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      have := hkill i 0
      rwa [h0, sub_zero, ← nsmul_eq_mul] at this
    | zero => exact smul_zero _
    | add x y _ _ hx hy => rw [smul_add, hx, hy, add_zero]
    | neg x _ hx => rw [smul_neg, hx, neg_zero]
  have hm27 : m ≤ 27 := by
    refine le_trans ?_ hK
    have h₁ := IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod n) (Nat.pos_of_ne_zero hK0)
    have h₂ : Nat.card H ≤ Nat.card (univ.filter fun a : ZMod n => K • a = 0) :=
      Nat.card_le_card_of_injective
        (fun x => ⟨x.1, mem_filter.mpr ⟨mem_univ _, killH x.1 x.2⟩⟩)
        fun x y e => Subtype.ext (Subtype.mk.inj e)
    rw [Nat.card_eq_finsetCard] at h₂
    exact h₂.trans h₁
  obtain ⟨k, hk⟩ := hdvd
  have hn : n = k * m := by rw [hk, mul_comm]
  let φ := spreadHom hn
  have φinj : Function.Injective φ := spread_injective hn
  have onto : ∀ x ∈ H, ∃ j : ZMod m, φ j = x := by
    intro x hx
    refine exists_spread hn ?_
    have h₁ : m • (⟨x, hx⟩ : H) = 0 := card_nsmul_eq_zero'
    rw [← nsmul_eq_mul]
    exact congrArg Subtype.val h₁
  -- each multiple of the step is reached
  have reach : ∀ j, φ j ∈ H := by
    have hsub : (H : Set (ZMod n)) ⊆ Set.range φ := fun x hx => onto x hx
    have heq : (H : Set (ZMod n)) = Set.range φ := by
      refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_range_of_injective φinj,
        Nat.card_zmod]
      exact le_of_eq hm
    exact fun j => by
      have : φ j ∈ (H : Set (ZMod n)) := heq ▸ Set.mem_range_self j
      exact this
  choose j hj using fun i => onto (s i) (AddSubgroup.subset_closure (Set.mem_range_self i))
  have jinj : Function.Injective j := fun a b e => hs (by rw [← hj, ← hj, e])
  have himg : (univ.image j).image (spread n k) = univ.image s := by
    rw [image_image]
    exact image_congr fun i _ => hj i
  have hcard : (univ.image j).card = 4 := by rw [card_image_of_injective _ jinj]; rfl
  have hzero : j 0 = 0 := φinj (by rw [hj, h0, map_zero])
  have hone : (1 : ZMod m) ∈ AddSubgroup.closure ((univ.image j : Finset _) : Set (ZMod m)) := by
    have hmap : (AddSubgroup.closure ((univ.image j : Finset _) : Set (ZMod m))).map φ = H := by
      rw [AddMonoidHom.map_closure, hH]
      congr 1
      ext x
      simp only [coe_image, coe_univ, Set.image_univ, Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, (hj i).symm⟩
      · rintro ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, hj i⟩
    obtain ⟨y, hy, hy'⟩ := AddSubgroup.mem_map.mp (hmap ▸ reach 1)
    exact φinj hy' ▸ hy
  rw [← himg]
  refine settled_spread hn (mem_image.mpr ⟨0, mem_univ _, hzero⟩) hone hcard fun B hB hN => ?_
  exact tetradNerveConverse_of_le (fun h => h8 (h.trans ⟨k, hk⟩)) hm27 _ B hcard hB hN

/-- **The nerve of the orbit cover determines every chord of four notes** up to an affine map, on
every number of degrees that 8 does not divide. -/
theorem tetradNerveConverse (h8 : ¬ 8 ∣ n) : TetradNerveConverse n := by
  intro A B hA hB hN
  obtain ⟨s, hs, rfl⟩ : ∃ s : Fin 4 → ZMod n, Function.Injective s ∧ univ.image s = A := by
    let f := A.equivFinOfCardEq hA
    refine ⟨fun i => (f.symm i : ZMod n), fun i j h => f.symm.injective (Subtype.ext h), ?_⟩
    ext x
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (f.symm i).2, fun hx => ⟨f ⟨x, hx⟩, by simp⟩⟩
  by_cases hfew : FewNotes s
  · exact settled_of_fewNotes h8 hs hfew B hB hN
  obtain ⟨W, hW, σ, hσ⟩ := (exists_pattern hs).resolve_left hfew
  have := settled_of_samePattern h8 (hs.comp σ.injective)
    (fun h => hfew (h.of_comp σ.surjective)) hW hσ
  rw [← image_image, image_univ_of_surjective σ.surjective] at this
  exact this B hB hN

/-! ### The multiples of 8 -/

/-- The place of a degree in its class modulo the step `k`, on `n = k * 8` degrees. -/
def place (k : ℕ) (x : ZMod n) : ZMod 8 := ((x.val / k : ℕ) : ZMod 8)

theorem place_add_spread {k : ℕ} (hn : n = k * 8) (x : ZMod n) (j : ZMod 8) :
    place k (x + spread n k j) = place k x + j := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => NeZero.ne n (by rw [hn, h, zero_mul])
  have h₁ : x + spread n k j = ((x.val + k * j.val : ℕ) : ZMod n) := by
    rw [spread]; push_cast; rw [ZMod.natCast_zmod_val]
  rw [place, h₁, ZMod.val_natCast]
  rw [show (x.val + k * j.val) % n = (x.val + k * j.val) % (k * 8) from
    congrArg ((x.val + k * j.val) % ·) hn, Nat.mod_mul_right_div_self,
    ZMod.natCast_mod, Nat.add_mul_div_left _ _ hk, place]
  push_cast
  rw [ZMod.natCast_zmod_val]

/-- What the renaming `eightPerm` adds to each degree. -/
def eightShift (j : ZMod 8) : ZMod 8 := eightPerm j - j

theorem eightShift_add : ∀ j, eightShift (j + eightShift j) + eightShift j = 0 := by
  decide +kernel

/-- The renaming sends the chords on `eightA` onto the chords on `eightB`, wherever they start. -/
theorem eight_blocks : ∀ q, ∃ c, eightA.image (fun a => eightShift (q - a) - a) =
    eightB.image (fun b => c - b) := by decide +kernel

theorem eight_blocks' : ∀ q, ∃ c, eightA.image (fun a => eightShift (q - c - a) - a) =
    eightB.image (fun b => c - b) := by decide +kernel

theorem eight_card : eightA.card = 4 ∧ eightB.card = 4 ∧ 0 ∈ eightA := by decide +kernel

/-- **On every multiple of 8 the nerve does not determine the chords of four notes**: the two
chords `{0, 1, 2, 5}` and `{0, 1, 3, 4}` on 8 degrees, spread out, have isomorphic nerves and are
not affinely equivalent. -/
theorem not_tetradNerveConverse (h8 : 8 ∣ n) : ¬ TetradNerveConverse n := by
  obtain ⟨k, hk⟩ := h8
  have hn : n = k * 8 := by rw [hk, mul_comm]
  have sinj := spread_injective (n := n) (k := k) (m := 8) hn
  have sadd := spread_add (n := n) (k := k) (m := 8) hn
  have ssub := spread_sub (n := n) (k := k) (m := 8) hn
  have s0 : spread n k (0 : ZMod 8) = 0 := by simp [spread]
  have pl := place_add_spread hn
  have pl' : ∀ (x : ZMod n) (j : ZMod 8), place k (x - spread n k j) = place k x - j := by
    intro x j
    have := pl (x - spread n k j) j
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  -- the renaming, in each class modulo `k`
  let f : ZMod n → ZMod n := fun x => x + spread n k (eightShift (place k x))
  have ff : Function.Involutive f := by
    intro x
    change x + spread n k (eightShift (place k x)) +
      spread n k (eightShift (place k (x + spread n k (eightShift (place k x))))) = x
    rw [pl, add_assoc, ← sadd, add_comm (eightShift _), eightShift_add, s0, add_zero]
  let e : Equiv.Perm (ZMod n) := ff.toPerm
  have block : ∀ x c, eightA.image (fun a => eightShift (place k x - a) - a) =
      eightB.image (fun b => c - b) →
      ((eightA.image (spread n k)).image (x - ·)).map e.toEmbedding =
        (eightB.image (spread n k)).image (x + spread n k c - ·) := by
    intro x c h
    have h' := congrArg (fun C : Finset (ZMod 8) => C.image fun j => x + spread n k j) h
    simp only [image_image] at h'
    rw [map_eq_image, image_image, image_image, image_image]
    convert h' using 1
    · refine image_congr fun a _ => ?_
      change x - spread n k a + spread n k (eightShift (place k (x - spread n k a))) =
        x + spread n k (eightShift (place k x - a) - a)
      rw [pl', ssub]; ring
    · refine image_congr fun b _ => ?_
      change x + spread n k c - spread n k b = x + spread n k (c - b)
      rw [ssub]; ring
  have hN : NerveIso (eightA.image (spread n k)) (eightB.image (spread n k)) := by
    refine nerveIso_of_blocks e (fun x => ?_) fun y => ?_
    · obtain ⟨c, hc⟩ := eight_blocks (place k x)
      exact ⟨_, block x c hc⟩
    · obtain ⟨c, hc⟩ := eight_blocks' (place k y)
      refine ⟨y - spread n k c, ?_⟩
      have := block (y - spread n k c) c (by rw [pl']; exact hc)
      rwa [sub_add_cancel] at this
  intro hT
  obtain ⟨u, v, b, huv, hb⟩ := hT _ _ (by rw [card_image_of_injective _ sinj]; exact eight_card.1)
    (by rw [card_image_of_injective _ sinj]; exact eight_card.2.1) hN
  -- an affine map between the spread chords gives one on 8 degrees
  obtain ⟨b', -, hb'⟩ : ∃ b' ∈ eightB, spread n k b' = b := by
    have : b ∈ eightB.image (spread n k) := by
      rw [← hb]
      exact mem_image.mpr ⟨0, mem_image.mpr ⟨0, eight_card.2.2, s0⟩, by rw [mul_zero, zero_add]⟩
    exact mem_image.mp this
  let π := ZMod.castHom (show 8 ∣ n from ⟨k, hk⟩) (ZMod 8)
  have hπ : ∀ w : ZMod n, ((w.val : ℕ) : ZMod 8) = π w := fun w => by
    rw [ZMod.natCast_val]; rfl
  refine not_affineEquiv_eight ⟨π u, π v, b', by rw [← map_mul, huv, map_one], ?_⟩
  refine image_injective sinj ?_
  rw [← hb, image_image, image_image]
  refine image_congr fun a _ => ?_
  simp only [Function.comp]
  rw [sadd, hb', spread_mul hn, hπ]

/-- **The nerve of the orbit cover determines the chords of four notes, up to an affine map, exactly
on the numbers of degrees that 8 does not divide.** -/
theorem tetradNerveConverse_iff : TetradNerveConverse n ↔ ¬ 8 ∣ n :=
  ⟨fun h h8 => not_tetradNerveConverse h8 h, tetradNerveConverse⟩

end OrbitCover
