module

public import MusicConjectures.Chords.TetradFamilies

/-!
# Which four-note chords have the same nerve

**On every number of degrees, the orbit covers of two chords of four notes have isomorphic nerves
exactly when the chords are affinely equivalent or half twins** (`nerveIso_tetrad_iff`): up to
affine maps, `{0, h, b, c}` and `{0, h, b, c + h}`, where `h` is half the note clock and `c - b` and
`c - b + h` close after the same numbers of steps (`HalfTwins`).

Half twins are affinely equivalent when 8 does not divide the number of degrees. So the nerve
determines every chord of four notes up to an affine map exactly on the numbers of degrees that 8
does not divide (`tetradNerveConverse_iff`).

This is the theorem of H. Koike and I. Kovács ("Isomorphic tetravalent cyclic Haar graphs", Ars
Math. Contemp. 7 (2014), 215–235, arXiv:1212.3208, Theorem 1.1, p. 2), stated here without their
assumption that the graph is connected, and with the exceptions described in another way. They go
through the group of symmetries of the graph, and one of their cases rests on a classification of
symmetric graphs. The proof here is another one:

* the equalities between sums of three notes of a chord are those of one of 177 models
  (`TetradPatterns`);
* for 146 of them the names of the notes cannot change from a chord to its neighbour, which settles
  the chord (`TetradNames`);
* the 31 others are chords with a period, with a half, three thirds or three quarters of the note
  clock, and five small models (`TetradFamilies`).

B. Wiedemann and M. E. Zieve ("Equivalence of sparse circulants: the bipartite Ádám problem",
arXiv:0706.1567, Theorem 7.2, p. 16) prove that the nerve
determines these chords when every prime factor of `n` is large enough.

The counterexample on a multiple of 8 is the pair of chords `{0, 1, 2, 5}` and `{0, 1, 3, 4}` on 8
degrees (`OrbitCover`), placed on `n = k * 8` degrees by multiplying the degrees by `k` (`spread`).
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n : ℕ} [NeZero n]

/-- A chord of four notes is determined up to an affine map and to the move of one note by half the
note clock, or it has one of the last eleven patterns and no period. -/
theorem settled_or_last {A : Finset (ZMod n)} (hA : A.card = 4) :
    (∀ B : Finset (ZMod n), B.card = 4 → NerveIso A B → AffineEquiv A B ∨ HalfTwins A B) ∨
      (Function.Injective fun x : ZMod n => A.image (x - ·)) ∧
      ∃ s : Fin 4 → ZMod n, Function.Injective s ∧ univ.image s = A ∧
        ∃ W ∈ lastModels, SamePattern s W := by
  by_cases hper : Function.Injective fun x : ZMod n => A.image (x - ·)
  swap
  · exact .inl fun B hB hN => .inl (settled_of_period hA hper B hB hN)
  obtain ⟨s, hs, rfl⟩ : ∃ s : Fin 4 → ZMod n, Function.Injective s ∧ univ.image s = A := by
    let f := A.equivFinOfCardEq hA
    refine ⟨fun i => (f.symm i : ZMod n), fun i j h => f.symm.injective (Subtype.ext h), ?_⟩
    ext x
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (f.symm i).2, fun hx => ⟨f ⟨x, hx⟩, by simp⟩⟩
  obtain ⟨W, hW, σ, hσ⟩ := exists_pattern hs
  have hs' := hs.comp σ.injective
  have himg : univ.image (s ∘ σ) = univ.image s := by
    rw [← image_image, image_univ_of_surjective σ.surjective]
  rw [← himg] at hper ⊢
  simp only [patterns, List.mem_append] at hW
  rcases hW with ((((hW | hW) | hW) | hW) | hW) | hW
  · exact .inl fun B hB hN => .inl (settled_of_steady hs' hσ (steady_rigid W hW) hper B hB hN)
  · exact .inl fun B hB hN => affineEquiv_or_halfTwins_of_halfModels hs' hW hσ hper hB hN
  · exact .inl fun B hB hN => .inl (settled_of_periodModels hs' hW hσ B hB hN)
  all_goals exact .inr ⟨hper, _, hs', rfl, W, by simp [lastModels, hW], hσ⟩

/-- **Which chords of four notes have the same nerve**, on every number of degrees: the affine
images of one another, and the half twins, `{0, h, b, c}` and `{0, h, b, c + h}` with `h` half the
note clock. This is the theorem of Koike and Kovács (Theorem 1.1, p. 2), in another form and for
all chords of four notes, connected or not. -/
theorem nerveIso_tetrad_iff {A B : Finset (ZMod n)} (hA : A.card = 4) (hB : B.card = 4) :
    NerveIso A B ↔ AffineEquiv A B ∨ HalfTwins A B := by
  refine ⟨fun hN => ?_, fun h => h.elim AffineEquiv.nerveIso HalfTwins.nerveIso⟩
  rcases settled_or_last hA with h | ⟨hper, t, ht, rfl, W', hW', h'⟩
  · exact h B hB hN
  rcases settled_or_last hB with h | ⟨-, s, hs, rfl, W, hW, h⟩
  · exact (h _ hA hN.symm).imp AffineEquiv.symm HalfTwins.symm
  · exact .inl (affineEquiv_of_lastModels hs ht hW hW' h h' hper hN)

/-- **The nerve of the orbit cover determines every chord of four notes** up to an affine map, on
every number of degrees that 8 does not divide. -/
theorem tetradNerveConverse (h8 : ¬ 8 ∣ n) : TetradNerveConverse n := fun _ _ hA hB hN =>
  ((nerveIso_tetrad_iff hA hB).mp hN).elim id (HalfTwins.affineEquiv h8)

/-! ### A smaller note clock inside a larger one -/

section Spread

variable {n k m : ℕ}

/-- The note clock of `m` degrees inside the note clock of `n = k * m` degrees. -/
def spread (n k : ℕ) {m : ℕ} (j : ZMod m) : ZMod n := k * (j.val : ZMod n)

theorem mul_eq_zero_of (hn : n = k * m) : (k : ZMod n) * m = 0 := by
  have : ((k * m : ℕ) : ZMod n) = 0 := by rw [← hn]; exact ZMod.natCast_self n
  exact_mod_cast this

theorem spread_natCast (hn : n = k * m) (a : ℕ) : spread n k (a : ZMod m) = k * (a : ZMod n) := by
  rw [spread, ZMod.val_natCast]
  have h : ((m * (a / m) + a % m : ℕ) : ZMod n) = a := by rw [Nat.div_add_mod]
  push_cast at h
  linear_combination (k : ZMod n) * h - ((a / m : ℕ) : ZMod n) * mul_eq_zero_of hn

variable [NeZero m]

theorem spread_add (hn : n = k * m) (i j : ZMod m) :
    spread n k (i + j) = spread n k i + spread n k j := by
  have : i + j = ((i.val + j.val : ℕ) : ZMod m) := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [this, spread_natCast hn, spread, spread]; push_cast; ring

theorem spread_sub (hn : n = k * m) (i j : ZMod m) :
    spread n k (i - j) = spread n k i - spread n k j := by
  have := spread_add hn (i - j) j
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

theorem spread_mul (hn : n = k * m) [NeZero n] (U : ZMod n) (j : ZMod m) :
    U * spread n k j = spread n k ((U.val : ZMod m) * j) := by
  have : (U.val : ZMod m) * j = ((U.val * j.val : ℕ) : ZMod m) := by
    push_cast; rw [ZMod.natCast_zmod_val j]
  rw [this, spread_natCast hn, spread]; push_cast; rw [ZMod.natCast_zmod_val]; ring

theorem spread_injective (hn : n = k * m) [NeZero n] :
    Function.Injective (spread n k : ZMod m → ZMod n) := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => NeZero.ne n (by rw [hn, h, zero_mul])
  intro i j hij
  have lt : ∀ i : ZMod m, k * i.val < n := fun i => by
    have := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt i) hk
    omega
  have h : ((k * i.val : ℕ) : ZMod n) = ((k * j.val : ℕ) : ZMod n) := by
    push_cast; exact hij
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt i), Nat.mod_eq_of_lt (lt j)] at h
  exact ZMod.val_injective m (Nat.eq_of_mul_eq_mul_left hk h)

end Spread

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
