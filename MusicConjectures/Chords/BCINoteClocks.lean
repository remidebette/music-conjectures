module

public import MusicConjectures.Chords.TetradNerve
public import Mathlib.Algebra.Squarefree.Basic

/-!
# Which note clocks let the shared-note web fix every chord

Take a chord `A` on a note clock of `n` notes (a finite set of `ZMod n`) and its `n`
transpositions. Its **shared-note web** joins each transposition to the notes it holds: the
bipartite graph on two copies of `ZMod n` with `(0, i)` joined to `(1, i + a)` for `a ∈ A`. This is
the cyclic Haar graph of `A`, also called a bi-Cayley graph, and an isomorphism of webs that keeps
the transpositions on one side is an isomorphism of the nerves of the orbit covers
(`nerveIso_iff_blocks` in `OrbitCover`). Keeping the sides apart loses nothing:
`(i, x) ↦ (i + 1, -x)` is an automorphism of every cyclic Haar graph (T. Dobson and G. Robson,
"On the BCI problem", arXiv:2411.07652, 2024, p. 5).

An affine map `x ↦ u x + t` with `u` a unit carries a chord to one with the same web
(`AffineEquiv.nerveIso`). A chord is **BCI** (bi-Cayley isomorphism) when that is the only way:
every chord with the same web is an affine image of it. A note clock is BCI when all its chords are
(`IsBCI`). With the transpositions read as a group, this is the BCI property of the cyclic group
`ZMod n` (A. Sattari, M. Arezoomand and M. A. Iranmanesh, "On BCI-groups and CI-groups",
arXiv:2003.06624, 2020, p. 2; for abelian groups it is also Dobson and Robson's ABCI property,
p. 5, whose classification is their Problem 2.13, p. 7). A chord of `k` notes and one of another
size never have isomorphic webs (the degrees differ), so `IsBCI` compares chords of one size.

## Statements

* `IsBCI.tetradNerveConverse`, `not_isBCI_of_eight_dvd` : a BCI note clock is one where the web
  fixes every chord of four notes; that fails exactly on the multiples of 8 (H. Koike and
  I. Kovács, "Isomorphic tetravalent cyclic Haar graphs", Ars Math. Contemp. 7 (2014), 215–235,
  Theorem 1.1, p. 2; `tetradNerveConverse_iff`).
* `IsBCI.of_dvd` : a note clock inside a BCI note clock is BCI. For cyclic groups this is Sattari,
  Arezoomand and Iranmanesh, Lemma 1, p. 4 (every subgroup of a cyclic group is characteristic);
  the proof here spreads a chord of `ZMod m` onto `ZMod (k * m)` and carries the renaming of
  transpositions to every class modulo `k` (`nerveIso_spread`, `AffineEquiv.of_spread`).
* `not_isBCI_eighteen`, `not_isBCI_twentyFive`, `not_isBCI_twentySeven` : explicit pairs of chords
  with the same web and no affine map between them, found by `scripts/bci_note_clocks.js`. On 18
  notes this is new as far as the papers named here go: 18 is a CI note clock (M. Muzychuk's
  theorem, quoted by Sattari, Arezoomand and Iranmanesh as Theorem 3, p. 5), so their Theorem 1
  (p. 2), "BCI implies CI", does not exclude it, and their Corollary 2 (c), p. 4, leaves
  `ZMod 2 × ZMod 9` open. On 25 and 27 the conclusion follows from their Theorem 4, p. 5; here it
  is a decided computation.
* `not_isBCI_of_dvd_of_mem` : no multiple of 8, 18, 25 or 27 is BCI.
* `not_isBCI_twentyFour` : on 24 notes, for chords of five notes as well (`quintA`, `quintB`).
* `NerveIso.compl`, `AffineEquiv.compl` : a chord and its complement are BCI together (Sattari,
  Arezoomand and Iranmanesh, Lemma 2, p. 6), so only chords of at most `n / 2` notes need checking.
* `BCINoteClockConjecture` : **our conjecture**, which `scripts/bci_note_clocks.js` confirms for
  every `n ≤ 30`: the BCI note clocks are 9 and the numbers `k`, `2 k`, `4 k` with `k` odd and
  squarefree.

## What is known, and what is ours

The "only if" half of the conjecture is known but for 18: a BCI group is CI (Sattari, Arezoomand
and Iranmanesh, Theorem 1, p. 2), and the cyclic CI groups are those of order 8, 9, 18 or `k`,
`2 k`, `4 k` with `k` odd squarefree (Muzychuk, "Ádám's conjecture is true in the square-free
case", J. Combin. Theory Ser. A 72 (1995), 118–134, and "On Ádám's conjecture for circulant
graphs", Discrete Math. 167 (1997), 497–510, as quoted in Sattari et al., Theorem 3, p. 5); 8 and
18 are excluded here. The "if" half is known for the primes and 9 (Sattari et al., Theorem 4,
p. 5, citing Arezoomand and Taeri), for `2 p` (Theorem 5, p. 8) and for 4. It also holds when
`gcd(n, φ(n)) = 1` (15, 33, 35, …): P. P. Pálfy, "Isomorphism problem for relational structures
with a cyclic automorphism", European J. Combin. 8 (1987), 35–43, proves `ZMod n` CI for every
relational structure then, and the blocks of a chord (`blocks`) are such a structure, kept by the
translations, which a nerve isomorphism carries onto the blocks of the other chord
(`NerveIso.blocks_image`). For the other `k`, `2 k`, `4 k` (20, 21, 28, 30, …) it is open as far
as the papers named here go; it is the cyclic case of Dobson and Robson's Problem 2.13.

The "only if" half is proved in `BCISlides`, without Muzychuk's theorem, by a pair of chords on each
note clock of `p²` or `9 p` notes. The "if" half is proved for the numbers of `BCINumbers`, for 9 by
computation (`BCISmall`), and for all of them given a published list of permutation groups
(`BCIOfSolvable`, `BCIMinimalSolvable`), or the classification of finite simple groups and two facts
on the sporadic ones (`BCIChevalleyLie`).
An account of the proof: `notes/problems/bci-cyclic-step.md`.

Musically: on 12 notes the web of shared notes between the transpositions of a chord pins the
chord down, up to transposition, inversion and the multiplications by 5 and 7 (the circle of
fifths); on 24 notes (quarter tones) it does not.
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n : ℕ} [NeZero n]

/-- **A BCI note clock**: any two chords of one size whose orbit covers have isomorphic nerves
(equivalently, isomorphic cyclic Haar graphs, `nerveIso_iff_blocks`) are affine images of each other
(Sattari, Arezoomand and Iranmanesh, arXiv:2003.06624, p. 2, for the group `ZMod n`). -/
def IsBCI (n : ℕ) [NeZero n] : Prop :=
  ∀ A B : Finset (ZMod n), A.card = B.card → NerveIso A B → AffineEquiv A B

theorem IsBCI.tetradNerveConverse (h : IsBCI n) : TetradNerveConverse n :=
  fun A B hA hB => h A B (hA.trans hB.symm)

theorem IsBCI.triadNerveConverse (h : IsBCI n) : TriadNerveConverse n :=
  fun A B hA hB => h A B (hA.trans hB.symm)

/-- **No multiple of 8 is a BCI note clock**: the chords `{0, 1, 2, 5}` and `{0, 1, 3, 4}`, spread
out (`not_tetradNerveConverse`). -/
theorem not_isBCI_of_eight_dvd (h8 : 8 ∣ n) : ¬ IsBCI n :=
  fun h => not_tetradNerveConverse h8 h.tetradNerveConverse

/-- On 24 notes the web does not fix the chords of five notes either, a size coprime to 24
(`nerveIso_twentyFour`, `not_affineEquiv_twentyFour`). -/
theorem not_isBCI_twentyFour : ¬ IsBCI 24 :=
  fun h => not_affineEquiv_twentyFour (h _ _ (by decide) nerveIso_twentyFour)

/-! ### A note clock inside a larger one -/

section Lift

variable {m k : ℕ} [NeZero m]

/-- The place of a note of `ZMod n` in its class modulo `k`, on `n = k * m` notes. -/
def placeIn (m k : ℕ) (x : ZMod n) : ZMod m := ((x.val / k : ℕ) : ZMod m)

theorem placeIn_add_spread (hn : n = k * m) (x : ZMod n) (j : ZMod m) :
    placeIn m k (x + spread n k j) = placeIn m k x + j := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => NeZero.ne n (by rw [hn, h, zero_mul])
  have h₁ : x + spread n k j = ((x.val + k * j.val : ℕ) : ZMod n) := by
    rw [spread]; push_cast; rw [ZMod.natCast_zmod_val]
  rw [placeIn, h₁, ZMod.val_natCast]
  rw [show (x.val + k * j.val) % n = (x.val + k * j.val) % (k * m) from
    congrArg ((x.val + k * j.val) % ·) hn, Nat.mod_mul_right_div_self,
    ZMod.natCast_mod, Nat.add_mul_div_left _ _ hk, placeIn]
  push_cast
  rw [ZMod.natCast_zmod_val]

theorem placeIn_sub_spread (hn : n = k * m) (x : ZMod n) (j : ZMod m) :
    placeIn m k (x - spread n k j) = placeIn m k x - j := by
  have := placeIn_add_spread hn (x - spread n k j) j
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

omit [NeZero n] [NeZero m] in
theorem spread_zero : spread n k (0 : ZMod m) = 0 := by simp [spread]

/-- A renaming `e` of the transpositions on `m` notes, carried to each class modulo `k` of
`n = k * m` notes. -/
def liftPerm (hn : n = k * m) (e : Equiv.Perm (ZMod m)) : Equiv.Perm (ZMod n) where
  toFun x := x + spread n k (e (placeIn m k x) - placeIn m k x)
  invFun x := x + spread n k (e.symm (placeIn m k x) - placeIn m k x)
  left_inv x := by
    simp only
    rw [placeIn_add_spread hn, add_sub_cancel, Equiv.symm_apply_apply, add_assoc,
      ← spread_add hn, sub_add_sub_cancel', sub_self, spread_zero, add_zero]
  right_inv x := by
    simp only
    rw [placeIn_add_spread hn, add_sub_cancel, Equiv.apply_symm_apply, add_assoc,
      ← spread_add hn, sub_add_sub_cancel', sub_self, spread_zero, add_zero]

theorem liftPerm_apply (hn : n = k * m) (e : Equiv.Perm (ZMod m)) (x : ZMod n) :
    liftPerm hn e x = x + spread n k (e (placeIn m k x) - placeIn m k x) := rfl

/-- The lifted renaming sends the transpositions holding a note `x` of the spread chord `A` to
those holding a note of the spread chord `B`. -/
theorem liftPerm_block (hn : n = k * m) {A B : Finset (ZMod m)} (e : Equiv.Perm (ZMod m))
    (x : ZMod n) (c : ZMod m)
    (h : (A.image (placeIn m k x - ·)).map e.toEmbedding = B.image (c - ·)) :
    ((A.image (spread n k)).image (x - ·)).map (liftPerm hn e).toEmbedding =
      (B.image (spread n k)).image (x + spread n k (c - placeIn m k x) - ·) := by
  have h' := congrArg
    (fun C : Finset (ZMod m) => C.image fun j => x + spread n k (j - placeIn m k x)) h
  simp only [map_eq_image, image_image] at h'
  rw [map_eq_image, image_image, image_image, image_image]
  convert h' using 1
  · refine image_congr fun a _ => ?_
    simp only [Function.comp_apply, Equiv.coe_toEmbedding, liftPerm_apply,
      placeIn_sub_spread hn]
    rw [spread_sub hn, spread_sub hn (e _), spread_sub hn]
    ring
  · refine image_congr fun b _ => ?_
    simp only [Function.comp_apply]
    rw [spread_sub hn, spread_sub hn, spread_sub hn]
    ring

/-- **Spreading keeps isomorphic nerves**: two chords of one size on `m` notes with isomorphic
nerves, multiplied by `k`, still have isomorphic nerves on `k * m` notes. -/
theorem nerveIso_spread (hn : n = k * m) {A B : Finset (ZMod m)} (hAB : A.card = B.card)
    (h : NerveIso A B) : NerveIso (A.image (spread n k)) (B.image (spread n k)) := by
  obtain ⟨e, h1, h2⟩ := (nerveIso_iff_blocks hAB).mp h
  refine nerveIso_of_blocks (liftPerm hn e) (fun x => ?_) fun y => ?_
  · obtain ⟨c, hc⟩ := h1 (placeIn m k x)
    exact ⟨_, liftPerm_block hn e x c hc⟩
  · obtain ⟨c, hc⟩ := h2 (placeIn m k y)
    have hx : placeIn m k (y - spread n k (placeIn m k y - c)) = c := by
      rw [placeIn_sub_spread hn, sub_sub_cancel]
    refine ⟨y - spread n k (placeIn m k y - c), ?_⟩
    rw [liftPerm_block hn e _ (placeIn m k y) (by rw [hx]; exact hc), hx, sub_add_cancel]

/-- An affine map between two spread chords comes from one between the chords. -/
theorem AffineEquiv.of_spread (hn : n = k * m) {A B : Finset (ZMod m)} (hA : A.Nonempty)
    (h : AffineEquiv (A.image (spread n k)) (B.image (spread n k))) : AffineEquiv A B := by
  obtain ⟨u, v, b, huv, hb⟩ := h
  have sinj := spread_injective (n := n) (k := k) (m := m) hn
  let π := ZMod.castHom (show m ∣ n from ⟨k, by rw [hn, mul_comm]⟩) (ZMod m)
  have hπ : ∀ w : ZMod n, ((w.val : ℕ) : ZMod m) = π w := fun w => by
    rw [ZMod.natCast_val]; rfl
  obtain ⟨a₀, ha₀⟩ := hA
  -- the image of `a₀` is a spread note, so `b` is one too
  obtain ⟨b₁, -, hb₁⟩ : ∃ b₁ ∈ B, spread n k b₁ = u * spread n k a₀ + b := by
    have : u * spread n k a₀ + b ∈ (A.image (spread n k)).image (fun x => u * x + b) :=
      mem_image.mpr ⟨_, mem_image.mpr ⟨a₀, ha₀, rfl⟩, rfl⟩
    rw [hb] at this
    exact mem_image.mp this
  have hb' : b = spread n k (b₁ - π u * a₀) := by
    rw [spread_sub hn, ← hπ, ← spread_mul hn, hb₁]; ring
  refine ⟨π u, π v, b₁ - π u * a₀, by rw [← map_mul, huv, map_one], ?_⟩
  refine image_injective sinj ?_
  rw [← hb, image_image, image_image]
  refine image_congr fun a _ => ?_
  simp only [Function.comp]
  rw [spread_add hn, hb', spread_mul hn, hπ]

end Lift

/-- **A note clock inside a BCI note clock is BCI** (Sattari, Arezoomand and Iranmanesh,
arXiv:2003.06624, Lemma 1, p. 4, for the subgroups of a cyclic group). -/
theorem IsBCI.of_dvd {m : ℕ} [NeZero m] (h : IsBCI n) (hmn : m ∣ n) : IsBCI m := by
  obtain ⟨k, hk⟩ := hmn
  have hn : n = k * m := by rw [hk, mul_comm]
  intro A B hAB hN
  rcases A.eq_empty_or_nonempty with rfl | hA
  · obtain rfl : B = ∅ := card_eq_zero.mp (by rw [← hAB, card_empty])
    exact ⟨1, 1, 0, mul_one 1, by simp⟩
  have sinj := spread_injective (n := n) (k := k) (m := m) hn
  exact AffineEquiv.of_spread hn hA (h _ _
    (by rw [card_image_of_injective _ sinj, card_image_of_injective _ sinj, hAB])
    (nerveIso_spread hn hAB hN))

theorem not_isBCI_of_dvd {m : ℕ} [NeZero m] (hm : ¬ IsBCI m) (hmn : m ∣ n) : ¬ IsBCI n :=
  fun h => hm (h.of_dvd hmn)

/-! ### Explicit chords with the same web -/

/-- Five notes on 18. -/
def eighteenA : Finset (ZMod 18) := {0, 1, 4, 6, 12}

/-- Five other notes on 18. -/
def eighteenB : Finset (ZMod 18) := {0, 4, 6, 7, 12}

/-- The renaming of the transpositions: fixed on the multiples of 3, down 3 steps on the class of
1, `x ↦ 16 - x` on the class of 2. -/
def eighteenPerm : Equiv.Perm (ZMod 18) :=
  { toFun := fun i => if i.val % 3 = 0 then i else if i.val % 3 = 1 then i - 3 else 16 - i
    invFun := fun i => if i.val % 3 = 0 then i else if i.val % 3 = 1 then i + 3 else 16 - i
    left_inv := by decide
    right_inv := by decide }

theorem nerveIso_eighteen : NerveIso eighteenA eighteenB :=
  nerveIso_of_blocks eighteenPerm (by decide +kernel) (by decide +kernel)

theorem not_affineEquiv_eighteen : ¬ AffineEquiv eighteenA eighteenB := by decide +kernel

/-- **18 is not a BCI note clock**, although it is a CI note clock (Muzychuk's theorem, as quoted
by Sattari, Arezoomand and Iranmanesh, Theorem 3, p. 5). -/
theorem not_isBCI_eighteen : ¬ IsBCI 18 :=
  fun h => not_affineEquiv_eighteen (h _ _ (by decide) nerveIso_eighteen)

/-- Seven notes on 25: the multiples of 5 with 1 and 6. -/
def twentyFiveA : Finset (ZMod 25) := {0, 1, 5, 6, 10, 15, 20}

/-- The multiples of 5 with 2 and 7. -/
def twentyFiveB : Finset (ZMod 25) := {0, 2, 5, 7, 10, 15, 20}

/-- The renaming of the transpositions: the place in each run of five is doubled modulo 5. -/
def twentyFivePerm : Equiv.Perm (ZMod 25) :=
  { toFun := fun i => i - ((i.val % 5 : ℕ) : ZMod 25) + ((2 * (i.val % 5) % 5 : ℕ) : ZMod 25)
    invFun := fun i => i - ((i.val % 5 : ℕ) : ZMod 25) + ((3 * (i.val % 5) % 5 : ℕ) : ZMod 25)
    left_inv := by decide
    right_inv := by decide }

theorem nerveIso_twentyFive : NerveIso twentyFiveA twentyFiveB :=
  nerveIso_of_blocks twentyFivePerm (by decide +kernel) (by decide +kernel)

theorem not_affineEquiv_twentyFive : ¬ AffineEquiv twentyFiveA twentyFiveB := by decide +kernel

/-- **25 is not a BCI note clock** (Sattari, Arezoomand and Iranmanesh, Theorem 4, p. 5; here by an
explicit pair of chords of seven notes, the smallest size on 25). -/
theorem not_isBCI_twentyFive : ¬ IsBCI 25 :=
  fun h => not_affineEquiv_twentyFive (h _ _ (by decide) nerveIso_twentyFive)

/-- Five notes on 27. -/
def twentySevenA : Finset (ZMod 27) := {0, 1, 4, 9, 18}

/-- Five other notes on 27. -/
def twentySevenB : Finset (ZMod 27) := {0, 7, 9, 10, 18}

/-- The renaming of the transpositions: fixed on the multiples of 3, down 3 steps on the class of
1, up 3 steps on the class of 2. -/
def twentySevenPerm : Equiv.Perm (ZMod 27) :=
  { toFun := fun i => if i.val % 3 = 0 then i else if i.val % 3 = 1 then i - 3 else i + 3
    invFun := fun i => if i.val % 3 = 0 then i else if i.val % 3 = 1 then i + 3 else i - 3
    left_inv := by decide
    right_inv := by decide }

theorem nerveIso_twentySeven : NerveIso twentySevenA twentySevenB :=
  nerveIso_of_blocks twentySevenPerm (by decide +kernel) (by decide +kernel)

theorem not_affineEquiv_twentySeven : ¬ AffineEquiv twentySevenA twentySevenB := by
  decide +kernel

/-- **27 is not a BCI note clock** (Sattari, Arezoomand and Iranmanesh, Theorem 4, p. 5; here by an
explicit pair of chords of five notes). -/
theorem not_isBCI_twentySeven : ¬ IsBCI 27 :=
  fun h => not_affineEquiv_twentySeven (h _ _ (by decide) nerveIso_twentySeven)

/-- **No multiple of 8, 18, 25 or 27 is a BCI note clock.** -/
theorem not_isBCI_of_dvd_of_mem {m : ℕ} (hm : m ∈ ({8, 18, 25, 27} : Finset ℕ)) (hmn : m ∣ n) :
    ¬ IsBCI n := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact not_isBCI_of_eight_dvd hmn
  · exact not_isBCI_of_dvd not_isBCI_eighteen hmn
  · exact not_isBCI_of_dvd not_isBCI_twentyFive hmn
  · exact not_isBCI_of_dvd not_isBCI_twentySeven hmn

/-! ### A chord and its complement -/

private theorem image_compl_of_injective {f : ZMod n → ZMod n} (hf : Function.Injective f)
    (s : Finset (ZMod n)) : sᶜ.image f = (s.image f)ᶜ := by
  ext z
  simp only [mem_image, mem_compl]
  constructor
  · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact ha (hf hab ▸ hb)
  · intro hz
    obtain ⟨a, rfl⟩ := Finite.surjective_of_injective hf z
    exact ⟨a, fun h => hz ⟨a, h, rfl⟩, rfl⟩

/-- **The complements of two chords with the same web have the same web** (Sattari, Arezoomand
and Iranmanesh, Lemma 2, p. 6, in the form used there: complementary Haar graphs). -/
theorem NerveIso.compl {A B : Finset (ZMod n)} (hAB : A.card = B.card) (h : NerveIso A B) :
    NerveIso Aᶜ Bᶜ := by
  obtain ⟨e, h1, h2⟩ := (nerveIso_iff_blocks hAB).mp h
  have hc : ∀ x y, (A.image (x - ·)).map e.toEmbedding = B.image (y - ·) →
      (Aᶜ.image (x - ·)).map e.toEmbedding = Bᶜ.image (y - ·) := by
    intro x y hxy
    rw [image_compl_of_injective sub_right_injective, image_compl_of_injective sub_right_injective,
      ← hxy, map_eq_image, map_eq_image, image_compl_of_injective e.toEmbedding.injective]
  refine nerveIso_of_blocks e (fun x => ?_) fun y => ?_
  · obtain ⟨y, hy⟩ := h1 x
    exact ⟨y, hc x y hy⟩
  · obtain ⟨x, hx⟩ := h2 y
    exact ⟨x, hc x y hx⟩

/-- Affine images of a chord have affine complements. -/
theorem AffineEquiv.compl {A B : Finset (ZMod n)} (h : AffineEquiv A B) : AffineEquiv Aᶜ Bᶜ := by
  obtain ⟨u, v, b, huv, hb⟩ := h
  refine ⟨u, v, b, huv, ?_⟩
  have hinj : Function.Injective fun x : ZMod n => u * x + b := fun x y hxy => by
    have h1 : u * x = u * y := add_right_cancel hxy
    calc x = v * (u * x) := by rw [← mul_assoc, mul_comm v u, huv, one_mul]
      _ = v * (u * y) := by rw [h1]
      _ = y := by rw [← mul_assoc, mul_comm v u, huv, one_mul]
  rw [← hb, image_compl_of_injective hinj]

/-! ### The conjecture -/

/-- **Which note clocks are BCI (our conjecture).** The shared-note web fixes every chord up to an
affine map exactly on 9 notes and on `k`, `2 k` and `4 k` notes with `k` odd and squarefree.

`scripts/bci_note_clocks.js` confirms it for every `n ≤ 30`. The "only if" half is proved
(`IsBCI.eq_nine_or_exists`, `BCISlides`). The "if" half is proved for every `n ≤ 300` with no
hypothesis (`BCINumbers`, `BCIFourPQ`, `BCITwoTen`), and for every `n` given the classification of
finite simple groups and two facts on the sporadic ones
(`bciNoteClockConjecture_of_classification`, `BCIChevalleyLie`). -/
def BCINoteClockConjecture : Prop :=
  ∀ (n : ℕ) [NeZero n],
    IsBCI n ↔ n = 9 ∨ ∃ k, Odd k ∧ Squarefree k ∧ (n = k ∨ n = 2 * k ∨ n = 4 * k)

end OrbitCover
