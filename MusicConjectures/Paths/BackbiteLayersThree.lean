module

public import MusicConjectures.Paths.BackbiteLayersSmall3
public import MusicConjectures.Paths.BackbiteLayersSweep3

/-!
# Three notes in a layer: backbites link all rows

A ring of `m ≥ 9` layers of three notes (`Layered 3 m`), whatever its turn: **backbites link all
rows** (`backbiteLinked_layered`). The steps of the proof, for a row:

1. `exists_near`: it is linked to a row with a full gap near its first note, or to one without rungs
   (the list of the start).
2. `exists_block`: a block near the first note grows until two gaps at most are left, or rungs go
   away and the block stays (the list of the sweep while five gaps or more are free, then the lists
   for four and for three).
3. A row without rungs has all gaps full but one (`block_of_joints`).
4. All rows with the same `m - 2` full gaps are linked to one of them, `turnRow` (the lists for two
   gaps left). In this row one gap more is full, just above the block; so it also has the `m - 2`
   gaps one layer further, and the rows of these two places are linked. Going round the ring links
   all.

The question is A. Kazazi's, *Connectivity of the reconfiguration graph of Hamiltonian paths*,
arXiv:2610.05068, p. 1; the proof is ours.
-/

@[expose] public section

namespace Backbite.Layers

open List SimpleGraph
open Backbite.Tree (Row Fits Con)
open Backbite.Share (con_middle)
open Backbite.Thirds (dec)

variable {V : Type*} {G D : SimpleGraph V}

/-! ### From the small ring to the ring of layers -/

section

variable {k m s t b N : ℕ} [NeZero N] {f : ℤ → ℤ → V} (h : Layered k m t G D f) (hbs : b + s = m)
  (hk : 0 < k) (hb : 2 ≤ b) (hs : 2 ≤ s) (hN : N = k * (s + 1)) (hc : Fine k s t N)

theorem Block.mono {b b' : ℕ} {l : List V} (h : Block b f l) (hb : b' ≤ b) : Block b' f l :=
  fun j z h1 h2 => h j z (by omega) h2

omit [NeZero N] in
theorem head_back {j : ℕ} {l : List (Fin N)} (hl : HeadAt k N j l) :
    ∃ z : ℤ, (back k b f l).head? = some (f (lay b j) z) := by
  obtain ⟨c, h1, rfl⟩ := hl
  exact ⟨(c % k : ℕ), by unfold back; rw [Fold.head?_unfold, h1]; rfl⟩

include h in
/-- Every line has a number below `k`. -/
theorem Layered.exists_line (hk : 0 < k) (hm : 0 < m) (z : ℤ) :
    ∃ r < k, (r : ℤ) = z % k ∧ ∀ i, f i z = f i (r : ℕ) := by
  have hz : ((z % k).toNat : ℤ) = z % k := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  refine ⟨(z % k).toNat, ?_, hz, fun i => h.line hm i ⟨z / k, ?_⟩⟩
  · have := Int.emod_lt_of_pos z (show (0 : ℤ) < k by omega)
    omega
  · rw [hz]; have := Int.emod_add_mul_ediv z k; linarith

include h hbs hk hb hs hN hc

omit [NeZero N] in
theorem block_back {l : List (Fin N)} (hl : Held k s t N l) : Block b f (back k b f l) := by
  intro j z h1 h2
  obtain ⟨r, hr, -, e⟩ := h.exists_line hk (by omega) z
  rw [e, e]
  have lt : ∀ i ≤ 1, k * i + r < N := fun i hi => by rw [hN]; nlinarith
  have hp : isKept k (⟨k * 1 + r, lt 1 le_rfl⟩ : Fin N) (⟨k * 0 + r, lt 0 (by omega)⟩ : Fin N) =
      true := isKept_iff.mpr ⟨by simp only [mk_mod hr], .inr ⟨mk_div hr, mk_div hr⟩⟩
  have h3 := (fold h hbs hk hb hs hN hc).through_unfold hl.2 _ _ hp
  rcases stretch (f := f) hb hp with ⟨-, e⟩ | ⟨h4, -⟩
  · rw [e, isChain_map] at h3
    have h4 := (isChain_range_succ _ _).mp h3 (-(j + 1)).toNat (by omega)
    simp only [mk_mod hr] at h4
    have h5 := Share.Con.symm h4
    rw [show -((-(j + 1)).toNat : ℤ) = j + 1 by omega,
      show -(((-(j + 1)).toNat.succ : ℕ) : ℤ) = j by push_cast; omega] at h5
    exact h5
  · rw [mk_div hr] at h4; omega

omit [NeZero N] in
/-- A row with a block comes from the small ring. -/
theorem exists_back {l : List V} (hl : IsHamPath G l) (hB : Block b f l) :
    ∃ l' : List (Fin N), l = back k b f l' ∧ Held k s t N l' := by
  refine (fold h hbs hk hb hs hN hc).exists_unfold hl (fun c d hp => ?_) ?_ |>.imp fun l' h => h
  · have key : ((List.range (b + 1)).map fun i : ℕ => f (-(i : ℤ)) (c % k : ℕ)).IsChain
        fun a b => Con a b l := by
      rw [isChain_map]
      refine (isChain_range_succ _ _).mpr fun i hi => ?_
      have := hB (-((i + 1 : ℕ) : ℤ)) (c % k : ℕ) (by omega) (by omega)
      rw [show -((i + 1 : ℕ) : ℤ) + 1 = -(i : ℤ) by push_cast; ring] at this
      exact Share.Con.symm this
    rcases stretch (f := f) hb hp with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    · exact key
    · rw [isChain_reverse]
      exact key.imp fun _ _ => Share.Con.symm
  · rintro rfl
    exact absurd (hl.2.1 (f 0 0)) not_mem_nil

/-- A full gap of the small ring is a full gap. -/
theorem up_back {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ s) {l : List (Fin N)} (hl : UpAt k s t N j l)
    (z : ℤ) : Con (f (j - 1 : ℤ) z) (f j z) (back k b f l) := by
  obtain ⟨r, hr, -, e⟩ := h.exists_line hk (by omega) z
  rw [e, e]
  have lt : ∀ i ≤ s, ∀ r < k, k * i + r < N := fun i hi r hr => by rw [hN]; nlinarith
  have h2 := hl r hr
  by_cases e1 : j = s
  · subst e1
    have e2 : (ring k j t).up (k * j + r) = k * 0 + (r + t) % k := by
      change (bif Nat.blt (k * j + r) (k * j) then _ else (k * j + r - k * j + t) % k) = _
      rw [show Nat.blt (k * j + r) (k * j) = false by
        rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega]
      rw [Bool.cond_false, Nat.add_sub_cancel_left]; omega
    have hr' : (r + t) % k < k := Nat.mod_lt _ hk
    rw [e2] at h2
    have h3 := (fold h hbs hk hb hs hN hc).con_unfold h2 (by
      simp only [Fin.ofNat, Nat.mod_eq_of_lt (lt _ le_rfl r hr),
        Nat.mod_eq_of_lt (lt 0 (by omega) _ hr'), isKept_iff, mk_div hr, mk_div hr']
      omega)
    simp only [Fin.ofNat, Nat.mod_eq_of_lt (lt _ le_rfl r hr),
        Nat.mod_eq_of_lt (lt 0 (by omega) _ hr'), spot, mk_div hr, mk_div hr', mk_mod hr,
        mk_mod hr', lay] at h3
    rw [ite_eq_right (by omega), ite_eq_left trivial] at h3
    have h4 := h.turn (-b) r
    rw [show (-b + m : ℤ) = j by omega] at h4
    rw [h4, h.line (by omega) (-b) (l' := ((r + t) % k : ℕ))]
    · exact h3
    · rw [← dvd_neg, neg_sub]
      exact_mod_cast (dvd_sub_iff hr').mpr rfl
  · have e2 : (ring k s t).up (k * j + r) = k * (j + 1) + r := by
      change (bif Nat.blt (k * j + r) (k * s) then k * j + r + k else _) = _
      rw [show Nat.blt (k * j + r) (k * s) = true by
        rw [Nat.blt_eq]; nlinarith [lt_of_le_of_ne hj e1]]
      rw [Bool.cond_true]; ring
    rw [e2] at h2
    have l1 := lt j hj r hr
    have l2 := lt (j + 1) (by omega) r hr
    have h3 := (fold h hbs hk hb hs hN hc).con_unfold h2 (by
      simp only [Fin.ofNat, Nat.mod_eq_of_lt l1, Nat.mod_eq_of_lt l2, isKept_iff, mk_div hr]
      omega)
    simp only [Fin.ofNat, Nat.mod_eq_of_lt l1, Nat.mod_eq_of_lt l2, spot, mk_div hr, mk_mod hr,
      lay] at h3
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.cast_succ, add_sub_cancel_right] at h3
    exact h3

omit hbs hk hb hs hN hc h in
/-- One more full gap above the block. -/
theorem block_up {l : List V} (hB : Block b f l) (hu : ∀ z, Con (f 0 z) (f 1 z) l) :
    Block (b + 1) (fun i z => f (1 + i) (0 + z)) l := by
  intro j z h1 h2
  dsimp only
  by_cases e : j = -1
  · subst e; simpa using hu z
  · have := hB (1 + j) (0 + z) (by push_cast at h1; omega) (by omega)
    rwa [add_assoc] at this

omit hbs hk hb hs hN hc h in
/-- One more full gap below the block: the ring is seen upside down. -/
theorem block_down {l : List V} (hB : Block b f l) (hu : ∀ z, Con (f (-b - 1) z) (f (-b) z) l) :
    Block (b + 1) (fun i z => f (-b - 1 + -1 * i) (0 + 1 * z)) l := by
  intro j z h1 h2
  dsimp only
  push_cast at h1
  by_cases e : j = -1
  · subst e
    have := Share.Con.symm (hu (0 + 1 * z))
    rwa [show (-b : ℤ) = -b - 1 + -1 * -1 by ring,
      show (-b - 1 + -1 * -1 - 1 : ℤ) = -b - 1 + -1 * (-1 + 1) by ring] at this
  · have := Share.Con.symm (hB (-b - 1 + -1 * (j + 1)) (0 + 1 * z) (by omega) (by omega))
    rwa [show (-b - 1 + -1 * (j + 1) + 1 : ℤ) = -b - 1 + -1 * j by ring] at this

/-- **What the lists for four and for three gaps give**, on the ring of layers. -/
theorem of_wound {l : List (Fin N)} (hw : Wound k s t N b G f l) :
    ∃ l₂, Linked G (back k b f l) l₂ ∧
      ((joints D l₂ < joints D (back k b f l) ∧ Near b f l₂) ∨ Near (b + 1) f l₂ ∨
        (s = 3 ∧ ∃ f', View f f' ∧ Block (b + 1) f' l₂)) := by
  have F := fold h hbs hk hb hs hN hc
  obtain ⟨l', h1, h2, h3⟩ := hw
  refine ⟨_, h2, ?_⟩
  have hB := block_back h hbs hk hb hs hN hc h1
  have hj : ∀ l, joints D (back k b f l) = joints (cellRail (ring k s t) N) l :=
    F.joints_unfold
  have hm : ((b : ℤ) + s) = m := by exact_mod_cast hbs
  -- the layer above the last free one is the first of the block
  have wrap : ∀ i z, f (i + m) z = f i (z + t) := h.turn
  have up1 : UpAt k s t N 1 l' → ∀ z, Con (f 0 z) (f 1 z) (back k b f l') := fun hu z => by
    simpa using up_back h hbs hk hb hs hN hc le_rfl (by omega) hu z
  have upS : UpAt k s t N s l' → ∀ z, Con (f (-b - 1) z) (f (-b) z) (back k b f l') := by
    intro hu z
    have := up_back h hbs hk hb hs hN hc (by omega) le_rfl hu (z - t)
    rwa [show (s - 1 : ℤ) = -b - 1 + m by omega, show (s : ℤ) = -b + m by omega, wrap, wrap,
      sub_add_cancel] at this
  have v1 : View f fun i z => f (1 + i) (0 + z) := .shift f 1 0
  have v2 : ∀ i₀ : ℤ, View f fun i z => f (i₀ + -1 * i) (0 + 1 * z) := fun i₀ =>
    ⟨i₀, 0, -1, 1, .inr rfl, .inl rfl, fun _ _ => rfl⟩
  rcases h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩
  · refine .inl ⟨by rw [hj, hj]; exact h4, ?_⟩
    rcases h5 with (h5 | h5) | h5 | h5 <;> obtain ⟨z, h6⟩ := head_back (b := b) (f := f) h5
    · exact ⟨f, .refl f, hB, 0, z, .inl rfl, by simpa [lay] using h6⟩
    · exact ⟨f, .refl f, hB, 1, z, .inr rfl, by simpa [lay] using h6⟩
    -- the first note is at the other end of the block
    all_goals
      refine ⟨_, v2 (-b), fun j z h7 h8 => ?_, ?_⟩
      · have := Share.Con.symm (hB (-b + -1 * (j + 1)) (0 + 1 * z) (by omega) (by omega))
        rwa [show (-b + -1 * (j + 1) + 1 : ℤ) = -b + -1 * j by ring] at this
    · exact ⟨0, z, .inl rfl, by simpa [lay] using h6⟩
    · refine ⟨1, z + t, .inr rfl, ?_⟩
      rw [h6, lay, ite_eq_right (by omega), show (s - 1 : ℤ) = -b + -1 * 1 + m by omega, wrap]
      simp
  · refine .inr (.inl ⟨_, v1, block_up hB (up1 h4), ?_⟩)
    rcases h5 with h5 | h5 <;> obtain ⟨z, h6⟩ := head_back (b := b) (f := f) h5
    · exact ⟨0, z, .inl rfl, by simpa [lay] using h6⟩
    · exact ⟨1, z, .inr rfl, by simpa [lay] using h6⟩
  · refine .inr (.inl ⟨_, v2 (-b - 1), block_down hB (upS h4), ?_⟩)
    rcases h5 with h5 | h5 <;> obtain ⟨z, h6⟩ := head_back (b := b) (f := f) h5
    · refine ⟨0, z + t, .inl rfl, ?_⟩
      rw [h6, lay, ite_eq_right (by omega), show (s - 1 : ℤ) = -b - 1 + -1 * 0 + m by omega, wrap]
      simp
    · by_cases e : s = 2
      · subst e
        refine ⟨1, z + t, .inr rfl, ?_⟩
        rw [h6, lay, ite_eq_right (by omega), show (((2 - 1 : ℕ) : ℤ) - 1) = -b - 1 + -1 * 1 + m by
          push_cast; omega, wrap]
        simp
      · refine ⟨1, z + t, .inr rfl, ?_⟩
        rw [h6, lay, ite_eq_right (by omega), show (((s - 1 : ℕ) : ℤ) - 1) = -b - 1 + -1 * 1 + m by
          omega, wrap]
        simp
  · refine .inr (.inr ⟨h4, ?_⟩)
    rcases h5 with h5 | h5
    · exact ⟨_, v1, block_up hB (up1 h5)⟩
    · exact ⟨_, v2 (-b - 1), block_down hB (upS h5)⟩

end

/-! ### Rows without rungs -/

section

variable {k m : ℕ} {t : ℤ} {f : ℤ → ℤ → V} (h : Layered k m t G D f)
include h

/-- Inside a row without rungs, a note stands between the two notes of its line. -/
theorem con_of_rails {l : List V} (hn : l.Nodup) (hc : l.IsChain D.Adj) {x y : V}
    (hx : l.head? = some x) (hy : l.getLast? = some y) {i z : ℤ} (hv : f i z ∈ l)
    (h1 : f i z ≠ x) (h2 : f i z ≠ y) :
    Con (f i z) (f (i + 1) z) l ∧ Con (f i z) (f (i - 1) z) l := by
  obtain ⟨A, B, rfl⟩ := append_of_mem hv
  rcases eq_nil_or_concat A with rfl | ⟨A, a, rfl⟩
  · exact absurd (by simpa using hx) h1
  rcases B with _ | ⟨b, B⟩
  · exact absurd (by simpa using hy) h2
  rw [concat_eq_append] at *
  have e : A ++ [a] ++ f i z :: b :: B = A ++ a :: f i z :: b :: B := by simp
  rw [e] at hn hc ⊢
  have h3 := isChain_cons_cons.mp (isChain_append.mp hc).2.1
  have h4 := h.rail.mp h3.1.symm
  have h5 := h.rail.mp (isChain_cons_cons.mp h3.2).1
  have h6 : a ≠ b := by
    rintro rfl
    have := (nodup_append.mp hn).2.1
    simp at this
  have ca : Con (f i z) a (A ++ a :: f i z :: b :: B) := ⟨A, b :: B, .inr rfl⟩
  have cb : Con (f i z) b (A ++ a :: f i z :: b :: B) := ⟨A ++ [a], B, .inl (by simp)⟩
  rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5
  · exact absurd (h4.trans h5.symm) h6
  · exact ⟨h4 ▸ ca, h5 ▸ cb⟩
  · exact ⟨h5 ▸ cb, h4 ▸ ca⟩
  · exact absurd (h4.trans h5.symm) h6

/-- **A row without rungs** has `m - 2` full gaps in a line. -/
theorem block_of_joints (hm : 3 ≤ m) {l : List V} (hl : IsHamPath G l) (hj : joints D l = 0) :
    ∃ i : ℤ, Block (m - 2) (fun j z => f (i + j) z) l := by
  have hc := joints_eq_zero.mp hj
  have h0 : l ≠ [] := by rintro rfl; exact absurd (hl.2.1 (f 0 0)) not_mem_nil
  obtain ⟨x, hx⟩ := exists_head h0
  obtain ⟨y, hy⟩ := exists_last h0
  obtain ⟨i₀, l₀, rfl⟩ := h.surj x
  -- a rail is in the row, unless its notes are the two ends
  have key : ∀ i z, ¬(f i z = f i₀ l₀ ∧ f (i + 1) z = y) → ¬(f i z = y ∧ f (i + 1) z = f i₀ l₀) →
      Con (f i z) (f (i + 1) z) l := by
    intro i z h1 h2
    have ne : f i z ≠ f (i + 1) z := (h.rail.mpr (.inl rfl)).ne
    by_cases h3 : f i z ≠ f i₀ l₀ ∧ f i z ≠ y
    · exact (con_of_rails h hl.1 hc hx hy (hl.2.1 _) h3.1 h3.2).1
    · have h4 : f (i + 1) z ≠ f i₀ l₀ ∧ f (i + 1) z ≠ y := by
        by_cases h5 : f i z = f i₀ l₀
        · exact ⟨fun h6 => ne (h5.trans h6.symm), fun h6 => h1 ⟨h5, h6⟩⟩
        · have h6 : f i z = y := by by_contra h6; exact h3 ⟨h5, h6⟩
          exact ⟨fun h7 => h2 ⟨h6, h7⟩, fun h7 => ne (h6.trans h7.symm)⟩
      have := (con_of_rails h hl.1 hc hx hy (hl.2.1 _) h4.1 h4.2).2
      rw [add_sub_cancel_right] at this
      exact Share.Con.symm this
  by_cases e : y = f (i₀ + 1) l₀
  · refine ⟨i₀, fun j z h1 h2 => ?_⟩
    dsimp only
    rw [← add_assoc]
    refine key _ _ ?_ ?_ <;> rintro ⟨h3, h4⟩ <;> rw [e] at *
    · have := ((h.eq (by rw [abs_lt]; omega)).mp h4).1; omega
    · have := ((h.eq (by rw [abs_lt]; omega)).mp h3).1; omega
  · refine ⟨i₀ + (m - 2 : ℕ), fun j z h1 h2 => ?_⟩
    dsimp only
    rw [← add_assoc]
    refine key _ _ ?_ ?_ <;> rintro ⟨h3, h4⟩
    · obtain ⟨h5, h6⟩ := (h.eq (by rw [abs_lt]; omega)).mp h3
      rw [h5] at h4
      exact e (h4.symm.trans (h.line (by omega) _ h6))
    · have := ((h.eq (by rw [abs_lt]; omega)).mp h4).1; omega

end

/-! ### Three notes in a layer -/

theorem fine340 : Fine 3 4 0 15 := by decide +kernel
theorem fine341 : Fine 3 4 1 15 := by decide +kernel
theorem fine330 : Fine 3 3 0 12 := by decide +kernel
theorem fine331 : Fine 3 3 1 12 := by decide +kernel
theorem fine320 : Fine 3 2 0 9 := by decide +kernel
theorem fine321 : Fine 3 2 1 9 := by decide +kernel

section

variable {m : ℕ} {t : ℤ} {f : ℤ → ℤ → V}

/-- Only the rest of the turn modulo `k` counts. -/
theorem Layered.congr {k : ℕ} {t t' : ℤ} (h : Layered k m t G D f) (hm : 0 < m)
    (ht : (k : ℤ) ∣ t - t') : Layered k m t' G D f :=
  ⟨h.adj, h.rail, h.eq, fun i l => (h.turn i l).trans
    (h.line hm i (by rwa [add_sub_add_left_eq_sub])), h.surj⟩

/-- With three lines, the turn may be taken `0` or `1`, and any line first. -/
theorem exists_turn (h : Layered 3 m t G D f) (hm : 0 < m) (z : ℤ) :
    ∃ b : ℤ, (b = 1 ∨ b = -1) ∧
      (Layered 3 m ((0 : ℕ) : ℤ) G D (fun i l => f (0 + 1 * i) (z + b * l)) ∨
        Layered 3 m ((1 : ℕ) : ℤ) G D (fun i l => f (0 + 1 * i) (z + b * l))) := by
  have h1 := h.shift 0 z
  have h2 := h1.mirror
  have : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases this with e | e | e
  · exact ⟨1, .inl rfl, .inl (by simpa using h1.congr hm (t' := 0) (by push_cast; omega))⟩
  · exact ⟨1, .inl rfl, .inr (by simpa using h1.congr hm (t' := 1) (by push_cast; omega))⟩
  · exact ⟨-1, .inr rfl, .inr (by simpa using h2.congr hm (t' := 1) (by push_cast; omega))⟩

/-- A row whose first note, then two gaps, are given. -/
theorem fits_one {W : Type*} (g : ℕ → W) {c : ℕ} {l : List W} (h : l.head? = some (g c)) :
    Fits g [some c, none] l := by
  rcases l with _ | ⟨x, l⟩
  · simp at h
  · obtain rfl : x = g c := by simpa using h
    exact ⟨l, rfl, l, [], by simp, rfl⟩

theorem fits_two {g : ℕ → V} {c d : ℕ} (l : List V) :
    Fits g [some c, some d, none] (g c :: g d :: l) := ⟨_, rfl, l, rfl, l, [], by simp, rfl⟩

/-- **The start.** Every row leads to one with a full gap near its first note, or without rungs. -/
theorem exists_near (h : Layered 3 m t G D f) (hm : 9 ≤ m) (n : ℕ) :
    ∀ l, IsHamPath G l → joints D l ≤ n →
      ∃ l', Linked G l l' ∧ (joints D l' = 0 ∨ Near 1 f l') := by
  induction n with
  | zero => exact fun l _ h0 => ⟨l, .refl, .inl (by omega)⟩
  | succ n ih =>
    intro l hl hn
    rcases Nat.eq_zero_or_pos (joints D l) with h0 | h0
    · exact ⟨l, .refl, .inl h0⟩
    have done : ∀ {f' : ℤ → ℤ → V}, View f f' → ∀ i < 114, Fits (nt 3 f') (dec (start3.get i)) l →
        ∃ l', Linked G l l' ∧ (joints D l' = 0 ∨ Near 1 f l') := by
      intro f' hv i hi hf
      obtain ⟨t', -, h'⟩ := hv.layered h
      obtain ⟨l₁, h1, h2⟩ := started (G := G) (D := D) (m := m) (by norm_num) (by norm_num)
        (by omega) (by norm_num) start3_ok i hi t' f' l h' hl hf h0
      rcases h2 with h2 | h2
      · obtain ⟨l₂, h3, h4⟩ := ih l₁ (h1.isHamPath hl) (by omega)
        exact ⟨l₂, h1.trans h3, h4⟩
      · exact ⟨l₁, h1, .inr (h2.of_view hv)⟩
    have r := start3_roots
    simp only [List.range_succ_eq_map, List.range_zero, map_cons, map_nil, cons.injEq] at r
    -- the first two notes
    obtain ⟨x, l, rfl⟩ : ∃ x l', l = x :: l' := by
      cases l with
      | nil => simp [joints] at h0
      | cons x l => exact ⟨x, l, rfl⟩
    obtain ⟨y, l, rfl⟩ : ∃ y l', l = y :: l' := by
      cases l with
      | nil => simp [joints] at h0
      | cons y l => exact ⟨y, l, rfl⟩
    obtain ⟨i₀, l₀, rfl⟩ := h.surj x
    have step : ∀ a b : ℤ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
        View f fun i l => f (i₀ + a * i) (l₀ + b * l) := fun a b ha hb =>
      ⟨i₀, l₀, a, b, ha, hb, fun _ _ => rfl⟩
    rcases h.adj.mp (isChain_cons_cons.mp hl.2.2).1 with rfl | rfl | rfl | rfl
    · refine done (step 1 1 (.inl rfl) (.inl rfl)) 113 (by norm_num) ?_
      rw [show dec (start3.get 113) = [some 12, some 15, none] from r.2.1]
      simpa [nt] using fits_two (g := nt 3 fun i l => f (i₀ + 1 * i) (l₀ + 1 * l)) (c := 12)
        (d := 15) l
    · refine done (step (-1) 1 (.inr rfl) (.inl rfl)) 113 (by norm_num) ?_
      rw [show dec (start3.get 113) = [some 12, some 15, none] from r.2.1]
      simpa [nt, sub_eq_add_neg] using
        fits_two (g := nt 3 fun i l => f (i₀ + -1 * i) (l₀ + 1 * l)) (c := 12) (d := 15) l
    · refine done (step 1 1 (.inl rfl) (.inl rfl)) 112 (by norm_num) ?_
      rw [show dec (start3.get 112) = [some 12, some 13, none] from r.1]
      simpa [nt] using fits_two (g := nt 3 fun i l => f (i₀ + 1 * i) (l₀ + 1 * l)) (c := 12)
        (d := 13) l
    · refine done (step 1 (-1) (.inl rfl) (.inr rfl)) 112 (by norm_num) ?_
      rw [show dec (start3.get 112) = [some 12, some 13, none] from r.1]
      simpa [nt, sub_eq_add_neg] using
        fits_two (g := nt 3 fun i l => f (i₀ + 1 * i) (l₀ + -1 * l)) (c := 12) (d := 13) l

/-- A block seen from anywhere is a block above some layer. -/
theorem exists_shift {b : ℕ} {f' : ℤ → ℤ → V} {l : List V} (hv : View f f') (hB : Block b f' l) :
    ∃ i : ℤ, Block b (fun j z => f (i + j) z) l := by
  obtain ⟨i, l₀, a, c, ha, hc, e⟩ := hv
  have key : ∀ j z : ℤ, -b ≤ j → j < 0 → Con (f (i + a * j) z) (f (i + a * (j + 1)) z) l := by
    intro j z h1 h2
    have := hB j (c * (z - l₀)) h1 h2
    rw [e, e] at this
    rcases hc with rfl | rfl <;> simpa using this
  rcases ha with rfl | rfl
  · refine ⟨i, fun j z h1 h2 => ?_⟩
    simpa using key j z h1 h2
  · refine ⟨i + b, fun j z h1 h2 => ?_⟩
    have := Share.Con.symm (key (-1 - b - j) z (by omega) (by omega))
    dsimp only
    rwa [show i + -1 * (-1 - b - j + 1) = i + b + j by ring,
      show i + -1 * (-1 - b - j) = i + b + (j + 1) by ring] at this

/-- The lists for four and for three gaps left, on a row with its first note near the block. -/
theorem last_step {t s b N : ℕ} [NeZero N] {g : ℤ → ℤ → V} (h : Layered 3 m t G D g)
    (hbs : b + s = m) (hb : 2 ≤ b) (hs : 2 ≤ s) (hN : N = 3 * (s + 1)) (hc : Fine 3 s t N)
    {B : Lean.RArray ℕ} {n : ℕ}
    (hB : ∀ i < n + 2, ∃ ops, passes (ring 3 s t) (last 3 s t B) B i ops = true)
    (hr : (List.range 2).map (fun i => dec (B.get (n + i))) = [[some 3, none], [some 6, none]])
    {l : List V} (hl : IsHamPath G l) (hBl : Block b g l)
    (hx : l.head? = some (g 0 0) ∨ l.head? = some (g 1 0)) :
    ∃ l₂, Linked G l l₂ ∧ ((joints D l₂ < joints D l ∧ Near b g l₂) ∨ Near (b + 1) g l₂ ∨
        (s = 3 ∧ ∃ f', View g f' ∧ Block (b + 1) f' l₂)) := by
  obtain ⟨l', rfl, hl'⟩ := exists_back h hbs (by norm_num) hb hs hN hc hl hBl
  refine of_wound h hbs (by norm_num) hb hs hN hc ?_
  have F := fold h hbs (by norm_num) hb hs hN hc
  simp only [List.range_succ_eq_map, List.range_zero, map_cons, map_nil, cons.injEq] at hr
  have head : ∀ c < 9, spot 3 b g c = g (lay b (c / 3)) (c % 3 : ℕ) →
      (back 3 b g l').head? = some (g (lay b (c / 3)) (c % 3 : ℕ)) →
      l'.head? = some (Fin.ofNat N c) := by
    intro c hc9 e hx
    unfold back at hx
    rw [Fold.head?_unfold, ← e, Option.map_eq_some_iff] at hx
    obtain ⟨d, h1, h2⟩ := hx
    rw [h1]
    congr 1
    refine F.inj (h2.trans ?_)
    rw [show ((Fin.ofNat N c : Fin N) : ℕ) = c from Nat.mod_eq_of_lt (by omega)]
  have all := wound h hbs (by norm_num) hb hs hN hc hB
  rcases hx with hx | hx
  · refine all n (by omega) l' hl' ?_
    rw [show dec (B.get n) = [some 3, none] from hr.1]
    exact fits_one _ (head 3 (by norm_num) rfl (by simpa [lay] using hx))
  · refine all (n + 1) (by omega) l' hl' ?_
    rw [show dec (B.get (n + 1)) = [some 6, none] from hr.2.1]
    exact fits_one _ (head 6 (by norm_num) rfl (by simpa [lay] using hx))

/-- **The block grows**: a row with a full gap near its first note leads to one with a block of
`m - 2` full gaps. -/
theorem exists_block (h : Layered 3 m t G D f) (hm : 9 ≤ m) (n : ℕ) :
    ∀ c b l, m - b ≤ n → joints D l ≤ c → 1 ≤ b → IsHamPath G l → Near b f l →
      ∃ l', Linked G l l' ∧ ∃ i : ℤ, Block (m - 2) (fun j z => f (i + j) z) l' := by
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ihc =>
  intro b l hn hc hb hl hnear
  obtain ⟨f', hv, hB, u, z, hu, hx⟩ := hnear
  by_cases hb2 : m - 2 ≤ b
  · obtain ⟨i, h1⟩ := exists_shift hv hB
    exact ⟨l, .refl, i, h1.mono hb2⟩
  -- what each list gives is enough
  have fewer : ∀ {l₁}, Linked G l l₁ → joints D l₁ < joints D l → Near b f l₁ →
      ∃ l', Linked G l l' ∧ ∃ i : ℤ, Block (m - 2) (fun j z => f (i + j) z) l' := by
    intro l₁ h1 h2 h3
    obtain ⟨l₂, h4, h5⟩ := ihc (joints D l₁) (by omega) b l₁ hn le_rfl hb (h1.isHamPath hl) h3
    exact ⟨l₂, h1.trans h4, h5⟩
  have grown : ∀ {l₁ b'}, Linked G l l₁ → b < b' → Near b' f l₁ →
      ∃ l', Linked G l l' ∧ ∃ i : ℤ, Block (m - 2) (fun j z => f (i + j) z) l' := by
    intro l₁ b' h1 h2 h3
    obtain ⟨l₂, h4, h5⟩ := ihn (m - b') (by omega) _ b' l₁ le_rfl le_rfl (by omega)
      (h1.isHamPath hl) h3
    exact ⟨l₂, h1.trans h4, h5⟩
  obtain ⟨t', -, h'⟩ := hv.layered h
  obtain ⟨g, hg, hvg, hBg, hxg⟩ : ∃ g : ℤ → ℤ → V,
      (Layered 3 m ((0 : ℕ) : ℤ) G D g ∨ Layered 3 m ((1 : ℕ) : ℤ) G D g) ∧ View f g ∧
        Block b g l ∧ (l.head? = some (g 0 0) ∨ l.head? = some (g 1 0)) := by
    obtain ⟨a, ha, hg⟩ := exists_turn h' (by omega) z
    refine ⟨_, hg, hv.trans ⟨0, z, 1, a, .inl rfl, ha, fun _ _ => rfl⟩, fun j y h1 h2 => ?_, ?_⟩
    · simpa using hB j (z + a * y) h1 h2
    · rcases hu with rfl | rfl
      · exact .inl (by simpa using hx)
      · exact .inr (by simpa using hx)
  have use : ∀ {s : ℕ}, (∃ l₂, Linked G l l₂ ∧
      ((joints D l₂ < joints D l ∧ Near b g l₂) ∨ Near (b + 1) g l₂ ∨
        (s = 3 ∧ ∃ f', View g f' ∧ Block (b + 1) f' l₂))) → (s = 3 → b + 1 = m - 2) →
      ∃ l', Linked G l l' ∧ ∃ i : ℤ, Block (m - 2) (fun j z => f (i + j) z) l' := by
    rintro s ⟨l₂, h1, ⟨h2, h3⟩ | h3 | ⟨h2, f₂, h3, h4⟩⟩ hs
    · exact fewer h1 h2 (h3.of_view hvg)
    · exact grown h1 (Nat.lt_succ_self b) (h3.of_view hvg)
    · obtain ⟨i, h5⟩ := exists_shift (hvg.trans h3) h4
      exact ⟨l₂, h1, i, h5.mono (hs h2).ge⟩
  by_cases hb5 : b + 5 ≤ m
  · -- the sweep
    have r := sweep3_roots
    simp only [List.range_succ_eq_map, List.range_zero, map_cons, map_nil, cons.injEq] at r
    obtain ⟨t₁, hgt⟩ : ∃ t₁, Layered 3 m t₁ G D g := hg.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    have all := swept (G := G) (D := D) (m := m) (b := b) (by norm_num) (by norm_num) (by omega)
      hb hb5 sweep3_ok
    have done : Grown m b G D g l := by
      rcases hxg with hxg | hxg
      · refine all 1077 (by norm_num) t₁ g l hgt hl hBg ?_
        rw [show dec (sweep3.get 1077) = [some 12, none] from r.1]
        exact fits_one _ hxg
      · refine all 1078 (by norm_num) t₁ g l hgt hl hBg ?_
        rw [show dec (sweep3.get 1078) = [some 15, none] from r.2.1]
        exact fits_one _ hxg
    obtain ⟨l₁, h1, ⟨h2, h3⟩ | ⟨b', h2, -, h3⟩⟩ := done
    · exact fewer h1 h2 (h3.of_view hvg)
    · exact grown h1 h2 (h3.of_view hvg)
  by_cases hb4 : b + 4 = m
  · have : NeZero 15 := ⟨by norm_num⟩
    refine use (s := 4) ?_ (by norm_num)
    rcases hg with hg | hg
    · exact last_step hg hb4 (by omega) (by norm_num) rfl fine340 last340_ok last340_roots hl hBg
        hxg
    · exact last_step hg hb4 (by omega) (by norm_num) rfl fine341 last341_ok last341_roots hl hBg
        hxg
  · have hb3 : b + 3 = m := by omega
    refine use (s := 3) ?_ (by omega)
    rcases hg with hg | hg
    · exact last_step hg hb3 (by omega) (by norm_num) rfl fine330 last330_ok last330_roots hl hBg
        hxg
    · exact last_step hg hb3 (by omega) (by norm_num) rfl fine331 last331_ok last331_roots hl hBg
        hxg

/-! ### Going round -/

/-- The row that the rows with the same block are linked to. -/
noncomputable def turnRow (m : ℕ) (f : ℤ → ℤ → V) : List V :=
  back 3 (m - 2) f (row3.map (Fin.ofNat 9))

theorem fits_map {W : Type*} (g : ℕ → W) (T : List ℕ) : Fits g (T.map some) (T.map g) := by
  induction T with
  | nil => rfl
  | cons a T ih => exact ⟨_, rfl, ih⟩

/-- Rows with the same `m - 2` full gaps are linked, and one of them has the next gap too. -/
theorem gather {t : ℕ} (hm : 9 ≤ m) (h : Layered 3 m t G D f) (hc : Fine 3 2 t 9)
    {B : Lean.RArray ℕ} {n : ℕ}
    (hB : ∀ i < n + 9, ∃ ops, passes (ring 3 2 t) (whole 3 2 t row3 B) B i ops = true)
    (hr : ∀ c < 9, dec (B.get (n + c)) = [some c, none])
    (hu : fullUp (ring 3 2 t) 1 (row3.map some) = true) {l : List V} (hl : IsHamPath G l)
    (hBl : Block (m - 2) f l) :
    Linked G l (turnRow m f) ∧ Block (m - 2) (fun j z => f (1 + j) z) (turnRow m f) := by
  have hbs : m - 2 + 2 = m := by omega
  have hb : 2 ≤ m - 2 := by omega
  obtain ⟨l', rfl, hl'⟩ := exists_back (N := 9) h hbs (by norm_num) hb le_rfl rfl hc hl hBl
  obtain ⟨c, hx⟩ : ∃ c, l'.head? = some c :=
    exists_head (by rintro rfl; exact absurd (hl'.1.2.1 0) not_mem_nil)
  obtain ⟨h1, h2⟩ := gathered h hbs (by norm_num) hb le_rfl rfl hc hB (n + c) (by omega) l' hl' (by
    rw [hr c c.isLt]
    exact fits_one _ (by rw [hx]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt c.isLt).symm))
  refine ⟨h1, ?_⟩
  have h3 := fullUp_spec (N := 9) hu (fits_map _ row3)
  have h4 := block_up (block_back h hbs (by norm_num) hb le_rfl rfl hc h2) fun z => by
    simpa using up_back h hbs (by norm_num) hb le_rfl rfl hc le_rfl (by norm_num) h3 z
  exact fun j z h5 h6 => by simpa [turnRow] using h4 j z (by push_cast; omega) h6

/-- The first places of the lists for two gaps left. -/
theorem whole30_first : ∀ c < 9, dec (whole30.get (384 + c)) = [some c, none] := by
  decide +kernel

theorem whole31_first : ∀ c < 9, dec (whole31.get (512 + c)) = [some c, none] := by
  decide +kernel

theorem fullUp_row30 : fullUp (ring 3 2 0) 1 (row3.map some) = true := by decide +kernel

theorem fullUp_row31 : fullUp (ring 3 2 1) 1 (row3.map some) = true := by decide +kernel

/-- **Backbites link all rows on a ring of `m ≥ 9` layers of three notes**, whatever its turn. -/
theorem backbiteLinked_layered (h : Layered 3 m t G D f) (hm : 9 ≤ m) : BackbiteLinked G := by
  obtain ⟨g, hg⟩ : ∃ g : ℤ → ℤ → V,
      Layered 3 m ((0 : ℕ) : ℤ) G D g ∨ Layered 3 m ((1 : ℕ) : ℤ) G D g := by
    obtain ⟨a, -, hg⟩ := exists_turn h (by omega) 0
    exact ⟨_, hg⟩
  obtain ⟨t₁, hgt⟩ : ∃ t₁, Layered 3 m t₁ G D g := hg.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  -- one place
  have one : ∀ (i : ℤ) l, IsHamPath G l → Block (m - 2) (fun j z => g (i + j) z) l →
      Linked G l (turnRow m fun j z => g (i + j) z) ∧
        Block (m - 2) (fun j z => g (i + 1 + j) z) (turnRow m fun j z => g (i + j) z) := by
    intro i l hl hB
    simp only [add_assoc]
    rcases hg with hg | hg
    · have hs := hg.shift i 0
      simp only [zero_add] at hs
      exact gather hm hs fine320 whole30_ok whole30_first fullUp_row30 hl hB
    · have hs := hg.shift i 0
      simp only [zero_add] at hs
      exact gather hm hs fine321 whole31_ok whole31_first fullUp_row31 hl hB
  -- going round
  have on : ∀ (n : ℕ) (i : ℤ) l, IsHamPath G l → Block (m - 2) (fun j z => g (i + j) z) l →
      Linked G l (turnRow m fun j z => g (i + n + j) z) := by
    intro n
    induction n with
    | zero => intro i l hl hB; simpa using (one i l hl hB).1
    | succ n ih =>
      intro i l hl hB
      obtain ⟨h1, h2⟩ := one i l hl hB
      have := ih (i + 1) _ (h1.isHamPath hl) h2
      rw [show i + ((n + 1 : ℕ) : ℤ) = i + 1 + n by push_cast; ring]
      exact h1.trans this
  -- every row leads to such a place
  have go : ∀ l, IsHamPath G l →
      ∃ l', Linked G l l' ∧ ∃ i : ℤ, Block (m - 2) (fun j z => g (i + j) z) l' := by
    intro l hl
    obtain ⟨l₁, h1, h2 | h2⟩ := exists_near hgt hm _ l hl le_rfl
    · exact ⟨l₁, h1, block_of_joints hgt (by omega) (h1.isHamPath hl) h2⟩
    · obtain ⟨l₂, h3, h4⟩ := exists_block hgt hm _ _ 1 l₁ le_rfl le_rfl le_rfl (h1.isHamPath hl) h2
      exact ⟨l₂, h1.trans h3, h4⟩
  intro l l' hl hl'
  obtain ⟨l₁, h1, i, h2⟩ := go l hl
  obtain ⟨l₂, h3, j, h4⟩ := go l' hl'
  have h5 := h1.trans (on (j - i).toNat i l₁ (h1.isHamPath hl) h2)
  have h6 := h3.trans (on (i - j).toNat j l₂ (h3.isHamPath hl') h4)
  rw [show i + ((j - i).toNat : ℤ) = j + ((i - j).toNat : ℤ) by omega] at h5
  exact h5.trans (h6.symm hl')

end

end Backbite.Layers
