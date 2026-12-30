module

public import MusicConjectures.Paths.BackbiteFold
public import MusicConjectures.Paths.BackbiteLayersRules

/-!
# Notes in layers: the last layers

When a block of full gaps leaves only `s` gaps free, its rails are folded (`BackbiteFold`): its
first and last layers become the layers `0` and `1` of a small ring of `s + 1` layers, and the backbites
take away no rail between them. So the size of the block does not matter, and one finite list of
cases for each `s` and each turn `t` is enough (`BackbiteLayersLast` has their rules).

* `fold`: the ring of layers with the rails of a block folded is the small ring.

The question is A. Kazazi's, *Connectivity of the reconfiguration graph of Hamiltonian paths*,
arXiv:2610.05068, p. 1; the proof is ours.
-/

@[expose] public section

namespace Backbite.Layers

open List SimpleGraph
open Backbite.Tree (Row Fits Con con con_spec force force_eq forceRow forceRow_eq)
open Backbite.Share (emb emb_spec con_append)
open Backbite.Thirds (dec every every_spec)

/-! ### The small ring -/

/-- The step between the two ends of the block, on the same line. -/
def isKept (k a b : ℕ) : Bool :=
  Nat.beq (Nat.mod a k) (Nat.mod b k) &&
    ((Nat.beq (Nat.div a k) 0 && Nat.beq (Nat.div b k) 1) ||
      (Nat.beq (Nat.div a k) 1 && Nat.beq (Nat.div b k) 0))

/-- `isKept`, in words. -/
theorem isKept_iff {k a b : ℕ} : isKept k a b = true ↔
    a % k = b % k ∧ (a / k = 0 ∧ b / k = 1 ∨ a / k = 1 ∧ b / k = 0) := by
  simp only [isKept, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq]
  exact Iff.rfl

/-- The rails of the small ring, but those of the block. -/
abbrev RailAt (k s t a b : ℕ) : Prop :=
  (a % k = b % k ∧ ((1 ≤ a / k ∧ b / k = a / k + 1) ∨ (1 ≤ b / k ∧ a / k = b / k + 1))) ∨
    (a / k = s ∧ b / k = 0 ∧ (a % k + t) % k = b % k) ∨
    (b / k = s ∧ a / k = 0 ∧ (b % k + t) % k = a % k)

/-- The rungs of the small ring. -/
abbrev RungAt (k a b : ℕ) : Prop :=
  a / k = b / k ∧ ((a % k + 1) % k = b % k ∨ (b % k + 1) % k = a % k)

/-- The layout `ring k s t` is what it should be (a finite check). -/
abbrev Fine (k s t N : ℕ) : Prop := ∀ c d : Fin N,
  (isNbr (ring k s t) c d = true ↔ isKept k c d = true ∨ RailAt k s t c d ∨ RungAt k c d) ∧
  (isRail (ring k s t) c d = true ↔ isKept k c d = true ∨ RailAt k s t c d) ∧
  (isNbr (ring k s t) c d = true → isNbr (ring k s t) d c = true ∧ c ≠ d) ∧
  (isRail (ring k s t) c d = true → isRail (ring k s t) d c = true ∧ c ≠ d)

/-- The small ring as a graph. -/
def cell (P : Net) (N : ℕ) : SimpleGraph (Fin N) where
  Adj c d := isNbr P c d = true ∧ isNbr P d c = true ∧ c ≠ d
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2 rfl⟩

/-- The rails of the small ring. -/
def cellRail (P : Net) (N : ℕ) : SimpleGraph (Fin N) where
  Adj c d := isRail P c d = true ∧ isRail P d c = true ∧ c ≠ d
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2 rfl⟩

section

variable {k s t N : ℕ} (hN : N = k * (s + 1)) (hk : 0 < k) (hc : Fine k s t N)
include hc

theorem cell_adj {c d : Fin N} : (cell (ring k s t) N).Adj c d ↔
    isKept k c d = true ∨ RailAt k s t c d ∨ RungAt k c d := by
  obtain ⟨h1, -, h3, -⟩ := hc c d
  rw [← h1]
  exact ⟨fun h => h.1, fun h => ⟨h, h3 h⟩⟩

theorem cellRail_adj {c d : Fin N} : (cellRail (ring k s t) N).Adj c d ↔
    isKept k c d = true ∨ RailAt k s t c d := by
  obtain ⟨-, h1, -, h3⟩ := hc c d
  rw [← h1]
  exact ⟨fun h => h.1, fun h => ⟨h, h3 h⟩⟩

include hN

omit hc in
theorem in_ring {a : ℕ} (hk : 0 < k) : In (ring k s t) a ↔ a < N := by
  subst hN
  change 0 ≤ a ∧ a ≤ k * (s + 1) - 1 ↔ _
  have : 0 < k * (s + 1) := by positivity
  omega

include hk in
theorem names_cell [NeZero N] :
    Names (ring k s t) (cell (ring k s t) N) (cellRail (ring k s t) N) (Fin.ofNat N) := by
  have val : ∀ {a}, In (ring k s t) a → ((Fin.ofNat N a : Fin N) : ℕ) = a := fun h =>
    Nat.mod_eq_of_lt ((in_ring hN hk).mp h)
  refine ⟨fun {a w} ha h => ?_, fun {a b} ha hb => ?_, fun {a b} ha hb => ?_,
    fun {a b} ha hb h => ?_⟩
  · have h1 := h.1
    rw [val ha] at h1
    have e : ∀ {x : ℕ}, (w : ℕ) = x → w = Fin.ofNat N x := by
      rintro x rfl
      exact Fin.ext (Nat.mod_eq_of_lt w.isLt).symm
    simp only [isNbr, isRail, Bool.or_eq_true, Nat.beq_eq] at h1
    rcases h1 with (h1 | h1) | h1 | h1
    · exact .inl (e h1)
    · exact .inr (.inl (e h1))
    · exact .inr (.inr (.inl (e h1)))
    · exact .inr (.inr (.inr (e h1)))
  · have := (hc (Fin.ofNat N a) (Fin.ofNat N b)).2.2.1
    simp only [cell, val ha, val hb] at this ⊢
    exact ⟨fun h => ⟨h, this h⟩, fun h => h.1⟩
  · have := (hc (Fin.ofNat N a) (Fin.ofNat N b)).2.2.2
    simp only [cellRail, val ha, val hb] at this ⊢
    exact ⟨fun h => ⟨h, this h⟩, fun h => h.1⟩
  · rw [← val ha, h, val hb]

end

/-! ### The block folded -/

variable {V : Type*} {G D : SimpleGraph V}

/-- The layer of `f` that is the layer `j` of the small ring. -/
def lay (b j : ℕ) : ℤ := if j = 0 then -b else (j : ℤ) - 1

/-- The note numbered `c` in the small ring. -/
def spot (k b : ℕ) (f : ℤ → ℤ → V) (c : ℕ) : V := f (lay b (c / k)) (c % k : ℕ)

/-- The notes inside the block, down the line of `c` from its top. -/
def down (k b : ℕ) (f : ℤ → ℤ → V) (c : ℕ) : List V :=
  (List.range (b - 1)).map fun i : ℕ => f (-((i + 1 : ℕ) : ℤ)) (c % k : ℕ)

/-- The notes inside the block on the line of `c`, seen from `c`. -/
def inside (k b : ℕ) (f : ℤ → ℤ → V) (c : ℕ) : List V :=
  if c / k = 1 then down k b f c else (down k b f c).reverse

theorem dvd_sub_iff {k a b : ℕ} (hb : b < k) : (k : ℤ) ∣ (b : ℤ) - a ↔ a % k = b := by
  rw [← Nat.modEq_iff_dvd, Nat.ModEq, Nat.mod_eq_of_lt hb]

section

variable {k m : ℕ} {t : ℕ} {f : ℤ → ℤ → V} (h : Layered k m t G D f) {b s : ℕ} (hbs : b + s = m)
  (hk : 0 < k)
include h hbs

theorem up_iff {i j l z : ℤ} (hi : -b ≤ i ∧ i < s) (hj : -b ≤ j ∧ j < s) :
    f j z = f (i + 1) l ↔ (j = i + 1 ∧ (k : ℤ) ∣ z - l) ∨
      (i = s - 1 ∧ j = -b ∧ (k : ℤ) ∣ z - (l + t)) := by
  by_cases e : i = s - 1
  · have h1 := h.turn (-b) l
    rw [show (-b + m : ℤ) = i + 1 by omega] at h1
    rw [h1, h.eq (by rw [abs_lt]; omega)]
    constructor
    · exact fun h => .inr ⟨e, h⟩
    · rintro (h | h)
      · omega
      · exact h.2
  · rw [h.eq (by rw [abs_lt]; omega)]
    exact ⟨.inl, fun h => h.resolve_right fun h => e h.1⟩

theorem dn_iff {i j l z : ℤ} (hi : -b ≤ i ∧ i < s) (hj : -b ≤ j ∧ j < s) :
    f j z = f (i - 1) l ↔ (i = j + 1 ∧ (k : ℤ) ∣ z - l) ∨
      (j = s - 1 ∧ i = -b ∧ (k : ℤ) ∣ l - (z + t)) := by
  by_cases e : i = -b
  · have h1 := h.turn (i - 1) (l - t)
    rw [show (i - 1 + m : ℤ) = s - 1 by omega, sub_add_cancel] at h1
    rw [← h1, h.eq (by rw [abs_lt]; omega), show z - (l - t) = -(l - (z + t)) by ring, dvd_neg]
    constructor
    · exact fun h => .inr ⟨h.1, e, h.2⟩
    · rintro (h | h)
      · omega
      · exact ⟨h.1, h.2.2⟩
  · rw [h.eq (by rw [abs_lt]; omega)]
    constructor
    · exact fun h => .inl ⟨by omega, h.2⟩
    · rintro (h | h)
      · exact ⟨by omega, h.2⟩
      · omega

omit h hbs in
theorem lay_mem (hs : 1 ≤ s) {j : ℕ} (hj : j ≤ s) : -(b : ℤ) ≤ lay b j ∧ lay b j < s := by
  unfold lay; split <;> omega

variable (hb : 2 ≤ b) (hs : 2 ≤ s)
include hb hs hk

theorem rail_spot {c d : ℕ} (hc : c / k ≤ s) (hd : d / k ≤ s) :
    D.Adj (spot k b f c) (spot k b f d) ↔ RailAt k s t c d := by
  have r : ∀ a, a % k < k := fun a => Nat.mod_lt _ hk
  have e1 := lay_mem (b := b) (by omega : 1 ≤ s) hc
  have e2 := lay_mem (b := b) (by omega : 1 ≤ s) hd
  have a1 : ∀ a b : ℕ, a < k → b < k → (a % k = b ↔ a = b) := fun a b ha _ => by
    rw [Nat.mod_eq_of_lt ha]
  unfold spot
  rw [h.rail, up_iff h hbs e1 e2, dn_iff h hbs e1 e2, dvd_sub_iff (r d), Nat.mod_mod]
  have h1 := dvd_sub_iff (a := c % k + t) (r d)
  have h2 := dvd_sub_iff (a := d % k + t) (r c)
  rw [Nat.cast_add] at h1 h2
  rw [h1, h2]
  unfold lay RailAt
  clear h1 h2 e1 e2 a1 r
  generalize c / k = i at *
  generalize d / k = j at *
  generalize (c % k + t) % k = x
  generalize (d % k + t) % k = y
  split <;> split <;> omega

theorem nbr_spot {c d : ℕ} (hc : c / k ≤ s) (hd : d / k ≤ s) :
    G.Adj (spot k b f c) (spot k b f d) ↔ RailAt k s t c d ∨ RungAt k c d := by
  have r : ∀ a, a % k < k := fun a => Nat.mod_lt _ hk
  have e1 := lay_mem (b := b) (by omega : 1 ≤ s) hc
  have e2 := lay_mem (b := b) (by omega : 1 ≤ s) hd
  rw [← rail_spot h hbs hk hb hs hc hd]
  unfold spot
  have e3 : ∀ z, f (lay b (d / k)) (d % k : ℕ) = f (lay b (c / k)) z ↔
      lay b (d / k) = lay b (c / k) ∧ (k : ℤ) ∣ (d % k : ℕ) - z := fun z =>
    h.eq (by rw [abs_lt]; omega)
  rw [h.adj, h.rail, or_assoc, e3, e3]
  have h1 := dvd_sub_iff (a := c % k + 1) (r d)
  have h2 := dvd_sub_iff (a := d % k + 1) (r c)
  rw [← dvd_neg] at h2
  rw [Nat.cast_add, Nat.cast_one] at h1 h2
  rw [show -((c % k : ℕ) - ((d % k : ℕ) + 1) : ℤ) = (d % k : ℕ) - ((c % k : ℕ) - 1) by ring] at h2
  rw [h1, h2]
  have : lay b (d / k) = lay b (c / k) ↔ c / k = d / k := by
    clear * - hb
    unfold lay
    generalize c / k = i
    generalize d / k = j
    split <;> split <;> omega
  rw [this]
  unfold RungAt
  tauto

omit h hbs hs hk in
/-- The line of the block, from its top to its bottom. -/
theorem line_eq (z : ℤ) :
    f 0 z :: ((List.range (b - 1)).map fun i : ℕ => f (-((i + 1 : ℕ) : ℤ)) z) ++ [f (-b) z] =
      (List.range (b + 1)).map fun i : ℕ => f (-(i : ℤ)) z := by
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [List.range_succ, List.range_succ_eq_map]
  simp

omit h hbs hs hk in
/-- A stretch of the fold is a line of the block, or this line from its bottom. -/
theorem stretch {c d : ℕ} (hp : isKept k c d = true) :
    (c / k = 1 ∧ spot k b f c :: inside k b f c ++ [spot k b f d] =
      (List.range (b + 1)).map fun i : ℕ => f (-(i : ℤ)) (c % k : ℕ)) ∨
    (c / k = 0 ∧ spot k b f c :: inside k b f c ++ [spot k b f d] =
      ((List.range (b + 1)).map fun i : ℕ => f (-(i : ℤ)) (c % k : ℕ)).reverse) := by
  obtain ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := isKept_iff.mp hp
  · right
    refine ⟨h2, ?_⟩
    rw [← line_eq hb]
    simp [spot, inside, down, lay, h2, h3, h1]
  · left
    refine ⟨h2, ?_⟩
    rw [← line_eq hb]
    simp [spot, inside, down, lay, h2, h3, h1]

omit hs hk hb in
theorem line_chain (hs : 1 ≤ s) (z : ℤ) :
    ((List.range (b + 1)).map fun i : ℕ => f (-(i : ℤ)) z).IsChain D.Adj ∧
      ((List.range (b + 1)).map fun i : ℕ => f (-(i : ℤ)) z).Nodup := by
  constructor
  · rw [isChain_map]
    refine (isChain_range_succ _ _).mpr fun i _ => h.rail.mpr (.inr ?_)
    push_cast; ring_nf
  · refine (nodup_range).map_on fun i hi j hj e => ?_
    rw [mem_range] at hi hj
    have := ((h.eq (by rw [abs_lt]; omega)).mp e).1
    omega

omit h hbs hk hs hb in
theorem mem_inside {c : ℕ} {v : V} : v ∈ inside k b f c ↔
    ∃ i : ℕ, 1 ≤ i ∧ i < b ∧ v = f (-(i : ℤ)) (c % k : ℕ) := by
  have : v ∈ inside k b f c ↔ v ∈ down k b f c := by unfold inside; split <;> simp
  rw [this]
  simp only [down, mem_map, mem_range]
  constructor
  · rintro ⟨i, h1, rfl⟩; exact ⟨i + 1, by omega, by omega, rfl⟩
  · rintro ⟨i, h1, h2, rfl⟩; exact ⟨i - 1, by omega, by rw [Nat.sub_add_cancel h1]⟩

/-- **The ring with the rails of its block folded.** -/
theorem fold {N : ℕ} (hN : N = k * (s + 1)) (hc : Fine k s t N) :
    Fold G D (cell (ring k s t) N) (cellRail (ring k s t) N) (fun c : Fin N => spot k b f c)
      (fun c d => isKept k c d = true) (fun c => inside k b f c) := by
  have r : ∀ a, a % k < k := fun a => Nat.mod_lt _ hk
  have le : ∀ c : Fin N, (c : ℕ) / k ≤ s := fun c =>
    Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hk).mpr (by rw [mul_comm, ← hN]; exact c.isLt))
  have lm : ∀ c : Fin N, -(b : ℤ) ≤ lay b (c / k) ∧ lay b (c / k) < s := fun c =>
    lay_mem (by omega) (le c)
  have linj : ∀ {i j : ℕ}, lay b i = lay b j → i = j := by
    intro i j; unfold lay; split <;> split <;> omega
  have same : ∀ {x y : ℕ}, (k : ℤ) ∣ (x % k : ℕ) - (y % k : ℕ) → x % k = y % k := fun {x y} e => by
    have := (dvd_sub_iff (r x)).mp e
    rw [Nat.mod_mod] at this; exact this.symm
  refine
    { inj := fun {c d} e => ?_
      le := h.le
      adj := fun {c d} hp => ?_
      rail := fun {c d} hp => ?_
      symm := fun {c d} hp => ?_
      unique := fun {c d d'} h1 h2 => ?_
      adj' := fun {c d} hp => (cell_adj hc).mpr (.inl hp)
      rail' := fun {c d} hp => (cellRail_adj hc).mpr (.inl hp)
      far := fun {c d} hp ha => ?_
      ne_nil := fun {c d} hp he => ?_
      back := fun {c d} hp => ?_
      chain := fun {c d} hp => ?_
      nodup := fun {c d} hp => ?_
      away := fun {c d x} hp hx => ?_
      disj := fun {c d c' d' v} h1 h2 h3 h4 => ?_
      surj := fun v => ?_ }
  · have h1 := lm c
    have h2 := lm d
    obtain ⟨h3, h4⟩ := (h.eq (by rw [abs_lt]; omega)).mp e
    exact Fin.ext (eq_of_div_mod (linj h3) (same h4))
  · rw [nbr_spot h hbs hk hb hs (le c) (le d), cell_adj hc]
    exact ⟨.inr, fun h => h.resolve_left hp⟩
  · rw [rail_spot h hbs hk hb hs (le c) (le d), cellRail_adj hc]
    exact ⟨.inr, fun h => h.resolve_left hp⟩
  · rw [isKept_iff] at hp ⊢; tauto
  · rw [isKept_iff] at h1 h2
    exact Fin.ext (eq_of_div_mod (k := k) (by omega) (by omega))
  · rw [nbr_spot h hbs hk hb hs (le c) (le d)] at ha
    rw [isKept_iff] at hp
    unfold RailAt RungAt at ha
    omega
  · have : f (-((1 : ℕ) : ℤ)) (c % k : ℕ) ∈ inside k b f c :=
      (mem_inside).mpr ⟨1, le_rfl, by omega, rfl⟩
    rw [he] at this
    simp at this
  · obtain ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := isKept_iff.mp hp <;> simp [inside, down, h1, h2, h3]
  · rcases stretch (f := f) hb hp with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    · exact (line_chain h hbs (by omega) _).1
    · rw [isChain_reverse]
      exact (line_chain h hbs (by omega) _).1.imp fun _ _ h => h.symm
  · rcases stretch (f := f) hb hp with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    · exact (line_chain h hbs (by omega) _).2
    · exact nodup_reverse.mpr (line_chain h hbs (by omega) _).2
  · obtain ⟨i, h1, h2, h3⟩ := (mem_inside).mp hx
    have h4 := lm x
    have h5 := ((h.eq (by rw [abs_lt]; omega)).mp h3).1
    unfold lay at h5
    clear h3 h4 hx
    generalize (x : ℕ) / k = j at h5
    split at h5 <;> omega
  · obtain ⟨i, h5, h6, rfl⟩ := (mem_inside).mp h3
    obtain ⟨j, h7, h8, h9⟩ := (mem_inside).mp h4
    have h10 := same ((h.eq (by rw [abs_lt]; omega)).mp h9).2
    rw [isKept_iff] at h1 h2
    by_cases e : (c : ℕ) / k = c' / k
    · exact .inl (Fin.ext (eq_of_div_mod e h10))
    · exact .inr (Fin.ext (eq_of_div_mod (k := k) (by omega) (by omega)))
  · -- every note is in one of the layers from `-b` to `s - 1`
    have hm : 0 < m := by omega
    have reach : ∀ (n : ℕ) (i l : ℤ), -b - n ≤ i → i < s + n →
        ∃ i' l', -(b : ℤ) ≤ i' ∧ i' < s ∧ f i l = f i' l' := by
      intro n
      induction n with
      | zero => exact fun i l h1 h2 => ⟨i, l, by omega, by omega, rfl⟩
      | succ n ih =>
        intro i l h1 h2
        by_cases h3 : i < -b
        · obtain ⟨i', l', h4⟩ := ih (i + m) (l - t) (by omega) (by omega)
          rw [h.turn, sub_add_cancel] at h4
          exact ⟨i', l', h4⟩
        by_cases h5 : i < s
        · exact ⟨i, l, by omega, h5, rfl⟩
        · obtain ⟨i', l', h4⟩ := ih (i - m) (l + t) (by omega) (by omega)
          rw [← h.turn, sub_add_cancel] at h4
          exact ⟨i', l', h4⟩
    obtain ⟨i, l, rfl⟩ := h.surj v
    obtain ⟨i, z, h1, h2, e⟩ := reach (i.natAbs + b + s) i l (by omega) (by omega)
    rw [e]
    have hz : ((z % k).toNat : ℤ) = z % k := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hz' : (z % k).toNat < k := by
      have := Int.emod_lt_of_pos z (show (0 : ℤ) < k by omega)
      omega
    have e' : ∀ i, f i z = f i ((z % k).toNat : ℕ) := fun i =>
      h.line hm i ⟨z / k, by rw [hz]; have := Int.emod_add_mul_ediv z k; linarith⟩
    have lt : ∀ j ≤ s, k * j + (z % k).toNat < N := fun j hj => by
      rw [hN]
      calc k * j + (z % k).toNat < k * j + k := by omega
        _ ≤ k * (s + 1) := by nlinarith
    rw [e']
    by_cases h3 : 0 ≤ i ∨ i = -b
    · obtain ⟨j, hj, rfl⟩ : ∃ j ≤ s, i = lay b j := by
        rcases h3 with h3 | h3
        · exact ⟨i.toNat + 1, by omega, by unfold lay; split <;> omega⟩
        · exact ⟨0, by omega, by simp [lay, h3]⟩
      refine .inl ⟨⟨k * j + (z % k).toNat, lt j hj⟩, ?_⟩
      simp only [spot]
      rw [mk_div hz', mk_mod hz']
    · refine .inr ⟨⟨k * 1 + (z % k).toNat, lt 1 (by omega)⟩, ⟨k * 0 + (z % k).toNat,
        lt 0 (by omega)⟩, isKept_iff.mpr ⟨?_, .inr ⟨mk_div hz', mk_div hz'⟩⟩,
        (mem_inside).mpr ⟨(-i).toNat, by omega, by omega, ?_⟩⟩
      · simp only [mk_mod hz']
      · simp only [mk_mod hz']
        congr 1; omega

end

end Backbite.Layers
