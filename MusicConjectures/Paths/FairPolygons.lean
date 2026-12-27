module

public import MusicConjectures.Paths.FairWeb
public import Mathlib.Data.List.PeriodicityLemma
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Tactic.NormNum.Prime

/-!
# Webs made of polygons

Gillibert's question (`notes/problems/gillibert-fair-traversal.md`, "Polygons along a progression")
for the non-abelian groups of order `p q`, `3 < q < p` primes. `FairWeb.lean` gives a fair traversal
from a web on `ℤ/p` with at most `2 p q / (q + 1)` edges; here are such webs.

Let `s ≠ 1`, `s ^ q = 1`. As `1 + s + … + s ^ (q - 1) = 0`, a walk of the steps
`+1, +s, …, +s ^ (q - 1)` closes: a *polygon*, with one edge on each axis. In the coordinate
`τ ((s - 1) x + 1)`, `τ ≠ 0`, take the `L` polygons whose corners of rank `m` fill the interval of
length `L` that starts at `τ s ^ m`, for each `m` modulo `q`. The *gaps* are the distances between
these `q` *starts* in their order around `ℤ/p`.

* `PolygonChoice p q s τ L`: the conditions on the starts and the gaps, decidable.
* `isWeb_polygonWeb`, `PolygonChoice.ncard_edgeSet`: under these conditions the union
  `polygonWeb s τ L` of the polygons is a web, with `q L` edges. It is one for every `t ≠ 1` with
  `t ^ q = 1` (`IsWeb.of_pow_eq_one`), so one choice is enough for a group.
* `fair_order_pq_of_polygons`: with `L ≤ 2 p / (q + 1)`, the fair traversal.
* `fair_order_3005`: the case `p = 601`, `q = 5`, `L = 194`, whose conditions the kernel checks.

That such a choice exists for every large `p` is proved in the note, not here.

Proof. A residue is a corner of one or two ranks, which are not neighbours, and has two edges for
each. Two polygons whose numbers differ by a gap share a residue, so the pieces of the web are a
function on `0, …, L - 1` that has every gap as a period. By the periodicity lemma of Fine and
Wilf (N. J. Fine and H. S. Wilf, *Uniqueness theorems for periodic functions*, Proc. Amer. Math.
Soc. 16 (1965), 109–114; in Mathlib `List.HasPeriod.gcd`) it has their greatest common divisor as a
period. That divides `p`, the sum of the gaps, so it is `1` (`eq_of_steps`, `dvd_of_dvd_startGap`).

Ours (no source): the statements and the proofs, the periodicity lemma apart.
-/

@[expose] public section

namespace FairOrderPQ

open Finset

/-! ### Starts and gaps around `ℤ/p` -/

section Gaps

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}

/-- The **gap** after the start `v m`: the number of steps `+1` from `v m` to the next of the
residues `v n`, `n ≠ m`, around `ℤ/p` (`p` if there is no other). -/
def startGap (v : ι → ZMod p) (m : ι) : ℕ :=
  (univ.erase m).fold min p fun n => (v n - v m).val

variable {v : ι → ZMod p}

theorem startGap_le {m n : ι} (h : n ≠ m) : startGap v m ≤ (v n - v m).val :=
  (fold_min_le _).2 (Or.inr ⟨n, mem_erase.2 ⟨h, mem_univ n⟩, le_rfl⟩)

variable [NeZero p]

theorem exists_startGap [Nontrivial ι] (v : ι → ZMod p) (m : ι) :
    ∃ n ≠ m, (v n - v m).val = startGap v m := by
  rcases (fold_min_le _).1 (le_refl (startGap v m)) with h | ⟨n, hn, h⟩
  · obtain ⟨n, hn⟩ := exists_ne m
    exact absurd (h.trans (startGap_le hn)) (ZMod.val_lt _).not_ge
  · have hn' := (mem_erase.1 hn).1
    exact ⟨n, hn', h.antisymm (startGap_le hn')⟩

omit [Fintype ι] [DecidableEq ι] [NeZero p] in
/-- A residue has a last start before it. -/
theorem exists_nearest [Finite ι] [Nonempty ι] (v : ι → ZMod p) (u : ZMod p) :
    ∃ m, ∀ n, (u - v m).val ≤ (u - v n).val :=
  Finite.exists_min fun n => (u - v n).val

omit [Fintype ι] [DecidableEq ι] in
theorem val_sub_sub {u : ZMod p} {m n : ι} (h : (v n - v m).val ≤ (u - v m).val) :
    (u - v n).val = (u - v m).val - (v n - v m).val := by
  rw [← ZMod.val_sub h]; congr 1; ring

/-- A residue comes before the end of the gap after the last start before it. -/
theorem lt_startGap (hv : Function.Injective v) {u : ZMod p} {m : ι}
    (hm : ∀ n, (u - v m).val ≤ (u - v n).val) : (u - v m).val < startGap v m := by
  refine (lt_fold_min _).2 ⟨ZMod.val_lt _, fun n hn => ?_⟩
  by_contra! h
  have h1 := hm n
  rw [val_sub_sub h] at h1
  have h2 : (v n - v m).val = 0 := by omega
  exact (mem_erase.1 hn).1 (hv (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h2)))

/-- A common divisor of all the gaps divides `p`, their sum. -/
theorem dvd_of_dvd_startGap [Nontrivial ι] (hv : Function.Injective v) {k : ℕ}
    (hk : ∀ m, k ∣ startGap v m) : k ∣ p := by
  obtain ⟨m₀⟩ : Nonempty ι := inferInstance
  -- `k` divides the number of steps from `v m₀` to any start
  have key : ∀ j : ℕ, j ≤ p → ∀ n, v m₀ + j = v n → k ∣ j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj n hn
      obtain rfl | ⟨i, rfl⟩ : j = 0 ∨ ∃ i, j = i + 1 := by cases j <;> simp
      · exact dvd_zero k
      obtain ⟨m, hm⟩ := exists_nearest v (v m₀ + i)
      have h1 := lt_startGap hv hm
      set d := (v m₀ + i - v m).val with hd
      have h2 : d ≤ i := (hm m₀).trans (by
        rw [add_sub_cancel_left, ZMod.val_natCast]; exact Nat.mod_le _ _)
      have hdc : (d : ZMod p) = v m₀ + i - v m := ZMod.natCast_zmod_val _
      have h3 : startGap v m = d + 1 := by
        obtain ⟨n', hn', h4⟩ := exists_startGap v m
        have h5 : startGap v m < p := h4 ▸ ZMod.val_lt _
        have h6 : v n - v m = ((d + 1 : ℕ) : ZMod p) := by
          rw [← hn]; push_cast; rw [hdc]; ring
        have h7 : (v n - v m).val = d + 1 := by rw [h6, ZMod.val_natCast_of_lt (by omega)]
        have h8 : n ≠ m := by rintro rfl; simp at h7
        have := startGap_le (v := v) h8
        omega
      have h4 := ih (i - d) (by omega) (by omega) m (by rw [Nat.cast_sub h2, hdc]; ring)
      have h5 := (Nat.dvd_add_iff_right h4).1 (h3 ▸ hk m)
      rwa [show i - d + (d + 1) = i + 1 by omega] at h5
  exact key p le_rfl m₀ (by simp)

end Gaps

/-- **Steps that tie an interval together.** Let `f` be a function on `0, …, L - 1` with
`f i = f (i + g)` for every step `g` of a finite family. If two steps `a`, `b` have
`a + b ≤ L + gcd a b`, if `g + gcd a b ≤ L` for every step `g`, and if only `1` divides all the
steps, then `f` is constant. This is the periodicity lemma of Fine and Wilf
(`List.HasPeriod.gcd` in Mathlib), used once for `a`, `b` and once for each other step. -/
theorem eq_of_steps {α ι : Type*} [Fintype ι] {L : ℕ} (f : ℕ → α) (g : ι → ℕ)
    (hf : ∀ m i, i + g m < L → f i = f (i + g m)) {a b : ι}
    (hab : g a + g b ≤ L + (g a).gcd (g b)) (hg : ∀ m, g m + (g a).gcd (g b) ≤ L)
    (ha : 0 < g a) (h1 : ∀ k, (∀ m, k ∣ g m) → k = 1) {i : ℕ} (hi : i < L) : f i = f 0 := by
  classical
  let w := (List.range L).map f
  have hget : ∀ j, j < L → w[j]? = some (f j) := fun j hj => by simp [w, hj]
  have hlen : w.length = L := by simp [w]
  have hper : ∀ m, w.HasPeriod (g m) := fun m => List.hasPeriod_iff_getElem?.2 fun j hj => by
    rw [hlen] at hj
    rw [hget _ (by omega), hget _ (by omega), hf m j (by omega)]
  set d := (g a).gcd (g b)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ ha
  have hall : ∀ s : Finset ι, w.HasPeriod (d.gcd (s.gcd g)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (hper a).gcd (hper b) (by omega)
    | insert m s _ ih =>
      have h2 : d.gcd ((insert m s).gcd g) = (g m).gcd (d.gcd (s.gcd g)) := by
        rw [Finset.gcd_insert, gcd_eq_nat_gcd, Nat.gcd_left_comm]
      rw [h2]
      refine (hper m).gcd ih ?_
      have h3 := Nat.gcd_le_left (s.gcd g) hd
      have h4 := hg m
      omega
  have h2 := hall univ
  rw [h1 _ fun m => (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (mem_univ m))] at h2
  have h3 := h2.getElem?_mod 1 i w (by omega)
  rw [Nat.mod_one, hget 0 (by omega), hget i hi] at h3
  exact (Option.some.inj h3).symm

/-! ### The polygons -/

section Polygons

variable {p q : ℕ}

/-- The start of rank `m`: in the coordinate `τ ((s - 1) x + 1)`, the corners of rank `m` of the
polygons are the `L` residues from `τ s ^ m` on. -/
def polygonStart (q : ℕ) (s τ : ZMod p) (m : ZMod q) : ZMod p := τ * s ^ m.val

/-- **The conditions on the polygons** for `s`, `τ` and their number `L`, on the starts
`τ s ^ m`, `m` modulo `q`, and the gaps between them around `ℤ/p`.
* `two`: at most one other start comes less than `L` after a given start. In other words `L` is at
  most the sum of any two gaps in a row.
* `far`: when the start of rank `n` comes less than `L` after the one of rank `m`, the ranks
  `m` and `n` are not neighbours modulo `q`.
* `gaps`: two gaps `a`, `b` with greatest common divisor `d` have `a + b - d ≤ L`, and every gap `g`
  has `g + d ≤ L`. -/
structure PolygonChoice (p q : ℕ) [NeZero q] (s τ : ZMod p) (L : ℕ) : Prop where
  ne_zero : τ ≠ 0
  two : ∀ m n n' : ZMod q, n ≠ m → n' ≠ m →
    (polygonStart q s τ n - polygonStart q s τ m).val < L →
    (polygonStart q s τ n' - polygonStart q s τ m).val < L → n = n'
  far : ∀ m n : ZMod q, n ≠ m → (polygonStart q s τ n - polygonStart q s τ m).val < L →
    n ≠ m + 1 ∧ m ≠ n + 1
  gaps : ∃ a b : ZMod q, startGap (polygonStart q s τ) a + startGap (polygonStart q s τ) b ≤
      L + (startGap (polygonStart q s τ) a).gcd (startGap (polygonStart q s τ) b) ∧
    ∀ m, startGap (polygonStart q s τ) m +
      (startGap (polygonStart q s τ) a).gcd (startGap (polygonStart q s τ) b) ≤ L

theorem polygonChoice_iff [NeZero q] {s τ : ZMod p} {L : ℕ} : PolygonChoice p q s τ L ↔
    τ ≠ 0 ∧ (∀ m n n' : ZMod q, n ≠ m → n' ≠ m →
      (polygonStart q s τ n - polygonStart q s τ m).val < L →
      (polygonStart q s τ n' - polygonStart q s τ m).val < L → n = n') ∧
    (∀ m n : ZMod q, n ≠ m → (polygonStart q s τ n - polygonStart q s τ m).val < L →
      n ≠ m + 1 ∧ m ≠ n + 1) ∧
    ∃ a b : ZMod q, startGap (polygonStart q s τ) a + startGap (polygonStart q s τ) b ≤
        L + (startGap (polygonStart q s τ) a).gcd (startGap (polygonStart q s τ) b) ∧
      ∀ m, startGap (polygonStart q s τ) m +
        (startGap (polygonStart q s τ) a).gcd (startGap (polygonStart q s τ) b) ≤ L :=
  ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

instance [NeZero q] (s τ : ZMod p) (L : ℕ) : Decidable (PolygonChoice p q s τ L) :=
  decidable_of_iff' _ polygonChoice_iff

/-- **The union of the polygons.** The polygon `i`, `0 ≤ i < L`, is the closed walk of the steps
`+1, +s, …, +s ^ (q - 1)` whose corner of rank `m`, where the step `s ^ m` starts, is the residue `x`
with `τ ((s - 1) x + 1) = i + τ s ^ m`. -/
def polygonWeb (s τ : ZMod p) (L : ℕ) : SimpleGraph (ZMod p) :=
  SimpleGraph.fromRel fun x y =>
    ∃ m : ℕ, y = x + s ^ m ∧ (τ * ((s - 1) * x + 1) - τ * s ^ m).val < L

/-- `x` is the corner of rank `m` of one of the `L` polygons. -/
def IsCorner (s τ : ZMod p) (L : ℕ) (x : ZMod p) (m : ZMod q) : Prop :=
  (τ * ((s - 1) * x + 1) - polygonStart q s τ m).val < L

instance (s τ : ZMod p) (L : ℕ) (x : ZMod p) (m : ZMod q) : Decidable (IsCorner s τ L x m) :=
  inferInstanceAs (Decidable (_ < _))

variable [hp : Fact p.Prime] [hq : Fact q.Prime] {s τ : ZMod p} {L : ℕ}

theorem ne_zero_of_pow_eq_one (hs : s ^ q = 1) : s ≠ 0 := by
  rintro rfl
  rw [zero_pow hq.1.ne_zero] at hs
  exact zero_ne_one hs

theorem isPrimitiveRoot_of_pow_eq_one (hs1 : s ≠ 1) (hs : s ^ q = 1) : IsPrimitiveRoot s q :=
  IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime hs hs1)

theorem pow_val_natCast (hs : s ^ q = 1) (m : ℕ) : s ^ (m : ZMod q).val = s ^ m := by
  rw [ZMod.val_natCast, ← pow_eq_pow_mod _ hs]

theorem pow_val_add_one (hs : s ^ q = 1) (m : ZMod q) : s ^ (m + 1).val = s ^ m.val * s := by
  rw [← pow_succ, ← pow_val_natCast hs (m.val + 1)]
  congr 2; push_cast; rw [ZMod.natCast_zmod_val]

theorem pow_val_injective (hs1 : s ≠ 1) (hs : s ^ q = 1) :
    Function.Injective fun m : ZMod q => s ^ m.val := fun m n h =>
  ZMod.val_injective q ((isPrimitiveRoot_of_pow_eq_one hs1 hs).pow_inj (ZMod.val_lt m)
    (ZMod.val_lt n) h)

/-- No power of `s` is the opposite of another: the order of `s` is odd. -/
theorem pow_ne_neg_pow (hq2 : q ≠ 2) (hs1 : s ≠ 1) (hs : s ^ q = 1) (i j : ℕ) :
    s ^ i ≠ -s ^ j := by
  intro h
  have h4 : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
  have h5 : ∀ k : ℕ, (s ^ k) ^ q = 1 := fun k => by rw [← pow_mul, mul_comm, pow_mul, hs, one_pow]
  have h1 := h5 i
  rw [h, (hq.1.odd_of_ne_two hq2).neg_pow, h5] at h1
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -h1
  have h3 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).1
    ((ZMod.natCast_eq_zero_iff _ _).1 h2)
  subst h3
  exact ne_zero_of_pow_eq_one hs (h4 s hs1)

theorem polygonStart_injective (hs1 : s ≠ 1) (hs : s ^ q = 1) (hτ : τ ≠ 0) :
    Function.Injective (polygonStart q s τ) := fun _ _ h =>
  pow_val_injective hs1 hs (mul_left_cancel₀ hτ h)

/-- The end of the step from a corner of rank `m` is a corner of rank `m + 1`, and conversely. -/
theorem isCorner_add (hs : s ^ q = 1) (x : ZMod p) (m : ZMod q) :
    IsCorner s τ L (x + s ^ m.val) (m + 1) ↔ IsCorner s τ L x m := by
  unfold IsCorner polygonStart
  rw [pow_val_add_one hs]
  ring_nf

/-- The neighbours of a residue: for each rank `m` it has, one along the axis `m` and one along
the axis `m - 1`. -/
theorem polygonWeb_adj (hs : s ^ q = 1) {x y : ZMod p} : (polygonWeb s τ L).Adj x y ↔
    ∃ m : ZMod q, IsCorner s τ L x m ∧ (y = x + s ^ m.val ∨ y = x - s ^ (m - 1).val) := by
  have h0 := ne_zero_of_pow_eq_one hs
  have hrel : ∀ x y : ZMod p, (∃ m : ℕ, y = x + s ^ m ∧
      (τ * ((s - 1) * x + 1) - τ * s ^ m).val < L) ↔
      ∃ m : ZMod q, y = x + s ^ m.val ∧ IsCorner s τ L x m := by
    intro x y
    constructor
    · rintro ⟨m, h1, h2⟩
      exact ⟨m, by rwa [pow_val_natCast hs], by
        unfold IsCorner polygonStart; rwa [pow_val_natCast hs]⟩
    · rintro ⟨m, h1, h2⟩
      exact ⟨m.val, h1, h2⟩
  rw [polygonWeb, SimpleGraph.fromRel_adj, hrel, hrel]
  constructor
  · rintro ⟨-, ⟨m, h1, h2⟩ | ⟨m, h1, h2⟩⟩
    · exact ⟨m, h2, Or.inl h1⟩
    · refine ⟨m + 1, h1 ▸ (isCorner_add hs y m).2 h2, Or.inr ?_⟩
      rw [add_sub_cancel_right, h1, add_sub_cancel_right]
  · rintro ⟨m, h1, h2 | h2⟩
    · exact ⟨fun h => pow_ne_zero m.val h0 (left_eq_add.1 (h.trans h2)), Or.inl ⟨m, h2, h1⟩⟩
    · have h3 : x = y + s ^ (m - 1).val := by rw [h2, sub_add_cancel]
      refine ⟨fun h => pow_ne_zero (m - 1).val h0 (left_eq_add.1 (h.symm.trans h3)),
        Or.inr ⟨m - 1, h3, ?_⟩⟩
      rw [← isCorner_add hs, sub_add_cancel, ← h3]; exact h1

namespace PolygonChoice

variable (h : PolygonChoice p q s τ L)
include h

theorem lt_prime : L < p := by
  by_contra! hL
  exact (h.far 0 1 one_ne_zero ((ZMod.val_lt _).trans_le hL)).1 (zero_add 1).symm

/-- Every residue is a corner. -/
theorem exists_isCorner (hs1 : s ≠ 1) (hs : s ^ q = 1) (x : ZMod p) :
    ∃ m : ZMod q, IsCorner s τ L x m := by
  obtain ⟨a, b, -, h1⟩ := h.gaps
  obtain ⟨m, hm⟩ := exists_nearest (polygonStart q s τ) (τ * ((s - 1) * x + 1))
  have h2 := lt_startGap (polygonStart_injective hs1 hs h.ne_zero) hm
  have h3 := h1 m
  exact ⟨m, show _ < L by omega⟩

omit h hq in
/-- Of two ranks of one residue, the start of one comes less than `L` after the other's. -/
theorem _root_.FairOrderPQ.IsCorner.sub_lt {x : ZMod p} {m n : ZMod q} (hm : IsCorner s τ L x m)
    (hn : (τ * ((s - 1) * x + 1) - polygonStart q s τ n).val ≤
      (τ * ((s - 1) * x + 1) - polygonStart q s τ m).val) :
    (polygonStart q s τ n - polygonStart q s τ m).val < L := by
  have h1 : polygonStart q s τ n - polygonStart q s τ m =
      (τ * ((s - 1) * x + 1) - polygonStart q s τ m) -
        (τ * ((s - 1) * x + 1) - polygonStart q s τ n) := by ring
  rw [h1, ZMod.val_sub hn]
  exact (Nat.sub_le _ _).trans_lt hm

/-- The ranks of one residue are not neighbours. -/
theorem not_isCorner_add_one {x : ZMod p} {m : ZMod q} (hm : IsCorner s τ L x m) :
    ¬ IsCorner s τ L x (m + 1) := by
  intro hn
  have hne : m + 1 ≠ m := by simp
  rcases le_total (τ * ((s - 1) * x + 1) - polygonStart q s τ (m + 1)).val
      (τ * ((s - 1) * x + 1) - polygonStart q s τ m).val with h1 | h1
  · exact (h.far _ _ hne (hm.sub_lt h1)).1 rfl
  · exact (h.far _ _ hne.symm (hn.sub_lt h1)).2 rfl

/-- A residue has at most two ranks. -/
theorem card_isCorner_le (x : ZMod p) :
    (univ.filter fun m : ZMod q => IsCorner s τ L x m).card ≤ 2 := by
  by_contra! hcon
  obtain ⟨m, hm, hmax⟩ := exists_max_image _
    (fun m : ZMod q => (τ * ((s - 1) * x + 1) - polygonStart q s τ m).val)
    (card_pos.1 (by omega : 0 < (univ.filter fun m : ZMod q => IsCorner s τ L x m).card))
  have h1 : 1 < ((univ.filter fun m : ZMod q => IsCorner s τ L x m).erase m).card := by
    rw [card_erase_of_mem hm]; omega
  obtain ⟨n, hn, n', hn', hne⟩ := one_lt_card.1 h1
  rw [mem_erase] at hn hn'
  have hm' := (mem_filter.1 hm).2
  exact hne (h.two m n n' hn.1 hn'.1 (hm'.sub_lt (hmax n hn.2)) (hm'.sub_lt (hmax n' hn'.2)))

omit h in
/-- Two edges at a residue for each of its ranks. -/
theorem _root_.FairOrderPQ.polygonWeb_degree (hq2 : q ≠ 2) (hs1 : s ≠ 1) (hs : s ^ q = 1)
    [DecidableRel (polygonWeb s τ L).Adj] (x : ZMod p) : (polygonWeb s τ L).degree x =
      2 * (univ.filter fun m : ZMod q => IsCorner s τ L x m).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, mul_comm, ← Fintype.card_bool, ← card_univ,
    ← card_product]
  symm
  refine card_bij (fun y _ => if y.2 then x + s ^ y.1.val else x - s ^ (y.1 - 1).val) ?_ ?_ ?_
  · rintro ⟨m, b⟩ hy
    have hm := (mem_filter.1 (mem_product.1 hy).1).2
    rw [SimpleGraph.mem_neighborFinset, polygonWeb_adj hs]
    refine ⟨m, hm, ?_⟩
    cases b <;> simp
  · rintro ⟨m, b⟩ - ⟨n, b'⟩ - hy
    have hne := pow_ne_neg_pow hq2 hs1 hs
    cases b <;> cases b' <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hy
    · have h1 := pow_val_injective hs1 hs (sub_right_injective hy)
      rw [sub_left_inj] at h1; rw [h1]
    · exact absurd (by linear_combination -hy) (hne n.val (m - 1).val)
    · exact absurd (by linear_combination hy) (hne m.val (n - 1).val)
    · rw [pow_val_injective hs1 hs (add_right_injective x hy)]
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset, polygonWeb_adj hs] at hy
    obtain ⟨m, hm, h1 | h1⟩ := hy
    · exact ⟨(m, true), by simp [hm], by simp [h1]⟩
    · exact ⟨(m, false), by simp [hm], by simp [h1]⟩

/-- The polygons have `q L` edges in all. -/
theorem ncard_edgeSet (hq2 : q ≠ 2) (hs1 : s ≠ 1) (hs : s ^ q = 1) :
    (polygonWeb s τ L).edgeSet.ncard = q * L := by
  classical
  have hcol : ∀ m : ZMod q, (univ.filter fun x : ZMod p => IsCorner s τ L x m).card = L := by
    intro m
    have hbij : Function.Bijective fun x : ZMod p =>
        τ * ((s - 1) * x + 1) - polygonStart q s τ m := by
      refine Finite.injective_iff_bijective.1 fun x y hxy => ?_
      have h1 : τ * ((s - 1) * x + 1) = τ * ((s - 1) * y + 1) := sub_left_injective hxy
      exact mul_left_cancel₀ (sub_ne_zero.2 hs1) (add_left_injective 1 (mul_left_cancel₀ h.ne_zero h1))
    refine (card_bij (t := range L)
      (fun x _ => (τ * ((s - 1) * x + 1) - polygonStart q s τ m).val) ?_ ?_ ?_).trans (card_range L)
    · exact fun x hx => mem_range.2 (mem_filter.1 hx).2
    · exact fun x _ y _ hxy => hbij.1 (ZMod.val_injective p hxy)
    · intro i hi
      have hi' := mem_range.1 hi
      obtain ⟨x, hx⟩ := hbij.2 (i : ZMod p)
      have h1 : (τ * ((s - 1) * x + 1) - polygonStart q s τ m).val = i := by
        rw [show τ * ((s - 1) * x + 1) - polygonStart q s τ m = i from hx,
          ZMod.val_natCast_of_lt (hi'.trans h.lt_prime)]
      exact ⟨x, mem_filter.2 ⟨mem_univ _, h1.trans_lt hi'⟩, h1⟩
  have h1 := (polygonWeb s τ L).sum_degrees_eq_twice_card_edges
  simp only [polygonWeb_degree hq2 hs1 hs, ← mul_sum] at h1
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, ← Nat.eq_of_mul_eq_mul_left two_pos h1]
  simp only [card_filter]
  rw [sum_comm]
  simp only [← card_filter, hcol, sum_const, card_univ, ZMod.card, smul_eq_mul]

/-- The polygons hold together. -/
theorem connected (hs1 : s ≠ 1) (hs : s ^ q = 1) : (polygonWeb s τ L).Connected := by
  have hs1' := sub_ne_zero.2 hs1
  have hτ := h.ne_zero
  -- the corners of the polygon `i`
  let x : ℕ → ZMod q → ZMod p := fun i m => ((i + polygonStart q s τ m) / τ - 1) / (s - 1)
  have hx : ∀ (i : ℕ) m, τ * ((s - 1) * x i m + 1) = i + polygonStart q s τ m := fun i m => by
    simp only [x]; field_simp; ring
  have hxu : ∀ {i : ℕ} {m y}, τ * ((s - 1) * y + 1) = i + polygonStart q s τ m → y = x i m :=
    fun {i m y} hy => mul_left_cancel₀ hs1' (add_left_injective 1
      (mul_left_cancel₀ hτ (hy.trans (hx i m).symm)))
  let c := (polygonWeb s τ L).connectedComponentMk
  -- one polygon is in one piece
  have hpoly : ∀ i < L, ∀ m, c (x i m) = c (x i 0) := by
    intro i hi m
    have h1 : ∀ m : ℕ, c (x i m) = c (x i 0) := by
      intro m
      induction m with
      | zero => rw [Nat.cast_zero]
      | succ m ih =>
        rw [← ih]
        refine (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ?_)).symm
        refine (polygonWeb_adj hs).2 ⟨m, ?_, Or.inl ?_⟩
        · change (_ - _ : ZMod p).val < L
          rw [hx, add_sub_cancel_right, ZMod.val_natCast_of_lt (hi.trans h.lt_prime)]
          exact hi
        · refine (hxu ?_).symm
          have h2 := hx i m
          rw [Nat.cast_succ]
          unfold polygonStart at h2 ⊢
          rw [pow_val_add_one hs]
          linear_combination h2
    simpa using h1 m.val
  -- all the polygons are in one piece
  obtain ⟨a, b, hab, hg⟩ := h.gaps
  have hinj := polygonStart_injective hs1 hs hτ
  have hpos : ∀ m, 0 < startGap (polygonStart q s τ) m := fun m => by
    obtain ⟨n, hn, h1⟩ := exists_startGap (polygonStart q s τ) m
    rw [← h1, Nat.pos_iff_ne_zero, Ne, ZMod.val_eq_zero, sub_eq_zero]
    exact fun h2 => hn (hinj h2)
  have hall : ∀ i < L, c (x i 0) = c (x 0 0) := by
    intro i hi
    refine eq_of_steps (fun i => c (x i 0)) (startGap (polygonStart q s τ)) (fun m i hi => ?_) hab hg
      (hpos a) (fun k hk => ?_) hi
    · obtain ⟨n, -, h1⟩ := exists_startGap (polygonStart q s τ) m
      rw [← hpoly i (by omega) n, ← hpoly _ hi m]
      congr 1
      refine hxu ?_
      rw [hx, ← h1]; push_cast; rw [ZMod.natCast_zmod_val]; ring
    · refine ((Nat.dvd_prime hp.1).1 (dvd_of_dvd_startGap hinj hk)).resolve_right fun hkp => ?_
      have h1 := Nat.le_of_dvd (hpos a) (hk a)
      obtain ⟨n, -, h2⟩ := exists_startGap (polygonStart q s τ) a
      have h3 := ZMod.val_lt (polygonStart q s τ n - polygonStart q s τ a)
      omega
  have hone : ∀ y, c y = c (x 0 0) := by
    intro y
    obtain ⟨m, hm⟩ := h.exists_isCorner hs1 hs y
    rw [← hall _ hm, ← hpoly _ hm m]
    congr 1
    refine hxu ?_
    rw [ZMod.natCast_zmod_val, sub_add_cancel]
  exact (SimpleGraph.connected_iff_exists_forall_reachable _).2
    ⟨x 0 0, fun y => SimpleGraph.ConnectedComponent.exact (hone y).symm⟩

end PolygonChoice

/-- **Polygon webs.** Under the conditions `PolygonChoice`, the union of the polygons is a web. -/
theorem isWeb_polygonWeb (hq2 : q ≠ 2) (hs1 : s ≠ 1) (hs : s ^ q = 1)
    (h : PolygonChoice p q s τ L) [DecidableRel (polygonWeb s τ L).Adj] :
    IsWeb q s (polygonWeb s τ L) where
  step x y hxy := by
    obtain ⟨m, -, h1 | h1⟩ := (polygonWeb_adj hs).1 hxy
    exacts [⟨m, Or.inl h1⟩, ⟨m - 1, Or.inr h1⟩]
  axes x k := by
    rintro ⟨h1, h2⟩
    have hne := pow_ne_neg_pow hq2 hs1 hs
    obtain ⟨m, hm, h3 | h3⟩ := (polygonWeb_adj hs).1 h1
    · obtain ⟨n, hn, h4 | h4⟩ := (polygonWeb_adj hs).1 h2
      · exact hne n.val k.val (by linear_combination -h4)
      · obtain rfl := pow_val_injective hs1 hs (add_right_injective x h3)
        have h5 := pow_val_injective hs1 hs (sub_right_injective h4)
        rw [h5] at hm
        exact h.not_isCorner_add_one hm (by rwa [sub_add_cancel])
    · exact hne k.val (m - 1).val (by linear_combination h3)
  connected := h.connected hs1 hs
  degree x := by
    have h1 := h.card_isCorner_le x
    have h2 : 0 < (univ.filter fun m : ZMod q => IsCorner s τ L x m).card := by
      obtain ⟨m, hm⟩ := h.exists_isCorner hs1 hs x
      exact card_pos.2 ⟨m, mem_filter.2 ⟨mem_univ _, hm⟩⟩
    rw [polygonWeb_degree hq2 hs1 hs]
    omega

/-- A web for `s` is a web for every `t ≠ 1` with `t ^ q = 1`: the powers of `s` are those of
`t`. -/
theorem IsWeb.of_pow_eq_one {W : SimpleGraph (ZMod p)} [DecidableRel W.Adj] (hW : IsWeb q s W)
    (hs1 : s ≠ 1) (hs : s ^ q = 1) {t : ZMod p} (ht1 : t ≠ 1) (ht : t ^ q = 1) : IsWeb q t W := by
  have key : ∀ {s t : ZMod p}, s ≠ 1 → s ^ q = 1 → t ^ q = 1 → ∀ k : ZMod q,
      ∃ j : ZMod q, t ^ k.val = s ^ j.val := by
    intro s t hs1 hs ht k
    obtain ⟨i, -, hi⟩ := (isPrimitiveRoot_of_pow_eq_one hs1 hs).eq_pow_of_pow_eq_one
      (ξ := t ^ k.val) (by rw [← pow_mul, mul_comm, pow_mul, ht, one_pow])
    exact ⟨i, by rw [pow_val_natCast hs, hi]⟩
  refine ⟨fun x y hxy => ?_, fun x k => ?_, hW.connected, hW.degree⟩
  · obtain ⟨k, hk⟩ := hW.step x y hxy
    obtain ⟨j, hj⟩ := key ht1 ht hs k
    exact ⟨j, hj ▸ hk⟩
  · obtain ⟨j, hj⟩ := key hs1 hs ht k
    rw [hj]; exact hW.axes x j

end Polygons

/-- **The whole line, given polygons.** Let `G` be a non-abelian group of order `p q`, `3 < q < p`
primes, `H` a subgroup of order `q` and `S` a set that generates `G`, whose elements of order `q` all
lie in `H` and are, up to inverses, all the elements of `H` but `1`. If the conditions
`PolygonChoice` hold for some `s ≠ 1` with `s ^ q = 1`, some `τ` and some `L ≤ 2 p / (q + 1)`, then
`mulCayley S` has a nonempty list of Hamiltonian paths that use every edge the same positive number
of times. -/
theorem fair_order_pq_of_polygons {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ}
    [NeZero q] (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (hq3 : 3 < q)
    (hG : Fintype.card G = p * q) (hnc : ¬ ∀ a b : G, a * b = b * a) (S : Finset G)
    (hS : Subgroup.closure (S : Set G) = ⊤)
    (H : Subgroup G) (hH : Nat.card H = q) (hSH : ∀ s ∈ S, orderOf s = q → s ∈ H)
    (hHS : ∀ g ∈ H, g ≠ 1 → g ∈ S ∨ g⁻¹ ∈ S)
    (hpoly : ∃ (s τ : ZMod p) (L : ℕ), s ≠ 1 ∧ s ^ q = 1 ∧ PolygonChoice p q s τ L ∧
      L * (q + 1) ≤ 2 * p) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  classical
  have hp' : Fact p.Prime := ⟨hp⟩
  have hq' : Fact q.Prime := ⟨hq⟩
  obtain ⟨s, τ, L, hs1, hs, h, hL⟩ := hpoly
  have hq2 : q ≠ 2 := by omega
  refine fair_order_pq_of_web hp hq hqp hq3 hG hnc S hS H hH hSH hHS fun t ht1 ht =>
    ⟨polygonWeb s τ L, inferInstance, (isWeb_polygonWeb hq2 hs1 hs h).of_pow_eq_one hs1 hs ht1 ht, ?_⟩
  rw [h.ncard_edgeSet hq2 hs1 hs]
  nlinarith [Nat.mul_le_mul_left q hL]

/-! ### The order 3005 -/

/-- The least prime with polygons for `q = 5`: `194` polygons modulo `601`. The starts `22`, `103`,
`291`, `297`, `489` have the ranks `0`, `2`, `4`, `1`, `3`, and the gaps are `81`, `188`, `6`, `192`,
`134`; the gaps `188` and `6` have greatest common divisor `2`, and `188 + 6 - 2 ≤ 194`. -/
theorem polygonChoice_601 : PolygonChoice 601 5 314 22 194 := by decide +kernel

/-- **The groups of order 3005 = 5 · 601, whole line.** Let `G` be a non-abelian group of order
3005, `H` a subgroup of order 5 and `S` a set that generates `G`, whose elements of order 5 all lie
in `H` and are, up to inverses, all the elements of `H` but `1`. Then `mulCayley S` has a nonempty
list of Hamiltonian paths that use every edge the same positive number of times. -/
theorem fair_order_3005 {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hG : Fintype.card G = 3005) (hnc : ¬ ∀ a b : G, a * b = b * a) (S : Finset G)
    (hS : Subgroup.closure (S : Set G) = ⊤)
    (H : Subgroup G) (hH : Nat.card H = 5) (hSH : ∀ s ∈ S, orderOf s = 5 → s ∈ H)
    (hHS : ∀ g ∈ H, g ≠ 1 → g ∈ S ∨ g⁻¹ ∈ S) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k :=
  fair_order_pq_of_polygons (p := 601) (q := 5) (by norm_num) Nat.prime_five (by norm_num)
    (by norm_num) hG hnc S hS H hH hSH hHS
    ⟨314, 22, 194, by decide +kernel, by decide +kernel, polygonChoice_601, by norm_num⟩

end FairOrderPQ
