module

public import KnownResults.Combinatorics.VoiceLeading.SortedMatching
public import KnownResults.Combinatorics.VoiceLeading.Transposition
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# On the note clock, the k rotations suffice (L1 and L2, and the triad list bridge)

**In music.** List two chords of `k` notes upward from their lowest note (residues `0` to
`n - 1` of a note clock of `n` notes). A *rotation* by `r` sends note `i` of the first chord to
note `i + r` of the second (indices mod `k`), each voice the shorter way round: the `k`
voice leadings without crossings, which D. Tymoczko calls scalar and interscalar transpositions.
Among all `k!` one-to-one voice leadings, a smallest one in L1 (the sum of the voices' shortest
distances) and in L2 (the sum of their squares) is one of the `k` rotations. So, to connect two
chords as smoothly as possible, try only the `k` rotations of the voices (3 for triads, 4 for
seventh chords).

**What is here.**
* `RotationsSuffice n k`: the L1 claim, for every pair of chords of `k` notes on `n` notes.
* `exists_rotation_sum_le`: for any even, nondecreasing cost `φ : ℤ → ℤ` satisfying the Monge
  crossing inequality (proved here via uncrossing on the integers and shrinking lifts whose span
  is at least `n`), some rotation minimizes `∑ i, φ (shortestDistance (a i) (b (σ i)))`.
* `rotationsSuffice`: proof of `RotationsSuffice n k` for `[NeZero n]` and `0 < k`.
* `rotationsSuffice_sq`: the L2 version (`shortestDistance ^ 2`).
* `rotationsSufficeTriads`: the same comparison on a list model of three-note chords
  (chords as sorted triples of naturals below `n`, the six orders listed as in Hearsight's
  `orders3`, `MusicSpec/Augmented.lean`), bridged from `rotationsSuffice` for every `n ≠ 0`
  (`rotationsSufficeTriads_eq_true`, and in particular `rotationsSufficeTriads_twelve` over all
  48 400 pairs on 12 notes). `scripts/voice_leading.py rotations` also checks 3, 4 and 5 notes on
  12 notes and 3 notes on 24 (in L1 and in L∞).

## Sources

* D. Tymoczko, *A Geometry of Music*, Oxford University Press (2011), §4.9, pp. 145–146:
  removing crossings and moving voices by octaves never enlarges a voice leading, so there is
  always a smallest voice leading between two chords that is a scalar or interscalar
  transposition (strongly crossing free); Figure 4.9.4 p. 146 gives examples.
* D. Tymoczko, *The geometry of musical chords*, Science 313 (2006), supporting online material,
  §4, Theorem 1, p. 4, which the paper says extends to chords of pitch classes (p. 5), and §8,
  pp. 13–14 (the dynamic programme that fixes a first pair and tries each cyclic shift).
* R. E. Burkard, B. Klinz, R. Rudolf, *Perspectives of Monge properties in optimization*,
  *Discrete Appl. Math.* 70 (1996) 95–161, https://doi.org/10.1016/0166-218X(95)00103-X (the
  Monge crossing inequality used in `exists_rotation_sum_le`).
* J. Rabin, J. Delon, Y. Gousseau, *Transportation distances on the circle*, *J. Math. Imaging
  Vision* 41 (2011) 147–167, [arXiv:0906.5499](https://arxiv.org/abs/0906.5499) (optimal
  transport and cyclic shifts on the circle).

What differs from Tymoczko's statement: here chords live on `ZMod n` (`n ≠ 0`) and
`exists_rotation_sum_le` handles every even, nondecreasing Monge cost `φ : ℤ → ℤ` (covering L1
and L2), rather than real pitch classes under the full distribution constraint.

## Lean: what exists

* Mathlib's `Mathlib/Algebra/Order/Rearrangement.lean` gives the rearrangement inequality (L2 on
  the line only, not L1, general Monge costs, or the circle `ZMod n`); Tau Ceti has no circular
  optimal matching theorem.
* PaperLib (Google DeepMind's `formal-papers` v4.36.0, AI-written and agent-reviewed, not
  importable from `KnownResults`) has measure-theoretic Fréchet–Hoeffding couplings on `ℝ`
  (`PaperLib/Probability/Coupling/ProductRearrangement.lean`) and majorization
  (`PaperLib/Analysis/MeanInequalities/MajorizationSchur/HardyPolyaMuirhead.lean`), not finite
  cyclic Monge assignment.
-/

@[expose] public section

namespace VoiceLeading

open Finset Equiv

/-- **The rotations suffice** (Tymoczko 2011, §4.9, pp. 145–146, in L1).
For chords `a`, `b` of `k` notes listed upward and every matching `σ`, some rotation `i ↦ i + r`
moves the voices no more in all. -/
def RotationsSuffice (n k : ℕ) : Prop :=
  ∀ a b : Fin k → ZMod n, StrictMono (fun i => (a i).val) → StrictMono (fun i => (b i).val) →
    ∀ σ : Equiv.Perm (Fin k), ∃ r : Fin k,
      ∑ i, shortestDistance (a i) (b (i + r)) ≤ ∑ i, shortestDistance (a i) (b (σ i))

/-! ### General circular proof -/

private theorem valMinAbs_natAbs_intCast_le {n : ℕ} [NeZero n] (d : ℤ) :
    ((d : ZMod n).valMinAbs.natAbs : ℤ) ≤ |d| := by
  let m : ℤ := (d : ZMod n).valMinAbs
  have hcast : ((d - m : ℤ) : ZMod n) = 0 := by
    rw [Int.cast_sub, ZMod.coe_valMinAbs, sub_self]
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (d - m) n).mp hcast
  have hm_le : 2 * |m| ≤ (n : ℤ) := by
    have h1 := ZMod.natAbs_valMinAbs_le (d : ZMod n)
    have h2 : (m.natAbs : ℤ) = |m| := Int.natCast_natAbs m
    omega
  change (m.natAbs : ℤ) ≤ |d|
  rw [Int.natCast_natAbs]
  by_cases hq0 : q = 0
  · subst hq0
    have : d = m := by linarith
    rw [this]
  · have hqabs : 1 ≤ |q| := Int.one_le_abs hq0
    have hnpos : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    have hnq : (n : ℤ) ≤ |(n : ℤ) * q| := by
      rw [abs_mul, abs_of_nonneg hnpos]
      nlinarith
    have hdm : |(n : ℤ) * q| ≤ |d| + |m| := by
      rw [← hq]
      exact abs_sub d m
    linarith

private theorem strictMono_fin_eq_val {k : ℕ} {g : Fin k → ℕ}
    (hg : StrictMono g) (hlt : ∀ i, g i < k) (i : Fin k) : g i = i.val := by
  have hlo : ∀ j (hj : j < k), j ≤ g ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero => intro _; omega
    | succ j ih =>
      intro hj
      have hj' : j < k := by omega
      have hstep : g ⟨j, hj'⟩ < g ⟨j + 1, hj⟩ := hg (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
      have := ih hj'
      omega
  have hhi : ∀ d (x : Fin k), x.val + d = k - 1 → g x + d ≤ k - 1 := by
    intro d
    induction d with
    | zero =>
      intro x hx
      have := hlt x
      omega
    | succ d ih =>
      intro x hx
      have hx1 : x.val + 1 < k := by omega
      have hlt' : g x < g ⟨x.val + 1, hx1⟩ := hg (Fin.mk_lt_mk.mpr (Nat.lt_succ_self x.val))
      have ih' := ih ⟨x.val + 1, hx1⟩ (by simp; omega)
      omega
  have := i.isLt
  have h1 : i.val ≤ g i := by simpa using hlo i.val i.isLt
  have h2 := hhi (k - 1 - i.val) i (by omega)
  omega

private theorem exists_rotation_of_span_lt {n k : ℕ} [NeZero n] (hk : 0 < k)
    {b : Fin k → ZMod n} (hb : StrictMono (fun i => (b i).val))
    {y : Fin k → ℤ} {π : Equiv.Perm (Fin k)}
    (hy_mono : Monotone y)
    (hy_cast : ∀ i, (y i : ZMod n) = b (π i))
    (hspan : y ⟨k - 1, by omega⟩ - y ⟨0, hk⟩ < n) :
    ∃ r : Fin k, ∀ i, π i = i + r := by
  have hb_inj : Function.Injective b := fun _ _ h => hb.injective (congrArg ZMod.val h)
  have hy_strict : StrictMono y := by
    intro i j hij
    rcases lt_or_eq_of_le (hy_mono (le_of_lt hij)) with hlt | heq
    · exact hlt
    · have hcast : (y i : ZMod n) = (y j : ZMod n) := congrArg Int.cast heq
      rw [hy_cast i, hy_cast j] at hcast
      exact absurd (π.injective (hb_inj hcast)) (ne_of_lt hij)
  let q : Fin k → ℤ := fun i => (y i - ((b (π i)).val : ℤ)) / (n : ℤ)
  have hy_eq : ∀ i, y i = (n : ℤ) * q i + ((b (π i)).val : ℤ) := by
    intro i
    have hdvd : (n : ℤ) ∣ y i - ((b (π i)).val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hy_cast i]
      simp
    have hmul : (n : ℤ) * q i = y i - ((b (π i)).val : ℤ) := Int.mul_ediv_cancel' hdvd
    linarith
  have hnpos : (0 : ℤ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let i₀ : Fin k := ⟨0, hk⟩
  let i₁ : Fin k := ⟨k - 1, by omega⟩
  let m : Fin k := π i₀
  have hval_lt : ∀ x : Fin k, ((b x).val : ℤ) < n := fun x => Int.ofNat_lt.mpr (ZMod.val_lt _)
  have hval_nonneg : ∀ x : Fin k, (0 : ℤ) ≤ ((b x).val : ℤ) := fun x => Int.natCast_nonneg _
  have hq_bounds : ∀ i, q i₀ ≤ q i ∧ q i ≤ q i₀ + 1 := by
    intro i
    have hi0 : y i₀ ≤ y i := hy_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hi1 : y i ≤ y i₁ := hy_mono (Fin.mk_le_mk.mpr (by omega))
    have hlo : (n : ℤ) * (q i₀ - q i) < n := by
      have := hy_eq i₀; have := hy_eq i
      have := hval_nonneg (π i₀); have := hval_lt (π i)
      linarith
    have hhi : (n : ℤ) * (q i - q i₀) < 2 * n := by
      have := hy_eq i₀; have := hy_eq i
      have := hval_nonneg (π i); have := hval_lt (π i₀)
      linarith
    have h1 : q i₀ - q i < 1 := by nlinarith
    have h2 : q i - q i₀ < 2 := by nlinarith
    omega
  have hq_mono : Monotone q := by
    intro i j hij
    have hlt : y i ≤ y j := hy_mono hij
    have hdiff : (n : ℤ) * (q i - q j) < n := by
      have := hy_eq i; have := hy_eq j
      have := hval_nonneg (π i); have := hval_lt (π j)
      linarith
    have : q i - q j < 1 := by nlinarith
    omega
  have hq_eq0 : ∀ i, q i = q i₀ → m ≤ π i := by
    intro i hqi
    have hi0 : y i₀ ≤ y i := hy_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hle : (b m).val ≤ (b (π i)).val := by
      have := hy_eq i₀; have := hy_eq i
      rw [hqi] at this
      change y i₀ = (n : ℤ) * q i₀ + ((b m).val : ℤ) at *
      omega
    exact hb.le_iff_le.mp hle
  have hq_eq1 : ∀ i, q i = q i₀ + 1 → π i < m := by
    intro i hqi
    have hi1 : y i ≤ y i₁ := hy_mono (Fin.mk_le_mk.mpr (by omega))
    have hlt : (b (π i)).val < (b m).val := by
      have := hy_eq i₀; have := hy_eq i
      rw [hqi] at this
      change y i₀ = (n : ℤ) * q i₀ + ((b m).val : ℤ) at *
      linarith
    exact hb.lt_iff_lt.mp hlt
  let g : Fin k → ℕ := fun i =>
    if m ≤ π i then (π i).val - m.val else k + (π i).val - m.val
  have hg_lt : ∀ i, g i < k := by
    intro i
    dsimp [g]
    split_ifs with h
    · have := (π i).isLt; omega
    · have hm : (π i).val < m.val := not_le.mp h
      have := m.isLt; omega
  have hg_strict : StrictMono g := by
    intro i j hij
    have hyij : y i < y j := hy_strict hij
    have hqi := hq_bounds i
    have hqj := hq_bounds j
    have hqle : q i ≤ q j := hq_mono (le_of_lt hij)
    dsimp [g]
    rcases (by omega : q i = q i₀ ∨ q i = q i₀ + 1) with hi0 | hi1 <;>
      rcases (by omega : q j = q i₀ ∨ q j = q i₀ + 1) with hj0 | hj1
    · have hmi := hq_eq0 i hi0
      have hmj := hq_eq0 j hj0
      simp only [hmi, hmj, ↓reduceIte]
      have hltv : (b (π i)).val < (b (π j)).val := by
        have := hy_eq i; have := hy_eq j
        rw [hi0, hj0] at *
        omega
      have hltπ : π i < π j := hb.lt_iff_lt.mp hltv
      have hmi' : m.val ≤ (π i).val := hmi
      have hltπ' : (π i).val < (π j).val := hltπ
      omega
    · have hmi := hq_eq0 i hi0
      have hmj := hq_eq1 j hj1
      simp only [hmi, not_le.mpr hmj, ↓reduceIte]
      have hmi' : m.val ≤ (π i).val := hmi
      have hpi_lt : (π i).val < k := (π i).isLt
      omega
    · omega
    · have hmi := hq_eq1 i hi1
      have hmj := hq_eq1 j hj1
      simp only [not_le.mpr hmi, not_le.mpr hmj, ↓reduceIte]
      have hltv : (b (π i)).val < (b (π j)).val := by
        have := hy_eq i; have := hy_eq j
        rw [hi1, hj1] at *
        omega
      have hltπ : π i < π j := hb.lt_iff_lt.mp hltv
      have hmi' : (π i).val < m.val := hmi
      have hm_lt : m.val < k := m.isLt
      have hltπ' : (π i).val < (π j).val := hltπ
      omega
  have hg_eq : ∀ i, g i = i.val := strictMono_fin_eq_val hg_strict hg_lt
  refine ⟨m, fun i => ?_⟩
  apply Fin.ext
  rw [Fin.val_add]
  have hgi := hg_eq i
  dsimp [g] at hgi
  split_ifs at hgi with hmi
  · have hmi' : m.val ≤ (π i).val := hmi
    have hlt : i.val + m.val < k := by
      have := (π i).isLt
      omega
    rw [Nat.mod_eq_of_lt hlt]
    omega
  · have hmi' : (π i).val < m.val := not_le.mp hmi
    have hm_lt : m.val < k := m.isLt
    have hsum : i.val + m.val = k + (π i).val := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem sum_natAbs_sq_sub {n k : ℕ} [NeZero n] (y : Fin k → ℤ)
    (i₀ i₁ : Fin k) (hne : i₀ ≠ i₁) (hspan : (n : ℤ) < y i₁ - y i₀) :
    ∑ i, (Function.update (Function.update y i₀ (y i₁ - n)) i₁ (y i₀ + n) i).natAbs ^ 2 <
      ∑ i, (y i).natAbs ^ 2 := by
  let y₁ := Function.update (Function.update y i₀ (y i₁ - n)) i₁ (y i₀ + n)
  suffices h : ∑ i, (y₁ i) ^ 2 < ∑ i, (y i) ^ 2 by
    zify
    simpa only [sq_abs] using h
  have hy1_i0 : y₁ i₀ = y i₁ - n := by
    simp [y₁, Function.update_of_ne hne]
  have hy1_i1 : y₁ i₁ = y i₀ + n := by
    simp [y₁]
  have hy1_other : ∀ c : Fin k, c ≠ i₀ → c ≠ i₁ → y₁ c = y c := by
    intro c hc0 hc1
    simp [y₁, hc0, hc1]
  have hdiff : ∑ i, (y i) ^ 2 - ∑ i, (y₁ i) ^ 2 =
      ((y i₀) ^ 2 - (y₁ i₀) ^ 2) + ((y i₁) ^ 2 - (y₁ i₁) ^ 2) := by
    rw [← Finset.sum_sub_distrib,
      Finset.sum_eq_add_of_mem i₀ i₁ (mem_univ i₀) (mem_univ i₁) hne]
    intro c _ hc
    rw [hy1_other c hc.1 hc.2, sub_self]
  have hnpos : (0 : ℤ) < n := Int.natCast_pos.mpr (NeZero.pos n)
  have hpos : 0 < ((y i₀) ^ 2 - (y₁ i₀) ^ 2) + ((y i₁) ^ 2 - (y₁ i₁) ^ 2) := by
    rw [hy1_i0, hy1_i1]
    have hsq : ((y i₀) ^ 2 - (y i₁ - n) ^ 2) + ((y i₁) ^ 2 - (y i₀ + n) ^ 2) =
        2 * (n : ℤ) * (y i₁ - y i₀ - n) := by ring
    rw [hsq]
    nlinarith
  linarith

/-- **General circular Monge optimality**: for any even, nondecreasing cost `φ : ℤ → ℤ` obeying
the Monge crossing inequality (`|x - y|` for L1, `(x - y) ^ 2` for L2), some rotation of `b`
realizes a cost at most that of any permutation `σ`. -/
theorem exists_rotation_sum_le {n k : ℕ} [NeZero n] (hk : 0 < k)
    (φ : ℤ → ℤ)
    (hφ_even : ∀ x, φ (-x) = φ x)
    (hφ_mono : ∀ x y : ℤ, 0 ≤ x → x ≤ y → φ x ≤ φ y)
    (hφ_monge : ∀ x x' y y' : ℤ, x ≤ x' → y ≤ y' →
      φ (x - y) + φ (x' - y') ≤ φ (x - y') + φ (x' - y))
    (a b : Fin k → ZMod n)
    (ha : StrictMono (fun i => (a i).val))
    (hb : StrictMono (fun i => (b i).val))
    (σ : Equiv.Perm (Fin k)) :
    ∃ r : Fin k,
      ∑ i, φ (shortestDistance (a i) (b (i + r)) : ℤ) ≤
        ∑ i, φ (shortestDistance (a i) (b (σ i)) : ℤ) := by
  let A : Fin k → ℤ := fun i => ((a i).val : ℤ)
  have hA_mono : Monotone A := fun i j hij => Int.ofNat_le.mpr (ha.monotone hij)
  have hA_cast : ∀ i, (A i : ZMod n) = a i := fun i => by
    dsimp [A]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hA_nonneg : ∀ i, 0 ≤ A i := fun i => Int.natCast_nonneg _
  have hA_lt : ∀ i, A i < n := fun i => Int.ofNat_lt.mpr (ZMod.val_lt _)
  have hφ_abs : ∀ x : ℤ, φ |x| = φ x := by
    intro x
    rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]
    · rw [h1, hφ_even]
  have hb_inj : Function.Injective b := fun _ _ h => hb.injective (congrArg ZMod.val h)
  have h_ind : ∀ (M : ℕ) (y : Fin k → ℤ) (π : Equiv.Perm (Fin k)),
      (∑ i, (y i).natAbs ^ 2) = M →
      Monotone y →
      (∀ i, (y i : ZMod n) = b (π i)) →
      ∃ r : Fin k, ∑ i, φ (shortestDistance (a i) (b (i + r)) : ℤ) ≤ ∑ i, φ (A i - y i) := by
    intro M
    induction M using Nat.strong_induction_on with
    | ind M ih =>
      intro y π hM hy_mono hy_cast
      let i₀ : Fin k := ⟨0, hk⟩
      let i₁ : Fin k := ⟨k - 1, by omega⟩
      by_cases hspan : y i₁ - y i₀ < n
      · obtain ⟨r, hr⟩ := exists_rotation_of_span_lt hk hb hy_mono hy_cast hspan
        refine ⟨r, Finset.sum_le_sum fun i _ => ?_⟩
        rw [← hr i, ← hy_cast i, ← hA_cast i]
        unfold shortestDistance
        have h1 : (((y i - A i : ℤ) : ZMod n).valMinAbs.natAbs : ℤ) ≤ |y i - A i| :=
          valMinAbs_natAbs_intCast_le (y i - A i)
        rw [Int.cast_sub] at h1
        calc
          φ ((((y i : ZMod n) - (A i : ZMod n)).valMinAbs.natAbs : ℤ))
              ≤ φ |y i - A i| := hφ_mono _ _ (Int.natCast_nonneg _) h1
          _ = φ (A i - y i) := by rw [abs_sub_comm, hφ_abs]
      · have hge : (n : ℤ) ≤ y i₁ - y i₀ := not_lt.mp hspan
        have hne_val : y i₁ - y i₀ ≠ n := by
          intro heq
          have hcast : (y i₁ : ZMod n) = (y i₀ : ZMod n) := by
            have h1 : y i₁ = y i₀ + n := by linarith
            rw [h1, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
          rw [hy_cast i₁, hy_cast i₀] at hcast
          have hi01 : i₁ = i₀ := π.injective (hb_inj hcast)
          have h01 : (i₁ : ℕ) = (i₀ : ℕ) := congrArg Fin.val hi01
          simp only [i₀, i₁] at h01
          have : y i₁ = y i₀ := by
            have := congrArg y hi01
            exact this
          have hn0 : (n : ℤ) = 0 := by linarith
          have hn_pos : (0 : ℤ) < n := Int.natCast_pos.mpr (NeZero.pos n)
          linarith
        have hgt : (n : ℤ) < y i₁ - y i₀ := lt_of_le_of_ne hge (Ne.symm hne_val)
        have hi01 : i₀ ≠ i₁ := by
          intro h
          have : y i₁ = y i₀ := congrArg y h.symm
          have hn_pos : (0 : ℤ) < n := Int.natCast_pos.mpr (NeZero.pos n)
          linarith
        let y₁ : Fin k → ℤ := Function.update (Function.update y i₀ (y i₁ - n)) i₁ (y i₀ + n)
        let π₁ : Equiv.Perm (Fin k) := (Equiv.swap i₀ i₁).trans π
        have hy1_cast : ∀ i, (y₁ i : ZMod n) = b (π₁ i) := by
          intro i
          dsimp [y₁, π₁]
          by_cases hi1 : i = i₁
          · subst hi1
            rw [Function.update_self, Equiv.swap_apply_right, Int.cast_add, Int.cast_natCast,
              ZMod.natCast_self, add_zero, hy_cast i₀]
          · rw [Function.update_of_ne hi1]
            by_cases hi0 : i = i₀
            · subst hi0
              rw [Function.update_self, Equiv.swap_apply_left, Int.cast_sub, Int.cast_natCast,
                ZMod.natCast_self, sub_zero, hy_cast i₁]
            · rw [Function.update_of_ne hi0, Equiv.swap_apply_of_ne_of_ne hi0 hi1, hy_cast i]
        have hy1_le : ∑ i, φ (A i - y₁ i) ≤ ∑ i, φ (A i - y i) := by
          have hy1_i0 : y₁ i₀ = y i₁ - n := by simp [y₁, Function.update_of_ne hi01]
          have hy1_i1 : y₁ i₁ = y i₀ + n := by simp [y₁]
          have hy1_other : ∀ c, c ≠ i₀ → c ≠ i₁ → y₁ c = y c := fun c h0 h1 => by
            simp [y₁, h0, h1]
          have hdiff : ∑ i, φ (A i - y₁ i) - ∑ i, φ (A i - y i) =
              (φ (A i₀ - y₁ i₀) - φ (A i₀ - y i₀)) + (φ (A i₁ - y₁ i₁) - φ (A i₁ - y i₁)) := by
            rw [← Finset.sum_sub_distrib,
              Finset.sum_eq_add_of_mem i₀ i₁ (mem_univ i₀) (mem_univ i₁) hi01]
            intro c _ hc
            rw [hy1_other c hc.1 hc.2, sub_self]
          have hA10 : A i₁ - n ≤ A i₀ := by
            have := hA_lt i₁; have := hA_nonneg i₀
            linarith
          have hy01 : y i₀ ≤ y i₁ - n := by linarith
          have hm := hφ_monge (A i₁ - n) (A i₀) (y i₀) (y i₁ - n) hA10 hy01
          have e1 : (A i₁ - n) - y i₀ = A i₁ - (y i₀ + n) := by ring
          have e2 : (A i₁ - n) - (y i₁ - n) = A i₁ - y i₁ := by ring
          rw [e1, e2] at hm
          rw [hy1_i0, hy1_i1] at hdiff
          linarith
        have hM1 : (∑ i, (y₁ i).natAbs ^ 2) < M := by
          rw [← hM]
          exact sum_natAbs_sq_sub y i₀ i₁ hi01 hgt
        let τ : Equiv.Perm (Fin k) := Tuple.sort y₁
        let y₂ : Fin k → ℤ := y₁ ∘ τ
        let π₂ : Equiv.Perm (Fin k) := τ.trans π₁
        have hy2_mono : Monotone y₂ := Tuple.monotone_sort y₁
        have hy2_cast : ∀ i, (y₂ i : ZMod n) = b (π₂ i) := fun i => hy1_cast (τ i)
        have hM2 : ∑ i, (y₂ i).natAbs ^ 2 = ∑ i, (y₁ i).natAbs ^ 2 := by
          simpa [y₂] using Equiv.sum_comp τ (fun j => (y₁ j).natAbs ^ 2)
        have hy2_le : ∑ i, φ (A i - y₂ i) ≤ ∑ i, φ (A i - y₁ i) := by
          have hmonge : IsMonge fun i j => φ (A i - y₂ j) := fun _ _ _ _ hi hj =>
            hφ_monge _ _ _ _ (hA_mono hi) (hy2_mono hj)
          have hperm := sum_le_sum_perm_of_isMonge (fun i j => φ (A i - y₂ j)) hmonge τ.symm
          refine hperm.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
          simp [y₂]
        obtain ⟨r, hr⟩ := ih (∑ i, (y₂ i).natAbs ^ 2) (hM2 ▸ hM1) y₂ π₂ rfl hy2_mono hy2_cast
        exact ⟨r, hr.trans (hy2_le.trans hy1_le)⟩
  let y₀ : Fin k → ℤ := fun i => A i + (b (σ i) - a i).valMinAbs
  have hy0_cast : ∀ i, (y₀ i : ZMod n) = b (σ i) := by
    intro i
    dsimp [y₀]
    rw [Int.cast_add, hA_cast i, ZMod.coe_valMinAbs, add_sub_cancel]
  have hy0_sum : ∑ i, φ (A i - y₀ i) = ∑ i, φ (shortestDistance (a i) (b (σ i)) : ℤ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdiff : A i - y₀ i = -((b (σ i) - a i).valMinAbs) := by
      dsimp [y₀]
      ring
    rw [hdiff, hφ_even, ← hφ_abs, ← Int.natCast_natAbs]
    rfl
  let τ₀ : Equiv.Perm (Fin k) := Tuple.sort y₀
  let y₀s : Fin k → ℤ := y₀ ∘ τ₀
  let π₀ : Equiv.Perm (Fin k) := τ₀.trans σ
  have hy0s_le : ∑ i, φ (A i - y₀s i) ≤ ∑ i, φ (A i - y₀ i) := by
    have hmonge : IsMonge fun i j => φ (A i - y₀s j) := fun _ _ _ _ hi hj =>
      hφ_monge _ _ _ _ (hA_mono hi) (Tuple.monotone_sort y₀ hj)
    have hperm := sum_le_sum_perm_of_isMonge (fun i j => φ (A i - y₀s j)) hmonge τ₀.symm
    refine hperm.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    simp [y₀s]
  obtain ⟨r, hr⟩ := h_ind (∑ i, (y₀s i).natAbs ^ 2) y₀s π₀ rfl (Tuple.monotone_sort y₀)
    (fun i => hy0_cast (τ₀ i))
  exact ⟨r, hr.trans (hy0s_le.trans_eq hy0_sum)⟩

/-- **The rotations suffice in L1** (Tymoczko 2011, §4.9, pp. 145–146): for `n ≠ 0` and `0 < k`,
no one-to-one voice leading beats the best rotation in L1. -/
theorem rotationsSuffice {n k : ℕ} [NeZero n] (hk : 0 < k) : RotationsSuffice n k := by
  intro a b ha hb σ
  obtain ⟨r, hr⟩ := exists_rotation_sum_le hk abs abs_neg
    (fun x y hx hxy => by linarith [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)])
    (fun _ _ _ _ hx hy => abs_sub_add_abs_sub_le hx hy) a b ha hb σ
  exact ⟨r, by exact_mod_cast hr⟩

/-- **The rotations suffice in L2**: for `n ≠ 0` and `0 < k`, no one-to-one voice leading beats
the best rotation in squared distance. -/
theorem rotationsSuffice_sq {n k : ℕ} [NeZero n] (hk : 0 < k)
    (a b : Fin k → ZMod n)
    (ha : StrictMono (fun i => (a i).val)) (hb : StrictMono (fun i => (b i).val))
    (σ : Equiv.Perm (Fin k)) :
    ∃ r : Fin k,
      ∑ i, shortestDistance (a i) (b (i + r)) ^ 2 ≤ ∑ i, shortestDistance (a i) (b (σ i)) ^ 2 := by
  obtain ⟨r, hr⟩ := exists_rotation_sum_le hk (fun x => x ^ 2) (fun x => by ring)
    (fun x y hx hxy => by nlinarith)
    (fun _ _ _ _ hx hy => sq_sub_add_sq_sub_le hx hy) a b ha hb σ
  exact ⟨r, by exact_mod_cast hr⟩

/-! ### A list model, for the kernel -/

/-- The shortest distance on `n` notes, on naturals below `n`. -/
def natDistance (n x y : ℕ) : ℕ := min ((y + n - x) % n) ((x + n - y) % n)

/-- The three-note chords of `n` notes, as sorted triples. -/
def triads (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).flatMap fun x => (List.range n).flatMap fun y => (List.range n).filterMap
    fun z => if x < y ∧ y < z then some (x, y, z) else none

/-- The L1 size of the voice leading `a₀ → b₀, a₁ → b₁, a₂ → b₂`. -/
def size3 (n : ℕ) (a b : ℕ × ℕ × ℕ) : ℕ :=
  natDistance n a.1 b.1 + natDistance n a.2.1 b.2.1 + natDistance n a.2.2 b.2.2

/-- The least L1 size over the three rotations of `b`. -/
def bestRotation (n : ℕ) (a b : ℕ × ℕ × ℕ) : ℕ :=
  min (size3 n a b) (min (size3 n a (b.2.1, b.2.2, b.1)) (size3 n a (b.2.2, b.1, b.2.1)))

/-- The other three orders of `b` (the matchings with crossings). -/
def crossedOrders (b : ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ) :=
  [(b.1, b.2.2, b.2.1), (b.2.1, b.1, b.2.2), (b.2.2, b.2.1, b.1)]

/-- For every first chord in `as` and every second chord: no crossed order beats the best
rotation. -/
def rotationsSufficeFrom (n : ℕ) (as : List (ℕ × ℕ × ℕ)) : Bool :=
  as.all fun a => (triads n).all fun b =>
    (crossedOrders b).all fun c => bestRotation n a b ≤ size3 n a c

/-- Every pair of three-note chords: no crossed order beats the best rotation. -/
def rotationsSufficeTriads (n : ℕ) : Bool := rotationsSufficeFrom n (triads n)

private theorem natCast_sub_natCast_val {n x y : ℕ} [NeZero n] (hx : x < n) :
    ((y : ZMod n) - (x : ZMod n)).val = (y + n - x) % n := by
  have hcast : (y : ZMod n) - (x : ZMod n) = ((y + n - x : ℕ) : ZMod n) := by
    have hle : x ≤ y + n := by omega
    rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]
  rw [hcast, ZMod.val_natCast]

theorem natDistance_eq_shortestDistance {n x y : ℕ} [NeZero n] (hx : x < n) (hy : y < n) :
    natDistance n x y = shortestDistance (x : ZMod n) (y : ZMod n) := by
  unfold natDistance shortestDistance
  rw [ZMod.valMinAbs_natAbs_eq_min, natCast_sub_natCast_val hx]
  by_cases hxy : (y : ZMod n) - (x : ZMod n) = 0
  · have hxy' : y = x := by
      have h1 : (y : ZMod n) = (x : ZMod n) := sub_eq_zero.mp hxy
      have h2 := congrArg ZMod.val h1
      rwa [ZMod.val_natCast_of_lt hy, ZMod.val_natCast_of_lt hx] at h2
    subst hxy'
    simp
  · have hneg : n - ((y : ZMod n) - (x : ZMod n)).val = ((x : ZMod n) - (y : ZMod n)).val := by
      have hval := ZMod.neg_val ((y : ZMod n) - (x : ZMod n))
      simp only [hxy, ↓reduceIte, neg_sub] at hval
      exact hval.symm
    rw [← natCast_sub_natCast_val hx, hneg, natCast_sub_natCast_val hy]

theorem mem_triads_iff {n : ℕ} {a : ℕ × ℕ × ℕ} :
    a ∈ triads n ↔ a.1 < a.2.1 ∧ a.2.1 < a.2.2 ∧ a.2.2 < n := by
  rcases a with ⟨x, y, z⟩
  simp only [triads, List.mem_flatMap, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨x', hx', y', hy', z', hz', hif⟩
    split_ifs at hif with hcond
    cases hif
    exact ⟨hcond.1, hcond.2, hz'⟩
  · rintro ⟨hxy, hyz, hzn⟩
    exact ⟨x, by omega, y, by omega, z, hzn, by simp [hxy, hyz]⟩

private def vec3 {n : ℕ} (a : ℕ × ℕ × ℕ) : Fin 3 → ZMod n :=
  fun | 0 => (a.1 : ZMod n) | 1 => (a.2.1 : ZMod n) | 2 => (a.2.2 : ZMod n)

private theorem vec3_strictMono {n : ℕ} {a : ℕ × ℕ × ℕ}
    (ha : a.1 < a.2.1 ∧ a.2.1 < a.2.2 ∧ a.2.2 < n) :
    StrictMono (fun i : Fin 3 => (vec3 (n := n) a i).val) := by
  intro i j hij
  rw [Fin.lt_def] at hij
  rcases i with ⟨_ | _ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
    dsimp at hij
  all_goals first
    | omega
    | (dsimp [vec3]; rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]; omega)

theorem rotationsSufficeFrom_eq_true {n : ℕ} [NeZero n] {l : List (ℕ × ℕ × ℕ)}
    (hl : ∀ a ∈ l, a.1 < a.2.1 ∧ a.2.1 < a.2.2 ∧ a.2.2 < n) :
    rotationsSufficeFrom n l = true := by
  rw [rotationsSufficeFrom, List.all_eq_true]
  intro a ha
  rw [List.all_eq_true]
  intro b hb
  have ha' := hl a ha
  have hb' := mem_triads_iff.mp hb
  let va : Fin 3 → ZMod n := vec3 a
  let vb : Fin 3 → ZMod n := vec3 b
  have hva : StrictMono (fun i => (va i).val) := vec3_strictMono ha'
  have hvb : StrictMono (fun i => (vb i).val) := vec3_strictMono hb'
  have hrot : ∀ r : Fin 3,
      bestRotation n a b ≤ ∑ i, shortestDistance (va i) (vb (i + r)) := by
    intro r
    rw [Fin.sum_univ_three]
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp
    rcases hr with rfl | rfl | rfl
    · have hsum : shortestDistance (va 0) (vb (0 + 0)) + shortestDistance (va 1) (vb (1 + 0)) +
          shortestDistance (va 2) (vb (2 + 0)) = size3 n a b := by
        dsimp [va, vb, vec3, size3]
        rw [← natDistance_eq_shortestDistance (by omega) (by omega),
          ← natDistance_eq_shortestDistance (by omega) (by omega),
          ← natDistance_eq_shortestDistance (by omega) (by omega)]
      rw [hsum]; simp only [bestRotation]; omega
    · have hsum : shortestDistance (va 0) (vb (0 + 1)) + shortestDistance (va 1) (vb (1 + 1)) +
          shortestDistance (va 2) (vb (2 + 1)) = size3 n a (b.2.1, b.2.2, b.1) := by
        dsimp [va, vb, vec3, size3]
        rw [← natDistance_eq_shortestDistance (by omega) (by omega),
          ← natDistance_eq_shortestDistance (by omega) (by omega),
          ← natDistance_eq_shortestDistance (by omega) (by omega)]
      rw [hsum]; simp only [bestRotation]; omega
    · have hsum : shortestDistance (va 0) (vb (0 + 2)) + shortestDistance (va 1) (vb (1 + 2)) +
          shortestDistance (va 2) (vb (2 + 2)) = size3 n a (b.2.2, b.1, b.2.1) := by
        dsimp [va, vb, vec3, size3]
        rw [← natDistance_eq_shortestDistance (by omega) (by omega),
          ← natDistance_eq_shortestDistance (by omega) (by omega),
          ← natDistance_eq_shortestDistance (by omega) (by omega)]
      rw [hsum]; simp only [bestRotation]; omega
  have hcrossed : ∀ σ : Equiv.Perm (Fin 3),
      bestRotation n a b ≤ ∑ i, shortestDistance (va i) (vb (σ i)) := by
    intro σ
    obtain ⟨r, hr⟩ := rotationsSuffice (n := n) (k := 3) (by decide) va vb hva hvb σ
    exact (hrot r).trans hr
  rw [crossedOrders, List.all_cons, List.all_cons, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  refine ⟨?_, ?_, ?_⟩
  · have hc := hcrossed (Equiv.swap 1 2)
    rw [Fin.sum_univ_three] at hc
    have hsum : shortestDistance (va 0) (vb (Equiv.swap 1 2 0)) +
          shortestDistance (va 1) (vb (Equiv.swap 1 2 1)) +
          shortestDistance (va 2) (vb (Equiv.swap 1 2 2)) =
        size3 n a (b.1, b.2.2, b.2.1) := by
      dsimp [va, vb, vec3, size3]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)]
      rw [← natDistance_eq_shortestDistance (by omega) (by omega),
        ← natDistance_eq_shortestDistance (by omega) (by omega),
        ← natDistance_eq_shortestDistance (by omega) (by omega)]
    exact hc.trans_eq hsum
  · have hc := hcrossed (Equiv.swap 0 1)
    rw [Fin.sum_univ_three] at hc
    have hsum : shortestDistance (va 0) (vb (Equiv.swap 0 1 0)) +
          shortestDistance (va 1) (vb (Equiv.swap 0 1 1)) +
          shortestDistance (va 2) (vb (Equiv.swap 0 1 2)) =
        size3 n a (b.2.1, b.1, b.2.2) := by
      dsimp [va, vb, vec3, size3]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]
      rw [← natDistance_eq_shortestDistance (by omega) (by omega),
        ← natDistance_eq_shortestDistance (by omega) (by omega),
        ← natDistance_eq_shortestDistance (by omega) (by omega)]
    exact hc.trans_eq hsum
  · have hc := hcrossed (Equiv.swap 0 2)
    rw [Fin.sum_univ_three] at hc
    have hsum : shortestDistance (va 0) (vb (Equiv.swap 0 2 0)) +
          shortestDistance (va 1) (vb (Equiv.swap 0 2 1)) +
          shortestDistance (va 2) (vb (Equiv.swap 0 2 2)) =
        size3 n a (b.2.2, b.2.1, b.1) := by
      dsimp [va, vb, vec3, size3]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)]
      rw [← natDistance_eq_shortestDistance (by omega) (by omega),
        ← natDistance_eq_shortestDistance (by omega) (by omega),
        ← natDistance_eq_shortestDistance (by omega) (by omega)]
    exact hc.trans_eq hsum

/-- On every nonzero note clock, the best of the three rotations beats every crossed triad order. -/
theorem rotationsSufficeTriads_eq_true (n : ℕ) [NeZero n] :
    rotationsSufficeTriads n = true :=
  rotationsSufficeFrom_eq_true fun _ ha => mem_triads_iff.mp ha

theorem rotationsSufficeFrom_append (n : ℕ) (l l' : List (ℕ × ℕ × ℕ)) :
    rotationsSufficeFrom n (l ++ l') =
      (rotationsSufficeFrom n l && rotationsSufficeFrom n l') := by
  simp [rotationsSufficeFrom, List.all_append]

theorem triads_twelve_length : (triads 12).length = 220 := by decide +kernel

theorem rotationsSufficeFrom_twelve_part₁ :
    rotationsSufficeFrom 12 ((triads 12).take 55) = true :=
  rotationsSufficeFrom_eq_true fun _ ha => mem_triads_iff.mp (List.mem_of_mem_take ha)

theorem rotationsSufficeFrom_twelve_part₂ :
    rotationsSufficeFrom 12 (((triads 12).drop 55).take 55) = true :=
  rotationsSufficeFrom_eq_true fun _ ha =>
    mem_triads_iff.mp (List.mem_of_mem_drop (List.mem_of_mem_take ha))

theorem rotationsSufficeFrom_twelve_part₃ :
    rotationsSufficeFrom 12 ((((triads 12).drop 55).drop 55).take 55) = true :=
  rotationsSufficeFrom_eq_true fun _ ha =>
    mem_triads_iff.mp (List.mem_of_mem_drop (List.mem_of_mem_drop (List.mem_of_mem_take ha)))

theorem rotationsSufficeFrom_twelve_part₄ :
    rotationsSufficeFrom 12 ((((triads 12).drop 55).drop 55).drop 55) = true :=
  rotationsSufficeFrom_eq_true fun _ ha =>
    mem_triads_iff.mp (List.mem_of_mem_drop (List.mem_of_mem_drop (List.mem_of_mem_drop ha)))

/-- On 12 notes, for all 48 400 pairs of three-note chords, the best of the three rotations is a
smallest voice leading in L1 (proved via `rotationsSuffice`, with no exhaustive search). -/
theorem rotationsSufficeTriads_twelve : rotationsSufficeTriads 12 = true :=
  rotationsSufficeTriads_eq_true 12

end VoiceLeading
