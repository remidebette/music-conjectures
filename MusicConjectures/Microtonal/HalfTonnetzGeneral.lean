module

public import MusicConjectures.Microtonal.HalfTonnetz
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The half-size Tonnetz in every tuning

`HalfTonnetz` finds, on 24 notes, one torus that holds the Tonnetz of the 12-note triads at double
size: its steps are half a major third and half a minor third. This file does it for any tuning of
`m` notes, with a major third of `T` steps and a minor third of `M` steps.

* **An odd number of notes** (19, 31): every interval has exactly one half in the tuning
  (`exists_unique_half`), so the half-size Tonnetz is already there, and it reaches all the notes
  when the Tonnetz of the thirds does (`half_reaches_of_odd`). On 31 notes its steps are 5, 4 and
  their sum, the neutral third 9 (`thirtyOne`).
* **Twice as many notes.** An old note `x` is now `2 x`, and the thirds are `2 T` and `2 M`. Each
  has two halves, `T` and `T + m`, `M` and `M + m` (`double_eq_iff`): four lattices. In other
  words the
  half-size Tonnetz has the same step numbers as the old one, read on a note clock twice as long.
  A lattice reaches all the notes unless both steps are even (`half_reaches_iff`). When `m` is even
  the four do (`half_reaches_of_even`); when `m` is odd three do, and the fourth one is the old
  Tonnetz again (`card_reaching_of_odd`).
* **They are tori** (`card_triangles_general`, `card_edges_general`, `two_triangles_on_edge`): `n`
  notes, `3 n` edges and `2 n` triangles, two on each edge, as soon as the six neighbours of a note
  are different (`SixNeighbours`), which passes from the old Tonnetz to the new one
  (`SixNeighbours.of_cast`).
* **Major and minor triads at double size** (`up_double`, `down_double`): each is cut in four small
  triangles, and the two triads on the same fifth share the side that carries the neutral triad.
  Doubling every interval turns the half-size Tonnetz into the old one (`image_double`).
* **Which lattices are the same for the old notes?** When `m` is even, multiplying by `1 + m` fixes
  the old notes and moves the new ones by half the note clock (`mul_one_add_half`): it exchanges
  the four lattices two by two. When `m` is odd only `1` fixes the old notes
  (`eq_one_of_fixes_old`).

* **Twenty-four notes** (`halves`, `torus_twentyFour`, `major_minor_double`): the case
  `m = 12` of `HalfTonnetz.lean`, from the general statements.

The case of `k` times as many notes is the same: the lattice of `a ≡ T` and `b ≡ M` modulo `m`
reaches the `k m` notes exactly when no prime factor of `k` divides both (`fine_reaches_iff`).

**Sources.** The surfaces made by the transpositions and mirrors of a three-note chord are
classified by M. J. Catanzaro, "Generalized Tonnetze", J. Math. Music 5 (2011) 117–139,
arXiv:1612.03519. Halving the steps, and what is said here of it, is ours; we did not find it in a
source.
-/

@[expose] public section

namespace HalfTonnetz

open Finset

/-! ### Which notes a lattice reaches -/

/-- The steps `a` and `b` reach all the `n` notes exactly when `a`, `b` and `n` have no common
factor. -/
theorem closure_pair_eq_top_iff {n : ℕ} (a b : ℕ) :
    AddSubgroup.closure {(a : ZMod n), (b : ZMod n)} = ⊤ ↔ Nat.gcd (Nat.gcd a b) n = 1 := by
  constructor
  · intro h
    set d := Nat.gcd (Nat.gcd a b) n with hd
    have hdn : d ∣ n := Nat.gcd_dvd_right _ _
    have hda : d ∣ a := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    have hdb : d ∣ b := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    let f := (ZMod.castHom hdn (ZMod d)).toAddMonoidHom
    have hker : AddSubgroup.closure {(a : ZMod n), (b : ZMod n)} ≤ f.ker := by
      rw [AddSubgroup.closure_le]
      rintro x (rfl | rfl)
      · exact (map_natCast (ZMod.castHom hdn (ZMod d)) a).trans
          ((ZMod.natCast_eq_zero_iff _ _).mpr hda)
      · exact (map_natCast (ZMod.castHom hdn (ZMod d)) b).trans
          ((ZMod.natCast_eq_zero_iff _ _).mpr hdb)
    have h1 : (1 : ZMod n) ∈ f.ker := hker (h ▸ trivial)
    have h1 : ((1 : ℕ) : ZMod d) = 0 := by
      rw [Nat.cast_one, ← map_one (ZMod.castHom hdn (ZMod d))]; exact h1
    exact Nat.dvd_one.mp ((ZMod.natCast_eq_zero_iff _ _).mp h1)
  · intro h
    have e1 := Nat.gcd_eq_gcd_ab (Nat.gcd a b) n
    have e2 := Nat.gcd_eq_gcd_ab a b
    rw [h, e2] at e1
    have e := congrArg (Int.cast : ℤ → ZMod n) e1
    push_cast at e
    rw [ZMod.natCast_self, zero_mul, add_zero] at e
    have ha := AddSubgroup.subset_closure (k := {(a : ZMod n), (b : ZMod n)}) (Or.inl rfl)
    have hb := AddSubgroup.subset_closure (k := {(a : ZMod n), (b : ZMod n)}) (Or.inr rfl)
    have h1 : (1 : ZMod n) ∈ AddSubgroup.closure {(a : ZMod n), (b : ZMod n)} := by
      have := add_mem (AddSubgroup.zsmul_mem _ ha (Nat.gcdA a b * Nat.gcdA (Nat.gcd a b) n))
        (AddSubgroup.zsmul_mem _ hb (Nat.gcdB a b * Nat.gcdA (Nat.gcd a b) n))
      rw [zsmul_eq_mul, zsmul_eq_mul] at this
      convert this using 1
      push_cast
      linear_combination e
    refine (AddSubgroup.eq_top_iff' _).mpr fun x => ?_
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
    have := AddSubgroup.zsmul_mem _ h1 z
    rwa [zsmul_eq_mul, mul_one] at this

/-- **`k` times as many notes.** When the steps `T` and `M` reach the `m` notes, the steps `a ≡ T`
and `b ≡ M` reach the `k m` notes exactly when no prime factor of `k` divides both. -/
theorem fine_reaches_iff {m k T M a b : ℕ}
    (h : Nat.gcd (Nat.gcd T M) m = 1) (ha : a ≡ T [MOD m]) (hb : b ≡ M [MOD m]) :
    AddSubgroup.closure {(a : ZMod (k * m)), (b : ZMod (k * m))} = ⊤ ↔
      ∀ q, q.Prime → q ∣ k → ¬ (q ∣ a ∧ q ∣ b) := by
  rw [closure_pair_eq_top_iff]
  constructor
  · rintro h1 q hq hqk ⟨hqa, hqb⟩
    have := Nat.dvd_gcd (Nat.dvd_gcd hqa hqb) (hqk.mul_right m)
    rw [h1] at this
    exact hq.one_lt.ne' (Nat.dvd_one.mp this)
  · intro h1
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hqa := hqd.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left a b))
    have hqb := hqd.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right a b))
    rcases hq.dvd_mul.mp (hqd.trans (Nat.gcd_dvd_right _ _)) with hqk | hqm
    · exact h1 q hq hqk ⟨hqa, hqb⟩
    · have := Nat.dvd_gcd (Nat.dvd_gcd ((ha.dvd_iff hqm).mp hqa) ((hb.dvd_iff hqm).mp hqb)) hqm
      rw [h] at this
      exact hq.one_lt.ne' (Nat.dvd_one.mp this)

/-! ### Twice as many notes -/

/-- On `2 m` notes an interval has two halves, half the note clock apart. -/
theorem double_eq_iff {m : ℕ} (a T : ZMod (2 * m)) :
    2 * a = 2 * T ↔ a = T ∨ a = T + m := by
  have hm : (2 : ZMod (2 * m)) * m = 0 := by exact_mod_cast ZMod.natCast_self (2 * m)
  constructor
  · intro h
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (a - T)
    have h0 : ((2 * z : ℤ) : ZMod (2 * m)) = 0 := by
      push_cast; rw [hz]; linear_combination h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    obtain ⟨c, hc⟩ := h0
    have hzc : z = m * c := by push_cast at hc; linarith
    rcases Int.even_or_odd' c with ⟨d, rfl | rfl⟩
    · left
      rw [hzc] at hz; push_cast at hz
      linear_combination -hz + d * hm
    · right
      rw [hzc] at hz; push_cast at hz
      linear_combination -hz + d * hm
  · rintro (rfl | rfl)
    · rfl
    · linear_combination hm

/-- A half-size lattice on `2 m` notes reaches all of them unless both its steps are even. -/
theorem half_reaches_iff {m T M a b : ℕ} (h : Nat.gcd (Nat.gcd T M) m = 1)
    (ha : a ≡ T [MOD m]) (hb : b ≡ M [MOD m]) :
    AddSubgroup.closure {(a : ZMod (2 * m)), (b : ZMod (2 * m))} = ⊤ ↔ ¬ (2 ∣ a ∧ 2 ∣ b) := by
  rw [fine_reaches_iff h ha hb]
  refine ⟨fun h => h 2 Nat.prime_two dvd_rfl, fun h q hq hq2 => ?_⟩
  rwa [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2]

/-- When `m` is even the four half-size lattices reach all the notes. -/
theorem half_reaches_of_even {m T M a b : ℕ} (h2 : 2 ∣ m)
    (h : Nat.gcd (Nat.gcd T M) m = 1) (ha : a ≡ T [MOD m]) (hb : b ≡ M [MOD m]) :
    AddSubgroup.closure {(a : ZMod (2 * m)), (b : ZMod (2 * m))} = ⊤ := by
  refine (half_reaches_iff h ha hb).mpr fun ⟨h2a, h2b⟩ => ?_
  have := Nat.dvd_gcd (Nat.dvd_gcd ((ha.dvd_iff h2).mp h2a) ((hb.dvd_iff h2).mp h2b)) h2
  rw [h] at this
  exact absurd this (by decide)

/-- When `m` is odd, exactly one of the four half-size lattices has two even steps and stays on the
old notes; the three others reach all the notes. -/
theorem card_reaching_of_odd {m T M : ℕ} (h2 : ¬ 2 ∣ m) :
    ((range 2 ×ˢ range 2).filter fun p : ℕ × ℕ =>
      ¬ (2 ∣ T + p.1 * m ∧ 2 ∣ M + p.2 * m)).card = 3 := by
  have hm : m % 2 = 1 := by omega
  have e : (range 2 ×ˢ range 2 : Finset (ℕ × ℕ)) = {(0, 0), (0, 1), (1, 0), (1, 1)} := by decide
  rw [e]
  rcases Nat.mod_two_eq_zero_or_one T with hT | hT <;>
    rcases Nat.mod_two_eq_zero_or_one M with hM | hM <;>
    simp [filter_insert, filter_singleton, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hT, hM, hm]

/-- When `m` is even, the multiplication by `1 + m` fixes the old notes and moves the new ones by
half the note clock. -/
theorem mul_one_add_half {m : ℕ} (h2 : 2 ∣ m) (x : ZMod (2 * m)) :
    (1 + m) * (2 * x) = 2 * x ∧ (1 + m) * (2 * x + 1) = 2 * x + 1 + m ∧
      (1 + m : ZMod (2 * m)) * (1 + m) = 1 := by
  have hm : (2 : ZMod (2 * m)) * m = 0 := by exact_mod_cast ZMod.natCast_self (2 * m)
  obtain ⟨c, hc⟩ := h2
  have hc' : (m : ZMod (2 * m)) = 2 * c := by exact_mod_cast congrArg (Nat.cast : ℕ → _) hc
  refine ⟨by linear_combination x * hm, by linear_combination x * hm, ?_⟩
  linear_combination hm + m * hc' + c * hm

/-- When `m` is odd, only `1` is invertible and fixes the old notes. -/
theorem eq_one_of_fixes_old {m : ℕ} (h2 : ¬ 2 ∣ m) (w : (ZMod (2 * m))ˣ)
    (hw : ∀ x : ZMod (2 * m), w * (2 * x) = 2 * x) : w = 1 := by
  have h := (double_eq_iff (w : ZMod (2 * m)) 1).mp (by linear_combination hw 1)
  rcases h with h | h
  · exact Units.ext h
  · exfalso
    -- `1 + m` is even, so it cannot be invertible
    let π := ZMod.castHom (Dvd.intro m rfl : 2 ∣ 2 * m) (ZMod 2)
    have h0 : π w = 0 := by
      rw [h, show (1 : ZMod (2 * m)) + m = ((1 + m : ℕ) : ZMod (2 * m)) by push_cast; rfl,
        map_natCast, ZMod.natCast_eq_zero_iff]
      omega
    have h1 := w.isUnit.map π
    rw [h0] at h1
    exact not_isUnit_zero h1

/-! ### An odd number of notes -/

/-- On an odd number of notes every interval has exactly one half. -/
theorem exists_unique_half {m : ℕ} (h2 : ¬ 2 ∣ m) (T : ZMod m) : ∃! a : ZMod m, 2 * a = T := by
  have hu : IsUnit ((2 : ℕ) : ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr
    ((Nat.prime_two.coprime_iff_not_dvd).mpr h2)
  rw [Nat.cast_ofNat] at hu
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  exact ⟨v * T, by linear_combination T * hv, fun a ha => by linear_combination v * ha - a * hv⟩

/-- The steps `2 a` and `2 b` reach the doubles of what `a` and `b` reach. -/
theorem closure_double {n : ℕ} (a b : ZMod n) :
    (AddSubgroup.closure {2 * a, 2 * b} : AddSubgroup (ZMod n)) =
      (AddSubgroup.closure {a, b}).map (AddMonoidHom.mulLeft 2) := by
  rw [AddMonoidHom.map_closure, Set.image_pair]
  rfl

/-- On an odd number of notes the half-size Tonnetz reaches all the notes when the old one does. -/
theorem half_reaches_of_odd {m : ℕ} (h2 : ¬ 2 ∣ m) {a b : ZMod m}
    (h : AddSubgroup.closure {2 * a, 2 * b} = ⊤) : AddSubgroup.closure {a, b} = ⊤ := by
  refine (AddSubgroup.eq_top_iff' _).mpr fun x => ?_
  have hx : 2 * x ∈ AddSubgroup.closure {2 * a, 2 * b} := h ▸ trivial
  rw [closure_double] at hx
  obtain ⟨y, hy, hxy⟩ := AddSubgroup.mem_map.mp hx
  exact (exists_unique_half h2 (2 * x)).unique hxy rfl ▸ hy

/-- On 31 notes the half-size Tonnetz has the steps 5 and 4: half the major third 10 and half the
minor third 8. Its third direction is the neutral third 9, half the fifth 18. -/
theorem thirtyOne : 2 * (5 : ZMod 31) = 10 ∧ 2 * (4 : ZMod 31) = 8 ∧ 2 * (5 + 4 : ZMod 31) = 18 ∧
    AddSubgroup.closure {((5 : ℕ) : ZMod 31), ((4 : ℕ) : ZMod 31)} = ⊤ :=
  ⟨by decide, by decide, by decide, (closure_pair_eq_top_iff 5 4).mpr (by decide)⟩

/-! ### Triads at double size -/

section Double

variable {n : ℕ} (u v x : ZMod n)

/-- The large triangle pointing up has the corners `x`, `x + 2 u` and `x + 2 u + 2 v`, and is cut in
four small ones: three at its corners, and one between its three mid-edge notes. -/
theorem up_double [NeZero n] :
    up (2 * u) (2 * v) x = {x, x + 2 * u, x + 2 * u + 2 * v} ∧
      ({x, x + u, x + u + v} : Finset (ZMod n)) ∈ triangles u v ∧
      ({x + u, x + 2 * u, x + 2 * u + v} : Finset (ZMod n)) ∈ triangles u v ∧
      ({x + u + v, x + 2 * u + v, x + 2 * u + 2 * v} : Finset (ZMod n)) ∈ triangles u v ∧
      ({x + u, x + u + v, x + 2 * u + v} : Finset (ZMod n)) ∈ triangles u v := by
  have hu : ∀ y, up u v y ∈ triangles u v := fun y =>
    mem_union_left _ (mem_image_of_mem _ (mem_univ y))
  refine ⟨rfl, hu x, ?_, ?_, mem_union_right _ (mem_image.mpr ⟨x + u, mem_univ _, ?_⟩)⟩
  · convert hu (x + u) using 1; simp only [up]; congr 2 <;> ring_nf
  · convert hu (x + u + v) using 1; simp only [up]; congr 2 <;> ring_nf
  · simp only [down]; congr 2; ring_nf

/-- The same for the large triangle pointing down, with the corners `x`, `x + 2 v` and
`x + 2 u + 2 v`. -/
theorem down_double [NeZero n] :
    down (2 * u) (2 * v) x = {x, x + 2 * v, x + 2 * u + 2 * v} ∧
      ({x, x + v, x + u + v} : Finset (ZMod n)) ∈ triangles u v ∧
      ({x + v, x + 2 * v, x + u + 2 * v} : Finset (ZMod n)) ∈ triangles u v ∧
      ({x + u + v, x + u + 2 * v, x + 2 * u + 2 * v} : Finset (ZMod n)) ∈ triangles u v ∧
      ({x + v, x + u + v, x + u + 2 * v} : Finset (ZMod n)) ∈ triangles u v := by
  have hd : ∀ y, down u v y ∈ triangles u v := fun y =>
    mem_union_right _ (mem_image_of_mem _ (mem_univ y))
  refine ⟨rfl, hd x, ?_, ?_, mem_union_left _ (mem_image.mpr ⟨x + v, mem_univ _, ?_⟩)⟩
  · convert hd (x + v) using 1; simp only [down]; congr 2 <;> ring_nf
  · convert hd (x + u + v) using 1; simp only [down]; congr 2 <;> ring_nf
  · simp only [up]; congr 2 <;> ring_nf

/-- Doubling every interval turns the half-size Tonnetz into the old one, triangle by triangle: a
pattern of the one, played twice as wide, is a pattern of the other. -/
theorem image_double : (up u v x).image (2 * ·) = up (2 * u) (2 * v) (2 * x) ∧
    (down u v x).image (2 * ·) = down (2 * u) (2 * v) (2 * x) := by
  simp only [up, down, image_insert, image_singleton, mul_add, and_self]

/-- On 24 notes, the heptatonic neutral scale (seven neutral thirds in a row) played twice as wide
is the major scale a fourth above (seven fifths in a row). -/
theorem neutralScale_double : ({0, 4, 7, 10, 14, 17, 21} : Finset (ZMod 24)).image (2 * ·) =
    ({0, 4, 8, 10, 14, 18, 22} : Finset (ZMod 24)).image (10 + ·) := by
  decide +kernel

end Double

/-! ### The surface -/

/-- The six neighbours `± u`, `± v`, `± (u + v)` of a note are different. -/
def SixNeighbours {n : ℕ} (u v : ZMod n) : Prop :=
  2 * u ≠ 0 ∧ 2 * v ≠ 0 ∧ 2 * (u + v) ≠ 0 ∧ u ≠ v ∧ 2 * u + v ≠ 0 ∧ u + 2 * v ≠ 0

/-- Reading the notes modulo `m` sends the lattice of `a ≡ T` and `b ≡ M` onto the one of `T` and
`M`: if the old Tonnetz has six different neighbours, so has the new one. -/
theorem SixNeighbours.of_cast {m k : ℕ} {a b : ZMod (k * m)}
    (h : SixNeighbours (ZMod.castHom (Dvd.intro_left k rfl : m ∣ k * m) (ZMod m) a)
      (ZMod.castHom (Dvd.intro_left k rfl : m ∣ k * m) (ZMod m) b)) : SixNeighbours a b := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun e => h1 ?_, fun e => h2 ?_, fun e => h3 ?_, fun e => h4 (by rw [e]),
    fun e => h5 ?_, fun e => h6 ?_⟩ <;>
  · have := congrArg (ZMod.castHom (Dvd.intro_left k rfl : m ∣ k * m) (ZMod m)) e
    simpa only [map_mul, map_add, map_ofNat, map_zero] using this

section Surface

variable {n : ℕ} {u v : ZMod n}

/-- Two notes of a triangle pointing up that are a step apart tell the triangle, and the same
for one pointing down. -/
theorem eq_of_step (h : SixNeighbours u v) (x z : ZMod n) :
    (x ∈ up u v z ∧ x + u ∈ up u v z ↔ z = x) ∧
    (x ∈ up u v z ∧ x + v ∈ up u v z ↔ z = x - u) ∧
    (x ∈ up u v z ∧ x + (u + v) ∈ up u v z ↔ z = x) ∧
    (x ∈ down u v z ∧ x + u ∈ down u v z ↔ z = x - v) ∧
    (x ∈ down u v z ∧ x + v ∈ down u v z ↔ z = x) ∧
    (x ∈ down u v z ∧ x + (u + v) ∈ down u v z ↔ z = x) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have u0 : u ≠ 0 := fun e => h1 (by rw [e, mul_zero])
  have v0 : v ≠ 0 := fun e => h2 (by rw [e, mul_zero])
  have w0 : u + v ≠ 0 := fun e => h3 (by rw [e, mul_zero])
  simp only [up, down, mem_insert, mem_singleton]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals first
    | (rintro rfl
       refine ⟨?_, ?_⟩ <;>
         first
         | exact .inl (by ring1)
         | exact .inr (.inl (by ring1))
         | exact .inr (.inr (by ring1)))
    | (rintro ⟨e | e | e, e' | e' | e'⟩ <;>
        first
        | linear_combination -e
        | exact absurd (by linear_combination e' - e) u0
        | exact absurd (by linear_combination e' - e) v0
        | exact absurd (by linear_combination e' - e) w0
        | exact absurd (by linear_combination e' - e) h1
        | exact absurd (by linear_combination e' - e) h2
        | exact absurd (by linear_combination e' - e) h3
        | exact absurd (by linear_combination e' - e) h4
        | exact absurd (by linear_combination e - e') h4
        | exact absurd (by linear_combination e' - e) h5
        | exact absurd (by linear_combination e' - e) h6
        | exact absurd (by linear_combination e - e') u0
        | exact absurd (by linear_combination e - e') v0)

variable [NeZero n]

/-- Every edge, in each of the three directions, lies in exactly two triangles, one pointing up and
one pointing down: the surface is closed. -/
theorem two_triangles_on_edge (h : SixNeighbours u v) (x d : ZMod n)
    (hd : d = u ∨ d = v ∨ d = u + v) :
    (univ.filter fun z => x ∈ up u v z ∧ x + d ∈ up u v z).card = 1 ∧
      (univ.filter fun z => x ∈ down u v z ∧ x + d ∈ down u v z).card = 1 := by
  have key := eq_of_step h x
  rcases hd with rfl | rfl | rfl <;> constructor <;> rw [card_eq_one]
  · exact ⟨x, by ext z; simpa using (key z).1⟩
  · exact ⟨x - v, by ext z; simpa using (key z).2.2.2.1⟩
  · exact ⟨x - u, by ext z; simpa using (key z).2.1⟩
  · exact ⟨x, by ext z; simpa using (key z).2.2.2.2.1⟩
  · exact ⟨x, by ext z; simpa using (key z).2.2.1⟩
  · exact ⟨x, by ext z; simpa using (key z).2.2.2.2.2⟩

/-- There are `2 n` triangles. -/
theorem card_triangles_general (h : SixNeighbours u v) : (triangles u v).card = 2 * n := by
  have mu : ∀ x, x ∈ up u v x ∧ x + u ∈ up u v x ∧ x + (u + v) ∈ up u v x := fun x => by
    simp [up, add_assoc]
  have md : ∀ x, x ∈ down u v x ∧ x + v ∈ down u v x ∧ x + (u + v) ∈ down u v x := fun x => by
    simp [down, add_assoc]
  have iu : Function.Injective (up u v) := fun x y e =>
    ((eq_of_step h x y).1.mp ⟨e ▸ (mu x).1, e ▸ (mu x).2.1⟩).symm
  have id : Function.Injective (down u v) := fun x y e =>
    ((eq_of_step h x y).2.2.2.2.1.mp ⟨e ▸ (md x).1, e ▸ (md x).2.1⟩).symm
  have disj : Disjoint (univ.image (up u v)) (univ.image (down u v)) := by
    rw [disjoint_left]
    intro t ht ht'
    obtain ⟨x, -, rfl⟩ := mem_image.mp ht
    obtain ⟨y, -, e⟩ := mem_image.mp ht'
    -- the long side gives the same first note, the step `u` another one
    have e1 := (eq_of_step h x y).2.2.2.2.2.mp ⟨e ▸ (mu x).1, e ▸ (mu x).2.2⟩
    have e2 := (eq_of_step h x y).2.2.2.1.mp ⟨e ▸ (mu x).1, e ▸ (mu x).2.1⟩
    exact h.2.1 (by linear_combination 2 * (e2 - e1))
  rw [triangles, card_union_of_disjoint disj, card_image_of_injective _ iu,
    card_image_of_injective _ id, card_univ, ZMod.card, two_mul]

/-- There are `3 n` edges. With the `n` notes, `n - 3 n + 2 n = 0`. -/
theorem card_edges_general (h : SixNeighbours u v) : (edges u v).card = 3 * n := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  -- two edges are equal only when they have the same direction and the same first note
  have pair : ∀ {x y d d' : ZMod n}, ({x, x + d} : Finset (ZMod n)) = {y, y + d'} →
      (x = y ∧ d = d') ∨ d + d' = 0 := by
    intro x y d d' e
    have m1 : x ∈ ({y, y + d'} : Finset (ZMod n)) := e ▸ by simp
    have m2 : x + d ∈ ({y, y + d'} : Finset (ZMod n)) := e ▸ by simp
    have m3 : y ∈ ({x, x + d} : Finset (ZMod n)) := e ▸ by simp
    have m4 : y + d' ∈ ({x, x + d} : Finset (ZMod n)) := e ▸ by simp
    simp only [mem_insert, mem_singleton] at m1 m2 m3 m4
    rcases m1 with m1 | m1
    · subst m1
      rcases m2 with m2 | m2
      · rcases m4 with m4 | m4
        · exact .inr (by linear_combination m2 + m4)
        · exact .inl ⟨rfl, by linear_combination -m4⟩
      · exact .inl ⟨rfl, by linear_combination m2⟩
    · rcases m2 with m2 | m2
      · exact .inr (by linear_combination m2 - m1)
      · rcases m3 with m3 | m3
        · exact .inl ⟨m3.symm, by linear_combination m2 + m3⟩
        · exact .inr (by linear_combination -m1 - m3)
  have inj : ∀ {d : ZMod n}, 2 * d ≠ 0 →
      Function.Injective fun x : ZMod n => ({x, x + d} : Finset (ZMod n)) := fun hd x y e =>
    (pair e).elim (·.1) fun h0 => absurd (by linear_combination h0) hd
  have disj : ∀ {d d' : ZMod n}, d ≠ d' → d + d' ≠ 0 →
      Disjoint (univ.image fun x : ZMod n => ({x, x + d} : Finset (ZMod n)))
        (univ.image fun x : ZMod n => ({x, x + d'} : Finset (ZMod n))) := by
    intro d d' hd hd'
    rw [disjoint_left]
    intro t ht ht'
    obtain ⟨x, -, rfl⟩ := mem_image.mp ht
    obtain ⟨y, -, e⟩ := mem_image.mp ht'
    rcases pair e with ⟨-, e⟩ | e
    exacts [hd e.symm, hd' (by linear_combination e)]
  have e3 : (fun x : ZMod n => ({x, x + u + v} : Finset (ZMod n))) =
      fun x => {x, x + (u + v)} := by funext x; rw [add_assoc]
  rw [edges, e3, card_union_of_disjoint (disjoint_union_left.mpr ⟨disj ?_ ?_, disj ?_ ?_⟩),
    card_union_of_disjoint (disj h4 ?_), card_image_of_injective _ (inj h1),
    card_image_of_injective _ (inj h2), card_image_of_injective _ (inj h3), card_univ, ZMod.card]
  · ring
  · exact fun e => h3 (by rw [e, mul_zero])
  · exact fun e => h2 (by linear_combination -2 * e)
  · exact fun e => h5 (by linear_combination e)
  · exact fun e => h1 (by linear_combination -2 * e)
  · exact fun e => h6 (by linear_combination e)

end Surface

/-! ### Twenty-four notes

The case of `HalfTonnetz.lean`: 24 quarter tones, `m = 12`, fifth 14 and major third 8. -/

/-- **The four ways to halve the fifth and the major third on 24 notes**: the half fifth is 7 or
19 and the half major third 4 or 16 (`double_eq_iff`). -/
theorem halves (h₁ h₂ : ZMod 24) :
    (2 * h₁ = 14 ∧ 2 * h₂ = 8) ↔ ((h₁ = 7 ∨ h₁ = 19) ∧ (h₂ = 4 ∨ h₂ = 16)) := by
  have e₁ := double_eq_iff (m := 12) h₁ 7
  have e₂ := double_eq_iff (m := 12) h₂ 4
  norm_num at e₁ e₂
  exact and_congr e₁ e₂

/-- **One torus on the 24 notes.** With the whole tone 4 and the neutral second 3 as steps, the
six neighbours of a note are different, so the surface has 48 triangles and 72 edges
(`card_triangles_general`, `card_edges_general`), two triangles on each edge
(`two_triangles_on_edge`), and the neutral third 7 and the whole tone reach every note. -/
theorem torus_twentyFour : SixNeighbours (4 : ZMod 24) 3 ∧ (triangles (4 : ZMod 24) 3).card = 48 ∧
    (edges (4 : ZMod 24) 3).card = 72 ∧
    AddSubgroup.closure {((7 : ℕ) : ZMod 24), ((4 : ℕ) : ZMod 24)} = ⊤ := by
  have h : SixNeighbours (4 : ZMod 24) 3 := by unfold SixNeighbours; decide
  exact ⟨h, card_triangles_general h, card_edges_general h,
    (closure_pair_eq_top_iff 7 4).mpr (by decide)⟩

/-- The major triad `{x, x + 8, x + 14}` and the minor triad `{x, x + 6, x + 14}` on 24 notes are
the large triangles of the torus of steps 4 and 3, which `up_double` and `down_double` cut in four
small ones. -/
theorem major_minor_double (x : ZMod 24) :
    up (2 * 4) (2 * 3) x = {x, x + 8, x + 14} ∧ down (2 * 4) (2 * 3) x = {x, x + 6, x + 14} := by
  revert x; decide

end HalfTonnetz
