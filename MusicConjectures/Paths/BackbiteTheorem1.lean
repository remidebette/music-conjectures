module

public import MusicConjectures.Paths.BackbiteFewestRungs
public import MusicConjectures.Paths.BackbiteTorusMap

/-!
# Theorem 1: A closed row with no parallel gap, no box, and no staple has all rungs in one direction

On a rail-and-rung torus `Backbite.Rails d N h G D f` with `d ≥ 1`, `N ≥ 3`, and 4 distinct
neighbours at every vertex, let `C : ZMod (d * N) → Coord d N` be a directed Hamiltonian cycle with
at least one rung and no parallel gap, no box, and no staple.

Then all rungs of `C` go in the same direction (`theorem one_direction_of_no_bad`).
Step 3 uses the finite combinatorial map Euler inequality `Backbite.TorusMap.euler_ineq` with no
topology.
-/

@[expose] public section

namespace Backbite.Theorem1

open Equiv SimpleGraph Backbite.TorusMap

variable {V : Type*} {G D : SimpleGraph V} {d N : ℕ} {h : ℤ} {f : ℤ → ℤ → V}

/-- Canonical fundamental domain coordinates for the torus `Rails d N h G D f`. -/
abbrev Coord (d N : ℕ) := Fin d × Fin N

def east {d N : ℕ} (p : Coord d N) : Coord d N :=
  (p.1, ⟨(p.2.val + 1) % N, Nat.mod_lt _ (by have := p.2.isLt; omega)⟩)

def west {d N : ℕ} (p : Coord d N) : Coord d N :=
  (p.1, ⟨(p.2.val + N - 1) % N, Nat.mod_lt _ (by have := p.2.isLt; omega)⟩)

def south {d N : ℕ} (h : ℤ) (p : Coord d N) : Coord d N :=
  if hlt : p.1.val + 1 < d then (⟨p.1.val + 1, hlt⟩, p.2)
  else (⟨0, by have := p.1.isLt; omega⟩,
    ⟨(((p.2.val : ℤ) + h) % (N : ℤ)).toNat, by
      have hpos : (0 : ℤ) < N := by have := p.2.isLt; omega
      have h1 := Int.emod_nonneg ((p.2.val : ℤ) + h) (ne_of_gt hpos)
      have h2 := Int.emod_lt_of_pos ((p.2.val : ℤ) + h) hpos
      omega⟩)

def north {d N : ℕ} (h : ℤ) (p : Coord d N) : Coord d N :=
  if hpos : 0 < p.1.val then (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2)
  else (⟨d - 1, by have := p.1.isLt; omega⟩,
    ⟨(((p.2.val : ℤ) - h) % (N : ℤ)).toNat, by
      have hNpos : (0 : ℤ) < N := by have := p.2.isLt; omega
      have h1 := Int.emod_nonneg ((p.2.val : ℤ) - h) (ne_of_gt hNpos)
      have h2 := Int.emod_lt_of_pos ((p.2.val : ℤ) - h) hNpos
      omega⟩)

/-- Opposite dart across the shared edge of two squares. -/
def opp {d N : ℕ} (h : ℤ) (x : Coord d N × Fin 4) : Coord d N × Fin 4 :=
  match x.2 with
  | 0 => (south h x.1, 2)
  | 1 => (east x.1, 3)
  | 2 => (north h x.1, 0)
  | 3 => (west x.1, 1)

/-- Start vertex of dart `(S, j)` (square `S` has top-left corner `S`). -/
def src {d N : ℕ} (h : ℤ) (x : Coord d N × Fin 4) : Coord d N :=
  match x.2 with
  | 0 => south h x.1
  | 1 => east (south h x.1)
  | 2 => east x.1
  | 3 => x.1

/-- End vertex of dart `(S, j)`. -/
def dst {d N : ℕ} (h : ℤ) (x : Coord d N × Fin 4) : Coord d N :=
  src h (x.1, x.2 + 1)

/-- Incoming direction index (`0 = from E, 1 = from S, 2 = from W, 3 = from N`) of a dart
entering `dst x`. -/
def inDir {d N : ℕ} (x : Coord d N × Fin 4) : Fin 4 :=
  match x.2 with
  | 0 => 2 -- bottom edge SW → SE enters from W
  | 1 => 1 -- right edge SE → NE enters from S
  | 2 => 0 -- top edge NE → NW enters from E
  | 3 => 3 -- left edge NW → SW enters from N

/-- The canonical dart entering `v` from incoming direction `j`. -/
def inDart {d N : ℕ} (h : ℤ) (v : Coord d N) (j : Fin 4) : Coord d N × Fin 4 :=
  match j with
  | 0 => (v, 2)
  | 1 => (west v, 1)
  | 2 => (north h (west v), 0)
  | 3 => (north h v, 3)

/-- Map coordinates to vertices of `Rails d N h G D f`. -/
def pt {d N : ℕ} (f : ℤ → ℤ → V) (p : Coord d N) : V := f p.1.val p.2.val

section Coords

variable (R : Rails d N h G D f)
include R

theorem pt_east (p : Coord d N) : pt f (east p) = f p.1.val ((p.2.val : ℤ) + 1) := by
  have hN := R.three
  unfold pt east
  rw [R.eq]
  refine ⟨-(((p.2.val + 1) / N : ℕ) : ℤ), ?_⟩
  have hz : (N : ℤ) * ((p.2.val + 1) / N : ℕ) + ((p.2.val + 1) % N : ℕ) = (p.2.val : ℤ) + 1 := by
    exact_mod_cast Nat.div_add_mod (p.2.val + 1) N
  linarith

theorem pt_west (p : Coord d N) : pt f (west p) = f p.1.val ((p.2.val : ℤ) - 1) := by
  have hN := R.three
  unfold pt west
  rw [R.eq]
  have hz : (N : ℤ) * ((p.2.val + N - 1) / N : ℕ) + ((p.2.val + N - 1) % N : ℕ) =
      (p.2.val : ℤ) + N - 1 := by
    have := Nat.div_add_mod (p.2.val + N - 1) N; omega
  exact ⟨1 - ((p.2.val + N - 1) / N : ℕ), by linarith⟩

theorem pt_south (p : Coord d N) : pt f (south h p) = f ((p.1.val : ℤ) + 1) p.2.val := by
  have hd := R.pos
  have hN := R.three
  unfold pt south
  split_ifs with hlt
  · simp [Nat.cast_add]
  · have hi : p.1.val + 1 = d := by have := p.1.isLt; omega
    have hwrap : f ((p.1.val : ℤ) + 1) p.2.val = f 0 ((p.2.val : ℤ) + h) := by
      have he : ((p.1.val : ℤ) + 1) = (0 : ℤ) + (d : ℤ) := by rw [zero_add]; exact_mod_cast hi
      rw [he, R.wrap]
    rw [hwrap]; simp only [Nat.cast_zero]
    rw [R.eq]
    have hNpos : (0 : ℤ) < N := by omega
    have hnn := Int.emod_nonneg ((p.2.val : ℤ) + h) (ne_of_gt hNpos)
    rw [Int.toNat_of_nonneg hnn]
    exact ⟨-(((p.2.val : ℤ) + h) / N), by linarith [Int.mul_ediv_add_emod ((p.2.val : ℤ) + h) N]⟩

theorem pt_north (p : Coord d N) : pt f (north h p) = f ((p.1.val : ℤ) - 1) p.2.val := by
  have hd := R.pos
  have hN := R.three
  unfold pt north
  split_ifs with hpos
  · simp [show ((p.1.val - 1 : ℕ) : ℤ) = (p.1.val : ℤ) - 1 by omega]
  · have hi0 : p.1.val = 0 := by omega
    have hwrap : f ((p.1.val : ℤ) - 1) p.2.val = f ((d - 1 : ℕ) : ℤ) ((p.2.val : ℤ) - h) := by
      have h2 := R.wrap ((p.1.val : ℤ) - 1) ((p.2.val : ℤ) - h)
      rw [show (p.1.val : ℤ) - 1 + d = ((d - 1 : ℕ) : ℤ) by omega, sub_add_cancel] at h2
      exact h2.symm
    rw [hwrap, R.eq]
    have hNpos : (0 : ℤ) < N := by omega
    have hnn := Int.emod_nonneg ((p.2.val : ℤ) - h) (ne_of_gt hNpos)
    rw [Int.toNat_of_nonneg hnn]
    exact ⟨-(((p.2.val : ℤ) - h) / N), by linarith [Int.mul_ediv_add_emod ((p.2.val : ℤ) - h) N]⟩

theorem pt_bijective : Function.Bijective (pt (d := d) (N := N) f) := by
  have hd := R.pos
  have hN := R.three
  constructor
  · rintro ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ heq
    have hdvd := R.cyc heq
    have hi : i₁ = i₂ := by
      apply Fin.ext
      have h1 : i₁.val < d := i₁.isLt
      have h2 : i₂.val < d := i₂.isLt
      obtain ⟨q, hq⟩ := hdvd
      have hq0 : q = 0 := by nlinarith
      subst hq0; simp only [mul_zero] at hq; omega
    subst hi
    have hs : (N : ℤ) ∣ (s₁.val : ℤ) - s₂.val := R.eq.mp heq
    have hs_eq : s₁ = s₂ := by
      apply Fin.ext
      have h1 : s₁.val < N := s₁.isLt
      have h2 : s₂.val < N := s₂.isLt
      obtain ⟨q, hq⟩ := hs
      have hq0 : q = 0 := by nlinarith
      subst hq0; simp only [mul_zero] at hq; omega
    subst hs_eq; rfl
  · intro v
    obtain ⟨i, s, rfl⟩ := R.surj v
    have hdpos : (0 : ℤ) < d := by omega
    have hNpos : (0 : ℤ) < N := by omega
    set q : ℤ := i / d
    set r : ℤ := i % d
    have hr0 := Int.emod_nonneg i (ne_of_gt hdpos)
    have hr1 := Int.emod_lt_of_pos i hdpos
    have hf1 : f i s = f r (s + q * h) := by
      have : i = r + q * d := by linarith [Int.mul_ediv_add_emod i d]
      rw [this, R.wrap_mul]
    set s' : ℤ := (s + q * h) % N
    have hs0 := Int.emod_nonneg (s + q * h) (ne_of_gt hNpos)
    have hs1 := Int.emod_lt_of_pos (s + q * h) hNpos
    refine ⟨(⟨r.toNat, by omega⟩, ⟨s'.toNat, by omega⟩), ?_⟩
    rw [hf1]; unfold pt
    rw [Int.toNat_of_nonneg hr0, Int.toNat_of_nonneg hs0, R.eq]
    exact ⟨-((s + q * h) / N), by linarith [Int.mul_ediv_add_emod (s + q * h) N]⟩

theorem east_west (p : Coord d N) : east (west p) = p := by
  apply (pt_bijective R).1; rw [pt_east R]
  have h1 := pt_west R p; unfold pt at h1
  have h2 : (N : ℤ) ∣ ((west p).2.val : ℤ) - ((p.2.val : ℤ) - 1) := R.eq.mp h1
  obtain ⟨m, hm⟩ := h2
  change f (west p).1.val ((west p).2.val + 1) = f p.1.val p.2.val
  rw [show (west p).1 = p.1 from rfl, R.eq]; exact ⟨m, by linarith⟩

theorem west_east (p : Coord d N) : west (east p) = p := by
  apply (pt_bijective R).1; rw [pt_west R]
  have h1 := pt_east R p; unfold pt at h1
  have h2 : (N : ℤ) ∣ ((east p).2.val : ℤ) - ((p.2.val : ℤ) + 1) := R.eq.mp h1
  obtain ⟨m, hm⟩ := h2
  change f (east p).1.val ((east p).2.val - 1) = f p.1.val p.2.val
  rw [show (east p).1 = p.1 from rfl, R.eq]; exact ⟨m, by linarith⟩

theorem south_north (p : Coord d N) : south h (north h p) = p := by
  apply (pt_bijective R).1; rw [pt_south R]
  have h1 := pt_north R p; unfold pt at h1
  obtain ⟨q, hq⟩ := R.cyc h1
  have he : ((north h p).1.val : ℤ) = (p.1.val : ℤ) - 1 + q * d := by linear_combination hq
  rw [he, R.wrap_mul] at h1
  have hs := R.eq.mp h1
  change f ((north h p).1.val + 1) (north h p).2.val = f p.1.val p.2.val
  rw [show ((north h p).1.val : ℤ) + 1 = (p.1.val : ℤ) + q * d by linarith, R.wrap_mul, R.eq]
  exact hs

theorem north_south (p : Coord d N) : north h (south h p) = p := by
  apply (pt_bijective R).1; rw [pt_north R]
  have h1 := pt_south R p; unfold pt at h1
  obtain ⟨q, hq⟩ := R.cyc h1
  have he : ((south h p).1.val : ℤ) = (p.1.val : ℤ) + 1 + q * d := by linear_combination hq
  rw [he, R.wrap_mul] at h1
  have hs := R.eq.mp h1
  change f ((south h p).1.val - 1) (south h p).2.val = f p.1.val p.2.val
  rw [show ((south h p).1.val : ℤ) - 1 = (p.1.val : ℤ) + q * d by linarith, R.wrap_mul, R.eq]
  exact hs

theorem east_south (p : Coord d N) : east (south h p) = south h (east p) := by
  apply (pt_bijective R).1
  rw [pt_east R, pt_south R]
  have h1 : f ((south h p).1.val : ℤ) ((south h p).2.val + 1) = f ((p.1.val : ℤ) + 1) ((p.2.val : ℤ) + 1) := by
    have hs := pt_south R p; unfold pt at hs
    obtain ⟨q, hq⟩ := R.cyc hs
    have he : ((south h p).1.val : ℤ) = ((p.1.val : ℤ) + 1) + q * d := by linear_combination hq
    rw [he, R.wrap_mul] at hs
    obtain ⟨m, hm⟩ := R.eq.mp hs
    rw [he, R.wrap_mul, R.eq]; exact ⟨m, by linarith⟩
  have h2 : f ((east p).1.val + 1 : ℤ) ((east p).2.val : ℤ) = f ((p.1.val : ℤ) + 1) ((p.2.val : ℤ) + 1) := by
    have he1 : (east p).1 = p.1 := rfl
    rw [he1, R.eq]
    have hz : (N : ℤ) * ((p.2.val + 1) / N : ℕ) + ((p.2.val + 1) % N : ℕ) = (p.2.val : ℤ) + 1 := by
      exact_mod_cast Nat.div_add_mod (p.2.val + 1) N
    exact ⟨-(((p.2.val + 1) / N : ℕ) : ℤ), by unfold east; linarith⟩
  exact h1.trans h2.symm

theorem west_south (p : Coord d N) : west (south h p) = south h (west p) := by
  have h1 := east_south R (west p)
  rw [east_west R] at h1
  have h2 := congrArg west h1
  rw [west_east R] at h2
  exact h2.symm

theorem east_north (p : Coord d N) : east (north h p) = north h (east p) := by
  have h1 := east_south R (north h p)
  rw [south_north R] at h1
  have h2 := congrArg (north h) h1
  rw [north_south R] at h2
  exact h2.symm

theorem west_north (p : Coord d N) : west (north h p) = north h (west p) := by
  have h1 := east_north R (west p)
  rw [east_west R] at h1
  have h2 := congrArg west h1
  rw [west_east R] at h2
  exact h2.symm

theorem opp_invol (x : Coord d N × Fin 4) : opp h (opp h x) = x := by
  rcases x with ⟨p, j⟩
  fin_cases j
  · simp [opp, north_south R]
  · simp [opp, west_east R]
  · simp [opp, south_north R]
  · simp [opp, east_west R]

theorem dst_eq_src_opp (x : Coord d N × Fin 4) : dst h x = src h (opp h x) := by
  rcases x with ⟨p, j⟩
  fin_cases j <;> simp [dst, src, opp, east_south R, east_west R, south_north R]

theorem src_eq_dst_opp (x : Coord d N × Fin 4) : src h x = dst h (opp h x) := by
  have := dst_eq_src_opp R (opp h x)
  rw [opp_invol R] at this
  exact this.symm

theorem dst_inDart (v : Coord d N) (j : Fin 4) : dst h (inDart h v j) = v := by
  fin_cases j <;> simp [inDart, dst, src, south_north R, east_west R]

theorem inDart_inDir (x : Coord d N × Fin 4) : inDart h (dst h x) (inDir x) = x := by
  rcases x with ⟨p, j⟩
  fin_cases j
  · simp [inDart, inDir, dst, src, west_east R, north_south R, east_south R, west_south R]
  · simp [inDart, inDir, dst, src, west_east R]
  · simp [inDart, inDir, dst, src]
  · simp [inDart, inDir, dst, src, north_south R]

omit R in
theorem inDir_inDart (v : Coord d N) (j : Fin 4) : inDir (inDart h v j) = j := by
  fin_cases j <;> rfl

omit R in
/-- `opp (S, j + 1)` advances `inDir` by `+1`. -/
theorem inDir_opp_phi (x : Coord d N × Fin 4) : inDir (opp h (x.1, x.2 + 1)) = inDir x + 1 := by
  rcases x with ⟨p, j⟩
  fin_cases j <;> rfl

/-- A directed Hamiltonian cycle on `Coord d N` with all four neighbours distinct at every vertex. -/
structure GoodCycle (R : Rails d N h G D f) where
  hrung : ∀ p : Coord d N, G.Adj (pt f p) (pt f (south h p))
  hnr : ∀ p : Coord d N, ¬ D.Adj (pt f p) (pt f (south h p))
  hns : ∀ p : Coord d N, p ≠ south h p
  he_ne_w : ∀ p : Coord d N, east p ≠ west p
  hn_ne_s : ∀ p : Coord d N, north h p ≠ south h p
  cyc : ZMod (d * N) → Coord d N
  cyc_bij : Function.Bijective cyc
  step_adj : ∀ k : ZMod (d * N),
    cyc (k + 1) = east (cyc k) ∨ cyc (k + 1) = west (cyc k) ∨
    cyc (k + 1) = south h (cyc k) ∨ cyc (k + 1) = north h (cyc k)
  no_parallel : ∀ p : Coord d N,
    let q := east p
    (∀ k, ¬((cyc k = p ∧ cyc (k + 1) = q) ∨ (cyc k = q ∧ cyc (k + 1) = p))) →
    ¬(∀ k, cyc k = p → cyc (k + 1) = south h p ∨ cyc (k + 1) = north h p) ∨
    ¬(∀ k, cyc k = q → cyc (k + 1) = south h q ∨ cyc (k + 1) = north h q)
  no_parallel_in : ∀ p : Coord d N,
    let q := east p
    (∀ k, ¬((cyc k = p ∧ cyc (k + 1) = q) ∨ (cyc k = q ∧ cyc (k + 1) = p))) →
    ¬(∀ k, cyc k = p → cyc (k - 1) = south h p ∨ cyc (k - 1) = north h p) ∨
    ¬(∀ k, cyc k = q → cyc (k - 1) = south h q ∨ cyc (k - 1) = north h q)
  no_box : ∀ p : Coord d N,
    let e := east p; let s := south h p; let es := east (south h p)
    (∃ k, (cyc k = p ∧ cyc (k + 1) = s) ∨ (cyc k = s ∧ cyc (k + 1) = p)) →
    (∃ k, (cyc k = e ∧ cyc (k + 1) = es) ∨ (cyc k = es ∧ cyc (k + 1) = e)) →
    (∃ k, (cyc k = p ∧ cyc (k + 1) = e) ∨ (cyc k = e ∧ cyc (k + 1) = p)) ∨
    (∃ k, (cyc k = s ∧ cyc (k + 1) = es) ∨ (cyc k = es ∧ cyc (k + 1) = s))
  no_staple : ∀ p : Coord d N,
    let e := east p; let s := south h p; let es := east (south h p)
    (∃ k, (cyc k = p ∧ cyc (k + 1) = s) ∨ (cyc k = s ∧ cyc (k + 1) = p)) →
    (∃ k, (cyc k = e ∧ cyc (k + 1) = es) ∨ (cyc k = es ∧ cyc (k + 1) = e)) →
    (∃ k, (cyc k = p ∧ cyc (k + 1) = e) ∨ (cyc k = e ∧ cyc (k + 1) = p)) →
    (∃ k, (cyc k = s ∧ cyc (k + 1) = es) ∨ (cyc k = es ∧ cyc (k + 1) = s))
  no_staple' : ∀ p : Coord d N,
    let e := east p; let s := south h p; let es := east (south h p)
    (∃ k, (cyc k = p ∧ cyc (k + 1) = s) ∨ (cyc k = s ∧ cyc (k + 1) = p)) →
    (∃ k, (cyc k = e ∧ cyc (k + 1) = es) ∨ (cyc k = es ∧ cyc (k + 1) = e)) →
    (∃ k, (cyc k = s ∧ cyc (k + 1) = es) ∨ (cyc k = es ∧ cyc (k + 1) = s)) →
    (∃ k, (cyc k = p ∧ cyc (k + 1) = e) ∨ (cyc k = e ∧ cyc (k + 1) = p))

end Coords

namespace GoodCycle

variable {R : Rails d N h G D f} (C : GoodCycle R)
include R C

noncomputable def pos (p : Coord d N) : ZMod (d * N) :=
  (Equiv.ofBijective C.cyc C.cyc_bij).symm p

theorem cyc_pos (p : Coord d N) : C.cyc (C.pos p) = p :=
  (Equiv.ofBijective C.cyc C.cyc_bij).apply_symm_apply p

theorem pos_cyc (k : ZMod (d * N)) : C.pos (C.cyc k) = k :=
  (Equiv.ofBijective C.cyc C.cyc_bij).symm_apply_apply k

noncomputable def nxt (p : Coord d N) : Coord d N := C.cyc (C.pos p + 1)
noncomputable def prv (p : Coord d N) : Coord d N := C.cyc (C.pos p - 1)

theorem nxt_eq_iff (p q : Coord d N) : C.nxt p = q ↔ C.prv q = p := by
  constructor
  · intro hp; unfold nxt at hp; unfold prv; rw [← hp, C.pos_cyc]; simp [C.cyc_pos]
  · intro hq; unfold prv at hq; unfold nxt; rw [← hq, C.pos_cyc]; simp [C.cyc_pos]

def used (p q : Coord d N) : Prop := C.nxt p = q ∨ C.prv p = q

theorem used_symm (p q : Coord d N) : C.used p q ↔ C.used q p := by
  simp only [used, C.nxt_eq_iff, or_comm]

theorem used_iff_exists (p q : Coord d N) :
    C.used p q ↔ ∃ k, (C.cyc k = p ∧ C.cyc (k + 1) = q) ∨ (C.cyc k = q ∧ C.cyc (k + 1) = p) := by
  constructor
  · rintro (h | h)
    · exact ⟨C.pos p, .inl ⟨C.cyc_pos p, h⟩⟩
    · exact ⟨C.pos p - 1, .inr ⟨h, by simp [C.cyc_pos]⟩⟩
  · rintro ⟨k, ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩⟩
    · left; unfold nxt; rw [← hk1, C.pos_cyc, hk2]
    · right; unfold prv; rw [← hk2, C.pos_cyc, show k + 1 - 1 = k by ring, hk1]

theorem nxt_ne_prv (p : Coord d N) : C.nxt p ≠ C.prv p := by
  intro heq
  have h1 : C.pos p + 1 = C.pos p - 1 :=
    (Equiv.ofBijective C.cyc C.cyc_bij).injective heq
  have h0 : ((2 : ℕ) : ZMod (d * N)) = 0 := by
    have : (C.pos p + 1) - (C.pos p - 1) = (2 : ZMod (d * N)) := by ring
    exact_mod_cast (this.symm.trans (sub_eq_zero.mpr h1))
  have hle := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 (d * N)).mp h0)
  have := R.pos; have := R.three; nlinarith

theorem entry_across_gap_right {p : Coord d N} (hgap : ¬ C.used p (east p))
    (hex : C.nxt p = south h p ∨ C.nxt p = north h p) :
    C.prv (east p) = south h (east p) ∨ C.prv (east p) = north h (east p) := by
  have hnp := C.no_parallel p (fun k hk => hgap ((C.used_iff_exists p (east p)).mpr ⟨k, hk⟩))
  have hp_ex : ∀ k, C.cyc k = p → C.cyc (k + 1) = south h p ∨ C.cyc (k + 1) = north h p := by
    intro k hk; have : k = C.pos p := by rw [← hk, C.pos_cyc]
    subst this; exact hex
  rcases hnp with hnot | hnot
  · exact absurd hp_ex hnot
  · have hnot_ex : ¬ (C.nxt (east p) = south h (east p) ∨ C.nxt (east p) = north h (east p)) := by
      intro he; apply hnot; intro k hk
      have : k = C.pos (east p) := by rw [← hk, C.pos_cyc]
      subst this; exact he
    have hgap' : ¬ C.used (east p) (west (east p)) := by
      rw [west_east R, C.used_symm]; exact hgap
    have h2 := C.step_adj (C.pos (east p) - 1)
    rw [show C.pos (east p) - 1 + 1 = C.pos (east p) by ring, C.cyc_pos] at h2
    have h1 := C.step_adj (C.pos (east p))
    rw [C.cyc_pos] at h1
    rcases h2 with h2 | h2 | h2 | h2
    · have hpw : C.prv (east p) = west (east p) := by
        have := congrArg west h2; rw [west_east R, west_east R] at this; exact this.symm.trans (west_east R p).symm
      exact absurd (.inr hpw) hgap'
    · have hpe : C.prv (east p) = east (east p) := by
        have := congrArg east h2; rw [east_west R] at this; exact this.symm
      rcases h1 with h1 | h1 | h1 | h1
      · exact absurd (h1.trans hpe.symm) (C.nxt_ne_prv (east p))
      · exact absurd (.inl h1) hgap'
      · exact absurd (.inl h1) hnot_ex
      · exact absurd (.inr h1) hnot_ex
    · right; have := congrArg (north h) h2; rw [north_south R] at this; exact this.symm
    · left; have := congrArg (south h) h2; rw [south_north R] at this; exact this.symm

theorem exit_across_gap_left {p : Coord d N} (hgap : ¬ C.used (west p) p)
    (hen : C.prv p = south h p ∨ C.prv p = north h p) :
    C.nxt (west p) = south h (west p) ∨ C.nxt (west p) = north h (west p) := by
  have hnp := C.no_parallel_in (west p) (by
    rw [east_west R]; exact fun k hk => hgap ((C.used_iff_exists (west p) p).mpr ⟨k, hk⟩))
  have hp_en : ∀ k, C.cyc k = p → C.cyc (k - 1) = south h p ∨ C.cyc (k - 1) = north h p := by
    intro k hk; have : k = C.pos p := by rw [← hk, C.pos_cyc]
    subst this; exact hen
  rcases hnp with hnot | hnot
  · have hnot_en : ¬ (C.prv (west p) = south h (west p) ∨ C.prv (west p) = north h (west p)) := by
      intro he; apply hnot; intro k hk
      have : k = C.pos (west p) := by rw [← hk, C.pos_cyc]
      subst this; exact he
    have h1 := C.step_adj (C.pos (west p))
    rw [C.cyc_pos] at h1
    have h2 := C.step_adj (C.pos (west p) - 1)
    rw [show C.pos (west p) - 1 + 1 = C.pos (west p) by ring, C.cyc_pos] at h2
    rcases h1 with h1 | h1 | h1 | h1
    · rw [east_west R] at h1; exact absurd (.inl h1) hgap
    · rcases h2 with h2 | h2 | h2 | h2
      · have hpw : C.prv (west p) = west (west p) := by
          have := congrArg west h2; rw [west_east R] at this; exact this.symm
        exact absurd (h1.trans hpw.symm) (C.nxt_ne_prv (west p))
      · have hpe : C.prv (west p) = east (west p) := by
          have := congrArg east h2; rw [east_west R, east_west R] at this; exact this.symm.trans (east_west R p).symm
        rw [east_west R] at hpe; exact absurd (.inr hpe) hgap
      · exact absurd (.inr (by have := congrArg (north h) h2; rw [north_south R] at this; exact this.symm)) hnot_en
      · exact absurd (.inl (by have := congrArg (south h) h2; rw [south_north R] at this; exact this.symm)) hnot_en
    · exact .inl h1
    · exact .inr h1
  · rw [east_west R] at hnot; exact absurd hp_en hnot

/-- **Step 1 of Theorem 1**: across a gap `(p, east p)` where `p` is left downwards, `east p` is
entered from above (downwards). -/
theorem gap_dir_agree_down {p : Coord d N} (hgap : ¬ C.used p (east p))
    (hdown : C.nxt p = south h p) : C.prv (east p) = north h (east p) := by
  rcases C.entry_across_gap_right hgap (.inl hdown) with hbad | hok
  · exfalso
    have hu1 := (C.used_iff_exists p (south h p)).mp (.inl hdown)
    have hu2 := (C.used_iff_exists (east p) (east (south h p))).mp (.inr (by rwa [east_south R]))
    have hno_top : ¬ ∃ k, (C.cyc k = p ∧ C.cyc (k + 1) = east p) ∨
        (C.cyc k = east p ∧ C.cyc (k + 1) = p) := fun hx => hgap ((C.used_iff_exists p (east p)).mpr hx)
    rcases C.no_box p hu1 hu2 with ht | hb
    · exact hno_top ht
    · exact hno_top (C.no_staple' p hu1 hu2 hb)
  · exact hok

/-- **Step 1 of Theorem 1 (upside down)**: across a gap `(p, east p)` where `p` is left upwards,
`east p` is entered from below (upwards). -/
theorem gap_dir_agree_up {p : Coord d N} (hgap : ¬ C.used p (east p))
    (hup : C.nxt p = north h p) : C.prv (east p) = south h (east p) := by
  rcases C.entry_across_gap_right hgap (.inr hup) with hok | hbad
  · exact hok
  · exfalso
    set q := north h p
    have hsq : south h q = p := south_north R p
    have heq : east (south h q) = east p := congrArg east hsq
    have hu1 := (C.used_iff_exists q (south h q)).mp
      (by rw [hsq]; exact .inr (by rwa [C.nxt_eq_iff] at hup))
    have hu2 := (C.used_iff_exists (east q) (east (south h q))).mp
      (by
        rw [heq]; left
        have h1 : east q = north h (east p) := east_north R p
        rw [h1]; exact (C.nxt_eq_iff _ _).mpr hbad)
    have hno_bot : ¬ ∃ k, (C.cyc k = south h q ∧ C.cyc (k + 1) = east (south h q)) ∨
        (C.cyc k = east (south h q) ∧ C.cyc (k + 1) = south h q) := fun hx => by
      have hu : C.used (south h q) (east (south h q)) := (C.used_iff_exists _ _).mpr hx
      exact hgap (by simpa only [hsq, heq] using hu)
    rcases C.no_box q hu1 hu2 with ht | hb
    · exact hno_bot (C.no_staple q hu1 hu2 ht)
    · exact hno_bot hb

/-- Dart on the left side of `C k → C (k + 1)`. -/
def dC (k : ZMod (d * N)) : Coord d N × Fin 4 :=
  let p := C.cyc k
  let q := C.cyc (k + 1)
  if q = east p then (north h p, 0)
  else if q = west p then (west p, 2)
  else if q = south h p then (p, 3)
  else (west (north h p), 1)

theorem src_dC (k : ZMod (d * N)) : src h (C.dC k) = C.cyc k := by
  unfold dC; dsimp only; split_ifs with h1 h2 h3
  · simp [src, south_north R]
  · simp [src, east_west R]
  · simp [src]
  · simp only [src]; rw [east_south R, east_west R, south_north R]

theorem dst_dC (k : ZMod (d * N)) : dst h (C.dC k) = C.cyc (k + 1) := by
  unfold dC; dsimp only; split_ifs with h1 h2 h3
  · simp [dst, src, south_north R, h1]
  · simp [dst, src, h2]
  · simp [dst, src, h3]
  · have h4 : C.cyc (k + 1) = north h (C.cyc k) := by
      rcases C.step_adj k with h' | h' | h' | h'
      · exact absurd h' h1
      · exact absurd h' h2
      · exact absurd h' h3
      · exact h'
    simp only [dst, src, show (1 : Fin 4) + 1 = 2 from rfl]; rw [east_west R, h4]

/-- All four neighbours of any vertex `p` are pairwise distinct. -/
theorem four_distinct (p : Coord d N) :
    east p ≠ west p ∧ east p ≠ south h p ∧ east p ≠ north h p ∧
    west p ≠ south h p ∧ west p ≠ north h p ∧ north h p ≠ south h p := by
  refine ⟨C.he_ne_w p, ?_, ?_, ?_, ?_, C.hn_ne_s p⟩
  · intro heq; apply C.hnr p; rw [← heq, pt_east R]; exact R.rail.mpr (.inl rfl)
  · intro heq; apply C.hnr (north h p); rw [south_north R, ← heq, pt_east R]
    exact R.rail.mpr (.inr (by unfold pt; ring))
  · intro heq; apply C.hnr p; rw [← heq, pt_west R]; exact R.rail.mpr (.inr rfl)
  · intro heq; apply C.hnr (north h p); rw [south_north R, ← heq, pt_west R]
    exact R.rail.mpr (.inl (by unfold pt; ring))

omit C in
theorem p_ne_rail (p : Coord d N) : p ≠ east p ∧ p ≠ west p := by
  have hN := R.three
  refine ⟨fun heq => ?_, fun heq => ?_⟩
  · have hdiv : (N : ℤ) ∣ (p.2.val : ℤ) - ((p.2.val : ℤ) + 1) :=
      R.eq.mp (by rw [← pt_east R, ← heq]; rfl)
    obtain ⟨m, hm⟩ := hdiv
    have h1 : (N : ℤ) * m = -1 := by linarith
    have hle : (N : ℤ) ∣ 1 := ⟨-m, by linarith⟩
    have := Int.le_of_dvd (by omega) hle; omega
  · have hdiv : (N : ℤ) ∣ (p.2.val : ℤ) - ((p.2.val : ℤ) - 1) :=
      R.eq.mp (by rw [← pt_west R, ← heq]; rfl)
    obtain ⟨m, hm⟩ := hdiv
    have hle : (N : ℤ) ∣ 1 := ⟨m, by linarith⟩
    have := Int.le_of_dvd (by omega) hle; omega

theorem dC_eq_iff (x : Coord d N × Fin 4) :
    (∃ k, x = C.dC k) ↔ C.nxt (src h x) = dst h x := by
  constructor
  · rintro ⟨k, rfl⟩
    rw [C.src_dC k, C.dst_dC k]; unfold nxt; rw [C.pos_cyc]
  · intro hn
    refine ⟨C.pos (src h x), ?_⟩
    have h1 : C.cyc (C.pos (src h x)) = src h x := C.cyc_pos _
    have h2 : C.cyc (C.pos (src h x) + 1) = dst h x := hn
    rcases x with ⟨p, j⟩
    fin_cases j
    · unfold dC; dsimp only [src, dst] at h1 h2 ⊢
      change _ = if C.cyc (C.pos (south h p) + 1) = east (C.cyc (C.pos (south h p))) then _ else _
      rw [h1, h2]; change _ = if east (south h p) = east (south h p) then _ else _
      rw [ite_eq_left rfl, north_south R]; rfl
    · unfold dC; dsimp only [src, dst] at h1 h2 ⊢
      have he_eq : east p = north h (east (south h p)) := by
        rw [east_south R, north_south R]
      have fd := C.four_distinct (east (south h p))
      have he' : east p ≠ east (east (south h p)) := he_eq ▸ fd.2.2.1.symm
      have hw' : east p ≠ west (east (south h p)) := he_eq ▸ fd.2.2.2.2.1.symm
      have hs' : east p ≠ south h (east (south h p)) := he_eq ▸ fd.2.2.2.2.2
      change _ = if C.cyc (C.pos (east (south h p)) + 1) = east (C.cyc (C.pos (east (south h p)))) then _ else _
      rw [h1, h2]; change _ = if east p = east (east (south h p)) then _ else
        if east p = west (east (south h p)) then _ else if east p = south h (east (south h p)) then _ else _
      rw [ite_eq_right he', ite_eq_right hw', ite_eq_right hs', ← he_eq, west_east R]; rfl
    · unfold dC; dsimp only [src, dst] at h1 h2 ⊢
      have hwe : p = west (east p) := (west_east R p).symm
      have hne1 : p ≠ east (east p) := by
        intro heq; exact (C.four_distinct (east p)).1 (heq.symm.trans hwe)
      change _ = if C.cyc (C.pos (east p) + 1) = east (C.cyc (C.pos (east p))) then _ else _
      rw [h1, h2]; change _ = if p = east (east p) then _ else if p = west (east p) then _ else _
      rw [ite_eq_right hne1, ite_eq_left hwe, west_east R]; rfl
    · unfold dC; dsimp only [src, dst] at h1 h2 ⊢
      have fd := C.four_distinct p
      change _ = if C.cyc (C.pos p + 1) = east (C.cyc (C.pos p)) then _ else _
      rw [h1, h2]; change _ = if south h p = east p then _ else if south h p = west p then _ else if south h p = south h p then _ else _
      rw [ite_eq_right fd.2.1.symm, ite_eq_right fd.2.2.2.1.symm, ite_eq_left rfl]; rfl

theorem opp_dC_eq_iff (x : Coord d N × Fin 4) :
    (∃ k, x = opp h (C.dC k)) ↔ C.prv (src h x) = dst h x := by
  have heq : (∃ k, opp h x = C.dC k) ↔ (∃ k, x = opp h (C.dC k)) := by
    constructor <;> rintro ⟨k, hk⟩
    · exact ⟨k, by rw [← hk, opp_invol R]⟩
    · exact ⟨k, by rw [hk, opp_invol R]⟩
  rw [← heq, C.dC_eq_iff, src_eq_dst_opp R x, dst_eq_src_opp R x, C.nxt_eq_iff]

theorem dC_not_opp_dC (k₁ k₂ : ZMod (d * N)) : C.dC k₁ ≠ opp h (C.dC k₂) := by
  intro heq
  have hs : C.cyc k₁ = C.cyc (k₂ + 1) := by
    have := congrArg (src h) heq; rwa [C.src_dC, ← dst_eq_src_opp R, C.dst_dC] at this
  have hd : C.cyc (k₁ + 1) = C.cyc k₂ := by
    have := congrArg (dst h) heq; rwa [C.dst_dC, ← src_eq_dst_opp R, C.src_dC] at this
  have h1 : k₁ = k₂ + 1 := (Equiv.ofBijective C.cyc C.cyc_bij).injective hs
  have h2 : k₁ + 1 = k₂ := (Equiv.ofBijective C.cyc C.cyc_bij).injective hd
  have h0 : ((2 : ℕ) : ZMod (d * N)) = 0 := by
    have : (k₂ + 1) + 1 - k₂ = (2 : ZMod (d * N)) := by ring
    exact_mod_cast (this.symm.trans (by rw [← h1, h2, sub_self]))
  have hle := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 (d * N)).mp h0)
  have := R.pos; have := R.three; nlinarith

theorem dC_inj {k₁ k₂ : ZMod (d * N)} (heq : C.dC k₁ = C.dC k₂) : k₁ = k₂ :=
  (Equiv.ofBijective C.cyc C.cyc_bij).injective (by
    have := congrArg (src h) heq; rwa [C.src_dC, C.src_dC] at this)

/-- Cyclic arc helper on `ZMod m`: `true` iff `k` lies in `[a, b)`. -/
private def inArc {m : ℕ} [NeZero m] (a b k : ZMod m) : Bool :=
  decide ((k - a).val < (b - a).val)

omit R C in
private theorem inArc_self {m : ℕ} [NeZero m] {a b : ZMod m} (hab : a ≠ b) : inArc a b a = true := by
  unfold inArc; simp only [sub_self, ZMod.val_zero, decide_eq_true_eq]
  exact Nat.pos_of_ne_zero (fun h0 => hab ((ZMod.val_eq_zero (b - a)).mp h0 |> sub_eq_zero.mp |>.symm))

omit R C in
private theorem inArc_end {m : ℕ} [NeZero m] (a b : ZMod m) : inArc a b b = false := by
  simp [inArc]

omit R C in
private theorem inArc_pred_end {m : ℕ} [NeZero m] {a b : ZMod m} (hab : a ≠ b) :
    inArc a b (b - 1) = true := by
  unfold inArc; simp only [decide_eq_true_eq]
  have hb_pos : 0 < (b - a).val :=
    Nat.pos_of_ne_zero (fun h0 => hab ((ZMod.val_eq_zero (b - a)).mp h0 |> sub_eq_zero.mp |>.symm))
  have h1 : (b - 1 - a).val = (b - a).val - 1 := by
    rw [show b - 1 - a = (b - a) - 1 by ring]
    have hm : 1 < m := by have := (b - a).val_lt; omega
    have hval1 : (1 : ZMod m).val = 1 := ZMod.val_one'' (by omega)
    rw [ZMod.val_sub (by rw [hval1]; omega), hval1]
  omega

omit R C in
private theorem inArc_pred_start {m : ℕ} [NeZero m] {a b : ZMod m} :
    inArc a b (a - 1) = false := by
  unfold inArc; simp only [decide_eq_false_iff_not, not_lt]
  have hlt := (b - a).val_lt
  rw [show a - 1 - a = -1 by ring]
  have hval : (-1 : ZMod m).val = m - 1 := by
    have hpos : 0 < m := NeZero.pos m
    by_cases hm1 : m = 1
    · subst hm1; decide
    · have : m = (m - 1) + 1 := by omega
      have h := ZMod.val_neg_one (n := m - 1)
      have : NeZero (m - 1) := ⟨by omega⟩
      cases m with
      | zero => omega
      | succ k => exact ZMod.val_neg_one k
  omega

omit R C in
private theorem inArc_step_sub {m : ℕ} [NeZero m] {a b k : ZMod m} (ha : k ≠ a) (hb : k ≠ b) :
    inArc a b (k - 1) = inArc a b k := by
  unfold inArc
  have hka : 0 < (k - a).val :=
    Nat.pos_of_ne_zero (fun h0 => ha (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)))
  have hlt := (k - a).val_lt
  have hval1 : (1 : ZMod m).val = 1 := ZMod.val_one'' (by omega)
  have hsub : (k - 1 - a).val = (k - a).val - 1 := by
    rw [show k - 1 - a = (k - a) - 1 by ring, ZMod.val_sub (by rw [hval1]; omega), hval1]
  have hne : (k - a).val ≠ (b - a).val := fun heq => hb (by
    have := ZMod.val_injective m heq; exact sub_left_injective this)
  simp only [decide_eq_decide]; omega

omit R C in
private theorem inArc_step_add {m : ℕ} [NeZero m] {a b k : ZMod m} (ha : k + 1 ≠ a) (hb : k + 1 ≠ b) :
    inArc a b (k + 1) = inArc a b k := by
  have := inArc_step_sub (a := a) (b := b) (k := k + 1) ha hb
  simpa using this.symm

omit R C in
private theorem inArc_of_add_nat {m : ℕ} [NeZero m] {a b : ZMod m} {t : ℕ}
    (ht : t < (b - a).val) : inArc a b (a + t) = true := by
  unfold inArc; simp only [decide_eq_true_eq, add_sub_cancel_left]
  rw [ZMod.val_natCast_of_lt (lt_trans ht (b - a).val_lt)]
  exact ht

/-- Dart type for the annulus obtained by cutting the torus along `C` and two gaps. -/
private abbrev CutDart (d N : ℕ) := (Coord d N × Fin 4) ⊕ (ZMod (d * N) × Bool) ⊕ (Fin 2 × Bool)

omit C in
private noncomputable def cutAlphaFun (C : GoodCycle R) (g₁L g₁R g₂L g₂R : Coord d N × Fin 4) :
    CutDart d N → CutDart d N
  | .inl z =>
    if C.nxt (src h z) = dst h z then .inr (.inl (C.pos (src h z), false))
    else if C.prv (src h z) = dst h z then .inr (.inl (C.pos (dst h z), true))
    else if z = g₁L then .inr (.inr (0, false))
    else if z = g₁R then .inr (.inr (0, true))
    else if z = g₂L then .inr (.inr (1, false))
    else if z = g₂R then .inr (.inr (1, true))
    else .inl (opp h z)
  | .inr (.inl (k, false)) => .inl (C.dC k)
  | .inr (.inl (k, true)) => .inl (opp h (C.dC k))
  | .inr (.inr (0, false)) => .inl g₁L
  | .inr (.inr (0, true)) => .inl g₁R
  | .inr (.inr (1, false)) => .inl g₂L
  | .inr (.inr (1, true)) => .inl g₂R

omit C in
private theorem cutAlphaFun_invol (C : GoodCycle R) (g₁L g₁R g₂L g₂R : Coord d N × Fin 4)
    (hg₁_ne_g₂ : g₁L ≠ g₂L)
    (hg₁R_eq : opp h g₁L = g₁R) (hg₂R_eq : opp h g₂L = g₂R)
    (hg₁L_snd : g₁L.2 = 0) (hg₁R_snd : g₁R.2 = 2)
    (hg₂L_snd : g₂L.2 = 0) (hg₂R_snd : g₂R.2 = 2)
    (hg_not_dC : ∀ (z : Coord d N × Fin 4), z = g₁L ∨ z = g₁R ∨ z = g₂L ∨ z = g₂R →
      ¬ C.used (src h z) (dst h z)) :
    Function.Involutive (cutAlphaFun C g₁L g₁R g₂L g₂R) := by
  intro y
  rcases y with z | (⟨k, b⟩ | ⟨j, b⟩)
  · dsimp only [cutAlphaFun]
    split_ifs with h1 h2 h3 h4 h5 h6
    · have hz : z = C.dC (C.pos (src h z)) := by
        obtain ⟨k, hk⟩ := (C.dC_eq_iff z).mpr h1
        rw [hk, C.src_dC, C.pos_cyc]
      exact congrArg Sum.inl hz.symm
    · have hz : z = opp h (C.dC (C.pos (dst h z))) := by
        obtain ⟨k, hk⟩ := (C.opp_dC_eq_iff z).mpr h2
        rw [hk, ← src_eq_dst_opp R, C.src_dC, C.pos_cyc]
      exact congrArg Sum.inl hz.symm
    · exact congrArg Sum.inl h3.symm
    · exact congrArg Sum.inl h4.symm
    · exact congrArg Sum.inl h5.symm
    · exact congrArg Sum.inl h6.symm
    · have ho1 : ¬ (C.nxt (src h (opp h z)) = dst h (opp h z)) := by
        rw [← dst_eq_src_opp R, ← src_eq_dst_opp R, C.nxt_eq_iff]; exact h2
      have ho2 : ¬ (C.prv (src h (opp h z)) = dst h (opp h z)) := by
        rw [← dst_eq_src_opp R, ← src_eq_dst_opp R, ← C.nxt_eq_iff]; exact h1
      have ho3 : opp h z ≠ g₁L := fun he => h4 (by rw [← hg₁R_eq, ← he, opp_invol R])
      have ho4 : opp h z ≠ g₁R := fun he => h3 (by rw [← hg₁R_eq] at he; have := congrArg (opp h) he; rwa [opp_invol R, opp_invol R] at this)
      have ho5 : opp h z ≠ g₂L := fun he => h6 (by rw [← hg₂R_eq, ← he, opp_invol R])
      have ho6 : opp h z ≠ g₂R := fun he => h5 (by rw [← hg₂R_eq] at he; have := congrArg (opp h) he; rwa [opp_invol R, opp_invol R] at this)
      simp only [ho1, ho2, ho3, ho4, ho5, ho6, ↓reduceIte, opp_invol R]
  · cases b
    · have h1 : C.nxt (src h (C.dC k)) = dst h (C.dC k) := (C.dC_eq_iff _).mp ⟨k, rfl⟩
      change cutAlphaFun C g₁L g₁R g₂L g₂R (.inl (C.dC k)) = _; dsimp only [cutAlphaFun]
      rw [ite_eq_left h1, C.src_dC, C.pos_cyc]
    · have h1 : ¬ C.nxt (src h (opp h (C.dC k))) = dst h (opp h (C.dC k)) := by
        intro hbad; obtain ⟨k', hk'⟩ := (C.dC_eq_iff (opp h (C.dC k))).mpr hbad
        exact C.dC_not_opp_dC k' k hk'.symm
      have h2 : C.prv (src h (opp h (C.dC k))) = dst h (opp h (C.dC k)) :=
        (C.opp_dC_eq_iff _).mp ⟨k, rfl⟩
      change cutAlphaFun C g₁L g₁R g₂L g₂R (.inl (opp h (C.dC k))) = _; dsimp only [cutAlphaFun]
      rw [ite_eq_right h1, ite_eq_left h2, ← src_eq_dst_opp R, C.src_dC, C.pos_cyc]
  · fin_cases j <;> cases b
    · have hnu := hg_not_dC g₁L (.inl rfl)
      have h1 : ¬ C.nxt (src h g₁L) = dst h g₁L := fun h' => hnu (.inl h')
      have h2 : ¬ C.prv (src h g₁L) = dst h g₁L := fun h' => hnu (.inr h')
      change cutAlphaFun C g₁L g₁R g₂L g₂R (.inl g₁L) = _; dsimp only [cutAlphaFun]
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl]; rfl
    · have hnu := hg_not_dC g₁R (.inr (.inl rfl))
      have h1 : ¬ C.nxt (src h g₁R) = dst h g₁R := fun h' => hnu (.inl h')
      have h2 : ¬ C.prv (src h g₁R) = dst h g₁R := fun h' => hnu (.inr h')
      have hne : g₁R ≠ g₁L := fun he => by
        have := congrArg Prod.snd he; rw [hg₁R_snd, hg₁L_snd] at this; exact (by decide : (2 : Fin 4) ≠ 0) this
      change cutAlphaFun C g₁L g₁R g₂L g₂R (.inl g₁R) = _; dsimp only [cutAlphaFun]
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hne, ite_eq_left rfl]; rfl
    · have hnu := hg_not_dC g₂L (.inr (.inr (.inl rfl)))
      have h1 : ¬ C.nxt (src h g₂L) = dst h g₂L := fun h' => hnu (.inl h')
      have h2 : ¬ C.prv (src h g₂L) = dst h g₂L := fun h' => hnu (.inr h')
      have hne1 : g₂L ≠ g₁L := hg₁_ne_g₂.symm
      have hne2 : g₂L ≠ g₁R := fun he => by
        have := congrArg Prod.snd he; rw [hg₂L_snd, hg₁R_snd] at this; exact (by decide : (0 : Fin 4) ≠ 2) this
      change cutAlphaFun C g₁L g₁R g₂L g₂R (.inl g₂L) = _; dsimp only [cutAlphaFun]
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hne1, ite_eq_right hne2, ite_eq_left rfl]; rfl
    · have hnu := hg_not_dC g₂R (.inr (.inr (.inr rfl)))
      have h1 : ¬ C.nxt (src h g₂R) = dst h g₂R := fun h' => hnu (.inl h')
      have h2 : ¬ C.prv (src h g₂R) = dst h g₂R := fun h' => hnu (.inr h')
      have hne1 : g₂R ≠ g₁L := fun he => by
        have := congrArg Prod.snd he; rw [hg₂R_snd, hg₁L_snd] at this; exact (by decide : (2 : Fin 4) ≠ 0) this
      have hne2 : g₂R ≠ g₁R := fun he => hg₁_ne_g₂ (by
        rw [← hg₁R_eq, ← hg₂R_eq] at he
        have := congrArg (opp h) he; rw [opp_invol R, opp_invol R] at this; exact this.symm)
      have hne3 : g₂R ≠ g₂L := fun he => by
        have := congrArg Prod.snd he; rw [hg₂R_snd, hg₂L_snd] at this; exact (by decide : (2 : Fin 4) ≠ 0) this
      change cutAlphaFun C g₁L g₁R g₂L g₂R (.inl g₂R) = _; dsimp only [cutAlphaFun]
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hne1, ite_eq_right hne2, ite_eq_right hne3, ite_eq_left rfl]; rfl

omit R C in
private theorem cyc_fpf_invol {α : Type*} [Fintype α] [DecidableEq α]
    (a : Perm α) (ha_invol : Function.Involutive a) (ha_fix : ∀ y : α, a y ≠ y) :
    2 * TorusMap.cyc a = Fintype.card α := by
  classical
  have ha_inv : a⁻¹ = a := by
    ext w; exact (Equiv.symm_apply_eq a).mpr (ha_invol w).symm
  have hinv : ∀ y z : α, a.SameCycle y z ↔ z = y ∨ z = a y := by
    intro y z; constructor
    · rintro ⟨m, hm⟩
      have hpow2 : ∀ t : ℕ, (a ^ (2 * t)) y = y := by
        intro t; induction t with
        | zero => simp
        | succ t ih =>
          rw [show 2 * (t + 1) = 2 * t + 2 by ring, pow_add, Perm.mul_apply,
            show (a ^ 2) y = y by rw [pow_two, Perm.mul_apply]; exact ha_invol y, ih]
      have hev : ∀ n : ℕ, (a ^ n) y = y ∨ (a ^ n) y = a y := fun n => by
        rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · left; rw [show t + t = 2 * t by ring]; exact hpow2 t
        · right; rw [pow_succ', Perm.mul_apply, hpow2 t]
      match m with
      | Int.ofNat n => simpa [zpow_natCast] using (hm ▸ hev n)
      | Int.negSucc n =>
        rw [zpow_negSucc, ← inv_pow, ha_inv] at hm
        simpa using (hm ▸ hev (n + 1))
    · rintro (rfl | rfl)
      · exact Perm.SameCycle.refl a z
      · exact ⟨1, by simp⟩
  have hfib : ∀ q : Quotient (sameCycleSetoid a),
      Fintype.card { y : α // Quotient.mk (sameCycleSetoid a) y = q } = 2 := by
    intro q; induction q using Quotient.inductionOn with
    | _ y =>
      have hbij : Function.Bijective (fun b : Bool =>
          (⟨if b then a y else y, Quotient.sound (((hinv y _).mpr (by cases b <;> simp)).symm)⟩ :
            { z : α // Quotient.mk (sameCycleSetoid a) z = Quotient.mk (sameCycleSetoid a) y })) := by
        constructor
        · intro b₁ b₂ heq; cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at heq
          · rfl
          · exact absurd (congrArg Subtype.val heq).symm (ha_fix y)
          · exact absurd (congrArg Subtype.val heq) (ha_fix y)
          · rfl
        · rintro ⟨z, hz⟩
          rcases (hinv y z).mp (Quotient.exact hz).symm with rfl | rfl
          · exact ⟨false, rfl⟩
          · exact ⟨true, rfl⟩
      simpa [Fintype.card_bool] using (Fintype.card_of_bijective hbij).symm
  have hsum := Finset.card_eq_sum_card_fiberwise (f := Quotient.mk (sameCycleSetoid a))
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  simp only [Finset.card_univ] at hsum
  have hsum2 : ∑ q : Quotient (sameCycleSetoid a),
      (Finset.filter (fun y => Quotient.mk (sameCycleSetoid a) y = q) Finset.univ).card =
      2 * TorusMap.cyc a := by
    have : ∀ q : Quotient (sameCycleSetoid a),
        (Finset.filter (fun y => Quotient.mk (sameCycleSetoid a) y = q) Finset.univ).card = 2 := fun q => by
      rw [← Fintype.card_subtype]; exact hfib q
    simp [this, TorusMap.cyc, mul_comm]
  rw [hsum, hsum2]

omit R C in
private def cutPhiFun [NeZero (d * N)] (k_e k_x k_q k_n : ZMod (d * N)) :
    CutDart d N → CutDart d N
  | .inl (p, j) => .inl (p, j + 1)
  | .inr (.inl (k, false)) =>
    if k = k_e then .inr (.inr (0, false))
    else if k = k_x then .inr (.inr (1, true))
    else .inr (.inl (k - 1, false))
  | .inr (.inl (k, true)) =>
    if k + 1 = k_q then .inr (.inr (0, true))
    else if k + 1 = k_n then .inr (.inr (1, false))
    else .inr (.inl (k + 1, true))
  | .inr (.inr (0, false)) => .inr (.inl (k_q, true))
  | .inr (.inr (0, true)) => .inr (.inl (k_e - 1, false))
  | .inr (.inr (1, false)) => .inr (.inl (k_x - 1, false))
  | .inr (.inr (1, true)) => .inr (.inl (k_n, true))

omit R C in
private def cutPhiInv [NeZero (d * N)] (k_e k_x k_q k_n : ZMod (d * N)) :
    CutDart d N → CutDart d N
  | .inl (p, j) => .inl (p, j - 1)
  | .inr (.inl (k, false)) =>
    if k + 1 = k_e then .inr (.inr (0, true))
    else if k + 1 = k_x then .inr (.inr (1, false))
    else .inr (.inl (k + 1, false))
  | .inr (.inl (k, true)) =>
    if k = k_q then .inr (.inr (0, false))
    else if k = k_n then .inr (.inr (1, true))
    else .inr (.inl (k - 1, true))
  | .inr (.inr (0, false)) => .inr (.inl (k_e, false))
  | .inr (.inr (0, true)) => .inr (.inl (k_q - 1, true))
  | .inr (.inr (1, false)) => .inr (.inl (k_n - 1, true))
  | .inr (.inr (1, true)) => .inr (.inl (k_x, false))

omit R C in
private def cutPhi [NeZero (d * N)] (k_e k_x k_q k_n : ZMod (d * N))
    (hrun_ne : k_e ≠ k_x) (hkq_ne_kn : k_q ≠ k_n) : Perm (CutDart d N) where
  toFun := cutPhiFun k_e k_x k_q k_n
  invFun := cutPhiInv k_e k_x k_q k_n
  left_inv := by
    rintro (⟨p, j⟩ | ⟨k, b⟩ | ⟨j, b⟩)
    · simp [cutPhiFun, cutPhiInv]
    · cases b
      · dsimp only [cutPhiFun]; split_ifs with h1 h2
        · simp [cutPhiInv, h1]
        · simp [cutPhiInv, h2]
        · simp [cutPhiInv, h1, h2]
      · dsimp only [cutPhiFun]; split_ifs with h1 h2
        · simp [cutPhiInv, show k = k_q - 1 by rw [← h1]; ring]
        · simp [cutPhiInv, show k = k_n - 1 by rw [← h2]; ring]
        · simp [cutPhiInv, h1, h2]
    · fin_cases j <;> cases b <;> dsimp only [cutPhiFun]
      · simp [cutPhiInv]
      · have : k_e - 1 + 1 = k_e := by ring
        simp [cutPhiInv, this]
      · have : k_x - 1 + 1 = k_x := by ring
        simp [cutPhiInv, this, hrun_ne.symm]
      · simp [cutPhiInv, hkq_ne_kn.symm]
  right_inv := by
    rintro (⟨p, j⟩ | ⟨k, b⟩ | ⟨j, b⟩)
    · simp [cutPhiFun, cutPhiInv]
    · cases b
      · dsimp only [cutPhiInv]; split_ifs with h1 h2
        · simp [cutPhiFun, show k = k_e - 1 by rw [← h1]; ring]
        · simp [cutPhiFun, show k = k_x - 1 by rw [← h2]; ring]
        · simp [cutPhiFun, h1, h2]
      · dsimp only [cutPhiInv]; split_ifs with h1 h2
        · simp [cutPhiFun, h1]
        · simp [cutPhiFun, h2]
        · simp [cutPhiFun, h1, h2]
    · fin_cases j <;> cases b <;> dsimp only [cutPhiInv]
      · simp [cutPhiFun]
      · have : k_q - 1 + 1 = k_q := by ring
        simp [cutPhiFun, this]
      · have : k_n - 1 + 1 = k_n := by ring
        simp [cutPhiFun, this, hkq_ne_kn.symm]
      · simp [cutPhiFun, hrun_ne.symm]

omit R C in
private def cutFace [NeZero (d * N)] (k_e k_x k_q k_n : ZMod (d * N)) :
    CutDart d N → Coord d N ⊕ Bool
  | .inl (p, _) => .inl p
  | .inr (.inl (k, false)) => .inr (inArc k_e k_x k)
  | .inr (.inl (k, true)) => .inr (inArc k_q k_n k)
  | .inr (.inr (0, false)) => .inr true
  | .inr (.inr (0, true)) => .inr false
  | .inr (.inr (1, false)) => .inr true
  | .inr (.inr (1, true)) => .inr false

omit R C in
private theorem cyc_cutPhi [NeZero (d * N)] (k_e k_x k_q k_n : ZMod (d * N))
    (hrun_ne : k_e ≠ k_x) (hkq_ne_kn : k_q ≠ k_n) :
    d * N + 2 ≤ TorusMap.cyc (cutPhi k_e k_x k_q k_n hrun_ne hkq_ne_kn) := by
  classical
  set φ' := cutPhi k_e k_x k_q k_n hrun_ne hkq_ne_kn
  have hface_inv : ∀ y : CutDart d N,
      cutFace k_e k_x k_q k_n (φ' y) = cutFace k_e k_x k_q k_n y := by
    rintro (⟨p, j⟩ | ⟨k, b⟩ | ⟨j, b⟩)
    · rfl
    · cases b
      · change cutFace k_e k_x k_q k_n (cutPhiFun k_e k_x k_q k_n (.inr (.inl (k, false)))) = _
        dsimp only [cutPhiFun]
        split_ifs with h1 h2
        · subst h1; exact congrArg Sum.inr (inArc_self hrun_ne).symm
        · subst h2; exact congrArg Sum.inr (inArc_end k_e k).symm
        · exact congrArg Sum.inr (inArc_step_sub h1 h2)
      · change cutFace k_e k_x k_q k_n (cutPhiFun k_e k_x k_q k_n (.inr (.inl (k, true)))) = _
        dsimp only [cutPhiFun]
        split_ifs with h1 h2
        · have hk : k = k_q - 1 := by rw [← h1]; ring
          rw [hk]; exact congrArg Sum.inr (inArc_pred_start (a := k_q) (b := k_n)).symm
        · have hk : k = k_n - 1 := by rw [← h2]; ring
          rw [hk]; exact congrArg Sum.inr (inArc_pred_end hkq_ne_kn).symm
        · exact congrArg Sum.inr (inArc_step_add h1 h2)
    · fin_cases j <;> cases b <;> dsimp only [φ', cutPhi, cutPhiFun, cutFace]
      · exact congrArg Sum.inr (inArc_self hkq_ne_kn)
      · exact congrArg Sum.inr (inArc_pred_start (a := k_e) (b := k_x))
      · exact congrArg Sum.inr (inArc_pred_end hrun_ne)
      · exact congrArg Sum.inr (inArc_end k_q k_n)
  have hface_sc : ∀ y z : CutDart d N, φ'.SameCycle y z →
      cutFace k_e k_x k_q k_n y = cutFace k_e k_x k_q k_n z := by
    intro y z ⟨m, hm⟩
    have hnat : ∀ (t : ℕ) w, cutFace k_e k_x k_q k_n ((φ' ^ t) w) = cutFace k_e k_x k_q k_n w := fun t => by
      induction t with
      | zero => intro w; rfl
      | succ t ih => intro w; rw [pow_succ', Perm.mul_apply, hface_inv, ih]
    match m with
    | Int.ofNat t => rw [← hm]; exact (hnat t y).symm
    | Int.negSucc t =>
      have hinv : (φ' ^ (t + 1)) z = y := by
        have := congrArg (φ' ^ (t + 1)) hm
        simp only [zpow_negSucc, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at this
        exact this.symm
      rw [← hinv]; exact hnat (t + 1) z
  let g : Quotient (sameCycleSetoid φ') → Coord d N ⊕ Bool :=
    Quotient.lift (cutFace k_e k_x k_q k_n) hface_sc
  have hsurj : Function.Surjective g := by
    rintro (p | b)
    · exact ⟨Quotient.mk _ (.inl (p, 0)), rfl⟩
    · cases b
      · exact ⟨Quotient.mk _ (.inr (.inr (0, true))), rfl⟩
      · exact ⟨Quotient.mk _ (.inr (.inr (0, false))), rfl⟩
  have hle := Fintype.card_le_of_surjective g hsurj
  simpa [TorusMap.cyc, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] using hle

omit R C in
private theorem cut_horb_CL [NeZero (d * N)] (k_e k_x k_q k_n : ZMod (d * N))
    (hrun_ne : k_e ≠ k_x) (hkq_ne_kn : k_q ≠ k_n) (α' : Perm (CutDart d N))
    (hα_invol : Function.Involutive α') :
    let φ' := cutPhi k_e k_x k_q k_n hrun_ne hkq_ne_kn
    let σ' := α' * φ'
    let F_in : CutDart d N := .inr (.inr (0, false))
    let F_out : CutDart d N := .inr (.inr (0, true))
    ∀ k : ZMod (d * N),
      (orbitSetoid σ' α').r (.inr (.inl (k, false))) (if inArc k_e k_x k then F_in else F_out) := by
  intro φ' σ' F_in F_out
  have hα_inv : α'⁻¹ = α' := by
    ext w; exact (Equiv.symm_apply_eq α').mpr (hα_invol w).symm
  have hphi_eq : α'⁻¹ * σ' = φ' := by
    simp [σ', hα_inv, ← mul_assoc, show α' * α' = 1 by ext w; exact hα_invol w]
  have hwalk_true : ∀ (s : ℕ), s < (k_x - k_e).val →
      (orbitSetoid σ' α').r (.inr (.inl (k_e + s, false))) F_in := by
    intro s hs; induction s with
    | zero =>
      have : φ' (.inr (.inl (k_e, false))) = F_in := by simp [φ', cutPhi, cutPhiFun, F_in]
      exact sameCycle_orbit_phi (hphi_eq ▸ ⟨1, by simpa using this⟩)
    | succ s ih =>
      have hne_e : k_e + ((s + 1 : ℕ) : ZMod (d * N)) ≠ k_e := fun heq => by
        have : ((s + 1 : ℕ) : ZMod (d * N)) = 0 := by simpa using heq
        have hval := congrArg ZMod.val this
        rw [ZMod.val_natCast_of_lt (by have := (k_x - k_e).val_lt; omega), ZMod.val_zero] at hval; omega
      have hne_x : k_e + ((s + 1 : ℕ) : ZMod (d * N)) ≠ k_x := fun heq => by
        have : ((s + 1 : ℕ) : ZMod (d * N)) = k_x - k_e := by
          have := congrArg (· - k_e) heq; simpa using this
        have hval := congrArg ZMod.val this
        rw [ZMod.val_natCast_of_lt (by have := (k_x - k_e).val_lt; omega)] at hval; omega
      have hφ : φ' (.inr (.inl (k_e + ((s + 1 : ℕ) : ZMod (d * N)), false))) =
          .inr (.inl (k_e + (s : ZMod (d * N)), false)) := by
        change cutPhiFun k_e k_x k_q k_n (.inr (.inl (k_e + ((s + 1 : ℕ) : ZMod (d * N)), false))) = _
        dsimp only [cutPhiFun]; rw [ite_eq_right hne_e, ite_eq_right hne_x]
        congr 2; push_cast; ring
      exact Relation.EqvGen.trans _ _ _ (sameCycle_orbit_phi (hphi_eq ▸ ⟨1, by simpa using hφ⟩)) (ih (by omega))
  have hwalk_false : ∀ (s : ℕ), s ≤ (k_e - k_x).val → s ≠ 0 →
      (orbitSetoid σ' α').r (.inr (.inl (k_e - s, false))) F_out := by
    intro s hs hs0; induction s with
    | zero => omega
    | succ s ih =>
      by_cases h0 : s = 0
      · subst h0
        have : φ' F_out = .inr (.inl (k_e - 1, false)) := by simp [φ', cutPhi, cutPhiFun, F_out]
        exact Relation.EqvGen.symm _ _ (sameCycle_orbit_phi (hphi_eq ▸ ⟨1, by simpa using this⟩))
      · have hne_e : k_e - (s : ZMod (d * N)) ≠ k_e := fun heq => by
          have : (s : ZMod (d * N)) = 0 := sub_eq_self.mp heq
          have hval := congrArg ZMod.val this
          rw [ZMod.val_natCast_of_lt (by have := (k_e - k_x).val_lt; omega), ZMod.val_zero] at hval; omega
        have hne_x : k_e - (s : ZMod (d * N)) ≠ k_x := fun heq => by
          have : (s : ZMod (d * N)) = k_e - k_x := by
            have := congrArg (k_e - ·) heq; simpa using this
          have hval := congrArg ZMod.val this
          rw [ZMod.val_natCast_of_lt (by have := (k_e - k_x).val_lt; omega)] at hval; omega
        have hφ : φ' (.inr (.inl (k_e - (s : ZMod (d * N)), false))) =
            .inr (.inl (k_e - ((s + 1 : ℕ) : ZMod (d * N)), false)) := by
          change cutPhiFun k_e k_x k_q k_n (.inr (.inl (k_e - (s : ZMod (d * N)), false))) = _
          dsimp only [cutPhiFun]; rw [ite_eq_right hne_e, ite_eq_right hne_x]
          congr 2; push_cast; ring
        exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ (sameCycle_orbit_phi (hphi_eq ▸ ⟨1, by simpa using hφ⟩)))
          (ih (by omega) h0)
  intro k
  by_cases hk_in : inArc k_e k_x k = true
  · simp only [hk_in, ↓reduceIte]
    set s := (k - k_e).val
    have hs : s < (k_x - k_e).val := of_decide_eq_true hk_in
    have heq : k = k_e + s := by
      rw [show (s : ZMod (d * N)) = k - k_e from ZMod.natCast_zmod_val _]; ring
    rw [heq]; exact hwalk_true s hs
  · simp only [Bool.not_eq_true] at hk_in
    simp only [hk_in, Bool.false_eq_true, ↓reduceIte]
    set s := (k_e - k).val
    have hne0 : s ≠ 0 := fun h0 => by
      have : k = k_e := (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)).symm
      rw [this, inArc_self hrun_ne] at hk_in; exact Bool.noConfusion hk_in
    have hle : s ≤ (k_e - k_x).val := by
      have hlt := of_decide_eq_false hk_in; push Not at hlt
      have hsum : (k_x - k_e).val + (k_e - k_x).val = d * N := by
        have h1 : (k_x - k_e) + (k_e - k_x) = 0 := by ring
        have hpos : 0 < (k_x - k_e).val :=
          Nat.pos_of_ne_zero (fun h0 => hrun_ne (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)).symm)
        have := ZMod.val_add (k_x - k_e) (k_e - k_x)
        rw [h1, ZMod.val_zero] at this
        have hlt1 := (k_x - k_e).val_lt; have hlt2 := (k_e - k_x).val_lt
        by_cases hge : (k_x - k_e).val + (k_e - k_x).val < d * N
        · rw [Nat.mod_eq_of_lt hge] at this; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
      have hs' : (k - k_e).val + s = d * N := by
        have h1 : (k - k_e) + (k_e - k) = 0 := by ring
        have hpos : 0 < s := Nat.pos_of_ne_zero hne0
        have := ZMod.val_add (k - k_e) (k_e - k)
        rw [h1, ZMod.val_zero] at this
        have hlt1 := (k - k_e).val_lt; have hlt2 := (k_e - k).val_lt
        by_cases hge : (k - k_e).val + s < d * N
        · rw [Nat.mod_eq_of_lt hge] at this; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
      omega
    have heq : k = k_e - s := by
      rw [show (s : ZMod (d * N)) = k_e - k from ZMod.natCast_zmod_val _]; ring
    rw [heq]; exact hwalk_false s hle hne0

omit R C in
private theorem cut_horb_CR [NeZero (d * N)] (k_e k_x k_q k_n : ZMod (d * N))
    (hrun_ne : k_e ≠ k_x) (hkq_ne_kn : k_q ≠ k_n) (α' : Perm (CutDart d N))
    (hα_invol : Function.Involutive α') :
    let φ' := cutPhi k_e k_x k_q k_n hrun_ne hkq_ne_kn
    let σ' := α' * φ'
    let F_in : CutDart d N := .inr (.inr (0, false))
    let F_out : CutDart d N := .inr (.inr (0, true))
    ∀ k : ZMod (d * N),
      (orbitSetoid σ' α').r (.inr (.inl (k, true))) (if inArc k_q k_n k then F_in else F_out) := by
  intro φ' σ' F_in F_out
  have hα_inv : α'⁻¹ = α' := by
    ext w; exact (Equiv.symm_apply_eq α').mpr (hα_invol w).symm
  have hphi_eq : α'⁻¹ * σ' = φ' := by
    simp [σ', hα_inv, ← mul_assoc, show α' * α' = 1 by ext w; exact hα_invol w]
  have hwalk_true : ∀ (s : ℕ), s < (k_n - k_q).val →
      (orbitSetoid σ' α').r (.inr (.inl (k_q + s, true))) F_in := by
    intro s hs; induction s with
    | zero =>
      have : φ' F_in = .inr (.inl (k_q, true)) := by simp [φ', cutPhi, cutPhiFun, F_in]
      exact Relation.EqvGen.symm _ _ (sameCycle_orbit_phi (hphi_eq ▸ ⟨1, by simpa using this⟩))
    | succ s ih =>
      have hne_q : k_q + (s : ZMod (d * N)) + 1 ≠ k_q := fun heq => by
        have : ((s + 1 : ℕ) : ZMod (d * N)) = 0 := by
          have h1 := congrArg (· - k_q) heq; push_cast; linear_combination h1
        have hval := congrArg ZMod.val this
        rw [ZMod.val_natCast_of_lt (by have := (k_n - k_q).val_lt; omega), ZMod.val_zero] at hval; omega
      have hne_n : k_q + (s : ZMod (d * N)) + 1 ≠ k_n := fun heq => by
        have : ((s + 1 : ℕ) : ZMod (d * N)) = k_n - k_q := by
          have h1 := congrArg (· - k_q) heq; push_cast; linear_combination h1
        have hval := congrArg ZMod.val this
        rw [ZMod.val_natCast_of_lt (by have := (k_n - k_q).val_lt; omega)] at hval; omega
      have hφ : φ' (.inr (.inl (k_q + (s : ZMod (d * N)), true))) =
          .inr (.inl (k_q + ((s + 1 : ℕ) : ZMod (d * N)), true)) := by
        change cutPhiFun k_e k_x k_q k_n (.inr (.inl (k_q + (s : ZMod (d * N)), true))) = _
        dsimp only [cutPhiFun]; rw [ite_eq_right hne_q, ite_eq_right hne_n]
        congr 2; push_cast; ring
      exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ (sameCycle_orbit_phi (hphi_eq ▸ ⟨1, by simpa using hφ⟩)))
        (ih (by omega))
  have hwalk_false : ∀ (s : ℕ), s ≤ (k_q - k_n).val → s ≠ 0 →
      (orbitSetoid σ' α').r (.inr (.inl (k_q - s, true))) F_out := by
    intro s hs hs0; induction s with
    | zero => omega
    | succ s ih =>
      by_cases h0 : s = 0
      · subst h0
        have : φ' (.inr (.inl (k_q - 1, true))) = F_out := by
          change cutPhiFun k_e k_x k_q k_n (.inr (.inl (k_q - 1, true))) = F_out
          dsimp only [cutPhiFun]; rw [ite_eq_left (by ring)]
        exact sameCycle_orbit_phi (hphi_eq ▸ ⟨1, by simpa using this⟩)
      · have hne_q : k_q - ((s + 1 : ℕ) : ZMod (d * N)) + 1 ≠ k_q := fun heq => by
          have : (s : ZMod (d * N)) = 0 := by
            have h1 := congrArg (k_q - ·) heq; push_cast at h1; linear_combination h1
          have hval := congrArg ZMod.val this
          rw [ZMod.val_natCast_of_lt (by have := (k_q - k_n).val_lt; omega), ZMod.val_zero] at hval; omega
        have hne_n : k_q - ((s + 1 : ℕ) : ZMod (d * N)) + 1 ≠ k_n := fun heq => by
          have : (s : ZMod (d * N)) = k_q - k_n := by
            have h1 := congrArg (k_q - ·) heq; push_cast at h1; linear_combination h1
          have hval := congrArg ZMod.val this
          rw [ZMod.val_natCast_of_lt (by have := (k_q - k_n).val_lt; omega)] at hval; omega
        have hφ : φ' (.inr (.inl (k_q - ((s + 1 : ℕ) : ZMod (d * N)), true))) =
            .inr (.inl (k_q - (s : ZMod (d * N)), true)) := by
          change cutPhiFun k_e k_x k_q k_n (.inr (.inl (k_q - ((s + 1 : ℕ) : ZMod (d * N)), true))) = _
          dsimp only [cutPhiFun]; rw [ite_eq_right hne_q, ite_eq_right hne_n]
          congr 2; push_cast; ring
        exact Relation.EqvGen.trans _ _ _
          (sameCycle_orbit_phi (hphi_eq ▸ ⟨1, by simpa using hφ⟩))
          (ih (by omega) h0)
  intro k
  by_cases hk_in : inArc k_q k_n k = true
  · simp only [hk_in, ↓reduceIte]
    set s := (k - k_q).val
    have hs : s < (k_n - k_q).val := of_decide_eq_true hk_in
    have heq : k = k_q + s := by
      rw [show (s : ZMod (d * N)) = k - k_q from ZMod.natCast_zmod_val _]; ring
    rw [heq]; exact hwalk_true s hs
  · simp only [Bool.not_eq_true] at hk_in
    simp only [hk_in, Bool.false_eq_true, ↓reduceIte]
    set s := (k_q - k).val
    have hne0 : s ≠ 0 := fun h0 => by
      have : k = k_q := (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)).symm
      rw [this, inArc_self hkq_ne_kn] at hk_in; exact Bool.noConfusion hk_in
    have hle : s ≤ (k_q - k_n).val := by
      have hlt := of_decide_eq_false hk_in; push Not at hlt
      have hsum : (k_n - k_q).val + (k_q - k_n).val = d * N := by
        have hpos : 0 < (k_n - k_q).val :=
          Nat.pos_of_ne_zero (fun h0 => hkq_ne_kn (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)).symm)
        have := ZMod.val_add (k_n - k_q) (k_q - k_n)
        rw [show (k_n - k_q) + (k_q - k_n) = 0 by ring, ZMod.val_zero] at this
        have h1 := (k_n - k_q).val_lt; have h2 := (k_q - k_n).val_lt
        have hlt_add : (k_n - k_q).val + (k_q - k_n).val < 2 * (d * N) := by omega
        by_cases hge : (k_n - k_q).val + (k_q - k_n).val < d * N
        · rw [Nat.mod_eq_of_lt hge] at this; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
      have hs' : (k - k_q).val + s = d * N := by
        have hpos : 0 < s := Nat.pos_of_ne_zero hne0
        have := ZMod.val_add (k - k_q) (k_q - k)
        rw [show (k - k_q) + (k_q - k) = 0 by ring, ZMod.val_zero] at this
        have h1 := (k - k_q).val_lt; have h2 := (k_q - k).val_lt
        by_cases hge : (k - k_q).val + s < d * N
        · rw [Nat.mod_eq_of_lt hge] at this; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
      omega
    have heq : k = k_q - s := by
      rw [show (s : ZMod (d * N)) = k_q - k from ZMod.natCast_zmod_val _]; ring
    rw [heq]; exact hwalk_false s hle hne0

/-- **One step of Theorem 1 Step 3**: given a run `e → ... → x` moving `east`, entered from
`south e` and left to `south x` (`k_e ≠ k_x`), the row directly north (`north q → north e → ... →
north x → north n`) is a strictly longer run entered from `south` (`q → north q`) and left to
`south` (`north n → n`). -/
theorem bad_run_grows (k_e k_x : ZMod (d * N))
    (he_in : C.prv (C.cyc k_e) = south h (C.cyc k_e))
    (hx_out : C.nxt (C.cyc k_x) = south h (C.cyc k_x))
    (hrun : ∀ t : ℕ, t < (k_x - k_e).val → C.cyc (k_e + t + 1) = east (C.cyc (k_e + t)))
    (hrun_ne : k_e ≠ k_x)
    (hlen_lt : (k_x - k_e).val + 2 < N) :
    let e := C.cyc k_e
    let x := C.cyc k_x
    let q := west e
    let n := east x
    let k_nq := C.pos (north h q)
    let k_nn := C.pos (north h n)
    C.prv (C.cyc k_nq) = south h (C.cyc k_nq) ∧
    C.nxt (C.cyc k_nn) = south h (C.cyc k_nn) ∧
    (k_nn - k_nq).val = (k_x - k_e).val + 2 ∧
    (∀ t : ℕ, t < (k_nn - k_nq).val → C.cyc (k_nq + t + 1) = east (C.cyc (k_nq + t))) ∧
    k_nq ≠ k_nn := by
  classical
  have : NeZero (d * N) := ⟨Nat.mul_ne_zero (Nat.ne_of_gt R.pos) (by have := R.three; omega)⟩
  set e := C.cyc k_e
  set x := C.cyc k_x
  set q := west e
  set n := east x
  set ℓ := (k_x - k_e).val
  have hℓ_pos : 0 < ℓ :=
    Nat.pos_of_ne_zero (fun h0 => hrun_ne (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)).symm)
  -- `e` leaves `east`, `x` enters from `west`.
  have he_out : C.nxt e = east e := by
    unfold nxt; rw [C.pos_cyc]; simpa using hrun 0 hℓ_pos
  have hx_in : C.prv x = west x := by
    have hr := hrun (ℓ - 1) (by omega)
    have hidx : k_e + ((ℓ - 1 : ℕ) : ZMod (d * N)) + 1 = k_x := by
      have : ((ℓ - 1 : ℕ) : ZMod (d * N)) + 1 = ((ℓ : ℕ) : ZMod (d * N)) := by
        rw [show ((ℓ - 1 : ℕ) : ZMod (d * N)) + 1 = (((ℓ - 1) + 1 : ℕ) : ZMod (d * N)) by push_cast; rfl]
        congr 1; omega
      rw [add_assoc, this, show ((ℓ : ℕ) : ZMod (d * N)) = k_x - k_e from ZMod.natCast_zmod_val _]; ring
    rw [hidx] at hr
    have h1 : C.cyc (k_x - 1) = west x := by
      have := congrArg west hr; rw [west_east R] at this
      have hsub : k_e + ((ℓ - 1 : ℕ) : ZMod (d * N)) = k_x - 1 := by
        have := congrArg (· - 1) hidx; simpa using this
      rw [hsub] at this; exact this.symm
    unfold prv; rw [C.pos_cyc]; exact h1
  -- `q – e` and `x – n` are unused rails.
  have hgap_qe : ¬ C.used q e := by
    intro hu; rw [C.used_symm] at hu
    rcases hu with h1 | h1
    · rw [he_out] at h1; exact (C.four_distinct e).1 h1
    · rw [he_in] at h1; exact (C.four_distinct e).2.2.2.1.symm h1
  have hgap_xn : ¬ C.used x n := by
    intro hu
    rcases hu with h1 | h1
    · rw [hx_out] at h1; exact (C.four_distinct x).2.1 h1.symm
    · rw [hx_in] at h1; exact (C.four_distinct x).1 h1.symm
  -- By Step 1 + `no_parallel`: `q` leaves `north q`, `n` enters from `north n`.
  have hq_out : C.nxt q = north h q := by
    rcases C.exit_across_gap_left hgap_qe (.inl he_in) with hbad | hok
    · exfalso
      have := C.gap_dir_agree_down (p := q) (by rwa [east_west R]) hbad
      rw [east_west R, he_in] at this
      exact (C.four_distinct e).2.2.2.2.2.symm this
    · exact hok
  have hn_in : C.prv n = north h n := C.gap_dir_agree_down hgap_xn hx_out
  set k_q := C.pos q
  set k_n := C.pos n
  have hq_ne_n : q ≠ n := fun heq => by
    have h1 : C.nxt q = north h q := hq_out
    have h2 : C.prv q = north h q := by rw [heq]; exact hn_in
    exact C.nxt_ne_prv q (h1.trans h2.symm)
  have hkq_ne_kn : k_q ≠ k_n := fun heq => hq_ne_n (by
    rw [← C.cyc_pos q, ← C.cyc_pos n]; exact congrArg C.cyc heq)
  have hq_ne_e : q ≠ e := (p_ne_rail (R := R) e).2.symm
  have hx_ne_n : x ≠ n := (p_ne_rail (R := R) x).1
  have he_ne_n : e ≠ n := fun heq =>
    (C.four_distinct e).2.2.2.2.2 (by rw [← he_in, heq, hn_in])
  have hq_ne_x : q ≠ x := fun heq =>
    (C.four_distinct q).2.2.2.2.2 (by rw [← hq_out, heq, hx_out])
  -- Helper: vertices of `R` are `east^[t] e` for `0 ≤ t ≤ ℓ`.
  have hrun_pos : ∀ t : ℕ, t ≤ ℓ → C.cyc (k_e + t) = east^[t] e := by
    intro t ht; induction t with
    | zero => simp [e]
    | succ t ih =>
      have := hrun t (by omega)
      rw [show k_e + ((t + 1 : ℕ) : ZMod (d * N)) = k_e + (t : ZMod (d * N)) + 1 by push_cast; ring,
        this, ih (by omega), Function.iterate_succ_apply']
  -- Helper: every vertex `u` in `R` has its up-rung `(u, north h u)` unused.
  have hup_unused : ∀ t : ℕ, t ≤ ℓ → ¬ C.used (C.cyc (k_e + t)) (north h (C.cyc (k_e + t))) := by
    intro t ht hu
    by_cases h0 : t = 0
    · subst h0; simp only [Nat.cast_zero, add_zero] at hu
      rcases hu with h1 | h1
      · rw [he_out] at h1; exact (C.four_distinct e).2.2.1 h1
      · rw [he_in] at h1; exact (C.four_distinct e).2.2.2.2.2.symm h1
    · by_cases hlast : t = ℓ
      · subst hlast
        have hx_eq : k_e + (ℓ : ZMod (d * N)) = k_x := by
          rw [show (ℓ : ZMod (d * N)) = k_x - k_e from ZMod.natCast_zmod_val _]; ring
        rw [hx_eq] at hu
        rcases hu with h1 | h1
        · rw [hx_out] at h1; exact (C.four_distinct x).2.2.2.2.2.symm h1
        · rw [hx_in] at h1; exact (C.four_distinct x).2.2.2.2.1 h1
      · have hnxt_t : C.nxt (C.cyc (k_e + t)) = east (C.cyc (k_e + t)) := by
          unfold nxt; rw [C.pos_cyc]; exact hrun t (by omega)
        have hprv_t : C.prv (C.cyc (k_e + t)) = west (C.cyc (k_e + t)) := by
          have hr := hrun (t - 1) (by omega)
          have hidx : k_e + ((t - 1 : ℕ) : ZMod (d * N)) + 1 = k_e + t := by
            rw [add_assoc]; congr 1
            rw [show ((t - 1 : ℕ) : ZMod (d * N)) + 1 = (((t - 1) + 1 : ℕ) : ZMod (d * N)) by push_cast; rfl]
            congr 1; omega
          rw [hidx] at hr
          have := congrArg west hr; rw [west_east R] at this
          unfold prv; rw [C.pos_cyc, show k_e + (t : ZMod (d * N)) - 1 = k_e + ((t - 1 : ℕ) : ZMod (d * N)) by
            rw [← hidx]; ring]
          exact this.symm
        rcases hu with h1 | h1
        · rw [hnxt_t] at h1; exact (C.four_distinct _).2.2.1 h1
        · rw [hprv_t] at h1; exact (C.four_distinct _).2.2.2.2.1 h1
  -- **Build the cut combinatorial map `CutDart d N`** and apply `TorusMap.euler_ineq`!
  let D_cut := CutDart d N
  let g₁L : Coord d N × Fin 4 := (north h q, 0)
  let g₁R : Coord d N × Fin 4 := (q, 2)
  let g₂L : Coord d N × Fin 4 := (north h x, 0)
  let g₂R : Coord d N × Fin 4 := (x, 2)
  have hg₁_ne_g₂ : g₁L ≠ g₂L := fun heq => by
    have : q = x := by
      have := congrArg (fun z => south h z.1) heq; simpa [g₁L, g₂L, south_north R] using this
    exact hq_ne_x this
  have hg₁R_eq : opp h g₁L = g₁R := by simp [g₁L, g₁R, opp, south_north R]
  have hg₂R_eq : opp h g₂L = g₂R := by simp [g₂L, g₂R, opp, south_north R]
  have hg_not_dC : ∀ (z : Coord d N × Fin 4), z = g₁L ∨ z = g₁R ∨ z = g₂L ∨ z = g₂R →
      ¬ C.used (src h z) (dst h z) := by
    rintro z (rfl | rfl | rfl | rfl)
    · simpa [g₁L, src, dst, south_north R, east_north R, east_west R, q] using hgap_qe
    · simpa [g₁R, src, dst, east_west R, C.used_symm, q] using hgap_qe
    · simpa [g₂L, src, dst, south_north R, east_north R, n] using hgap_xn
    · simpa [g₂R, src, dst, C.used_symm, n] using hgap_xn
  let α_fun := cutAlphaFun C g₁L g₁R g₂L g₂R
  have hα_invol : Function.Involutive α_fun :=
    cutAlphaFun_invol C g₁L g₁R g₂L g₂R hg₁_ne_g₂ hg₁R_eq hg₂R_eq rfl rfl rfl rfl hg_not_dC
  let α' : Perm D_cut := hα_invol.toPerm α_fun
  have hα_fix : ∀ y : D_cut, α' y ≠ y := by
    intro y heq
    rcases y with z | (⟨k, b⟩ | ⟨j, b⟩)
    · change α_fun (.inl z) = .inl z at heq
      dsimp only [α_fun, cutAlphaFun] at heq; split_ifs at heq
      injection heq with h'
      rcases z with ⟨p, j⟩; fin_cases j <;> simp [opp] at h'
    · cases b <;> cases heq
    · fin_cases j <;> cases b <;> cases heq
  -- `TorusMap.cyc α' = 3 * (d * N) + 2` (fixed-point-free involution!).
  have hcard_D : Fintype.card D_cut = 6 * (d * N) + 4 := by
    simp only [D_cut, CutDart, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      ZMod.card]; ring
  have hα_inv : α'⁻¹ = α' := by
    ext w; exact (Equiv.symm_apply_eq α').mpr (hα_invol w).symm
  have hcyc_α : 2 * TorusMap.cyc α' = Fintype.card D_cut :=
    cyc_fpf_invol α' hα_invol hα_fix
  -- Define `φ'` and its explicit inverse (with `G₂_L`/`G₂_R` matching `src`/`dst`!).
  let φ_fun := cutPhiFun k_e k_x k_q k_n
  let φ' : Perm D_cut := cutPhi k_e k_x k_q k_n hrun_ne hkq_ne_kn
  let σ' : Perm D_cut := α' * φ'
  have hphi_eq : α'⁻¹ * σ' = φ' := by
    simp [σ', hα_inv, ← mul_assoc, show α' * α' = 1 by ext w; exact hα_invol w]
  -- `TorusMap.cyc φ' ≥ d * N + 2` via `cutFace` invariant.
  have hcyc_φ : d * N + 2 ≤ TorusMap.cyc φ' :=
    cyc_cutPhi k_e k_x k_q k_n hrun_ne hkq_ne_kn
  -- `TorusMap.cyc σ' ≥ 2 * (d * N) + 4` via `vtx` invariant.
  let isLeftDir (v : Coord d N) (j : Fin 4) : Bool :=
    let k := C.pos v
    decide ((j - inDir (C.dC (k - 1))).val < (inDir (opp h (C.dC k)) - inDir (C.dC (k - 1))).val)
  have hinArc4_self : ∀ a b : Fin 4, a ≠ b → decide ((a - a).val < (b - a).val) = true := by
    decide
  have hinArc4_end : ∀ a b : Fin 4, decide ((b - a).val < (b - a).val) = false := by
    decide
  have hinArc4_pred_end : ∀ a b : Fin 4, a ≠ b → decide ((b - 1 - a).val < (b - a).val) = true := by
    decide
  have hinArc4_pred_start : ∀ a b : Fin 4, decide ((a - 1 - a).val < (b - a).val) = false := by
    decide
  have hinArc4_step_add : ∀ a b j : Fin 4, j + 1 ≠ a → j + 1 ≠ b →
      decide ((j + 1 - a).val < (b - a).val) = decide ((j - a).val < (b - a).val) := by
    decide
  have hin_ne_out : ∀ v : Coord d N,
      inDir (C.dC (C.pos v - 1)) ≠ inDir (opp h (C.dC (C.pos v))) := by
    intro v heq
    have hd : C.dC (C.pos v - 1) = opp h (C.dC (C.pos v)) := by
      have h1 : dst h (C.dC (C.pos v - 1)) = v := by
        rw [C.dst_dC, show C.pos v - 1 + 1 = C.pos v by ring, C.cyc_pos]
      have h2 : dst h (opp h (C.dC (C.pos v))) = v := by
        rw [dst_eq_src_opp R, opp_invol R, C.src_dC, C.cyc_pos]
      rw [← inDart_inDir R (C.dC (C.pos v - 1)), ← inDart_inDir R (opp h (C.dC (C.pos v))), h1, h2, heq]
    exact C.dC_not_opp_dC _ _ hd
  let vtx : D_cut → (Coord d N × Bool) ⊕ Fin 4
    | .inl z =>
      let v := dst h z
      let j := inDir z
      if v = e ∧ j = 1 then .inr 0
      else if v = q ∧ j = 3 then .inr 1
      else if v = x ∧ (j = 2 ∨ j = 3) then .inr 2
      else if v = n ∧ ¬ isLeftDir n j ∧ j ≠ 2 then .inr 3
      else .inl (v, isLeftDir v j)
    | .inr (.inl (k, false)) => .inl (C.cyc k, true)
    | .inr (.inl (k, true)) => .inl (C.cyc (k + 1), false)
    | .inr (.inr (0, false)) => .inr 1
    | .inr (.inr (0, true)) => .inr 0
    | .inr (.inr (1, false)) => .inr 2
    | .inr (.inr (1, true)) => .inr 3
  -- Exact `inDir` values at the 4 endpoints `e, q, x, n`.
  have hfin_pred : ∀ a b : Fin 4, a + 1 = b → a = b - 1 := by decide
  have hdC_ke : C.dC k_e = (north h e, 0) := by
    have h2 : C.cyc (k_e + 1) = east (C.cyc k_e) := by
      have := he_out; unfold nxt at this; rwa [C.pos_cyc] at this
    unfold dC; dsimp only; rw [h2, ite_eq_left rfl]
  have hdC_ke_m1 : C.dC (k_e - 1) = (q, 1) := by
    have h1 : C.cyc (k_e - 1) = south h e := by simpa [prv, C.pos_cyc, e] using he_in
    have h2 : C.cyc (k_e - 1 + 1) = e := by rw [sub_add_cancel]
    have hs : e = north h (south h e) := (north_south R e).symm
    have fd := C.four_distinct (south h e)
    have hne1 : e ≠ east (south h e) := fun h' => fd.2.2.1 (h'.symm.trans hs)
    have hne2 : e ≠ west (south h e) := fun h' => fd.2.2.2.2.1 (h'.symm.trans hs)
    have hne3 : e ≠ south h (south h e) := fun h' => fd.2.2.2.2.2 (hs.symm.trans h')
    unfold dC; dsimp only
    rw [h1, h2, ite_eq_right hne1, ite_eq_right hne2, ite_eq_right hne3, north_south R]
  have hdC_kq : C.dC k_q = (west (north h q), 1) := by
    have fd := C.four_distinct q
    have h2 : C.cyc (k_q + 1) = north h q := by simpa [nxt, C.pos_cyc] using hq_out
    unfold dC; dsimp only
    rw [show C.cyc k_q = q from C.cyc_pos q, h2,
      ite_eq_right fd.2.2.1.symm, ite_eq_right fd.2.2.2.2.1.symm, ite_eq_right fd.2.2.2.2.2]
  have hdC_kx : C.dC k_x = (x, 3) := by
    have fd := C.four_distinct x
    have h2 : C.cyc (k_x + 1) = south h x := by
      have := hx_out; unfold nxt at this; rwa [C.pos_cyc] at this
    unfold dC; dsimp only
    rw [h2, ite_eq_right fd.2.1.symm, ite_eq_right fd.2.2.2.1.symm, ite_eq_left rfl]
  have hdC_kx_m1 : C.dC (k_x - 1) = (north h (west x), 0) := by
    have h1 : C.cyc (k_x - 1) = west x := by simpa [prv, C.pos_cyc, x] using hx_in
    have h2 : C.cyc (k_x - 1 + 1) = x := by rw [sub_add_cancel]
    unfold dC; dsimp only
    rw [h1, h2, east_west R, ite_eq_left rfl]
  have hdC_kn_m1 : C.dC (k_n - 1) = (north h n, 3) := by
    have h1 : C.cyc (k_n - 1) = north h n := by simpa [prv, C.pos_cyc] using hn_in
    have h2 : C.cyc (k_n - 1 + 1) = n := by rw [sub_add_cancel]; exact C.cyc_pos n
    have fd := C.four_distinct (north h n)
    have hsn : n = south h (north h n) := (south_north R n).symm
    have hne1 : n ≠ east (north h n) := fun h' => fd.2.1 (h'.symm.trans hsn)
    have hne2 : n ≠ west (north h n) := fun h' => fd.2.2.2.1 (h'.symm.trans hsn)
    unfold dC; dsimp only
    rw [h1, h2, ite_eq_right hne1, ite_eq_right hne2, ite_eq_left hsn]
  have hin_e : inDir (C.dC (C.pos e - 1)) = 1 := by
    rw [show C.pos e = k_e from C.pos_cyc k_e, hdC_ke_m1]; rfl
  have hout_e : inDir (opp h (C.dC (C.pos e))) = 0 := by
    rw [show C.pos e = k_e from C.pos_cyc k_e, hdC_ke]; rfl
  have hout_q : inDir (opp h (C.dC (C.pos q))) = 3 := by
    rw [show C.pos q = k_q from rfl, hdC_kq]; rfl
  have hin_q_cases : inDir (C.dC (C.pos q - 1)) = 1 ∨ inDir (C.dC (C.pos q - 1)) = 2 := by
    have h0 : C.prv q ≠ east q := fun h1 => hgap_qe (.inr (by rwa [show east q = e from east_west R e] at h1))
    have h3 : C.prv q ≠ north h q := fun h1 => C.nxt_ne_prv q (hq_out.trans h1.symm)
    have hd : C.dC (C.pos q - 1) = inDart h q (inDir (C.dC (C.pos q - 1))) := by
      have := inDart_inDir R (C.dC (C.pos q - 1))
      rw [C.dst_dC, sub_add_cancel, C.cyc_pos] at this; exact this.symm
    have hsrc : src h (C.dC (C.pos q - 1)) = C.prv q := by
      rw [C.src_dC]; rfl
    set jj := inDir (C.dC (C.pos q - 1)) with hjj
    have hcases : jj = 0 ∨ jj = 1 ∨ jj = 2 ∨ jj = 3 := by omega
    rcases hcases with hjj0 | hjj1 | hjj2 | hjj3
    · exfalso; rw [hjj0] at hd; rw [hd] at hsrc; simp [inDart, src] at hsrc; exact h0 hsrc.symm
    · left; exact hjj1
    · right; exact hjj2
    · exfalso; rw [hjj3] at hd; rw [hd] at hsrc; simp [inDart, src] at hsrc; exact h3 hsrc.symm
  have hin_x : inDir (C.dC (C.pos x - 1)) = 2 := by
    rw [show C.pos x = k_x from C.pos_cyc k_x, hdC_kx_m1]; rfl
  have hout_x : inDir (opp h (C.dC (C.pos x))) = 1 := by
    rw [show C.pos x = k_x from C.pos_cyc k_x, hdC_kx]; rfl
  have hin_n : inDir (C.dC (C.pos n - 1)) = 3 := by
    rw [show C.pos n = k_n from rfl, hdC_kn_m1]; rfl
  have hout_n_cases : inDir (opp h (C.dC (C.pos n))) = 0 ∨ inDir (opp h (C.dC (C.pos n))) = 1 := by
    have h2 : C.nxt n ≠ west n := fun h1 => hgap_xn ((C.used_symm x n).mpr (.inl (by rwa [show west n = x from west_east R x] at h1)))
    have h3 : C.nxt n ≠ north h n := fun h1 => C.nxt_ne_prv n (h1.trans hn_in.symm)
    have hd : opp h (C.dC (C.pos n)) = inDart h n (inDir (opp h (C.dC (C.pos n)))) := by
      have := inDart_inDir R (opp h (C.dC (C.pos n)))
      rw [dst_eq_src_opp R, opp_invol R, C.src_dC, C.cyc_pos] at this; exact this.symm
    have hsrc : src h (opp h (C.dC (C.pos n))) = C.nxt n := by
      rw [← dst_eq_src_opp R, C.dst_dC]; rfl
    set jj := inDir (opp h (C.dC (C.pos n))) with hjj
    have hcases : jj = 0 ∨ jj = 1 ∨ jj = 2 ∨ jj = 3 := by omega
    rcases hcases with hjj0 | hjj1 | hjj2 | hjj3
    · left; exact hjj0
    · right; exact hjj1
    · exfalso; rw [hjj2] at hd; rw [hd] at hsrc
      simp [inDart, src, south_north R] at hsrc; exact h2 hsrc.symm
    · exfalso; rw [hjj3] at hd; rw [hd] at hsrc
      simp [inDart, src] at hsrc; exact h3 hsrc.symm
  -- Helper: characterise `g₁L, g₁R, g₂L, g₂R` via `inDart`.
  have hg₁L_eq : g₁L = inDart h e 2 := by simp [g₁L, inDart, q]
  have hg₁R_in : g₁R = inDart h q 0 := by simp [g₁R, inDart]
  have hg₂L_eq : g₂L = inDart h n 2 := by simp [g₂L, inDart, n, west_east R]
  have hg₂R_in : g₂R = inDart h x 0 := by simp [g₂R, inDart]
  -- Helper: `z' = (z.1, z.2 + 1)` has `src z' = dst z` and `dst (opp z') = dst z` and `inDir (opp z') = inDir z + 1`.
  have hvtx_inl : ∀ (z : Coord d N × Fin 4), vtx (σ' (.inl z)) = vtx (.inl z) := by
    intro z
    set v := dst h z with hv_def
    set j := inDir z with hj_def
    set z' : Coord d N × Fin 4 := (z.1, z.2 + 1)
    have hσ_eq : σ' (.inl z) = α_fun (.inl z') := rfl
    have hsrc_z' : src h z' = v := rfl
    have hdst_opp : dst h (opp h z') = v := by rw [dst_eq_src_opp R, opp_invol R, hsrc_z']
    have hin_opp : inDir (opp h z') = j + 1 := inDir_opp_phi z
    have hv_pos : C.cyc (C.pos v) = v := C.cyc_pos v
    have hne_io : inDir (C.dC (C.pos v - 1)) ≠ inDir (opp h (C.dC (C.pos v))) := hin_ne_out v
    -- Case split on `α_fun (.inl z')`.
    rw [hσ_eq]; dsimp only [α_fun, cutAlphaFun]
    split_ifs with hc1 hc2 hg1 hg2 hg3 hg4
    · -- `z' = C.dC (C.pos v)` ⇒ `j + 1 = out_v`
      have hz'_eq : z' = C.dC (C.pos v) := by
        obtain ⟨k, hk⟩ := (C.dC_eq_iff z').mpr hc1
        have hk_eq : k = C.pos v := by
          have : C.cyc k = v := by rw [← C.src_dC k, ← hk, hsrc_z']
          exact (C.pos_cyc k).symm.trans (congrArg C.pos this)
        rw [hk, hk_eq]
      have hj_eq : j + 1 = inDir (opp h (C.dC (C.pos v))) := by
        rw [← hin_opp, hz'_eq]
      have hL : isLeftDir v j = true := by
        dsimp only [isLeftDir]
        rw [hfin_pred j _ hj_eq]; exact hinArc4_pred_end _ _ hne_io
      have hcyc_p : C.cyc (C.pos (src h z')) = v := by rw [C.cyc_pos, hsrc_z']
      change vtx (.inr (.inl (C.pos (src h z'), false))) = vtx (.inl z)
      dsimp only [vtx]; rw [hcyc_p, ← hv_def, ← hj_def]
      split_ifs with he1 hq1 hx1 hn1
      · exfalso; rw [he1.1] at hj_eq; rw [hout_e, he1.2] at hj_eq; exact (by decide : (2 : Fin 4) ≠ 0) hj_eq
      · exfalso; rw [hq1.1] at hj_eq; rw [hout_q, hq1.2] at hj_eq; exact (by decide : (0 : Fin 4) ≠ 3) hj_eq
      · exfalso; rw [hx1.1] at hj_eq; rw [hout_x] at hj_eq
        rcases hx1.2 with h' | h' <;> rw [h'] at hj_eq <;> exact absurd hj_eq (by decide)
      · exfalso; exact hn1.2.1 (hn1.1 ▸ hL)
      · exact congrArg (fun b => Sum.inl (v, b)) hL.symm
    · -- `z' = opp (C.dC (C.pos v - 1))` ⇒ `j + 1 = in_v`
      have hz'_eq : z' = opp h (C.dC (C.pos v - 1)) := by
        obtain ⟨k, hk⟩ := (C.opp_dC_eq_iff z').mpr hc2
        have hdk : C.cyc (k + 1) = v := by rw [← hsrc_z', hk, src_eq_dst_opp R, opp_invol R, C.dst_dC]
        have hk_eq : k = C.pos v - 1 := by
          have := congrArg (· - 1) ((Equiv.ofBijective C.cyc C.cyc_bij).injective (hdk.trans hv_pos.symm))
          simpa using this
        rw [hk, hk_eq]
      have hj_eq : j + 1 = inDir (C.dC (C.pos v - 1)) := by
        rw [← hin_opp, hz'_eq, opp_invol R]
      have hL : isLeftDir v j = false := by
        dsimp only [isLeftDir]
        rw [hfin_pred j _ hj_eq]; exact hinArc4_pred_start _ _
      have hdst_z' : C.cyc (C.pos (dst h z') + 1) = v := by
        change C.nxt (dst h z') = v; rw [← hsrc_z']; exact (C.nxt_eq_iff _ _).mpr hc2
      change vtx (.inr (.inl (C.pos (dst h z'), true))) = vtx (.inl z)
      dsimp only [vtx]; rw [hdst_z', ← hv_def, ← hj_def]
      split_ifs with he1 hq1 hx1 hn1
      · exfalso; rw [he1.1] at hj_eq; rw [hin_e, he1.2] at hj_eq; exact (by decide : (2 : Fin 4) ≠ 1) hj_eq
      · exfalso; rw [hq1.1] at hj_eq; rw [hq1.2] at hj_eq
        rcases hin_q_cases with h' | h' <;> rw [h'] at hj_eq <;> exact absurd hj_eq (by decide)
      · exfalso; rw [hx1.1] at hj_eq; rw [hin_x] at hj_eq
        rcases hx1.2 with h' | h' <;> rw [h'] at hj_eq <;> exact absurd hj_eq (by decide)
      · exfalso; rw [hn1.1] at hj_eq; rw [hin_n] at hj_eq
        exact hn1.2.2 (hfin_pred j 3 hj_eq)
      · exact congrArg (fun b => Sum.inl (v, b)) hL.symm
    · -- `z' = g₁L` ⇒ `v = q`, `j = 3`
      have hv_eq : v = q := by rw [← hsrc_z', hg1]; simp [g₁L, src, south_north R]
      have hj_eq : j = 3 := hfin_pred j 0 (by
        have := congrArg (fun w => inDir (opp h w)) hg1
        rwa [hin_opp, hg₁R_eq, hg₁R_in, inDir_inDart] at this)
      change vtx (.inr (.inr (0, false))) = vtx (.inl z)
      dsimp only [vtx]; rw [← hv_def, ← hj_def,
        ite_eq_right (fun h' => hq_ne_e (hv_eq.symm.trans h'.1)),
        ite_eq_left ⟨hv_eq, hj_eq⟩]
    · -- `z' = g₁R` ⇒ `v = e`, `j = 1`
      have hv_eq : v = e := by rw [← hsrc_z', hg2]; simp [g₁R, src, q, east_west R]
      have hj_eq : j = 1 := hfin_pred j 2 (by
        have := congrArg (fun w => inDir (opp h w)) hg2
        rwa [hin_opp, ← hg₁R_eq, opp_invol R, hg₁L_eq, inDir_inDart] at this)
      change vtx (.inr (.inr (0, true))) = vtx (.inl z)
      dsimp only [vtx]; rw [← hv_def, ← hj_def, ite_eq_left ⟨hv_eq, hj_eq⟩]
    · -- `z' = g₂L` ⇒ `v = x`, `j = 3`
      have hv_eq : v = x := by rw [← hsrc_z', hg3]; simp [g₂L, src, south_north R]
      have hj_eq : j = 3 := hfin_pred j 0 (by
        have := congrArg (fun w => inDir (opp h w)) hg3
        rwa [hin_opp, hg₂R_eq, hg₂R_in, inDir_inDart] at this)
      change vtx (.inr (.inr (1, false))) = vtx (.inl z)
      dsimp only [vtx]; rw [← hv_def, ← hj_def,
        ite_eq_right (fun h' => hrun_ne (by
          have : e = x := h'.1.symm.trans hv_eq
          exact (C.pos_cyc k_e).symm.trans ((congrArg C.pos this).trans (C.pos_cyc k_x)))),
        ite_eq_right (fun h' => hq_ne_x (h'.1.symm.trans hv_eq)),
        ite_eq_left ⟨hv_eq, .inr hj_eq⟩]
    · -- `z' = g₂R` ⇒ `v = n`, `j = 1`
      have hv_eq : v = n := by rw [← hsrc_z', hg4]; simp [g₂R, src, n]
      have hj_eq : j = 1 := hfin_pred j 2 (by
        have := congrArg (fun w => inDir (opp h w)) hg4
        rwa [hin_opp, ← hg₂R_eq, opp_invol R, hg₂L_eq, inDir_inDart] at this)
      have hnotL : ¬ isLeftDir n 1 = true := by
        dsimp only [isLeftDir]; rw [hin_n]
        rcases hout_n_cases with h0' | h1'
        · rw [h0']; decide
        · rw [h1']; decide
      have hne2 : (1 : Fin 4) ≠ 2 := by decide
      change vtx (.inr (.inr (1, true))) = vtx (.inl z)
      dsimp only [vtx]; rw [← hv_def, ← hj_def,
        ite_eq_right (fun h' => he_ne_n (h'.1.symm.trans hv_eq)),
        ite_eq_right (fun h' => hq_ne_n (h'.1.symm.trans hv_eq)),
        ite_eq_right (fun h' => hx_ne_n (h'.1.symm.trans hv_eq)),
        ite_eq_left ⟨hv_eq, hj_eq ▸ hnotL, hj_eq ▸ hne2⟩]
    · -- Normal step: `σ' (.inl z) = .inl (opp h z')`, `dst = v`, `inDir = j + 1`.
      have hstep_L : isLeftDir v (j + 1) = isLeftDir v j := by
        have ha : j + 1 ≠ inDir (C.dC (C.pos v - 1)) := fun he => hc2 (by
          have hopp : opp h z' = C.dC (C.pos v - 1) := by
            rw [← inDart_inDir R (opp h z'), hdst_opp, hin_opp, he]
            have h1 := inDart_inDir R (C.dC (C.pos v - 1))
            rwa [C.dst_dC, sub_add_cancel, hv_pos] at h1
          have hz'_eq : z' = opp h (C.dC (C.pos v - 1)) := by
            have := congrArg (opp h) hopp; rwa [opp_invol R] at this
          rw [hz'_eq]; exact (C.opp_dC_eq_iff _).mp ⟨C.pos v - 1, rfl⟩)
        have hb : j + 1 ≠ inDir (opp h (C.dC (C.pos v))) := fun he => hc1 (by
          have hopp : opp h z' = opp h (C.dC (C.pos v)) := by
            rw [← inDart_inDir R (opp h z'), hdst_opp, hin_opp, he]
            have h1 := inDart_inDir R (opp h (C.dC (C.pos v)))
            rwa [dst_eq_src_opp R, opp_invol R, C.src_dC, hv_pos] at h1
          have hz'_eq : z' = C.dC (C.pos v) := by
            have := congrArg (opp h) hopp; rwa [opp_invol R, opp_invol R] at this
          rw [hz'_eq]; exact (C.dC_eq_iff _).mp ⟨C.pos v, rfl⟩)
        exact hinArc4_step_add _ _ _ ha hb
      change vtx (.inl (opp h z')) = vtx (.inl z)
      dsimp only [vtx]; rw [hdst_opp, hin_opp, ← hv_def, ← hj_def]
      have hmk_z' : ∀ (a : Fin 4), j + 1 = a → z' = opp h (inDart h v a) := fun a ha => by
        have : opp h z' = inDart h v a := by rw [← inDart_inDir R (opp h z'), hdst_opp, hin_opp, ha]
        have := congrArg (opp h) this; rwa [opp_invol R] at this
      have hvtx_congr : ∀ {a b : Fin 4},
          ((v = e ∧ a = 1) ↔ (v = e ∧ b = 1)) →
          ((v = q ∧ a = 3) ↔ (v = q ∧ b = 3)) →
          ((v = x ∧ (a = 2 ∨ a = 3)) ↔ (v = x ∧ (b = 2 ∨ b = 3))) →
          ((v = n ∧ ¬ isLeftDir n a = true ∧ a ≠ 2) ↔ (v = n ∧ ¬ isLeftDir n b = true ∧ b ≠ 2)) →
          isLeftDir v a = isLeftDir v b →
          (if v = e ∧ a = 1 then Sum.inr (0 : Fin 4)
           else if v = q ∧ a = 3 then Sum.inr 1
           else if v = x ∧ (a = 2 ∨ a = 3) then Sum.inr 2
           else if v = n ∧ ¬ isLeftDir n a = true ∧ a ≠ 2 then Sum.inr 3
           else Sum.inl (v, isLeftDir v a)) =
          (if v = e ∧ b = 1 then Sum.inr (0 : Fin 4)
           else if v = q ∧ b = 3 then Sum.inr 1
           else if v = x ∧ (b = 2 ∨ b = 3) then Sum.inr 2
           else if v = n ∧ ¬ isLeftDir n b = true ∧ b ≠ 2 then Sum.inr 3
           else Sum.inl (v, isLeftDir v b)) := by
        intro a b h1 h2 h3 h4 h5
        simp only [h1, h2, h3, h4, h5]
      by_cases hve : v = e
      · have hj_ne1 : j ≠ 1 := fun hj1 => hg2 (by
          have := hmk_z' 2 (by rw [hj1]; decide)
          rwa [hve, ← hg₁L_eq, hg₁R_eq] at this)
        have hj_ne0 : j + 1 ≠ 1 := fun hj0 => hc2 (by
          have := hmk_z' 1 hj0
          rw [hve, show inDart h e 1 = C.dC (k_e - 1) by rw [hdC_ke_m1]; rfl] at this
          rw [this]; exact (C.opp_dC_eq_iff _).mp ⟨k_e - 1, rfl⟩)
        have hne_q : v ≠ q := hve.symm ▸ hq_ne_e.symm
        have hne_x : v ≠ x := fun h' => hrun_ne ((C.pos_cyc k_e).symm.trans ((congrArg C.pos (hve.symm.trans h')).trans (C.pos_cyc k_x)))
        have hne_n : v ≠ n := hve.symm ▸ he_ne_n
        exact hvtx_congr ⟨fun h' => absurd h'.2 hj_ne0, fun h' => absurd h'.2 hj_ne1⟩
          ⟨fun h' => absurd h'.1 hne_q, fun h' => absurd h'.1 hne_q⟩
          ⟨fun h' => absurd h'.1 hne_x, fun h' => absurd h'.1 hne_x⟩
          ⟨fun h' => absurd h'.1 hne_n, fun h' => absurd h'.1 hne_n⟩ hstep_L
      · by_cases hvq : v = q
        · have hj_ne3 : j ≠ 3 := fun hj3 => hg1 (by
            have := hmk_z' 0 (by rw [hj3]; decide)
            rw [hvq, ← hg₁R_in, ← hg₁R_eq, opp_invol R] at this; exact this)
          have hj_ne2 : j + 1 ≠ 3 := fun hj2 => hc1 (by
            have := hmk_z' 3 hj2
            rw [hvq, show opp h (inDart h q 3) = C.dC k_q by
              rw [hdC_kq]; simp [inDart, opp]] at this
            rw [this]; exact (C.dC_eq_iff _).mp ⟨k_q, rfl⟩)
          have hne_x : v ≠ x := hvq.symm ▸ hq_ne_x
          have hne_n : v ≠ n := hvq.symm ▸ hq_ne_n
          exact hvtx_congr ⟨fun h' => absurd h'.1 hve, fun h' => absurd h'.1 hve⟩
            ⟨fun h' => absurd h'.2 hj_ne2, fun h' => absurd h'.2 hj_ne3⟩
            ⟨fun h' => absurd h'.1 hne_x, fun h' => absurd h'.1 hne_x⟩
            ⟨fun h' => absurd h'.1 hne_n, fun h' => absurd h'.1 hne_n⟩ hstep_L
        · by_cases hvx : v = x
          · have hj_ne3 : j ≠ 3 := fun hj3 => hg3 (by
              have := hmk_z' 0 (by rw [hj3]; decide)
              rw [hvx, ← hg₂R_in, ← hg₂R_eq, opp_invol R] at this; exact this)
            have hj_ne1 : j + 1 ≠ 2 := fun hj1 => hc2 (by
              have := hmk_z' 2 hj1
              rw [hvx, show inDart h x 2 = C.dC (k_x - 1) by rw [hdC_kx_m1]; rfl] at this
              rw [this]; exact (C.opp_dC_eq_iff _).mp ⟨k_x - 1, rfl⟩)
            have hiff : (j + 1 = 2 ∨ j + 1 = 3) ↔ (j = 2 ∨ j = 3) := by
              constructor
              · rintro (h' | h')
                · exact absurd h' hj_ne1
                · exact .inl (hfin_pred j 3 h')
              · rintro (h' | h')
                · exact .inr (by rw [h']; decide)
                · exact absurd h' hj_ne3
            have hne_n : v ≠ n := hvx.symm ▸ hx_ne_n
            exact hvtx_congr ⟨fun h' => absurd h'.1 hve, fun h' => absurd h'.1 hve⟩
              ⟨fun h' => absurd h'.1 hvq, fun h' => absurd h'.1 hvq⟩
              ⟨fun ⟨u, v'⟩ => ⟨u, hiff.mp v'⟩, fun ⟨u, v'⟩ => ⟨u, hiff.mpr v'⟩⟩
              ⟨fun h' => absurd h'.1 hne_n, fun h' => absurd h'.1 hne_n⟩ hstep_L
          · by_cases hvn : v = n
            · have hj_ne1 : j ≠ 1 := fun hj1 => hg4 (by
                have := hmk_z' 2 (by rw [hj1]; decide)
                rw [hvn, ← hg₂L_eq, hg₂R_eq] at this; exact this)
              have hj_ne2 : j + 1 ≠ 2 := fun hj2 => hj_ne1 (hfin_pred j 2 hj2)
              have hj_ne2' : j ≠ 2 := fun hj2 => hc2 (by
                have := hmk_z' 3 (by rw [hj2]; decide)
                rw [hvn, show inDart h n 3 = C.dC (k_n - 1) by rw [hdC_kn_m1]; rfl] at this
                rw [this]; exact (C.opp_dC_eq_iff _).mp ⟨k_n - 1, rfl⟩)
              have hLn : isLeftDir n (j + 1) = isLeftDir n j := by rw [← hvn, hstep_L, hvn]
              exact hvtx_congr ⟨fun h' => absurd h'.1 hve, fun h' => absurd h'.1 hve⟩
                ⟨fun h' => absurd h'.1 hvq, fun h' => absurd h'.1 hvq⟩
                ⟨fun h' => absurd h'.1 hvx, fun h' => absurd h'.1 hvx⟩
                ⟨fun ⟨u, l, _⟩ => ⟨u, hLn ▸ l, hj_ne2'⟩, fun ⟨u, l, _⟩ => ⟨u, hLn.symm ▸ l, hj_ne2⟩⟩ hstep_L
            · exact hvtx_congr ⟨fun h' => absurd h'.1 hve, fun h' => absurd h'.1 hve⟩
                ⟨fun h' => absurd h'.1 hvq, fun h' => absurd h'.1 hvq⟩
                ⟨fun h' => absurd h'.1 hvx, fun h' => absurd h'.1 hvx⟩
                ⟨fun h' => absurd h'.1 hvn, fun h' => absurd h'.1 hvn⟩ hstep_L
  -- `vtx` invariant for `σ'` on ALL of `D_cut`.
  have hvtx_normal : ∀ (z : Coord d N × Fin 4)
      (_ : ¬ (dst h z = e ∧ inDir z = 1))
      (_ : ¬ (dst h z = q ∧ inDir z = 3))
      (_ : ¬ (dst h z = x ∧ (inDir z = 2 ∨ inDir z = 3)))
      (_ : ¬ (dst h z = n ∧ ¬ isLeftDir n (inDir z) = true ∧ inDir z ≠ 2)),
      vtx (.inl z) = .inl (dst h z, isLeftDir (dst h z) (inDir z)) := by
    intro z h1 h2 h3 h4; dsimp only [vtx]
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
  have hvtx_inv : ∀ y : D_cut, vtx (σ' y) = vtx y := by
    rintro (z | ⟨k, b⟩ | ⟨j, b⟩)
    · exact hvtx_inl z
    · cases b
      · -- `C_L(k)`: `σ'(C_L(k)) = α'(φ'(C_L(k)))`
        change vtx (α_fun (φ_fun (.inr (.inl (k, false))))) = .inl (C.cyc k, true)
        by_cases h1 : k = k_e
        · rw [h1]
          have hφ_k : φ_fun (.inr (.inl (k_e, false))) = .inr (.inr (0, false)) := by
            dsimp only [φ_fun, cutPhiFun]; rw [ite_eq_left rfl]
          rw [hφ_k]; change vtx (.inl g₁L) = .inl (e, true)
          have hL : isLeftDir e 2 = true := by dsimp only [isLeftDir]; rw [hin_e, hout_e]; rfl
          rw [hg₁L_eq, hvtx_normal _
            (by rw [dst_inDart R, inDir_inDart]; rintro ⟨_, h'⟩; exact (by decide : (2 : Fin 4) ≠ 1) h')
            (by rw [dst_inDart R, inDir_inDart]; rintro ⟨h', _⟩; exact hq_ne_e h'.symm)
            (by rw [dst_inDart R, inDir_inDart]; rintro ⟨h', _⟩
                exact hrun_ne ((C.pos_cyc k_e).symm.trans ((congrArg C.pos h').trans (C.pos_cyc k_x))))
            (by rw [dst_inDart R, inDir_inDart]; rintro ⟨h', _⟩; exact he_ne_n h'),
            dst_inDart R, inDir_inDart, hL]
        · by_cases h2 : k = k_x
          · rw [h2]
            have hφ_k : φ_fun (.inr (.inl (k_x, false))) = .inr (.inr (1, true)) := by
              dsimp only [φ_fun, cutPhiFun]; rw [ite_eq_right hrun_ne.symm, ite_eq_left rfl]
            rw [hφ_k]; change vtx (.inl g₂R) = .inl (x, true)
            have hL : isLeftDir x 0 = true := by dsimp only [isLeftDir]; rw [hin_x, hout_x]; rfl
            rw [hg₂R_in, hvtx_normal _
              (by rw [dst_inDart R, inDir_inDart]; rintro ⟨h', _⟩
                  exact hrun_ne ((C.pos_cyc k_e).symm.trans ((congrArg C.pos h'.symm).trans (C.pos_cyc k_x))))
              (by rw [dst_inDart R, inDir_inDart]; rintro ⟨h', _⟩; exact hq_ne_x h'.symm)
              (by rw [dst_inDart R, inDir_inDart]; rintro ⟨_, h'⟩; exact (by decide : ¬ ((0 : Fin 4) = 2 ∨ (0 : Fin 4) = 3)) h')
              (by rw [dst_inDart R, inDir_inDart]; rintro ⟨h', _⟩; exact hx_ne_n h'),
              dst_inDart R, inDir_inDart, hL]
          · have hφ_k : φ_fun (.inr (.inl (k, false))) = .inr (.inl (k - 1, false)) := by
              dsimp only [φ_fun, cutPhiFun]; rw [ite_eq_right h1, ite_eq_right h2]
            have hα_k : α_fun (.inr (.inl (k - 1, false))) = .inl (C.dC (k - 1)) := rfl
            rw [hφ_k, hα_k]
            have hk_eq : k = C.pos (C.cyc k) := (C.pos_cyc k).symm
            have hd_dst : dst h (C.dC (k - 1)) = C.cyc k := by rw [C.dst_dC, sub_add_cancel]
            have hL : isLeftDir (C.cyc k) (inDir (C.dC (k - 1))) = true := by
              dsimp only [isLeftDir]; rw [← hk_eq]
              exact hinArc4_self _ _ (by rw [hk_eq]; exact hin_ne_out (C.cyc k))
            rw [hvtx_normal _
              (fun he1 => h1 (hk_eq.trans ((congrArg C.pos (hd_dst.symm.trans he1.1)).trans (C.pos_cyc k_e))))
              (fun hq1 => by
                have hq_eq : k - 1 = C.pos q - 1 := by rw [hk_eq, ← hd_dst, hq1.1]
                have hj3 := hq1.2; rw [hq_eq] at hj3
                rcases hin_q_cases with h' | h' <;> rw [h'] at hj3
                · exact (by decide : (1 : Fin 4) ≠ 3) hj3
                · exact (by decide : (2 : Fin 4) ≠ 3) hj3)
              (fun hx1 => h2 (hk_eq.trans ((congrArg C.pos (hd_dst.symm.trans hx1.1)).trans (C.pos_cyc k_x))))
              (fun hn1 => by
                have hvn : C.cyc k = n := hd_dst.symm.trans hn1.1
                rw [← hvn] at hn1; exact hn1.2.1 hL),
              hd_dst, hL]
      · -- `C_R(k)`
        change vtx (α_fun (φ_fun (.inr (.inl (k, true))))) = .inl (C.cyc (k + 1), false)
        by_cases h1 : k + 1 = k_q
        · have hφ_k : φ_fun (.inr (.inl (k, true))) = .inr (.inr (0, true)) := by
            dsimp only [φ_fun, cutPhiFun]; rw [ite_eq_left h1]
          rw [hφ_k]; change vtx (.inl g₁R) = .inl (C.cyc (k + 1), false)
          have hR : isLeftDir q 0 = false := by
            dsimp only [isLeftDir]; rw [hout_q]
            rcases hin_q_cases with h' | h' <;> rw [h'] <;> rfl
          rw [hg₁R_in, hvtx_normal _
            (by rw [dst_inDart R, inDir_inDart]; rintro ⟨h', _⟩; exact hq_ne_e h')
            (by rw [dst_inDart R, inDir_inDart]; rintro ⟨_, h'⟩; exact (by decide : (0 : Fin 4) ≠ 3) h')
            (by rw [dst_inDart R, inDir_inDart]; rintro ⟨h', _⟩; exact hq_ne_x h')
            (by rw [dst_inDart R, inDir_inDart]; rintro ⟨h', _⟩; exact hq_ne_n h'),
            dst_inDart R, inDir_inDart, hR, h1, show C.cyc k_q = q from C.cyc_pos q]
        · by_cases h2 : k + 1 = k_n
          · have hφ_k : φ_fun (.inr (.inl (k, true))) = .inr (.inr (1, false)) := by
              dsimp only [φ_fun, cutPhiFun]; rw [ite_eq_right h1, ite_eq_left h2]
            rw [hφ_k]; change vtx (.inl g₂L) = .inl (C.cyc (k + 1), false)
            have hR : isLeftDir n 2 = false := by
              dsimp only [isLeftDir]; rw [hin_n]
              rcases hout_n_cases with h' | h' <;> rw [h'] <;> rfl
            rw [hg₂L_eq, hvtx_normal _
              (by rw [dst_inDart R, inDir_inDart]; rintro ⟨h', _⟩; exact he_ne_n h'.symm)
              (by rw [dst_inDart R, inDir_inDart]; rintro ⟨h', _⟩; exact hq_ne_n h'.symm)
              (by rw [dst_inDart R, inDir_inDart]; rintro ⟨h', _⟩; exact hx_ne_n h'.symm)
              (by rw [dst_inDart R, inDir_inDart]; rintro ⟨_, _, h'⟩; exact h' rfl),
              dst_inDart R, inDir_inDart, hR, h2, show C.cyc k_n = n from C.cyc_pos n]
          · have hφ_k : φ_fun (.inr (.inl (k, true))) = .inr (.inl (k + 1, true)) := by
              dsimp only [φ_fun, cutPhiFun]; rw [ite_eq_right h1, ite_eq_right h2]
            have hα_k : α_fun (.inr (.inl (k + 1, true))) = .inl (opp h (C.dC (k + 1))) := rfl
            rw [hφ_k, hα_k]
            have hk_eq : k + 1 = C.pos (C.cyc (k + 1)) := (C.pos_cyc (k + 1)).symm
            have hd_dst : dst h (opp h (C.dC (k + 1))) = C.cyc (k + 1) := by
              rw [dst_eq_src_opp R, opp_invol R, C.src_dC]
            have hR : isLeftDir (C.cyc (k + 1)) (inDir (opp h (C.dC (k + 1)))) = false := by
              dsimp only [isLeftDir]; rw [← hk_eq]; exact hinArc4_end _ _
            rw [hvtx_normal _
              (fun he1 => by
                have he_eq : k + 1 = C.pos e := hk_eq.trans (congrArg C.pos (hd_dst.symm.trans he1.1))
                have hj1 := he1.2; rw [he_eq, hout_e] at hj1; exact (by decide : (0 : Fin 4) ≠ 1) hj1)
              (fun hq1 => h1 (hk_eq.trans (congrArg C.pos (hd_dst.symm.trans hq1.1))))
              (fun hx1 => by
                have hx_eq : k + 1 = C.pos x := hk_eq.trans (congrArg C.pos (hd_dst.symm.trans hx1.1))
                have hj := hx1.2; rw [hx_eq, hout_x] at hj
                exact (by decide : ¬ ((1 : Fin 4) = 2 ∨ (1 : Fin 4) = 3)) hj)
              (fun hn1 => h2 (hk_eq.trans (congrArg C.pos (hd_dst.symm.trans hn1.1)))),
              hd_dst, hR]
    · -- `G₁_L, G₁_R, G₂_L, G₂_R`
      fin_cases j <;> cases b
      · change vtx (.inl (opp h (C.dC k_q))) = .inr 1
        dsimp only [vtx]
        rw [show opp h (C.dC k_q) = inDart h q 3 by
            rw [hdC_kq]; simp [opp, inDart, east_west R],
          dst_inDart R, inDir_inDart,
          ite_eq_right (fun h' => hq_ne_e h'.1), ite_eq_left ⟨rfl, rfl⟩]
      · change vtx (.inl (C.dC (k_e - 1))) = .inr 0
        dsimp only [vtx]
        rw [hdC_ke_m1, show (q, (1 : Fin 4)) = inDart h e 1 by simp [inDart, q],
          dst_inDart R, inDir_inDart, ite_eq_left ⟨rfl, rfl⟩]
      · change vtx (.inl (C.dC (k_x - 1))) = .inr 2
        dsimp only [vtx]
        rw [hdC_kx_m1, show (north h (west x), (0 : Fin 4)) = inDart h x 2 by simp [inDart],
          dst_inDart R, inDir_inDart,
          ite_eq_right (fun h' => hrun_ne ((C.pos_cyc k_e).symm.trans ((congrArg C.pos h'.1.symm).trans (C.pos_cyc k_x)))),
          ite_eq_right (fun h' => hq_ne_x h'.1.symm), ite_eq_left ⟨rfl, .inl rfl⟩]
      · change vtx (.inl (opp h (C.dC k_n))) = .inr 3
        dsimp only [vtx]
        have hdst : dst h (opp h (C.dC k_n)) = n := by
          rw [dst_eq_src_opp R, opp_invol R, C.src_dC]; exact C.cyc_pos n
        have hnotL : ¬ isLeftDir n (inDir (opp h (C.dC k_n))) = true := by
          dsimp only [isLeftDir]; rw [show k_n = C.pos n from rfl, hinArc4_end]; decide
        have hne2 : inDir (opp h (C.dC k_n)) ≠ 2 := by
          rcases hout_n_cases with h' | h' <;> rw [show k_n = C.pos n from rfl, h'] <;> decide
        rw [hdst, ite_eq_right (fun h' => he_ne_n h'.1.symm), ite_eq_right (fun h' => hq_ne_n h'.1.symm),
          ite_eq_right (fun h' => hx_ne_n h'.1.symm), ite_eq_left ⟨rfl, hnotL, hne2⟩]
  have hvtx_sc : ∀ y z : D_cut, σ'.SameCycle y z → vtx y = vtx z := by
    intro y z ⟨m, hm⟩
    have hnat : ∀ (t : ℕ) w, vtx ((σ' ^ t) w) = vtx w := fun t => by
      induction t with
      | zero => intro w; rfl
      | succ t ih => intro w; rw [pow_succ', Perm.mul_apply, hvtx_inv, ih]
    match m with
    | Int.ofNat t => rw [← hm]; exact (hnat t y).symm
    | Int.negSucc t =>
      have hinv : (σ' ^ (t + 1)) z = y := by
        have := congrArg (σ' ^ (t + 1)) hm
        simp only [zpow_negSucc, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at this
        exact this.symm
      rw [← hinv]; exact hnat (t + 1) z
  have hcyc_σ : 2 * (d * N) + 4 ≤ TorusMap.cyc σ' := by
    let g : Quotient (sameCycleSetoid σ') → (Coord d N × Bool) ⊕ Fin 4 := Quotient.lift vtx hvtx_sc
    have hsurj : Function.Surjective g := by
      rintro (⟨v, b⟩ | j)
      · cases b
        · exact ⟨Quotient.mk _ (.inr (.inl (C.pos v - 1, true))), by
            change vtx (.inr (.inl (C.pos v - 1, true))) = _; simp [vtx, C.cyc_pos]⟩
        · exact ⟨Quotient.mk _ (.inr (.inl (C.pos v, false))), by
            change vtx (.inr (.inl (C.pos v, false))) = _; simp [vtx, C.cyc_pos]⟩
      · fin_cases j
        · exact ⟨Quotient.mk _ (.inr (.inr (0, true))), rfl⟩
        · exact ⟨Quotient.mk _ (.inr (.inr (0, false))), rfl⟩
        · exact ⟨Quotient.mk _ (.inr (.inr (1, false))), rfl⟩
        · exact ⟨Quotient.mk _ (.inr (.inr (1, true))), rfl⟩
    have hle := Fintype.card_le_of_surjective g hsurj
    have hcard_rhs : Fintype.card ((Coord d N × Bool) ⊕ Fin 4) = 2 * (d * N) + 4 := by
      simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
    simpa [TorusMap.cyc, hcard_rhs] using hle
  -- **Euler inequality** ⇒ `2 ≤ numOrbits σ' α'`.
  have heuler := TorusMap.euler_ineq σ' α'
  rw [hphi_eq, hcard_D] at heuler
  have hnum_ge : 2 ≤ TorusMap.numOrbits σ' α' := by omega
  -- **Two faces `F_in`, `F_out`** cover every dart in `D_cut`, hence are in distinct orbits!
  let F_in : D_cut := .inr (.inr (0, false))
  let F_out : D_cut := .inr (.inr (0, true))
  have horb_CL : ∀ k : ZMod (d * N),
      (orbitSetoid σ' α').r (.inr (.inl (k, false))) (if inArc k_e k_x k then F_in else F_out) :=
    cut_horb_CL k_e k_x k_q k_n hrun_ne hkq_ne_kn α' hα_invol
  have horb_CR : ∀ k : ZMod (d * N),
      (orbitSetoid σ' α').r (.inr (.inl (k, true))) (if inArc k_q k_n k then F_in else F_out) :=
    cut_horb_CR k_e k_x k_q k_n hrun_ne hkq_ne_kn α' hα_invol
  have horb_G2L : (orbitSetoid σ' α').r (.inr (.inr (1, false))) F_in := by
    have hφ : φ' (.inr (.inr (1, false))) = .inr (.inl (k_x - 1, false)) := rfl
    have hcl := horb_CL (k_x - 1)
    rw [inArc_pred_end hrun_ne, ite_eq_left rfl] at hcl
    exact Relation.EqvGen.trans _ _ _ (sameCycle_orbit_phi (hphi_eq ▸ ⟨1, by simpa using hφ⟩)) hcl
  have horb_G2R : (orbitSetoid σ' α').r (.inr (.inr (1, true))) F_out := by
    have hφ : φ' (.inr (.inr (1, true))) = .inr (.inl (k_n, true)) := rfl
    have hcr := horb_CR k_n
    rw [inArc_end, ite_eq_right Bool.false_ne_true] at hcr
    exact Relation.EqvGen.trans _ _ _ (sameCycle_orbit_phi (hphi_eq ▸ ⟨1, by simpa using hφ⟩)) hcr
  have horb_inr : ∀ y : (ZMod (d * N) × Bool) ⊕ (Fin 2 × Bool),
      (orbitSetoid σ' α').r (.inr y) F_in ∨ (orbitSetoid σ' α').r (.inr y) F_out := by
    rintro (⟨k, b⟩ | ⟨j, b⟩)
    · cases b
      · have h := horb_CL k; split_ifs at h; exact .inl h; exact .inr h
      · have h := horb_CR k; split_ifs at h; exact .inl h; exact .inr h
    · fin_cases j <;> cases b
      · exact .inl (Relation.EqvGen.refl _)
      · exact .inr (Relation.EqvGen.refl _)
      · exact .inl horb_G2L
      · exact .inr horb_G2R
  have horb_all : ∀ y : D_cut,
      (orbitSetoid σ' α').r y F_in ∨ (orbitSetoid σ' α').r y F_out := by
    rintro (z | y)
    · -- Walk `σ'` at most 4 steps around `v = dst h z` until hitting an `.inr` dart!
      have hreach : ∀ (m : ℕ) (w : Coord d N × Fin 4),
          (inDir (C.dC (C.pos (dst h w) - 1)) - inDir w - 1).val ≤ m →
          ∃ y', (orbitSetoid σ' α').r (.inl w) (.inr y') := by
        intro m; induction m with
        | zero =>
          intro w hm
          have hσ_eq : σ' (.inl w) = α_fun (.inl (w.1, w.2 + 1)) := rfl
          have hw_eq : (w.1, w.2 + 1) = opp h (C.dC (C.pos (dst h w) - 1)) := by
            have h0 : (inDir (C.dC (C.pos (dst h w) - 1)) - inDir w - 1) = 0 :=
              Fin.ext (Nat.eq_zero_of_le_zero hm)
            have h1 : inDir (opp h (w.1, w.2 + 1)) = inDir (C.dC (C.pos (dst h w) - 1)) := by
              rw [inDir_opp_phi]
              have hfin : ∀ a b : Fin 4, b - a - 1 = 0 → a + 1 = b := by decide
              exact hfin _ _ h0
            have h2 : opp h (w.1, w.2 + 1) = C.dC (C.pos (dst h w) - 1) := by
              rw [← inDart_inDir R (opp h (w.1, w.2 + 1)), ← inDart_inDir R (C.dC (C.pos (dst h w) - 1)),
                dst_eq_src_opp R, opp_invol R, show src h (w.1, w.2 + 1) = dst h w from rfl,
                C.dst_dC, show C.pos (dst h w) - 1 + 1 = C.pos (dst h w) by ring, C.cyc_pos, h1]
            have := congrArg (opp h) h2; rwa [opp_invol R] at this
          have hstep : (orbitSetoid σ' α').r (.inl w) (α_fun (.inl (w.1, w.2 + 1))) :=
            Relation.EqvGen.rel _ _ (.inl rfl)
          rw [hw_eq] at hstep
          have h1 : ¬ C.nxt (src h (opp h (C.dC (C.pos (dst h w) - 1)))) =
              dst h (opp h (C.dC (C.pos (dst h w) - 1))) := by
            intro hbad; obtain ⟨k', hk'⟩ := (C.dC_eq_iff _).mpr hbad
            exact C.dC_not_opp_dC k' _ hk'.symm
          have h2 : C.prv (src h (opp h (C.dC (C.pos (dst h w) - 1)))) =
              dst h (opp h (C.dC (C.pos (dst h w) - 1))) :=
            (C.opp_dC_eq_iff _).mp ⟨_, rfl⟩
          dsimp only [α_fun, cutAlphaFun] at hstep; rw [ite_eq_right h1, ite_eq_left h2] at hstep
          exact ⟨_, hstep⟩
        | succ m ih =>
          intro w hm
          have hstep : (orbitSetoid σ' α').r (.inl w) (α_fun (.inl (w.1, w.2 + 1))) :=
            Relation.EqvGen.rel _ _ (.inl rfl)
          dsimp only [α_fun, cutAlphaFun] at hstep
          split_ifs at hstep with hc1 hc2 hg1 hg2 hg3 hg4
          · exact ⟨_, hstep⟩
          · exact ⟨_, hstep⟩
          · exact ⟨_, hstep⟩
          · exact ⟨_, hstep⟩
          · exact ⟨_, hstep⟩
          · exact ⟨_, hstep⟩
          · set w' := opp h (w.1, w.2 + 1)
            have hdst : dst h w' = dst h w := by rw [dst_eq_src_opp R, opp_invol R]; rfl
            have hin : inDir w' = inDir w + 1 := inDir_opp_phi w
            have hne0 : (inDir (C.dC (C.pos (dst h w) - 1)) - inDir w - 1).val ≠ 0 := fun h0 => by
              have hz : inDir (C.dC (C.pos (dst h w) - 1)) = inDir w + 1 := by
                have hfin : ∀ a b : Fin 4, b - a - 1 = 0 → b = a + 1 := by decide
                exact hfin _ _ (Fin.ext h0)
              have hw_eq : (w.1, w.2 + 1) = opp h (C.dC (C.pos (dst h w) - 1)) := by
                have : w' = C.dC (C.pos (dst h w) - 1) := by
                  rw [← inDart_inDir R w', ← inDart_inDir R (C.dC (C.pos (dst h w) - 1)),
                    hdst, hin, hz, C.dst_dC, show C.pos (dst h w) - 1 + 1 = C.pos (dst h w) by ring, C.cyc_pos]
                have := congrArg (opp h) this; rwa [opp_invol R] at this
              exact hc2 (by rw [hw_eq]; exact (C.opp_dC_eq_iff _).mp ⟨_, rfl⟩)
            have hdec : (inDir (C.dC (C.pos (dst h w') - 1)) - inDir w' - 1).val ≤ m := by
              rw [hdst, hin]
              have hval1 : ∀ a b : Fin 4, a - (b + 1) - 1 = (a - b - 1) - 1 := by decide
              have hsub1 : ∀ c : Fin 4, c.val ≠ 0 → (c - 1).val = c.val - 1 := by decide
              rw [hval1, hsub1 _ hne0]; omega
            obtain ⟨y', hy'⟩ := ih w' hdec
            exact ⟨y', Relation.EqvGen.trans _ _ _ hstep hy'⟩
      obtain ⟨y', hy'⟩ := hreach 3 z (by have := (inDir (C.dC (C.pos (dst h z) - 1)) - inDir z - 1).isLt; omega)
      rcases horb_inr y' with h1 | h2
      · exact .inl (Relation.EqvGen.trans _ _ _ hy' h1)
      · exact .inr (Relation.EqvGen.trans _ _ _ hy' h2)
    · exact horb_inr y
  -- **`F_in` and `F_out` lie in DISTINCT orbits!**
  have hFin_ne_Fout : ¬ (orbitSetoid σ' α').r F_in F_out := by
    intro hsame
    have hall_in : ∀ y : D_cut, (orbitSetoid σ' α').r y F_in := fun y => by
      rcases horb_all y with h1 | h2
      · exact h1
      · exact Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.symm _ _ hsame)
    have hsub : Subsingleton (Quotient (orbitSetoid σ' α')) := ⟨fun a b => by
      induction a using Quotient.inductionOn with
      | _ u => induction b using Quotient.inductionOn with
        | _ v => exact Quotient.sound (Relation.EqvGen.trans _ _ _ (hall_in u) (Relation.EqvGen.symm _ _ (hall_in v)))⟩
    have hle1 : TorusMap.numOrbits σ' α' ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  -- **Helper**: `inArc k_e k_x k = true` implies `C.nxt (C.cyc k) = east (C.cyc k)` and
  -- `C.prv (C.cyc k) = if k = k_e then south else west`.
  have hrun_nxt : ∀ k : ZMod (d * N), inArc k_e k_x k = true → C.nxt (C.cyc k) = east (C.cyc k) := by
    intro k hk
    have hs : (k - k_e).val < ℓ := of_decide_eq_true hk
    have heq : k = k_e + ((k - k_e).val : ZMod (d * N)) := by rw [ZMod.natCast_zmod_val]; ring
    have h1 := hrun (k - k_e).val hs
    rw [show k_e + ((k - k_e).val : ZMod (d * N)) = k by rw [ZMod.natCast_zmod_val]; ring] at h1
    unfold nxt; rw [C.pos_cyc]; exact h1
  have hrun_prv : ∀ k : ZMod (d * N), inArc k_e k_x k = true →
      C.prv (C.cyc k) = south h (C.cyc k) ∨ C.prv (C.cyc k) = west (C.cyc k) := by
    intro k hk
    by_cases hke : k = k_e
    · left; rw [hke]; exact he_in
    · right
      have hs_pos : 0 < (k - k_e).val :=
        Nat.pos_of_ne_zero (fun h0 => hke (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)))
      have hs_lt : (k - k_e).val < ℓ := of_decide_eq_true hk
      have hr := hrun ((k - k_e).val - 1) (by omega)
      have hidx : k_e + (((k - k_e).val - 1 : ℕ) : ZMod (d * N)) + 1 = k := by
        rw [add_assoc, show (((k - k_e).val - 1 : ℕ) : ZMod (d * N)) + 1 =
            (((k - k_e).val - 1 + 1 : ℕ) : ZMod (d * N)) by push_cast; rfl,
          show (k - k_e).val - 1 + 1 = (k - k_e).val by omega, ZMod.natCast_zmod_val]; ring
      rw [hidx] at hr
      have := congrArg west hr; rw [west_east R] at this
      unfold prv; rw [C.pos_cyc]
      have hsub : k - 1 = k_e + (((k - k_e).val - 1 : ℕ) : ZMod (d * N)) := by
        linear_combination -hidx
      rw [hsub]; exact this.symm
  -- **Key consequence of `hFin_ne_Fout`:** no unused horizontal rail `w = (p, 2)` lies in `F_in`!
  have hno_gap_in_Fin : ∀ p : Coord d N, (p, (2 : Fin 4)) ≠ g₁R → (p, (2 : Fin 4)) ≠ g₂R →
      (orbitSetoid σ' α').r (.inl (p, 2)) F_in → C.used p (east p) := by
    intro p hne1 hne2 horb
    by_contra hgap
    set w : Coord d N × Fin 4 := (p, 2)
    have hα_w : α' (.inl w) = .inl (opp h w) := by
      have hnu : ¬ C.used (src h w) (dst h w) := by simpa [w, src, dst, C.used_symm] using hgap
      have hc1 : ¬ C.nxt (src h w) = dst h w := fun h' => hnu (.inl h')
      have hc2 : ¬ C.prv (src h w) = dst h w := fun h' => hnu (.inr h')
      change α_fun (.inl w) = _; dsimp only [α_fun, cutAlphaFun]
      rw [ite_eq_right hc1, ite_eq_right hc2,
        ite_eq_right (fun he => (by decide : (2 : Fin 4) ≠ 0) (congrArg Prod.snd he)),
        ite_eq_right hne1,
        ite_eq_right (fun he => (by decide : (2 : Fin 4) ≠ 0) (congrArg Prod.snd he)),
        ite_eq_right hne2]
    have horb_opp : (orbitSetoid σ' α').r (.inl (opp h w)) F_in :=
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hα_w ▸ Relation.EqvGen.rel _ _ (.inr rfl))) horb
    have horb_CL_imp : ∀ k : ZMod (d * N), (orbitSetoid σ' α').r (.inr (.inl (k, false))) F_in →
        inArc k_e k_x k = true := fun k hk => by
      have h1 := horb_CL k
      by_contra hfalse; simp only [Bool.not_eq_true] at hfalse
      rw [hfalse, ite_eq_right Bool.false_ne_true] at h1
      exact hFin_ne_Fout (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hk) h1)
    -- `p` has a vertical edge (exit or entry).
    have hp_vert : C.nxt p = south h p ∨ C.nxt p = north h p ∨
        C.prv p = north h p ∨ C.prv p = south h p := by
      have h1 := C.step_adj (C.pos p); rw [C.cyc_pos] at h1
      have h2 := C.step_adj (C.pos p - 1)
      rw [show C.pos p - 1 + 1 = C.pos p by ring, C.cyc_pos] at h2
      rcases h1 with h1 | h1 | h1 | h1
      · exact absurd (.inl h1) hgap
      · rcases h2 with h2 | h2 | h2 | h2
        · have : C.prv p = west p := by
            have := congrArg west h2; rw [west_east R] at this; exact this.symm
          exact absurd (h1.trans this.symm) (C.nxt_ne_prv p)
        · have : C.prv p = east p := by
            have := congrArg east h2; rw [east_west R] at this; exact this.symm
          exact absurd (.inr this) hgap
        · exact .inr (.inr (.inl (by have := congrArg (north h) h2; rw [north_south R] at this; exact this.symm)))
        · exact .inr (.inr (.inr (by have := congrArg (south h) h2; rw [south_north R] at this; exact this.symm)))
      · exact .inl h1
      · exact .inr (.inl h1)
    rcases hp_vert with hpS | hpN | hpiN | hpiS
    · -- Case 1: `p` leaves `south` ⇒ `σ' (.inl w) = C_L(C.pos p)` ∈ `F_in`, contradiction!
      have hσ : σ' (.inl w) = .inr (.inl (C.pos p, false)) := by
        change α_fun (.inl (p, 3)) = _; dsimp only [α_fun, cutAlphaFun]
        have hc1 : C.nxt (src h (p, 3)) = dst h (p, 3) := by simpa [src, dst] using hpS
        rw [ite_eq_left hc1]; rfl
      have harc := horb_CL_imp (C.pos p)
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl hσ.symm))) horb)
      have := hrun_nxt (C.pos p) harc; rw [C.cyc_pos, hpS] at this
      exact (C.four_distinct p).2.1 this.symm
    · -- Case 2: `p` leaves `north` ⇒ `east p` enters `south` ⇒ `σ'⁻¹` connects `opp w` to `C_L(C.pos (east p))`!
      have hep_in : C.prv (east p) = south h (east p) := C.gap_dir_agree_up hgap hpN
      have hσ1 : σ' (.inr (.inl (C.pos (east p), false))) = .inl (p, 1) := by
        have hne_e : C.pos (east p) ≠ k_e := fun heq => by
          have : east p = e := by rw [← C.cyc_pos (east p), heq]
          have hp_eq : p = q := by have := congrArg west this; rwa [west_east R] at this
          exact hne1 (Prod.ext hp_eq rfl)
        have hne_x : C.pos (east p) ≠ k_x := fun heq => by
          have : east p = x := by rw [← C.cyc_pos (east p), heq]
          rw [this, hx_in] at hep_in; exact (C.four_distinct x).2.2.2.1 hep_in
        change α_fun (φ_fun (.inr (.inl (C.pos (east p), false)))) = _
        dsimp only [φ_fun, cutPhiFun]; rw [ite_eq_right hne_e, ite_eq_right hne_x]
        dsimp only [α_fun, cutAlphaFun]
        have hdC_eq : C.dC (C.pos (east p) - 1) = (p, 1) := by
          have h1 : C.cyc (C.pos (east p) - 1) = south h (east p) := hep_in
          have h2 : C.cyc (C.pos (east p) - 1 + 1) = east p := by simp [C.cyc_pos]
          have fd := C.four_distinct (south h (east p))
          have hne_e' : east p ≠ east (south h (east p)) := by
            conv_lhs => rw [show east p = north h (south h (east p)) from (north_south R _).symm]
            exact fd.2.2.1.symm
          have hne_w' : east p ≠ west (south h (east p)) := by
            conv_lhs => rw [show east p = north h (south h (east p)) from (north_south R _).symm]
            exact fd.2.2.2.2.1.symm
          have hne_s' : east p ≠ south h (south h (east p)) := by
            conv_lhs => rw [show east p = north h (south h (east p)) from (north_south R _).symm]
            exact fd.2.2.2.2.2
          unfold dC; dsimp only
          rw [h1, h2, ite_eq_right hne_e', ite_eq_right hne_w', ite_eq_right hne_s',
            north_south R, west_east R]
        rw [hdC_eq]
      have hσ2 : σ' (.inl (p, 1)) = .inl (opp h w) := by
        change α_fun (.inl (p, 2)) = _; exact hα_w
      have hcl_in : (orbitSetoid σ' α').r (.inr (.inl (C.pos (east p), false))) F_in :=
        Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl hσ1.symm))
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl hσ2.symm)) horb_opp)
      have harc := horb_CL_imp (C.pos (east p)) hcl_in
      rcases hrun_prv (C.pos (east p)) harc with hke | hkw
      · rw [C.cyc_pos] at hke
        have : east p = e := by
          by_contra hne_e'
          have hk_ne : C.pos (east p) ≠ k_e := fun he => hne_e' (by rw [← C.cyc_pos (east p), he])
          have hs_pos : 0 < (C.pos (east p) - k_e).val :=
            Nat.pos_of_ne_zero (fun h0 => hk_ne (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)))
          have hs_lt : (C.pos (east p) - k_e).val < ℓ := of_decide_eq_true harc
          have hr := hrun ((C.pos (east p) - k_e).val - 1) (by omega)
          have hidx : k_e + (((C.pos (east p) - k_e).val - 1 : ℕ) : ZMod (d * N)) + 1 = C.pos (east p) := by
            rw [add_assoc, show (((C.pos (east p) - k_e).val - 1 : ℕ) : ZMod (d * N)) + 1 =
                (((C.pos (east p) - k_e).val - 1 + 1 : ℕ) : ZMod (d * N)) by push_cast; rfl,
              show (C.pos (east p) - k_e).val - 1 + 1 = (C.pos (east p) - k_e).val by omega,
              ZMod.natCast_zmod_val]; ring
          rw [hidx, C.cyc_pos] at hr
          have : C.prv (east p) = west (east p) := by
            have hw := congrArg west hr; rw [west_east R, west_east R] at hw
            unfold prv
            have hsub : C.pos (east p) - 1 = k_e + (((C.pos (east p) - k_e).val - 1 : ℕ) : ZMod (d * N)) := by
              linear_combination -hidx
            rw [hsub, west_east R]; exact hw.symm
          exact (C.four_distinct (east p)).2.2.2.1 (this.symm.trans hep_in)
        have hp_eq : p = q := by have := congrArg west this; rwa [west_east R] at this
        exact hne1 (Prod.ext hp_eq rfl)
      · rw [C.cyc_pos, hep_in] at hkw; exact (C.four_distinct (east p)).2.2.2.1 hkw.symm
    · -- Case 3: `p` enters `north` ⇒ `σ' (C_L(C.pos p)) = (north p, 3) → w`!
      have hσ1 : σ' (.inr (.inl (C.pos p, false))) = .inl (north h p, 3) := by
        have hne_e : C.pos p ≠ k_e := fun heq => by
          have : p = e := by rw [← C.cyc_pos p, heq]
          rw [this, he_in] at hpiN; exact (C.four_distinct e).2.2.2.2.2 hpiN.symm
        have hne_x : C.pos p ≠ k_x := fun heq => by
          have : p = x := by rw [← C.cyc_pos p, heq]
          rw [this, hx_in] at hpiN; exact (C.four_distinct x).2.2.2.2.1 hpiN
        change α_fun (φ_fun (.inr (.inl (C.pos p, false)))) = _
        dsimp only [φ_fun, cutPhiFun]; rw [ite_eq_right hne_e, ite_eq_right hne_x]
        dsimp only [α_fun, cutAlphaFun]
        have hdC_eq : C.dC (C.pos p - 1) = (north h p, 3) := by
          have h1 : C.cyc (C.pos p - 1) = north h p := hpiN
          have h2 : C.cyc (C.pos p - 1 + 1) = p := by simp [C.cyc_pos]
          have fd := C.four_distinct (north h p)
          have hne_e' : p ≠ east (north h p) := by
            conv_lhs => rw [show p = south h (north h p) from (south_north R p).symm]
            exact fd.2.1.symm
          have hne_w' : p ≠ west (north h p) := by
            conv_lhs => rw [show p = south h (north h p) from (south_north R p).symm]
            exact fd.2.2.2.1.symm
          unfold dC; dsimp only
          rw [h1, h2, ite_eq_right hne_e', ite_eq_right hne_w', ite_eq_left (south_north R p).symm]
        rw [hdC_eq]
      have hσ2 : σ' (.inl (north h p, 3)) = .inl w := by
        have hnu : ¬ C.used (src h (north h p, 0)) (dst h (north h p, 0)) := by
          simpa [src, dst, south_north R, east_south R] using hgap
        have hc1 : ¬ C.nxt (src h (north h p, 0)) = dst h (north h p, 0) := fun h' => hnu (.inl h')
        have hc2 : ¬ C.prv (src h (north h p, 0)) = dst h (north h p, 0) := fun h' => hnu (.inr h')
        have ho_eq : opp h (north h p, 0) = w := by simp [opp, south_north R, w]
        have hne_g1L : (north h p, (0 : Fin 4)) ≠ g₁L := fun he =>
          hne1 (by rw [← ho_eq, he, hg₁R_eq])
        have hne_g2L : (north h p, (0 : Fin 4)) ≠ g₂L := fun he =>
          hne2 (by rw [← ho_eq, he, hg₂R_eq])
        change α_fun (.inl (north h p, 0)) = _; dsimp only [α_fun, cutAlphaFun]
        rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hne_g1L,
          ite_eq_right (fun he => (by decide : (0 : Fin 4) ≠ 2) (congrArg Prod.snd he)),
          ite_eq_right hne_g2L,
          ite_eq_right (fun he => (by decide : (0 : Fin 4) ≠ 2) (congrArg Prod.snd he)), ho_eq]
      have hcl_in : (orbitSetoid σ' α').r (.inr (.inl (C.pos p, false))) F_in :=
        Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl hσ1.symm))
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl hσ2.symm)) horb)
      have harc := horb_CL_imp (C.pos p) hcl_in
      rcases hrun_prv (C.pos p) harc with h1 | h1
      · rw [C.cyc_pos, hpiN] at h1; exact (C.four_distinct p).2.2.2.2.2 h1
      · rw [C.cyc_pos, hpiN] at h1; exact (C.four_distinct p).2.2.2.2.1 h1.symm
    · -- Case 4: `p` enters `south` ⇒ `east p` leaves `north` ⇒ `σ' (.inl (opp w)) = C_L(C.pos (east p))`!
      have hep_out : C.nxt (east p) = north h (east p) := by
        have hnp := C.no_parallel_in p (fun k hk => hgap ((C.used_iff_exists p (east p)).mpr ⟨k, hk⟩))
        have hp_en : ∀ k, C.cyc k = p → C.cyc (k - 1) = south h p ∨ C.cyc (k - 1) = north h p := by
          intro k hk; have : k = C.pos p := by rw [← hk, C.pos_cyc]
          subst this; exact .inl hpiS
        have hnot_en : ¬ (C.prv (east p) = south h (east p) ∨ C.prv (east p) = north h (east p)) := by
          rcases hnp with h1 | h2
          · exact absurd hp_en h1
          · intro he; apply h2; intro k hk
            have : k = C.pos (east p) := by rw [← hk, C.pos_cyc]
            subst this; exact he
        have h1 := C.step_adj (C.pos (east p)); rw [C.cyc_pos] at h1
        have h2 := C.step_adj (C.pos (east p) - 1)
        rw [show C.pos (east p) - 1 + 1 = C.pos (east p) by ring, C.cyc_pos] at h2
        have hep_ex : C.nxt (east p) = south h (east p) ∨ C.nxt (east p) = north h (east p) := by
          rcases h2 with h2 | h2 | h2 | h2
          · have hpw : C.prv (east p) = p := by
              have := congrArg west h2; rw [west_east R, west_east R] at this; exact this.symm
            exact absurd (Or.inr hpw) (fun hu => hgap ((C.used_symm (east p) p).mp hu))
          · have hpe : C.prv (east p) = east (east p) := by
              have := congrArg east h2; rw [east_west R] at this; exact this.symm
            rcases h1 with h1 | h1 | h1 | h1
            · exact absurd (h1.trans hpe.symm) (C.nxt_ne_prv (east p))
            · rw [west_east R] at h1; exact absurd (Or.inl h1) (fun hu => hgap ((C.used_symm (east p) p).mp hu))
            · exact .inl h1
            · exact .inr h1
          · exact absurd (.inr (by have := congrArg (north h) h2; rw [north_south R] at this; exact this.symm)) hnot_en
          · exact absurd (.inl (by have := congrArg (south h) h2; rw [south_north R] at this; exact this.symm)) hnot_en
        rcases hep_ex with hbad | hok
        · exfalso
          have hu1 := (C.used_iff_exists p (south h p)).mp (.inr (by
            have := (C.nxt_eq_iff (south h p) p).mpr hpiS; exact hpiS))
          have hu2 := (C.used_iff_exists (east p) (east (south h p))).mp
            (.inl (by rwa [east_south R]))
          have hno_top : ¬ ∃ k, (C.cyc k = p ∧ C.cyc (k + 1) = east p) ∨
              (C.cyc k = east p ∧ C.cyc (k + 1) = p) := fun hx => hgap ((C.used_iff_exists p (east p)).mpr hx)
          rcases C.no_box p hu1 hu2 with ht | hb
          · exact hno_top ht
          · exact hno_top (C.no_staple' p hu1 hu2 hb)
        · exact hok
      have hσ : σ' (.inl (opp h w)) = .inr (.inl (C.pos (east p), false)) := by
        have ho_eq : opp h w = (north h p, 0) := by simp [w, opp]
        rw [ho_eq]
        change α_fun (.inl (north h p, 1)) = _; dsimp only [α_fun, cutAlphaFun]
        have hc1 : C.nxt (src h (north h p, 1)) = dst h (north h p, 1) := by
          simpa [src, dst, south_north R, east_north R] using hep_out
        rw [ite_eq_left hc1]; congr 2; simp [src, south_north R]
      have harc := horb_CL_imp (C.pos (east p))
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hσ ▸ Relation.EqvGen.rel _ _ (.inl rfl))) horb_opp)
      have := hrun_nxt (C.pos (east p)) harc; rw [C.cyc_pos, hep_out] at this
      exact (C.four_distinct (east p)).2.2.1 this.symm
  -- **Top strip**: every square `S_t := north h (east^[t] q)` for `0 ≤ t ≤ ℓ + 1` lies in `F_in`,
  -- and its top edge `u_t = (S_t, 2)` is used going `east`!
  have hS_in : ∀ t : ℕ, t ≤ ℓ + 1 →
      (orbitSetoid σ' α').r (.inl (north h (east^[t] q), 0)) F_in := by
    intro t ht; induction t with
    | zero =>
      simp only [Function.iterate_zero_apply]
      have : α' F_in = .inl (north h q, 0) := rfl
      exact Relation.EqvGen.symm _ _ (this ▸ Relation.EqvGen.rel _ _ (.inr rfl))
    | succ t ih =>
      have ht_le : t ≤ ℓ := by omega
      set u := east^[t] e
      have hu_eq_all : ∀ s : ℕ, east (east^[s] q) = east^[s] e := fun s => by
        induction s with
        | zero => simp [q, east_west R]
        | succ s ihs =>
          rw [Function.iterate_succ_apply' east s q, Function.iterate_succ_apply' east s e]
          exact congrArg east ihs
      have hu_eq : east (east^[t] q) = u := hu_eq_all t
      have hu_cyc : C.cyc (k_e + t) = u := hrun_pos t ht_le
      have hup_nu : ¬ C.used u (north h u) := by rw [← hu_cyc]; exact hup_unused t ht_le
      have hα_right : α' (.inl (north h (east^[t] q), 1)) = .inl (north h u, 3) := by
        have hsrc_r : src h (north h (east^[t] q), 1) = u := by
          simp [src, south_north R, hu_eq]
        have hdst_r : dst h (north h (east^[t] q), 1) = north h u := by
          simp [dst, src, hu_eq, east_north R]
        have hc1 : ¬ C.nxt (src h (north h (east^[t] q), 1)) = dst h (north h (east^[t] q), 1) := by
          rw [hsrc_r, hdst_r]; exact fun h' => hup_nu (.inl h')
        have hc2 : ¬ C.prv (src h (north h (east^[t] q), 1)) = dst h (north h (east^[t] q), 1) := by
          rw [hsrc_r, hdst_r]; exact fun h' => hup_nu (.inr h')
        change α_fun (.inl (north h (east^[t] q), 1)) = _; dsimp only [α_fun, cutAlphaFun]
        rw [ite_eq_right hc1, ite_eq_right hc2,
          ite_eq_right (fun he => (by decide : (1 : Fin 4) ≠ 0) (congrArg Prod.snd he)),
          ite_eq_right (fun he => (by decide : (1 : Fin 4) ≠ 2) (congrArg Prod.snd he)),
          ite_eq_right (fun he => (by decide : (1 : Fin 4) ≠ 0) (congrArg Prod.snd he)),
          ite_eq_right (fun he => (by decide : (1 : Fin 4) ≠ 2) (congrArg Prod.snd he))]
        simp [opp, east_north R, hu_eq]
      have hface_1 : (orbitSetoid σ' α').r (.inl (north h (east^[t] q), 1))
          (.inl (north h (east^[t] q), 0)) :=
        Relation.EqvGen.symm _ _ (sameCycle_orbit_phi (hphi_eq ▸ ⟨1, by rw [zpow_one]; rfl⟩))
      have hface_2 : (orbitSetoid σ' α').r (.inl (north h u, 0)) (.inl (north h u, 3)) :=
        Relation.EqvGen.symm _ _ (sameCycle_orbit_phi (hphi_eq ▸ ⟨1, by rw [zpow_one]; rfl⟩))
      have hu_step : east^[t + 1] q = u := by
        rw [Function.iterate_succ_apply', hu_eq]
      rw [hu_step]
      exact Relation.EqvGen.trans _ _ _ hface_2
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hα_right ▸ Relation.EqvGen.rel _ _ (.inr rfl)))
          (Relation.EqvGen.trans _ _ _ hface_1 (ih (by omega))))
  have htop_east : ∀ t : ℕ, t ≤ ℓ + 1 →
      C.nxt (north h (east^[t] q)) = east (north h (east^[t] q)) := by
    intro t ht
    set p := north h (east^[t] q)
    have hp_orb : (orbitSetoid σ' α').r (.inl (p, 2)) F_in :=
      Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ (sameCycle_orbit_phi (hphi_eq ▸ ⟨2, by
          show (φ' ^ (2 : ℕ)) (.inl (p, 0)) = .inl (p, 2)
          rw [pow_two, Perm.mul_apply]; rfl⟩)))
        (hS_in t ht)
    have hne1 : (p, (2 : Fin 4)) ≠ g₁R := fun he => by
      have hα : α' (.inl (p, 2)) = F_out := by
        rw [he]; change α_fun (.inl g₁R) = F_out
        have hnu := hg_not_dC g₁R (.inr (.inl rfl))
        dsimp only [α_fun, cutAlphaFun]
        rw [ite_eq_right (fun h' => hnu (.inl h')), ite_eq_right (fun h' => hnu (.inr h')),
          ite_eq_right (fun h' => (by decide : (2 : Fin 4) ≠ 0) (congrArg Prod.snd h')), ite_eq_left rfl]
      exact hFin_ne_Fout (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hp_orb)
        (hα ▸ Relation.EqvGen.rel _ _ (.inr rfl)))
    have hne2 : (p, (2 : Fin 4)) ≠ g₂R := fun he => by
      have hα : α' (.inl (p, 2)) = .inr (.inr (1, true)) := by
        rw [he]; change α_fun (.inl g₂R) = _
        have hnu := hg_not_dC g₂R (.inr (.inr (.inr rfl)))
        dsimp only [α_fun, cutAlphaFun]
        rw [ite_eq_right (fun h' => hnu (.inl h')), ite_eq_right (fun h' => hnu (.inr h')),
          ite_eq_right (fun h' => (by decide : (2 : Fin 4) ≠ 0) (congrArg Prod.snd h')),
          ite_eq_right (fun h' => hg₁_ne_g₂ (by
            rw [← hg₁R_eq, ← hg₂R_eq] at h'
            have := congrArg (opp h) h'; rw [opp_invol R, opp_invol R] at this; exact this.symm)),
          ite_eq_right (fun h' => (by decide : (2 : Fin 4) ≠ 0) (congrArg Prod.snd h')), ite_eq_left rfl]
      exact hFin_ne_Fout (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hp_orb)
        (Relation.EqvGen.trans _ _ _ (hα ▸ Relation.EqvGen.rel _ _ (.inr rfl)) horb_G2R))
    have hused := hno_gap_in_Fin p hne1 hne2 hp_orb
    rcases hused with hok | hbad
    · exact hok
    · exfalso
      have hbad_nxt : C.nxt (east p) = p := (C.nxt_eq_iff (east p) p).mpr hbad
      have hα : α' (.inl (p, 2)) = .inr (.inl (C.pos (east p), false)) := by
        have h1 : C.nxt (src h (p, 2)) = dst h (p, 2) := by simpa [src, dst] using hbad_nxt
        change α_fun (.inl (p, 2)) = _; dsimp only [α_fun, cutAlphaFun]; rw [ite_eq_left h1]; rfl
      have hcl := horb_CL (C.pos (east p))
      have harc : inArc k_e k_x (C.pos (east p)) = true := by
        by_contra hfalse; simp only [Bool.not_eq_true] at hfalse
        rw [hfalse, ite_eq_right Bool.false_ne_true] at hcl
        exact hFin_ne_Fout (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hp_orb)
          (Relation.EqvGen.trans _ _ _ (hα ▸ Relation.EqvGen.rel _ _ (.inr rfl)) hcl))
      have := hrun_nxt (C.pos (east p)) harc
      rw [C.cyc_pos, hbad_nxt] at this
      exact (C.four_distinct (east p)).1 (this.symm.trans (west_east R p).symm)
  -- Assemble the conclusion!
  have hnq_in : C.prv (north h q) = south h (north h q) := by
    rw [south_north R]; exact (C.nxt_eq_iff q (north h q)).mp hq_out
  have hnn_out : C.nxt (north h n) = south h (north h n) := by
    rw [south_north R]; exact (C.nxt_eq_iff (north h n) n).mpr hn_in
  have hiter_cyc : ∀ t : ℕ, t ≤ ℓ + 2 → C.cyc (C.pos (north h q) + t) = north h (east^[t] q) := by
    intro t ht; induction t with
    | zero => simp [C.cyc_pos]
    | succ t ih =>
      rw [show C.pos (north h q) + ((t + 1 : ℕ) : ZMod (d * N)) =
          (C.pos (north h q) + (t : ZMod (d * N))) + 1 by push_cast; ring]
      have : C.cyc (C.pos (north h q) + (t : ZMod (d * N)) + 1) =
          C.nxt (C.cyc (C.pos (north h q) + (t : ZMod (d * N)))) := by
        unfold nxt; rw [C.pos_cyc]
      rw [this, ih (by omega), htop_east t (by omega), east_north R, Function.iterate_succ_apply']
  have heq_n : east^[ℓ + 2] q = n := by
    have hx_eq : east^[ℓ] e = x := by
      have := hrun_pos ℓ le_rfl
      rw [show (ℓ : ZMod (d * N)) = k_x - k_e from ZMod.natCast_zmod_val _,
        show k_e + (k_x - k_e) = k_x by ring] at this
      exact this.symm
    have hshift : ∀ t : ℕ, east^[t + 1] q = east^[t] e := fun t => by
      induction t with
      | zero => simp [q, east_west R]
      | succ t ih => rw [Function.iterate_succ_apply' east (t + 1) q, Function.iterate_succ_apply' east t e, ih]
    rw [Function.iterate_succ_apply', hshift ℓ, hx_eq]
  have hpos_diff : C.pos (north h n) = C.pos (north h q) + ((ℓ + 2 : ℕ) : ZMod (d * N)) := by
    have := hiter_cyc (ℓ + 2) le_rfl
    rw [heq_n] at this
    exact (C.pos_cyc _).symm.trans (by rw [← this, C.pos_cyc]) |> Eq.symm
  have hlt_dn : ℓ + 2 < d * N := by have := R.pos; nlinarith
  have hval_diff : (C.pos (north h n) - C.pos (north h q)).val = ℓ + 2 := by
    rw [hpos_diff, add_sub_cancel_left, ZMod.val_natCast_of_lt hlt_dn]
  refine ⟨by rwa [C.cyc_pos], by rwa [C.cyc_pos], hval_diff, ?_, ?_⟩
  · intro t ht; rw [hval_diff] at ht
    rw [show C.pos (north h q) + (t : ZMod (d * N)) + 1 =
        C.pos (north h q) + ((t + 1 : ℕ) : ZMod (d * N)) by push_cast; ring,
      hiter_cyc (t + 1) (by omega), hiter_cyc t (by omega), Function.iterate_succ_apply', east_north R]
  · intro heq; rw [heq, sub_self, ZMod.val_zero] at hval_diff; omega

/-- Reverse the orientation of a `GoodCycle`. -/
def rev : GoodCycle R where
  hrung := C.hrung
  hnr := C.hnr
  hns := C.hns
  he_ne_w := C.he_ne_w
  hn_ne_s := C.hn_ne_s
  cyc k := C.cyc (-k)
  cyc_bij := C.cyc_bij.comp (Equiv.neg _).bijective
  step_adj k := by
    have h1 := C.step_adj (-(k + 1))
    rw [show -(k + 1) + 1 = -k by ring] at h1
    rcases h1 with h1 | h1 | h1 | h1
    · right; left; have := congrArg west h1; rw [west_east R] at this; exact this.symm
    · left; have := congrArg east h1; rw [east_west R] at this; exact this.symm
    · right; right; right; have := congrArg (north h) h1; rw [north_south R] at this; exact this.symm
    · right; right; left; have := congrArg (south h) h1; rw [south_north R] at this; exact this.symm
  no_parallel p hgap := by
    have hgap' : ∀ k, ¬((C.cyc k = p ∧ C.cyc (k + 1) = east p) ∨
        (C.cyc k = east p ∧ C.cyc (k + 1) = p)) := fun k hk =>
      hgap (-(k + 1)) (by
        rw [show -(-(k + 1)) = k + 1 by ring, show -(-(k + 1) + 1) = k by ring]
        rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inr ⟨h2, h1⟩
        · exact .inl ⟨h2, h1⟩)
    rcases C.no_parallel_in p hgap' with h1 | h2
    · left; intro hall; apply h1; intro k hk
      have := hall (-k) (by simpa using hk)
      simpa [show -(-k + 1) = k - 1 by ring] using this
    · right; intro hall; apply h2; intro k hk
      have := hall (-k) (by simpa using hk)
      simpa [show -(-k + 1) = k - 1 by ring] using this
  no_parallel_in p hgap := by
    have hgap' : ∀ k, ¬((C.cyc k = p ∧ C.cyc (k + 1) = east p) ∨
        (C.cyc k = east p ∧ C.cyc (k + 1) = p)) := fun k hk =>
      hgap (-(k + 1)) (by
        rw [show -(-(k + 1)) = k + 1 by ring, show -(-(k + 1) + 1) = k by ring]
        rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inr ⟨h2, h1⟩
        · exact .inl ⟨h2, h1⟩)
    rcases C.no_parallel p hgap' with h1 | h2
    · left; intro hall; apply h1; intro k hk
      have := hall (-k) (by simpa using hk)
      simpa [show -(-k - 1) = k + 1 by ring] using this
    · right; intro hall; apply h2; intro k hk
      have := hall (-k) (by simpa using hk)
      simpa [show -(-k - 1) = k + 1 by ring] using this
  no_box p h1 h2 := by
    have flip : ∀ a b, (∃ k, (C.cyc (-k) = a ∧ C.cyc (-(k + 1)) = b) ∨
        (C.cyc (-k) = b ∧ C.cyc (-(k + 1)) = a)) ↔
        (∃ k, (C.cyc k = a ∧ C.cyc (k + 1) = b) ∨ (C.cyc k = b ∧ C.cyc (k + 1) = a)) := fun a b => by
      constructor <;> rintro ⟨k, hk⟩
      · exact ⟨-(k + 1), by rw [show -(k + 1) + 1 = -k by ring]; rcases hk with ⟨u, v⟩ | ⟨u, v⟩ <;> [exact .inr ⟨v, u⟩; exact .inl ⟨v, u⟩]⟩
      · exact ⟨-(k + 1), by rw [show -(-(k + 1)) = k + 1 by ring, show -(-(k + 1) + 1) = k by ring]; rcases hk with ⟨u, v⟩ | ⟨u, v⟩ <;> [exact .inr ⟨v, u⟩; exact .inl ⟨v, u⟩]⟩
    rw [flip, flip]; exact C.no_box p ((flip _ _).mp h1) ((flip _ _).mp h2)
  no_staple p h1 h2 h3 := by
    have flip : ∀ a b, (∃ k, (C.cyc (-k) = a ∧ C.cyc (-(k + 1)) = b) ∨
        (C.cyc (-k) = b ∧ C.cyc (-(k + 1)) = a)) ↔
        (∃ k, (C.cyc k = a ∧ C.cyc (k + 1) = b) ∨ (C.cyc k = b ∧ C.cyc (k + 1) = a)) := fun a b => by
      constructor <;> rintro ⟨k, hk⟩
      · exact ⟨-(k + 1), by rw [show -(k + 1) + 1 = -k by ring]; rcases hk with ⟨u, v⟩ | ⟨u, v⟩ <;> [exact .inr ⟨v, u⟩; exact .inl ⟨v, u⟩]⟩
      · exact ⟨-(k + 1), by rw [show -(-(k + 1)) = k + 1 by ring, show -(-(k + 1) + 1) = k by ring]; rcases hk with ⟨u, v⟩ | ⟨u, v⟩ <;> [exact .inr ⟨v, u⟩; exact .inl ⟨v, u⟩]⟩
    rw [flip]; exact C.no_staple p ((flip _ _).mp h1) ((flip _ _).mp h2) ((flip _ _).mp h3)
  no_staple' p h1 h2 h3 := by
    have flip : ∀ a b, (∃ k, (C.cyc (-k) = a ∧ C.cyc (-(k + 1)) = b) ∨
        (C.cyc (-k) = b ∧ C.cyc (-(k + 1)) = a)) ↔
        (∃ k, (C.cyc k = a ∧ C.cyc (k + 1) = b) ∨ (C.cyc k = b ∧ C.cyc (k + 1) = a)) := fun a b => by
      constructor <;> rintro ⟨k, hk⟩
      · exact ⟨-(k + 1), by rw [show -(k + 1) + 1 = -k by ring]; rcases hk with ⟨u, v⟩ | ⟨u, v⟩ <;> [exact .inr ⟨v, u⟩; exact .inl ⟨v, u⟩]⟩
      · exact ⟨-(k + 1), by rw [show -(-(k + 1)) = k + 1 by ring, show -(-(k + 1) + 1) = k by ring]; rcases hk with ⟨u, v⟩ | ⟨u, v⟩ <;> [exact .inr ⟨v, u⟩; exact .inl ⟨v, u⟩]⟩
    rw [flip]; exact C.no_staple' p ((flip _ _).mp h1) ((flip _ _).mp h2) ((flip _ _).mp h3)

/-- No run moving `east` is entered from `south` and left to `south`. -/
theorem no_run_east_south : ∀ (m : ℕ) (k_e k_x : ZMod (d * N)),
    N - (k_x - k_e).val ≤ m →
    C.prv (C.cyc k_e) = south h (C.cyc k_e) →
    C.nxt (C.cyc k_x) = south h (C.cyc k_x) →
    (∀ t : ℕ, t < (k_x - k_e).val → C.cyc (k_e + t + 1) = east (C.cyc (k_e + t))) →
    k_e ≠ k_x → False := by
  have : NeZero (d * N) := ⟨Nat.mul_ne_zero (Nat.ne_of_gt R.pos) (by have := R.three; omega)⟩
  have heast_val : ∀ t (p : Coord d N),
      east^[t] p = (p.1, ⟨(p.2.val + t) % N, Nat.mod_lt _ (by have := R.three; omega)⟩) := by
    intro t p; induction t with
    | zero => simp [Nat.mod_eq_of_lt p.2.isLt]
    | succ t ih' =>
      rw [Function.iterate_succ_apply', ih']; unfold east; simp only [Prod.mk.injEq, true_and]
      apply Fin.ext; dsimp only; rw [Nat.mod_add_mod]
      exact congrArg (· % N) (by omega)
  have hlt_N_of_run : ∀ (k_e k_x : ZMod (d * N)),
      (∀ t : ℕ, t < (k_x - k_e).val → C.cyc (k_e + t + 1) = east (C.cyc (k_e + t))) →
      (k_x - k_e).val < N := by
    intro k_e k_x hrun
    by_contra hnot
    have hge : N ≤ (k_x - k_e).val := by omega
    have hiter : ∀ t : ℕ, t ≤ (k_x - k_e).val → C.cyc (k_e + t) = east^[t] (C.cyc k_e) := by
      intro t ht; induction t with
      | zero => simp
      | succ t ih' =>
        rw [show k_e + ((t + 1 : ℕ) : ZMod (d * N)) = k_e + (t : ZMod (d * N)) + 1 by push_cast; ring,
          hrun t (by omega), ih' (by omega), Function.iterate_succ_apply']
    have hcyc_N : C.cyc (k_e + N) = C.cyc k_e := by
      rw [hiter N hge, heast_val]; simp [Nat.mod_eq_of_lt (C.cyc k_e).2.isLt]
    have hN0 : (N : ZMod (d * N)) = 0 := by
      have := (Equiv.ofBijective C.cyc C.cyc_bij).injective hcyc_N; simpa using this
    have hd_le : d * N ≤ N := Nat.le_of_dvd (by have := R.three; omega) ((ZMod.natCast_eq_zero_iff N (d * N)).mp hN0)
    have hd1 : d = 1 := by
      by_contra hne1
      have h2 : 2 ≤ d := by have := R.pos; omega
      have hNpos : 0 < N := by have := R.three; omega
      nlinarith
    subst hd1; have := (k_x - k_e).val_lt; omega
  intro m; induction m with
  | zero =>
    intro k_e k_x hm _ _ hrun _
    have := hlt_N_of_run k_e k_x hrun; omega
  | succ m ih =>
    intro k_e k_x hm he_in hx_out hrun hne
    set ℓ := (k_x - k_e).val
    have hℓ_pos : 0 < ℓ :=
      Nat.pos_of_ne_zero (fun h0 => hne (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)).symm)
    have hiter : ∀ t : ℕ, t ≤ ℓ → C.cyc (k_e + t) = east^[t] (C.cyc k_e) := by
      intro t ht; induction t with
      | zero => simp
      | succ t ih' =>
        rw [show k_e + ((t + 1 : ℕ) : ZMod (d * N)) = k_e + (t : ZMod (d * N)) + 1 by push_cast; ring,
          hrun t (by omega), ih' (by omega), Function.iterate_succ_apply']
    have hlt_N1 : ℓ < N := hlt_N_of_run k_e k_x hrun
    have hlen_lt : ℓ + 2 < N := by
      have hx_eq : C.cyc k_x = east^[ℓ] (C.cyc k_e) := by
        have := hiter ℓ le_rfl
        rwa [show (ℓ : ZMod (d * N)) = k_x - k_e from ZMod.natCast_zmod_val _,
          show k_e + (k_x - k_e) = k_x by ring] at this
      have he_out : C.nxt (C.cyc k_e) = east (C.cyc k_e) := by
        unfold nxt; rw [C.pos_cyc]; simpa using hrun 0 hℓ_pos
      have hx_in : C.prv (C.cyc k_x) = west (C.cyc k_x) := by
        have hr := hrun (ℓ - 1) (by omega)
        have hidx : k_e + ((ℓ - 1 : ℕ) : ZMod (d * N)) + 1 = k_x := by
          rw [add_assoc, show ((ℓ - 1 : ℕ) : ZMod (d * N)) + 1 = (((ℓ - 1 + 1 : ℕ) : ZMod (d * N))) by push_cast; rfl,
            show ℓ - 1 + 1 = ℓ by omega, show (ℓ : ZMod (d * N)) = k_x - k_e from ZMod.natCast_zmod_val _]; ring
        rw [hidx] at hr
        have := congrArg west hr; rw [west_east R] at this
        unfold prv; rw [C.pos_cyc, show k_x - 1 = k_e + ((ℓ - 1 : ℕ) : ZMod (d * N)) by rw [← hidx]; ring]
        exact this.symm
      have hne_N1 : ℓ ≠ N - 1 := by
        intro heq
        have hwx : east (C.cyc k_x) = C.cyc k_e := by
          rw [hx_eq, ← Function.iterate_succ_apply' east ℓ (C.cyc k_e), show ℓ.succ = N by omega, heast_val]
          simp [Nat.mod_eq_of_lt (C.cyc k_e).2.isLt]
        have hgap_xe : ¬ C.used (C.cyc k_x) (east (C.cyc k_x)) := by
          intro hu; rcases hu with h1 | h1
          · rw [hx_out] at h1; exact (C.four_distinct _).2.1 h1.symm
          · rw [hx_in] at h1; exact (C.four_distinct _).1 h1.symm
        have hdown := C.gap_dir_agree_down hgap_xe hx_out
        rw [hwx, he_in] at hdown
        exact (C.four_distinct (C.cyc k_e)).2.2.2.2.2.symm hdown
      have hne_N2 : ℓ ≠ N - 2 := by
        intro heq
        have hqn : west (C.cyc k_e) = east (C.cyc k_x) := by
          rw [hx_eq, ← Function.iterate_succ_apply' east ℓ (C.cyc k_e), heast_val]; unfold west
          congr 1; apply Fin.ext; dsimp only
          have := (C.cyc k_e).2.isLt; have := R.three
          exact congrArg (· % N) (by omega)
        have hgap_qe : ¬ C.used (west (C.cyc k_e)) (C.cyc k_e) := by
          intro hu; rw [C.used_symm] at hu; rcases hu with h1 | h1
          · rw [he_out] at h1; exact (C.four_distinct _).1 h1
          · rw [he_in] at h1; exact (C.four_distinct _).2.2.2.1.symm h1
        have hgap_xn : ¬ C.used (C.cyc k_x) (east (C.cyc k_x)) := by
          intro hu; rcases hu with h1 | h1
          · rw [hx_out] at h1; exact (C.four_distinct _).2.1 h1.symm
          · rw [hx_in] at h1; exact (C.four_distinct _).1 h1.symm
        have hq_out : C.nxt (west (C.cyc k_e)) = north h (west (C.cyc k_e)) := by
          rcases C.exit_across_gap_left hgap_qe (.inl he_in) with hbad | hok
          · exfalso; have := C.gap_dir_agree_down (p := west (C.cyc k_e)) (by rwa [east_west R]) hbad
            rw [east_west R, he_in] at this; exact (C.four_distinct _).2.2.2.2.2.symm this
          · exact hok
        have hn_in : C.prv (east (C.cyc k_x)) = north h (east (C.cyc k_x)) :=
          C.gap_dir_agree_down hgap_xn hx_out
        rw [← hqn] at hn_in
        exact C.nxt_ne_prv _ (hq_out.trans hn_in.symm)
      omega
    obtain ⟨h1, h2, h3, h4, h5⟩ := C.bad_run_grows k_e k_x he_in hx_out hrun hne hlen_lt
    exact ih _ _ (by omega) h1 h2 h4 h5

/-- **Theorem 1**: a closed row with at least one rung and no parallel gap, no box, and no staple
has all its rungs in the same direction. -/
theorem one_direction_of_no_bad
    (_hex : ∃ k : ZMod (d * N), C.cyc (k + 1) = south h (C.cyc k) ∨ C.cyc (k + 1) = north h (C.cyc k)) :
    (∀ k : ZMod (d * N), C.cyc (k + 1) ≠ north h (C.cyc k)) ∨
    (∀ k : ZMod (d * N), C.cyc (k + 1) ≠ south h (C.cyc k)) := by
  have : NeZero (d * N) := ⟨Nat.mul_ne_zero (Nat.ne_of_gt R.pos) (by have := R.three; omega)⟩
  by_contra hboth; push Not at hboth
  obtain ⟨⟨kN, hkN⟩, ⟨kS, hkS⟩⟩ := hboth
  -- Walk forward from `k₀ := kN + 1` to the first `south` step.
  let P : ℕ → Prop := fun t => C.cyc (kN + 1 + t + 1) = south h (C.cyc (kN + 1 + t))
  have hP_ex : ∃ t : ℕ, P t := ⟨(kS - (kN + 1)).val, by
    dsimp only [P]; rw [ZMod.natCast_zmod_val, show kN + 1 + (kS - (kN + 1)) = kS by ring]; exact hkS⟩
  classical
  let ℓ := Nat.find hP_ex
  have hℓ_spec : P ℓ := Nat.find_spec hP_ex
  have hℓ_min : ∀ t, t < ℓ → ¬ P t := fun t ht => Nat.find_min hP_ex ht
  have hℓ_lt : ℓ < d * N := by
    by_contra hnot
    have := Nat.find_min hP_ex (by have := (kS - (kN + 1)).val_lt; omega : (kS - (kN + 1)).val < ℓ)
    exact this (by dsimp only [P]; rw [ZMod.natCast_zmod_val, show kN + 1 + (kS - (kN + 1)) = kS by ring]; exact hkS)
  set k_e : ZMod (d * N) := kN + 1
  set k_x : ZMod (d * N) := k_e + ℓ
  have he_in : C.prv (C.cyc k_e) = south h (C.cyc k_e) := by
    unfold prv; rw [C.pos_cyc, show k_e - 1 = kN by simp [k_e]]
    have := congrArg (south h) hkN; rw [south_north R] at this; exact this.symm
  have hx_out : C.nxt (C.cyc k_x) = south h (C.cyc k_x) := by
    unfold nxt; rw [C.pos_cyc]; exact hℓ_spec
  have hℓ_pos : 0 < ℓ := by
    by_contra h0; have hℓ0 : ℓ = 0 := by omega
    have hkx_eq : k_x = k_e := by simp [k_x, hℓ0]
    rw [hkx_eq] at hx_out
    exact C.nxt_ne_prv (C.cyc k_e) (hx_out.trans he_in.symm)
  -- Pick the *last* `north` step before the first `south` step!
  let Q : ℕ → Prop := fun s => ∃ t, t ≤ ℓ ∧ s = ℓ - t ∧
    C.cyc (k_e + t) = north h (C.cyc (k_e + t - 1))
  have hQ_ex : ∃ s : ℕ, Q s := ⟨ℓ, 0, Nat.zero_le ℓ, by omega, by
    simp only [Nat.cast_zero, add_zero, show k_e - 1 = kN by simp [k_e]]; exact hkN⟩
  let s₀ := Nat.find hQ_ex
  obtain ⟨t₀, ht₀_le, hs₀_eq, ht₀_N⟩ := Nat.find_spec hQ_ex
  set k_e' : ZMod (d * N) := k_e + t₀
  have he'_in : C.prv (C.cyc k_e') = south h (C.cyc k_e') := by
    unfold prv; rw [C.pos_cyc]
    have := congrArg (south h) ht₀_N; rw [south_north R] at this; exact this.symm
  have hno_vert : ∀ t : ℕ, t < ℓ - t₀ →
      C.cyc (k_e' + t + 1) = east (C.cyc (k_e' + t)) ∨
      C.cyc (k_e' + t + 1) = west (C.cyc (k_e' + t)) := by
    intro t ht
    have hns : C.cyc (k_e' + t + 1) ≠ south h (C.cyc (k_e' + t)) := by
      have hm := hℓ_min (t₀ + t) (by omega)
      dsimp only [P] at hm
      rwa [show kN + 1 + ((t₀ + t : ℕ) : ZMod (d * N)) = k_e' + (t : ZMod (d * N)) by
        simp [k_e', k_e]; ring] at hm
    have hnn : C.cyc (k_e' + t + 1) ≠ north h (C.cyc (k_e' + t)) := by
      intro hbad
      have : Q (ℓ - (t₀ + t + 1)) := ⟨t₀ + t + 1, by omega, rfl, by
        rwa [show k_e + ((t₀ + t + 1 : ℕ) : ZMod (d * N)) = k_e' + (t : ZMod (d * N)) + 1 by
          simp [k_e', k_e]; ring,
          show k_e' + (t : ZMod (d * N)) + 1 - 1 = k_e' + (t : ZMod (d * N)) by ring]⟩
      have := Nat.find_min hQ_ex (by omega : ℓ - (t₀ + t + 1) < s₀)
      exact this ‹_›
    rcases C.step_adj (k_e' + t) with h1 | h2 | h3 | h4
    · exact .inl h1
    · exact .inr h2
    · exact absurd h3 hns
    · exact absurd h4 hnn
  have hlen_pos : 0 < ℓ - t₀ := by
    by_contra h0; have : t₀ = ℓ := by omega
    subst this; have : k_e' = k_x := by simp [k_e', k_x]
    rw [this] at he'_in; exact C.nxt_ne_prv (C.cyc k_x) (hx_out.trans he'_in.symm)
  have hdiff_val : (k_x - k_e').val = ℓ - t₀ := by
    rw [show k_x - k_e' = ((ℓ - t₀ : ℕ) : ZMod (d * N)) by
      have : (ℓ : ZMod (d * N)) = ((ℓ - t₀ : ℕ) : ZMod (d * N)) + (t₀ : ZMod (d * N)) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel ht₀_le]
      simp [k_x, k_e']; linear_combination this,
      ZMod.val_natCast_of_lt (by omega)]
  have hke'_ne_kx : k_e' ≠ k_x := fun heq => by
    rw [heq, sub_self, ZMod.val_zero] at hdiff_val; omega
  rcases hno_vert 0 hlen_pos with hE0 | hW0
  · have hrunE : ∀ t : ℕ, t < (k_x - k_e').val →
        C.cyc (k_e' + t + 1) = east (C.cyc (k_e' + t)) := by
      intro t ht; rw [hdiff_val] at ht; induction t with
      | zero => simpa using hE0
      | succ t ih =>
        rcases hno_vert (t + 1) ht with hE | hW
        · exact hE
        · exfalso
          have hprev := ih (by omega)
          have hsame : C.cyc (k_e' + ((t + 1 : ℕ) : ZMod (d * N)) + 1) = C.cyc (k_e' + (t : ZMod (d * N))) := by
            rw [hW, show k_e' + ((t + 1 : ℕ) : ZMod (d * N)) = k_e' + (t : ZMod (d * N)) + 1 by push_cast; ring,
              hprev, west_east R]
          have hinj := (Equiv.ofBijective C.cyc C.cyc_bij).injective hsame
          have h2 : ((2 : ℕ) : ZMod (d * N)) = 0 := by
            have hsub : (k_e' + ((t + 1 : ℕ) : ZMod (d * N)) + 1) - (k_e' + (t : ZMod (d * N))) =
                ((2 : ℕ) : ZMod (d * N)) := by push_cast; ring
            exact hsub.symm.trans (sub_eq_zero.mpr hinj)
          have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 (d * N)).mp h2)
          have := R.pos; have := R.three; nlinarith
    exact C.no_run_east_south N k_e' k_x (by omega) he'_in hx_out hrunE hke'_ne_kx
  · have hrunW : ∀ t : ℕ, t < (k_x - k_e').val →
        C.cyc (k_e' + t + 1) = west (C.cyc (k_e' + t)) := by
      intro t ht; rw [hdiff_val] at ht; induction t with
      | zero => simpa using hW0
      | succ t ih =>
        rcases hno_vert (t + 1) ht with hE | hW
        · exfalso
          have hprev := ih (by omega)
          have hsame : C.cyc (k_e' + ((t + 1 : ℕ) : ZMod (d * N)) + 1) = C.cyc (k_e' + (t : ZMod (d * N))) := by
            rw [hE, show k_e' + ((t + 1 : ℕ) : ZMod (d * N)) = k_e' + (t : ZMod (d * N)) + 1 by push_cast; ring,
              hprev, east_west R]
          have hinj := (Equiv.ofBijective C.cyc C.cyc_bij).injective hsame
          have h2 : ((2 : ℕ) : ZMod (d * N)) = 0 := by
            have hsub : (k_e' + ((t + 1 : ℕ) : ZMod (d * N)) + 1) - (k_e' + (t : ZMod (d * N))) =
                ((2 : ℕ) : ZMod (d * N)) := by push_cast; ring
            exact hsub.symm.trans (sub_eq_zero.mpr hinj)
          have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 (d * N)).mp h2)
          have := R.pos; have := R.three; nlinarith
        · exact hW
    -- Apply `no_run_east_south` to `C.rev` on `-k_x → ... → -k_e'`.
    have hdiff_rev : (-k_e' - (-k_x)).val = (k_x - k_e').val := by congr 1; ring
    have he_rev : C.rev.prv (C.rev.cyc (-k_x)) = south h (C.rev.cyc (-k_x)) := by
      unfold prv; rw [C.rev.pos_cyc]
      change C.cyc (-(-k_x - 1)) = south h (C.cyc (-(-k_x)))
      rw [show -(-k_x - 1) = k_x + 1 by ring, show -(-k_x) = k_x by ring]
      simpa [nxt, C.pos_cyc] using hx_out
    have hx_rev : C.rev.nxt (C.rev.cyc (-k_e')) = south h (C.rev.cyc (-k_e')) := by
      unfold nxt; rw [C.rev.pos_cyc]
      change C.cyc (-(-k_e' + 1)) = south h (C.cyc (-(-k_e')))
      rw [show -(-k_e' + 1) = k_e' - 1 by ring, show -(-k_e') = k_e' by ring]
      simpa [prv, C.pos_cyc] using he'_in
    have hrun_rev : ∀ t : ℕ, t < (-k_e' - (-k_x)).val →
        C.rev.cyc (-k_x + t + 1) = east (C.rev.cyc (-k_x + t)) := by
      intro t ht; rw [hdiff_rev] at ht
      set s := (k_x - k_e').val - 1 - t
      have hs : s < (k_x - k_e').val := by omega
      have hr := hrunW s hs
      have hidx1 : -(-k_x + (t : ZMod (d * N))) = k_e' + (s : ZMod (d * N)) + 1 := by
        have hnat : s + 1 + t = (k_x - k_e').val := by omega
        have hsum : (s : ZMod (d * N)) + 1 + (t : ZMod (d * N)) = k_x - k_e' := by
          calc (s : ZMod (d * N)) + 1 + (t : ZMod (d * N))
              = ((s + 1 + t : ℕ) : ZMod (d * N)) := by push_cast; rfl
            _ = (((k_x - k_e').val : ℕ) : ZMod (d * N)) := by rw [hnat]
            _ = k_x - k_e' := ZMod.natCast_zmod_val _
        calc -(-k_x + (t : ZMod (d * N))) = k_x - (t : ZMod (d * N)) := by ring
          _ = k_e' + (k_x - k_e') - (t : ZMod (d * N)) := by ring
          _ = k_e' + ((s : ZMod (d * N)) + 1 + (t : ZMod (d * N))) - (t : ZMod (d * N)) := by rw [hsum]
          _ = k_e' + (s : ZMod (d * N)) + 1 := by ring
      have hidx2 : -(-k_x + (t : ZMod (d * N)) + 1) = k_e' + (s : ZMod (d * N)) := by
        linear_combination hidx1
      change C.cyc (-(-k_x + (t : ZMod (d * N)) + 1)) = east (C.cyc (-(-k_x + (t : ZMod (d * N)))))
      rw [hidx1, hidx2, hr, east_west R]
    exact C.rev.no_run_east_south N (-k_x) (-k_e') (by omega) he_rev hx_rev hrun_rev
      (fun he => hke'_ne_kx (by have := congrArg Neg.neg he; simpa using this.symm))

end GoodCycle

end Backbite.Theorem1
