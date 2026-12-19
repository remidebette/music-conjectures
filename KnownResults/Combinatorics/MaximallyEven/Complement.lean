module

public import KnownResults.Combinatorics.MaximallyEven.CountSets

/-!
# The notes left out by a maximally even scale form a maximally even scale

J. Clough and J. Douthett, *Maximally even sets*, J. Music Theory 35 (1991) 93–173,
https://doi.org/10.2307/843811, Thm 3.3, p. 150: the complement of a maximally even set of `d` pitch
classes on a note clock of `c` notes is maximally even (of `c - d` pitch classes). Also E. Amiot,
*Gammes bien réparties et transformée de Fourier discrète*, arXiv:math/0604210 (2006), Thm 6, p. 5,
and its counterpart in E. Amiot, *David Lewin and maximally even sets*, J. Math. Music 1(3) (2007)
157–172, doi:10.1080/17459730701654990, Prop. 3.2, p. 163.

Here, with the scales of `Defs.lean` (`a : ℤ → ℤ` read upward without end) and their sets of
notes `Set.range a` (as in `CountSets.lean`):

* `mem_range_jFun_iff`: a note `x` is in the J-function of mode index `m` exactly when the
  window `[d x - m, d x - m + d)` holds a multiple of `c`;
* `range_jFun_compl`: for `0 < d < c`, the notes left out by the J-function `(c, d, m)` are those
  of the J-function `(c, c - d, c - m - 1)`;
* `IsMaximallyEven.compl`: a scale that rises at each step and whose notes are those left out by a
  maximally even scale `(c, d)`, `0 < d < c`, is maximally even and goes round in `c - d`
  steps; `IsMaximallyEven.exists_compl`: such a scale exists.

The proof is ours. The window of `c - d` for `c - m - 1`, read backwards, is
`[d x - m + d, d x - m + c)`; with the window `[d x - m, d x - m + d)` of the scale it makes up
one turn `[d x - m, d x - m + c)`, which holds exactly one multiple of `c`. So `x` is in exactly
one of the two scales.
-/

@[expose] public section

namespace MaximallyEven

variable {c d : ℤ}

/-- A note is in the J-function of mode index `m` exactly when the window `[d x - m, d x - m + d)`
holds a multiple of `c`. -/
theorem mem_range_jFun_iff (hd : 0 < d) (c m x : ℤ) :
    x ∈ Set.range (jFun c d m) ↔ ∃ k, d * x ≤ c * k + m ∧ c * k + m < d * x + d := by
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    unfold jFun
    have e := emod_add_mul_ediv' (c * k + m) d
    have r0 := Int.emod_nonneg (c * k + m) hd.ne'
    have r1 := Int.emod_lt_of_pos (c * k + m) hd
    constructor <;> linarith
  · rintro ⟨k, h1, h2⟩
    exact ⟨k, ediv_eq_of_le_of_lt hd h1 h2⟩

/-- A half-open window of length `c` holds a multiple of `c`. -/
theorem exists_mul_mem_window (hc : 0 < c) (y : ℤ) : ∃ k, y ≤ c * k ∧ c * k < y + c := by
  refine ⟨(y + c - 1) / c, ?_⟩
  have e := emod_add_mul_ediv' (y + c - 1) c
  have r0 := Int.emod_nonneg (y + c - 1) hc.ne'
  have r1 := Int.emod_lt_of_pos (y + c - 1) hc
  constructor <;> linarith

/-- A half-open window of length `c` holds only one multiple of `c`. -/
theorem eq_of_mul_mem_window (hc : 0 < c) {y k l : ℤ} (hk : y ≤ c * k) (hk' : c * k < y + c)
    (hl : y ≤ c * l) (hl' : c * l < y + c) : k = l := by
  have h1 : k < l + 1 := lt_of_mul_lt_mul_left (by linarith : c * k < c * (l + 1)) hc.le
  have h2 : l < k + 1 := lt_of_mul_lt_mul_left (by linarith : c * l < c * (k + 1)) hc.le
  omega

/-- **The complement of a J-function** (Clough and Douthett, Thm 3.3): for `0 < d < c`, the notes
left out by the J-function `(c, d, m)` are those of the J-function `(c, c - d, c - m - 1)`. -/
theorem range_jFun_compl (hd : 0 < d) (hdc : d < c) (m : ℤ) :
    (Set.range (jFun c d m))ᶜ = Set.range (jFun c (c - d) (c - m - 1)) := by
  have hc : 0 < c := hd.trans hdc
  ext x
  rw [Set.mem_compl_iff, mem_range_jFun_iff hd, mem_range_jFun_iff (by omega : 0 < c - d)]
  have ex : (c - d) * x = c * x - d * x := by ring
  constructor
  · intro h
    obtain ⟨k, hk1, hk2⟩ := exists_mul_mem_window hc (d * x - m)
    have hk3 : d * x - m + d ≤ c * k := by
      by_contra hlt
      exact h ⟨k, by linarith, by linarith⟩
    refine ⟨x - k, ?_, ?_⟩ <;> rw [ex, mul_sub] <;> linarith
  · rintro ⟨k, hk1, hk2⟩ ⟨l, hl1, hl2⟩
    rw [ex] at hk1 hk2
    have e : c * (x - k) = c * x - c * k := by ring
    have := eq_of_mul_mem_window hc (y := d * x - m) (k := x - k) (l := l)
      (by linarith) (by linarith) (by linarith) (by linarith)
    subst this
    linarith

variable {a b : ℤ → ℤ}

/-- **Clough and Douthett, Thm 3.3; Amiot, Thm 6**: when `0 < d < c`, a scale that rises at each
step and whose notes are those left out by a maximally even scale of `d` notes on a note clock of
`c` notes is maximally even, and goes round the note clock in `c - d` steps. -/
theorem IsMaximallyEven.compl (hme : IsMaximallyEven a) (hd : 0 < d) (hdc : d < c)
    (hc : IsCyclic c d a) (hb : StrictMono b) (hab : Set.range b = (Set.range a)ᶜ) :
    IsMaximallyEven b ∧ IsCyclic c (c - d) b := by
  obtain ⟨m, hm⟩ := (isMaximallyEven_iff_exists_jFun hd hc).1 hme
  rw [show a = jFun c d m from funext hm, range_jFun_compl hd hdc] at hab
  have hd' : 0 < c - d := by omega
  have hJ : StrictMono (jFun c (c - d) (c - m - 1)) :=
    strictMono_int_of_lt_succ fun i => jFun_lt_jFun_add_one hd' (by omega) _ i
  obtain ⟨t, ht⟩ := (range_eq_range_iff_exists_add hJ hb).1 hab
  have hb' : b = jFun c (c - d) (c - m - 1 + c * t) := by
    funext i
    rw [ht i]
    unfold jFun
    congr 1
    ring
  rw [hb']
  exact ⟨isMaximallyEven_jFun hd' c _, isCyclic_jFun hd' c _⟩

/-- The notes left out by a maximally even scale `(c, d)`, `0 < d < c`, are those of a maximally
even scale `(c, c - d)` that rises at each step. -/
theorem IsMaximallyEven.exists_compl (hme : IsMaximallyEven a) (hd : 0 < d) (hdc : d < c)
    (hc : IsCyclic c d a) :
    ∃ b, IsCyclic c (c - d) b ∧ IsMaximallyEven b ∧ StrictMono b ∧
      Set.range b = (Set.range a)ᶜ := by
  obtain ⟨m, hm⟩ := (isMaximallyEven_iff_exists_jFun hd hc).1 hme
  have hd' : 0 < c - d := by omega
  refine ⟨jFun c (c - d) (c - m - 1), isCyclic_jFun hd' c _, isMaximallyEven_jFun hd' c _,
    strictMono_int_of_lt_succ fun i => jFun_lt_jFun_add_one hd' (by omega) _ i, ?_⟩
  rw [show a = jFun c d m from funext hm, range_jFun_compl hd hdc]

end MaximallyEven
