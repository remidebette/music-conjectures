module

public import Cui.A11.TwoGateBalance
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Excluding adjacent binary sibling witnesses

Orthogonality across the mothers is derived from single-axis exclusion on
the children. The only hypotheses on the block are scalar identities,
one cubic for the block and one for each of the four child twists.
-/

@[expose] public section

namespace A11.TwoGate

open Matrix Classical A11.Cubic

variable {X Y K : Type*} [Field K] {D : Matrix X Y K} {E : Matrix Y X K}
  {m : K} {U : Set X} {V : Set Y} {d : X → Bool} {e : Y → Bool}
  {x r : X} {y s : Y}

/-- The binary Fourier law expressed as cross ratios, independent of
the choice of an anchor or the order of the two digit labels. -/
def BinaryBox (D : Matrix X Y K) (E : Matrix Y X K)
    (U : Set X) (V : Set Y) (d : X → Bool) (e : Y → Bool) : Prop :=
  ∀ i ∈ U, ∀ k ∈ U, ∀ j ∈ V, ∀ l ∈ V,
    D i j * E j k * (D k l * E l i) =
      if d i ≠ d k ∧ e j ≠ e l then -1 else 1

variable [Fintype X] [Fintype Y]

/-- Sign reversal of one child rectangle, on both sides of the cubic. -/
def Reversible (D : Matrix X Y K) (E : Matrix Y X K)
    (m : K) (U : Set X) (V : Set Y) : Prop :=
  twist U V (-1) D * twist V U (-1) E * twist U V (-1) D = m • twist U V (-1) D

/-- Rank-one exclusion in the original paired coordinates. This applies
to every flat rectangle and uses no conjugation. -/
theorem flatExclusion (two : (-1 : K) ≠ 1)
    (unit : ∀ i ∈ U, ∀ j ∈ V, D i j * E j i = 1)
    (cube : D * E * D = m • D)
    (rev : Reversible D E m U V)
    (hx : x ∈ U) (hy : y ∈ V) (hr : r ∉ U) (hs : s ∉ V)
    (flat : ∀ i ∈ U, ∀ j ∈ V, D x j * E j i * (D i y * E y x) = 1) :
    pairing D E V r x = 0 ∨ pairing E D U y s = 0 := by
  let g := fun j => E j x
  let f := fun i => E y i * D x y
  have rankOne : ∀ i ∈ U, ∀ j ∈ V, E j i = g j * f i := by
    intro i hi j hj
    calc
      E j i = E j i * (D x j * E j x) * (D i y * E y i) * (D x y * E y x) := by
        rw [unit x hx j hj, unit i hi y hy, unit x hx y hy, mul_one, mul_one, mul_one]
      _ = g j * f i * (D x j * E j i * (D i y * E y x)) := by
        unfold g f
        ac_rfl
      _ = g j * f i := by rw [flat i hi j hj, mul_one]
  have z := sameAxis two cube (by simpa only [Reversible, inv_neg, inv_one] using rev)
    rankOne hr hs
  rcases z with z | z
  · left
    simpa [Matrix.mulVec, dotProduct, Set.indicator, mul_ite, pairing, g] using z
  right
  have p : (U.indicator f ᵥ* D) s = pairing E D U y s * D x y := by
    unfold Matrix.vecMul dotProduct pairing
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ U
    · simp only [Set.indicator_of_mem hi, ite_eq_left hi, f]
      ac_rfl
    simp [hi]
  have nz : D x y ≠ 0 := by
    intro h
    have h' := unit x hx y hy
    simp [h] at h'
  exact (mul_eq_zero.mp (p.symm.trans z)).resolve_right nz

omit [Fintype X] in
private theorem pairStar [StarRing K] (dual : E = Dᴴ) :
    star (pairing D E V x r) = pairing D E V r x := by
  subst E
  rw [pairing, pairing, star_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ V <;> simp [hj, mul_comm]

private theorem otherBit {a b t : Bool} (ab : a ≠ b) (at' : a ≠ t) : b = t := by
  cases a <;> cases b <;> cases t <;> simp_all

omit [Fintype X] in
private theorem orient [StarRing K] (dual : E = Dᴴ)
    (hx : x ∈ U) (hr : r ∈ U) (diff : d x ≠ d r) (edge : pairing D E V x r ≠ 0)
    (t : Bool) :
    ∃ i ∈ child U d t, ∃ k ∉ child U d t, pairing D E V i k ≠ 0 ∧
      pairing D E V k i ≠ 0 := by
  have back : pairing D E V r x ≠ 0 := by
    rw [← pairStar dual]
    exact star_ne_zero.mpr edge
  by_cases h : d x = t
  · exact ⟨x, ⟨hx,h⟩, r, fun z => diff (h.trans z.2.symm), edge, back⟩
  exact ⟨r, ⟨hr,otherBit diff h⟩, x, fun z => h z.2, back, edge⟩

omit [Fintype X] in
private theorem weightNonzero [CharZero K] (h : y ∈ V) : weight K V ≠ 0 := by
  let S := Finset.univ.filter fun j => j ∈ V
  have card : 0 < S.card := Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have w : weight K V = (S.card : K) := by
    unfold weight
    rw [← Finset.sum_filter]
    simp [S]
  rw [w]
  exact Nat.cast_ne_zero.mpr card.ne'

/-- Two actual opposite row children and two actual opposite column children
cannot simultaneously witness an edge on the other mother. Restrictions
outside the four children are recovered from the twists, not postulated. -/
theorem noJump [CharZero K] [StarRing K]
    (dual : E = Dᴴ)
    (unit : ∀ i ∈ U, ∀ j ∈ V, D i j * E j i = 1)
    (box : BinaryBox D E U V d e)
    (cube : D * E * D = m • D)
    (rowTwists : ∀ t, Reversible D E m (child U d t) V)
    (colTwists : ∀ t, Reversible D E m U (child V e t))
    (hx : x ∈ U) (hr : r ∈ U) (hy : y ∈ V) (hs : s ∈ V)
    (dx : d x ≠ d r) (ey : e y ≠ e s)
    (row : pairing D E V x r ≠ 0) (col : pairing E D U y s ≠ 0) : False := by
  have sign : (-1 : K) ≠ 1 := by
    intro eq
    have h : (2 : K) = 0 := by
      have z := neg_add_cancel (1 : K)
      rwa [eq, one_add_one_eq_two] at z
    exact two_ne_zero h
  have dual' : D = Eᴴ := by rw [dual, conjTranspose_conjTranspose]
  have bc := orient dual' hy hs ey col
  have outsideRow : ∀ t, ∀ z ∉ U, pairing D E (child V e t) z x = 0 := by
    intro t z hz
    obtain ⟨j,hj,l,hl,nz,_⟩ := bc t
    refine (flatExclusion sign (fun i hi k hk => unit i hi k (by exact hk.1))
      cube (colTwists t) hx hj hz hl ?_).resolve_right nz
    intro i hi k hk
    rw [box x hx i hi k hk.1 j hj.1, ite_eq_right]
    exact fun h => h.2 (hk.2.trans hj.2.symm)
  have outsideCol : ∀ j ∉ V, ∀ l ∈ V, pairing E D U j l = 0 := by
    intro j hj l hl
    have each (t : Bool) : pairing E D (child U d t) l j = 0 := by
      obtain ⟨i,hi,k,hk,_,nz⟩ := orient dual hx hr dx row t
      refine (flatExclusion sign (fun a ha b hb => unit a (by exact ha.1) b hb)
        cube (rowTwists t) hi hl hk hj ?_).resolve_left nz
      intro a ha b hb
      rw [box i hi.1 a ha.1 b hb l hl, ite_eq_right]
      exact fun h => h.1 (hi.2.trans ha.2.symm)
    rw [← pairStar dual', pairSplit d j, each, each, add_zero, star_zero]
  let dir := fun z => decide (d x ≠ d z)
  have law : BinaryRatio D E U V x dir e := by
    intro z hz j hj l hl
    simpa [dir] using box x hx z hz j hj l hl
  have opp : weight K (child U dir true) ≠ 0 :=
    weightNonzero (y := r) ⟨hr,by simp [dir, dx]⟩
  have both (t : Bool) : weight K (child V e t) ≠ 0 := by
    obtain ⟨j,hj,_⟩ := bc t
    exact weightNonzero hj
  have bal := balance cube outsideRow outsideCol (unit x hx) law two_ne_zero opp both
  exact row (law.offDiagonal (both false) bal hr (by simp [dir, dx]))

end A11.TwoGate

