module

public import MusicConjectures.Chords.BCIReeF4Commutators
public import Mathlib.FieldTheory.Finite.Basic
import all TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.SpecialMap

/-!
# The fixed points of the Steinberg endomorphism of `F₄` on the positive root groups

The Ree groups `²F₄(q)`, `q = 2^(2m+1)`, are made of the fixed points of the odd power `2m + 1` of
the special isogeny of `F₄`. The file gives this endomorphism `reeEnd K m` on the root groups: it
sends the root element `x i u` to `x (rho i) (u ^ (2 ^ m * reeExp i))`, where `rho` exchanges the
long roots and the short roots. For a list of positive roots made of pairs `i, rho i` such that each
root group normalises the group of the next ones (`isPaired`), the map `w ↦ w * (F w)⁻¹` is onto
the group of the list (`exists_mul_map_inv_eq`), so that each first coordinate in the field with
`q` elements is that of a fixed element (`exists_fixed`).

R. Steinberg, *Lectures on Chevalley Groups*, University Lecture Series 66, American Mathematical
Society, 2016, §11; R. W. Carter, *Simple Groups of Lie Type*, Wiley, 1972, Chapters 12-13.
-/

@[expose] public section

open Multiplicative
open scoped commutatorElement

namespace TauCeti.F4ShortRoot

open DynkinType

/-! ### The Steinberg endomorphism on the root groups -/

/-- The permutation of the roots of the special isogeny: Tau Ceti's `f4SpecialIsogenyIndex`, with
a table that computes. -/
def rho : Fin 48 → Fin 48 :=
  ![3, 2, 1, 0, 10, 7, 13, 5, 16, 11, 4, 9,
    15, 6, 18, 12, 8, 21, 14, 22, 23, 17, 19, 20,
    27, 26, 25, 24, 34, 31, 37, 29, 40, 35, 28, 33,
    39, 30, 42, 36, 32, 45, 38, 46, 47, 41, 43, 44]

theorem rho_eq (i : Fin 48) : f4SpecialIsogenyIndex i = rho i := by
  decide +revert

theorem rho_rho (i : Fin 48) : rho (rho i) = i := by
  decide +revert

/-- The exponent of the special isogeny: 1 on the long roots and 2 on the short roots. -/
def reeExp (i : Fin 48) : ℕ := (rootLen (rho i)).toNat

theorem reeExp_mul (i : Fin 48) : reeExp i * reeExp (rho i) = 2 := by
  decide +revert

theorem reeExp_eq (i : Fin 48) : reeExp i = 2 ^ (reeExp i - 1) := by
  decide +revert

variable (K : Type) [Field K] [Algebra (ZMod 2) K] [IsAlgClosed K] (m : ℕ)

theorem specialIsogenyEnd_x (i : Fin 48) (u : K) :
    specialIsogenyEnd K (x i u) = x (rho i) (u ^ reeExp i) := by
  refine (specialIsogenyEnd_rootSubgroupPoints K i u).trans ?_
  rw [show isogenyPerm i = rho i from (f4SpecialIsogenyIndexEquiv_apply i).trans (rho_eq i),
    rho_eq, ← rootLen_eq]
  rfl

/-- The Steinberg endomorphism whose fixed points are the group `²F₄(2^(2m+1))`: the power `2m + 1`
of the special isogeny. -/
noncomputable def reeEnd : chevalleyDatum.points K →* chevalleyDatum.points K :=
  HPow.hPow (α := Monoid.End (chevalleyDatum.points K)) (specialIsogenyEnd K) (2 * m + 1)

theorem isBased_reeEnd : chevalleyDatum.IsBased (reeEnd K m) :=
  (isBased_specialIsogenyEnd K).pow _

theorem reeEnd_x (i : Fin 48) (u : K) :
    reeEnd K m (x i u) = x (rho i) (u ^ (2 ^ m * reeExp i)) := by
  induction m generalizing u with
  | zero =>
    rw [reeEnd, mul_zero, zero_add, pow_zero, one_mul]
    exact specialIsogenyEnd_x K i u
  | succ m ih =>
    have h : reeEnd K (m + 1) (x i u) =
        reeEnd K m (specialIsogenyEnd K (specialIsogenyEnd K (x i u))) :=
      DFunLike.congr_fun ((pow_add (M := Monoid.End (chevalleyDatum.points K))
        (specialIsogenyEnd K) (2 * m + 1) 2).trans (congrArg _ (pow_two _))) (x i u)
    rw [h, specialIsogenyEnd_x, specialIsogenyEnd_x, rho_rho, ← pow_mul, reeExp_mul, ih, ← pow_mul]
    congr 2
    ring

/-- The number of elements of the field of the group `²F₄(q)`. -/
abbrev reeOrder : ℕ := 2 ^ (2 * m + 1)

variable {K m}

omit [Algebra (ZMod 2) K] [IsAlgClosed K] in
theorem pow_pow_reeExp (i : Fin 48) (u : K) :
    (u ^ (2 ^ m * reeExp i)) ^ (2 ^ m * reeExp (rho i)) = u ^ reeOrder m := by
  rw [← pow_mul]
  congr 1
  calc 2 ^ m * reeExp i * (2 ^ m * reeExp (rho i)) =
      2 ^ m * 2 ^ m * (reeExp i * reeExp (rho i)) := by ring
    _ = _ := by rw [reeExp_mul, reeOrder]; ring

variable [CharP K 2]

omit [Algebra (ZMod 2) K] [IsAlgClosed K] in
theorem add_pow_reeExp (i : Fin 48) (u v : K) :
    (u + v) ^ (2 ^ m * reeExp i) = u ^ (2 ^ m * reeExp i) + v ^ (2 ^ m * reeExp i) := by
  rw [reeExp_eq, ← pow_add]
  exact add_pow_char_pow u v 2 _

omit [CharP K 2] in
theorem two_pow_mul_reeExp_ne_zero (i : Fin 48) : 2 ^ m * reeExp i ≠ 0 := by
  rw [reeExp_eq]; positivity

/-! ### Lists of pairs of roots -/

/-- The list is made of pairs `i, rho i`, and each root group normalises the group of the next
ones, also if the roots of a pair are exchanged. -/
def isPaired : List (Fin 48) → Bool
  | [] => true
  | [_] => false
  | i :: j :: l => j = rho i && isChain (i :: j :: l) && isChain (i :: l) && isPaired l

theorem isPaired_cons {i j : Fin 48} {l : List (Fin 48)} : isPaired (i :: j :: l) ↔
    j = rho i ∧ isChain (i :: j :: l) ∧ isChain (i :: l) ∧ isPaired l := by
  simp [isPaired, and_assoc]

theorem rho_mem_of_isPaired : ∀ {l : List (Fin 48)}, isPaired l → ∀ i ∈ l, rho i ∈ l
  | [], _ => by simp
  | [_], h => by simp [isPaired] at h
  | i :: j :: l, h => by
    rw [isPaired_cons] at h
    obtain ⟨rfl, -, -, h⟩ := h
    intro k hk
    rcases List.mem_cons.1 hk with rfl | hk
    · simp
    rcases List.mem_cons.1 hk with rfl | hk
    · simp [rho_rho]
    · simp [rho_mem_of_isPaired h k hk]

omit [CharP K 2] in
theorem reeEnd_mem_partPoints {l l' : List (Fin 48)} (h : ∀ i ∈ l, rho i ∈ l')
    {g : chevalleyDatum.points K} (hg : g ∈ partPoints K l) : reeEnd K m g ∈ partPoints K l' := by
  have : partPoints K l ≤ (partPoints K l').comap (reeEnd K m) :=
    partPoints_le_iff.2 fun i hi u => by
      rw [Subgroup.mem_comap, reeEnd_x]
      exact x_mem_partPoints (h i hi) _
  exact this hg

omit [Algebra (ZMod 2) K] [IsAlgClosed K] in
/-- The two root groups of a pair commute modulo the group of the next roots. -/
theorem commutatorElement_pair_mem {i j : Fin 48} {l : List (Fin 48)} (h : isPaired (i :: j :: l))
    (u v : K) : ⁅x j u, x i v⁆ ∈ partPoints K l := by
  rw [isPaired_cons] at h
  obtain ⟨-, h1, h2, -⟩ := h
  have h1' := isChain_cons.1 h1
  have h2' := isChain_cons.1 h2
  have h3 := isChain_cons.1 h1'.2.2.2
  rw [← commutatorElement_inv]
  refine inv_mem (commutatorElement_x_mem h1'.1 h3.1 (fun k hk w => x_mem_partPoints
    ((List.mem_cons.1 (combIn_iff.1 h1'.2.2.1 j (by simp) k hk)).resolve_left ?_) w) v u)
  rintro rfl
  have h4 := (rootCode_pos_iff i).2 h1'.1
  have h5 := (rootCode_pos_iff k).2 h3.1
  have h6 := isComb_iff.1 hk
  omega

omit [Algebra (ZMod 2) K] [IsAlgClosed K] in
/-- In the group of a list of pairs, an element whose two first coordinates are known up to the
group of the next roots. -/
theorem mem_of_mem_of_mem {i j : Fin 48} {l : List (Fin 48)} (h : isPaired (i :: j :: l))
    {g : chevalleyDatum.points K} (h1 : g ∈ partPoints K (j :: l))
    (h2 : g ∈ partPoints K (i :: l)) : g ∈ partPoints K l := by
  rw [isPaired_cons] at h
  obtain ⟨c, n, hn, rfl⟩ := exists_eq_mul_of_mem h.2.2.1 h2
  have e : x i c * n = x i 0 * (x i c * n) := by rw [x_zero, one_mul]
  have h3 : c = 0 := x_mul_inj h.2.1 (partPoints_mono (List.subset_cons_self _ _) hn) h1 e
  rw [h3, x_zero, one_mul]
  exact hn

/-- A fixed element without first coordinate is in the group of the next pairs. -/
theorem mem_of_fixed {i j : Fin 48} {l : List (Fin 48)} (h : isPaired (i :: j :: l))
    {g : chevalleyDatum.points K} (hF : reeEnd K m g = g) (h1 : g ∈ partPoints K (j :: l)) :
    g ∈ partPoints K l := by
  refine mem_of_mem_of_mem h h1 ?_
  rw [← hF]
  rw [isPaired_cons] at h
  obtain ⟨rfl, -, -, h⟩ := h
  refine reeEnd_mem_partPoints (fun k hk => ?_) h1
  rcases List.mem_cons.1 hk with rfl | hk
  · simp [rho_rho]
  · simp [rho_mem_of_isPaired h k hk]

omit [Algebra (ZMod 2) K] [IsAlgClosed K] in
theorem x_mem_normalizer_of_isPaired {i j : Fin 48} {l : List (Fin 48)}
    (h : isPaired (i :: j :: l)) (u : K) :
    x i u ∈ Subgroup.normalizer (partPoints K l : Set (chevalleyDatum.points K)) ∧
      x j u ∈ Subgroup.normalizer (partPoints K l : Set (chevalleyDatum.points K)) := by
  rw [isPaired_cons] at h
  have h1 := isChain_cons.1 h.2.2.1
  have h2 := isChain_cons.1 (isChain_cons.1 h.2.1).2.2.2
  exact ⟨x_mem_normalizer h1.1 (lt_of_isChain h1.2.2.2) h1.2.2.1 u,
    x_mem_normalizer h2.1 (lt_of_isChain h2.2.2.2) h2.2.2.1 u⟩

/-- The coordinates of a fixed element on the first pair. -/
theorem coord_of_fixed {i j : Fin 48} {l : List (Fin 48)} (h : isPaired (i :: j :: l))
    {c : K} {n : chevalleyDatum.points K} (hn : n ∈ partPoints K (j :: l))
    (hF : reeEnd K m (x i c * n) = x i c * n) :
    c ^ reeOrder m = c ∧
      ∃ n' ∈ partPoints K l, x i c * n = x j (c ^ (2 ^ m * reeExp i)) * (x i c * n') := by
  have h' := isPaired_cons.1 h
  obtain ⟨rfl, h1, h2, h3⟩ := h'
  have h1' := isChain_cons.1 h1
  obtain ⟨d, n', hn', rfl⟩ := exists_eq_mul_of_mem h1'.2.2.2 hn
  set c' := c ^ (2 ^ m * reeExp i) with hc'
  set d' := d ^ (2 ^ m * reeExp (rho i)) with hd'
  have hF' : reeEnd K m n' ∈ partPoints K l :=
    reeEnd_mem_partPoints (rho_mem_of_isPaired h3) hn'
  have hcomm (a b : K) := commutatorElement_pair_mem h a b
  have e : x i c * (x (rho i) d * n') = x i d' * (x (rho i) c' *
      ((x (rho i) c')⁻¹ * ((x i d')⁻¹ * ⁅x (rho i) c', x i d'⁆ * x i d') * x (rho i) c' *
        reeEnd K m n')) := by
    refine hF.symm.trans ?_
    rw [map_mul, map_mul, reeEnd_x, reeEnd_x, rho_rho, ← hc', ← hd']
    simp only [commutatorElement_def]
    group
  have hN := x_mem_normalizer_of_isPaired h (K := K)
  have hk : (x (rho i) c')⁻¹ * ((x i d')⁻¹ * ⁅x (rho i) c', x i d'⁆ * x i d') * x (rho i) c' *
      reeEnd K m n' ∈ partPoints K l :=
    mul_mem ((Subgroup.mem_normalizer_iff''.1 (hN c').2 _).1
      ((Subgroup.mem_normalizer_iff''.1 (hN d').1 _).1 (hcomm c' d'))) hF'
  have h4 : c = d' := x_mul_inj h1 (mul_mem (x_mem_partPoints (by simp) _)
      (partPoints_mono (List.subset_cons_self _ _) hn'))
    (mul_mem (x_mem_partPoints (by simp) _) (partPoints_mono (List.subset_cons_self _ _) hk)) e
  rw [← h4] at e
  have h5 : d = c' := x_mul_inj h1'.2.2.2 hn' (h4 ▸ hk) (mul_left_cancel e)
  refine ⟨by rw [← pow_pow_reeExp i, ← hc', ← h5, ← hd', ← h4], _,
    mul_mem ((Subgroup.mem_normalizer_iff''.1 (hN c).1 _).1
      ((Subgroup.mem_normalizer_iff''.1 (hN c').2 _).1 (inv_mem (hcomm c' c)))) hn', ?_⟩
  rw [h5]
  simp only [commutatorElement_def]
  group

omit [CharP K 2] [Algebra (ZMod 2) K] in
theorem exists_sub_pow_eq (p : K) : ∃ c : K, c - c ^ reeOrder m = p := by
  have hq : 1 < reeOrder m := Nat.one_lt_two_pow (by omega)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root
    ((Polynomial.X ^ reeOrder m - Polynomial.X : Polynomial K) + Polynomial.C p) (by
      refine (Polynomial.natDegree_pos_iff_degree_pos.1 ?_).ne'
      rw [Polynomial.natDegree_add_C, Polynomial.natDegree_X_pow_sub_X hq]
      omega)
  refine ⟨c, ?_⟩
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hc
  linear_combination -hc

/-- Lang's theorem for the group of a list of pairs: the map `w ↦ w * (F w)⁻¹` is onto. -/
theorem exists_mul_map_inv_eq : ∀ {l : List (Fin 48)}, isPaired l →
    ∀ {w : chevalleyDatum.points K}, w ∈ partPoints K l →
      ∃ w' ∈ partPoints K l, w' * (reeEnd K m w')⁻¹ = w
  | [], _, w, hw => ⟨1, one_mem _, by
      have : partPoints K [] ≤ ⊥ := partPoints_le_iff.2 (by simp)
      rw [Subgroup.mem_bot.1 (this hw)]; simp⟩
  | [_], h, _, _ => by simp [isPaired] at h
  | i :: j :: l, h, w, hw => by
    have h' := isPaired_cons.1 h
    obtain ⟨rfl, h1, h2, h3⟩ := h'
    have h1' := isChain_cons.1 h1
    obtain ⟨p, n, hn, rfl⟩ := exists_eq_mul_of_mem h1 hw
    obtain ⟨r, n, hn', rfl⟩ := exists_eq_mul_of_mem h1'.2.2.2 hn
    obtain ⟨c, hc⟩ := exists_sub_pow_eq (m := m) (p + r ^ (2 ^ m * reeExp (rho i)))
    set c' := c ^ (2 ^ m * reeExp i) with hc'
    set d := r + c' with hd
    set d' := d ^ (2 ^ m * reeExp (rho i)) with hd'
    have hpc : p - c = -d' := by
      rw [hd', hd, add_pow_reeExp, hc', pow_pow_reeExp]
      linear_combination -hc
    have hN := x_mem_normalizer_of_isPaired h (K := K)
    have hwl : (x i c * x (rho i) d)⁻¹ * (x i p * (x (rho i) r * n)) *
        reeEnd K m (x i c * x (rho i) d) ∈ partPoints K l := by
      have e : (x i c * x (rho i) d)⁻¹ * (x i p * (x (rho i) r * n)) *
          reeEnd K m (x i c * x (rho i) d) = ⁅x (rho i) (-d), x i (-d')⁆ *
            ((x i d')⁻¹ * ((x (rho i) c')⁻¹ * n * x (rho i) c') * x i d') := by
        rw [map_mul, reeEnd_x, reeEnd_x, rho_rho, ← hc', ← hd', ← hpc]
        have e1 : x i d' = (x i (p - c))⁻¹ := by rw [hpc, x_neg, inv_inv]
        have e2 : x (rho i) r = x (rho i) d * (x (rho i) c')⁻¹ := by
          rw [← x_neg, ← x_add, hd]; congr 1; ring
        have e3 : x i p = x i c * x i (p - c) := by rw [← x_add]; congr 1; ring
        rw [e1, e2, e3, x_neg]
        simp only [commutatorElement_def]
        group
      rw [e]
      exact mul_mem (commutatorElement_pair_mem h _ _)
        ((Subgroup.mem_normalizer_iff''.1 (hN d').1 _).1
          ((Subgroup.mem_normalizer_iff''.1 (hN c').2 _).1 hn'))
    obtain ⟨w', hw', e⟩ := exists_mul_map_inv_eq h3 hwl
    refine ⟨x i c * x (rho i) d * w', mul_mem (mul_mem (x_mem_partPoints (by simp) _)
      (x_mem_partPoints (by simp) _)) (partPoints_mono (fun k hk => by simp [hk]) hw'), ?_⟩
    rw [map_mul, mul_inv_rev, mul_assoc, ← mul_assoc w', e]
    group

/-- Each element of the field with `q` elements is the first coordinate of a fixed element. -/
theorem exists_fixed {i j : Fin 48} {l : List (Fin 48)} (h : isPaired (i :: j :: l)) {c : K}
    (hc : c ^ reeOrder m = c) :
    ∃ n ∈ partPoints K (j :: l), reeEnd K m (x i c * n) = x i c * n := by
  have h' := isPaired_cons.1 h
  obtain ⟨rfl, -, -, h3⟩ := h'
  set c' := c ^ (2 ^ m * reeExp i) with hc'
  have hN := x_mem_normalizer_of_isPaired h (K := K)
  have e : reeEnd K m (x i c * x (rho i) c') = x (rho i) c' * x i c := by
    rw [map_mul, reeEnd_x, reeEnd_x, rho_rho, ← hc', hc', pow_pow_reeExp, hc]
  have hw : (x i c * x (rho i) c')⁻¹ * reeEnd K m (x i c * x (rho i) c') ∈ partPoints K l := by
    rw [e]
    have := (Subgroup.mem_normalizer_iff''.1 (hN c').2 _).1
      ((Subgroup.mem_normalizer_iff''.1 (hN c).1 _).1 (commutatorElement_pair_mem h c' c))
    convert this using 1
    simp only [commutatorElement_def]
    group
  obtain ⟨w, hw, e'⟩ := exists_mul_map_inv_eq (m := m) h3 hw
  refine ⟨x (rho i) c' * w, mul_mem (x_mem_partPoints (by simp) _)
    (partPoints_mono (List.subset_cons_self _ _) hw), ?_⟩
  rw [← mul_assoc, map_mul]
  calc _ = x i c * x (rho i) c' * ((x i c * x (rho i) c')⁻¹ *
        reeEnd K m (x i c * x (rho i) c')) * reeEnd K m w := by group
    _ = _ := by rw [← e']; group

end TauCeti.F4ShortRoot
