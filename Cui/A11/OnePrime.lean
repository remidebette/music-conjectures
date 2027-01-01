module

public import Cui.A11.Capacity
public import Cui.A11.Complement
public import Cui.Triple.ExcludeSingle
public import Cui.Triple.AllPowers

/-!
Reduction to one retained coordinate. The selected levels are the union
of first-difference levels of ALL real partners of one fixed spectrum.
For odd cardinality the dyadic coordinate is still present throughout.
-/

@[expose] public section

namespace A11
open TriplePriority TriplePriority.Nonstar Finset

variable {N p a c m : ℕ} [NeZero N] {A B : Finset (ZMod N)}

/-- Index j denotes the reflected zero-based level a-1-j on the row side. -/
noncomputable def levels (B : Finset (ZMod N)) (hp : p.Prime) (a : ℕ) : Finset ℕ := by
  classical
  exact (range a).filter fun j => ∃ A : Finset (ZMod N),
    SpectralPair A B ∧ Split A (pTreeDigit hp) (a-1-j)

theorem mem_levels (hp : p.Prime) (a j : ℕ) :
    j ∈ levels B hp a ↔ j < a ∧ ∃ A : Finset (ZMod N),
      SpectralPair A B ∧ Split A (pTreeDigit hp) (a-1-j) := by
  classical
  simp only [levels,mem_filter,mem_range]

theorem marks_of_separation (hp : p.Prime) (hd : p^a ∣ N)
    (hs : SpectralPair A B) {x y : A} (hne : x.val.val % p^a ≠ y.val.val % p^a) :
    Marked (p := p) N (fun j => a-1-j) (levels B hp a) x.val y.val := by
  classical
  have hex : ∃ i, i < a ∧ digit p i x.val ≠ digit p i y.val := by
    by_contra! h
    exact hne ((prefix_eq_iff_digits hp.pos _ _ _).mpr h)
  let i := Nat.find hex
  obtain ⟨hi,hne'⟩ : i < a ∧ digit p i x.val ≠ digit p i y.val := Nat.find_spec hex
  have low : x.val.val % p^i = y.val.val % p^i := by
    apply (prefix_eq_iff_digits hp.pos _ _ _).mpr
    intro k hk
    by_contra h
    exact Nat.find_min hex hk ⟨hk.trans hi,h⟩
  have high : x.val.val % p^(i+1) ≠ y.val.val % p^(i+1) :=
    fun e => hne' ((prefix_eq_iff_digits hp.pos _ _ _).mp e i (Nat.lt_succ_self _))
  have rev : a-1-(a-1-i) = i := by omega
  have mem : a-1-i ∈ levels B hp a := by
    rw [mem_levels,rev]
    exact ⟨by omega,A,hs,y.val,y.property,x.val,
      (pTree_node hp i _ _).mpr ⟨x.property,low⟩,fun e => hne' (congrArg Fin.val e)⟩
  refine ⟨a-1-i,mem,?_⟩
  dsimp
  rw [rev]
  exact ⟨(pow_dvd_pow p hi).trans hd,low,high⟩

/-- A pure p-power modulus, including the binary case, needs only the
cyclotomic upper bound and no assumption about the factorization of m. -/
theorem prime_modulus_power (hp : p.Prime) (hN : N = p^a) (hm : 0 < m) :
    CommonAt N m := by
  apply common_two_codes hp.pos (Nat.zero_lt_one) (fun j => a-1-j) id
  intro B hB
  have hd : p^a ∣ N := hN.symm.dvd
  have dvd : p^(levels B hp a).card ∣ B.card := by
    apply power_dvd_card_of_zero_orders hp
    intro j hj
    obtain ⟨hj,A,hs,x,hx,y,hy,ne⟩ := (mem_levels hp a j).mp hj
    have hy' := ((pTree_node hp _ x y).mp hy).1
    have depth := pTree_depth hp hd (show a-1-j < a by omega) hy ne
    rw [show a-1-(a-1-j) = j by omega] at depth
    refine ⟨y-x, ?_, hs.symm.2 y hy' x hx (fun h => ne (by rw [h]))⟩
    have eq (k : ℕ) : addOrderOf (y-x) ∣ k ↔ p^(j+1) ∣ k := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul, mul_comm,
        ← ZMod.natCast_zmod_val (y-x), ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact (show N ∣ (y-x).val*k ↔ p^a ∣ (y-x).val*k by exact hN ▸ Iff.rfl).trans
        ((pDepth_kill_iff hp a y x k).trans (by rw [depth]))
    exact Nat.dvd_antisymm ((eq _).mpr dvd_rfl) ((eq _).mp dvd_rfl)
  refine ⟨levels B hp a,∅,by simpa using Nat.le_of_dvd hm (hB ▸ dvd),?_⟩
  intro A hs x y hxy
  left
  apply marks_of_separation hp hd hs
  intro e
  have e' : N ∣ (x.val-y.val).val := hN.dvd.trans ((residue_dvd_iff hd _ _).mpr e)
  rw [← ZMod.natCast_eq_zero_iff,ZMod.natCast_zmod_val,sub_eq_zero] at e'
  exact hxy (Subtype.ext e')

/-- On a single odd axis with an arbitrary binary factor, each witnessed
level forces equal sibling parities on B. One odd path at all unmarked
levels already gives the sharp capacity bound. -/
theorem odd_axis (hp : p.Prime) (hp2 : 2 < p) (hN : N = 2^c * p^a)
    (hm : Odd m) : CommonAt N m := by
  have hN' : N = 2^c*(p^a*1) := by simpa using hN
  have hd : p^a ∣ N := (dvd_mul_left _ _).trans hN.symm.dvd
  have hp1 : ¬p ∣ 1 := hp.not_dvd_one
  apply common_two_codes hp.pos Nat.zero_lt_one (fun j => a-1-j) id
  intro B hB
  have ho : Odd B.card := hB.symm ▸ hm
  have cap := parity_capacity B (pTreeDigit hp) (Nat.odd_iff.mp ho) (levels B hp a)
  have size : p^(levels B hp a).card ≤ B.card := by
    apply cap
    intro j hj
    obtain ⟨hj,A,hs,x,hx,y,hy,ne⟩ := (mem_levels hp a j).mp hj
    have hy' := ((pTree_node hp _ x y).mp hy).1
    have hz : mask B (y-x) = 0 := hs.symm.2 _ hy' _ hx (fun h => ne (by rw [h]))
    have hz' := modZero_same_cofactor hp hp2 hN' hp1 (by simp [Nat.mod_one]) hz
    rw [pTree_depth hp hd (show a-1-j < a by omega) hy ne,
      show a-1-(a-1-j) = j by omega] at hz'
    exact pTree_balanced hp hp2 j hz'
  refine ⟨levels B hp a,∅,by simpa [hB] using size,?_⟩
  intro A hs x y hxy
  left
  apply marks_of_separation hp hd hs
  intro e
  exact hxy (Subtype.ext (fixed_cofactor_injective hs.symm (hs.1.symm ▸ ho)
    hp hN' hp1 x.property y.property (by simp [Nat.mod_one]) e))

end A11
