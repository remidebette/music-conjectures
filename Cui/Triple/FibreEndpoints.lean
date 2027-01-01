module

public import Cui.Triple.Endpoint
public import Cui.Triple.DigitPhase

/-!
# Branch endpoints in actual spectral fibres

The binary coordinate is discarded only for distinguishing points.
The order of the p-digits is least significant first. The endpoint
and determinant bounds remain explicit numerical inputs.
-/

@[expose] public section

namespace TriplePriority
open Finset

variable {N p a c L : ℕ} {A B : Finset (ZMod N)}

/-- Rows incident to a first difference at position s in their L-fibre. -/
noncomputable def fibreEnds (A : Finset (ZMod N)) (p L s : ℕ) : Finset A := by
  classical
  exact univ.filter fun x : A => ∃ y : A,
    x.val.val % p^(s+1) ≠ y.val.val % p^(s+1) ∧
    x.val.val % p^s = y.val.val % p^s ∧ x.val.val % L = y.val.val % L

theorem mem_fibreEnds (A : Finset (ZMod N)) (p L s : ℕ) (x : A) :
    x ∈ fibreEnds A p L s ↔ ∃ y : A,
      x.val.val % p^(s+1) ≠ y.val.val % p^(s+1) ∧
      x.val.val % p^s = y.val.val % p^s ∧ x.val.val % L = y.val.val % L := by
  classical
  simp only [fibreEnds,mem_filter,mem_univ,true_and]

theorem prefix_eq_iff_digits (hp : 0 < p) (x y : ZMod N) (s : ℕ) :
    x.val % p^s = y.val % p^s ↔ ∀ j < s, digit p j x = digit p j y := by
  constructor
  · intro he j hj
    have hd : p^(j+1) ∣ p^s := pow_dvd_pow p hj
    rw [digit_eq_mod,digit_eq_mod,← Nat.mod_mod_of_dvd x.val hd,he,
      Nat.mod_mod_of_dvd y.val hd]
  intro h
  induction s with
  | zero => simp [Nat.mod_one]
  | succ s ih =>
    have hl := ih (fun j hj => h j (by omega))
    let z := x.val % p^s
    let i : Fin p := ⟨digit p s x,Nat.mod_lt _ hp⟩
    have hz : z < p^s := Nat.mod_lt _ (pow_pos hp s)
    have hx := (child_residue_iff hp hz x.val i).mpr ⟨rfl,rfl⟩
    have hy := (child_residue_iff hp hz y.val i).mpr ⟨hl.symm,(h s (by omega)).symm⟩
    exact hx.trans hy.symm

private def fibreLabel (hL : 0 < L) (x : A) : Fin L :=
  ⟨x.val.val % L, Nat.mod_lt _ hL⟩

private def digitCode (hp : 0 < p) (j : Fin a) (x : A) : Fin p :=
  ⟨digit p j.val x.val, Nat.mod_lt _ hp⟩

private theorem branches_iff_fibreEnds (hp : 0 < p) (hL : 0 < L) (i : Fin a) (x : A) :
    i ∈ Endpoint.branches univ (fibreLabel hL) (digitCode hp) x ↔
      x ∈ fibreEnds A p L i.val := by
  classical
  rw [mem_fibreEnds, Endpoint.branches,mem_filter]
  constructor
  · rintro ⟨_,y,_,hlabel,hne,hpre⟩
    refine ⟨y,?_,?_,congrArg Fin.val hlabel.symm⟩
    · intro he
      apply hne
      exact Fin.ext (((prefix_eq_iff_digits hp _ _ _).mp he i.val (by omega)).symm)
    · apply (prefix_eq_iff_digits hp _ _ _).mpr
      intro j hj
      exact congrArg Fin.val (hpre ⟨j,hj.trans i.isLt⟩ hj).symm
  · rintro ⟨y,hne,hpre,hlabel⟩
    refine ⟨mem_univ _,y,mem_univ _,Fin.ext hlabel.symm,?_,?_⟩
    · intro he
      apply hne
      apply (prefix_eq_iff_digits hp _ _ _).mpr
      intro j hj
      by_cases hji : j = i.val
      · subst j
        exact congrArg Fin.val he.symm
      exact (prefix_eq_iff_digits hp _ _ _).mp hpre j (by omega)
    · intro j hj
      exact Fin.ext (((prefix_eq_iff_digits hp _ _ _).mp hpre j.val hj).symm)

variable [NeZero N]

/-- The odd projection is injective, expressed directly in terms of the
two odd residue labels. -/
theorem fibre_labels_injective (hs : SpectralPair A B)
    (hp : p.Prime) (ho : 2 < p) (hN : N = 2^c*(p^a*L)) (hL : ¬ p ∣ L)
    (hodd : Odd (p^a*L)) (hm : A.card = p*L)
    (x y : A) (hxy : x.val.val % L = y.val.val % L)
    (hpw : x.val.val % p^a = y.val.val % p^a) : x = y := by
  let _ : NeZero (p^a*L) := ⟨fun h => NeZero.ne N (by rw [hN,h,mul_zero])⟩
  have hd : p^a*L ∣ N := (dvd_mul_left _ _).trans hN.symm.dvd
  have hd1 : p^a ∣ N := (dvd_mul_right _ _).trans hd
  have hd2 : L ∣ N := (dvd_mul_left _ _).trans hd
  have hcop := (hp.coprime_iff_not_dvd.mpr hL).pow_left a
  have he := hcop.mul_dvd_of_dvd_of_dvd ((residue_dvd_iff hd1 _ _).mpr hpw)
    ((residue_dvd_iff hd2 _ _).mpr hxy)
  let π := ZMod.castHom hd (ZMod (p^a*L))
  have h2 : ¬2 ∣ A.card := by
    rw [hm]
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with h | h
    · exact ho.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h)
    · exact Nat.not_even_iff_odd.mpr hodd
        (even_iff_two_dvd.mpr (dvd_mul_of_dvd_right h _))
  rw [← ZMod.natCast_eq_zero_iff, ← map_natCast π, ZMod.natCast_zmod_val, map_sub, sub_eq_zero] at he
  exact Subtype.ext (spectral_inj Nat.prime_two hN h2 hs x.property y.property he)

/-- Different rows in the same fibre have one well-defined first
difference on the p-axis, even when their dyadic labels differ. -/
theorem fibre_first_diff (hs : SpectralPair A B)
    (hp : p.Prime) (ho : 2 < p) (hN : N = 2^c*(p^a*L)) (hL : ¬ p ∣ L)
    (hodd : Odd (p^a*L)) (hm : A.card = p*L)
    (x y : A) (hxy : x ≠ y) (hsame : x.val.val % L = y.val.val % L) :
    ∃! i : Fin a, x.val.val % p^(i.val+1) ≠ y.val.val % p^(i.val+1) ∧
      x.val.val % p^i.val = y.val.val % p^i.val := by
  have hd : p^a ∣ N := (dvd_mul_right _ L).trans ((dvd_mul_left _ _).trans hN.symm.dvd)
  have hn : ¬p^a ∣ (x.val-y.val).val := fun he =>
    hxy (fibre_labels_injective hs hp ho hN hL hodd hm x y hsame
      ((residue_dvd_iff hd _ _).mp he))
  have hx : (x.val-y.val).val ≠ 0 := fun h => hn (h ▸ dvd_zero _)
  let i := (x.val-y.val).val.factorization p
  have hi : i < a := lt_of_not_ge ((hp.pow_dvd_iff_le_factorization hx).not.mp hn)
  have h (j : Fin a) :
      (x.val.val % p^(j.val+1) ≠ y.val.val % p^(j.val+1) ∧
       x.val.val % p^j.val = y.val.val % p^j.val) ↔ j.val = i := by
    have hd1 : p^(j.val+1) ∣ N := (pow_dvd_pow p j.isLt).trans hd
    have hd2 : p^j.val ∣ N := (pow_dvd_pow p j.isLt.le).trans hd
    rw [Ne, ← residue_dvd_iff hd1, ← residue_dvd_iff hd2,
      hp.pow_dvd_iff_le_factorization hx, hp.pow_dvd_iff_le_factorization hx]
    unfold i
    omega
  exact ⟨⟨i,hi⟩,(h _).mpr rfl,fun j hj => Fin.ext ((h j).mp hj)⟩

/-- Apply the sharp counting lemma to actual digit words and L-fibres.
The cardinality inequalities at every cut are equalities and each row
is an endpoint at exactly one cut. -/
theorem fibreEnds_sharp (hs : SpectralPair A B) (hp : p.Prime) (ho : 2 < p)
    (hN : N = 2^c*(p^a*L)) (hL : ¬ p ∣ L) (hodd : Odd (p^a*L)) (hm : A.card = p*L)
    (D : Fin a → ℕ) (he : ∀ i, (fibreEnds A p L i.val).card ≤ D i)
    (hd : (∑ i, D i) ≤ A.card) :
    (∀ i, (fibreEnds A p L i.val).card = D i) ∧
      ∀ x : A, ∃! i : Fin a, x ∈ fibreEnds A p L i.val := by
  have hL' : 0 < L := Nat.pos_of_ne_zero (fun h => hL (h ▸ dvd_zero p))
  let f : A → Fin L := fibreLabel hL'
  let d : Fin a → A → Fin p := digitCode hp.pos
  let E := Endpoint.branches univ f d
  have hi : ∀ x ∈ univ, ∀ y ∈ univ, f x = f y → (∀ i, d i x = d i y) → x = y := by
    intro x _ y _ he hf
    apply fibre_labels_injective hs hp ho hN hL hodd hm x y (congrArg Fin.val he)
    apply (prefix_eq_iff_digits hp.pos _ _ _).mpr
    exact fun j hj => congrArg Fin.val (hf ⟨j,hj⟩)
  have hcard : (univ : Finset A).card = A.card := by simp
  have heq (i : Fin a) : Endpoint.ends univ E i = fibreEnds A p L i.val := by
    ext x
    rw [Endpoint.ends,mem_filter,and_iff_right (mem_univ _)]
    exact branches_iff_fibreEnds hp.pos hL' i x
  have hb : ∀ i, (Endpoint.ends univ E i).card ≤ D i :=
    fun i => (heq i).symm ▸ he i
  obtain ⟨_,_,hsharp,hall⟩ := Endpoint.endpoints_sharp ho univ f d D hi
    (hcard.trans hm) (by simp) hb (by rw [hcard]; exact hd)
  refine ⟨fun i => (congrArg Finset.card (heq i)).symm.trans (hsharp i), ?_⟩
  intro x
  obtain ⟨_,i,hx,_⟩ := hall (f x)
  have hmemb : E x = {i} := hx x (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  have hpoint (j : Fin a) : x ∈ fibreEnds A p L j.val ↔ j = i := by
    rw [← branches_iff_fibreEnds hp.pos hL' j x]
    change j ∈ E x ↔ _
    rw [hmemb,mem_singleton]
  exact ⟨i,(hpoint i).mpr rfl,fun j hj => (hpoint j).mp hj⟩

end TriplePriority
