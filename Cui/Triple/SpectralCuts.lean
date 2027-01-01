module

public import Cui.Triple.PrefixPhase
public import Cui.Triple.Projection
public import Cui.Triple.GramCut

/-! Complementary and reflected rectangles instantiated at complex
cyclic spectral pairs, allowing arbitrary other prime-power factors. -/

@[expose] public section

namespace TriplePriority
open Matrix Finset ZMod
variable {N p s t M : ℕ} [NeZero N] {A B : Finset (ZMod N)}

def rowFibre (A : Finset (ZMod N)) (D a : ℕ) : Finset A :=
  univ.filter fun x : A ↦ x.val.val % D = a

omit [NeZero N] in
theorem mem_rowFibre (A : Finset (ZMod N)) (D a : ℕ) (x : A) :
    x ∈ rowFibre A D a ↔ x.val.val % D = a := by simp [rowFibre]

omit [NeZero N] in
theorem card_rowFibre (A : Finset (ZMod N)) (D a : ℕ) :
    (rowFibre A D a).card = (prefixSet A D a).card := by
  unfold rowFibre prefixSet
  rw [Finset.card_filter, Finset.card_filter]
  exact Finset.sum_coe_sort A (fun x ↦ if x.val % D = a then 1 else 0)

theorem cut_cross_ne (A : Finset (ZMod N)) {D a : ℕ} (hd : D ∣ N) {x z : A}
    (hx : x ∈ rowFibre A D a) (hz : z ∉ rowFibre A D a) :
    ¬ D ∣ (x.val - z.val).val := by
  rw [residue_dvd_iff hd]
  rw [mem_rowFibre] at hx hz
  exact fun h ↦ hz (h.symm.trans hx)

/-- Orthogonality holds already on each column prefix. -/
theorem spectral_cross_zero (hs : SpectralPair A B) (hp : p.Prime)
    (hN : N = p^t * (p^s*M)) (hM : ¬ p ∣ M)
    {b : ℕ} (hb : b < p^t) {x z : A} (hn : x.val.val % p^s ≠ z.val.val % p^s) :
    colProj A (prefixSet B (p^t) b) x z = 0 := by
  have hd : p^s ∣ N := by rw [hN]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hx : x.val ≠ z.val := fun he ↦ hn (by rw [he])
  rw [colProj_apply]
  rw [mask_complementary hp hN hM _ (hs.symm.2 _ x.property _ z.property hx)
    ((residue_dvd_iff hd _ _).not.mpr hn) b hb, mul_zero]

theorem complementary_commute (hs : SpectralPair A B) (hp : p.Prime)
    (hN : N = p^t * (p^s*M)) (hM : ¬ p ∣ M)
    (a : ℕ) {b : ℕ} (hb : b < p^t) :
    cutP (rowFibre A (p^s) a) * colProj A (prefixSet B (p^t) b) =
      colProj A (prefixSet B (p^t) b) * cutP (rowFibre A (p^s) a) := by
  ext x z
  simp only [cutP_mul, mul_cutP, mem_rowFibre]
  by_cases he : x.val.val % p^s = z.val.val % p^s
  · rw [he]
  · simp [spectral_cross_zero hs hp hN hM hb he]

theorem spectral_complementary_dvd (hs : SpectralPair A B) (hp : p.Prime)
    (hN : N = p^t * (p^s*M)) (hM : ¬ p ∣ M)
    (a : ℕ) {b : ℕ} (hb : b < p^t) :
    A.card ∣ (prefixSet A (p^s) a).card * (prefixSet B (p^t) b).card := by
  by_cases hn : 0 < A.card
  · rw [← card_rowFibre]
    refine cutGram_dvd _ _ (colProj_idempotent hs (filter_subset _ _)) ?_ _ _
      (colProj_trace A (prefixSet B (p^t) b) _ hn)
    intro x hx z hz
    rw [mem_rowFibre] at hx hz
    exact spectral_cross_zero hs hp hN hM hb (fun h ↦ hz (h.symm.trans hx))
  · have he := card_eq_zero.mp (Nat.eq_zero_of_not_pos hn)
    simp [he, prefixSet]

noncomputable def childProj (A B : Finset (ZMod N)) (p t b : ℕ) (i : Fin p) :=
  colProj A (prefixSet B (p^(t+1)) (b+i.val*p^t))

theorem spectral_cross_product (hs : SpectralPair A B) (hp : p.Prime)
    (hN : N = p^(t+1) * (p^s*M)) (hM : ¬ p ∣ M)
    (a : ℕ) {b : ℕ} (hb : b < p^t) :
    ∀ x ∈ rowFibre A (p^(s+1)) a, ∀ y ∈ rowFibre A (p^(s+1)) a,
      ∀ z ∉ rowFibre A (p^(s+1)) a, ∀ i j,
      childProj A B p t b i x z * childProj A B p t b i z y =
      childProj A B p t b j x z * childProj A B p t b j z y := by
  intro x hx y hy z hz i j
  have hd := reflected_step_dvd hN
  have hu := cut_cross_ne A hd hx hz
  have hv : ¬ p^(s+1) ∣ (z.val-y.val).val := by
    rw [residue_dvd_iff hd]
    exact Ne.symm ((residue_dvd_iff hd _ _).not.mp (cut_cross_ne A hd hy hz))
  have hxy : p^(s+1) ∣ ((x.val-z.val)+(z.val-y.val)).val := by
    rw [sub_add_sub_cancel, residue_dvd_iff hd]
    exact ((mem_rowFibre _ _ _ _).mp hx).trans ((mem_rowFibre _ _ _ _).mp hy).symm
  have hu' : mask B (x.val-z.val) = 0 :=
    hs.symm.2 _ x.property _ z.property (by intro he; apply hu; simp [he])
  have hv' : mask B (z.val-y.val) = 0 :=
    hs.symm.2 _ z.property _ y.property (by intro he; apply hv; simp [he])
  simp only [childProj, colProj_apply]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (A.card : ℂ)⁻¹ (mask _ (x.val-z.val))]
  exact congrArg (fun v : ℂ ↦ (A.card : ℂ)⁻¹ * (A.card : ℂ)⁻¹ * v)
    (mask_reflected_product hp hN hM hu' hv' hu hv hxy hb i j)

/-- The two conclusions share the same compression, formed from the actual
entries of the character matrix. The trace multiplicity is common to the
column siblings for this fixed row child. -/
theorem spectral_reflected_structure (hs : SpectralPair A B) (hp : p.Prime) (ho : 2 < p)
    (hN : N = p^(t+1) * (p^s*M)) (hM : ¬ p ∣ M)
    (a : ℕ) {b : ℕ} (hb : b < p^t) :
    let S := rowFibre A (p^(s+1)) a
    let G := fun i ↦ cutGram S (childProj A B p t b i)
    (∀ i, (G i - (p : ℂ)⁻¹ • 1) * (G i - G i * G i) = 0) ∧
    (∃ R : ℕ, ∀ i, ∃ k : ℕ, (G i).trace = (k : ℂ) + (R : ℂ) / p) := by
  intro S G
  let Q := childProj A B p t b
  have hstar (i) : (Q i)ᴴ = Q i := colProj_hermitian _ _
  have hid (i) : Q i * Q i = Q i := colProj_idempotent hs (filter_subset _ _)
  have horth (i j : Fin p) (hij : i ≠ j) : Q i * Q j = 0 :=
    colProj_children_disjoint hs hp.pos hb hij
  have hc : cutP S * (∑ i, Q i) = (∑ i, Q i) * cutP S := by
    have hpar : (∑ i, Q i) = colProj A (prefixSet B (p^t) b) :=
      colProj_children A B hp.pos hb
    rw [hpar]
    have he : N = p^t * (p^(s+1)*M) := by rw [hN, pow_succ, pow_succ]; ring
    exact complementary_commute hs hp he hM a hb
  have hcross := spectral_cross_product hs hp hN hM a hb
  exact ⟨cutGram_polynomial ho S Q hstar hid horth hc hcross,
    cutGram_trace ho S Q hstar hid horth hc hcross⟩

theorem spectral_reflected_dvd (hs : SpectralPair A B) (hp : p.Prime) (ho : 2 < p)
    (hN : N = p^(t+1) * (p^s*M)) (hM : ¬ p ∣ M)
    (a : ℕ) {b : ℕ} (hb : b < p^(t+1)) :
    A.card ∣ p * ((prefixSet A (p^(s+1)) a).card * (prefixSet B (p^(t+1)) b).card) := by
  by_cases hn : 0 < A.card
  · let i : Fin p := ⟨b / p^t, (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr
      (by rwa [← pow_succ'])⟩
    obtain ⟨R, hr⟩ := (spectral_reflected_structure hs hp ho hN hM a
      (Nat.mod_lt b (pow_pos hp.pos t))).2
    obtain ⟨k,hk⟩ := hr i
    have he : b % p^t + i.val * p^t = b := by
      rw [mul_comm i.val]; exact Nat.mod_add_div b (p^t)
    simp only [childProj, he] at hk
    rw [← card_rowFibre]
    have hflat : (cutGram (rowFibre A (p^(s+1)) a) (colProj A (prefixSet B (p^(t+1)) b))).trace *
        (A.card : ℂ) = ((rowFibre A (p^(s+1)) a).card : ℂ) * (prefixSet B (p^(t+1)) b).card :=
      colProj_trace _ _ _ hn
    rw [hk] at hflat
    have hpn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    refine ⟨p*k+R, ?_⟩
    have hf := congrArg (fun z : ℂ ↦ (p : ℂ)*z) hflat.symm
    rw [← mul_assoc (p : ℂ) _ (A.card : ℂ), mul_add, mul_div_cancel₀ _ hpn,
      mul_comm _ (A.card : ℂ)] at hf
    exact_mod_cast hf
  · have he := card_eq_zero.mp (Nat.eq_zero_of_not_pos hn)
    simp [he, prefixSet]

end TriplePriority
