module

public import MusicConjectures.Chords.BCIFourP
public import MusicConjectures.Chords.BCIFourPTwoSplit
public import MusicConjectures.Chords.BCIPrimeProductTheorem
public import MusicConjectures.Chords.BCISmall
public import MusicConjectures.Chords.TriadTheorem

/-!
# Every note clock of `4 p` notes is BCI

**`isBCI_fourP`: for every prime `p > 4` (20, 28, 44, 52, …), two chords on `4 p` notes with
isomorphic shared-note webs are affine images of each other.**

Let `G` be the bijections keeping the blocks of `A` (the sets `x - A`), and `e` a bijection
carrying them onto those of `B`. The classes modulo `4` hold `p` notes each.

* `p²` does not divide `|G|`: Babai's Sylow step (`exists_affine_four_of_not_sq_dvd`).
* `p²` divides `|G|`: a skew fiber translation keeps the blocks (`exists_skew_of_sq_dvd`); it moves
  the split classes of every block alike (`exists_emb_of_isSplit`), so two split classes of `A`
  differ by `0` or `2` modulo `4` (`two_mul_sub_eq_zero`), or the translation would not be skew.
  The renaming `e` can be chosen to send adding `4` to a fiber translation (`exists_conj_fib'`);
  it then sends classes into classes and is affine along each class (`cols`).
  - With at most one split class in `A` (or in `B`), the endgame of the `q p` case applies
    (`affineEquiv_of_cols'`), with `ZMod 4` a DCI group (`dci_four`, a finite check) and BCI
    (`isBCI_four`).
  - With two split classes `i`, `i + 2` in both, the chords reduce to chords on `2 p` notes
    (`affineEquiv_of_twoSplit`, `BCIFourPTwoSplit.lean`) and `isBCI_twicePrime` applies.

Our own argument, built on Babai's reduction (L. Babai, "Isomorphism problem for a class of
point-symmetric structures", Acta Math. Acad. Sci. Hungar. 29 (1977), 329–336, Lemma 3.1).
-/

@[expose] public section

open Finset

namespace OrbitCover.PrimeProduct

open TwicePrime

/-- **`ZMod 4` is a DCI group**, for difference relations: a finite check. -/
theorem z4_dci : ∀ (SA SB : Finset (ZMod 4)) (ψ : Equiv.Perm (ZMod 4)),
    (∀ z c, z - c ∈ SA ↔ ψ z - ψ c ∈ SB) →
      ∃ u ∈ ({1, 3} : Finset (ZMod 4)), ∀ i ∈ SA, u * i ∈ SB := by
  decide +kernel

/-- `ZMod 4` is a DCI group, for relations given as predicates. -/
theorem dci_four (FA FB : ZMod 4 → Prop) (ψ : Equiv.Perm (ZMod 4))
    (h : ∀ z c, FA (z - c) ↔ FB (ψ z - ψ c)) :
    ∃ u : ZMod 4, IsUnit u ∧ ∀ i, FA i → FB (u * i) := by
  classical
  obtain ⟨u, hu, hu'⟩ := z4_dci (univ.filter FA) (univ.filter FB) ψ (by simpa using h)
  refine ⟨u, ?_, fun i hi => by simpa using hu' i (by simpa using hi)⟩
  have h1 : ∀ u ∈ ({1, 3} : Finset (ZMod 4)), u * u = 1 := by decide
  exact IsUnit.of_mul_eq_one u (h1 u hu)

/-- A residue modulo `4` whose double is not `0` is a unit. -/
theorem isUnit_of_two_mul_ne_zero : ∀ c : ZMod 4, 2 * c ≠ 0 → IsUnit c := by
  have : ∀ c : ZMod 4, 2 * c ≠ 0 → c * c = 1 := by decide
  exact fun c hc => IsUnit.of_mul_eq_one c (this c hc)

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
/-- A function constant on the classes and invariant under a step of unit class is constant. -/
theorem const_of_period {q : ℕ} [NeZero q] {k : ZMod (q * p) → ZMod (q * p)}
    (hk : ∀ x y, red y = red x → k y = k x) {δ : ZMod (q * p)} (hδ : IsUnit (red δ))
    (h : ∀ z, k z = k (z + δ)) : ∀ y, k y = k 0 := by
  have hm : ∀ m : ℕ, ∀ z, k z = k (z + m • δ) := by
    intro m
    induction m with
    | zero => intro z; simp
    | succ m ih => intro z; rw [succ_nsmul, ← add_assoc, ih z, h]
  intro y
  set m : ℕ := ((red y) * (red δ)⁻¹).val
  have hy : red (0 + m • δ) = red y := by
    rw [zero_add, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc,
      mul_comm (red δ)⁻¹, ZMod.mul_inv_of_unit _ hδ, mul_one]
  rw [← hk _ _ hy, ← hm m 0]

/-- **With `p²` dividing the order of its block-keeping group, a chord on `4 p` notes has its
split classes at even distance.** -/
theorem two_mul_sub_eq_zero (hlt : 4 < p) (A : Finset (ZMod (4 * p)))
    (h : p ^ 2 ∣ Nat.card (keepGroup (blocks A))) {i i' : ZMod 4} (hi : IsSplit A i)
    (hi' : IsSplit A i') : 2 * (i - i') = 0 := by
  obtain ⟨s, hs, hstep, hred, hskew⟩ :=
    exists_skew_of_sq_dvd hlt (blocks A) (blocks_image_add A) h
  have hsf : s ∈ (fib : Subgroup (Equiv.Perm (ZMod (4 * p)))) := ⟨hred, hstep⟩
  by_contra h2
  obtain ⟨k, hkdef⟩ : ∃ k : ZMod (4 * p) → ZMod (4 * p), ∀ x, k x = s x - x :=
    ⟨_, fun _ => rfl⟩
  have hkcls : ∀ x y, red y = red x → k y = k x := fun x y hxy => by
    rw [hkdef, hkdef]; exact fib_sub_eq hsf hxy
  set a := lift (p := p) i
  set a' := lift (p := p) i'
  have hper : ∀ z, k z = k (z + (a - a')) := by
    intro z
    obtain ⟨m, hm⟩ := exists_emb_of_isSplit hlt hsf hs hi (z + a)
    have e1 := hm i hi a (red_lift i)
    have e2 := hm i' hi' a' (red_lift i')
    rw [add_sub_cancel_right] at e1
    rw [hkdef, hkdef, e1, show z + (a - a') = z + a - a' by ring, e2]
  have hc := const_of_period hkcls
    (isUnit_of_two_mul_ne_zero _ (by rwa [map_sub, red_lift, red_lift])) hper
  obtain ⟨x, hx⟩ := hskew (k 0)
  apply hx
  have := hc x
  rw [hkdef] at this
  rw [← this]; ring

/-- **A note clock of `4 p` notes, `p > 4` a prime, is BCI.** -/
theorem isBCI_fourP (hlt : 4 < p) : IsBCI (4 * p) := by
  have hp2 : p ≠ 2 := by omega
  have hcop : Nat.Coprime 4 p := by
    show Nat.Coprime (2 ^ 2) p
    exact Nat.Coprime.pow_left 2 ((Nat.coprime_primes Nat.prime_two hp.out).mpr (Ne.symm hp2))
  -- with at most one split class in the first chord
  have hone : ∀ A B : Finset (ZMod (4 * p)), A.card = B.card →
      ∀ e : Equiv.Perm (ZMod (4 * p)), permImg e (blocks A) = blocks B →
      (∀ i i', IsSplit A i → IsSplit A i' → i = i') → AffineEquiv A B := by
    intro A B hAB e hS hA
    obtain ⟨f, hf, hfk⟩ := exists_conj_fib' hlt (blocks A) (blocks B) (blocks_image_add A _)
      (blocks_image_add B _) e hS
    obtain ⟨hred, haff⟩ := cols hfk
    exact affineEquiv_of_cols' hcop dci_four isBCI_four hAB f hf hred haff hA
  intro A B hAB h
  obtain ⟨e, he⟩ := h
  have hS : permImg e (blocks A) = blocks B := NerveIso.blocks_image hAB e he
  have heS : permImg e⁻¹ (blocks B) = blocks A := by
    rw [← hS, ← permImg_mul, inv_mul_cancel, permImg_one]
  by_cases hsq : p ^ 2 ∣ Nat.card (keepGroup (blocks A))
  · have hsqB : p ^ 2 ∣ Nat.card (keepGroup (blocks B)) := by
      rwa [← card_keepGroup_eq e hS]
    by_cases hA1 : ∀ i i', IsSplit A i → IsSplit A i' → i = i'
    · exact hone A B hAB e hS hA1
    by_cases hB1 : ∀ i i', IsSplit B i → IsSplit B i' → i = i'
    · exact (hone B A hAB.symm e⁻¹ heS hB1).symm
    push Not at hA1 hB1
    obtain ⟨f, hf, hfk⟩ := exists_conj_fib' hlt (blocks A) (blocks B) (blocks_image_add A _)
      (blocks_image_add B _) e hS
    exact affineEquiv_of_twoSplit hp2 hAB f hf (cols hfk).1
      (fun i i' => two_mul_sub_eq_zero hlt A hsq) hA1
      (fun i i' => two_mul_sub_eq_zero hlt B hsqB) hB1
  · obtain ⟨f, hf, u, v, huv, hfx⟩ := exists_affine_four_of_not_sq_dvd hp2 (blocks A) (blocks B)
      (blocks_image_add A) (blocks_image_add B) e hS hsq
    exact affineEquiv_of_blocks f hf u v (f 0) huv hfx

end OrbitCover.PrimeProduct
