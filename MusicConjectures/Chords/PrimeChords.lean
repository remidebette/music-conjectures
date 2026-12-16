module

public import MusicConjectures.Chords.HexRigidity
public import PaperLib.Combinatorics.Digraph.CayleyIsomorphism.DihedralPrime

/-!
# Chords of any size on a prime number of degrees

**On a prime number of degrees, the nerve of its orbit cover determines a chord with any number of
notes, up to an affine map** (`affineEquiv_of_nerveIso_prime`).

The graph of the cover, which joins a chord to the degrees it contains, is a Cayley graph of the
dihedral group: rotations stand for degrees, reflections for chords, and the reflections `sr a` with
`a` in `A` join them. L. Babai proved that for a prime `p` two isomorphic Cayley graphs of the
dihedral group of order `2 * p` differ by an automorphism of the group ("Isomorphism problem for a
class of point-symmetric structures", Acta Math. Acad. Sci. Hungar. 29 (1977), 329–336,
doi:10.1007/BF01895854). PaperLib proves it as `DihedralGroup.isDCIGroup_of_prime`. An automorphism
of the dihedral group acts on the reflections as an affine map.
-/

@[expose] public section

open Finset

namespace OrbitCover

/-- When its number of notes is invertible on the number of degrees, a chord has no period. -/
theorem injective_blocks_of_isUnit_card {n : ℕ} {A : Finset (ZMod n)}
    (h : IsUnit ((A.card : ℕ) : ZMod n)) :
    Function.Injective fun x : ZMod n => A.image (x - ·) := by
  intro x y hxy
  have hsum : ∀ z : ZMod n, ∑ w ∈ A.image (z - ·), w = (A.card : ZMod n) * z - ∑ a ∈ A, a := by
    intro z
    rw [sum_image fun a _ b _ hab => sub_right_injective hab, sum_sub_distrib, sum_const,
      nsmul_eq_mul]
  have h' := congrArg (fun s : Finset (ZMod n) => ∑ w ∈ s, w) hxy
  simp only [hsum] at h'
  exact h.mul_left_cancel (sub_left_injective h')

/-- The reflections that join a chord to its degrees. -/
def reflections {n : ℕ} (A : Finset (ZMod n)) : Set (DihedralGroup n) :=
  {g | ∃ a ∈ A, g = .sr a}

theorem sr_mem_reflections {n : ℕ} {A : Finset (ZMod n)} {a : ZMod n} :
    DihedralGroup.sr a ∈ reflections A ↔ a ∈ A := by
  simp [reflections]

theorem r_notMem_reflections {n : ℕ} {A : Finset (ZMod n)} {a : ZMod n} :
    DihedralGroup.r a ∉ reflections A := by
  simp [reflections]

/-- **An isomorphism of nerves is an isomorphism of Cayley graphs of the dihedral group**, for
chords with no period. -/
theorem nonempty_cayleyIso_of_nerveIso {n : ℕ} [NeZero n] {A B : Finset (ZMod n)}
    (hAB : A.card = B.card) (hper : Function.Injective fun x : ZMod n => A.image (x - ·))
    (h : NerveIso A B) :
    Nonempty ((Digraph.cayley (DihedralGroup n) (reflections A)).Iso
      (Digraph.cayley (DihedralGroup n) (reflections B))) := by
  obtain ⟨e, he⟩ := h
  choose Y hY using blocks_of_nerveIso hAB e he
  have hinj := rename_injective hper hY
  -- the degree `i` is in the chord `x` exactly when its image is in the image of `x`
  have key : ∀ x i, Y x - e i ∈ B ↔ x - i ∈ A := by
    intro x i
    have h₁ : e i ∈ (A.image (x - ·)).map e.toEmbedding ↔ i ∈ A.image (x - ·) :=
      mem_map' e.toEmbedding
    rw [hY x, mem_image, mem_image] at h₁
    constructor
    · intro hB
      obtain ⟨a, ha, hai⟩ := h₁.mp ⟨_, hB, by ring⟩
      rwa [show x - i = a by rw [← hai]; ring]
    · intro hA
      obtain ⟨b, hb, hbi⟩ := h₁.mpr ⟨_, hA, by ring⟩
      rwa [show Y x - e i = b by rw [← hbi]; ring]
  let f : DihedralGroup n → DihedralGroup n
    | .r i => .r (-e (-i))
    | .sr j => .sr (Y j)
  have finj : Function.Injective f := by
    rintro (i | i) (j | j) hij <;> simp only [f, DihedralGroup.r.injEq, DihedralGroup.sr.injEq,
      neg_inj, reduceCtorEq] at hij
    · rw [neg_injective (e.injective hij)]
    · rw [hinj hij]
  refine ⟨⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp finj), ?_⟩⟩
  rintro (i | i) (j | j) <;>
    simp only [Equiv.ofBijective_apply, f, Digraph.cayley_adj, DihedralGroup.inv_r,
      DihedralGroup.inv_sr, DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
      DihedralGroup.sr_mul_sr, sr_mem_reflections, r_notMem_reflections]
  · rw [neg_neg]; exact key j (-i)
  · have := key i (-j)
    rwa [sub_neg_eq_add, sub_eq_add_neg] at this

/-- An automorphism of the dihedral group that sends the reflections of `A` to those of `B` gives an
affine map from `A` to `B`. -/
theorem affineEquiv_of_mulAut {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {A B : Finset (ZMod p)}
    (hA : A.Nonempty) (α : MulAut (DihedralGroup p)) (hα : α '' reflections A = reflections B) :
    AffineEquiv A B := by
  -- a rotation goes to a rotation
  obtain ⟨u, hu⟩ : ∃ u : ZMod p, α (.r 1) = .r u := by
    have ho : orderOf (α (.r 1)) = p := by rw [MulEquiv.orderOf_eq, DihedralGroup.orderOf_r_one]
    rcases hc : α (.r 1) with u | u
    · exact ⟨u, rfl⟩
    · rw [hc, DihedralGroup.orderOf_sr] at ho; exact absurd ho.symm hp
  have hr : ∀ i : ZMod p, α (.r i) = .r (u * i) := by
    intro i
    have := congrArg (· ^ i.val) hu
    simp only [← map_pow, DihedralGroup.r_pow, ZMod.natCast_zmod_val, one_mul] at this
    exact this
  have hu0 : u ≠ 0 := by
    rintro rfl
    have := α.injective ((hr 1).trans (by rw [zero_mul, ← zero_mul (0 : ZMod p), ← hr 0]))
    exact one_ne_zero (DihedralGroup.r.inj this)
  -- a reflection goes to a reflection
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, -, hb₀⟩ : α (.sr a₀) ∈ reflections B :=
    hα ▸ Set.mem_image_of_mem _ (sr_mem_reflections.mpr ha₀)
  have hs : ∀ a, α (.sr a) = .sr (u * a + (b₀ - u * a₀)) := by
    intro a
    rw [show (DihedralGroup.sr a : DihedralGroup p) = .sr a₀ * .r (a - a₀) by
      rw [DihedralGroup.sr_mul_r]; congr 1; ring, map_mul, hb₀, hr, DihedralGroup.sr_mul_r]
    congr 1; ring
  refine ⟨u, u⁻¹, b₀ - u * a₀, mul_inv_cancel₀ hu0, ?_⟩
  ext b
  rw [mem_image, ← sr_mem_reflections (A := B), ← hα]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, sr_mem_reflections.mpr ha, hs a⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, hab⟩
    exact ⟨a, ha, DihedralGroup.sr.inj ((hs a).symm.trans hab)⟩

/-- **On a prime number of degrees, the nerve of its cover determines a chord with any number of
notes**, up to an affine map. -/
theorem affineEquiv_of_nerveIso_prime {p : ℕ} (hp : p.Prime) {A B : Finset (ZMod p)}
    (hAB : A.card = B.card) (h : NerveIso A B) : AffineEquiv A B := by
  have := Fact.mk hp
  have refl' : ∀ A : Finset (ZMod p), AffineEquiv A A := fun A => ⟨1, 1, 0, one_mul 1, by simp⟩
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [card_empty] at hAB
    rw [card_eq_zero.mp hAB.symm]; exact refl' _
  by_cases hfull : A.card = p
  · have full : ∀ C : Finset (ZMod p), C.card = p → C = univ := fun C hC =>
      (card_eq_iff_eq_univ C).mp (by rw [hC, ZMod.card])
    rw [full A hfull, full B (hAB ▸ hfull)]; exact refl' _
  have hlt : A.card < p := lt_of_le_of_ne (by simpa [ZMod.card] using card_le_univ A) hfull
  have hunit : IsUnit ((A.card : ℕ) : ZMod p) := by
    rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => absurd (Nat.le_of_dvd (card_pos.mpr hA) hd) (not_le.mpr hlt)
  by_cases h2 : p = 2
  · -- two degrees: both chords have one note
    subst h2
    have h1 : A.card = 1 := by have := card_pos.mpr hA; omega
    obtain ⟨a, rfl⟩ := card_eq_one.mp h1
    obtain ⟨b, rfl⟩ := card_eq_one.mp (hAB ▸ h1)
    exact ⟨1, 1, b - a, one_mul 1, by simp⟩
  obtain ⟨α, hα⟩ := DihedralGroup.isDCIGroup_of_prime hp _ _
    (nonempty_cayleyIso_of_nerveIso hAB (injective_blocks_of_isUnit_card hunit) h)
  exact affineEquiv_of_mulAut h2 hA α hα

/-! ### Four notes -/

/-- The statement for four notes on `n` degrees: two chords of four notes with isomorphic nerves
are affinely equivalent. It fails when 8 divides `n`. -/
def TetradNerveConverse (n : ℕ) : Prop :=
  ∀ A B : Finset (ZMod n), A.card = 4 → B.card = 4 → NerveIso A B → AffineEquiv A B

/-- **On every prime number of degrees the nerve determines every chord of four notes** up to an
affine map. -/
theorem tetradNerveConverse_prime {p : ℕ} (hp : p.Prime) : TetradNerveConverse p :=
  fun _ _ hA hB h => affineEquiv_of_nerveIso_prime hp (hA.trans hB.symm) h

end OrbitCover
