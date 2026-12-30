module

public import MusicConjectures.Paths.BackbiteAnySteps
public import MusicConjectures.Paths.BackbiteLayersThree
public import MusicConjectures.Paths.BackbitePairs

/-!
# One step a third of the octave: backbites link all rows

On `3 m` notes, take the step `m`, a third of the octave, and any other step. **Backbites link all
rows** (`backbiteLinked_zmod_third`).

The three notes `v`, `v + m`, `v + 2 m` are a layer. The other step `p` leads from a layer to the
next one, and `m` of them lead back to the same layer, `p` lines further. When `p` is prime to `m`
the notes are a ring of `m` layers (`layered_steps`), and `backbiteLinked_layered` applies from
`m = 9` on; otherwise there is no row. Up to 33 notes the answer was known (`BackbiteAnySteps`).

The question is A. Kazazi's, *Connectivity of the reconfiguration graph of Hamiltonian paths*,
arXiv:2610.05068, p. 1; the proof is ours.
-/

@[expose] public section

namespace Backbite

open List SimpleGraph
open Backbite.Tree (rails adj_steps adj_rails)

/-- The notes of `ZMod (3 m)`, joined by the steps `p` and `m`, are a ring of `m` layers. -/
theorem layered_steps {m p : ℕ} (hm : 0 < m) (hp : 0 < p) (hpm : p < 3 * m) (hc : Nat.Coprime p m) :
    Layers.Layered 3 m (p : ℤ) (Tree.steps (3 * m) p m) (rails (3 * m) p)
      fun i l => ((i * p + l * m : ℤ) : ZMod (3 * m)) := by
  have cop : IsCoprime (p : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
  refine ⟨fun {i l w} => ?_, fun {i l w} => ?_, fun {i j l l'} hij => ?_, fun i l => ?_,
    fun v => ?_⟩
  · rw [adj_steps hp hpm hm (by omega)]; push_cast; ring_nf
  · rw [adj_rails hp hpm]; push_cast; ring_nf
  · have key : ((i * p + l * m : ℤ) : ZMod (3 * m)) = ((j * p + l' * m : ℤ) : ZMod (3 * m)) ↔
        ((3 * m : ℕ) : ℤ) ∣ (i - j) * p + (l - l') * m := by
      rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd,
        show i * p + l * m - (j * p + l' * m) = (i - j) * p + (l - l') * m by ring]
    have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [key]
    constructor
    · intro h
      have h1 : (m : ℤ) ∣ (i - j) * p := by
        have h2 : (m : ℤ) ∣ (i - j) * p + (l - l') * m :=
          (Dvd.intro_left 3 (by push_cast; ring)).trans h
        exact (dvd_add_left (Dvd.intro_left _ rfl)).mp h2
      have h3 : i - j = 0 := Int.eq_zero_of_abs_lt_dvd (cop.symm.dvd_of_dvd_mul_right h1) hij
      rw [h3, zero_mul, zero_add] at h
      push_cast at h
      exact ⟨by omega, (mul_dvd_mul_iff_right hm0).mp h⟩
    · rintro ⟨rfl, h⟩
      rw [sub_self, zero_mul, zero_add]
      push_cast
      exact mul_dvd_mul_right h _
  · congr 1; ring
  · obtain ⟨u, w, h⟩ := cop
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective v
    refine ⟨x * u, x * w, ?_⟩
    congr 1; linear_combination (-x) * h

/-- **One step a third of the octave**: on `3 m` notes, with the step `m` and any other step,
backbites link all rows. -/
theorem backbiteLinked_zmod_third {m : ℕ} (a : ZMod (3 * m)) :
    BackbiteLinked (circulantGraph ({a, (m : ZMod (3 * m))} : Set (ZMod (3 * m)))) := by
  rcases Nat.lt_or_ge m 12 with hm | hm
  · exact backbiteLinked_two_steps (by omega) a m
  have : NeZero (3 * m) := ⟨by omega⟩
  by_cases hc : Nat.Coprime a.val m
  · have h0 : 0 < a.val := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.coprime_zero_left] at hc; omega
    have := Layers.backbiteLinked_layered (layered_steps (by omega) h0 a.val_lt hc) (by omega)
    rwa [Tree.steps, ZMod.natCast_zmod_val] at this
  · -- the steps never leave a class of notes: there is no row
    intro l _ hl
    exfalso
    set d := Nat.gcd a.val m with hd
    have h1 : d ≠ 1 := hc
    have h2 : d ∣ 3 * m := (Nat.gcd_dvd_right _ _).mul_left 3
    have h3 : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
    have : Fact (1 < d) := ⟨by omega⟩
    let φ : ZMod (3 * m) →+* ZMod d := ZMod.castHom h2 (ZMod d)
    have hS : ∀ s ∈ ({a, (m : ZMod (3 * m))} : Set (ZMod (3 * m))), φ s = 0 ∨ φ s = -0 := by
      rintro s (h | h) <;> left <;> rw [h]
      · rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.natCast_eq_zero_iff]
        exact Nat.gcd_dvd_left _ _
      · rw [map_natCast, ZMod.natCast_eq_zero_iff]
        exact Nat.gcd_dvd_right _ _
    rcases l with _ | ⟨x, l⟩
    · exact not_mem_nil (hl.2.1 0)
    · obtain ⟨i, hi⟩ := exists_mul φ hS l x hl.2.2 0 (hl.2.1 0)
      obtain ⟨j, hj⟩ := exists_mul φ hS l x hl.2.2 1 (hl.2.1 1)
      rw [map_zero, mul_zero, add_zero] at hi
      rw [map_one, mul_zero, add_zero, ← hi] at hj
      exact one_ne_zero hj

end Backbite
