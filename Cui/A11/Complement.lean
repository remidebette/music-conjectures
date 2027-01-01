module

public import Cui.Triple.FibreEndpoints
public import Cui.Triple.Filter

/-!
A direct common-complement criterion. There is no Fourier hypothesis here.
For a fixed spectrum we can use the same code even when trees differ.
-/

@[expose] public section

namespace A11
open TriplePriority Finset

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- Use the same fibre at every translate and for every partner. The weak
cardinal inequality suffices because the translated code is injective. -/
theorem tiles_code {C : Type} [Fintype C] (code : ZMod N → C) (w : C)
    (A : Finset (ZMod N)) (size : Fintype.card C ≤ A.card)
    (sep : ∀ z, Function.Injective (fun x : A => code (z - x.val))) :
    Tiles (A : Set (ZMod N)) {t | code t = w} := by
  intro z
  let f : A → C := fun x => code (z - x.val)
  have hi : Function.Injective f := sep z
  have he : Fintype.card A = Fintype.card C :=
    le_antisymm (Fintype.card_le_of_injective f hi) (by simpa using size)
  obtain ⟨x,hx⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,he⟩).2 w
  refine ⟨(x.val, z-x.val), ⟨x.property,hx,add_sub_cancel ..⟩, ?_⟩
  rintro ⟨y,t⟩ ⟨hy,ht,hyt⟩
  change y+t=z at hyt
  change code t = w at ht
  have et : z-y=t := by rw [← hyt, add_sub_cancel_left]
  have ey : (⟨y,hy⟩ : A) = x := hi (by change code (z-y) = f x; rw [et,ht,hx])
  have e : y = x.val := congrArg Subtype.val ey
  exact Prod.ext e (by change t = z-x.val; rw [← e,et])

/-- A first difference at digit i is invariant under x ↦ z-x. -/
theorem reflected_difference {p i : ℕ} (hp : 0 < p) (hd : p^(i+1) ∣ N)
    {x y : ZMod N} (h : x.val % p^i = y.val % p^i)
    (hn : x.val % p^(i+1) ≠ y.val % p^(i+1)) (z : ZMod N) :
    digit p i (z-x) ≠ digit p i (z-y) := by
  have he (d : ℕ) (hd' : d ∣ N) :
      (z-x).val % d = (z-y).val % d ↔ x.val % d = y.val % d := by
    rw [← residue_dvd_iff hd', sub_sub_sub_cancel_left, residue_dvd_iff hd', eq_comm]
  have hl := (he _ ((pow_dvd_pow p (Nat.le_succ i)).trans hd)).mpr h
  intro e
  apply hn
  apply (he _ hd).mp
  apply (prefix_eq_iff_digits hp _ _ _).mpr
  intro j hj
  by_cases hj' : j = i
  · exact hj' ▸ e
  exact (prefix_eq_iff_digits hp _ _ _).mp hl j (by omega)

/-- A free choice of selected digit positions. All remaining digits,
including every unused coordinate, are left unconstrained. -/
def readDigits {p : ℕ} (hp : 0 < p) (pos : ℕ → ℕ) (J : Finset ℕ)
    (t : ZMod N) : J → Fin p :=
  fun j => ⟨digit p (pos j.val) t, Nat.mod_lt _ hp⟩

def Marked {p : ℕ} (N : ℕ) (pos : ℕ → ℕ) (J : Finset ℕ) (x y : ZMod N) : Prop :=
  ∃ j ∈ J, p^(pos j+1) ∣ N ∧ x.val % p^(pos j) = y.val % p^(pos j) ∧
    x.val % p^(pos j+1) ≠ y.val % p^(pos j+1)

theorem read_ne {p : ℕ} (hp : 0 < p) {pos : ℕ → ℕ} {J : Finset ℕ}
    {x y : ZMod N} (h : Marked (p := p) N pos J x y) (z : ZMod N) :
    readDigits hp pos J (z-x) ≠ readDigits hp pos J (z-y) := by
  obtain ⟨j,hj,hd,h₀,h₁⟩ := h
  intro eq
  exact reflected_difference hp hd h₀ h₁ z
    (congrArg Fin.val (congrFun eq ⟨j,hj⟩))

/-- In particular no precomputed size of the complement, CRT bijection,
mixed zero or cardinal divisibility needs to be supplied. -/
theorem common_two_codes {p q m : ℕ} (hp : 0 < p) (hq : 0 < q)
    (s t : ℕ → ℕ)
    (cert : ∀ B : Finset (ZMod N), B.card = m → ∃ J K : Finset ℕ,
      p^J.card * q^K.card ≤ m ∧
      ∀ A : Finset (ZMod N), SpectralPair A B → ∀ x y : A, x ≠ y →
        Marked (p := p) N s J x.val y.val ∨ Marked (p := q) N t K x.val y.val) :
    CommonAt N m := by
  classical
  intro B hB
  obtain ⟨J,K,size,sep⟩ := cert B hB
  let code := fun z : ZMod N => (readDigits hp s J z, readDigits hq t K z)
  let w : (J → Fin p) × (K → Fin q) := (fun _ => ⟨0,hp⟩, fun _ => ⟨0,hq⟩)
  refine ⟨{z | code z = w}, ?_⟩
  intro A hA hs
  apply tiles_code code w A
  · simpa [Fintype.card_fun, hA] using size
  intro z x y h
  by_contra ne
  rcases sep A hs x y ne with h₁ | h₂
  · exact read_ne hp h₁ z (congrArg Prod.fst h)
  · exact read_ne hq h₂ z (congrArg Prod.snd h)

end A11
