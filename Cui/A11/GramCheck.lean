module

public import Cui.A11.Finite

/-!
# Independent test against the original row Gram formulation

The only A11 declaration used is the final theorem. The matrix,
prime-divisor test and unique representation are all written directly.
All row sets paired with this fixed spectrum use the same complement.
-/

@[expose] public section

open Matrix Finset
namespace A11.Check

noncomputable def exponentialMatrix {N : ℕ} (A B : Finset (ZMod N)) : Matrix A B ℂ :=
  Matrix.of fun x y => Complex.exp (2 * Real.pi * Complex.I * x.val.val * y.val.val / N)

theorem gram {N : ℕ} (hn : 0 < N) (B : Finset (ZMod N)) (pos : 0 < B.card)
    (few : ∃ p q : ℕ, ∀ r : ℕ, Nat.Prime r → r ∣ B.card → r = p ∨ r = q) :
    ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N), A.card = B.card →
      exponentialMatrix A B * (exponentialMatrix A B)ᴴ = (B.card : ℂ) • (1 : Matrix A A ℂ) →
      B.card * T.card = N ∧ B.card ∣ N ∧
      ∀ z : ZMod N, ∃! d : ZMod N × ZMod N, d.1 ∈ A ∧ d.2 ∈ T ∧ d.1 + d.2 = z := by
  obtain ⟨p,q,div⟩ := few
  have hs : B.card.primeFactors ⊆ ({p,q} : Finset ℕ) := by
    intro r hr
    obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hr
    simpa only [mem_insert,mem_singleton] using div r prime dvd
  obtain ⟨T,hT⟩ := A11.finite N B.card hn pos ((card_le_card hs).trans card_le_two) B rfl
  refine ⟨T,?_⟩
  intro A hA hgram
  have sz : Fintype.card A = Fintype.card B := by simpa using hA
  have nz : (B.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  let H := exponentialMatrix A B
  have right : H * ((B.card : ℂ)⁻¹ • Hᴴ) = 1 := by
    rw [Matrix.mul_smul,hgram,inv_smul_smul₀ nz]
  have left := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ sz).mp right
  rw [Matrix.smul_mul] at left
  have orth : ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
      (∑ t ∈ A, Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ) *
        ((u.val : ℂ) - (v.val : ℂ)) / (N : ℂ))) = 0 := by
    intro u hu v hv ne
    let U : B := ⟨u,hu⟩
    let V : B := ⟨v,hv⟩
    have d : V ≠ U := fun e => ne (congrArg Subtype.val e.symm)
    have h := congrArg (fun M : Matrix B B ℂ => M V U) left
    change ((B.card : ℂ)⁻¹ • (Hᴴ * H)) V U = (1 : Matrix B B ℂ) V U at h
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_ne d,Matrix.mul_apply] at h
    apply Eq.trans _ ((mul_eq_zero.mp h).resolve_left (inv_ne_zero nz))
    rw [← sum_coe_sort A (fun t => Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ) *
        ((u.val : ℂ) - (v.val : ℂ)) / (N : ℂ)))]
    refine sum_congr rfl fun t _ => ?_
    simp only [H, U, V, exponentialMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def,
      ← Complex.exp_conj, map_div₀, map_mul, map_natCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    rw [← Complex.exp_add]
    congr 1
    ring
  obtain ⟨bij,dvd⟩ := hT A hA orth
  have inst : NeZero N := ⟨hn.ne'⟩
  have card := Fintype.card_congr (Equiv.ofBijective _ bij)
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, ZMod.card, hA] at card
  refine ⟨card,dvd,?_⟩
  intro z
  obtain ⟨⟨a,t⟩,sum⟩ := bij.2 z
  refine ⟨(a.val,t.val),⟨a.property,t.property,sum⟩,?_⟩
  rintro ⟨x,w⟩ ⟨hx,hw,hxw⟩
  have eq : ((⟨x,hx⟩ : A),(⟨w,hw⟩ : T)) = (a,t) := bij.1 (hxw.trans sum.symm)
  exact congrArg (fun d : A × T => (d.1.val,d.2.val)) eq

end A11.Check
