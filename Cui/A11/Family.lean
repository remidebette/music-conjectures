module

public import Cui.A11.PathCost
public import Cui.A11.Complement

/-! Reverse the paths at one fixed column of B. All partners then use
one and the same prefix potential. No determination of pure or mixed
zero sets is required to obtain a common complement. -/

@[expose] public section

namespace A11.Family
open TriplePriority Finset

variable {N p q b a m : ℕ} {B : Finset (ZMod N)} {y : ZMod N}

/-- The two coordinates are the number of digits of B already read. -/
def cell (B : Finset (ZMod N)) (y : ZMod N) (p q i j : ℕ) : Finset (ZMod N) :=
  B.filter fun z => z.val % p^i = y.val % p^i ∧ z.val % q^j = y.val % q^j

noncomputable def cost (B : Finset (ZMod N)) (y : ZMod N) (p q i j : ℕ) : ℕ :=
  B.card.factorization p - (cell B y p q i j).card.factorization p

noncomputable def mark (B : Finset (ZMod N)) (y : ZMod N) (p q i j : ℕ) : ℕ := by
  classical
  exact if ∃ z ∈ cell B y p q i j, z.val % p^(i+1) ≠ y.val % p^(i+1) then 1 else 0

theorem antitone (B : Finset (ZMod N)) (y : ZMod N) (p q b a : ℕ) :
    Envelope.Decreasing b a (mark B y p q) := by
  classical
  intro i _ u v huv _
  unfold mark
  split
  · next h =>
      obtain ⟨z,hz,hne⟩ := h
      obtain ⟨hz,he,hq⟩ := mem_filter.mp hz
      have hd := pow_dvd_pow q huv
      have e : z.val % q^u = y.val % q^u := by
        rw [← Nat.mod_mod_of_dvd z.val hd,hq,Nat.mod_mod_of_dvd _ hd]
      rw [ite_eq_left (show ∃ z ∈ cell B y p q i u, z.val % p^(i+1) ≠ y.val % p^(i+1)
        from ⟨z,mem_filter.mpr ⟨hz,he,e⟩,hne⟩)]
  · exact Nat.zero_le _

/-- The population law is needed only on actually available steps. -/
structure Counts (B : Finset (ZMod N)) (y : ZMod N) (p q b a : ℕ)
    (ok : ℕ → ℕ → Prop) : Prop where
  divides : ∀ i j, i ≤ b → j ≤ a → ok i j → (cell B y p q i j).card ∣ B.card
  north : ∀ i j, i ≤ b → j < a → ok i j → ok i (j+1) →
    (cell B y p q i j).card = q ^ mark B y q p j i * (cell B y p q i (j+1)).card
  east : ∀ i j, i < b → j ≤ a → ok i j → ok (i+1) j →
    (cell B y p q i j).card = p ^ mark B y p q i j * (cell B y p q (i+1) j).card

theorem law {ok : ℕ → ℕ → Prop} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (hy : y ∈ B) (h : Counts B y p q b a ok) :
    Axes.StepLaw b a ok (cost B y p q) (mark B y p q) := by
  have pos (i j : ℕ) : (cell B y p q i j).card ≠ 0 :=
    (card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,rfl,rfl⟩⟩).ne'
  constructor
  · intro i j ib ja h₀ h₁
    have hn := hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hq).mpr ne)
    unfold cost
    rw [h.north i j ib ja h₀ h₁, Nat.factorization_mul (pow_pos hq.pos _).ne' (pos _ _),
      add_apply, Nat.factorization_eq_zero_of_not_dvd
        (fun hd => hn (hp.dvd_of_dvd_pow hd)), zero_add]
  · intro i j ib ja h₀ h₁
    have bound := (Nat.factorization_le_iff_dvd (pos i j) (card_pos.mpr ⟨y,hy⟩).ne').mpr
      (h.divides i j ib.le ja h₀) p
    have eq := congrArg (fun n : ℕ => n.factorization p) (h.east i j ib ja h₀ h₁)

    rw [Nat.factorization_mul (pow_pos hp.pos _).ne' (pos _ _),add_apply,
      Nat.factorization_pow_self hp] at eq
    unfold cost
    omega

abbrev Schedule (B : Finset (ZMod N)) (y : ZMod N) (p q b a : ℕ) :=
  Envelope.Path b a (cost B y p q) (mark B y p q)

/-- Union over *all* admissible schedules, not a path selected for A. -/
noncomputable def selected (B : Finset (ZMod N)) (y : ZMod N) (p q b a : ℕ) : Finset ℕ := by
  classical
  exact (range b).filter fun i => ∃ P : Schedule B y p q b a, mark B y p q i (P.h (i+1)) = 1

theorem selected_bound : (selected B y p q b a).card ≤ B.card.factorization p := by
  classical
  by_cases ex : Nonempty (Schedule B y p q b a)
  · obtain ⟨P⟩ := ex
    let S := selected B y p q b a
    have bound (n : ℕ) (hn : n ≤ b) :
        ((range n).filter (· ∈ S)).card ≤ cost B y p q n (P.h n) := by
      induction n with
      | zero => simp
      | succ n ih =>
        have prev := ih (by omega)
        rw [range_add_one,filter_insert,P.step n hn]
        split
        · next h =>
            obtain ⟨_,Q,hQ⟩ := mem_filter.mp (show n ∈ selected B y p q b a from h)
            have eq := Envelope.same_mark P Q (antitone B y p q b a) n hn
            rw [card_insert_of_notMem (by simp),eq,hQ]
            omega
        · omega
    have hs : (range b).filter (· ∈ S) = S := by
      ext i
      exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
    have h := bound b le_rfl
    rw [hs] at h
    exact h.trans (Nat.sub_le _ _)
  have empty : selected B y p q b a = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨_,P,_⟩ := mem_filter.mp hi
    exact ex ⟨P⟩
  rw [empty,card_empty]
  exact Nat.zero_le _

/-- A single separating step on a reverse route. This is local to a
pair of rows. It does not contain a family-wide set of labels. -/
def Witness (B : Finset (ZMod N)) (y : ZMod N) (p q b a : ℕ) (x z : ZMod N) : Prop :=
  ∃ P : Schedule B y p q b a, ∃ i < b, mark B y p q i (P.h (i+1)) = 1 ∧
    x.val % p^(b-1-i) = z.val % p^(b-1-i) ∧
    x.val % p^(b-1-i+1) ≠ z.val % p^(b-1-i+1)

theorem marked {x z : ZMod N} (hd : p^b ∣ N) (w : Witness B y p q b a x z) :
    Marked (p := p) N (fun i => b-1-i) (selected B y p q b a) x z := by
  classical
  obtain ⟨P,i,hi,f,h₀,h₁⟩ := w
  exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,P,f⟩,
    (pow_dvd_pow p (by omega : b-1-i+1 ≤ b)).trans hd,h₀,h₁⟩

/-- The same column y works for all actual partners, with unrelated
routes allowed even for each pair of rows. -/
theorem common [NeZero N] (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (hd : p^b ∣ N) (he : q^a ∣ N) (hm : 0 < m)
    (h : ∀ B : Finset (ZMod N), B.card = m → ∃ y ∈ B, ∀ A : Finset (ZMod N),
      SpectralPair A B → ∀ x z : A, x ≠ z →
        Witness B y p q b a x.val z.val ∨ Witness B y q p a b x.val z.val) :
    CommonAt N m := by
  apply common_two_codes hp.pos hq.pos (fun i => b-1-i) (fun j => a-1-j)
  intro B hB
  obtain ⟨y,_,sep⟩ := h B hB
  refine ⟨selected B y p q b a,selected B y q p a b,?_,?_⟩
  · have pos : B.card ≠ 0 := hB.trans_ne hm.ne'
    rw [← hB]
    apply Nat.le_of_dvd (Nat.pos_of_ne_zero pos)
    apply ((((Nat.coprime_primes hp hq).mpr ne).pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd
    · exact (hp.pow_dvd_iff_le_factorization pos).mpr selected_bound
    · exact (hq.pow_dvd_iff_le_factorization pos).mpr selected_bound
  intro A hs x z hne
  exact (sep A hs x z hne).imp (marked hd) (marked he)

end A11.Family
