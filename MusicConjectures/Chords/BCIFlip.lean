module

public import MusicConjectures.Chords.BCIRegularConj

/-!
# The first level when it is 4, and the main theorem on regular symmetries

Notation of `BCIRegularConj.lean`. Let the first level be 4, and `c` a regular uniform symmetry of
the web of `A`. On the classes modulo 4 it adds a unit `r` to the notes and a unit `r'` to the
blocks (`exists_add_of_regular`). The induction on the levels (`Good.exists_conj_pow_eq_shift`)
needs `r = r'`, which can fail: then `r' = -r`.

`exists_flip` repairs this: if `r' ≠ r`, the web has a uniform symmetry `f` that keeps the classes
of the notes and changes the sign of those of the blocks. Conjugation by `f` makes the two units
equal.

Construction of `f`. A power `h` of `(+1)⁻ʳᴱ cᴱ`, with `E` equal to 1 modulo 4 and to 0 at the other
levels, has for order a power of 2, keeps the classes of the notes and adds 2 to those of the
blocks. By `fix_of_seen` it moves no coordinate of a note at the levels seen both by an even and by
an odd row. The map `f` is

* on the blocks: the identity on the even classes, `h` on the odd ones;
* on the notes of an even class: the identity at the levels seen by an even row, `h` at the others;
* on the notes of an odd class: the identity at the levels seen by an odd row, `h` at the others.

Paper proof: `notes/problems/bci-4m.md`, section 9.3, where the same map is written with the periods
of the even and of the odd part of `A`.

`exists_conj_pow_eq_shift` is the main theorem for every family of levels.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open TwoQP

variable {n : ℕ} {p : Fin n → ℕ} {A : Set (Pt p)} {σ : Equiv.Perm (Pt p)}
  {c : Equiv.Perm (Pt p) × Equiv.Perm (Pt p)}

/-! ### Arithmetic modulo 4 -/

section Four

variable {q : ℕ} (hq : q = 4)

include hq

theorem eq_one_of_mul_add_ne {a b : ZMod q} (ha : IsUnit a) (h : a * b + b ≠ 0) :
    a = 1 ∧ IsUnit b := by
  subst hq
  revert a b; decide

theorem eq_neg_of_units {r r' : ZMod q} (hr : IsUnit r) (hr' : IsUnit r') (h : r' ≠ r) :
    r' = -r ∧ r' - r = 2 := by
  subst hq
  revert r r'; decide

theorem even_sub_iff (a b : ZMod q) :
    (a - b = 0 ∨ a - b = 2) ↔ ((a = 0 ∨ a = 2) ↔ (b = 0 ∨ b = 2)) := by
  subst hq
  revert a b; decide

theorem neg_eq_ite (a : ZMod q) : -a = if a = 0 ∨ a = 2 then a else a + 2 := by
  subst hq
  revert a; decide

theorem two_mul_two : (2 : ZMod q) * 2 = 0 := by
  subst hq
  decide

end Four

/-! ### The action on the classes modulo 4 -/

theorem mu_pow_of_eq_one (hσ : Uniform σ) {l : Fin n} (h : ∀ x, mu σ l x = 1) (a : ℕ) (x : Pt p) :
    mu ⇑(σ ^ a) l x = 1 := by
  induction a generalizing x with
  | zero => exact uniform_id.2 l x
  | succ a ih => rw [pow_succ, Equiv.Perm.coe_mul, (hσ.pow a).mu_comp hσ, ih, h, one_mul]

theorem pow_apply_level {i : Fin n} {r : ZMod (p i)} (h : ∀ x, σ x i = x i + r) (k : ℕ)
    (x : Pt p) : (σ ^ k) x i = x i + k * r := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, h, ih]; push_cast; ring

variable [LevelSizes p]

/-- A regular uniform permutation adds a unit to the classes modulo 4. -/
theorem exists_add_of_regular (hp : Coprimes p) {i : Fin n} (hi : i.val = 0) (h4 : p i = 4)
    (hu : Uniform σ) (hr : Regular σ) : ∃ r, IsUnit r ∧ ∀ x, σ x i = x i + r := by
  have h0 : ∀ x : Pt p, Agree i 0 x := fun x j hj => absurd hj (by omega)
  have h1 : ∀ x, σ x i = mu σ i 0 * x i + σ 0 i := fun x => by
    have := hu.sub_eq (h0 x)
    rw [Pi.zero_apply, sub_zero] at this
    rw [← this, sub_add_cancel]
  have h2 : mu σ i 0 * σ 0 i + σ 0 i ≠ 0 := fun h => by
    have h3 : Agree (i + 1) 0 ((σ ^ 2) 0) := (h0 _).succ (by
      rw [pow_two, Equiv.Perm.mul_apply, h1, h]; rfl)
    have h5 := (agree_pow_iff hp hu hr).1 h3 i (Nat.lt_succ_self _)
    rw [ZMod.natCast_eq_zero_iff, h4] at h5
    omega
  obtain ⟨h3, h5⟩ := eq_one_of_mul_add_ne h4 (hu.isUnit_mu i 0) h2
  exact ⟨σ 0 i, h5, fun x => by rw [h1 x, h3, one_mul]⟩

/-! ### The flip -/

/-- **The repairing flip.** If a regular uniform symmetry of the web adds different units to the
classes modulo 4 of the notes and of the blocks, the web has a uniform symmetry that keeps the
classes of the notes and changes the sign of those of the blocks. -/
theorem exists_flip (hp : Coprimes p) {i : Fin n} (hi : i.val = 0) (h4 : p i = 4)
    (hc : c ∈ uniformWeb A) (h1 : Regular c.1) (h2 : Regular c.2) {r r' : ZMod (p i)}
    (hr : ∀ x, c.1 x i = x i + r) (hr' : ∀ y, c.2 y i = y i + r') (h2r : r' - r = 2) :
    ∃ f ∈ uniformWeb A, (∀ x, f.1 x i = x i) ∧ ∀ y, f.2 y i = -y i := by
  classical
  -- the points with the same class
  have hag : ∀ {x y : Pt p}, x i = y i → Agree 1 x y := fun h j hj => by
    obtain rfl : j = i := Fin.ext (by omega)
    exact h
  have hpos : ∀ {l : Fin n}, 1 ≤ l.val → i < l := fun h => Fin.lt_def.2 (by omega)
  -- the element `h`, whose order is a power of 2
  obtain ⟨E, hE⟩ := exists_nat hp (Pi.single i 1 : Pt p)
  have hE1 : E • (1 : Pt p) = Pi.single i 1 := by ext l; rw [nsmul_one_apply, hE]
  have hEi : (E : ZMod (p i)) = 1 := by rw [hE, Pi.single_eq_same]
  set g := shift (Pi.single i (-r) : Pt p) * c ^ E with hg
  have hgm : g ∈ uniformWeb A := mul_mem (shift_mem A _) (pow_mem hc E)
  have hg1 : ∀ x, g.1 x i = x i + 0 := fun x => by
    change (c.1 ^ E) x i + (Pi.single i (-r) : Pt p) i = _
    rw [pow_apply_level hr, hEi, Pi.single_eq_same]; ring
  have hg2 : ∀ y, g.2 y i = y i + 2 := fun y => by
    change (c.2 ^ E) y i + (Pi.single i (-r) : Pt p) i = _
    rw [pow_apply_level hr', hEi, Pi.single_eq_same, ← h2r]; ring
  obtain ⟨e, s, w, he, hord⟩ := exists_pow_iterate g Nat.prime_two
  set h := g ^ e with hh
  have hhm : h ∈ uniformWeb A := pow_mem hgm e
  have hh1 : ∀ x, h.1 x i = x i := fun x => by
    have := pow_apply_level hg1 e x
    rw [mul_zero, add_zero] at this
    exact this
  have hh2 : ∀ y, h.2 y i = y i + 2 := fun y => by
    refine (pow_apply_level hg2 e y).trans ?_
    rw [he]
    push_cast
    linear_combination (w : ZMod (p i)) * two_mul_two h4
  -- the levels seen by the even rows and by the odd rows
  let W : Set (Fin n) := {l | 1 ≤ l.val ∧ ∃ d : Pt p, (d i = 0 ∨ d i = 2) ∧ Sees A 1 d l}
  let B : Set (Fin n) := {l | 1 ≤ l.val ∧ ∃ d : Pt p, ¬(d i = 0 ∨ d i = 2) ∧ Sees A 1 d l}
  have hWi : i ∉ W := fun h => absurd h.1 (by omega)
  have hBi : i ∉ B := fun h => absurd h.1 (by omega)
  have hi1 : i.val < 1 := by omega
  -- at a level seen by both, `g` has multiplier 1
  have hmu : ∀ l ∈ W ∩ B, ∀ x, mu h.1 l x = 1 := by
    rintro l ⟨⟨hl, d, hd, a, ha, haN⟩, ⟨_, d', hd', a', ha', haN'⟩⟩
    have : Fact (p l).Prime := prime_of_pos hl
    have hv : ¬((a' - a) i = 0 ∨ (a' - a) i = 2) := by
      rw [Pi.sub_apply, ← ha i hi1, ← ha' i hi1, even_sub_iff h4]
      exact fun h => hd' (h.2 hd)
    have hs := single_mem_of_mem hp _ (sub_mem_Hsub haN' haN) (isUnit_of_odd h4 hv) 1
    have hm := (mu_pow_eq_one_of hp hc h1 h2 (rho_eq_of_nstar hp hc h1 h2 l) (δ := E)
      (hE1 ▸ hs)).1
    refine mu_pow_of_eq_one hgm.1 (fun x => ?_) e
    have := (uniform_add (Pi.single i (-r) : Pt p)).1.mu_comp (hc.1.pow E) l x
    rw [(uniform_add _).2, hm, one_mul] at this
    exact this
  -- so `h` moves no such coordinate of a note
  have hfix : ∀ l ∈ W ∩ B, ∀ x, h.1 x l = x l := by
    refine fix_of_seen (i := 1) hhm.1 (fun x => hag (hh1 x).symm) (fun d l hl hd x v hv => ?_)
      (fun l ⟨h1, d, h2, h3⟩ => ⟨h1, d, h3, fun l' hl' h4 => ⟨hl', d, h2, h4⟩⟩)
      (fun l ⟨h1, d, h2, h3⟩ => ⟨h1, d, h3, fun l' hl' h4 => ⟨hl', d, h2, h4⟩⟩)
      hmu (N := 2 ^ s) (fun x => ?_) fun l hl => (ZMod.isUnit_iff_coprime _ _).2 ?_
    · have : Fact (p l).Prime := prime_of_pos hl
      have h3 := note_twin (x := x) (y := x + d) hhm (v := v) (by simpa using hv)
      exact sub_eq_zero.1 (apply_eq_zero_of_mem_rowPer hp hl h3
        ((sees_map_iff hp hhm hl).2 (by simpa using hd)))
    · have h3 : h.1 ^ 2 ^ s = 1 := congrArg Prod.fst hord
      rw [← Equiv.Perm.coe_pow, h3]; rfl
    · exact (Nat.Coprime.coprime_dvd_left (h4 ▸ by norm_num) (hp (hpos hl.1.1).ne)).pow_left s
  -- the maps on the notes and on the blocks
  let S : ZMod (p i) → Set (Fin n) := fun a => if a = 0 ∨ a = 2 then W else B
  have hSi : ∀ a, i ∉ S a := fun a => by simp only [S]; split_ifs <;> assumption
  let f₁ : Pt p → Pt p := fun x l => if l ∈ S (x i) then x l else h.1 x l
  let f₂ : Pt p → Pt p := fun y => if y i = 0 ∨ y i = 2 then y else h.2 y
  have f1i : ∀ x, f₁ x i = x i := fun x => by simp only [f₁, hSi, ite_false, hh1]
  have f2i : ∀ y, f₂ y i = -y i := fun y => by
    rw [neg_eq_ite h4]
    simp only [f₂]
    split_ifs
    · rfl
    · exact hh2 y
  have hcases : ∀ {l : Fin n} {x x' : Pt p}, Agree l x x' → l ≠ i → x i = x' i := fun h hl =>
    h i (hi ▸ Nat.pos_of_ne_zero fun h0 => hl (Fin.ext (h0.trans hi.symm)))
  have u1 : Uniform f₁ := (uniform_of (fun l x => if l ∈ S (x i) then 1 else mu h.1 l x)
    (fun l x x' hx => by
      rcases eq_or_ne l i with rfl | hl
      · simp only [f₁, hSi, ite_false]; exact hhm.1.sub_eq hx
      · simp only [f₁, ← hcases hx hl]
        split_ifs
        · rw [one_mul]
        · exact hhm.1.sub_eq hx)
    fun l x => by split_ifs; exacts [isUnit_one, hhm.1.isUnit_mu l x]).1
  have u2 : Uniform f₂ := (uniform_of
    (fun l y => if l = i then -1 else if y i = 0 ∨ y i = 2 then 1 else mu h.2 l y)
    (fun l y y' hy => by
      rcases eq_or_ne l i with rfl | hl
      · rw [f2i, f2i, ite_eq_left rfl]; ring
      · rw [ite_eq_right hl]
        simp only [f₂, ← hcases hy hl]
        split_ifs
        · rw [one_mul]
        · exact hhm.2.1.sub_eq hy)
    fun l y => by split_ifs; exacts [isUnit_one.neg, isUnit_one, hhm.2.1.isUnit_mu l y]).1
  -- they keep the web
  have hSrow : ∀ {x y : Pt p} {l : Fin n}, (y i = 0 ∨ y i = 2) → 1 ≤ l.val → Sees A 1 (y - x) l →
      l ∈ S (x i) := fun {x y l} hy hl hs => by
    have h3 := even_sub_iff h4 (y i) (x i)
    simp only [S]
    split_ifs with hx
    · exact ⟨hl, y - x, h3.2 (by simp [hy, hx]), hs⟩
    · exact ⟨hl, y - x, fun h => hx ((h3.1 h).1 hy), hs⟩
  have hSrow' : ∀ {x y : Pt p} {l : Fin n}, ¬(y i = 0 ∨ y i = 2) → 1 ≤ l.val →
      Sees A 1 (y - x) l → l ∈ S (x i) → l ∈ W ∩ B := fun {x y l} hy hl hs hlS => by
    have h3 := even_sub_iff h4 (y i) (x i)
    simp only [S] at hlS
    split_ifs at hlS with hx
    · exact ⟨hlS, hl, y - x, fun h => hy ((h3.1 h).2 hx), hs⟩
    · exact ⟨⟨hl, y - x, h3.2 (by simp [hy, hx]), hs⟩, hlS⟩
  have hweb : KeepsWeb A u1.toPerm u2.toPerm := by
    intro x y
    rw [Uniform.coe_toPerm, Uniform.coe_toPerm]
    by_cases hy : y i = 0 ∨ y i = 2
    · have e2 : f₂ y = y := by simp only [f₂, ite_eq_left hy]
      rw [e2]
      refine mem_iff_of_agree (m := 1) (hag (by rw [Pi.sub_apply, Pi.sub_apply, f1i]))
        fun l hl hs => ?_
      simp only [Pi.sub_apply, f₁, ite_eq_left (hSrow hy hl hs)]
    · have e2 : f₂ y = h.2 y := by simp only [f₂, ite_eq_right hy]
      rw [e2, hhm.2.2 x y]
      refine mem_iff_of_agree (m := 1) (hag (by rw [Pi.sub_apply, Pi.sub_apply, f1i, hh1]))
        fun l hl hs => ?_
      have hs' := (sees_map_iff hp hhm hl).1 hs
      rw [Pi.sub_apply, Pi.sub_apply]
      congr 1
      simp only [f₁]
      split_ifs with hlS
      · exact hfix l (hSrow' hy hl hs' hlS) x
      · rfl
  exact ⟨(u1.toPerm, u2.toPerm), ⟨u1, u2, hweb⟩, f1i, f2i⟩

/-! ### The main theorem -/

/-- **The main theorem.** In the group of the uniform symmetries of the web of a set `A` none of
whose coordinates is idle, each regular symmetry has a power, of exponent prime to the number of
points, conjugate to the translation by `1`. The levels are primes, or 4 and then odd primes. -/
theorem exists_conj_pow_eq_shift (hp : Coprimes p) (hA : ∀ i, (Nstar A i).Nonempty)
    (hc : c ∈ uniformWeb A) (h1 : Regular c.1) (h2 : Regular c.2) :
    ∃ ψ ∈ uniformWeb A, ∃ u : ℕ, (∀ j, IsUnit (u : ZMod (p j))) ∧ ψ * c ^ u * ψ⁻¹ = shift 1 := by
  by_cases hall : ∀ i, (p i).Prime
  · exact Good.exists_conj_pow_eq_shift hp hA (m₀ := 0) (fun i _ => hall i)
      ⟨hc, ⟨hc.1, h1, fun _ => agree_zero _ _⟩, ⟨hc.2.1, h2, fun _ => agree_zero _ _⟩⟩
  obtain ⟨i, hi⟩ := not_forall.1 hall
  obtain ⟨h4, hi0⟩ := (LevelSizes.prime_or (p := p) i).resolve_left hi
  obtain ⟨r, hr, hr1⟩ := exists_add_of_regular hp hi0 h4 hc.1 h1
  obtain ⟨r', hr', hr2⟩ := exists_add_of_regular hp hi0 h4 hc.2.1 h2
  -- make the two units equal
  obtain ⟨f, hf, e1, e2⟩ : ∃ f ∈ uniformWeb A, (∀ x, (f * c * f⁻¹).1 x i = x i + r) ∧
      ∀ y, (f * c * f⁻¹).2 y i = y i + r := by
    by_cases hrr : r' = r
    · exact ⟨1, one_mem _, by simpa using hr1, by simpa [hrr] using hr2⟩
    · obtain ⟨h3, h5⟩ := eq_neg_of_units h4 hr hr' hrr
      obtain ⟨f, hf, f1, f2⟩ := exists_flip hp hi0 h4 hc h1 h2 hr1 hr2 h5
      refine ⟨f, hf, fun x => ?_, fun y => ?_⟩
      · obtain ⟨x, rfl⟩ := f.1.surjective x
        change f.1 (c.1 (f.1⁻¹ (f.1 x))) i = _
        rw [show f.1⁻¹ (f.1 x) = x by simp, f1, f1, hr1]
      · obtain ⟨y, rfl⟩ := f.2.surjective y
        change f.2 (c.2 (f.2⁻¹ (f.2 y))) i = _
        rw [show f.2⁻¹ (f.2 y) = y by simp, f2, f2, hr2, h3]; ring
  -- a power acts as `+1` on the classes
  obtain ⟨v, hv⟩ := exists_nat hp (Function.update (1 : Pt p) i ↑hr.unit⁻¹)
  have hvi : (v : ZMod (p i)) = ↑hr.unit⁻¹ := by simp [hv]
  have hv1 : ∀ j, j ≠ i → (v : ZMod (p j)) = 1 := fun j hj => by simp [hv, hj]
  have hv0 : ∀ j, IsUnit (v : ZMod (p j)) := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · rw [hvi]; exact Units.isUnit _
    · rw [hv1 j hj]; exact isUnit_one
  have hva : (v : ZMod (p i)) * r = 1 := by rw [hvi, IsUnit.val_inv_mul]
  have hcm : f * c * f⁻¹ ∈ uniformWeb A := mul_mem (mul_mem hf hc) (inv_mem hf)
  have h0 : ∀ x y : Pt p, Agree i x y := fun x y j hj => absurd hj (by omega)
  have s1 : Step i (f * c * f⁻¹).1 := ⟨hcm.1, h1.conj f.1, fun _ => h0 _ _⟩
  have s2 : Step i (f * c * f⁻¹).2 := ⟨hcm.2.1, h2.conj f.2, fun _ => h0 _ _⟩
  have hg : Good A (i + 1) ((f * c * f⁻¹) ^ v) := ⟨pow_mem hcm v,
    s1.succ_pow hp e1 hv0 (fun j hj => hv1 j hj.ne) hva,
    s2.succ_pow hp e2 hv0 (fun j hj => hv1 j hj.ne) hva⟩
  obtain ⟨ψ, hψ, u, hu, h3⟩ := hg.exists_conj_pow_eq_shift hp hA fun j hj =>
    (prime_of_pos ((Nat.succ_pos _).trans_le hj)).out
  refine ⟨ψ * f, mul_mem hψ hf, v * u, fun j => by
    rw [Nat.cast_mul]; exact (hv0 j).mul (hu j), ?_⟩
  rw [← h3, conj_pow, conj_pow, pow_mul]
  simp [mul_assoc]

end OrbitCover.Squarefree
