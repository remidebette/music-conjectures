module

public import MusicConjectures.Chords.BCIClassStep

/-!
# Gluing symmetries along the residues of an earlier prime (Lemma Q)

Notation of `BCIClassStep.lean`. Let `ℓ = p j` with `j < i`, and suppose that a power of `rho` is a
function of the coordinate `j` alone. `Good.exists_const_of_coordinate` conjugates `c` so that this
power becomes constant.

The conjugation uses on the points of coordinate `r` at `j` a symmetry `ξ r`, a power of a `slip`
whose order is a power of `ℓ`. The rows of the web at level `i` join a residue of the notes to one
residue of the blocks (*within* rows) or to the others (*between* rows). The map is `ξ r` on the
levels seen by a within row and by no between row, and the identity on the other levels. It keeps
the web because `ξ r` is already the identity on the levels seen by rows of both kinds
(`fix_of_seen`).

Paper proof: `notes/problems/bci-2m-squarefree-proof.md`, Lemma Q, in a form that treats all the
rows of one kind together.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open TwoQP

variable {n : ℕ} {p : Fin n → ℕ} [∀ i, Fact (p i).Prime] {A : Set (Pt p)}
  {c : Equiv.Perm (Pt p) × Equiv.Perm (Pt p)}

open scoped Classical in
/-- A map that keeps the `i`-fibres, moves the twins of rows of both kinds alike, and has multiplier
1 on the levels seen by both kinds, is the identity on these levels when its order is prime to
them. -/
theorem fix_of_seen {i : Fin n} {f : Pt p → Pt p} (hf : Uniform f)
    (hfix : ∀ x, Agree i x (f x)) {W B : Set (Fin n)}
    (tw : ∀ d l, i ≤ l → Sees A i d l → ∀ x, ∀ v ∈ rowPer A i d, f (x + v) l = f x l)
    (hW : ∀ l ∈ W, i ≤ l ∧ ∃ d, Sees A i d l ∧ ∀ l', i ≤ l' → Sees A i d l' → l' ∈ W)
    (hB : ∀ l ∈ B, i ≤ l ∧ ∃ d, Sees A i d l ∧ ∀ l', i ≤ l' → Sees A i d l' → l' ∈ B)
    (h1 : ∀ l ∈ W ∩ B, ∀ x, mu f l x = 1) {N : ℕ} (hN : ∀ x, f^[N] x = x)
    (hNp : ∀ l ∈ W ∩ B, (N : ZMod (p l)) ≠ 0) : ∀ l ∈ W ∩ B, ∀ x, f x l = x l := by
  refine apply_eq_of_iterate (F := {j | j < i}) (fun l hl x x' hF hS => ?_)
    (fun x j hj => (hfix x j hj).symm) hN hNp
  obtain ⟨hil, d, hd, hdW⟩ := hW l hl.1
  obtain ⟨-, b, hb, hbB⟩ := hB l hl.2
  let v : Pt p := fun j => if j ∈ B then 0 else x' j - x j
  let w : Pt p := fun j => if j ∈ B ∧ j ∉ W then x' j - x j else 0
  have hv : v ∈ rowPer A i b := by
    refine mem_rowPer_of (fun j hj => ?_) fun l' hl' hne hs => hne (by simp [v, hbB l' hl' hs])
    simp [v, hF j hj]
  have hw : w ∈ rowPer A i d := by
    refine mem_rowPer_of (fun j hj => ?_) fun l' hl' hne hs => hne (by simp [w, hdW l' hl' hs])
    simp [w, hF j hj]
  have e1 := tw b l hil hb x v hv
  have e2 := tw d l hil hd (x + v) w hw
  have hag : Agree l (x + v + w) x' := fun j hj => by
    by_cases hjB : j ∈ B
    · by_cases hjW : j ∈ W
      · simp [v, w, hjB, hjW, hS j ⟨hjW, hjB⟩ hj]
      · simp [v, w, hjB, hjW]
    · simp [v, w, hjB]
  have e3 := hf.sub_eq hag
  rw [h1 l hl, one_mul, e2, e1] at e3
  rw [e3]
  simp [v, w, hl.1, hl.2]

open scoped Classical in
/-- The map that acts on the levels of `T` as `ξ r`, with `r` the coordinate `j` counted from
`e`. -/
noncomputable def residueGlue (j : Fin n) (T : Set (Fin n)) (ξ : ZMod (p j) → Equiv.Perm (Pt p))
    (e : ZMod (p j)) (x : Pt p) : Pt p := fun l => if l ∈ T then ξ (x j - e) x l else x l

theorem residueGlue_of_mem {j : Fin n} {T : Set (Fin n)} {ξ : ZMod (p j) → Equiv.Perm (Pt p)}
    {e : ZMod (p j)} {l : Fin n} (hl : l ∈ T) (x : Pt p) :
    residueGlue j T ξ e x l = ξ (x j - e) x l := by simp [residueGlue, hl]

theorem residueGlue_of_notMem {j : Fin n} {T : Set (Fin n)} {ξ : ZMod (p j) → Equiv.Perm (Pt p)}
    {e : ZMod (p j)} {l : Fin n} (hl : l ∉ T) (x : Pt p) : residueGlue j T ξ e x l = x l := by
  simp [residueGlue, hl]

open scoped Classical in
theorem residueGlue_uniform {j : Fin n} {T : Set (Fin n)} (hT : ∀ l ∈ T, j < l)
    {ξ : ZMod (p j) → Equiv.Perm (Pt p)} (hξ : ∀ r, Uniform (ξ r)) (e : ZMod (p j)) :
    Uniform (residueGlue j T ξ e) ∧ ∀ l x, mu (residueGlue j T ξ e) l x =
      if l ∈ T then mu (ξ (x j - e)) l x else 1 := by
  refine uniform_of (fun l x => if l ∈ T then mu (ξ (x j - e)) l x else 1) (fun l x x' h => ?_)
    fun l x => ?_
  · by_cases hl : l ∈ T
    · rw [residueGlue_of_mem hl, residueGlue_of_mem hl, ← h j (hT l hl), (hξ _).sub_eq h]
      simp [hl]
    · simp [residueGlue_of_notMem hl, hl]
  · split_ifs
    · exact (hξ _).mu_ne_zero _ _
    · exact one_ne_zero

theorem residueGlue_agree {i j : Fin n} {T : Set (Fin n)} {ξ : ZMod (p j) → Equiv.Perm (Pt p)}
    (hξ : ∀ r x, Agree i x (ξ r x)) (e : ZMod (p j)) (x : Pt p) :
    Agree i x (residueGlue j T ξ e x) := fun l hl => by
  by_cases h : l ∈ T
  · rw [residueGlue_of_mem h]; exact hξ _ x l hl
  · rw [residueGlue_of_notMem h]

/-- A power of a permutation of `Pt p` whose order is a power of the prime `ℓ`, with an exponent
that is `1` modulo `ℓ`. -/
theorem exists_pow_iterate {G : Type*} [Group G] [Finite G] (g : G) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∃ e s w : ℕ, e = 1 + ℓ * w ∧ (g ^ e) ^ ℓ ^ s = 1 := by
  obtain ⟨s, o, ho, hs⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g).ne' ℓ hℓ.ne_one
  have hcop : o.Coprime ℓ := ((Nat.Prime.coprime_iff_not_dvd hℓ).2 ho).symm
  obtain ⟨b, -, hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hℓ.one_lt
  refine ⟨o * b, s, o * b / ℓ, by have := Nat.div_add_mod (o * b) ℓ; omega, ?_⟩
  rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hs]
  exact ⟨b, by ring⟩

/-- **Lemma Q.** If the power `m` of `rho` is a function `X` of the coordinate `j < i` alone, of
constant power `p j`, a conjugation makes it constant. -/
theorem Good.exists_const_of_coordinate (hp : Function.Injective p) {i j : Fin n} (hji : j < i)
    (h : Good A i c) {e : Pt p} (he : e ∈ Nstar A i) {m : ℕ} {X : Pt p → ZMod (p i)}
    (hX : ∀ x, rho c.1 i x ^ m = X x) (hX' : ∀ y, rho c.2 i y ^ m = X (y - e))
    (hper : ∀ x, X (x + p j • 1) = X x) {C : ZMod (p i)} (hC : ∀ x, X x ^ p j = C) :
    ∃ ψ ∈ fibWeb A i, ∃ C',
      (∀ x, (mu ψ.1 i x * rho c.1 i x) ^ m = C') ∧ ∀ y, (mu ψ.2 i y * rho c.2 i y) ^ m = C' := by
  classical
  have h62 := fun l => rho_eq_of_nstar hp h.mem h.note.regular h.block.regular l
  -- `X` depends on the coordinate `j` only
  have hXj : ∀ x x' : Pt p, x j = x' j → X x = X x' := by
    intro x x' hx
    obtain ⟨N, hN⟩ := exists_nat hp (x' - x)
    have h0 : (N : ZMod (p j)) = 0 := by rw [hN]; simp [hx]
    obtain ⟨N', rfl⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h0
    have hall : ∀ k : ℕ, X (x + (p j * k) • 1) = X x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [mul_add, mul_one, add_nsmul, ← add_assoc, hper, ih]
    rw [← hall N']
    congr 1
    ext l
    rw [Pi.add_apply, nsmul_one_apply, hN]
    simp
  have hne : ∀ x, rho c.1 i x ≠ 0 := rho_ne_zero hp h.note.uniform h.note.regular i
  have hne' : ∀ y, rho c.2 i y ≠ 0 := rho_ne_zero hp h.block.uniform h.block.regular i
  have hC0 : C ≠ 0 := by rw [← hC 0, ← hX]; exact pow_ne_zero _ (pow_ne_zero _ (hne 0))
  by_cases hs : (Pi.single j 1 : Pt p) ∈ Hsub A i
  · -- the coordinate `j` joins the components: `X` is constant already
    have hconst : ∀ x, X x = X 0 := by
      intro x
      rw [hXj x (0 + Pi.single j (x j)) (by simp), ← hX, ← hX, ← rho_note_add_of (h62 i)
        (single_mem_of_mem hp _ hs (by simp) (x j)) 0]
    refine ⟨1, one_mem _, X 0, fun x => ?_, fun y => ?_⟩
    · rw [show mu ((1 : Equiv.Perm (Pt p) × Equiv.Perm (Pt p)).1) i x = 1 from uniform_id.2 i x,
        one_mul, hX, hconst]
    · rw [show mu ((1 : Equiv.Perm (Pt p) × Equiv.Perm (Pt p)).2) i y = 1 from uniform_id.2 i y,
        one_mul, hX', hconst]
  -- the slips of the residues
  choose k hk using fun r : ZMod (p j) => exists_nat hp (Pi.single j r : Pt p)
  have hk' : ∀ r, k r • (1 : Pt p) = Pi.single j r := fun r => by
    ext l; rw [nsmul_one_apply, hk]
  let Φ : ZMod (p j) → Equiv.Perm (Pt p) × Equiv.Perm (Pt p) := fun r =>
    (slip c.1 (k r), slip c.2 (k r))
  have hΦ : ∀ r, Φ r ∈ fibWeb A i := fun r => h.slip_mem _
  choose E s w hE hord using fun r => exists_pow_iterate (Φ r) (Fact.out : (p j).Prime)
  let ξ : ZMod (p j) → Equiv.Perm (Pt p) × Equiv.Perm (Pt p) := fun r => Φ r ^ E r
  have hξ : ∀ r, ξ r ∈ fibWeb A i := fun r => pow_mem (hΦ r) _
  -- the multipliers of `ξ r` at level `i`
  have hmul : ∀ (μ q a b : ZMod (p i)) (r : ZMod (p j)), q ≠ 0 → (μ * q) ^ m = a → q ^ m = b →
      a ^ p j = C → b ^ p j = C → (μ ^ E r * q) ^ m = a := by
    intro μ q a b r hq h1 h2 h3 h4
    have hb : (μ ^ m) ^ p j = 1 := by
      have : (μ ^ m) ^ p j * C = C := by rw [← h4, ← h2, ← mul_pow, ← mul_pow, h1, h3, h2, h4]
      exact mul_right_cancel₀ hC0 (this.trans (one_mul C).symm)
    rw [mul_pow, ← pow_mul, mul_comm (E r) m, pow_mul, hE, pow_add, pow_one, pow_mul, hb, one_pow,
      mul_one, ← mul_pow, h1]
  have hξ1 : ∀ r x, (mu (ξ r).1 i x * rho c.1 i x) ^ m = X (x - Pi.single j r) := by
    intro r x
    rw [show (ξ r).1 = (Φ r).1 ^ E r from rfl, mu_pow_fib (hΦ r).2.1]
    refine hmul _ _ _ (X x) r (hne x) ?_ (hX x) (hC _) (hC _)
    rw [h.note.mu_slip_mul_rho hp, hk', hX]
  have hξ2 : ∀ r y, (mu (ξ r).2 i y * rho c.2 i y) ^ m = X (y - e - Pi.single j r) := by
    intro r y
    rw [show (ξ r).2 = (Φ r).2 ^ E r from rfl, mu_pow_fib (hΦ r).2.2]
    refine hmul _ _ _ (X (y - e)) r (hne' y) ?_ (hX' y) (hC _) (hC _)
    rw [h.block.mu_slip_mul_rho hp, hk', hX', sub_right_comm]
  -- the levels seen by the within rows and by the between rows
  let W : Set (Fin n) := {l | i ≤ l ∧ ∃ d : Pt p, d j = e j ∧ Sees A i d l}
  let B : Set (Fin n) := {l | i ≤ l ∧ ∃ d : Pt p, d j ≠ e j ∧ Sees A i d l}
  have hiB : i ∉ B := fun ⟨_, d, hd, hds⟩ => hs <| by
    have := sub_mem_Hsub (sees_self_iff.1 hds) he
    exact single_mem_of_mem hp _ this (i := j) (by simpa using sub_ne_zero.2 hd) 1
  have hiW : i ∈ W := ⟨le_rfl, e, rfl, sees_self_iff.2 he⟩
  have hiT : i ∈ W \ B := ⟨hiW, hiB⟩
  -- on the levels seen by both, `ξ r` is the identity
  have hH : ∀ l ∈ W ∩ B, ∀ r, Pi.single j r ∈ Hsub A l := by
    rintro l ⟨⟨_, d, hd, a, ha, haN⟩, ⟨_, d', hd', a', ha', haN'⟩⟩ r
    refine single_mem_of_mem hp _ (sub_mem_Hsub haN' haN) ?_ r
    rw [Pi.sub_apply, ← ha j hji, ← ha' j hji, hd]
    exact sub_ne_zero.2 hd'
  have hWl : ∀ l ∈ W, i ≤ l ∧ ∃ d, Sees A i d l ∧ ∀ l', i ≤ l' → Sees A i d l' → l' ∈ W :=
    fun l ⟨h1, d, h2, h3⟩ => ⟨h1, d, h3, fun l' hl' h4 => ⟨hl', d, h2, h4⟩⟩
  have hBl : ∀ l ∈ B, i ≤ l ∧ ∃ d, Sees A i d l ∧ ∀ l', i ≤ l' → Sees A i d l' → l' ∈ B :=
    fun l ⟨h1, d, h2, h3⟩ => ⟨h1, d, h3, fun l' hl' h4 => ⟨hl', d, h2, h4⟩⟩
  have hNp : ∀ r, ∀ l ∈ W ∩ B, ((p j ^ s r : ℕ) : ZMod (p l)) ≠ 0 := by
    intro r l hl h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have h1 := (Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1
      ((Fact.out : (p l).Prime).dvd_of_dvd_pow h0)
    exact absurd (hp h1) (hji.trans_le hl.1.1).ne'
  have mu1 : ∀ {σ : Equiv.Perm (Pt p)}, Uniform σ → ∀ l, (∀ x, mu σ l x = 1) →
      ∀ a x, mu ⇑(σ ^ a) l x = 1 := by
    intro σ hσ l h1 a
    induction a with
    | zero => exact uniform_id.2 l
    | succ a ih =>
      intro x
      rw [pow_succ, Equiv.Perm.coe_mul, (hσ.pow a).mu_comp hσ, ih, h1, one_mul]
  have muinv : ∀ {σ : Equiv.Perm (Pt p)}, Uniform σ → ∀ l, (∀ x, mu σ l x = 1) →
      ∀ x, mu ⇑(σ⁻¹) l x = 1 := by
    intro σ hσ l h1 x
    have := hσ.mu_comp hσ.symm l x
    rw [h1, one_mul, ← Equiv.Perm.coe_mul, mul_inv_cancel] at this
    exact this.symm.trans (uniform_id.2 l x)
  have hξmu : ∀ r, ∀ l ∈ W ∩ B, (∀ x, mu (ξ r).1 l x = 1) ∧ ∀ y, mu (ξ r).2 l y = 1 := by
    intro r l hl
    have h1 := mu_pow_eq_one_of hp h.mem h.note.regular h.block.regular (h62 l)
      (δ := k r) (by rw [hk']; exact hH l hl r)
    refine ⟨mu1 (hΦ r).2.1.1 l (fun x => ?_) _, mu1 (hΦ r).2.2.1 l (fun x => ?_) _⟩
    · rw [show (Φ r).1 = slip c.1 (k r) from rfl, mu_slip, inv_pow]
      exact muinv (h.note.uniform.pow _) l h1.1 x
    · rw [show (Φ r).2 = slip c.2 (k r) from rfl, mu_slip, inv_pow]
      exact muinv (h.block.uniform.pow _) l h1.2 x
  have hit : ∀ r, (ξ r).1 ^ (p j ^ s r) = 1 ∧ (ξ r).2 ^ (p j ^ s r) = 1 := fun r =>
    ⟨congrArg Prod.fst (hord r), congrArg Prod.snd (hord r)⟩
  have hfix1 : ∀ r, ∀ l ∈ W ∩ B, ∀ x, (ξ r).1 x l = x l := by
    intro r
    refine fix_of_seen (hξ r).2.1.1 (hξ r).2.1.2 (fun d l hil hd x v hv => ?_) hWl hBl
      (fun l hl => (hξmu r l hl).1) (N := p j ^ s r) (fun x => ?_) (hNp r)
    · have h1 := note_twin (x := x) (y := x + d) (hξ r).1 (v := v) (by simpa using hv)
      exact sub_eq_zero.1 (apply_eq_zero_of_mem_rowPer hp hil h1
        ((sees_map_iff hp (hξ r).1 hil).2 (by simpa using hd)))
    · rw [← Equiv.Perm.coe_pow, (hit r).1]; rfl
  have hfix2 : ∀ r, ∀ l ∈ W ∩ B, ∀ y, (ξ r).2 y l = y l := by
    intro r
    refine fix_of_seen (hξ r).2.2.1 (hξ r).2.2.2 (fun d l hil hd y v hv => ?_) hWl hBl
      (fun l hl => (hξmu r l hl).2) (N := p j ^ s r) (fun x => ?_) (hNp r)
    · have h1 := block_twin (x := y - d) (y := y) (hξ r).1 (v := v) (by simpa using hv)
      exact sub_eq_zero.1 (apply_eq_zero_of_mem_rowPer hp hil h1
        ((sees_map_iff hp (hξ r).1 hil).2 (by simpa using hd)))
    · rw [← Equiv.Perm.coe_pow, (hit r).2]; rfl
  -- the glued pair
  have hT : ∀ l ∈ W \ B, j < l := fun l hl => hji.trans_le hl.1.1
  have hu1 := residueGlue_uniform hT (ξ := fun r => (ξ r).1) (fun r => (hξ r).2.1.1) 0
  have hu2 := residueGlue_uniform hT (ξ := fun r => (ξ r).2) (fun r => (hξ r).2.2.1) (e j)
  have ha1 := residueGlue_agree (T := W \ B) (ξ := fun r => (ξ r).1) (fun r => (hξ r).2.1.2) 0
  have ha2 := residueGlue_agree (T := W \ B) (ξ := fun r => (ξ r).2) (fun r => (hξ r).2.2.2) (e j)
  have hweb : KeepsWeb A hu1.1.toPerm hu2.1.toPerm := by
    intro x y
    rw [Uniform.coe_toPerm, Uniform.coe_toPerm]
    have hag := (ha2 y).sub (ha1 x)
    by_cases hr : (y - x) j = e j
    · -- a within row: compare with `ξ r`
      have hr' : y j - e j = x j - 0 := by rw [← hr, Pi.sub_apply]; ring
      rw [(hξ (x j - 0)).1.2.2 x y]
      refine mem_iff_of_agree (m := i) ((((hξ _).2.2.2 y).sub ((hξ _).2.1.2 x)).symm.trans hag)
        fun l hl hsee => ?_
      have hlW : l ∈ W := ⟨hl, y - x, hr, (sees_map_iff hp (hξ _).1 hl).1 hsee⟩
      by_cases hlB : l ∈ B
      · have hn : l ∉ W \ B := fun h => h.2 hlB
        rw [Pi.sub_apply, Pi.sub_apply, residueGlue_of_notMem hn, residueGlue_of_notMem hn,
          hfix1 _ l ⟨hlW, hlB⟩, hfix2 _ l ⟨hlW, hlB⟩]
      · have hlT : l ∈ W \ B := ⟨hlW, hlB⟩
        rw [Pi.sub_apply, Pi.sub_apply, residueGlue_of_mem hlT,
          residueGlue_of_mem hlT, hr']
    · -- a between row: the pair is the identity on the levels it sees
      refine mem_iff_of_agree (m := i) hag fun l hl hsee => ?_
      have hn : l ∉ W \ B := fun h => h.2 ⟨hl, y - x, hr, hsee⟩
      rw [Pi.sub_apply, Pi.sub_apply, residueGlue_of_notMem hn, residueGlue_of_notMem hn]
  refine ⟨(hu1.1.toPerm, hu2.1.toPerm), ⟨⟨hu1.1, hu2.1, hweb⟩, ⟨hu1.1, ha1⟩, ⟨hu2.1, ha2⟩⟩, X 0,
    fun x => ?_, fun y => ?_⟩
  · rw [Uniform.coe_toPerm, hu1.2, ite_eq_left hiT, hξ1]
    exact hXj _ _ (by simp)
  · rw [Uniform.coe_toPerm, hu2.2, ite_eq_left hiT, hξ2]
    exact hXj _ _ (by simp)

/-! ### The class step -/

/-- **The class step.** A conjugation by a symmetry of the web that keeps the `i`-fibres makes
`rho` one constant, the same on the notes and on the blocks. -/
theorem Good.exists_rho_const (hp : Function.Injective p) {i : Fin n} (h : Good A i c)
    (hA : (Nstar A i).Nonempty) :
    ∃ ψ ∈ fibWeb A i, ∃ C,
      (∀ x, rho (ψ * c * ψ⁻¹).1 i x = C) ∧ ∀ y, rho (ψ * c * ψ⁻¹).2 i y = C := by
  obtain ⟨e, he⟩ := hA
  suffices H : ∀ d : ℕ, 0 < d → ∀ c, Good A i c → ∀ C, (∀ x, rho c.1 i x ^ d = C) →
      (∀ y, rho c.2 i y ^ d = C) → ∃ ψ ∈ fibWeb A i, ∃ C,
        (∀ x, rho (ψ * c * ψ⁻¹).1 i x = C) ∧ ∀ y, rho (ψ * c * ψ⁻¹).2 i y = C by
    have h1 := (Fact.out : (p i).Prime).one_lt
    exact H (p i - 1) (by omega) c h 1
      (fun x => ZMod.pow_card_sub_one_eq_one (rho_ne_zero hp h.note.uniform h.note.regular i x))
      fun y => ZMod.pow_card_sub_one_eq_one (rho_ne_zero hp h.block.uniform h.block.regular i y)
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro hd c h C h1 h2
  rcases eq_or_ne d 1 with rfl | hd1
  · exact ⟨1, one_mem _, C, fun x => by simpa using h1 x, fun y => by simpa using h2 y⟩
  obtain ⟨ℓ, hℓ, m, rfl⟩ := Nat.exists_prime_and_dvd hd1
  have hm : 0 < m := Nat.pos_of_mul_pos_left hd
  have hlt : m < ℓ * m := lt_mul_of_one_lt_left hm hℓ.one_lt
  have conj1 : ∀ {c ψ}, Good A i c → ψ ∈ fibWeb A i → ∀ x,
      rho (ψ * c * ψ⁻¹).1 i x = mu ψ.1 i x * rho c.1 i x := fun hc hψ x =>
    rho_conj hp hc.note.uniform hc.note.regular hψ.2.1 x
  have conj2 : ∀ {c ψ}, Good A i c → ψ ∈ fibWeb A i → ∀ x,
      rho (ψ * c * ψ⁻¹).2 i x = mu ψ.2 i x * rho c.2 i x := fun hc hψ x =>
    rho_conj hp hc.block.uniform hc.block.regular hψ.2.2 x
  -- it is enough to make the power `m` constant
  suffices ∃ ψ ∈ fibWeb A i, ∃ C, (∀ x, rho (ψ * c * ψ⁻¹).1 i x ^ m = C) ∧
      ∀ y, rho (ψ * c * ψ⁻¹).2 i y ^ m = C by
    obtain ⟨ψ, hψ, C', h3, h4⟩ := this
    obtain ⟨φ, hφ, C'', h5, h6⟩ := ih m hlt hm _ (h.conj hψ) C' h3 h4
    refine ⟨φ * ψ, mul_mem hφ hψ, C'', ?_, ?_⟩
    · simpa [mul_assoc] using h5
    · simpa [mul_assoc] using h6
  by_cases hdvd : ∃ j : Fin n, j < i ∧ ℓ = p j
  · obtain ⟨j, hji, rfl⟩ := hdvd
    have hjm : j ∈ Finset.univ.filter fun l : Fin n => l.val < i.val := by simpa using hji
    have hcop : (∏ l ∈ (Finset.univ.filter fun l : Fin n => l.val < i.val).erase j, p l).Coprime
        (p j) := Nat.Coprime.prod_left fun l hl =>
      (Nat.coprime_primes Fact.out Fact.out).2 fun h => (Finset.mem_erase.1 hl).1 (hp h)
    obtain ⟨ψ, hψ, X, h3, h4, h5, h6⟩ := h.exists_average hp he hℓ.one_lt
      (Finset.mul_prod_erase _ _ hjm) hcop h1 h2
    have hg := h.conj hψ
    obtain ⟨φ, hφ, C', h7, h8⟩ := hg.exists_const_of_coordinate hp hji he (m := m) (X := X)
      (fun x => by rw [conj1 h hψ, h3]) (fun y => by rw [conj2 h hψ, h4]) h5 h6
    refine ⟨φ * ψ, mul_mem hφ hψ, C', fun x => ?_, fun y => ?_⟩
    · rw [← h7 x, ← conj1 hg hφ]; simp [mul_assoc]
    · rw [← h8 y, ← conj2 hg hφ]; simp [mul_assoc]
  · have hcop : (cnt p i).Coprime ℓ := Nat.Coprime.prod_left fun l hl =>
      (Nat.coprime_primes Fact.out hℓ).2 fun h => hdvd ⟨l, by simpa using hl, h.symm⟩
    obtain ⟨ψ, hψ, X, h3, h4, h5, -⟩ := h.exists_average hp he hℓ.one_lt (one_mul _) hcop h1 h2
    have hconst : ∀ x, X x = X 0 := by
      intro x
      obtain ⟨N, hN⟩ := exists_nat hp x
      have hx : x = N • 1 := by ext l; rw [nsmul_one_apply, hN]
      rw [hx]
      clear hx hN
      induction N with
      | zero => simp
      | succ N ih => rw [succ_nsmul, ← ih]; simpa using h5 (N • 1)
    exact ⟨ψ, hψ, X 0, fun x => by rw [conj1 h hψ, h3, hconst],
      fun y => by rw [conj2 h hψ, h4, hconst]⟩

end OrbitCover.Squarefree
