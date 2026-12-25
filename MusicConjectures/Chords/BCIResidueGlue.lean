module

public import MusicConjectures.Chords.BCIClassStep

/-!
# Gluing symmetries along the residues of an earlier prime (Lemma Q)

Notation of `BCIClassStep.lean`. Let `j < i` be a level, `ℓ` its prime (`p j = ℓ`, or `ℓ = 2` and
`p j = 4`), and suppose that a power of `rho` is a function of the coordinate `j` alone.
`Good.exists_const_of_coordinate` conjugates `c` so that this power becomes constant.

One step (`Good.exists_glue`) uses a subgroup `K` of the coordinate `j` and a map `κ` that is
constant on the cosets of `K`. On the points of coordinate `r` at `j` the conjugation is `ξ (κ r)`,
with `ξ r` a power of a `slip` whose order is a power of `ℓ`. The rows of the web at level `i` join
a coset of `K` in the notes to one coset in the blocks (*within* rows) or to the others (*between*
rows). The map is `ξ (κ r)` on the levels seen by a within row and by no between row, and the
identity on the other levels. It keeps the web because `ξ (κ r)` is already the identity on the
levels seen by rows of both kinds (`fix_of_seen`).

At a prime level one step is enough, with `K = 0` and `κ r = r`. At the level 4 there are two:
`K = 0` with `κ = 0, 0, 2, 2`, after which the power of `rho` depends on the parity only, then
`K = {0, 2}` with `κ = 0, 1, 0, 1` (`notes/problems/bci-4m.md`, section 4.3).

Paper proof: `notes/problems/bci-2m-squarefree-proof.md`, Lemma Q, in a form that treats all the
rows of one kind together.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open TwoQP

variable {n : ℕ} {p : Fin n → ℕ} {A : Set (Pt p)}
  {c : Equiv.Perm (Pt p) × Equiv.Perm (Pt p)}

open scoped Classical in
/-- A map that keeps the `m`-fibres, moves the twins of rows of both kinds alike, and has multiplier
1 on the levels seen by both kinds, is the identity on these levels when its order is prime to
them. -/
theorem fix_of_seen {i : ℕ} {f : Pt p → Pt p} (hf : Uniform f)
    (hfix : ∀ x, Agree i x (f x)) {W B : Set (Fin n)}
    (tw : ∀ d, ∀ l : Fin n, i ≤ l → Sees A i d l → ∀ x, ∀ v ∈ rowPer A i d, f (x + v) l = f x l)
    (hW : ∀ l ∈ W, i ≤ l ∧ ∃ d, Sees A i d l ∧ ∀ l' : Fin n, i ≤ l' → Sees A i d l' → l' ∈ W)
    (hB : ∀ l ∈ B, i ≤ l ∧ ∃ d, Sees A i d l ∧ ∀ l' : Fin n, i ≤ l' → Sees A i d l' → l' ∈ B)
    (h1 : ∀ l ∈ W ∩ B, ∀ x, mu f l x = 1) {N : ℕ} (hN : ∀ x, f^[N] x = x)
    (hNp : ∀ l ∈ W ∩ B, IsUnit (N : ZMod (p l))) : ∀ l ∈ W ∩ B, ∀ x, f x l = x l := by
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
    · exact (hξ _).isUnit_mu _ _
    · exact isUnit_one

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

variable [LevelSizes p]

/-- **One step of Lemma Q.** Let the power `m` of `rho` be a function `X` of the coordinate `j < i`
alone, of constant power `ℓ`, for a prime `ℓ` that divides `p j`. Let `K` be a subgroup of the
coordinate `j` that contains the coordinate `j` of each vector of `Hsub A i`, and `κ` a map constant
on the cosets of `K`, with values in each cyclic subgroup not contained in `K`. A conjugation
replaces `X x` by `X` at the point `x` moved by `-κ (x j)` along `j`. -/
theorem Good.exists_glue (hp : Coprimes p) {i j : Fin n} [Fact (p i).Prime] (hji : j < i)
    (h : Good A i c) {e : Pt p} (he : e ∈ Nstar A i) {m ℓ : ℕ} (hℓ : ℓ.Prime) (hℓj : ℓ ∣ p j)
    {X : Pt p → ZMod (p i)} (hX : ∀ x, rho c.1 i x ^ m = X x)
    (hX' : ∀ y, rho c.2 i y ^ m = X (y - e)) {C : ZMod (p i)} (hC : ∀ x, X x ^ ℓ = C)
    {K : AddSubgroup (ZMod (p j))} (hHK : ∀ v ∈ Hsub A i, v j ∈ K) {κ : ZMod (p j) → ZMod (p j)}
    (hκ : ∀ a b, a - b ∈ K → κ a = κ b) (hκK : ∀ v ∉ K, ∀ r, κ r ∈ AddSubgroup.zmultiples v) :
    ∃ ψ ∈ fibWeb A i, (∀ x, (mu ψ.1 i x * rho c.1 i x) ^ m = X (x - Pi.single j (κ (x j)))) ∧
      ∀ y, (mu ψ.2 i y * rho c.2 i y) ^ m = X (y - e - Pi.single j (κ ((y - e) j))) := by
  classical
  have hpr : ∀ l, i ≤ l → Fact (p l).Prime := fun l hl => prime_of_lt (hji.trans_le hl)
  have hne : ∀ x, rho c.1 i x ≠ 0 := rho_ne_zero hp h.note.uniform h.note.regular i
  have hne' : ∀ y, rho c.2 i y ≠ 0 := rho_ne_zero hp h.block.uniform h.block.regular i
  have hC0 : C ≠ 0 := by rw [← hC 0, ← hX]; exact pow_ne_zero _ (pow_ne_zero _ (hne 0))
  -- the slips of the residues
  choose k hk using fun r : ZMod (p j) => exists_nat hp (Pi.single j r : Pt p)
  have hk' : ∀ r, k r • (1 : Pt p) = Pi.single j r := fun r => by
    ext l; rw [nsmul_one_apply, hk]
  let Φ : ZMod (p j) → Equiv.Perm (Pt p) × Equiv.Perm (Pt p) := fun r =>
    (slip c.1 (k r), slip c.2 (k r))
  have hΦ : ∀ r, Φ r ∈ fibWeb A i := fun r => h.slip_mem _
  choose E s w hE hord using fun r => exists_pow_iterate (Φ r) hℓ
  let ξ : ZMod (p j) → Equiv.Perm (Pt p) × Equiv.Perm (Pt p) := fun r => Φ r ^ E r
  have hξ : ∀ r, ξ r ∈ fibWeb A i := fun r => pow_mem (hΦ r) _
  -- the multipliers of `ξ r` at level `i`
  have hmul : ∀ (μ q a b : ZMod (p i)) (r : ZMod (p j)), q ≠ 0 → (μ * q) ^ m = a → q ^ m = b →
      a ^ ℓ = C → b ^ ℓ = C → (μ ^ E r * q) ^ m = a := by
    intro μ q a b r hq h1 h2 h3 h4
    have hb : (μ ^ m) ^ ℓ = 1 := by
      have : (μ ^ m) ^ ℓ * C = C := by rw [← h4, ← h2, ← mul_pow, ← mul_pow, h1, h3, h2, h4]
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
  let W : Set (Fin n) := {l | i ≤ l ∧ ∃ d : Pt p, d j - e j ∈ K ∧ Sees A i d l}
  let B : Set (Fin n) := {l | i ≤ l ∧ ∃ d : Pt p, d j - e j ∉ K ∧ Sees A i d l}
  have hiB : i ∉ B := fun ⟨_, d, hd, hds⟩ => hd (hHK _ (sub_mem_Hsub (sees_self_iff.1 hds) he))
  have hiW : i ∈ W := ⟨le_rfl, e, by simp, sees_self_iff.2 he⟩
  have hiT : i ∈ W \ B := ⟨hiW, hiB⟩
  -- on the levels seen by both, `ξ (κ r)` is the identity
  have hH : ∀ l ∈ W ∩ B, ∀ r, Pi.single j (κ r) ∈ Hsub A l := by
    rintro l ⟨⟨_, d, hd, a, ha, haN⟩, ⟨_, d', hd', a', ha', haN'⟩⟩ r
    have hv : (a' - a) j ∉ K := fun hv => hd' <| by
      rw [Pi.sub_apply, ← ha j hji, ← ha' j hji] at hv
      simpa using add_mem hv hd
    obtain ⟨z, hz⟩ := hκK _ hv r
    have e1 : (Pi.single j (κ r) : Pt p) = Pi.single j (z : ZMod (p j)) * (a' - a) := by
      ext l'
      rcases eq_or_ne l' j with rfl | h
      · rw [← hz]; simp
      · simp [Pi.single_eq_of_ne h]
    exact e1 ▸ mul_mem_of_mem hp _ (sub_mem_Hsub haN' haN) _
  have hWl : ∀ l ∈ W, i ≤ l ∧ ∃ d, Sees A i d l ∧ ∀ l', i ≤ l' → Sees A i d l' → l' ∈ W :=
    fun l ⟨h1, d, h2, h3⟩ => ⟨h1, d, h3, fun l' hl' h4 => ⟨hl', d, h2, h4⟩⟩
  have hBl : ∀ l ∈ B, i ≤ l ∧ ∃ d, Sees A i d l ∧ ∀ l', i ≤ l' → Sees A i d l' → l' ∈ B :=
    fun l ⟨h1, d, h2, h3⟩ => ⟨h1, d, h3, fun l' hl' h4 => ⟨hl', d, h2, h4⟩⟩
  have hNp : ∀ r, ∀ l ∈ W ∩ B, IsUnit ((ℓ ^ s r : ℕ) : ZMod (p l)) := fun r l hl =>
    (ZMod.isUnit_iff_coprime _ _).2
      ((Nat.Coprime.coprime_dvd_left hℓj (hp (hji.trans_le hl.1.1).ne)).pow_left _)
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
  have hξmu : ∀ r, ∀ l ∈ W ∩ B,
      (∀ x, mu (ξ (κ r)).1 l x = 1) ∧ ∀ y, mu (ξ (κ r)).2 l y = 1 := by
    intro r l hl
    have := hpr l hl.1.1
    have h1 := mu_pow_eq_one_of hp h.mem h.note.regular h.block.regular
      (rho_eq_of_nstar hp h.mem h.note.regular h.block.regular l) (δ := k (κ r))
          (by rw [hk']; exact hH l hl r)
    refine ⟨mu1 (hΦ _).2.1.1 l (fun x => ?_) _, mu1 (hΦ _).2.2.1 l (fun x => ?_) _⟩
    · rw [show (Φ (κ r)).1 = slip c.1 (k (κ r)) from rfl, mu_slip, inv_pow]
      exact muinv (h.note.uniform.pow _) l h1.1 x
    · rw [show (Φ (κ r)).2 = slip c.2 (k (κ r)) from rfl, mu_slip, inv_pow]
      exact muinv (h.block.uniform.pow _) l h1.2 x
  have hit : ∀ r, (ξ r).1 ^ (ℓ ^ s r) = 1 ∧ (ξ r).2 ^ (ℓ ^ s r) = 1 := fun r =>
    ⟨congrArg Prod.fst (hord r), congrArg Prod.snd (hord r)⟩
  have hfix1 : ∀ r, ∀ l ∈ W ∩ B, ∀ x, (ξ (κ r)).1 x l = x l := by
    intro r
    refine fix_of_seen (hξ _).2.1.1 (hξ _).2.1.2 (fun d l hil hd x v hv => ?_) hWl hBl
      (fun l hl => (hξmu r l hl).1) (N := ℓ ^ s (κ r)) (fun x => ?_) (hNp _)
    · have := hpr l hil
      have h1 := note_twin (x := x) (y := x + d) (hξ (κ r)).1 (v := v) (by simpa using hv)
      exact sub_eq_zero.1 (apply_eq_zero_of_mem_rowPer hp hil h1
        ((sees_map_iff hp (hξ _).1 hil).2 (by simpa using hd)))
    · rw [← Equiv.Perm.coe_pow, (hit _).1]; rfl
  have hfix2 : ∀ r, ∀ l ∈ W ∩ B, ∀ y, (ξ (κ r)).2 y l = y l := by
    intro r
    refine fix_of_seen (hξ _).2.2.1 (hξ _).2.2.2 (fun d l hil hd y v hv => ?_) hWl hBl
      (fun l hl => (hξmu r l hl).2) (N := ℓ ^ s (κ r)) (fun x => ?_) (hNp _)
    · have := hpr l hil
      have h1 := block_twin (x := y - d) (y := y) (hξ (κ r)).1 (v := v) (by simpa using hv)
      exact sub_eq_zero.1 (apply_eq_zero_of_mem_rowPer hp hil h1
        ((sees_map_iff hp (hξ _).1 hil).2 (by simpa using hd)))
    · rw [← Equiv.Perm.coe_pow, (hit _).2]; rfl
  -- the glued pair
  have hT : ∀ l ∈ W \ B, j < l := fun l hl => hji.trans_le hl.1.1
  have hu1 := residueGlue_uniform hT (ξ := fun r => (ξ (κ r)).1) (fun r => (hξ _).2.1.1) 0
  have hu2 := residueGlue_uniform hT (ξ := fun r => (ξ (κ r)).2) (fun r => (hξ _).2.2.1) (e j)
  have ha1 := residueGlue_agree (T := W \ B) (ξ := fun r => (ξ (κ r)).1) (fun r => (hξ _).2.1.2) 0
  have ha2 := residueGlue_agree (T := W \ B) (ξ := fun r => (ξ (κ r)).2) (fun r => (hξ _).2.2.2)
      (e j)
  have hweb : KeepsWeb A hu1.1.toPerm hu2.1.toPerm := by
    intro x y
    rw [Uniform.coe_toPerm, Uniform.coe_toPerm]
    have hag := (ha2 y).sub (ha1 x)
    by_cases hr : (y - x) j - e j ∈ K
    · -- a within row: compare with `ξ (κ r)`
      have hr' : κ (y j - e j) = κ (x j - 0) := hκ _ _ (by
        rwa [show y j - e j - (x j - 0) = (y - x) j - e j by rw [Pi.sub_apply]; ring])
      rw [(hξ (κ (x j - 0))).1.2.2 x y]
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
  refine ⟨(hu1.1.toPerm, hu2.1.toPerm), ⟨⟨hu1.1, hu2.1, hweb⟩, ⟨hu1.1, ha1⟩, ⟨hu2.1, ha2⟩⟩,
    fun x => ?_, fun y => ?_⟩
  · rw [Uniform.coe_toPerm, hu1.2, ite_eq_left hiT, hξ1, sub_zero]
  · rw [Uniform.coe_toPerm, hu2.2, ite_eq_left hiT, hξ2, Pi.sub_apply]

/-- The power `m` of `rho` is constant after a conjugation, when it is a function of the coordinate
`j` that the group `Hsub A i` moves freely. -/
theorem Good.const_of_mem_Hsub (hp : Coprimes p) {i j : Fin n} [Fact (p i).Prime] (h : Good A i c)
    {m : ℕ} {X : Pt p → ZMod (p i)} (hX : ∀ x, rho c.1 i x ^ m = X x)
    (hXj : ∀ x x' : Pt p, x j = x' j → X x = X x') {v : Pt p} (hv : v ∈ Hsub A i) (x : Pt p) :
    X x = X (x + Pi.single j (v j)) := by
  have h62 := rho_eq_of_nstar hp h.mem h.note.regular h.block.regular i
  have e : X (x + Pi.single j (v j)) = X (x + v) := hXj _ _ (by simp)
  rw [e, ← hX, ← hX, ← rho_note_add_of h62 hv]

/-- **Lemma Q at a prime level.** If the power `m` of `rho` is a function `X` of the coordinate
`j < i` alone, of constant power `p j`, and `p j` is a prime, a conjugation makes it constant. -/
theorem Good.exists_const_of_coordinate (hp : Coprimes p) {i j : Fin n} [Fact (p i).Prime]
    [Fact (p j).Prime] (hji : j < i) (h : Good A i c) {e : Pt p} (he : e ∈ Nstar A i) {m : ℕ}
    {X : Pt p → ZMod (p i)} (hX : ∀ x, rho c.1 i x ^ m = X x)
    (hX' : ∀ y, rho c.2 i y ^ m = X (y - e)) (hXj : ∀ x x' : Pt p, x j = x' j → X x = X x')
    {C : ZMod (p i)} (hC : ∀ x, X x ^ p j = C) :
    ∃ ψ ∈ fibWeb A i, ∃ C',
      (∀ x, (mu ψ.1 i x * rho c.1 i x) ^ m = C') ∧ ∀ y, (mu ψ.2 i y * rho c.2 i y) ^ m = C' := by
  have hz : ∀ v : ZMod (p j), v ≠ 0 → ∀ r, r ∈ AddSubgroup.zmultiples v := fun v hv r => by
    obtain ⟨N, hN⟩ := ZMod.natCast_zmod_surjective (r * v⁻¹)
    exact ⟨N, by simp [hN, hv]⟩
  by_cases hs : ∀ v ∈ Hsub A i, v j ∈ (⊥ : AddSubgroup (ZMod (p j)))
  · obtain ⟨ψ, hψ, h1, h2⟩ := h.exists_glue hp hji he Fact.out dvd_rfl hX hX' hC hs (κ := id)
      (fun a b hab => sub_eq_zero.1 hab) fun v hv r => hz v hv r
    exact ⟨ψ, hψ, X 0, fun x => (h1 x).trans (hXj _ _ (by simp)),
      fun y => (h2 y).trans (hXj _ _ (by simp))⟩
  · -- the coordinate `j` joins the components: `X` is constant already
    push Not at hs
    obtain ⟨v, hv, hv0⟩ := hs
    have hconst : ∀ x, X x = X 0 := fun x => by
      have h1 := h.const_of_mem_Hsub hp hX hXj
        (single_mem_of_mem hp _ hv (isUnit_iff_ne_zero.2 hv0) (x j)) 0
      rw [h1]; exact hXj _ _ (by simp)
    refine ⟨1, one_mem _, X 0, fun x => ?_, fun y => ?_⟩
    · rw [show mu ((1 : Equiv.Perm (Pt p) × Equiv.Perm (Pt p)).1) i x = 1 from uniform_id.2 i x,
        one_mul, hX, hconst]
    · rw [show mu ((1 : Equiv.Perm (Pt p) × Equiv.Perm (Pt p)).2) i y = 1 from uniform_id.2 i y,
        one_mul, hX', hconst]

end OrbitCover.Squarefree
