module

public import MusicConjectures.Paths.BackbiteStuck
public import MusicConjectures.Paths.Data.BackbiteStuck11Data

/-!
# Stuck Hamiltonian paths on `G_m` for every `m ≥ 20`

For every `m ≥ 20`, define `Gm m` as the cubic Cayley graph of `S₃ × ℤ/m` for the generators
`(a, 0)`, `(b, 1)` and `(b⁻¹, -1)` (`a` a swap, `b` a 3-cycle), the family `G_m` of P. Wu and
Q. Peng, "Two-ended Pósa rotations can get stuck in cubic Cayley graphs", Zenodo
doi:10.5281/zenodo.24621623 (2026), Theorem 1, p. 1 (generalizing `BackbiteStuck.G20 = Gm 20`).

**Main theorem** (`not_backbiteLinked_Gm`): for every `m ≥ 20`, backbites do **not** link all
Hamiltonian paths of `Gm m`. As `Gm m` is finite, connected (`connected_Gm`), and
vertex-transitive (`vertexTransitive_Gm`, by PaperLib's left translations of `mulCayley`), this
upgrades the single `G_20` counterexample of `BackbiteStuck` to an infinite family covering every
`m ≥ 20` (including Wu and Peng's entire bipartite Hamiltonian subfamily `m = 20 + 6t`).

Proof: **zero new certificate search beyond 11 layers**.
1. We check by the kernel (`decide +kernel`) two small lists of closed bottom halves rooted at
   `(1, 0)`: `halves10` (the existing 26 halves `BackbiteStuckData.halvesY` of height 10) and
   `halves11` (`BackbiteStuck11Data.halves11`, 26 halves of height 11). Both satisfy:
   - every half covers layers `0..L-1`, starts in layers `1..L-3` (so all 3 neighbors lie in
     layers `0..L-2`), ends at `(1, 0)`, and is closed under backbites at its free end;
   - every vertex of the top layer `L - 1` appears strictly inside a consecutive swap pair
     `((g, L - 1), (g * gA, L - 1))`.
2. **3-layer straight-tube extension** (`tube`, `splice`): because `gB ^ 3 = 1` in `S₃`, each
   forced swap pair `((g, L - 1), (g * gA, L - 1))` can be replaced by a U-turn path ascending
   `3 * t` layers via `gB`, crossing the swap edge at layer `L - 1 + 3 * t`, and descending
   `3 * t` layers via `gB⁻¹`. The three tubes cover the exact three left cosets `{h, h * gA}` at
   every inserted layer, satisfy `(tube L t g).reverse = tube L t (g * gA)`, and are never split
   by a backbite at the free end (which stays in layers `1..L-3`). Thus `splice` sends a closed
   band of height `L` to a closed half of height `L + 3 * t` for every `t : ℕ`.
3. **Mirror gluing** (`mirror`): the automorphism `(g, h) ↦ (gB⁻¹ * gA * g * gA, -1 - h)` sends
   `(1, 0)` to its neighbor `(gB⁻¹, -1)` and flips layers `0..Lx-1` to `m-Lx..m-1`. Pairing
   - `(10, halves10)` with `(10, halves10)` gives `m = 20 + 3 * t`,
   - `(10, halves10)` with `(11, halves11)` gives `m = 21 + 3 * t`,
   - `(11, halves11)` with `(11, halves11)` gives `m = 22 + 3 * t`,
   covering every `m ≥ 20`. Each resulting path is separated from its left translate by `(gA, 0)`
   because the unique edge of any invariant path between layers `m - 1` and `0` is
   `((gB⁻¹, m - 1), (1, 0))`, which `(gA, 0)` moves to `((gA * gB⁻¹, m - 1), (gA, 0))`.

Ours (no source but Wu and Peng above): the 11-layer halves, the 3-layer straight-tube extension,
and the Lean proof.
-/

@[expose] public section

namespace BackbiteStuckFamily

open Backbite BackbiteCheck BackbiteStuck List

/-! ### The graph family `Gm m` -/

/-- `(g, h)` joined to `(g a, h)` and `(g b, h + 1)` in `S₃ × ℤ/m`. -/
def relGm (m : ℕ) (x y : S3 × ZMod m) : Prop :=
  (y.1 = x.1 * gA ∧ y.2 = x.2) ∨ (y.1 = x.1 * gB ∧ y.2 = x.2 + 1)

instance (m : ℕ) : DecidableRel (relGm m) := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- **The graph `G_m` of Wu and Peng**: `Cay(S₃ × ℤ/m, {(a, 0), (b, 1), (b⁻¹, -1)})`. -/
def Gm (m : ℕ) : SimpleGraph (S3 × ZMod m) :=
  SimpleGraph.fromRel (relGm m)

instance (m : ℕ) : DecidableRel (Gm m).Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The three generators in `S₃ × Multiplicative (ℤ/m)`. -/
def gensm (m : ℕ) : Set (S3 × Multiplicative (ZMod m)) :=
  {(gA, 1), (gB, .ofAdd 1), (gB⁻¹, .ofAdd (-1))}

/-- `Gm m` is Mathlib's Cayley graph `SimpleGraph.mulCayley (gensm m)`. -/
def GmIso (m : ℕ) : Gm m ≃g SimpleGraph.mulCayley (gensm m) where
  toEquiv := (Equiv.refl S3).prodCongr Multiplicative.ofAdd
  map_rel_iff' := by
    rintro ⟨g, h⟩ ⟨g', h'⟩
    simp only [Gm, SimpleGraph.fromRel_adj, relGm, SimpleGraph.mulCayley_adj', gensm,
      Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
      Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Prod.mk_mul_mk, Prod.mk.injEq, ne_eq,
      mul_one, ← ofAdd_add, Multiplicative.ofAdd.apply_eq_iff_eq]
    simp only [mul_inv_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq, ← sub_eq_add_neg,
      sub_eq_iff_eq_add, eq_sub_iff_add_eq, @eq_comm _ g' (g * gA), @eq_comm _ g' (g * gB),
      @eq_comm _ h' h, @eq_comm _ h' (h + 1)]
    tauto

/-- Every `Gm m` is vertex-transitive (PaperLib's left translations). -/
theorem vertexTransitive_Gm (m : ℕ) (x y : S3 × ZMod m) : ∃ φ : Gm m ≃g Gm m, φ x = y :=
  SimpleGraph.Iso.vertexTransitive_of_mulCayley (GmIso m) x y

/-- Left translation by `(s, t)` on `Gm m`. -/
def translm (m : ℕ) (s : S3) (t : ZMod m) : Gm m ≃g Gm m where
  toEquiv := (Equiv.mulLeft s).prodCongr (Equiv.addRight t)
  map_rel_iff' := by
    rintro ⟨g, h⟩ ⟨g', h'⟩
    simp only [Gm, SimpleGraph.fromRel_adj, relGm, Equiv.prodCongr_apply, Prod.map,
      Equiv.coe_mulLeft, Equiv.coe_addRight, ne_eq, Prod.mk.injEq, mul_assoc, mul_right_inj,
      add_left_inj, add_right_comm _ t 1]

/-! ### Elementary identities in `S₃` -/

theorem gA_mul_gA : gA * gA = 1 := by decide
theorem gB_pow_three : gB ^ 3 = 1 := by decide
theorem gA_ne_one : gA ≠ 1 := by decide
theorem gB_ne_one : gB ≠ 1 := by decide
theorem gA_mul_gB : gA * gB = gB⁻¹ * gA := by decide
theorem gB_pow_three_mul (t : ℕ) : gB ^ (3 * t) = 1 := by
  rw [pow_mul, gB_pow_three, one_pow]

theorem gA_mul_gB_pow (s : ℕ) : gA * gB ^ s = gB⁻¹ ^ s * gA := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', ← mul_assoc, gA_mul_gB, mul_assoc, ih, ← mul_assoc, ← pow_succ']

/-- The permutation component of the mirror symmetry. -/
def mirS3 (g : S3) : S3 := gB⁻¹ * gA * g * gA

/-- Its inverse. -/
def mirS3Inv (g : S3) : S3 := gA * gB * g * gA

theorem mirS3Inv_mirS3 : ∀ g : S3, mirS3Inv (mirS3 g) = g := by decide
theorem mirS3_mirS3Inv : ∀ g : S3, mirS3 (mirS3Inv g) = g := by decide
theorem mirS3_adjA : ∀ x y : S3, (mirS3 y = mirS3 x * gA ↔ y = x * gA) := by decide
theorem mirS3_adjB : ∀ x y : S3, (mirS3 x = mirS3 y * gB ↔ y = x * gB) := by decide
theorem mirS3_one : mirS3 1 = gB⁻¹ := by decide

/-- Underlying bijection of `mirror`. -/
def mirrorEquiv (m : ℕ) : (S3 × ZMod m) ≃ (S3 × ZMod m) where
  toFun p := (mirS3 p.1, -1 - p.2)
  invFun p := (mirS3Inv p.1, -1 - p.2)
  left_inv p := Prod.ext (mirS3Inv_mirS3 p.1) (by ring)
  right_inv p := Prod.ext (mirS3_mirS3Inv p.1) (by ring)

theorem mirror_rel_iff (m : ℕ) (a b : S3 × ZMod m) :
    (Gm m).Adj (mirrorEquiv m a) (mirrorEquiv m b) ↔ (Gm m).Adj a b := by
  rcases a with ⟨g, h⟩
  rcases b with ⟨g', h'⟩
  have hneq : (mirS3 g, (-1 : ZMod m) - h) ≠ (mirS3 g', -1 - h') ↔ (g, h) ≠ (g', h') := by
    constructor
    · intro hn heq; cases heq; exact hn rfl
    · intro hn heq; apply hn
      have hp := Prod.mk.inj heq
      refine Prod.ext ?_ ?_
      · have := congrArg mirS3Inv hp.1
        rwa [mirS3Inv_mirS3, mirS3Inv_mirS3] at this
      · have := congrArg (fun z : ZMod m => -1 - z) hp.2
        simpa [sub_sub_cancel] using this
  have hsub : ∀ x y : ZMod m, (-1 - x = -1 - y) ↔ x = y := fun x y => by
    constructor
    · intro e
      have := congrArg (fun z : ZMod m => -1 - z) e
      simpa [sub_sub_cancel] using this
    · intro e; rw [e]
  have hstep : ∀ x y : ZMod m, (-1 - x = -1 - y + 1) ↔ y = x + 1 := fun x y => by
    constructor
    · intro e
      have := congrArg (fun z : ZMod m => z + x + y + 1) e
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    · intro e; rw [e]; simp [sub_eq_add_neg]
  show ((mirS3 g, -1 - h) ≠ (mirS3 g', -1 - h') ∧
      (relGm m (mirS3 g, -1 - h) (mirS3 g', -1 - h') ∨
       relGm m (mirS3 g', -1 - h') (mirS3 g, -1 - h))) ↔
    ((g, h) ≠ (g', h') ∧ (relGm m (g, h) (g', h') ∨ relGm m (g', h') (g, h)))
  unfold relGm
  dsimp only
  rw [hneq, mirS3_adjA g g', mirS3_adjA g' g, mirS3_adjB g g', mirS3_adjB g' g,
    hsub h' h, hsub h h', hstep h h', hstep h' h]
  tauto

/-- The mirror automorphism `(g, h) ↦ (gB⁻¹ * gA * g * gA, -1 - h)` of `Gm m`.
It maps `(1, 0)` to its neighbor `(gB⁻¹, -1)` and flips layer `h` to `-1 - h`. -/
def mirror (m : ℕ) : Gm m ≃g Gm m where
  toEquiv := mirrorEquiv m
  map_rel_iff' := mirror_rel_iff m _ _

theorem mirror_root (m : ℕ) : mirror m (1, 0) = (gB⁻¹, -1) := by
  change (mirS3 1, -1 - 0) = (gB⁻¹, -1)
  rw [mirS3_one, sub_zero]

theorem mirror_root_adj (m : ℕ) : (Gm m).Adj (mirror m (1, 0)) (1, 0) := by
  rw [mirror_root, Gm, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inr ⟨by simp, by ring⟩)⟩
  intro heq
  exact gB_ne_one (inv_eq_one.mp (congrArg Prod.fst heq))

/-! ### The infinite strip `Ginf` on `S₃ × ℕ` -/

/-- Adjacency in the infinite strip `S₃ × ℕ` (no wrap-around). -/
def relInf (x y : S3 × ℕ) : Prop :=
  (y.1 = x.1 * gA ∧ y.2 = x.2) ∨ (y.1 = x.1 * gB ∧ y.2 = x.2 + 1)

def Ginf : SimpleGraph (S3 × ℕ) :=
  SimpleGraph.fromRel relInf

theorem Ginf_adj_iff (x y : S3 × ℕ) :
    Ginf.Adj x y ↔
      (y.1 = x.1 * gA ∧ y.2 = x.2) ∨
      (y.1 = x.1 * gB ∧ y.2 = x.2 + 1) ∨
      (y.1 = x.1 * gB⁻¹ ∧ x.2 = y.2 + 1) := by
  simp only [Ginf, SimpleGraph.fromRel_adj, relInf]
  constructor
  · rintro ⟨-, (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inl ⟨by rw [h1, mul_assoc, gA_mul_gA, mul_one], h2.symm⟩
    · exact Or.inr (Or.inr ⟨by rw [h1, mul_assoc, mul_inv_cancel, mul_one], h2⟩)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨fun e => gA_ne_one (mul_left_cancel (by rw [← h1, congrArg Prod.fst e, mul_one])),
        Or.inl (Or.inl ⟨h1, h2⟩)⟩
    · exact ⟨fun e => by have := congrArg Prod.snd e; omega, Or.inl (Or.inr ⟨h1, h2⟩)⟩
    · exact ⟨fun e => by have := congrArg Prod.snd e; omega,
        Or.inr (Or.inr ⟨by rw [h1, mul_assoc, inv_mul_cancel, mul_one], h2⟩)⟩

/-- Casting `(g, h) ↦ (g, (h : ZMod m))` preserves adjacency from `Ginf` to `Gm m`. -/
theorem cast_adj {m : ℕ} {x y : S3 × ℕ} (h : Ginf.Adj x y) :
    (Gm m).Adj (x.1, (x.2 : ZMod m)) (y.1, (y.2 : ZMod m)) := by
  rw [Ginf_adj_iff] at h
  rw [Gm, SimpleGraph.fromRel_adj]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun e => gA_ne_one (mul_left_cancel (by rw [← h1, congrArg Prod.fst e, mul_one])),
      Or.inl (Or.inl ⟨h1, by rw [h2]⟩)⟩
  · exact ⟨fun e => gB_ne_one (mul_left_cancel (by rw [← h1, congrArg Prod.fst e, mul_one])),
      Or.inl (Or.inr ⟨h1, by rw [h2]; push_cast; rfl⟩)⟩
  · exact ⟨fun e => gB_ne_one (inv_eq_one.mp (mul_left_cancel
      (by rw [← h1, congrArg Prod.fst e, mul_one]))),
      Or.inr (Or.inr ⟨by rw [h1, mul_assoc, inv_mul_cancel, mul_one],
        by rw [h2]; push_cast; rfl⟩)⟩

/-- When `1 ≤ x.2`, `x.2 + 1 < m`, and `y.2 < m`, adjacency in `Gm m` lifts back to `Ginf`. -/
theorem cast_adj_iff {m : ℕ} {x y : S3 × ℕ} (hx1 : 1 ≤ x.2) (hx2 : x.2 + 1 < m) (hy : y.2 < m) :
    (Gm m).Adj (x.1, (x.2 : ZMod m)) (y.1, (y.2 : ZMod m)) ↔ Ginf.Adj x y := by
  constructor
  · intro h
    rw [Gm, SimpleGraph.fromRel_adj, relGm] at h
    rw [Ginf_adj_iff]
    rcases h.2 with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine Or.inl ⟨h1, ?_⟩
      have := congrArg ZMod.val h2
      rwa [ZMod.val_natCast_of_lt hy, ZMod.val_natCast_of_lt (by omega)] at this
    · refine Or.inr (Or.inl ⟨h1, ?_⟩)
      have h2' : (y.2 : ZMod m) = ((x.2 + 1 : ℕ) : ZMod m) := by simpa [Nat.cast_add] using h2
      have := congrArg ZMod.val h2'
      rwa [ZMod.val_natCast_of_lt hy, ZMod.val_natCast_of_lt hx2] at this
    · refine Or.inl ⟨by rw [h1, mul_assoc, gA_mul_gA, mul_one], ?_⟩
      have := congrArg ZMod.val h2
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hy] at this
      exact this.symm
    · refine Or.inr (Or.inr ⟨by rw [h1, mul_assoc, mul_inv_cancel, mul_one], ?_⟩)
      have h2' : (x.2 : ZMod m) = ((y.2 + 1 : ℕ) : ZMod m) := by simpa [Nat.cast_add] using h2
      have := congrArg ZMod.val h2'
      rw [ZMod.val_natCast_of_lt (by omega)] at this
      by_cases hy1 : y.2 + 1 < m
      · rw [ZMod.val_natCast_of_lt hy1] at this; exact this
      · have hye : y.2 + 1 = m := by omega
        rw [hye, ZMod.natCast_self, ZMod.val_zero] at this; omega
  · exact cast_adj

/-- Casting a layer `h < m` into `ZMod m` is injective. -/
theorem cast_inj {m : ℕ} {x y : S3 × ℕ} (hx : x.2 < m) (hy : y.2 < m)
    (heq : (x.1, (x.2 : ZMod m)) = (y.1, (y.2 : ZMod m))) : x = y := by
  have h1 : x.1 = y.1 := (Prod.mk.inj heq).1
  have h2 : (x.2 : ZMod m) = (y.2 : ZMod m) := (Prod.mk.inj heq).2
  have hv := congrArg ZMod.val h2
  rw [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at hv
  exact Prod.ext h1 hv

/-! ### The 3-layer straight-tube extension -/

/-- Ascend `k` steps from `(g, h)` along `(x, y) ↦ (x * gB, y + 1)`. -/
def upChain (g : S3) (h : ℕ) : ℕ → List (S3 × ℕ)
  | 0 => [(g, h)]
  | k + 1 => (g, h) :: upChain (g * gB) (h + 1) k

/-- Descend `k` steps ending at `(g, h)` (reverse of `upChain`). -/
def downChain (g : S3) (h : ℕ) : ℕ → List (S3 × ℕ)
  | 0 => [(g, h)]
  | k + 1 => downChain (g * gB) (h + 1) k ++ [(g, h)]

theorem upChain_ne_nil (g : S3) (h k : ℕ) : upChain g h k ≠ [] := by
  cases k <;> simp [upChain]

theorem upChain_reverse (g : S3) (h : ℕ) : ∀ k, (upChain g h k).reverse = downChain g h k
  | 0 => rfl
  | k + 1 => by simp [upChain, downChain, upChain_reverse (g * gB) (h + 1) k]

theorem downChain_reverse (g : S3) (h : ℕ) : ∀ k, (downChain g h k).reverse = upChain g h k
  | 0 => rfl
  | k + 1 => by simp [upChain, downChain, downChain_reverse (g * gB) (h + 1) k]

theorem downChain_ne_nil (g : S3) (h k : ℕ) : downChain g h k ≠ [] := by
  rw [← upChain_reverse]; exact reverse_ne_nil_iff.mpr (upChain_ne_nil g h k)

theorem upChain_head (g : S3) (h k : ℕ) : (upChain g h k).head? = some (g, h) := by
  cases k <;> rfl

theorem upChain_getLast (g : S3) (h : ℕ) :
    ∀ k, (upChain g h k).getLast? = some (g * gB ^ k, h + k)
  | 0 => by simp [upChain]
  | k + 1 => by
    rw [upChain, getLast?_cons_of_ne_nil (upChain_ne_nil _ _ _),
      upChain_getLast (g * gB) (h + 1) k]
    congr 1; exact Prod.ext (by rw [mul_assoc, ← pow_succ']) (by omega)

theorem downChain_head (g : S3) (h k : ℕ) :
    (downChain g h k).head? = some (g * gB ^ k, h + k) := by
  rw [← upChain_reverse, head?_reverse, upChain_getLast]

theorem downChain_getLast (g : S3) (h k : ℕ) :
    (downChain g h k).getLast? = some (g, h) := by
  rw [← upChain_reverse, getLast?_reverse, upChain_head]

theorem mem_upChain (g : S3) (h : ℕ) :
    ∀ k p, p ∈ upChain g h k ↔ ∃ s ≤ k, p = (g * gB ^ s, h + s)
  | 0, p => by simp [upChain]
  | k + 1, p => by
    simp only [upChain, mem_cons, mem_upChain (g * gB) (h + 1) k]
    constructor
    · rintro (rfl | ⟨s, hs, rfl⟩)
      · exact ⟨0, Nat.zero_le _, by simp⟩
      · exact ⟨s + 1, by omega, Prod.ext (by rw [mul_assoc, ← pow_succ']) (by omega)⟩
    · rintro ⟨s, hs, rfl⟩
      cases s with
      | zero => exact Or.inl (by simp)
      | succ s =>
        exact Or.inr ⟨s, by omega, Prod.ext (by rw [mul_assoc, ← pow_succ']) (by omega)⟩

theorem mem_downChain (g : S3) (h k : ℕ) (p : S3 × ℕ) :
    p ∈ downChain g h k ↔ ∃ s ≤ k, p = (g * gB ^ s, h + s) := by
  rw [← upChain_reverse, mem_reverse, mem_upChain]

theorem nodup_upChain (g : S3) (h : ℕ) : ∀ k, (upChain g h k).Nodup
  | 0 => nodup_singleton _
  | k + 1 => by
    rw [upChain, nodup_cons]
    refine ⟨?_, nodup_upChain (g * gB) (h + 1) k⟩
    rw [mem_upChain]
    rintro ⟨s, -, heq⟩
    have := congrArg Prod.snd heq; omega

theorem nodup_downChain (g : S3) (h k : ℕ) : (downChain g h k).Nodup := by
  rw [← upChain_reverse, nodup_reverse]; exact nodup_upChain g h k

theorem isChain_upChain (g : S3) (h : ℕ) : ∀ k, (upChain g h k).IsChain Ginf.Adj
  | 0 => isChain_singleton _
  | k + 1 => by
    rw [upChain]
    cases k with
    | zero =>
      simp only [upChain, isChain_cons_cons, isChain_singleton, and_true, Ginf_adj_iff]
      simp
    | succ k =>
      have ih := isChain_upChain (g * gB) (h + 1) (k + 1)
      rw [upChain] at ih ⊢
      exact isChain_cons_cons.mpr ⟨(Ginf_adj_iff _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ih⟩

theorem isChain_downChain (g : S3) (h k : ℕ) : (downChain g h k).IsChain Ginf.Adj := by
  rw [← upChain_reverse, isChain_reverse]
  exact (isChain_upChain g h k).imp fun _ _ hab => hab.symm

/-- The 3-layer straight U-turn tube starting at `(g, L - 1)`, ascending `3 * t` layers,
crossing the swap edge at layer `L - 1 + 3 * t`, and descending back to `(g * gA, L - 1)`. -/
def tube (L t : ℕ) (g : S3) : List (S3 × ℕ) :=
  upChain g (L - 1) (3 * t) ++ downChain (g * gA) (L - 1) (3 * t)

theorem tube_ne_nil (L t : ℕ) (g : S3) : tube L t g ≠ [] :=
  append_ne_nil_of_left_ne_nil (upChain_ne_nil _ _ _) _

theorem tube_reverse (L t : ℕ) (g : S3) : (tube L t g).reverse = tube L t (g * gA) := by
  simp only [tube, reverse_append, upChain_reverse, downChain_reverse, mul_assoc, gA_mul_gA,
    mul_one]

theorem tube_head (L t : ℕ) (g : S3) : (tube L t g).head? = some (g, L - 1) := by
  unfold tube
  rw [head?_append_of_ne_nil _ (upChain_ne_nil _ _ _), upChain_head]

theorem tube_getLast (L t : ℕ) (g : S3) : (tube L t g).getLast? = some (g * gA, L - 1) := by
  unfold tube
  rw [getLast?_append_of_ne_nil _ (downChain_ne_nil _ _ _), downChain_getLast]

theorem mem_tube (L t : ℕ) (g : S3) (p : S3 × ℕ) :
    p ∈ tube L t g ↔
      ∃ s ≤ 3 * t, p = (g * gB ^ s, L - 1 + s) ∨ p = (g * gA * gB ^ s, L - 1 + s) := by
  simp only [tube, mem_append, mem_upChain, mem_downChain]
  constructor
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact ⟨s, hs, Or.inl rfl⟩
    · exact ⟨s, hs, Or.inr rfl⟩
  · rintro ⟨s, hs, rfl | rfl⟩
    · exact Or.inl ⟨s, hs, rfl⟩
    · exact Or.inr ⟨s, hs, rfl⟩

/-- `g * gB^s` and `g * gA * gB^s` never collide (distinct parity in `S₃`). -/
theorem perm_parity_ne (g : S3) (s : ℕ) : g * gB ^ s ≠ g * gA * gB ^ s := by
  intro heq
  have h1 : g * gB ^ s = g * (gB⁻¹ ^ s * gA) := by
    calc g * gB ^ s = g * gA * gB ^ s := heq
      _ = g * (gA * gB ^ s) := mul_assoc _ _ _
      _ = g * (gB⁻¹ ^ s * gA) := by rw [gA_mul_gB_pow]
  have h2 := mul_left_cancel h1
  have hsign := congrArg Equiv.Perm.sign h2
  have hb : Equiv.Perm.sign gB = 1 := by decide
  have ha : Equiv.Perm.sign gA = -1 := by decide
  simp [hb, ha] at hsign

theorem nodup_tube (L t : ℕ) (g : S3) : (tube L t g).Nodup := by
  rw [tube, nodup_append]
  refine ⟨nodup_upChain _ _ _, nodup_downChain _ _ _, fun a ha b hb hab => ?_⟩
  rw [mem_upChain] at ha
  rw [mem_downChain] at hb
  obtain ⟨s₁, -, rfl⟩ := ha
  obtain ⟨s₂, -, rfl⟩ := hb
  have hs : s₁ = s₂ := by have := congrArg Prod.snd hab; omega
  subst hs
  exact perm_parity_ne g s₁ (congrArg Prod.fst hab)

theorem isChain_tube (L t : ℕ) (g : S3) : (tube L t g).IsChain Ginf.Adj := by
  rw [tube]
  refine (isChain_upChain _ _ _).append (isChain_downChain _ _ _) fun u hu w hw => ?_
  rw [upChain_getLast, Option.mem_some_iff] at hu
  rw [downChain_head, Option.mem_some_iff] at hw
  subst hu; subst hw
  rw [Ginf_adj_iff]
  left
  refine ⟨?_, rfl⟩
  rw [gB_pow_three_mul, mul_one, mul_one]

/-- Every vertex of layer `L - 1` appears strictly in a consecutive swap pair `(a, a * gA)`. -/
def pairsOK (L : ℕ) : List (S3 × ℕ) → Prop
  | [] => True
  | [a] => a.2 ≠ L - 1
  | a :: b :: rest =>
    if a.2 = L - 1 then b.2 = L - 1 ∧ b.1 = a.1 * gA ∧ pairsOK L rest
    else pairsOK L (b :: rest)

/-- Replace every consecutive swap pair `((g, L - 1), (g * gA, L - 1))` by `tube L t g`. -/
def splice (L t : ℕ) : List (S3 × ℕ) → List (S3 × ℕ)
  | [] => []
  | [a] => [a]
  | a :: b :: rest =>
    if a.2 = L - 1 ∧ b.2 = L - 1 then
      tube L t a.1 ++ splice L t rest
    else
      a :: splice L t (b :: rest)

theorem splice_cons_of_ne (L t : ℕ) {a : S3 × ℕ} (ha : a.2 ≠ L - 1) (rest : List (S3 × ℕ)) :
    splice L t (a :: rest) = a :: splice L t rest := by
  cases rest with
  | nil => rfl
  | cons b r => simp [splice, ha]

theorem splice_ne_nil (L t : ℕ) {p : List (S3 × ℕ)} (hp : p ≠ []) : splice L t p ≠ [] := by
  match p with
  | [] => exact absurd rfl hp
  | [a] => simp [splice]
  | a :: b :: rest =>
    by_cases h : a.2 = L - 1 ∧ b.2 = L - 1
    · simp only [splice, h, and_self, ↓reduceIte]
      exact append_ne_nil_of_left_ne_nil (tube_ne_nil L t a.1) _
    · simp only [splice, h, ↓reduceIte]; simp

theorem splice_append (L t : ℕ) : ∀ {u v : List (S3 × ℕ)}, pairsOK L u →
    v.head?.map Prod.snd ≠ some (L - 1) →
    splice L t (u ++ v) = splice L t u ++ splice L t v
  | [], _, _, _ => by simp [splice]
  | [a], v, hu, _ => by
    simp only [pairsOK] at hu
    simp only [singleton_append, splice_cons_of_ne L t hu, splice]
  | a :: b :: rest, v, hu, hv => by
    by_cases ha : a.2 = L - 1
    · simp only [pairsOK, ha, ↓reduceIte] at hu
      obtain ⟨hb, -, hrest⟩ := hu
      have ih := splice_append L t hrest hv
      simp only [cons_append, splice, ha, hb, and_self, ↓reduceIte, ih, append_assoc]
    · simp only [pairsOK, ha, ↓reduceIte] at hu
      have ih := splice_append L t hu hv
      simp only [cons_append, splice_cons_of_ne L t ha]
      exact congrArg (a :: ·) ih

theorem pairsOK_append_left {L : ℕ} : ∀ {u v : List (S3 × ℕ)}, pairsOK L (u ++ v) →
    v.head?.map Prod.snd ≠ some (L - 1) → pairsOK L u
  | [], _, _, _ => trivial
  | [a], v, h, hv => by
    cases v with
    | nil => simpa using h
    | cons c r =>
      simp only [head?_cons, Option.map_some, ne_eq, Option.some.injEq] at hv
      simp only [singleton_append, pairsOK] at h ⊢
      intro ha; simp only [ha, ↓reduceIte] at h; exact hv h.1
  | a :: b :: rest, v, h, hv => by
    by_cases ha : a.2 = L - 1
    · simp only [cons_append, pairsOK, ha, ↓reduceIte] at h ⊢
      exact ⟨h.1, h.2.1, pairsOK_append_left h.2.2 hv⟩
    · simp only [cons_append, pairsOK, ha, ↓reduceIte] at h ⊢
      exact pairsOK_append_left h hv

theorem pairsOK_append_pair {L : ℕ} {b a : S3 × ℕ} (hb : b.2 = L - 1) (ha : a.2 = L - 1)
    (hba : a.1 = b.1 * gA) : ∀ {w : List (S3 × ℕ)}, pairsOK L w → pairsOK L (w ++ [b, a])
  | [], _ => by simp [pairsOK, hb, ha, hba]
  | [x], hw => by
    simp only [pairsOK] at hw
    simp only [singleton_append, pairsOK, hw, ↓reduceIte, hb, ha, hba, and_self]
  | x :: y :: ys, hw => by
    by_cases hx : x.2 = L - 1
    · simp only [pairsOK, hx, ↓reduceIte] at hw
      simp only [cons_append, pairsOK, hx, ↓reduceIte]
      exact ⟨hw.1, hw.2.1, pairsOK_append_pair hb ha hba hw.2.2⟩
    · simp only [pairsOK, hx, ↓reduceIte] at hw
      simp only [cons_append, pairsOK, hx, ↓reduceIte]
      exact pairsOK_append_pair hb ha hba hw

theorem pairsOK_append_single {L : ℕ} {a : S3 × ℕ} (ha : a.2 ≠ L - 1) :
    ∀ {w : List (S3 × ℕ)}, pairsOK L w → pairsOK L (w ++ [a])
  | [], _ => ha
  | [x], hw => by
    simp only [pairsOK] at hw
    simp only [singleton_append, pairsOK, hw, ↓reduceIte]; exact ha
  | x :: y :: ys, hw => by
    by_cases hx : x.2 = L - 1
    · simp only [pairsOK, hx, ↓reduceIte] at hw
      simp only [cons_append, pairsOK, hx, ↓reduceIte]
      exact ⟨hw.1, hw.2.1, pairsOK_append_single ha hw.2.2⟩
    · simp only [pairsOK, hx, ↓reduceIte] at hw
      simp only [cons_append, pairsOK, hx, ↓reduceIte]
      exact pairsOK_append_single ha hw

theorem pairsOK_reverse {L : ℕ} : ∀ {p : List (S3 × ℕ)}, pairsOK L p → pairsOK L p.reverse
  | [], _ => trivial
  | [a], h => h
  | a :: b :: rest, h => by
    by_cases ha : a.2 = L - 1
    · simp only [pairsOK, ha, ↓reduceIte] at h
      obtain ⟨hb, hba, hrest⟩ := h
      have hrev : (a :: b :: rest).reverse = rest.reverse ++ [b, a] := by simp
      rw [hrev]
      exact pairsOK_append_pair hb ha (by rw [hba, mul_assoc, gA_mul_gA, mul_one])
        (pairsOK_reverse hrest)
    · simp only [pairsOK, ha, ↓reduceIte] at h
      have hrev : (a :: b :: rest).reverse = (b :: rest).reverse ++ [a] := by simp
      rw [hrev]
      exact pairsOK_append_single ha (pairsOK_reverse h)

theorem splice_append_pair (L t : ℕ) {b a : S3 × ℕ} (hb : b.2 = L - 1) (ha : a.2 = L - 1) :
    ∀ {w : List (S3 × ℕ)}, pairsOK L w →
      splice L t (w ++ [b, a]) = splice L t w ++ tube L t b.1
  | [], _ => by simp [splice, hb, ha]
  | [x], hw => by
    simp only [pairsOK] at hw
    simp [splice, hw, hb, ha]
  | x :: y :: ys, hw => by
    by_cases hx : x.2 = L - 1
    · simp only [pairsOK, hx, ↓reduceIte] at hw
      simp only [cons_append, splice, hx, hw.1, and_self, ↓reduceIte,
        splice_append_pair L t hb ha hw.2.2, append_assoc]
    · simp only [pairsOK, hx, ↓reduceIte] at hw
      simp only [cons_append, splice_cons_of_ne L t hx]
      exact congrArg (x :: ·) (splice_append_pair L t hb ha hw)

theorem splice_append_single (L t : ℕ) {a : S3 × ℕ} :
    ∀ {w : List (S3 × ℕ)}, pairsOK L w →
      splice L t (w ++ [a]) = splice L t w ++ [a]
  | [], _ => by simp [splice]
  | [x], hw => by
    simp only [pairsOK] at hw
    simp [splice, hw]
  | x :: y :: ys, hw => by
    by_cases hx : x.2 = L - 1
    · simp only [pairsOK, hx, ↓reduceIte] at hw
      simp only [cons_append, splice, hx, hw.1, and_self, ↓reduceIte,
        splice_append_single L t hw.2.2, append_assoc]
    · simp only [pairsOK, hx, ↓reduceIte] at hw
      simp only [cons_append, splice_cons_of_ne L t hx]
      exact congrArg (x :: ·) (splice_append_single L t hw)

theorem splice_reverse (L t : ℕ) : ∀ {p : List (S3 × ℕ)}, pairsOK L p →
    splice L t p.reverse = (splice L t p).reverse
  | [], _ => rfl
  | [a], _ => rfl
  | a :: b :: rest, h => by
    by_cases ha : a.2 = L - 1
    · simp only [pairsOK, ha, ↓reduceIte] at h
      obtain ⟨hb, hba, hrest⟩ := h
      have hrev : (a :: b :: rest).reverse = rest.reverse ++ [b, a] := by simp
      rw [hrev, splice_append_pair L t hb ha (pairsOK_reverse hrest), splice_reverse L t hrest]
      simp only [splice, ha, hb, and_self, ↓reduceIte, reverse_append, tube_reverse, hba]
    · simp only [pairsOK, ha, ↓reduceIte] at h
      have hrev : (a :: b :: rest).reverse = (b :: rest).reverse ++ [a] := by simp
      rw [hrev, splice_append_single L t (pairsOK_reverse h), splice_reverse L t h,
        splice_cons_of_ne L t ha, reverse_cons]

theorem splice_head (L t : ℕ) {p : List (S3 × ℕ)} (h : p.head?.map Prod.snd ≠ some (L - 1)) :
    (splice L t p).head? = p.head? := by
  cases p with
  | nil => rfl
  | cons a r =>
    simp only [head?_cons, Option.map_some, ne_eq, Option.some.injEq] at h
    rw [splice_cons_of_ne L t h]; rfl

theorem splice_getLast (L t : ℕ) : ∀ {p : List (S3 × ℕ)}, pairsOK L p →
    (splice L t p).getLast? = p.getLast?
  | [], _ => rfl
  | [a], _ => rfl
  | a :: b :: rest, h => by
    by_cases ha : a.2 = L - 1
    · simp only [pairsOK, ha, ↓reduceIte] at h
      obtain ⟨hb, hba, hrest⟩ := h
      simp only [splice, ha, hb, and_self, ↓reduceIte]
      cases rest with
      | nil =>
        have hba' : (a.1 * gA, L - 1) = b := Prod.ext hba.symm hb.symm
        simp [splice, tube_getLast, hba']
      | cons c r =>
        rw [getLast?_append_of_ne_nil _ (splice_ne_nil L t (by simp)),
          splice_getLast L t hrest, getLast?_cons_cons, getLast?_cons_cons]
    · simp only [pairsOK, ha, ↓reduceIte] at h
      rw [splice_cons_of_ne L t ha,
        getLast?_cons_of_ne_nil (splice_ne_nil L t (by simp)),
        splice_getLast L t h, getLast?_cons_cons]

theorem mem_splice_iff (L t : ℕ) : ∀ {p : List (S3 × ℕ)}, pairsOK L p →
    (∀ x ∈ p, x.2 < L) → ∀ q : S3 × ℕ,
    q ∈ splice L t p ↔
      (q.2 < L - 1 ∧ q ∈ p) ∨
      (L - 1 ≤ q.2 ∧ q.2 ≤ L - 1 + 3 * t ∧
        (q.1 * gB⁻¹ ^ (q.2 - (L - 1)), L - 1) ∈ p)
  | [], _, _, _ => by simp [splice]
  | [a], hp, hbd, q => by
    simp only [pairsOK] at hp
    have ha : a.2 < L := hbd a mem_cons_self
    simp only [splice, mem_singleton]
    constructor
    · rintro rfl; exact Or.inl ⟨by omega, rfl⟩
    · rintro (⟨-, rfl⟩ | ⟨-, -, hmem⟩)
      · rfl
      · have := congrArg Prod.snd hmem; omega
  | a :: b :: r, hp, hbd, q => by
    by_cases ha : a.2 = L - 1
    · simp only [pairsOK, ha, ↓reduceIte] at hp
      obtain ⟨hb, hba, hr⟩ := hp
      have hbr : ∀ x ∈ r, x.2 < L := fun x hx => hbd x (by simp [hx])
      simp only [splice, ha, hb, and_self, ↓reduceIte, mem_append,
        mem_splice_iff L t hr hbr q, mem_tube]
      constructor
      · rintro (⟨s, hs, rfl | rfl⟩ | ⟨hqlt, hqr⟩ | ⟨hq1, hq2, hqr⟩)
        · refine Or.inr ⟨by omega, by omega, ?_⟩
          have hpow : gB ^ s * gB⁻¹ ^ s = 1 := by rw [inv_pow, mul_inv_cancel]
          simp only [add_tsub_cancel_left, mul_assoc, hpow, mul_one]
          simp [show (a.1, L - 1) = a from Prod.ext rfl ha.symm]
        · refine Or.inr ⟨by omega, by omega, ?_⟩
          have hpow : gB ^ s * gB⁻¹ ^ s = 1 := by rw [inv_pow, mul_inv_cancel]
          simp only [add_tsub_cancel_left, mul_assoc, hpow, mul_one]
          exact mem_cons_of_mem a (mem_cons.mpr (Or.inl (Prod.ext hba.symm hb.symm)))
        · exact Or.inl ⟨hqlt, by simp [hqr]⟩
        · exact Or.inr ⟨hq1, hq2, mem_cons_of_mem a (mem_cons_of_mem b hqr)⟩
      · rintro (⟨hqlt, hmem⟩ | ⟨hq1, hq2, hmem⟩)
        · simp only [mem_cons] at hmem
          rcases hmem with rfl | rfl | hqr
          · omega
          · omega
          · exact Or.inr (Or.inl ⟨hqlt, hqr⟩)
        · simp only [mem_cons] at hmem
          rcases hmem with h1 | h2 | hqr
          · left
            set s := q.2 - (L - 1)
            refine ⟨s, by omega, Or.inl ?_⟩
            refine Prod.ext ?_ (by omega)
            have := congrArg (· * gB ^ s) (congrArg Prod.fst h1)
            simpa [mul_assoc, ← mul_pow, inv_mul_cancel, one_pow, mul_one] using this
          · left
            set s := q.2 - (L - 1)
            refine ⟨s, by omega, Or.inr ?_⟩
            refine Prod.ext ?_ (by omega)
            have := congrArg (· * gB ^ s) (congrArg Prod.fst h2)
            rw [hba] at this
            simpa [mul_assoc, ← mul_pow, inv_mul_cancel, one_pow, mul_one] using this
          · exact Or.inr (Or.inr ⟨hq1, hq2, hqr⟩)
    · simp only [pairsOK, ha, ↓reduceIte] at hp
      have hbr : ∀ x ∈ b :: r, x.2 < L := fun x hx => hbd x (by simp [hx])
      rw [splice_cons_of_ne L t ha, mem_cons, mem_splice_iff L t hp hbr q]
      have halt : a.2 < L - 1 := by have := hbd a mem_cons_self; omega
      constructor
      · rintro (rfl | ⟨hqlt, hmem⟩ | ⟨hq1, hq2, hmem⟩)
        · exact Or.inl ⟨halt, mem_cons_self⟩
        · exact Or.inl ⟨hqlt, mem_cons_of_mem _ hmem⟩
        · exact Or.inr ⟨hq1, hq2, mem_cons_of_mem _ hmem⟩
      · rintro (⟨hqlt, hmem⟩ | ⟨hq1, hq2, hmem⟩)
        · cases hmem with
          | head => exact Or.inl rfl
          | tail _ hmem => exact Or.inr (Or.inl ⟨hqlt, hmem⟩)
        · cases hmem with
          | head => omega
          | tail _ hmem => exact Or.inr (Or.inr ⟨hq1, hq2, hmem⟩)

theorem nodup_splice (L t : ℕ) : ∀ {p : List (S3 × ℕ)}, pairsOK L p → p.Nodup →
    (∀ x ∈ p, x.2 < L) → (splice L t p).Nodup
  | [], _, _, _ => by simp [splice]
  | [_], _, _, _ => by simp [splice]
  | a :: b :: r, hp, hnd, hbd => by
    by_cases ha : a.2 = L - 1
    · simp only [pairsOK, ha, ↓reduceIte] at hp
      obtain ⟨hb, hba, hr⟩ := hp
      simp only [nodup_cons, mem_cons, not_or] at hnd
      have hbr : ∀ x ∈ r, x.2 < L := fun x hx => hbd x (by simp [hx])
      simp only [splice, ha, hb, and_self, ↓reduceIte, nodup_append]
      refine ⟨nodup_tube L t a.1, nodup_splice L t hr hnd.2.2 hbr, fun x hx y hy hxy => ?_⟩
      subst hxy
      rw [mem_tube] at hx
      rw [mem_splice_iff L t hr hbr] at hy
      rcases hx with ⟨s, hs, rfl | rfl⟩
      · rcases hy with ⟨hlt, -⟩ | ⟨-, -, hmem⟩
        · omega
        · have hpow : gB ^ s * gB⁻¹ ^ s = 1 := by rw [inv_pow, mul_inv_cancel]
          simp only [add_tsub_cancel_left, mul_assoc, hpow, mul_one] at hmem
          rw [show (a.1, L - 1) = a from Prod.ext rfl ha.symm] at hmem
          exact hnd.1.2 hmem
      · rcases hy with ⟨hlt, -⟩ | ⟨-, -, hmem⟩
        · omega
        · have hpow : gB ^ s * gB⁻¹ ^ s = 1 := by rw [inv_pow, mul_inv_cancel]
          simp only [add_tsub_cancel_left, mul_assoc, hpow, mul_one] at hmem
          rw [show (a.1 * gA, L - 1) = b from Prod.ext hba.symm hb.symm] at hmem
          exact hnd.2.1 hmem
    · simp only [pairsOK, ha, ↓reduceIte] at hp
      simp only [nodup_cons] at hnd
      have hbr : ∀ x ∈ b :: r, x.2 < L := fun x hx => hbd x (by simp [hx])
      rw [splice_cons_of_ne L t ha, nodup_cons]
      refine ⟨?_, nodup_splice L t hp (nodup_cons.mpr hnd.2) hbr⟩
      rw [mem_splice_iff L t hp hbr]
      rintro (⟨-, hmem⟩ | ⟨hq1, -, -⟩)
      · exact hnd.1 hmem
      · have := hbd a mem_cons_self; omega

theorem isChain_splice (L t : ℕ) : ∀ {p : List (S3 × ℕ)}, pairsOK L p →
    p.IsChain Ginf.Adj → (splice L t p).IsChain Ginf.Adj
  | [], _, _ => by simp [splice]
  | [_], _, _ => by simp [splice]
  | a :: b :: r, hp, hch => by
    by_cases ha : a.2 = L - 1
    · simp only [pairsOK, ha, ↓reduceIte] at hp
      obtain ⟨hb, hba, hr⟩ := hp
      simp only [isChain_cons_cons] at hch
      simp only [splice, ha, hb, and_self, ↓reduceIte]
      have hchr : r.IsChain Ginf.Adj := by cases r <;> simp_all [isChain_cons_cons]
      refine (isChain_tube L t a.1).append (isChain_splice L t hr hchr) fun u hu w hw => ?_
      rw [tube_getLast, Option.mem_some_iff] at hu
      subst hu
      cases r with
      | nil => simp [splice] at hw
      | cons c r' =>
        simp only [isChain_cons_cons] at hch
        rw [show (a.1 * gA, L - 1) = b from Prod.ext hba.symm hb.symm]
        by_cases hc : c.2 = L - 1
        · cases r' with
          | nil => simp only [pairsOK] at hr; exact absurd hc hr
          | cons d r'' =>
            have hcd : d.2 = L - 1 := by simp only [pairsOK, hc, ↓reduceIte] at hr; exact hr.1
            simp only [splice, hc, hcd, and_self, ↓reduceIte] at hw
            rw [head?_append_of_ne_nil _ (tube_ne_nil L t c.1),
              tube_head, Option.mem_some_iff] at hw
            subst hw
            rw [show (c.1, L - 1) = c from Prod.ext rfl hc.symm]
            exact hch.2.1
        · rw [splice_head L t (by simp [hc]), head?_cons, Option.mem_some_iff] at hw
          subst hw
          exact hch.2.1
    · simp only [pairsOK, ha, ↓reduceIte] at hp
      simp only [isChain_cons_cons] at hch
      rw [splice_cons_of_ne L t ha]
      cases r with
      | nil =>
        simp only [splice, isChain_cons_cons, isChain_singleton, and_true]; exact hch.1
      | cons c r' =>
        have hhd : (splice L t (b :: c :: r')).head? = some b := by
          by_cases hb : b.2 = L - 1
          · have hc : c.2 = L - 1 := by simp only [pairsOK, hb, ↓reduceIte] at hp; exact hp.1
            simp only [splice, hb, hc, and_self, ↓reduceIte]
            rw [head?_append_of_ne_nil _ (tube_ne_nil L t b.1),
              tube_head, show (b.1, L - 1) = b from Prod.ext rfl hb.symm]
          · rw [splice_cons_of_ne L t hb]; rfl
        have hih := isChain_splice L t hp hch.2
        cases hs : splice L t (b :: c :: r') with
        | nil => rw [hs] at hhd; simp at hhd
        | cons d ds =>
          rw [hs, head?_cons, Option.some.injEq] at hhd
          subst hhd
          rw [hs] at hih
          exact isChain_cons_cons.mpr ⟨hch.1, hih⟩

theorem length_le_splice (L t : ℕ) : ∀ {u : List (S3 × ℕ)}, pairsOK L u →
    u.length ≤ (splice L t u).length
  | [], _ => by simp [splice]
  | [_], _ => by simp [splice]
  | a :: b :: r, hu => by
    by_cases ha : a.2 = L - 1
    · simp only [pairsOK, ha, ↓reduceIte] at hu
      simp only [splice, ha, hu.1, and_self, ↓reduceIte, length_append, length_cons]
      have h1 : 1 ≤ (upChain a.1 (L - 1) (3 * t)).length :=
        length_pos_of_ne_nil (upChain_ne_nil _ _ _)
      have h2 : 1 ≤ (downChain (a.1 * gA) (L - 1) (3 * t)).length :=
        length_pos_of_ne_nil (downChain_ne_nil _ _ _)
      have := length_le_splice L t hu.2.2
      simp only [tube, length_append]; omega
    · simp only [pairsOK, ha, ↓reduceIte] at hu
      rw [splice_cons_of_ne L t ha]
      have := length_le_splice L t hu
      simp only [length_cons] at this ⊢; omega

theorem splice_backbite (L t : ℕ) {p : List (S3 × ℕ)} (hp : pairsOK L p) {j : ℕ}
    (hj : j < p.length) (hjl : (p[j]).2 ≠ L - 1) :
    splice L t ((p.take j).reverse ++ p.drop j) =
      (splice L t (p.take j)).reverse ++ splice L t (p.drop j) := by
  have hhd : (p.drop j).head?.map Prod.snd ≠ some (L - 1) := by
    rw [drop_eq_getElem_cons hj, head?_cons, Option.map_some, ne_eq, Option.some.injEq]
    exact hjl
  have hsplit : p = p.take j ++ p.drop j := (take_append_drop j p).symm
  rw [hsplit] at hp
  have hp1 : pairsOK L (p.take j) := pairsOK_append_left hp hhd
  rw [splice_append L t (pairsOK_reverse hp1) hhd, splice_reverse L t hp1]

theorem splice_take_eq (L t : ℕ) {p : List (S3 × ℕ)} (hp : pairsOK L p) {j : ℕ}
    (hj : j < p.length) (hjl : (p[j]).2 ≠ L - 1) :
    ∃ (j' : ℕ) (hj' : j' < (splice L t p).length), j ≤ j' ∧
      (splice L t p)[j']'hj' = p[j] ∧
      (splice L t p).take j' = splice L t (p.take j) ∧
      (splice L t p).drop j' = splice L t (p.drop j) := by
  have hhd : (p.drop j).head?.map Prod.snd ≠ some (L - 1) := by
    rw [drop_eq_getElem_cons hj, head?_cons, Option.map_some, ne_eq, Option.some.injEq]
    exact hjl
  have hsp : splice L t p = splice L t (p.take j) ++ splice L t (p.drop j) := by
    conv_lhs => rw [← take_append_drop j p]
    exact splice_append L t (pairsOK_append_left (by rwa [take_append_drop]) hhd) hhd
  have hpos : 0 < (splice L t (p.drop j)).length := by
    rw [drop_eq_getElem_cons hj, splice_cons_of_ne L t hjl]; simp
  have hj'lt : (splice L t (p.take j)).length < (splice L t p).length := by
    rw [hsp, length_append]; omega
  refine ⟨(splice L t (p.take j)).length, hj'lt, ?_, ?_, ?_, ?_⟩
  · have := length_le_splice L t (pairsOK_append_left (by rwa [take_append_drop]) hhd)
    rwa [length_take, Nat.min_eq_left hj.le] at this
  · simp only [hsp, getElem_append_right (Nat.le_refl _), Nat.sub_self]
    simp only [drop_eq_getElem_cons hj, splice_cons_of_ne L t hjl, getElem_cons_zero]
  · rw [hsp, take_left]
  · rw [hsp, drop_left]

/-! ### Encoding `S₃ × ℕ` on `ℕ` for fast kernel checks -/

/-- Swap neighbor index in `perm6`. -/
def swap6 (i : ℕ) : ℕ :=
  match i % 6 with
  | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 5 | 4 => 1 | _ => 3

/-- `gB` neighbor index in `perm6`. -/
def turn6 (i : ℕ) : ℕ :=
  match i % 6 with
  | 0 => 3 | 1 => 5 | 2 => 1 | 3 => 4 | 4 => 0 | _ => 2

/-- `gB⁻¹` neighbor index in `perm6`. -/
def turnInv6 (i : ℕ) : ℕ :=
  match i % 6 with
  | 0 => 4 | 1 => 2 | 2 => 5 | 3 => 0 | 4 => 3 | _ => 1

/-- Decode a natural number `v = 6 * h + i` to `S₃ × ℕ`. -/
def decN (v : ℕ) : S3 × ℕ :=
  (perm6 ⟨v % 6, Nat.mod_lt _ (by norm_num)⟩, v / 6)

/-- Encode `S₃ × ℕ` to `6 * h + idx g`. -/
def encN (p : S3 × ℕ) : ℕ :=
  6 * p.2 + idx p.1

theorem swap6_lt (i : ℕ) : swap6 i < 6 := by
  have : i % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases h : i % 6 <;> simp [swap6, h]

theorem turn6_lt (i : ℕ) : turn6 i < 6 := by
  have : i % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases h : i % 6 <;> simp [turn6, h]

theorem turnInv6_lt (i : ℕ) : turnInv6 i < 6 := by
  have : i % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases h : i % 6 <;> simp [turnInv6, h]

theorem swap6_eq (i : Fin 6) : perm6 ⟨swap6 i.val, swap6_lt _⟩ = perm6 i * gA := by
  fin_cases i <;> decide

theorem turn6_eq (i : Fin 6) : perm6 ⟨turn6 i.val, turn6_lt _⟩ = perm6 i * gB := by
  fin_cases i <;> decide

theorem turnInv6_eq (i : Fin 6) : perm6 ⟨turnInv6 i.val, turnInv6_lt _⟩ = perm6 i * gB⁻¹ := by
  fin_cases i <;> decide

theorem idx_lt_six (g : S3) : idx g < 6 := by
  revert g; decide

theorem idx_perm6 (i : Fin 6) : idx (perm6 i) = i.val := by
  fin_cases i <;> decide

theorem perm6_idx (g : S3) : perm6 ⟨idx g, idx_lt_six g⟩ = g := by
  revert g; decide

theorem decN_encN (p : S3 × ℕ) : decN (encN p) = p := by
  have hi := idx_lt_six p.1
  refine Prod.ext ?_ (by simp [decN, encN]; omega)
  simp only [decN, encN, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, perm6_idx]

theorem encN_decN (v : ℕ) : encN (decN v) = v := by
  simp only [decN, encN, idx_perm6]; omega

/-- Adjacency list of `v` in the infinite strip `S₃ × ℕ` (encoded on `ℕ`). -/
def adjN (v : ℕ) : List ℕ :=
  let h := v / 6
  let i := v % 6
  if 0 < h then
    [6 * (h - 1) + turnInv6 i, 6 * h + swap6 i, 6 * (h + 1) + turn6 i]
  else
    [6 * h + swap6 i, 6 * (h + 1) + turn6 i]

theorem adjN_iff (v w : ℕ) : w ∈ adjN v ↔ Ginf.Adj (decN v) (decN w) := by
  rw [Ginf_adj_iff]
  simp only [adjN, decN]
  have hs := swap6_lt (v % 6)
  have ht := turn6_lt (v % 6)
  have hti := turnInv6_lt (v % 6)
  have hsq := swap6_eq ⟨v % 6, Nat.mod_lt _ (by norm_num)⟩
  have htq := turn6_eq ⟨v % 6, Nat.mod_lt _ (by norm_num)⟩
  have htiq := turnInv6_eq ⟨v % 6, Nat.mod_lt _ (by norm_num)⟩
  constructor
  · intro hw
    split_ifs at hw with hh
    · simp only [mem_cons, not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact Or.inr (Or.inr ⟨by simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hti] using htiq, by omega⟩)
      · exact Or.inl ⟨by simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hs] using hsq, by omega⟩
      · exact Or.inr (Or.inl ⟨by simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt ht] using htq, by omega⟩)
    · simp only [mem_cons, not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact Or.inl ⟨by simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hs] using hsq, by omega⟩
      · exact Or.inr (Or.inl ⟨by simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt ht] using htq, by omega⟩)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hw1 : w % 6 = swap6 (v % 6) := by
        have := congrArg idx (h1.trans hsq.symm); simpa [idx_perm6] using this
      have heq : w = 6 * (v / 6) + swap6 (v % 6) := by omega
      rw [heq]; split_ifs <;> simp
    · have hw1 : w % 6 = turn6 (v % 6) := by
        have := congrArg idx (h1.trans htq.symm); simpa [idx_perm6] using this
      have heq : w = 6 * (v / 6 + 1) + turn6 (v % 6) := by omega
      rw [heq]; split_ifs <;> simp
    · have hh : 0 < v / 6 := by omega
      have hw1 : w % 6 = turnInv6 (v % 6) := by
        have := congrArg idx (h1.trans htiq.symm); simpa [idx_perm6] using this
      have heq : w = 6 * (v / 6 - 1) + turnInv6 (v % 6) := by omega
      rw [heq]; simp [hh]

/-! ### Closed bottom halves and bands -/

/-- `pairsOK` on `ℕ`-encoded lists. -/
def pairsOKB (L : ℕ) : List ℕ → Bool
  | [] => true
  | [a] => a / 6 != L - 1
  | a :: b :: rest =>
    if a / 6 == L - 1 then
      b / 6 == L - 1 && b % 6 == swap6 (a % 6) && pairsOKB L rest
    else
      pairsOKB L (b :: rest)

theorem pairsOK_of_pairsOKB (L : ℕ) :
    ∀ {p : List ℕ}, pairsOKB L p = true → pairsOK L (p.map decN)
  | [], _ => trivial
  | [a], h => by simpa [pairsOKB, pairsOK, decN] using h
  | a :: b :: rest, h => by
    by_cases ha : a / 6 = L - 1
    · simp only [pairsOKB, ha, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
      simp only [map_cons, pairsOK, decN, ha, ↓reduceIte]
      refine ⟨h.1.1, ?_, pairsOK_of_pairsOKB L h.2⟩
      have hsq := swap6_eq ⟨a % 6, Nat.mod_lt _ (by norm_num)⟩
      simpa [h.1.2] using hsq
    · simp only [pairsOKB, show (a / 6 == L - 1) = false by simpa using ha, Bool.false_eq_true,
        ↓reduceIte] at h
      simp only [map_cons, pairsOK, decN, ha, ↓reduceIte]
      exact pairsOK_of_pairsOKB L h

/-- Boolean chain check on `List ℕ`. -/
def chainB (r : ℕ → ℕ → Bool) : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => r a b && chainB r (b :: rest)

/-- Boolean check on one list `x` of a closed bottom band of height `L`. -/
def oneBandOK (L : ℕ) (X : List (List ℕ)) (x : List ℕ) : Bool :=
  match x with
  | [] => false
  | a :: _ =>
    decide (x.length = 6 * L) &&
    decide x.Nodup &&
    x.all (fun v => decide (v < 6 * L)) &&
    chainB (fun u w => (adjN u).elem w) x &&
    (x.getLast? == some 0) &&
    decide (1 ≤ a / 6 ∧ a / 6 ≤ L - 3) &&
    pairsOKB L x &&
    (List.range x.length).all fun j =>
      if 2 ≤ j ∧ (adjN a).elem (x.getD j a) then
        X.elem ((x.take j).reverse ++ x.drop j)
      else true

/-- Boolean check that `X` is a nonempty closed family of bottom halves of height `L`. -/
def bandOK (L : ℕ) (X : List (List ℕ)) : Bool :=
  !X.isEmpty && X.all (oneBandOK L X)

/-- A closed family of bottom halves of height `L` (ready to be glued into `Gm m`). -/
structure IsClosedHalf (L : ℕ) (X : List (List (S3 × ℕ))) : Prop where
  nonempty : X ≠ []
  hL : 4 ≤ L
  nodup : ∀ x ∈ X, x.Nodup
  mem_iff : ∀ x ∈ X, ∀ p, p ∈ x ↔ p.2 < L
  isChain : ∀ x ∈ X, x.IsChain Ginf.Adj
  root : ∀ x ∈ X, x.getLast? = some (1, 0)
  freeEnd : ∀ x ∈ X, ∃ a, x.head? = some a ∧ 1 ≤ a.2 ∧ a.2 ≤ L - 2
  closed : ∀ x ∈ X, ∀ j, 2 ≤ j → ∀ hj : j < x.length,
    Ginf.Adj (x[0]'(by omega)) x[j] → (x.take j).reverse ++ x.drop j ∈ X

/-- A closed family that additionally has all layer-`(L - 1)` vertices in consecutive swap pairs
and free ends in `1..L-3`, so it can be stretched by any `3 * t` layers via `splice`. -/
structure IsClosedBand (L : ℕ) (X : List (List (S3 × ℕ))) : Prop where
  nonempty : X ≠ []
  hL : 4 ≤ L
  nodup : ∀ x ∈ X, x.Nodup
  mem_iff : ∀ x ∈ X, ∀ p, p ∈ x ↔ p.2 < L
  isChain : ∀ x ∈ X, x.IsChain Ginf.Adj
  root : ∀ x ∈ X, x.getLast? = some (1, 0)
  freeEnd : ∀ x ∈ X, ∃ a, x.head? = some a ∧ 1 ≤ a.2 ∧ a.2 ≤ L - 3
  pairs : ∀ x ∈ X, pairsOK L x
  closed : ∀ x ∈ X, ∀ j, 2 ≤ j → ∀ hj : j < x.length,
    Ginf.Adj (x[0]'(by omega)) x[j] → (x.take j).reverse ++ x.drop j ∈ X

theorem IsClosedBand.toHalf {L : ℕ} {X : List (List (S3 × ℕ))} (h : IsClosedBand L X) :
    IsClosedHalf L X :=
  ⟨h.nonempty, h.hL, h.nodup, h.mem_iff, h.isChain, h.root,
    fun x hx => let ⟨a, ha, h1, h2⟩ := h.freeEnd x hx; ⟨a, ha, h1, by omega⟩, h.closed⟩

theorem isChain_map_of_chainB :
    ∀ {l : List ℕ}, chainB (fun u w => (adjN u).elem w) l = true → (l.map decN).IsChain Ginf.Adj
  | [], _ => isChain_nil
  | [_], _ => isChain_singleton _
  | a :: b :: rest, h => by
    simp only [chainB, Bool.and_eq_true, elem_eq_mem, decide_eq_true_eq] at h
    exact isChain_cons_cons.mpr ⟨(adjN_iff a b).mp h.1, isChain_map_of_chainB h.2⟩

theorem isClosedBand_of_bandOK {L : ℕ} (hL : 4 ≤ L) {X : List (List ℕ)}
    (h : bandOK L X = true) : IsClosedBand L (X.map (List.map decN)) := by
  simp only [bandOK, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨hne, hAll⟩ := h
  refine ⟨?_, hL, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e; simp at e; rw [e] at hne; simp at hne
  · intro y hy; obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    have hx' := hAll x hx
    cases x with
    | nil => simp [oneBandOK] at hx'
    | cons a t =>
      simp only [oneBandOK, Bool.and_eq_true, decide_eq_true_eq] at hx'
      exact hx'.1.1.1.1.1.1.2.map (Function.LeftInverse.injective encN_decN)
  · intro y hy p; obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    have hx' := hAll x hx
    cases x with
    | nil => simp [oneBandOK] at hx'
    | cons a t =>
      simp only [oneBandOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hx'
      have hlen : (a :: t).length = 6 * L := hx'.1.1.1.1.1.1.1
      have hnd : (a :: t).Nodup := hx'.1.1.1.1.1.1.2
      have hbd : ∀ v ∈ a :: t, v < 6 * L := hx'.1.1.1.1.1.2
      constructor
      · intro hp
        obtain ⟨v, hv, rfl⟩ := mem_map.mp hp
        have := hbd v hv; simp [decN]; omega
      · intro hp
        have hlt : encN p < 6 * L := by
          have hi := idx_lt_six p.1
          simp [encN]; omega
        have hsub : (a :: t).toFinset ⊆ Finset.range (6 * L) := fun v hv =>
          Finset.mem_range.mpr (hbd v (mem_toFinset.mp hv))
        have hcard : (a :: t).toFinset.card = (Finset.range (6 * L)).card := by
          rw [toFinset_card_of_nodup hnd, hlen, Finset.card_range]
        have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
        have hmem : encN p ∈ a :: t := mem_toFinset.mp (heq ▸ Finset.mem_range.mpr hlt)
        exact mem_map.mpr ⟨encN p, hmem, decN_encN p⟩
  · intro y hy; obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    have hx' := hAll x hx
    cases x with
    | nil => simp [oneBandOK] at hx'
    | cons a t =>
      simp only [oneBandOK, Bool.and_eq_true] at hx'
      exact isChain_map_of_chainB hx'.1.1.1.1.2
  · intro y hy; obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    have hx' := hAll x hx
    cases x with
    | nil => simp [oneBandOK] at hx'
    | cons a t =>
      simp only [oneBandOK, Bool.and_eq_true, beq_iff_eq] at hx'
      rw [getLast?_map, hx'.1.1.1.2, Option.map_some]
      simp [decN, perm6]
  · intro y hy; obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    have hx' := hAll x hx
    cases x with
    | nil => simp [oneBandOK] at hx'
    | cons a t =>
      simp only [oneBandOK, Bool.and_eq_true, decide_eq_true_eq] at hx'
      exact ⟨decN a, rfl, hx'.1.1.2⟩
  · intro y hy; obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    have hx' := hAll x hx
    cases x with
    | nil => simp [oneBandOK] at hx'
    | cons a t =>
      simp only [oneBandOK, Bool.and_eq_true] at hx'
      exact pairsOK_of_pairsOKB L hx'.1.2
  · intro y hy j hj2 hj hadj; obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    have hx' := hAll x hx
    cases x with
    | nil => simp [oneBandOK] at hx'
    | cons a t =>
      simp only [oneBandOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hx'
      have hjl : j < (a :: t).length := by simpa using hj
      have hstep := hx'.2 j hjl
      have hhadj : (adjN a).elem ((a :: t).getD j a) = true := by
        rw [elem_eq_mem, getD_eq_getElem _ _ hjl]
        refine decide_eq_true ((adjN_iff a _).mpr ?_)
        have hj' : j < (map decN (a :: t)).length := by simpa using hjl
        have h0 : (map decN (a :: t))[0]'(by simp) = decN a := rfl
        have hjj : (map decN (a :: t))[j]'hj' = decN (a :: t)[j] := getElem_map _
        rw [← h0, ← hjj]; exact hadj
      simp only [hj2, hhadj, and_self, ↓reduceIte, elem_eq_mem, decide_eq_true_eq] at hstep
      refine mem_map.mpr ⟨((a :: t).take j).reverse ++ (a :: t).drop j, hstep, ?_⟩
      simp [map_append, map_reverse, map_take, map_drop]

/-- **`splice` extends any closed band of height `L` to a closed half of height `L + 3 * t`.** -/
theorem isClosedHalf_splice {L : ℕ} (t : ℕ) {X : List (List (S3 × ℕ))}
    (hX : IsClosedBand L X) : IsClosedHalf (L + 3 * t) (X.map (splice L t)) := by
  refine ⟨?_, by have := hX.hL; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e; simp at e; exact hX.nonempty e
  · intro y hy; obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    exact nodup_splice L t (hX.pairs x hx) (hX.nodup x hx) fun p hp => (hX.mem_iff x hx p).mp hp
  · intro y hy q; obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    rw [mem_splice_iff L t (hX.pairs x hx) (fun p hp => (hX.mem_iff x hx p).mp hp)]
    simp only [hX.mem_iff x hx]
    have := hX.hL; omega
  · intro y hy; obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    exact isChain_splice L t (hX.pairs x hx) (hX.isChain x hx)
  · intro y hy; obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    rw [splice_getLast L t (hX.pairs x hx), hX.root x hx]
  · intro y hy; obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    obtain ⟨a, ha, h1, h2⟩ := hX.freeEnd x hx
    refine ⟨a, ?_, h1, by omega⟩
    have hne : x.head?.map Prod.snd ≠ some (L - 1) := by rw [ha]; simp; omega
    rw [splice_head L t hne, ha]
  · intro y hy j hj2 hj hadj; obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    obtain ⟨a, ha, h1, h2⟩ := hX.freeEnd x hx
    have hL4 := hX.hL
    have hne : x.head?.map Prod.snd ≠ some (L - 1) := by rw [ha]; simp; omega
    have h0 : (splice L t x)[0]'(by omega) = a := by
      have hsh := splice_head L t hne
      rw [ha] at hsh
      have hne' : splice L t x ≠ [] := by intro e; simp [e] at hsh
      rw [head?_eq_some_head hne', Option.some.injEq] at hsh
      rw [← head_eq_getElem hne', hsh]
    have hq_mem : (splice L t x)[j] ∈ splice L t x := getElem_mem hj
    have hq_lt : ((splice L t x)[j]).2 ≤ L - 2 := by
      rw [Ginf_adj_iff, h0] at hadj
      rcases hadj with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> omega
    have hq_in_x : (splice L t x)[j] ∈ x := by
      rw [mem_splice_iff L t (hX.pairs x hx) (fun p hp => (hX.mem_iff x hx p).mp hp)] at hq_mem
      rcases hq_mem with ⟨-, hm⟩ | ⟨hge, -, -⟩
      · exact hm
      · omega
    obtain ⟨i, hi, heqi⟩ := getElem_of_mem hq_in_x
    have hil : (x[i]).2 ≠ L - 1 := by rw [heqi]; omega
    obtain ⟨j', hj'lt, -, hget', htk', hdr'⟩ := splice_take_eq L t (hX.pairs x hx) hi hil
    have hjj' : j = j' := by
      have hnd := nodup_splice L t (hX.pairs x hx) (hX.nodup x hx)
        (fun p hp => (hX.mem_iff x hx p).mp hp)
      exact (hnd.getElem_inj_iff (i := j) (j := j')).mp (by rw [hget', heqi])
    subst hjj'
    have hx0 : x[0]'(by omega) = a := by
      have hne_x : x ≠ [] := by intro e; simp [e] at ha
      rw [head?_eq_some_head hne_x, Option.some.injEq] at ha
      rw [← head_eq_getElem hne_x, ha]
    have hi2 : 2 ≤ i := by
      have hi0 : i ≠ 0 := by
        intro e; subst e
        rw [hx0] at heqi
        rw [h0, heqi] at hadj
        exact hadj.ne rfl
      have hi1 : i ≠ 1 := by
        intro e; subst e
        cases hx_eq : x with
        | nil => simp [hx_eq] at hi
        | cons u rest =>
          have hu : u = a := by rw [hx_eq, head?_cons, Option.some.injEq] at ha; exact ha
          cases rest with
          | nil => simp [hx_eq] at hi
          | cons v r =>
            have hv : v.2 ≠ L - 1 := by simpa [hx_eq] using hil
            have ha_ne : u.2 ≠ L - 1 := by rw [hu]; omega
            have hnd := nodup_splice L t (hX.pairs (u :: v :: r) (hx_eq ▸ hx))
              (hX.nodup (u :: v :: r) (hx_eq ▸ hx))
              (fun p hp => (hX.mem_iff _ (hx_eq ▸ hx) p).mp hp)
            simp only [hx_eq, splice_cons_of_ne L t ha_ne, splice_cons_of_ne L t hv] at hget' hnd
            simp only [hx_eq, getElem_cons_succ, getElem_cons_zero] at heqi hget'
            have hj1 : j = 1 :=
              (hnd.getElem_inj_iff (i := j) (j := 1) (hi := by
                have := hj'lt; simp only [hx_eq, splice_cons_of_ne L t ha_ne, splice_cons_of_ne L t hv] at this; exact this)
                (hj := by simp)).mp (by simpa using hget')
            omega
      omega
    have hadj_x : Ginf.Adj (x[0]'(by omega)) x[i] := by
      rw [hx0, heqi]; rwa [h0] at hadj
    refine mem_map.mpr ⟨(x.take i).reverse ++ x.drop i, hX.closed x hx i hi2 hi hadj_x, ?_⟩
    rw [splice_backbite L t (hX.pairs x hx) hi hil, htk', hdr']

/-! ### Gluing two closed halves into a stuck Hamiltonian path of `Gm m` -/

/-- Lift a bottom half of height `Lx` to a top half of `Gm m` via `mirror m`. -/
def embedTop (m : ℕ) (x : List (S3 × ℕ)) : List (S3 × ZMod m) :=
  x.map fun p => mirror m (p.1, (p.2 : ZMod m))

/-- Embed a bottom half of height `Ly` directly into `Gm m`. -/
def embedBot (m : ℕ) (y : List (S3 × ℕ)) : List (S3 × ZMod m) :=
  y.map fun p => (p.1, (p.2 : ZMod m))

theorem embedBot_val_lt {m Ly : ℕ} {y : List (S3 × ℕ)} (hbd : ∀ p ∈ y, p.2 < Ly)
    (hLy : Ly ≤ m) {v : S3 × ZMod m} (hv : v ∈ embedBot m y) : v.2.val < Ly := by
  obtain ⟨p, hp, rfl⟩ := mem_map.mp hv
  rw [ZMod.val_natCast_of_lt (by have := hbd p hp; omega)]
  exact hbd p hp

theorem embedTop_val_ge {m Lx : ℕ} {x : List (S3 × ℕ)} (hbd : ∀ p ∈ x, p.2 < Lx)
    (hLx : Lx ≤ m) {v : S3 × ZMod m} (hv : v ∈ embedTop m x) : m - Lx ≤ v.2.val := by
  obtain ⟨p, hp, rfl⟩ := mem_map.mp hv
  have hp2 : p.2 < Lx := hbd p hp
  have heq : (-1 - (p.2 : ZMod m)) = ((m - 1 - p.2 : ℕ) : ZMod m) := by
    have hsub : ((m - 1 - p.2 : ℕ) : ZMod m) = (m : ZMod m) - 1 - (p.2 : ZMod m) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub, ZMod.natCast_self, zero_sub]
  change m - Lx ≤ (-1 - (p.2 : ZMod m)).val
  rw [heq, ZMod.val_natCast_of_lt (by omega)]
  omega

theorem embedBot_backbite {m Ly Lx : ℕ} {Y : List (List (S3 × ℕ))} (hY : IsClosedHalf Ly Y)
    (hm : Lx + Ly = m) (hLx : 1 ≤ Lx) {y : List (S3 × ℕ)} (hy : y ∈ Y) {z l' : List (S3 × ZMod m)}
    (hnd : (embedBot m y ++ z).Nodup) (hb : BackbiteAt (Gm m) (embedBot m y ++ z) l') :
    ∃ y' ∈ Y, l' = embedBot m y' ++ z := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨a, ha, h1, h2⟩ := hY.freeEnd y hy
  have hLy4 := hY.hL
  have hne_y : y ≠ [] := by intro e; simp [e] at ha
  have hy0 : y[0]'(length_pos_of_ne_nil hne_y) = a := by
    rw [head?_eq_some_head hne_y, Option.some.injEq] at ha
    rw [← head_eq_getElem hne_y, ha]
  obtain ⟨j, hj2, hj, hadj, rfl⟩ := hb
  have hlen : (embedBot m y).length = y.length := length_map _
  have hpos0 : 0 < (embedBot m y).length := by rw [hlen]; exact length_pos_of_ne_nil hne_y
  have hj0 : (embedBot m y ++ z)[0]'(by omega) = (a.1, (a.2 : ZMod m)) := by
    rw [getElem_append_left hpos0]
    simp only [embedBot, getElem_map, hy0]
  rw [hj0] at hadj
  have hval_nb : ∀ w : S3 × ZMod m, (Gm m).Adj (a.1, (a.2 : ZMod m)) w → w.2.val < Ly := by
    intro w hw
    rw [Gm, SimpleGraph.fromRel_adj, relGm] at hw
    rcases hw.2 with (⟨-, e⟩ | ⟨-, e⟩) | (⟨-, e⟩ | ⟨-, e⟩)
    · rw [e, ZMod.val_natCast_of_lt (by omega)]; omega
    · have e' : w.2 = ((a.2 + 1 : ℕ) : ZMod m) := by simpa [Nat.cast_add] using e
      rw [e', ZMod.val_natCast_of_lt (by omega)]; omega
    · rw [← e, ZMod.val_natCast_of_lt (by omega)]; omega
    · have e' : (a.2 : ZMod m) = ((w.2.val + 1 : ℕ) : ZMod m) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]; exact e
      have hv := congrArg ZMod.val e'
      rw [ZMod.val_natCast_of_lt (by omega)] at hv
      have : w.2.val < m := ZMod.val_lt w.2
      by_cases hw1 : w.2.val + 1 < m
      · rw [ZMod.val_natCast_of_lt hw1] at hv; omega
      · have hwe : w.2.val + 1 = m := by omega
        rw [hwe, ZMod.natCast_self, ZMod.val_zero] at hv; omega
  have hjy : j < (embedBot m y).length := by
    by_contra hge
    rw [Nat.not_lt] at hge
    have hmem_z : (embedBot m y ++ z)[j] ∈ z := by
      rw [getElem_append_right hge]; exact getElem_mem _
    have hlt := hval_nb _ hadj
    have hp : (embedBot m y ++ z)[j] =
        (((embedBot m y ++ z)[j]).1, (((embedBot m y ++ z)[j]).2.val : ZMod m)) :=
      Prod.ext rfl (ZMod.natCast_zmod_val _).symm
    have hmem_y : (((embedBot m y ++ z)[j]).1, ((embedBot m y ++ z)[j]).2.val) ∈ y :=
      (hY.mem_iff y hy _).mpr hlt
    have hmem_eb : (embedBot m y ++ z)[j] ∈ embedBot m y := by
      rw [hp]; exact mem_map.mpr ⟨_, hmem_y, rfl⟩
    exact (nodup_append.mp hnd).2.2 _ hmem_eb _ hmem_z rfl
  have hjl : j < y.length := by omega
  have hadj_inf : Ginf.Adj (y[0]'(by omega)) y[j] := by
    rw [hy0]
    rw [getElem_append_left hjy] at hadj
    simp only [embedBot, getElem_map] at hadj
    exact (cast_adj_iff (m := m) h1 (by omega)
      (by have := (hY.mem_iff y hy _).mp (getElem_mem hjl); omega)).mp hadj
  refine ⟨(y.take j).reverse ++ y.drop j, hY.closed y hy j hj2 hjl hadj_inf, ?_⟩
  rw [take_append_of_le_length hjy.le, drop_append_of_le_length hjy.le, ← append_assoc]
  simp [embedBot, map_append, map_reverse, map_take, map_drop]

theorem embedTop_backbite {m Lx Ly : ℕ} {X : List (List (S3 × ℕ))} (hX : IsClosedHalf Lx X)
    (hm : Lx + Ly = m) (hLy : 1 ≤ Ly) {x : List (S3 × ℕ)} (hx : x ∈ X) {z l' : List (S3 × ZMod m)}
    (hnd : (embedTop m x ++ z).Nodup) (hb : BackbiteAt (Gm m) (embedTop m x ++ z) l') :
    ∃ x' ∈ X, l' = embedTop m x' ++ z := by
  have heq_map : ∀ p : List (S3 × ℕ), embedTop m p = (embedBot m p).map (mirror m) := fun p => by
    simp [embedTop, embedBot, map_map, Function.comp_def]
  have hinv_backbite : BackbiteAt (Gm m) (embedBot m x ++ z.map (mirror m).symm)
      (l'.map (mirror m).symm) := by
    have := backbiteAt_map (fun u v h => (mirror m).symm.map_adj_iff.mpr h) hb
    simpa [heq_map x, map_append, map_map, Function.comp_def] using this
  have hnd' : (embedBot m x ++ z.map (mirror m).symm).Nodup := by
    have := hnd.map (mirror m).symm.injective
    simpa [heq_map x, map_append, map_map, Function.comp_def] using this
  obtain ⟨x', hx', hl'⟩ := embedBot_backbite hX (by omega : Ly + Lx = m) hLy hx hnd' hinv_backbite
  refine ⟨x', hx', ?_⟩
  have := congrArg (List.map (mirror m)) hl'
  simpa [heq_map x', map_append, map_map, Function.comp_def] using this

/-- The closed invariant on `Gm m`. -/
def InvGm (m : ℕ) (X Y : List (List (S3 × ℕ))) (l : List (S3 × ZMod m)) : Prop :=
  (∃ x ∈ X, ∃ y ∈ Y, l = embedTop m x ++ (embedBot m y).reverse) ∨
  (∃ y ∈ Y, ∃ x ∈ X, l = embedBot m y ++ (embedTop m x).reverse)

/-- **`not_backbiteLinked_of_halves`**: any two closed halves glued with `Lx + Ly = m`
witness `(Gm m).Connected ∧ ¬ BackbiteLinked (Gm m)`. -/
theorem not_backbiteLinked_of_halves {m Lx Ly : ℕ} {X Y : List (List (S3 × ℕ))}
    (hX : IsClosedHalf Lx X) (hY : IsClosedHalf Ly Y) (hm : Lx + Ly = m) :
    (Gm m).Connected ∧ ¬ BackbiteLinked (Gm m) := by
  have : NeZero m := ⟨by have := hX.hL; omega⟩
  obtain ⟨x0, hx0⟩ := exists_mem_of_ne_nil X hX.nonempty
  obtain ⟨y0, hy0⟩ := exists_mem_of_ne_nil Y hY.nonempty
  have hham : ∀ x ∈ X, ∀ y ∈ Y, IsHamPath (Gm m) (embedTop m x ++ (embedBot m y).reverse) := by
    intro x hx y hy
    have hx_bd : ∀ p ∈ x, p.2 < Lx := fun p hp => (hX.mem_iff x hx p).mp hp
    have hy_bd : ∀ p ∈ y, p.2 < Ly := fun p hp => (hY.mem_iff y hy p).mp hp
    have hnd_y : (embedBot m y).Nodup :=
      Nodup.map_on (fun p hp q hq h =>
        cast_inj (by have := hy_bd p hp; omega) (by have := hy_bd q hq; omega) h) (hY.nodup y hy)
    have hnd_x : (embedTop m x).Nodup :=
      Nodup.map_on (fun p hp q hq h =>
        cast_inj (by have := hx_bd p hp; omega) (by have := hx_bd q hq; omega)
          ((mirror m).injective h)) (hX.nodup x hx)
    refine ⟨?_, ?_, ?_⟩
    · rw [nodup_append]
      refine ⟨hnd_x, nodup_reverse.mpr hnd_y, fun u hu v hv huv => ?_⟩
      rw [mem_reverse] at hv
      have hge := embedTop_val_ge hx_bd (by omega) hu
      have hlt := embedBot_val_lt hy_bd (by omega) hv
      have := congrArg (fun w : S3 × ZMod m => w.2.val) huv
      omega
    · intro v
      rw [mem_append, mem_reverse]
      by_cases hlt : v.2.val < Ly
      · right
        exact mem_map.mpr ⟨(v.1, v.2.val), (hY.mem_iff y hy _).mpr hlt,
          Prod.ext rfl (ZMod.natCast_zmod_val _)⟩
      · left
        set w := (mirror m).symm v
        have hw : w.2.val < Lx := by
          have hvlt : v.2.val < m := ZMod.val_lt v.2
          have heq : (-1 - v.2) = ((m - 1 - v.2.val : ℕ) : ZMod m) := by
            have hsub : ((m - 1 - v.2.val : ℕ) : ZMod m) =
                (m : ZMod m) - 1 - (v.2.val : ZMod m) := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
            rw [hsub, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
          change (-1 - v.2).val < Lx
          rw [heq, ZMod.val_natCast_of_lt (by omega)]
          omega
        refine mem_map.mpr ⟨(w.1, w.2.val), (hX.mem_iff x hx _).mpr hw, ?_⟩
        have hw_eq : (w.1, (w.2.val : ZMod m)) = w := Prod.ext rfl (ZMod.natCast_zmod_val _)
        rw [hw_eq]; exact (mirror m).apply_symm_apply v
    · have hch_x : (embedTop m x).IsChain (Gm m).Adj :=
        isChain_map_of_isChain _ (fun p q h => (mirror m).map_adj_iff.mpr (cast_adj h))
          (hX.isChain x hx)
      have hch_y : (embedBot m y).reverse.IsChain (Gm m).Adj :=
        isChain_reverse.mpr ((isChain_map_of_isChain _ (fun p q h => cast_adj h)
          (hY.isChain y hy)).imp fun _ _ h => h.symm)
      refine hch_x.append hch_y fun u hu w hw => ?_
      rw [embedTop, getLast?_map, hX.root x hx, Option.map_some, Option.mem_some_iff] at hu
      rw [head?_reverse, embedBot, getLast?_map, hY.root y hy, Option.map_some,
        Option.mem_some_iff] at hw
      subst hu; subst hw
      simpa using mirror_root_adj m
  have hp0 : IsHamPath (Gm m) (embedTop m x0 ++ (embedBot m y0).reverse) := hham x0 hx0 y0 hy0
  refine ⟨connected_of_isHamPath hp0, ?_⟩
  let q0 := (embedTop m x0 ++ (embedBot m y0).reverse).map (translm m gA 0)
  have hq0 : IsHamPath (Gm m) q0 :=
    hp0.map (fun _ _ h => (translm m gA 0).map_adj_iff.mpr h) (translm m gA 0).injective
      (translm m gA 0).surjective
  have hinv_move : ∀ l l', IsHamPath (Gm m) l → InvGm m X Y l → Move (Gm m) l l' →
      InvGm m X Y l' := by
    intro l l' hl hi hm'
    rcases hm' with hb | rfl
    · rcases hi with ⟨x, hx, y, hy, rfl⟩ | ⟨y, hy, x, hx, rfl⟩
      · obtain ⟨x', hx', rfl⟩ := embedTop_backbite hX hm (by have := hY.hL; omega) hx hl.1 hb
        exact Or.inl ⟨x', hx', y, hy, rfl⟩
      · obtain ⟨y', hy', rfl⟩ := embedBot_backbite hY hm (by have := hX.hL; omega) hy hl.1 hb
        exact Or.inr ⟨y', hy', x, hx, rfl⟩
    · rcases hi with ⟨x, hx, y, hy, rfl⟩ | ⟨y, hy, x, hx, rfl⟩
      · exact Or.inr ⟨y, hy, x, hx, by simp⟩
      · exact Or.inl ⟨x, hx, y, hy, by simp⟩
  have hvm1 : (-1 : ZMod m).val = m - 1 := by
    have : (-1 : ZMod m) = ((m - 1 : ℕ) : ZMod m) := by
      rw [Nat.cast_sub (by have := hX.hL; omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
    rw [this, ZMod.val_natCast_of_lt (by have := hX.hL; omega)]
  have hzip_mem : ∀ (A B : List (S3 × ZMod m)) u w, (u, w) ∈ (A ++ B).zip (A ++ B).tail →
      (u, w) ∈ A.zip A.tail ∨ (u, w) ∈ B.zip B.tail ∨
      (A.getLast? = some u ∧ B.head? = some w) := by
    intro A B u w hm'
    induction A with
    | nil => exact Or.inr (Or.inl (by simpa using hm'))
    | cons a as ih =>
      cases as with
      | nil =>
        cases B with
        | nil => simp at hm'
        | cons b bs =>
          simp only [singleton_append, tail_cons, zip_cons_cons, mem_cons] at hm'
          rcases hm' with heq | hrest
          · simp only [Prod.mk.injEq] at heq
            exact Or.inr (Or.inr ⟨by simp [heq.1], by simp [heq.2]⟩)
          · exact Or.inr (Or.inl hrest)
      | cons a' as' =>
        simp only [cons_append, tail_cons, zip_cons_cons, mem_cons] at hm'
        rcases hm' with heq | hrest
        · exact Or.inl (by simp [heq])
        · rcases ih hrest with h1' | h2 | h3
          · exact Or.inl (mem_cons_of_mem _ h1')
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨by simpa using h3.1, h3.2⟩)
  have hcross_inv : ∀ l, InvGm m X Y l →
      ∀ u w, (u, w) ∈ l.zip l.tail →
        (u.2 = -1 ∧ w.2 = 0 → w = (1, 0)) := by
    intro l hi u w hmem ⟨eu, ew⟩
    have hLx4 := hX.hL
    have hLy4 := hY.hL
    rcases hi with ⟨x, hx, y, hy, rfl⟩ | ⟨y, hy, x, hx, rfl⟩
    · rcases hzip_mem _ _ u w hmem with hx' | hy' | ⟨hu, hw⟩
      · have hw' : w ∈ embedTop m x := mem_of_mem_tail (of_mem_zip hx').2
        have hge_w := embedTop_val_ge (fun p hp => (hX.mem_iff x hx p).mp hp) (by omega) hw'
        rw [ew, ZMod.val_zero] at hge_w; omega
      · have hu' : u ∈ embedBot m y := mem_reverse.mp (of_mem_zip hy').1
        have hlt_u := embedBot_val_lt (fun p hp => (hY.mem_iff y hy p).mp hp) (by omega) hu'
        rw [eu, hvm1] at hlt_u; omega
      · rw [head?_reverse, embedBot, getLast?_map, hY.root y hy, Option.map_some,
          Option.some.injEq] at hw
        simpa using hw.symm
    · rcases hzip_mem _ _ u w hmem with hy' | hx' | ⟨hu, hw⟩
      · have hu' : u ∈ embedBot m y := (of_mem_zip hy').1
        have hlt_u := embedBot_val_lt (fun p hp => (hY.mem_iff y hy p).mp hp) (by omega) hu'
        rw [eu, hvm1] at hlt_u; omega
      · have hw' : w ∈ embedTop m x := mem_reverse.mp (mem_of_mem_tail (of_mem_zip hx').2)
        have hge_w := embedTop_val_ge (fun p hp => (hX.mem_iff x hx p).mp hp) (by omega) hw'
        rw [ew, ZMod.val_zero] at hge_w; omega
      · rw [head?_reverse, embedTop, getLast?_map, hX.root x hx, Option.map_some,
          Option.some.injEq] at hw
        have hw_eq : w = mirror m (1, 0) := by simpa using hw.symm
        rw [hw_eq, mirror_root] at ew
        have := congrArg ZMod.val ew
        rw [hvm1, ZMod.val_zero] at this; omega
  have hnot_inv_q0 : ¬ InvGm m X Y q0 := by
    intro hi
    have hpair_in_p0 : (mirror m (1, 0), ((1 : S3), (0 : ZMod m))) ∈
        (embedTop m x0 ++ (embedBot m y0).reverse).zip
          (embedTop m x0 ++ (embedBot m y0).reverse).tail := by
      have hne_x : embedTop m x0 ≠ [] := by
        intro e; have := hX.root x0 hx0; simp [embedTop] at e; simp [e] at this
      have hne_y : (embedBot m y0).reverse ≠ [] := by
        intro e; have := hY.root y0 hy0; simp [embedBot] at e; simp [e] at this
      have hlast : (embedTop m x0).getLast hne_x = mirror m (1, 0) := by
        have h1 : (embedTop m x0).getLast? = some (mirror m (1, 0)) := by
          rw [embedTop, getLast?_map, hX.root x0 hx0]; simp
        rw [getLast?_eq_some_getLast hne_x, Option.some.injEq] at h1; exact h1
      have hhead : (embedBot m y0).reverse.head hne_y = (1, 0) := by
        have h1 : (embedBot m y0).reverse.head? = some (1, 0) := by
          rw [head?_reverse, embedBot, getLast?_map, hY.root y0 hy0]; simp
        rw [head?_eq_some_head hne_y, Option.some.injEq] at h1; exact h1
      rw [← hlast, ← hhead]
      have hjoin : ∀ (A B : List (S3 × ZMod m)) (hA : A ≠ []) (hB : B ≠ []),
          (A.getLast hA, B.head hB) ∈ (A ++ B).zip (A ++ B).tail := by
        intro A B hA hB
        induction A with
        | nil => exact absurd rfl hA
        | cons a as ih =>
          cases as with
          | nil =>
            cases B with
            | nil => exact absurd rfl hB
            | cons b bs => simp
          | cons a' as' =>
            simp only [cons_append, tail_cons, zip_cons_cons, mem_cons]
            exact Or.inr (ih (cons_ne_nil a' as'))
      exact hjoin _ _ hne_x hne_y
    have hpair_in_q0 :
        (translm m gA 0 (mirror m (1, 0)), translm m gA 0 (1, 0)) ∈ q0.zip q0.tail := by
      have hz : ∀ (f : S3 × ZMod m → S3 × ZMod m) (l : List (S3 × ZMod m)),
          (l.map f).zip (l.map f).tail = (l.zip l.tail).map (fun p => (f p.1, f p.2)) := by
        intro f l
        induction l with
        | nil => rfl
        | cons a as ih =>
          cases as with
          | nil => simp
          | cons b bs =>
            simp only [map_cons, tail_cons, zip_cons_cons] at ih ⊢
            exact congrArg ((f a, f b) :: ·) ih
      rw [show q0 = (embedTop m x0 ++ (embedBot m y0).reverse).map (translm m gA 0) from rfl,
        hz]
      exact mem_map.mpr ⟨_, hpair_in_p0, rfl⟩
    have hres := hcross_inv q0 hi _ _ hpair_in_q0
      ⟨by simp [mirror_root, translm], by simp [translm]⟩
    have := congrArg Prod.fst hres
    simp [translm] at this
    exact gA_ne_one this
  intro hlinked
  exact not_linked_of_invariant (InvGm m X Y) hinv_move hp0
    (Or.inl ⟨x0, hx0, y0, hy0, rfl⟩) hnot_inv_q0 (hlinked _ _ hp0 hq0)

/-! ### The two kernel-checked base bands (heights 10 and 11) -/

/-- The 26 closed halves of height 10 (reused from `BackbiteStuckData.halvesY`). -/
def halves10 : List (List ℕ) :=
  BackbiteStuckData.halvesY.map (List.map Fin.val)

/-- The 26 closed halves of height 11 (from `BackbiteStuck11Data.halves11`). -/
def halves11 : List (List ℕ) :=
  BackbiteStuck11Data.halves11.map (List.map Fin.val)

set_option maxRecDepth 100000 in
theorem bandOK_10 : bandOK 10 halves10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem bandOK_11 : bandOK 11 halves11 = true := by
  decide +kernel

theorem closedBand_10 : IsClosedBand 10 (halves10.map (List.map decN)) :=
  isClosedBand_of_bandOK (by norm_num) bandOK_10

theorem closedBand_11 : IsClosedBand 11 (halves11.map (List.map decN)) :=
  isClosedBand_of_bandOK (by norm_num) bandOK_11

/-! ### Main theorems for all `m ≥ 20` -/

/-- **For every `m ≥ 20`, `Gm m` is connected and backbites do not link all its Hamiltonian
paths.** -/
theorem connected_and_not_backbiteLinked_Gm (m : ℕ) (hm : 20 ≤ m) :
    (Gm m).Connected ∧ ¬ BackbiteLinked (Gm m) := by
  set t := (m - 20) / 3
  have hmod : (m - 20) % 3 = 0 ∨ (m - 20) % 3 = 1 ∨ (m - 20) % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · exact not_backbiteLinked_of_halves (isClosedHalf_splice t closedBand_10) closedBand_10.toHalf
      (by omega)
  · exact not_backbiteLinked_of_halves (isClosedHalf_splice t closedBand_10) closedBand_11.toHalf
      (by omega)
  · exact not_backbiteLinked_of_halves (isClosedHalf_splice t closedBand_11) closedBand_11.toHalf
      (by omega)

theorem connected_Gm (m : ℕ) (hm : 20 ≤ m) : (Gm m).Connected :=
  (connected_and_not_backbiteLinked_Gm m hm).1

/-- **Backbites do not link all Hamiltonian paths of `Gm m` for any `m ≥ 20`.** -/
theorem not_backbiteLinked_Gm (m : ℕ) (hm : 20 ≤ m) : ¬ BackbiteLinked (Gm m) :=
  (connected_and_not_backbiteLinked_Gm m hm).2

end BackbiteStuckFamily
