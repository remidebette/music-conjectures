module

public import KnownResults.GroupTheory.SpecificGroups.ChordDuality
public import Mathlib.GroupTheory.RegularWreathProduct

/-!
# Hook's uniform triadic transformations: the centralizer of the transpositions

In music: a *uniform triadic transformation* (UTT) is a move between major and minor triads that is
the same move in every key: it moves the root of every major triad by one interval `t₊`, the root
of every minor triad by one interval `t₋`, and either keeps every mode or changes every mode. On
the note clock `ZMod n` there are `2 n²` of them (288 for 12 notes); P, L, R, Hook's Schritte and
Wechsel, and plain transpositions ("up a fifth, same mode" is `T 7 = ⟨+, 7, 7⟩`) are among them.
They are exactly the moves that commute with every transposition (transposing a progression of
UTTs gives the same progression in the new key), and they form the wreath product `ℤ/n ≀ ℤ/2`.
Those that also commute with the inversions are Hook's *Riemannian* UTTs (`t₋ = -t₊`): the dual
group of `ChordDuality`.

## Conventions

* `Triad n := ZMod n × Bool`: `(r, false)` is the major triad on the root `r`, `(r, true)` the minor
  triad on the root `r` (Hook §1.1 p. 61, ordinary roots for minor triads; the convention of
  `NeoRiemannian.Triad`). `transpose m` is `ChordDuality.transpose m`, the same map.
* `UTT n` is Hook's `⟨σ, t₊, t₋⟩` (§1.5 pp. 63–64) with `flip` for `σ = −`; `UTT.toPerm` sends
  `(r, ε)` to `(r + t_ε, σ ε)`. Hook composes left to right (§1.4 p. 63); Lean's `Perm`
  multiplication composes right to left, so his `UV` is `V.toPerm * U.toPerm` here. No group
  law is put on `UTT n`: the group is `uttGroup n`, a subgroup of the permutations.

## Statements here

* `mem_uttGroup_iff`: the permutations commuting with every transposition are the UTTs (Hook,
  Thm 1.7 p. 66, (b) ⇔ (d)); `mem_uttGroup_iff_commute_one`: commuting with `T 1` is enough
  ((c) ⇔ (d)); `UTT.toPerm_injective`.
* `nat_card_uttGroup`: `2 n²` UTTs (§1.8 p. 68, Thm 1.13 p. 71); `nat_card_uttGroup_twelve`: 288.
* `uttGroupEquivWreath : ℤ/n ≀ ℤ/2 ≃* uttGroup n`, from Mathlib's `RegularWreathProduct` acting on
  `ℤ/n × ℤ/2` (§4.16 p. 104).
* `schritt_eq`, `wechsel_eq`, `mem_dualGroup_iff`, `dualGroup_le_uttGroup`: the Schritte
  `⟨+, k, -k⟩` and Wechsel `⟨−, k, -k⟩` (§2.1–2.2 p. 74) are the Riemannian UTTs, and they make
  the dual group of `ChordDuality`; `mem_centralizer_tiGroup_iff`: the permutations commuting with
  all transpositions and inversions are the Riemannian UTTs (Hook §5.5 p. 111 says this inside his
  1152-element group, for 12 notes).
* `P_eq`, `L_eq`, `R_eq` (`⟨−, 0, 0⟩`, `⟨−, 4, 8⟩`, `⟨−, 9, 3⟩`, §1.6 p. 64), `transpose_eq`
  (`T m = ⟨+, m, m⟩`), `mem_plrGroup_iff` (the P, L, R group of `NeoRiemannian` is the group of
  Riemannian UTTs, root coordinates).

The general statements are proved for every `n` (`[NeZero n]` for the counts); `decide +kernel`
only checks the 12-note identities.

## Sources

* J. Hook, "Uniform triadic transformations", *J. Music Theory* 46 (2002) 57–126,
  doi:10.1215/00222909-46-1-2-57 (journal pages): §1.1 p. 61, §1.4–1.6 pp. 63–65, Thm 1.7 p. 66,
  §1.8 p. 68, Thm 1.13 pp. 71–73, §2.1–2.2 p. 74, Thm 2.5 pp. 76–77, §4.16 p. 104 (`≅ ℤ12 ≀ ℤ2`,
  not a numbered theorem), §5.5 pp. 109–111, §5.10 pp. 114–115 (mod `n`: `2 n²` UTTs, Thm 1.7 and
  the wreath product carry over; stated, not proved).
* T. M. Fiore, T. Noll, "Voicing transformations of triads", *SIAM J. Appl. Algebra Geom.* 2
  (2018), arXiv:1603.09636 (there titled "Voicing transformations and a linear representation of
  uniform triadic transformations"; pages of the arXiv version): §5.2 pp. 37–38
  (UTTs ≅ `ℤ12 ≀ ℤ2`, order 288), Thm 5.4.6 p. 42 (Hook's group as a semidirect product), Thm 5.5.1
  p. 43 (the wreath product).
* T. M. Fiore, T. Noll, "A matrix representation of Lewin duality, and dualizing operators for
  dual groups of triadic transformations" (preprint; its p. 1 announces the version of record in
  the MCM 2026 proceedings, LNCS): §1.3 p. 4 (Hook's groups of 288 and 1152 elements, and his
  duality inside the second).
* A. S. Crans, T. M. Fiore, R. Satyendra, *Amer. Math. Monthly* 116 (2009), arXiv:0711.1873,
  footnote 16 pp. 17–18 (Hook's UTTs, the centralizer of the transpositions).

What differs from Hook: he works on 12 notes and states the mod-`n` case (§5.10, where any set
class without inversional symmetry may play the triad); here everything is proved for every `n`.
The wreath product is Mathlib's regular wreath product, whose action
shifts the root by an amount read at the *new* mode; it is matched to the UTTs by counting
(`range_wreathHom`), not by an explicit formula.
-/

@[expose] public section

namespace UniformTriadic

open Equiv

variable {n : ℕ}

/-- Hook's triads on the note clock `ZMod n`: `(r, false)` is the major triad on the root `r`,
`(r, true)` the minor triad on the root `r` (Hook §1.1 uses the ordinary root of the minor triad). -/
abbrev Triad (n : ℕ) := ZMod n × Bool

/-- The transposition `T m`: every root up by `m`, the mode kept. It is
`ChordDuality.transpose m`: both are `(a, b) ↦ (a + m, b)` on `ZMod n × Bool`. -/
abbrev transpose (m : ZMod n) : Perm (Triad n) := ChordDuality.transpose m

/-- Hook's uniform triadic transformation `⟨σ, t₊, t₋⟩`: `flip` is `σ = −` (the mode changes),
`tMajor` is `t₊` (the root motion of every major triad), `tMinor` is `t₋` (that of every minor
triad). -/
@[ext]
structure UTT (n : ℕ) where
  flip : Bool
  tMajor : ZMod n
  tMinor : ZMod n

/-- The root motion of a triad of the given mode. -/
def UTT.shift (u : UTT n) (b : Bool) : ZMod n := if b then u.tMinor else u.tMajor

/-- The UTT as a permutation of the triads: `(r, ε) ↦ (r + t_ε, σ ε)` (Hook §1.5). -/
def UTT.toPerm (u : UTT n) : Perm (Triad n) where
  toFun x := (x.1 + u.shift x.2, xor x.2 u.flip)
  invFun y := (y.1 - u.shift (xor y.2 u.flip), xor y.2 u.flip)
  left_inv := by rintro ⟨a, b⟩; simp
  right_inv := by rintro ⟨a, b⟩; simp

@[simp] theorem UTT.toPerm_apply (u : UTT n) (x : Triad n) :
    u.toPerm x = (x.1 + u.shift x.2, xor x.2 u.flip) := rfl

/-- A UTT is determined by its permutation. -/
theorem UTT.toPerm_injective : Function.Injective (UTT.toPerm (n := n)) := by
  intro u v h
  have h0 := congrArg (fun f : Perm (Triad n) => f (0, false)) h
  have h1 := congrArg (fun f : Perm (Triad n) => f (0, true)) h
  simp [UTT.shift] at h0 h1
  ext <;> simp_all

/-- Every UTT commutes with every transposition. -/
theorem UTT.commute_transpose (u : UTT n) (m : ZMod n) :
    transpose m * u.toPerm = u.toPerm * transpose m := by
  refine Equiv.ext ?_
  rintro ⟨a, b⟩
  simp [ChordDuality.transpose_apply]
  ring

/-- **A permutation of the triads commuting with every transposition is a UTT** (Hook,
Thm 1.7 p. 66, (d) ⇒ (b), there for `n = 12`; §5.10 p. 114 for any `n`, stated there). -/
theorem exists_toPerm_eq_of_commute {f : Perm (Triad n)}
    (hf : ∀ m : ZMod n, transpose m * f = f * transpose m) : ∃ u : UTT n, u.toPerm = f := by
  have key : ∀ a b, f (a, b) = ((f (0, b)).1 + a, (f (0, b)).2) := by
    intro a b
    have := congrArg (fun g : Perm (Triad n) => g (0, b)) (hf a)
    simpa [ChordDuality.transpose_apply] using this.symm
  have hmode : (f (0, true)).2 = !(f (0, false)).2 := by
    by_contra hne
    have hsame : (f (0, true)).2 = (f (0, false)).2 := by
      cases h1 : (f (0, true)).2 <;> cases h2 : (f (0, false)).2 <;> simp [h1, h2] at hne ⊢
    have hc : f ((f (0, false)).1 - (f (0, true)).1, true) = f (0, false) := by
      rw [key _ true]
      exact Prod.ext (by simp) hsame
    have := f.injective hc
    simp at this
  refine ⟨⟨(f (0, false)).2, (f (0, false)).1, (f (0, true)).1⟩, ?_⟩
  refine Equiv.ext ?_
  rintro ⟨a, _ | _⟩
  · rw [key a false]
    simp [UTT.shift, add_comm]
  · rw [key a true, hmode]
    simp [UTT.shift, add_comm]

/-- **Hook's group of uniform triadic transformations**: the permutations of the `2 n` triads that
commute with every transposition. -/
def uttGroup (n : ℕ) : Subgroup (Perm (Triad n)) :=
  Subgroup.centralizer (Set.range (transpose (n := n)))

/-- **The permutations commuting with all transpositions are exactly the UTTs** (Hook, Thm 1.7
p. 66 and §1.8 p. 68 for `n = 12`; §5.10 p. 114 for any `n`). -/
theorem mem_uttGroup_iff {f : Perm (Triad n)} : f ∈ uttGroup n ↔ ∃ u : UTT n, u.toPerm = f := by
  rw [uttGroup, Subgroup.mem_centralizer_iff]
  constructor
  · intro h
    exact exists_toPerm_eq_of_commute fun m => h _ ⟨m, rfl⟩
  · rintro ⟨u, rfl⟩ _ ⟨m, rfl⟩
    exact u.commute_transpose m

/-- Commuting with `T 1` alone is enough (Hook, Thm 1.7 p. 66, (c) ⇔ (d)). -/
theorem mem_uttGroup_iff_commute_one [NeZero n] {f : Perm (Triad n)} :
    f ∈ uttGroup n ↔ transpose 1 * f = f * transpose 1 := by
  refine ⟨fun h => (mem_uttGroup_iff.1 h).elim fun u hu => hu ▸ u.commute_transpose 1, ?_⟩
  intro h
  have hpow : ∀ k : ℕ, transpose (k : ZMod n) = transpose 1 ^ k := by
    intro k
    induction k with
    | zero =>
      refine Equiv.ext ?_
      rintro ⟨a, b⟩
      simp [ChordDuality.transpose_apply]
    | succ k ih =>
      rw [pow_succ, ← ih]
      refine Equiv.ext ?_
      rintro ⟨a, b⟩
      simp [ChordDuality.transpose_apply]
      ring
  rw [uttGroup, Subgroup.mem_centralizer_iff]
  rintro _ ⟨m, rfl⟩
  rw [← ZMod.natCast_zmod_val m, hpow]
  exact ((Commute.pow_left h _).eq)

/-- Bool × ZMod n × ZMod n, to count. -/
def UTT.equivProd : UTT n ≃ Bool × ZMod n × ZMod n where
  toFun u := (u.flip, u.tMajor, u.tMinor)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem nat_card_utt [NeZero n] : Nat.card (UTT n) = 2 * n * n := by
  rw [Nat.card_congr UTT.equivProd, Nat.card_prod, Nat.card_prod, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_bool, mul_assoc]

/-- **There are `2 n²` uniform triadic transformations** (Hook, §1.8 p. 68 and Thm 1.13 p. 71 for
`n = 12`: 288; §5.10 p. 114 for any `n`). -/
theorem nat_card_uttGroup [NeZero n] : Nat.card (uttGroup n) = 2 * n * n := by
  have hset : ((uttGroup n : Set (Perm (Triad n)))) = Set.range UTT.toPerm := by
    ext f
    exact mem_uttGroup_iff
  rw [← nat_card_utt, ← Nat.card_range_of_injective UTT.toPerm_injective, ← hset]
  rfl

/-- **288 UTTs on the 12-note clock** (Hook, §1.8 p. 68, Thm 1.13 p. 71). -/
theorem nat_card_uttGroup_twelve : Nat.card (uttGroup 12) = 288 := by
  rw [nat_card_uttGroup]

/-! ### Schritte, Wechsel, and the Riemannian UTTs

In the coordinates of `ChordDuality` (the chord `a + S` or `a - S`) the minor triads are labelled
by a point other than their root: `(a, true)` there is the minor triad on the root `a - c` here,
for a constant `c` (`c = 7` for the 12-note major triad, `ChordDuality.toTriad`). Relabelling one
mode by a constant shift keeps `t₊ + t₋` for every UTT, so Hook's Riemannian condition
`t₋ = -t₊` (§2.1 p. 74) means the same in both. -/

theorem schritt_eq (k : ZMod n) :
    ChordDuality.schritt k = (⟨false, k, -k⟩ : UTT n).toPerm := by
  refine Equiv.ext ?_
  rintro ⟨a, _ | _⟩ <;> simp [UTT.shift, sub_eq_add_neg]

theorem wechsel_eq (k : ZMod n) :
    ChordDuality.wechsel k = (⟨true, k, -k⟩ : UTT n).toPerm := by
  refine Equiv.ext ?_
  rintro ⟨a, _ | _⟩ <;> simp [UTT.shift, sub_eq_add_neg]

/-- **The dual group of `ChordDuality` is the group of Riemannian UTTs** (`t₋ = -t₊`): Hook's
Schritte and Wechsel (§2.1–2.2 p. 74), `n` of each. -/
theorem mem_dualGroup_iff {f : Perm (Triad n)} :
    f ∈ ChordDuality.dualGroup n ↔ ∃ u : UTT n, u.toPerm = f ∧ u.tMinor = -u.tMajor := by
  constructor
  · rintro ⟨g, rfl⟩
    rcases g with k | k
    · exact ⟨⟨false, k, -k⟩, (schritt_eq k).symm, rfl⟩
    · exact ⟨⟨true, k, -k⟩, (wechsel_eq k).symm, rfl⟩
  · rintro ⟨⟨_ | _, t, _⟩, rfl, h⟩ <;> simp only at h <;> subst h
    · rw [← schritt_eq]; exact ChordDuality.schritt_mem_dualGroup t
    · rw [← wechsel_eq]; exact ChordDuality.wechsel_mem_dualGroup t

theorem dualGroup_le_uttGroup : ChordDuality.dualGroup n ≤ uttGroup n := fun f hf => by
  obtain ⟨u, hu, -⟩ := mem_dualGroup_iff.1 hf
  exact mem_uttGroup_iff.2 ⟨u, hu⟩

/-- **The UTTs that also commute with every inversion are the Riemannian ones**, for any chord
shape: the centralizer of the T/I group (`ChordDuality.centralizer_tiGroup`) is made of UTTs with
`t₋ = -t₊`. (Hook states it inside his larger group of 1152 transformations, §5.5 p. 111, for
the 12-note triads.) -/
theorem mem_centralizer_tiGroup_iff {f : Perm (Triad n)} :
    f ∈ Subgroup.centralizer (ChordDuality.tiGroup n : Set (Perm (Triad n))) ↔
      ∃ u : UTT n, u.toPerm = f ∧ u.tMinor = -u.tMajor := by
  rw [ChordDuality.centralizer_tiGroup]
  exact mem_dualGroup_iff

/-! ### The 12-note triads: P, L, R and Hook's examples, in root coordinates -/

/-- Hook's Schritt `k` in root coordinates is the UTT `⟨+, k, −k⟩`. -/
theorem neoSchritt_eq (k : ZMod 12) :
    NeoRiemannian.schritt k = (⟨false, k, -k⟩ : UTT 12).toPerm := by
  refine Equiv.ext ?_
  rintro ⟨a, _ | _⟩ <;> simp [NeoRiemannian.schritt, UTT.shift, sub_eq_add_neg]

/-- Hook's Wechsel `k` in root coordinates is the UTT `⟨−, k, −k⟩`. -/
theorem neoWechsel_eq (k : ZMod 12) :
    NeoRiemannian.wechsel k = (⟨true, k, -k⟩ : UTT 12).toPerm := by
  refine Equiv.ext ?_
  rintro ⟨a, _ | _⟩ <;> simp [NeoRiemannian.wechsel, UTT.shift, sub_eq_add_neg]

/-- `P = ⟨−, 0, 0⟩` (Hook §1.6 p. 64). -/
theorem P_eq : NeoRiemannian.P = (⟨true, 0, 0⟩ : UTT 12).toPerm := by
  rw [NeoRiemannian.P, neoWechsel_eq, neg_zero]

/-- `L = ⟨−, 4, 8⟩` (Hook §1.6 p. 64). -/
theorem L_eq : NeoRiemannian.L = (⟨true, 4, 8⟩ : UTT 12).toPerm := by
  rw [NeoRiemannian.L, neoWechsel_eq]; rfl

/-- `R = ⟨−, 9, 3⟩` (Hook §1.6 p. 64). -/
theorem R_eq : NeoRiemannian.R = (⟨true, 9, 3⟩ : UTT 12).toPerm := by
  rw [NeoRiemannian.R, neoWechsel_eq]; rfl

/-- The same move in every key: "up a fifth, same mode" is `T 7 = ⟨+, 7, 7⟩`, and Hook's
dominant-type move `D = ⟨+, 5, 5⟩` is `T 5` (§1.6 p. 64); both are UTTs. -/
theorem transpose_eq (m : ZMod n) : transpose m = (⟨false, m, m⟩ : UTT n).toPerm := by
  refine Equiv.ext ?_
  rintro ⟨a, _ | _⟩ <;> simp [UTT.shift, ChordDuality.transpose_apply]

/-- The P, L, R group of `NeoRiemannian` (root coordinates) is the group of Riemannian UTTs. -/
theorem mem_plrGroup_iff {f : Perm (Triad 12)} :
    f ∈ NeoRiemannian.plrGroup ↔ ∃ u : UTT 12, u.toPerm = f ∧ u.tMinor = -u.tMajor := by
  rw [NeoRiemannian.mem_plrGroup]
  constructor
  · rintro ⟨g, rfl⟩
    rcases g with k | k
    · exact ⟨⟨false, k, -k⟩, (neoSchritt_eq k).symm, rfl⟩
    · exact ⟨⟨true, k, -k⟩, (neoWechsel_eq k).symm, rfl⟩
  · rintro ⟨⟨_ | _, t, _⟩, rfl, h⟩ <;> simp only at h <;> subst h
    · exact ⟨DihedralGroup.r t, neoSchritt_eq t⟩
    · exact ⟨DihedralGroup.sr t, neoWechsel_eq t⟩

/-! ### The wreath product `ℤ/n ≀ ℤ/2`

Mathlib's regular wreath product `D ≀ᵣ Q` acts on `Λ × Q` for a `D`-set `Λ`
(`RegularWreathProduct.toPerm`). With `D = Λ = ℤ/n` (written multiplicatively) and `Q = ℤ/2`,
`Λ × Q` is the set of triads, and the image is the group of UTTs (Hook §4.16 p. 104 for `n = 12`,
§5.10 p. 114 for any `n`, stated there). -/

/-- The two modes as `ℤ/2`: major is `0`, minor is `1`. -/
def modeEquiv : Bool ≃ Multiplicative (ZMod 2) where
  toFun b := Multiplicative.ofAdd (if b then 1 else 0)
  invFun q := decide (Multiplicative.toAdd q = 1)
  left_inv b := by cases b <;> decide
  right_inv q := by
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective q
    revert x
    decide

/-- The triads as `Λ × Q` for the wreath product's action. -/
def wreathEquiv : Triad n ≃ Multiplicative (ZMod n) × Multiplicative (ZMod 2) :=
  Equiv.prodCongr Multiplicative.ofAdd modeEquiv

/-- `ℤ/n ≀ ℤ/2` acting on the triads. -/
def wreathHom : RegularWreathProduct (Multiplicative (ZMod n)) (Multiplicative (ZMod 2)) →*
    Perm (Triad n) :=
  (wreathEquiv (n := n)).symm.permCongrHom.toMonoidHom.comp
    (RegularWreathProduct.toPerm _ _ (Multiplicative (ZMod n)))

theorem wreathHom_injective [NeZero n] : Function.Injective (wreathHom (n := n)) :=
  fun _ _ h => RegularWreathProduct.toPermInj _ _ (Multiplicative (ZMod n))
    ((wreathEquiv (n := n)).symm.permCongrHom.injective h)

theorem wreathHom_mem_uttGroup
    (w : RegularWreathProduct (Multiplicative (ZMod n)) (Multiplicative (ZMod 2))) :
    wreathHom w ∈ uttGroup n := by
  rw [uttGroup, Subgroup.mem_centralizer_iff]
  rintro _ ⟨m, rfl⟩
  refine Equiv.ext ?_
  rintro ⟨a, b⟩
  simp only [wreathHom, MonoidHom.coe_comp, Function.comp_apply, Perm.mul_apply,
    ChordDuality.transpose_apply]
  change ((wreathEquiv.symm (w • wreathEquiv (a, b))).1 + m, _) =
    wreathEquiv.symm (w • wreathEquiv (a + m, b))
  simp only [wreathEquiv, Equiv.prodCongr_apply, Prod.map, RegularWreathProduct.smul_def,
    Equiv.prodCongr_symm, smul_eq_mul, ofAdd_add, toAdd_mul, toAdd_ofAdd,
    Multiplicative.ofAdd_symm_eq]
  ext
  · ring
  · rfl

theorem nat_card_wreath [NeZero n] :
    Nat.card (RegularWreathProduct (Multiplicative (ZMod n)) (Multiplicative (ZMod 2))) =
      2 * n * n := by
  rw [RegularWreathProduct.card, Nat.card_congr Multiplicative.toAdd,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_zmod]
  ring

theorem range_wreathHom [NeZero n] : (wreathHom (n := n)).range = uttGroup n := by
  refine Subgroup.eq_of_le_of_card_ge ?_ ?_
  · rintro _ ⟨w, rfl⟩
    exact wreathHom_mem_uttGroup w
  · rw [nat_card_uttGroup, ← nat_card_wreath,
      ← Nat.card_congr (MonoidHom.ofInjective wreathHom_injective).toEquiv]

/-- **The UTTs form the wreath product `ℤ/n ≀ ℤ/2`** (Hook §4.16 p. 104 for `n = 12`; §5.10
p. 114 for any `n`, stated there; Fiore and Noll, Thm 5.5.1 p. 43, for `n = 12`). -/
noncomputable def uttGroupEquivWreath [NeZero n] :
    RegularWreathProduct (Multiplicative (ZMod n)) (Multiplicative (ZMod 2)) ≃* uttGroup n :=
  (MonoidHom.ofInjective wreathHom_injective).trans (MulEquiv.subgroupCongr range_wreathHom)

end UniformTriadic
