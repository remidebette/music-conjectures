module

public import MusicConjectures.Paths.SmallTurnLayers

/-!
# Four steps equal to their own opposite, as two permutations

The six neighbours are `±s`, `a`, `b`, `c` and `d`, with `2 a = 2 b = 2 c = 2 d = 0`. The four
reach a layer `H`, and `s` climbs from layer to layer. Going round the cycles of `a` and `b`,
and round those of `c` and `d`, are two permutations of a layer.

* `layers_of`: the layers, for any subgroup `H` seen through `g : H →+ A`.
* **`isHamiltonDecomposableInto_of_rounds`**: a start and a block that the kernel has checked
  give three Hamilton cycles.
-/

@[expose] public section

namespace TurnBlocks

open SimpleGraph

universe v

variable {A : Type v} [AddCommGroup A]

/-- The group cut into the layers `l s + g p`. -/
theorem layers_of [Finite A] {H : Type*} [AddCommGroup H] [Finite H] {g : H →+ A}
    (inj : Function.Injective g) {s : A} (gen : AddSubgroup.zmultiples s ⊔ g.range = ⊤) :
    ∃ n, Nat.card A = n * Nat.card H ∧ (∃ c, n • s = g c) ∧
      Function.Bijective fun z : Fin n × H => z.1.1 • s + g z.2 := by
  let K := g.range
  have cK : Nat.card K = Nat.card H := Nat.card_congr (AddMonoidHom.ofInjective inj).toEquiv.symm
  have all : ∀ y : A ⧸ K, y ∈ AddSubgroup.zmultiples (s : A ⧸ K) := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨_, ⟨k, rfl⟩, q, hq, rfl⟩ := AddSubgroup.mem_sup.1 (gen ▸ AddSubgroup.mem_top x)
    refine ⟨k, ?_⟩
    change k • (s : A ⧸ K) = ((k • s + q : A) : A ⧸ K)
    rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff q).2 hq, add_zero]
    rfl
  have cQ := addOrderOf_eq_card_of_forall_mem_zmultiples all
  have card : Nat.card A = addOrderOf (s : A ⧸ K) * Nat.card H := by
    rw [cQ, ← cK]; exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K
  refine ⟨addOrderOf (s : A ⧸ K), card, ?_, ?_⟩
  · have : ((addOrderOf (s : A ⧸ K) • s : A) : A ⧸ K) = 0 := addOrderOf_nsmul_eq_zero (s : A ⧸ K)
    obtain ⟨c, hc⟩ := (QuotientAddGroup.eq_zero_iff _).1 this
    exact ⟨c, hc.symm⟩
  · refine (Nat.bijective_iff_surjective_and_card _).2
      ⟨fun x => ?_, by rw [card, Nat.card_prod, Nat.card_fin]⟩
    have pos : 0 < addOrderOf (s : A ⧸ K) := addOrderOf_pos _
    obtain ⟨k, hk⟩ := all x
    have e : ((k % addOrderOf (s : A ⧸ K)).toNat : ℤ) = k % addOrderOf (s : A ⧸ K) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hk' : (((k % addOrderOf (s : A ⧸ K)).toNat • s : A) : A ⧸ K) = x := by
      change (k % addOrderOf (s : A ⧸ K)).toNat • (s : A ⧸ K) = x
      rw [← natCast_zsmul, e, mod_addOrderOf_zsmul]
      exact hk
    obtain ⟨p, hp⟩ := QuotientAddGroup.eq.1 hk'
    refine ⟨(⟨(k % addOrderOf (s : A ⧸ K)).toNat, by
      have := Int.emod_lt_of_pos k (b := addOrderOf (s : A ⧸ K)) (by omega)
      omega⟩, p), ?_⟩
    simp only [hp]
    abel

/-- `ρ` goes round the cycles of `α` and `β`. -/
def Rounds {H : Type*} [AddCommGroup H] (ρ : Equiv.Perm H) (α β : H) : Prop :=
  ∀ p, (ρ p = p + α ∧ ρ.symm p = p + β) ∨ (ρ p = p + β ∧ ρ.symm p = p + α)

instance {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] (ρ : Equiv.Perm H) (α β : H) :
    Decidable (Rounds ρ α β) := by unfold Rounds; infer_instance

/-- A permutation of a layer, on the whole group. -/
theorem exists_lift {ι H : Type*} [AddCommGroup H] {g : H →+ A} {f : ι × H → A}
    (bij : Function.Bijective f) (hf : ∀ i p q, f (i, p + q) = f (i, p) + g q) {ρ : Equiv.Perm H}
    {α β : H} (h : Rounds ρ α β) : ∃ Q : Equiv.Perm A, (∀ i p, Q (f (i, p)) = f (i, ρ p)) ∧
      ∀ y, (Q y = y + g α ∧ Q.symm y = y + g β) ∨ (Q y = y + g β ∧ Q.symm y = y + g α) := by
  let E := Equiv.ofBijective f bij
  let Q : Equiv.Perm A := E.symm.trans ((Equiv.prodCongr (Equiv.refl _) ρ).trans E)
  have hQ : ∀ i p, Q (f (i, p)) = f (i, ρ p) := by
    intro i p
    have : E.symm (f (i, p)) = (i, p) := E.symm_apply_eq.2 rfl
    simp only [Q, Equiv.trans_apply, this]
    rfl
  have hQ' : ∀ i p, Q.symm (f (i, p)) = f (i, ρ.symm p) := by
    intro i p
    rw [Equiv.symm_apply_eq, hQ, Equiv.apply_symm_apply]
  refine ⟨Q, hQ, fun y => ?_⟩
  obtain ⟨⟨i, p⟩, rfl⟩ := bij.2 y
  rw [hQ, hQ']
  rcases h p with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, hf, hf]
  exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]

theorem exists_six {q : Fin 3 × Bool → Prop} : (∃ m, q m) ↔ q (0, true) ∨ q (0, false) ∨
    q (1, true) ∨ q (1, false) ∨ q (2, true) ∨ q (2, false) := by
  constructor
  · rintro ⟨⟨i, d⟩, h⟩
    fin_cases i <;> cases d <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h <;>
      simp only [h, true_or, or_true]
  · rintro (h | h | h | h | h | h) <;> exact ⟨_, h⟩

theorem injective_of_nodup {X : Type*} {f : Fin 3 × Bool → X} (h : [f (0, true), f (0, false),
    f (1, true), f (1, false), f (2, true), f (2, false)].Nodup) : Function.Injective f := by
  have mem : ∀ m : Fin 3 × Bool, m ∈ [((0 : Fin 3), true), (0, false), (1, true), (1, false),
    (2, true), (2, false)] := by decide
  exact fun m m' e => List.inj_on_of_nodup_map (f := f)
    (l := [(0, true), (0, false), (1, true), (1, false), (2, true), (2, false)])
    h (mem m) (mem m') e

/-- The first step climbs. -/
def climbFirst : Fin 3 → Bool := ![true, false, false]

/-- The first step changes nothing in a layer, the two others go round. -/
def twoRounds {H : Type*} (ρ ρ' : Equiv.Perm H) : Fin 3 → Equiv.Perm H := ![Equiv.refl _, ρ, ρ']

/-- **Four steps equal to their own opposite**: `T` is a start and a block that the kernel has
checked, for the closing `c`. -/
theorem isHamiltonDecomposableInto_of_rounds [Finite A] {H : Type*} [AddCommGroup H] [Finite H]
    {g : H →+ A} {s : A} {α β γ δ : H} {ρ ρ' : Equiv.Perm H} (h1 : Rounds ρ α β)
    (h2 : Rounds ρ' γ δ) (na : ∀ p : H, p + p = 0) (six : [s, -s, g α, g β, g γ, g δ].Nodup)
    (nz : g α ≠ 0 ∧ g β ≠ 0 ∧ g γ ≠ 0 ∧ g δ ≠ 0) {T : Turn} {c : H} {num : H → ℕ}
    (good : T.Good (twoRounds ρ ρ') climbFirst (Equiv.addRight c) 0 num) (m : ℕ)
    (hs : (T.n + m * T.d) • s = g c)
    (bij : Function.Bijective fun z : Fin (T.n + m * T.d) × H => z.1.1 • s + g z.2) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, g α, g β, g γ, g δ}) 3 := by
  have neg : ∀ p : H, -g p = g p := fun p => by
    rw [← map_neg, neg_eq_of_add_eq_zero_left (na p)]
  have hf : ∀ (i : Fin (T.n + m * T.d)) (p q : H),
      i.1 • s + g (p + q) = i.1 • s + g p + g q := fun i p q => by rw [map_add, add_assoc]
  obtain ⟨Q, q1, q2⟩ := exists_lift bij hf h1
  obtain ⟨Q', q1', q2'⟩ := exists_lift bij hf h2
  let P : Fin 3 → Equiv.Perm A := ![Equiv.addRight s, Q, Q']
  have mv : ∀ y, move P y (0, true) = y + s ∧ move P y (0, false) = y + -s ∧
      move P y (1, true) = Q y ∧ move P y (1, false) = Q.symm y ∧
      move P y (2, true) = Q' y ∧ move P y (2, false) = Q'.symm y := fun y =>
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have s0 : s ≠ 0 := by rintro rfl; simp at six
  refine good.isHamiltonDecomposableInto (P := P) m (fun l p => l • s + g p) bij (fun p => ?_)
    (fun l hl i p => ?_) (fun y y' => ?_) fun y => ?_
  · rw [hs, zero_smul, zero_add, ← map_add, add_comm]; rfl
  · fin_cases i
    · change l • s + g p + s = (l + 1) • s + g p
      rw [succ_nsmul]; abel
    · exact q1 ⟨l, hl⟩ p
    · exact q1' ⟨l, hl⟩ p
  · have h0 : (0 : A) ∉ ({s, g α, g β, g γ, g δ} : Set A) := by
      rintro (h | h | h | h | h)
      exacts [s0 h.symm, nz.1 h.symm, nz.2.1 h.symm, nz.2.2.1 h.symm, nz.2.2.2 h.symm]
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := mv y
    have n1 : ∀ x : A, y - y' = x ↔ y' = y + -x := fun x => by
      rw [sub_eq_iff_eq_add, ← sub_eq_add_neg, eq_sub_iff_add_eq, add_comm, eq_comm]
    have n2 : ∀ x : A, y' - y = x ↔ y' = y + x := fun x => by rw [sub_eq_iff_eq_add, add_comm]
    rw [ColourSwitch.circulantGraph_adj' h0, exists_six, m1, m2, m3, m4, m5, m6]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, n1, n2, neg]
    generalize (y' = y + s) = e1
    generalize (y' = y + -s) = e2
    rcases q2 y with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rcases q2' y with ⟨k3, k4⟩ | ⟨k3, k4⟩ <;>
      rw [k1, k2, k3, k4] <;> clear * - <;> tauto
  · obtain ⟨m1, m2, m3, m4, m5, m6⟩ := mv y
    have six' : [y + s, y + -s, y + g α, y + g β, y + g γ, y + g δ].Nodup :=
      six.map (add_right_injective y)
    refine injective_of_nodup ?_
    rw [m1, m2, m3, m4, m5, m6]
    have w1 : ∀ {x1 x2 x3 x4 x5 x6 : A}, [x1, x2, x3, x4, x5, x6].Nodup →
        [x1, x2, x4, x3, x5, x6].Nodup := fun h =>
      (((List.Perm.swap _ _ _).cons _).cons _).nodup_iff.1 h
    have w2 : ∀ {x1 x2 x3 x4 x5 x6 : A}, [x1, x2, x3, x4, x5, x6].Nodup →
        [x1, x2, x3, x4, x6, x5].Nodup := fun h =>
      (((((List.Perm.swap _ _ _).cons _).cons _).cons _).cons _).nodup_iff.1 h
    rcases q2 y with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rcases q2' y with ⟨k3, k4⟩ | ⟨k3, k4⟩ <;>
      rw [k1, k2, k3, k4]
    exacts [six', w2 six', w1 six', w2 (w1 six')]

/-! ### The three kinds of layer -/

namespace Four

/-- Layers of 8 places. -/
abbrev Eight := ZMod 2 × ZMod 2 × ZMod 2

/-- Layers of 16 places. -/
abbrev Sixteen := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2

/-- `α`, `β`, `γ`, `δ` with `α + β + γ + δ = 0`: round `α` and `β`. -/
def sumOne : Equiv.Perm Eight where
  toFun p := p + if p.1 + p.2.1 = 0 then (1, 0, 0) else (0, 1, 0)
  invFun p := p + if p.1 + p.2.1 = 0 then (0, 1, 0) else (1, 0, 0)
  left_inv := by decide
  right_inv := by decide

/-- The same, round `γ` and `δ`. -/
def sumTwo : Equiv.Perm Eight where
  toFun p := p + if p.2.2 = 0 then (0, 0, 1) else (1, 1, 1)
  invFun p := p + if p.2.2 = 0 then (1, 1, 1) else (0, 0, 1)
  left_inv := by decide
  right_inv := by decide

/-- `α + β = δ`: round `α` and `β`. -/
def pairOne : Equiv.Perm Eight := sumOne

/-- The same, round `γ` and `δ`. -/
def pairTwo : Equiv.Perm Eight where
  toFun p := p + if p.2.1 + p.2.2 = 0 then (0, 0, 1) else (1, 1, 0)
  invFun p := p + if p.2.1 + p.2.2 = 0 then (1, 1, 0) else (0, 0, 1)
  left_inv := by decide
  right_inv := by decide

/-- No relation between `α`, `β`, `γ`, `δ`: round `α` and `β`. -/
def freeOne : Equiv.Perm Sixteen where
  toFun p := p + if p.1 + p.2.1 = 0 then (1, 0, 0, 0) else (0, 1, 0, 0)
  invFun p := p + if p.1 + p.2.1 = 0 then (0, 1, 0, 0) else (1, 0, 0, 0)
  left_inv := by decide
  right_inv := by decide

/-- The same, round `γ` and `δ`. -/
def freeTwo : Equiv.Perm Sixteen where
  toFun p := p + if p.2.2.1 + p.2.2.2 = 0 then (0, 0, 1, 0) else (0, 0, 0, 1)
  invFun p := p + if p.2.2.1 + p.2.2.2 = 0 then (0, 0, 0, 1) else (0, 0, 1, 0)
  left_inv := by decide
  right_inv := by decide

/-- The number of a place. -/
def sumRank (p : Eight) : ℕ := p.1.val + 2 * p.2.1.val + 4 * p.2.2.val

/-- The number of a place. -/
def pairRank (p : Eight) : ℕ := sumRank p

/-- The number of a place. -/
def freeRank (p : Sixteen) : ℕ := p.1.val + 2 * p.2.1.val + 4 * p.2.2.1.val + 8 * p.2.2.2.val

end Four

end TurnBlocks
