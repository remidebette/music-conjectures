module

public import MusicConjectures.Paths.BackbiteExchange

/-!
# Paths made of blocks, and a checker for the step on the number of joints

`CrossingProperty.backbiteLinked_of_step` leaves one step: a Hamiltonian path with `J` joints
relative to a loop `D` is to be linked to one with fewer. Such a path is made of `J + 1` **blocks**,
stretches of `D` of any length. This file defines a small checker for certificates of that step, and proves
it right (`Blocks.check_sound`); the certificates for given `J` are in other files.

**What is written.** Block `s` has two sides, `2 s` (its first vertex) and `2 s + 1` (its last one). A path is
a list of sides: the item `2 s` reads the block `s` forwards, `2 s + 1` reads it backwards, so an item is the
side where the block is entered. A state holds edges between sides (of the loop or of the graph), the blocks known
to have one vertex, the path we start from, and the longest stretch of `D` in it.

**What a certificate does.** `d` gives a chain of paths, each with at most `J - 2` steps that are not steps of
the next one, so they are linked (`CrossingProperty.linked_of_joints_steps_le`), down to a path with fewer
joints, or with as many and a longer stretch of `D`. `x` names a path; the
crossing property gives it a crossing, and there is one case for each place of the cut (between two
blocks, or inside one, which is then cut in two). `r` and `l` set apart the last or the first vertex of a block.
-/

@[expose] public section

namespace Backbite

open List SimpleGraph HamCycles

namespace Blocks

/-! ### The checker -/

/-- The other side of the same block. -/
def opp (a : ℕ) : ℕ := if a % 2 = 0 then a + 1 else a - 1

/-- What is known: the number of blocks, edges between sides (`true` for an edge of the loop), the
blocks of one vertex, the path, and the longest stretch in it. -/
structure State where
  /-- number of blocks -/
  m : ℕ
  /-- edges between sides -/
  edges : List (ℕ × ℕ × Bool)
  /-- blocks of one vertex -/
  single : List ℕ
  /-- the path -/
  path : List ℕ
  /-- its longest stretch (empty if not used) -/
  long : List ℕ

/-- The two sides of a block of one vertex are the same. -/
def State.norm (st : State) (a : ℕ) : ℕ :=
  bif st.single.any (Nat.beq (a / 2)) then a / 2 * 2 else a

/-- The sides `a` and `b` are known to be joined, by an edge of the loop if `d`. -/
def State.has (st : State) (d : Bool) (a b : ℕ) : Bool :=
  st.edges.any fun e => (e.2.2 || !d) &&
    ((Nat.beq (st.norm e.1) (st.norm a) && Nat.beq (st.norm e.2.1) (st.norm b)) ||
      (Nat.beq (st.norm e.1) (st.norm b) && Nat.beq (st.norm e.2.1) (st.norm a)))

/-- The number of steps between blocks that fail a test. -/
def count (f : ℕ → ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l => (if f (opp a) b then 0 else 1) + count f (b :: l)

/-- The step from side `a` to side `b` is a step of the path `F`. -/
def State.stepOf (st : State) : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => false
  | [_], _, _ => false
  | c :: d :: F, a, b =>
    (Nat.beq (st.norm (opp c)) (st.norm a) && Nat.beq (st.norm d) (st.norm b)) ||
      (Nat.beq (st.norm (opp c)) (st.norm b) && Nat.beq (st.norm d) (st.norm a)) ||
        st.stepOf (d :: F) a b

/-- `F` goes once through each of the `m` blocks. -/
def once (m : ℕ) (F : List ℕ) : Bool :=
  Nat.beq F.length m && (range m).all fun s => F.any fun a => Nat.beq (a / 2) s

theorem once_iff {m : ℕ} {F : List ℕ} : once m F = true ↔ (F.map (· / 2)).Perm (range m) := by
  simp only [once, Bool.and_eq_true, Nat.beq_eq, all_eq_true, any_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    refine ((nodup_range.subperm fun s hs => ?_).perm_of_length_le (by simp [h1])).symm
    obtain ⟨a, ha, h⟩ := h2 s hs
    exact mem_map.mpr ⟨a, ha, h⟩
  · intro h
    refine ⟨by simpa using h.length_eq, fun s hs => ?_⟩
    obtain ⟨a, ha, h⟩ := mem_map.mp (h.mem_iff.mpr hs)
    exact ⟨a, ha, h⟩

/-- `F` goes once through every block, along known edges. -/
def State.valid (st : State) (F : List ℕ) : Bool :=
  once st.m F && Nat.beq (count (st.has false) F) 0

/-- The stretch `A` is followed in `F` by an edge of the loop. -/
def State.grows (st : State) (A : List ℕ) : List ℕ → Bool
  | [] => false
  | a :: F => (A.isPrefixOf (a :: F) && match A.getLast?, ((a :: F).drop A.length).head? with
      | some u, some v => st.has true (opp u) v
      | _, _ => false) || st.grows A F

/-- A path read backwards. -/
def rev (F : List ℕ) : List ℕ := (F.map opp).reverse

/-- The longest stretch has grown in `F`, at one of its ends, in one of the two directions. -/
def State.grown (st : State) (F : List ℕ) : Bool :=
  !st.long.isEmpty &&
    ((st.grows (st.long.map st.norm) (F.map st.norm) ||
      st.grows ((rev st.long).map st.norm) (F.map st.norm)) ||
    (st.grows (st.long.map st.norm) ((rev F).map st.norm) ||
      st.grows ((rev st.long).map st.norm) ((rev F).map st.norm)))

/-- The new names of the sides when the block `s` is cut: its last side goes to the new block. -/
def ren (s m a : ℕ) : ℕ := if a = 2 * s + 1 then 2 * m + 1 else a

/-- The new items of a path when the block `s` is cut. -/
def cutItem (s m a : ℕ) : List ℕ :=
  if a = 2 * s then [2 * s, 2 * m] else if a = 2 * s + 1 then [2 * m + 1, 2 * s + 1] else [a]

/-- All the sides written are sides of blocks. -/
def State.wf (st : State) : Bool :=
  st.edges.all (fun e => e.1 / 2 < st.m && e.2.1 / 2 < st.m) &&
    (st.long.all (· / 2 < st.m) && st.single.all (· < st.m))

/-- The block `s` is cut in two. -/
def State.split (st : State) (s : ℕ) : State where
  m := st.m + 1
  edges := (2 * s + 1, 2 * st.m, true) ::
    st.edges.map fun e => (ren s st.m e.1, ren s st.m e.2.1, e.2.2)
  single := st.single
  path := st.path.flatMap (cutItem s st.m)
  long := st.long.flatMap (cutItem s st.m)

/-- The crossing of the path `F` that cuts it between `F₁` and `F₂`. -/
def State.cross (st : State) (F₁ F₂ : List ℕ) : State :=
  { st with edges := (F₁.headD 0, F₂.headD 0, false) ::
      (opp (F₂.getLastD 0), opp (F₁.getLastD 0), false) :: st.edges }

/-- The states after the crossing of `F`: a cut between two blocks. -/
def State.cuts (st : State) (F : List ℕ) : List State :=
  (range (F.length - 1)).map fun i => st.cross (F.take (i + 1)) (F.drop (i + 1))

/-- The states after the crossing of `F`: a cut inside a block. -/
def State.blockCuts (st : State) (F : List ℕ) : List State :=
  (range F.length).flatMap fun i =>
    let a := F.getD i 0
    if st.single.contains (a / 2) then [] else
      let C := cutItem (a / 2) st.m a
      [(st.split (a / 2)).cross ((F.take i).flatMap (cutItem (a / 2) st.m) ++ C.take 1)
        (C.drop 1 ++ (F.drop (i + 1)).flatMap (cutItem (a / 2) st.m))]

/-- One more block of one vertex. -/
def State.one (st : State) (s : ℕ) : State := { st with single := s :: st.single }

/-- Certificates (see the head of the file). -/
inductive Cert where
  /-- a chain of paths to a better one -/
  | d (c : List (List ℕ))
  /-- the crossing of a path -/
  | x (F : List ℕ) (cs : List Cert)
  /-- the last vertex of a block set apart -/
  | r (s : ℕ) (c₁ c₂ : Cert)
  /-- the first vertex of a block set apart -/
  | l (s : ℕ) (c₁ c₂ : Cert)

/-- The chain of paths `c` starts at `F` and ends at a better path. -/
def State.chain (st : State) (J : ℕ) : List ℕ → List (List ℕ) → Bool
  | F, [] => count (st.has true) F < J || (count (st.has true) F ≤ J && st.grown F)
  | F, F' :: c => st.valid F' && (count (st.stepOf F') F ≤ J - 2 && st.chain J F' c)

mutual
/-- The certificate shows that the path of the state is linked to a better one. -/
def check (J : ℕ) : State → Cert → Bool
  | st, .d c => st.chain J st.path c
  | st, .x F cs => st.wf && (st.valid F && checkAll J (st.cuts F ++ st.blockCuts F) cs)
  | st, .r s c₁ c₂ => (st.wf && decide (s < st.m)) &&
      (check J (st.one s) c₁ && check J ((st.split s).one st.m) c₂)
  | st, .l s c₁ c₂ => (st.wf && decide (s < st.m)) &&
      (check J (st.one s) c₁ && check J ((st.split s).one s) c₂)
/-- One certificate for each state. -/
def checkAll (J : ℕ) : List State → List Cert → Bool
  | [], _ => true
  | _ :: _, [] => false
  | st :: sts, c :: cs => check J st c && checkAll J sts cs
end

/-! ### What the sides stand for -/

variable {V : Type*} {G D S : SimpleGraph V}

/-- The block entered at the side `a`, read from there. -/
def rd (σ : ℕ → List V) (a : ℕ) : List V := if a % 2 = 0 then σ (a / 2) else (σ (a / 2)).reverse

/-- The path written `F`. -/
def flat (σ : ℕ → List V) (F : List ℕ) : List V := F.flatMap (rd σ)

/-- The vertex at the side `a`. -/
def ent (σ : ℕ → List V) (a : ℕ) : Option V := (rd σ a).head?

theorem opp_div (a : ℕ) : opp a / 2 = a / 2 := by unfold opp; split <;> omega

theorem opp_opp (a : ℕ) : opp (opp a) = a := by unfold opp; split <;> split <;> omega

theorem rd_opp (σ : ℕ → List V) (a : ℕ) : rd σ (opp a) = (rd σ a).reverse := by
  unfold rd
  rw [opp_div]
  by_cases h : a % 2 = 0
  · rw [ite_eq_right (by unfold opp; split <;> omega), ite_eq_left h]
  · rw [ite_eq_left (by unfold opp; split <;> omega), ite_eq_right h, reverse_reverse]

theorem getLast?_rd (σ : ℕ → List V) (a : ℕ) : (rd σ a).getLast? = ent σ (opp a) := by
  rw [ent, rd_opp, head?_reverse]

theorem flat_cons (σ : ℕ → List V) (a : ℕ) (F : List ℕ) : flat σ (a :: F) = rd σ a ++ flat σ F := rfl

theorem flat_append (σ : ℕ → List V) (F F' : List ℕ) :
    flat σ (F ++ F') = flat σ F ++ flat σ F' := by simp [flat]

theorem flat_rev (σ : ℕ → List V) (F : List ℕ) : flat σ (rev F) = (flat σ F).reverse := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    have : rev (a :: F) = rev F ++ [opp a] := by simp [rev]
    rw [this, flat_append, ih]
    simp [flat, rd_opp]

theorem rd_ne_nil {σ : ℕ → List V} {a : ℕ} : rd σ a ≠ [] ↔ σ (a / 2) ≠ [] := by
  unfold rd; split <;> simp

theorem isChain_rd {σ : ℕ → List V} {a : ℕ} (h : (σ (a / 2)).IsChain S.Adj) :
    (rd σ a).IsChain S.Adj := by
  unfold rd; split
  · exact h
  · exact isChain_reverse.mpr (h.imp fun _ _ h => h.symm)

theorem exists_ent {σ : ℕ → List V} {a : ℕ} (h : σ (a / 2) ≠ []) : ∃ u, ent σ a = some u :=
  exists_head (rd_ne_nil.mpr h)

theorem head?_flat {σ : ℕ → List V} {a : ℕ} {F : List ℕ} (h : σ (a / 2) ≠ []) :
    (flat σ (a :: F)).head? = ent σ a := by
  obtain ⟨u, hu⟩ := exists_ent (σ := σ) h
  rw [flat_cons, head?_append, ← ent, hu]; rfl

theorem getLast?_flat {σ : ℕ → List V} {a : ℕ} {F : List ℕ} (h : σ (a / 2) ≠ []) :
    (flat σ (F ++ [a])).getLast? = ent σ (opp a) := by
  obtain ⟨u, hu⟩ := exists_ent (σ := σ) (a := opp a) (by rwa [opp_div])
  have : flat σ [a] = rd σ a := by simp [flat]
  rw [flat_append, this, getLast?_append, getLast?_rd, hu]; rfl

/-- A path of blocks has at most as many joints as steps between blocks that fail the test. -/
theorem joints_flat_le {σ : ℕ → List V} {f : ℕ → ℕ → Bool} : ∀ {F : List ℕ},
    (∀ a ∈ F, σ (a / 2) ≠ [] ∧ (σ (a / 2)).IsChain S.Adj) →
    (∀ a b, f a b = true → ∀ u v, ent σ a = some u → ent σ b = some v → S.Adj u v) →
    joints S (flat σ F) ≤ count f F
  | [], _, _ => by simp [flat, joints, count]
  | [a], h, _ => by
    have := joints_eq_zero.mpr (isChain_rd (h a (by simp)).2)
    simp [flat, count, this]
  | a :: b :: F, h, hf => by
    have ih := joints_flat_le (F := b :: F) (fun c hc => h c (by simp [hc])) hf
    have ha := h a (by simp)
    have hb := h b (by simp)
    obtain ⟨u, hu⟩ := exists_ent (σ := σ) (a := opp a) (by rw [opp_div]; exact ha.1)
    obtain ⟨v, hv⟩ := exists_ent (σ := σ) (a := b) hb.1
    rw [flat_cons, joints_append (a := u) (b := v) (by rw [getLast?_rd, hu])
      (by rw [head?_flat hb.1, hv]), joints_eq_zero.mpr (isChain_rd ha.2), count]
    have : off S u v ≤ if f (opp a) b = true then 0 else 1 := by
      split
      · next hab => rw [off_eq_zero.mpr (hf _ _ hab u v hu hv)]
      · unfold off; split <;> omega
    omega

/-- The blocks `σ` are as the state says; the path reads `l`, the longest stretch has `t` vertices. -/
structure Model (G D : SimpleGraph V) (st : State) (σ : ℕ → List V) (l : List V) (t : ℕ) :
    Prop where
  ne : ∀ s < st.m, σ s ≠ []
  chain : ∀ s < st.m, (σ s).IsChain D.Adj
  edge : ∀ e ∈ st.edges, ∃ u v, ent σ e.1 = some u ∧ ent σ e.2.1 = some v ∧ G.Adj u v ∧
    (e.2.2 = true → D.Adj u v)
  one : ∀ s ∈ st.single, ∃ v, σ s = [v]
  perm : (st.path.map (· / 2)).Perm (range st.m)
  path : flat σ st.path = l
  long : st.long ≠ [] → (flat σ st.long).IsChain D.Adj ∧ (flat σ st.long).length = t

namespace Model

variable {st : State} {σ : ℕ → List V} {l : List V} {t : ℕ}

theorem rd_norm (M : Model G D st σ l t) (a : ℕ) : rd σ (st.norm a) = rd σ a := by
  unfold State.norm
  cases h : st.single.any (Nat.beq (a / 2))
  · rfl
  · obtain ⟨v, hv⟩ := M.one (a / 2) (by
      obtain ⟨s, hs, h⟩ := any_eq_true.mp h
      rwa [Nat.eq_of_beq_eq_true h])
    have h2 : a / 2 * 2 / 2 = a / 2 := by omega
    simp [rd, hv]

theorem ent_eq (M : Model G D st σ l t) {a b : ℕ} (h : st.norm a = st.norm b) :
    ent σ a = ent σ b := by
  rw [ent, ent, ← M.rd_norm a, h, M.rd_norm]

theorem adj_of_has (M : Model G D st σ l t) {d : Bool} {a b : ℕ} (h : st.has d a b = true)
    {u v : V} (hu : ent σ a = some u) (hv : ent σ b = some v) :
    G.Adj u v ∧ (d = true → D.Adj u v) := by
  simp only [State.has, any_eq_true, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
  obtain ⟨e, he, hd, h⟩ := h
  obtain ⟨u', v', hu', hv', hG, hD⟩ := M.edge e he
  have hd' : d = true → e.2.2 = true := by rintro rfl; simpa using hd
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 := M.ent_eq h1
    have e2 := M.ent_eq h2
    obtain rfl : u' = u := by rw [hu', hu] at e1; exact Option.some.inj e1
    obtain rfl : v' = v := by rw [hv', hv] at e2; exact Option.some.inj e2
    exact ⟨hG, fun h => hD (hd' h)⟩
  · have e1 := M.ent_eq h1
    have e2 := M.ent_eq h2
    obtain rfl : u' = v := by rw [hu', hv] at e1; exact Option.some.inj e1
    obtain rfl : v' = u := by rw [hv', hu] at e2; exact Option.some.inj e2
    exact ⟨hG.symm, fun h => (hD (hd' h)).symm⟩

theorem flat_perm {F F' : List ℕ} (h : (F.map (· / 2)).Perm (F'.map (· / 2))) :
    (flat σ F).Perm (flat σ F') := by
  have key : ∀ F : List ℕ, (flat σ F).Perm ((F.map (· / 2)).flatMap σ) := by
    intro F
    induction F with
    | nil => exact .refl _
    | cons a F ih =>
      rw [flat_cons, map_cons, flatMap_cons]
      refine Perm.append ?_ ih
      unfold rd; split
      · exact .refl _
      · exact reverse_perm _
  exact (key F).trans ((h.flatMap_right σ).trans (key F').symm)

theorem lt_of_valid {F : List ℕ} (h : st.valid F = true) {a : ℕ} (ha : a ∈ F) : a / 2 < st.m := by
  simp only [State.valid, Bool.and_eq_true, once_iff] at h
  simpa using h.1.mem_iff.mp (mem_map_of_mem ha)

theorem isHamPath (M : Model G D st σ l t) (hDG : D ≤ G) (hl : IsHamPath G l) {F : List ℕ}
    (h : st.valid F = true) : IsHamPath G (flat σ F) := by
  have hlt := fun a (ha : a ∈ F) => lt_of_valid h ha
  simp only [State.valid, Bool.and_eq_true, once_iff, Nat.beq_eq] at h
  have hp : (flat σ F).Perm l := by
    have := flat_perm (σ := σ) (h.1.trans M.perm.symm)
    rwa [M.path] at this
  refine ⟨hp.nodup_iff.mpr hl.1, fun v => hp.mem_iff.mpr (hl.2.1 v), joints_eq_zero.mp ?_⟩
  have := joints_flat_le (S := G) (σ := σ) (f := st.has false) (F := F)
    (fun a ha => ⟨M.ne _ (hlt a ha), (M.chain _ (hlt a ha)).imp fun _ _ h => hDG h⟩)
    (fun a b hab u v hu hv => (M.adj_of_has hab hu hv).1)
  omega

/-- A step between two blocks of a path is a step of that path. -/
theorem infix_of_stepOf (M : Model G D st σ l t) : ∀ {F : List ℕ}, (∀ a ∈ F, a / 2 < st.m) →
    ∀ {a b : ℕ}, st.stepOf F a b = true → ∀ {u v : V}, ent σ a = some u → ent σ b = some v →
      [u, v] <:+: flat σ F ∨ [v, u] <:+: flat σ F
  | [], _, _, _, h, _, _, _, _ => by simp [State.stepOf] at h
  | [_], _, _, _, h, _, _, _, _ => by simp [State.stepOf] at h
  | c :: d :: F, hF, a, b, h, u, v, hu, hv => by
    have hc := M.ne _ (hF c (by simp))
    have hd := M.ne _ (hF d (by simp))
    have key : ∀ {u v : V}, ent σ (opp c) = some u → ent σ d = some v →
        [u, v] <:+: flat σ (c :: d :: F) := by
      intro u v hu hv
      have h1 : (rd σ c).getLast? = some u := by rw [getLast?_rd, hu]
      have h2 : (flat σ (d :: F)).head? = some v := by rw [head?_flat hd, hv]
      obtain ⟨X, hX⟩ := getLast?_eq_some_iff.mp h1
      obtain ⟨Y, hY⟩ := head?_eq_some_iff.mp h2
      exact ⟨X, Y, by rw [flat_cons, hX, hY]; simp⟩
    simp only [State.stepOf, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
    rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | h
    · exact Or.inl (key (by rw [M.ent_eq h1, hu]) (by rw [M.ent_eq h2, hv]))
    · exact Or.inr (key (by rw [M.ent_eq h1, hv]) (by rw [M.ent_eq h2, hu]))
    · rcases M.infix_of_stepOf (fun a ha => hF a (by simp [ha])) h hu hv with h | h
      · exact Or.inl (h.trans ⟨rd σ c, [], by simp [flat_cons]⟩)
      · exact Or.inr (h.trans ⟨rd σ c, [], by simp [flat_cons]⟩)

/-- A block is a piece of every path through all the blocks, or its reverse is. -/
theorem isChain_steps {F : List ℕ} (hnd : (flat σ F).Nodup) {a : ℕ} (ha : a ∈ F) :
    (σ (a / 2)).IsChain (steps (flat σ F)).Adj := by
  obtain ⟨X, Y, rfl⟩ := append_of_mem ha
  have h : rd σ a <:+: flat σ (X ++ a :: Y) := ⟨flat σ X, flat σ Y, by
    rw [flat_append, flat_cons]; simp⟩
  have h1 := joints_eq_zero.mp (joints_steps_of_infix hnd h)
  unfold rd at h1
  split at h1
  · exact h1
  · exact (isChain_reverse.mp h1).imp fun _ _ h => SimpleGraph.Adj.symm h

/-- Two paths of blocks that differ by few steps are linked. -/
theorem linked (M : Model G D st σ l t) (hDG : D ≤ G) (hG : CrossingProperty G)
    (hl : IsHamPath G l) {k : ℕ} (hk : LoopsLinked G (k + 1)) {F F' : List ℕ}
    (hF : IsHamPath G (flat σ F)) (h : ∀ a ∈ F, a / 2 < st.m) (h' : st.valid F' = true)
    (hc : count (st.stepOf F') F ≤ k) : Linked G (flat σ F) (flat σ F') := by
  have hF' := M.isHamPath hDG hl h'
  refine hG.linked_of_joints_steps_le hk hF hF' (le_trans (joints_flat_le (fun a ha => ?_) ?_) hc)
  · have ha' := h a ha
    refine ⟨M.ne _ ha', ?_⟩
    have : a / 2 ∈ F'.map (· / 2) := by
      simp only [State.valid, Bool.and_eq_true, once_iff] at h'
      exact h'.1.mem_iff.mpr (by simpa using ha')
    obtain ⟨b, hb, hab⟩ := mem_map.mp this
    have := isChain_steps hF'.1 hb
    rwa [show b / 2 = a / 2 from hab] at this
  · intro a b hab u v hu hv
    rcases M.infix_of_stepOf (fun a ha => lt_of_valid h' ha) hab hu hv with h | h
    · exact (SimpleGraph.fromRel_adj _ _ _).mpr
        ⟨by simpa using h.sublist.nodup hF'.1, Or.inl h⟩
    · exact (SimpleGraph.fromRel_adj _ _ _).mpr
        ⟨by simpa [eq_comm] using h.sublist.nodup hF'.1, Or.inr h⟩

end Model

/-- The path `l` is linked to one with fewer than `J` joints, or to one with at most `J` and a stretch
of `D` of more than `t` vertices. -/
def Better (G D : SimpleGraph V) (J : ℕ) (l : List V) (t : ℕ) : Prop :=
  ∃ l', Linked G l l' ∧ (joints D l' < J ∨
    joints D l' ≤ J ∧ ∃ T, T <:+: l' ∧ T.IsChain D.Adj ∧ t < T.length)

namespace Model

variable {st : State} {σ : ℕ → List V} {l : List V} {t : ℕ}

theorem norm_div (st : State) (a : ℕ) : st.norm a / 2 = a / 2 := by
  unfold State.norm; cases st.single.any _ <;> simp

theorem flat_norm (M : Model G D st σ l t) (F : List ℕ) : flat σ (F.map st.norm) = flat σ F := by
  induction F with
  | nil => rfl
  | cons a F ih => rw [map_cons, flat_cons, flat_cons, ih, M.rd_norm]

theorem of_grows (M : Model G D st σ l t) {A : List ℕ} (hA : (flat σ A).IsChain D.Adj) :
    ∀ {F : List ℕ}, (∀ a ∈ F, a / 2 < st.m) → st.grows A F = true →
      ∃ T, T <:+: flat σ F ∧ T.IsChain D.Adj ∧ (flat σ A).length < T.length
  | [], _, h => by simp [State.grows] at h
  | a :: F, hF, h => by
    rw [State.grows, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | h
    · obtain ⟨R, hR⟩ := isPrefixOf_iff_prefix.mp h1
      rw [← hR, drop_left] at h2
      split at h2
      · next u v hu hv =>
        obtain ⟨A', rfl⟩ := getLast?_eq_some_iff.mp hu
        obtain ⟨R', rfl⟩ := head?_eq_some_iff.mp hv
        have hum : u / 2 < st.m := hF u (by rw [← hR]; simp)
        have hvm : v / 2 < st.m := hF v (by rw [← hR]; simp)
        obtain ⟨x, hx⟩ := exists_ent (σ := σ) (a := opp u) (by rw [opp_div]; exact M.ne _ hum)
        obtain ⟨y, hy⟩ := exists_ent (σ := σ) (a := v) (M.ne _ hvm)
        have hxy := (M.adj_of_has h2 hx hy).2 rfl
        obtain ⟨Y, hY⟩ := head?_eq_some_iff.mp hy
        refine ⟨flat σ (A' ++ [u]) ++ [y], ⟨[], Y ++ flat σ R', ?_⟩, ?_, by simp⟩
        · rw [← hR, flat_append _ (A' ++ [u]), flat_cons, hY]; simp
        · refine isChain_append.mpr ⟨hA, by simp, fun b hb c hc => ?_⟩
          rw [getLast?_flat (M.ne _ hum), hx] at hb
          obtain rfl : x = b := by simpa using hb
          obtain rfl : y = c := by simpa using hc
          exact hxy
      · simp at h2
    · obtain ⟨T, hT, h2, h3⟩ := M.of_grows hA (fun a ha => hF a (by simp [ha])) h
      exact ⟨T, hT.trans ⟨rd σ a, [], by simp [flat_cons]⟩, h2, h3⟩

theorem of_grown (M : Model G D st σ l t) {F : List ℕ} (hF : ∀ a ∈ F, a / 2 < st.m)
    (h : st.grown F = true) : ∃ T, T <:+: flat σ F ∧ T.IsChain D.Adj ∧ t < T.length := by
  simp only [State.grown, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    isEmpty_eq_false_iff] at h
  obtain ⟨h0, h⟩ := h
  obtain ⟨hc, ht⟩ := M.long h0
  have hc' : (flat σ (rev st.long)).IsChain D.Adj := by
    rw [flat_rev]; exact isChain_reverse.mpr (hc.imp fun _ _ h => h.symm)
  have ht' : (flat σ (rev st.long)).length = t := by rw [flat_rev, length_reverse, ht]
  have hn : ∀ a ∈ F.map st.norm, a / 2 < st.m := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
    rw [norm_div]; exact hF b hb
  have hn' : ∀ a ∈ (rev F).map st.norm, a / 2 < st.m := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
    obtain ⟨c, hc, rfl⟩ := mem_map.mp (mem_reverse.mp hb)
    rw [norm_div, opp_div]; exact hF c hc
  have back : ∀ {T : List V}, T <:+: flat σ (rev F) → T.IsChain D.Adj → t < T.length →
      ∃ T, T <:+: flat σ F ∧ T.IsChain D.Adj ∧ t < T.length := by
    intro T h1 h2 h3
    refine ⟨T.reverse, ?_, isChain_reverse.mpr (h2.imp fun _ _ h => h.symm), by simpa using h3⟩
    have := reverse_infix.mpr h1
    rwa [flat_rev, reverse_reverse] at this
  rcases h with (h | h) | (h | h)
  · have := M.of_grows (by rwa [M.flat_norm]) hn h
    rwa [M.flat_norm, M.flat_norm, ht] at this
  · have := M.of_grows (by rwa [M.flat_norm]) hn h
    rwa [M.flat_norm, M.flat_norm, ht'] at this
  · have := M.of_grows (by rwa [M.flat_norm]) hn' h
    rw [M.flat_norm, M.flat_norm, ht] at this
    obtain ⟨T, h1, h2, h3⟩ := this
    exact back h1 h2 h3
  · have := M.of_grows (by rwa [M.flat_norm]) hn' h
    rw [M.flat_norm, M.flat_norm, ht'] at this
    obtain ⟨T, h1, h2, h3⟩ := this
    exact back h1 h2 h3

theorem of_chain (M : Model G D st σ l t) (hDG : D ≤ G) (hG : CrossingProperty G)
    (hl : IsHamPath G l) {k : ℕ} (hk : LoopsLinked G (k + 1)) : ∀ {c : List (List ℕ)} {F : List ℕ},
    Linked G l (flat σ F) → (∀ a ∈ F, a / 2 < st.m) → st.chain (k + 2) F c = true →
      Better G D (k + 2) l t
  | [], F, h, hF, hc => by
    have hj := joints_flat_le (S := D) (σ := σ) (f := st.has true) (F := F)
      (fun a ha => ⟨M.ne _ (hF a ha), M.chain _ (hF a ha)⟩)
      (fun a b hab u v hu hv => (M.adj_of_has hab hu hv).2 rfl)
    simp only [State.chain, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with hc | ⟨hc, hg⟩
    · exact ⟨_, h, Or.inl (by omega)⟩
    · exact ⟨_, h, Or.inr ⟨by omega, M.of_grown hF hg⟩⟩
  | F' :: c, F, h, hF, hc => by
    simp only [State.chain, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨h1, h2, h3⟩ := hc
    exact M.of_chain hDG hG hl hk
      (h.trans (M.linked hDG hG hl hk (h.isHamPath hl) hF h1 (by omega)))
      (fun a ha => lt_of_valid h1 ha) h3

/-! ### Cutting a block -/

/-- The blocks after `s` is cut in `p` and `q`, `q` being the new block `m`. -/
def cutAt (σ : ℕ → List V) (s m : ℕ) (p q : List V) : ℕ → List V :=
  fun x => if x = s then p else if x = m then q else σ x

theorem flat_cutItem {s m a : ℕ} {p q : List V} (hs : s < m) (ha : a / 2 < m)
    (h : σ s = p ++ q) : flat (cutAt σ s m p q) (cutItem s m a) = rd σ a := by
  have e1 : (2 * s + 1) / 2 = s := by omega
  have e2 : (2 * m + 1) / 2 = m := by omega
  have e3 : (2 * s + 1) % 2 = 1 := by omega
  have e4 : (2 * m + 1) % 2 = 1 := by omega
  have e5 : m ≠ s := by omega
  unfold cutItem
  split
  · next h1 => subst h1; simp [flat, rd, cutAt, h, e5]
  · split
    · next h1 => subst h1; simp [flat, rd, cutAt, h, e1, e2, e3, e4, e5]
    · have : a / 2 ≠ s := by omega
      have : a / 2 ≠ m := by omega
      simp [flat, rd, cutAt, *]

theorem flat_cut {s m : ℕ} {p q : List V} (hs : s < m) (h : σ s = p ++ q) {F : List ℕ}
    (hF : ∀ a ∈ F, a / 2 < m) :
    flat (cutAt σ s m p q) (F.flatMap (cutItem s m)) = flat σ F := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    rw [flatMap_cons, flat_append, flat_cutItem hs (hF a (by simp)) h,
      ih fun b hb => hF b (by simp [hb]), flat_cons]

theorem ent_ren {s m a : ℕ} {p q : List V} (hs : s < m) (ha : a / 2 < m) (h : σ s = p ++ q)
    (hp : p ≠ []) (hq : q ≠ []) : ent (cutAt σ s m p q) (ren s m a) = ent σ a := by
  obtain ⟨x, hx⟩ := exists_head hp
  obtain ⟨y, hy⟩ := exists_last hq
  have e1 : (2 * s + 1) / 2 = s := by omega
  have e2 : (2 * m + 1) / 2 = m := by omega
  have e3 : (2 * s + 1) % 2 = 1 := by omega
  have e4 : (2 * m + 1) % 2 = 1 := by omega
  have e5 : m ≠ s := by omega
  unfold ren
  split
  · next h1 => subst h1; simp [ent, rd, cutAt, h, e1, e2, e3, e4, e5, hy]
  · by_cases h2 : a = 2 * s
    · subst h2; simp [ent, rd, cutAt, h, hx]
    · have : a / 2 ≠ s := by omega
      have : a / 2 ≠ m := by omega
      simp [ent, rd, cutAt, *]

theorem perm_cut {s m : ℕ} {F : List ℕ} (hs : s < m) (h : (F.map (· / 2)).Perm (range m)) :
    ((F.flatMap (cutItem s m)).map (· / 2)).Perm (range (m + 1)) := by
  have key : ∀ F : List ℕ, (F.flatMap (cutItem s m)).map (· / 2) |>.Perm
      ((F.map (· / 2)).flatMap fun b => if b = s then [s, m] else [b]) := by
    intro F
    induction F with
    | nil => exact .refl _
    | cons a F ih =>
      rw [flatMap_cons, map_append, map_cons, flatMap_cons]
      refine Perm.append ?_ ih
      have e1 : (2 * s + 1) / 2 = s := by omega
      have e2 : (2 * m + 1) / 2 = m := by omega
      unfold cutItem
      split
      · next h => subst h; simp
      · split
        · next h => subst h; simpa [e1, e2] using Perm.swap s m []
        · have : a / 2 ≠ s := by omega
          simp [this]
  refine (key F).trans ((h.flatMap_right _).trans ?_)
  obtain ⟨X, Y, hXY⟩ := append_of_mem (mem_range.mpr hs)
  have hnd : (X ++ s :: Y).Nodup := hXY ▸ nodup_range
  have e : ∀ Z : List ℕ, s ∉ Z → (Z.flatMap fun b => if b = s then [s, m] else [b]) = Z := by
    intro Z hZ
    induction Z with
    | nil => rfl
    | cons z Z ih =>
      have : z ≠ s := by rintro rfl; simp at hZ
      rw [flatMap_cons, ih (by grind)]; simp [this]
  rw [range_succ, hXY, flatMap_append, flatMap_cons, e X (by grind), e Y (by grind)]
  simp only [↓reduceIte, append_assoc, cons_append, nil_append]
  exact (Perm.cons _ (perm_append_comm (l₁ := [m]) (l₂ := Y))).append_left X

theorem wf_iff : st.wf = true ↔ (∀ e ∈ st.edges, e.1 / 2 < st.m ∧ e.2.1 / 2 < st.m) ∧
    (∀ a ∈ st.long, a / 2 < st.m) ∧ ∀ s ∈ st.single, s < st.m := by
  simp [State.wf, all_eq_true]

theorem lt_of_mem (M : Model G D st σ l t) {a : ℕ} (ha : a ∈ st.path) : a / 2 < st.m := by
  simpa using M.perm.mem_iff.mp (mem_map_of_mem ha)

theorem cut (M : Model G D st σ l t) (hDG : D ≤ G) (hw : st.wf = true) {s : ℕ} (hs : s < st.m)
    {p q : List V} (h : σ s = p ++ q) (hp : p ≠ []) (hq : q ≠ []) :
    Model G D (st.split s) (cutAt σ s st.m p q) l t := by
  obtain ⟨w1, w2, w3⟩ := wf_iff.mp hw
  have e5 : st.m ≠ s := by omega
  have hc : (p ++ q).IsChain D.Adj := h ▸ M.chain s hs
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun e he => ?_, fun x hx => ?_, ?_, ?_, fun hA => ?_⟩
  · have hx' : x < st.m + 1 := hx
    unfold cutAt
    split
    · exact hp
    · split
      · exact hq
      · exact M.ne x (by omega)
  · have hx' : x < st.m + 1 := hx
    unfold cutAt
    split
    · exact (isChain_append.mp hc).1
    · split
      · exact (isChain_append.mp hc).2.1
      · exact M.chain x (by omega)
  · rcases mem_cons.mp he with rfl | he
    · obtain ⟨u, hu⟩ := exists_last hp
      obtain ⟨v, hv⟩ := exists_head hq
      have huv : D.Adj u v := (isChain_append.mp hc).2.2 u hu v hv
      have e1 : (2 * s + 1) / 2 = s := by omega
      have e3 : (2 * s + 1) % 2 = 1 := by omega
      exact ⟨u, v, by simp [ent, rd, cutAt, e1, e3, hu], by simp [ent, rd, cutAt, e5, hv],
        hDG huv, fun _ => huv⟩
    · obtain ⟨e, he', rfl⟩ := mem_map.mp he
      obtain ⟨u, v, hu, hv, h1, h2⟩ := M.edge e he'
      exact ⟨u, v, (ent_ren hs (w1 e he').1 h hp hq).trans hu,
        (ent_ren hs (w1 e he').2 h hp hq).trans hv, h1, h2⟩
  · have hx' : x ∈ st.single := hx
    have hxm := w3 x hx'
    obtain ⟨v, hv⟩ := M.one x hx'
    have hxs : x ≠ s := by
      rintro rfl
      have := congrArg length (hv.symm.trans h)
      have := length_pos_iff.mpr hp
      have := length_pos_iff.mpr hq
      simp only [length_append, length_singleton] at *
      omega
    exact ⟨v, by simp [cutAt, hxs, hxm.ne, hv]⟩
  · exact perm_cut hs M.perm
  · exact (flat_cut hs h fun a ha => M.lt_of_mem ha).trans M.path
  · have hA' : st.long ≠ [] := by
      rintro h0; exact hA (by simp [State.split, h0])
    have : flat (cutAt σ s st.m p q) (st.split s).long = flat σ st.long := flat_cut hs h w2
    rw [this]; exact M.long hA'

theorem addOne (M : Model G D st σ l t) {s : ℕ} {v : V} (h : σ s = [v]) :
    Model G D (st.one s) σ l t :=
  ⟨M.ne, M.chain, M.edge, fun x hx => by
    rcases mem_cons.mp hx with rfl | hx
    · exact ⟨v, h⟩
    · exact M.one x hx, M.perm, M.path, M.long⟩

theorem addEdges (M : Model G D st σ l t) {F₁ F₂ : List ℕ} {a b c d : V}
    (h1 : ent σ (F₁.headD 0) = some a) (h2 : ent σ (F₂.headD 0) = some b)
    (h3 : ent σ (opp (F₂.getLastD 0)) = some c) (h4 : ent σ (opp (F₁.getLastD 0)) = some d)
    (hab : G.Adj a b) (hcd : G.Adj c d) : Model G D (st.cross F₁ F₂) σ l t :=
  ⟨M.ne, M.chain, fun e he => by
    rcases mem_cons.mp he with rfl | he
    · exact ⟨a, b, h1, h2, hab, by simp⟩
    rcases mem_cons.mp he with rfl | he
    · exact ⟨c, d, h3, h4, hcd, by simp⟩
    · exact M.edge e he, M.one, M.perm, M.path, M.long⟩

end Model

/-! ### The checker is right -/

variable {σ : ℕ → List V}

theorem head?_flat_eq {F : List ℕ} (h0 : F ≠ []) (h : ∀ a ∈ F, σ (a / 2) ≠ []) :
    (flat σ F).head? = ent σ (F.headD 0) := by
  cases F with
  | nil => exact absurd rfl h0
  | cons a F => exact head?_flat (h a (by simp))

theorem getLast?_flat_eq {F : List ℕ} (h0 : F ≠ []) (h : ∀ a ∈ F, σ (a / 2) ≠ []) :
    (flat σ F).getLast? = ent σ (opp (F.getLastD 0)) := by
  rcases nil_or_snoc F with rfl | ⟨F, a, rfl⟩
  · exact absurd rfl h0
  · rw [getLast?_flat (h a (by simp))]; simp

/-- A path of blocks is cut between two blocks or inside one. -/
theorem cut_cases : ∀ {F : List ℕ} {X Y : List V}, flat σ F = X ++ Y → X ≠ [] → Y ≠ [] →
    (∃ F₁ F₂, F = F₁ ++ F₂ ∧ F₁ ≠ [] ∧ F₂ ≠ [] ∧ X = flat σ F₁ ∧ Y = flat σ F₂) ∨
    ∃ F₁ a F₂ u v, F = F₁ ++ a :: F₂ ∧ rd σ a = u ++ v ∧ u ≠ [] ∧ v ≠ [] ∧
      X = flat σ F₁ ++ u ∧ Y = v ++ flat σ F₂
  | [], X, Y, h, hX, _ => by simp [flat] at h; exact absurd h.1 hX
  | a :: F, X, Y, h, hX, hY => by
    rw [flat_cons] at h
    rcases append_eq_append_iff.mp h with ⟨Z, h1, h2⟩ | ⟨Z, h1, h2⟩
    · rcases eq_or_ne Z [] with rfl | hZ
      · refine Or.inl ⟨[a], F, rfl, by simp, ?_, by simpa [flat] using h1, by simpa using h2.symm⟩
        rintro rfl; exact hY (by simpa [flat] using h2.symm)
      · rcases cut_cases h2 hZ hY with ⟨F₁, F₂, rfl, h3, h4, rfl, rfl⟩ |
          ⟨F₁, b, F₂, u, v, rfl, h3, h4, h5, rfl, rfl⟩
        · exact Or.inl ⟨a :: F₁, F₂, rfl, by simp, h4, by rw [h1, flat_cons], rfl⟩
        · exact Or.inr ⟨a :: F₁, b, F₂, u, v, rfl, h3, h4, h5,
            by rw [h1, flat_cons, append_assoc], rfl⟩
    · rcases eq_or_ne Z [] with rfl | hZ
      · refine Or.inl ⟨[a], F, rfl, by simp, ?_, by simpa [flat] using h1.symm, by simpa using h2⟩
        rintro rfl; exact hY (by simpa [flat] using h2)
      · exact Or.inr ⟨[], a, F, X, Z, rfl, h1, hX, hZ, by simp [flat], h2⟩

theorem lt_of_mem_cutItem {s m a b : ℕ} (_ : s < m) (ha : a / 2 < m) (hb : b ∈ cutItem s m a) :
    b / 2 < m + 1 := by
  unfold cutItem at hb
  split at hb
  · simp at hb; omega
  · split at hb <;> simp at hb <;> omega

/-- The two halves of a block that is cut. -/
theorem exists_halves {m a : ℕ} {u v : List V} (ha : a / 2 < m) (h : rd σ a = u ++ v) :
    ∃ p q c₁ c₂, σ (a / 2) = p ++ q ∧ (u ≠ [] → v ≠ [] → p ≠ [] ∧ q ≠ []) ∧
      cutItem (a / 2) m a = [c₁, c₂] ∧ rd (Model.cutAt σ (a / 2) m p q) c₁ = u ∧
      rd (Model.cutAt σ (a / 2) m p q) c₂ = v := by
  have e1 : (2 * (a / 2) + 1) / 2 = a / 2 := by omega
  have e2 : (2 * m + 1) / 2 = m := by omega
  have e3 : (2 * (a / 2) + 1) % 2 = 1 := by omega
  have e4 : (2 * m + 1) % 2 = 1 := by omega
  have e5 : m ≠ a / 2 := by omega
  by_cases h0 : a % 2 = 0
  · refine ⟨u, v, 2 * (a / 2), 2 * m, by simpa [rd, h0] using h, fun h1 h2 => ⟨h1, h2⟩, ?_, ?_, ?_⟩
    · unfold cutItem; rw [ite_eq_left (by omega)]
    · simp [rd, Model.cutAt]
    · simp [rd, Model.cutAt, e5]
  · refine ⟨v.reverse, u.reverse, 2 * m + 1, 2 * (a / 2) + 1, ?_, fun h1 h2 => by simp [h1, h2],
      ?_, ?_, ?_⟩
    · have : (σ (a / 2)).reverse = u ++ v := by simpa [rd, h0] using h
      rw [← reverse_append, ← this, reverse_reverse]
    · unfold cutItem; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    · simp [rd, Model.cutAt, e2, e4, e5]
    · simp [rd, Model.cutAt, e1, e3]

/-- One of the states after the crossing of a path is right. -/
theorem Model.exists_cut {st : State} {l : List V} {t : ℕ} (M : Model G D st σ l t) (hDG : D ≤ G)
    (hG : CrossingProperty G) (hl : IsHamPath G l) (hw : st.wf = true) {F : List ℕ}
    (hF : st.valid F = true) : ∃ st' ∈ st.cuts F ++ st.blockCuts F, ∃ σ', Model G D st' σ' l t := by
  obtain ⟨X, Y, x, x', y, y', hXY, hx, hx', hy, hy', hxy, hyx⟩ :=
    (hG _ (M.isHamPath hDG hl hF)).exists_blocks
  have hX : X ≠ [] := by rintro rfl; simp at hx
  have hY : Y ≠ [] := by rintro rfl; simp at hy
  have hlt := fun a (ha : a ∈ F) => Model.lt_of_valid hF ha
  rcases cut_cases hXY hX hY with ⟨F₁, F₂, rfl, h1, h2, rfl, rfl⟩ |
    ⟨F₁, a, F₂, u, v, rfl, h1, h2, h3, rfl, rfl⟩
  · refine ⟨st.cross F₁ F₂, mem_append_left _ (mem_map.mpr ⟨F₁.length - 1, ?_, ?_⟩), σ, ?_⟩
    · have := length_pos_iff.mpr h1
      have := length_pos_iff.mpr h2
      simp only [mem_range, length_append]; omega
    · have := length_pos_iff.mpr h1
      rw [show F₁.length - 1 + 1 = F₁.length by omega, take_left, drop_left]
    · have n1 : ∀ a ∈ F₁, σ (a / 2) ≠ [] := fun a ha => M.ne _ (hlt a (by simp [ha]))
      have n2 : ∀ a ∈ F₂, σ (a / 2) ≠ [] := fun a ha => M.ne _ (hlt a (by simp [ha]))
      exact M.addEdges ((head?_flat_eq h1 n1).symm.trans hx) ((head?_flat_eq h2 n2).symm.trans hy)
        ((getLast?_flat_eq h2 n2).symm.trans hy') ((getLast?_flat_eq h1 n1).symm.trans hx') hxy hyx
  · have ha := hlt a (by simp)
    obtain ⟨p, q, c₁, c₂, h4, h5, h6, h7, h8⟩ := exists_halves (m := st.m) ha h1
    obtain ⟨hp, hq⟩ := h5 h2 h3
    have M' := M.cut hDG hw ha h4 hp hq
    have hns : a / 2 ∉ st.single := by
      intro hs
      obtain ⟨w, hw⟩ := M.one _ hs
      have := congrArg length (hw.symm.trans h4)
      have := length_pos_iff.mpr hp
      have := length_pos_iff.mpr hq
      simp only [length_append, length_singleton] at *
      omega
    have hc : ∀ b ∈ cutItem (a / 2) st.m a, b / 2 < st.m + 1 :=
      fun b hb => lt_of_mem_cutItem ha ha hb
    have n : ∀ {Z : List ℕ}, (∀ b ∈ Z, b / 2 < st.m) → ∀ b ∈ Z.flatMap (cutItem (a / 2) st.m),
        Model.cutAt σ (a / 2) st.m p q (b / 2) ≠ [] := by
      intro Z hZ b hb
      obtain ⟨c, hc, hb⟩ := mem_flatMap.mp hb
      exact M'.ne _ (lt_of_mem_cutItem ha (hZ c hc) hb)
    have l1 : ∀ b ∈ F₁, b / 2 < st.m := fun b hb => hlt b (by simp [hb])
    have l2 : ∀ b ∈ F₂, b / 2 < st.m := fun b hb => hlt b (by simp [hb])
    have n1 : ∀ b ∈ F₁.flatMap (cutItem (a / 2) st.m) ++ [c₁],
        Model.cutAt σ (a / 2) st.m p q (b / 2) ≠ [] := by
      intro b hb
      rcases mem_append.mp hb with hb | hb
      · exact n l1 b hb
      · exact M'.ne _ (hc b (by rw [h6]; simp_all))
    have n2 : ∀ b ∈ [c₂] ++ F₂.flatMap (cutItem (a / 2) st.m),
        Model.cutAt σ (a / 2) st.m p q (b / 2) ≠ [] := by
      intro b hb
      rcases mem_append.mp hb with hb | hb
      · exact M'.ne _ (hc b (by rw [h6]; simp_all))
      · exact n l2 b hb
    have f1 : flat (Model.cutAt σ (a / 2) st.m p q) (F₁.flatMap (cutItem (a / 2) st.m) ++ [c₁]) =
        flat σ F₁ ++ u := by
      rw [flat_append, Model.flat_cut ha h4 l1]; simp [flat, h7]
    have f2 : flat (Model.cutAt σ (a / 2) st.m p q) ([c₂] ++ F₂.flatMap (cutItem (a / 2) st.m)) =
        v ++ flat σ F₂ := by
      rw [flat_append, Model.flat_cut ha h4 l2]; simp [flat, h8]
    refine ⟨(st.split (a / 2)).cross (F₁.flatMap (cutItem (a / 2) st.m) ++ [c₁])
      ([c₂] ++ F₂.flatMap (cutItem (a / 2) st.m)), mem_append_right _
        (mem_flatMap.mpr ⟨F₁.length, by simp, ?_⟩), _, M'.addEdges (a := x) (b := y) (c := y')
        (d := x') ?_ ?_ ?_ ?_ hxy hyx⟩
    · have e : (F₁ ++ a :: F₂).getD F₁.length 0 = a := by simp
      have e' : (F₁ ++ a :: F₂).drop (F₁.length + 1) = F₂ := by
        rw [show F₁ ++ a :: F₂ = (F₁ ++ [a]) ++ F₂ by simp]
        exact drop_left' (by simp)
      simp only [e, e', take_left, h6]
      rw [ite_eq_right (by simpa using hns)]
      simp
    · rw [← head?_flat_eq (by simp) n1, f1, hx]
    · rw [← head?_flat_eq (by simp) n2, f2, hy]
    · rw [← getLast?_flat_eq (by simp) n2, f2, hy']
    · rw [← getLast?_flat_eq (by simp) n1, f1, hx']

section Sound

variable {k t : ℕ} {l : List V}

mutual
/-- **The checker is right.** -/
theorem check_sound (hDG : D ≤ G) (hG : CrossingProperty G) (hl : IsHamPath G l)
    (hk : LoopsLinked G (k + 1)) : ∀ (c : Cert) {st : State} {σ : ℕ → List V},
    Model G D st σ l t → check (k + 2) st c = true → Better G D (k + 2) l t
  | .d c, st, σ, M, h => by
    rw [check] at h
    exact M.of_chain hDG hG hl hk (by rw [M.path]; exact Relation.ReflTransGen.refl)
      (fun a ha => M.lt_of_mem ha) h
  | .x F cs, st, σ, M, h => by
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨st', h1, σ', M'⟩ := M.exists_cut hDG hG hl h.1 h.2.1
    exact checkAll_sound hDG hG hl hk cs h.2.2 st' h1 M'
  | .r s c₁ c₂, st, σ, M, h => by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hw, hs⟩, h1, h2⟩ := h
    rcases nil_or_snoc (σ s) with h0 | ⟨p, v, hv⟩
    · exact absurd h0 (M.ne s hs)
    rcases eq_or_ne p [] with rfl | hp
    · exact check_sound hDG hG hl hk c₁ (M.addOne hv) h1
    · refine check_sound hDG hG hl hk c₂ ((M.cut hDG hw hs hv hp (by simp)).addOne (v := v) ?_) h2
      simp [Model.cutAt, hs.ne']
  | .l s c₁ c₂, st, σ, M, h => by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hw, hs⟩, h1, h2⟩ := h
    rcases hv : σ s with _ | ⟨v, q⟩
    · exact absurd hv (M.ne s hs)
    rcases eq_or_ne q [] with rfl | hq
    · exact check_sound hDG hG hl hk c₁ (M.addOne hv) h1
    · refine check_sound hDG hG hl hk c₂
        ((M.cut hDG hw hs (p := [v]) hv (by simp) hq).addOne (v := v) ?_) h2
      simp [Model.cutAt]
theorem checkAll_sound (hDG : D ≤ G) (hG : CrossingProperty G) (hl : IsHamPath G l)
    (hk : LoopsLinked G (k + 1)) : ∀ (cs : List Cert) {sts : List State},
    checkAll (k + 2) sts cs = true → ∀ st ∈ sts, ∀ {σ : ℕ → List V}, Model G D st σ l t →
      Better G D (k + 2) l t
  | _, [], _, st, hst, _, _ => by simp at hst
  | [], _ :: _, h, _, _, _, _ => by simp [checkAll] at h
  | c :: cs, st' :: sts, h, st, hst, σ, M => by
    simp only [checkAll, Bool.and_eq_true] at h
    rcases mem_cons.mp hst with rfl | hst
    · exact check_sound hDG hG hl hk c M h.1
    · exact checkAll_sound hDG hG hl hk cs h.2 st hst M
end

end Sound

end Blocks

end Backbite
