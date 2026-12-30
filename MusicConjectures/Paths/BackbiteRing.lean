module

public import MusicConjectures.Paths.BackbiteThirdsRules

/-!
# Two steps on a given number of notes

Notes on a ring of `n`, joined by the steps `p` (the rails) and `q` (the joints). A book of cases
(`BackbiteShare`) is read modulo `n`: from any row, backbites lead to one with fewer joints, or to
the **plain row**, which goes by rails from its first note, round one ring of rails after the
other. Two short lists of backbites lead from the plain row to the same row seen from another note,
and read downwards, so all plain rows are linked. `backbiteLinked_ring` puts this together: a book
that passes shows that backbites link all rows. The books for the steps 3 and 4 are in
`BackbiteThirdsRing5To14` and the files after it, those for other steps in the
folder `BackbiteRings`.

The question is A. Kazazi's, *Connectivity of the reconfiguration graph of Hamiltonian paths*,
arXiv:2610.05068, p. 1; the proof is ours.
-/

@[expose] public section

namespace Backbite.Ring

open List SimpleGraph Backbite.Tree Backbite.Share Backbite.Thirds

/-- The notes of a ring of `n`, the steps counted modulo `n`. -/
abbrev ringPar (n p q : ℕ) : Par := ⟨n, 0, 0, n - 1, 0, p, q, p, q, false, p, p, 0⟩

/-- The note `a`, seen from `x` modulo `n`: upwards for `0`, downwards for `1`. -/
def seenMod (n s x a : ℕ) : ℕ :=
  Nat.rec (Nat.mod (Nat.add a x) n)
    (fun _ _ => Nat.mod (Nat.add x (Nat.sub n (Nat.mod a n))) n) s

/-- The place `i` of the plain row: by rails from its first note, ring after ring; from the end of a
ring, a step of `q` upwards leads to the next one. -/
def place (n p q i : ℕ) : ℕ := (p * i + (n + q - p) * (i / (n / Nat.gcd n p))) % n

/-- The plain row. -/
def plainRow (n p q : ℕ) : Row := (List.range n).map fun i => some (place n p q i)

/-- The rules for `n` notes, for the case `i` of the book `B`. The reasons: `99`, fewer joints; `s`,
the plain row, read upwards or downwards; `100 + 2 j + s`, the case `j`, treated before. -/
noncomputable def ringKit (n p q : ℕ) (B : Lean.RArray ℕ) (i : ℕ) : Kit where
  cut _ _ := true
  stop k r a b := match r with
    | some x :: _ => Bool.rec
      (Bool.rec
        (Nat.ble a b && (Nat.blt (Nat.div (Nat.sub k 100) 2) i &&
          emb (seenMod n (Nat.mod k 2) x) r false (rowOf (B.get (Nat.div (Nat.sub k 100) 2)))))
        (emb (seenMod n k x) r false (plainRow n p q)) (Nat.blt k 99))
      (Nat.blt a b) (Nat.beq k 99)
    | _ => false
  bad _ := false

/-- The rules for the way from a plain row to the one seen from `x`. -/
noncomputable def moveKit (n p q s x : ℕ) : Kit where
  cut _ _ := true
  stop _ r _ _ := emb (seenMod n s x) r false (plainRow n p q)
  bad _ := false

/-- Consecutive cases of the book for `n` notes pass, from the case `a` on. -/
noncomputable def ringPasses (n p q : ℕ) (B : Lean.RArray ℕ) : List (List ℕ) → ℕ → Bool :=
  passAll (passes (ringPar n p q) (ringKit n p q B) B)

variable {V : Type*} {G D : SimpleGraph V} [_root_.Ring V] {n p q : ℕ} {f : ℤ → V}

/-- The line seen from `x`. -/
def turnTo (s x : ℕ) (f : ℤ → V) : ℤ → V :=
  Nat.rec (fun a => f (x + a)) (fun _ _ a => f (x - a)) s

theorem turnTo_line (h : Line n p q G D f) (s x : ℕ) : Line n p q G D (turnTo s x f) := by
  cases s with
  | zero => exact h.up _
  | succ => exact h.down _

theorem note_turnTo (hn : 0 < n) (h : Line n p q G D f) (s x a : ℕ) :
    note (ringPar n p q) (turnTo s x f) a = note (ringPar n p q) f (seenMod n s x a) := by
  have key (y : ℕ) : (n : ℤ) ∣ y - (y % n : ℕ) := by
    rw [Int.natCast_emod]; exact Int.dvd_self_sub_emod
  cases s with
  | zero =>
    change f (x + (a - (0 : ℕ))) = f (((a + x) % n : ℕ) - (0 : ℕ))
    rw [h.eq]
    have := key (a + x)
    push_cast at this ⊢
    convert this using 1; ring
  | succ =>
    change f (x - (a - (0 : ℕ))) = f (((x + (n - a % n)) % n : ℕ) - (0 : ℕ))
    rw [h.eq]
    have h1 := key (x + (n - a % n))
    have h2 := key a
    have h3 := (Nat.mod_lt a hn).le
    have h4 := (dvd_sub h1 h2).sub (dvd_refl (n : ℤ))
    have e : ((n - a % n : ℕ) : ℤ) = n - (a % n : ℕ) := Nat.cast_sub h3
    convert h4 using 1
    rw [Nat.cast_add, e]; push_cast; ring

omit [_root_.Ring V] in
theorem fits_map_some {g : ℕ → V} {L : List ℕ} {l : List V} :
    Fits g (L.map some) l ↔ l = L.map g := by
  induction L generalizing l with
  | nil => exact Iff.rfl
  | cons a L ih => simp [Fits, ih]

/-- The plain row of the line `f`. -/
def plain (n p q : ℕ) (f : ℤ → V) : List V :=
  ((List.range n).map (place n p q)).map (note (ringPar n p q) f)

omit [_root_.Ring V] in
theorem fits_plain {l : List V} :
    Fits (note (ringPar n p q) f) (plainRow n p q) l ↔ l = plain n p q f := by
  rw [plain, ← fits_map_some, List.map_map]; rfl

/-- Backbites lead to a row with fewer joints, or to a plain row. -/
def Ended (n p q : ℕ) (G D : SimpleGraph V) (l : List V) : Prop :=
  ∃ l', Linked G l l' ∧ (joints D l' < joints D l ∨ ∃ f, Line n p q G D f ∧ l' = plain n p q f)

theorem ringWindow (hp : p < n) (h : Line n p q G D f) : Window (ringPar n p q) n f :=
  Line.window_mod (P := ringPar n p q) h rfl rfl (by change n - 1 + 1 = n; omega) le_rfl

theorem ringSmall (hp : p < n) (hq : q < n) : Small (ringPar n p q) n :=
  ⟨hp.le, hq.le, hp.le, hq.le, hp.le, hp.le, Nat.le_refl 0, Nat.zero_le _⟩

/-- **A book for `n` notes**: when every case passes, every case is right. -/
theorem ended (hp : p < n) (hq : q < n) {B : Lean.RArray ℕ} {N : ℕ}
    (hB : ∀ i < N, ∃ ops, passes (ringPar n p q) (ringKit n p q B) B i ops = true) :
    ∀ i < N, ∀ f l, Line n p q G D f → IsHamPath G l →
      Fits (note (ringPar n p q) f) (rowOf (B.get i)) l → Ended n p q G D l := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi f l h hl hf
  obtain ⟨ops, hrun⟩ := hB i hi
  have w := ringWindow hp h
  rw [passes, forceRow_eq] at hrun
  obtain ⟨hr, hrun⟩ := (Bool.and_eq_true _ _).mp hrun
  have hr := insideB_spec hr
  refine run_spec (P := ringPar n p q) w h (ringSmall hp hq)
    (fun k r a b l' hs hr hf hL hj hk => ?_)
    (fun r hb => by simp [ringKit] at hb) hl hrun (by simpa using hr) mem_cons_self hf
  dsimp only [ringKit] at hs
  split at hs
  · next x r =>
    cases hk1 : Nat.beq k 99 <;> rw [hk1] at hs
    · cases hk2 : Nat.blt k 99 <;> rw [hk2] at hs <;> dsimp only at hs
      · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hs
        obtain ⟨h4, h5, h6⟩ := hs
        obtain ⟨m, h7, h8⟩ := ih _ h5 (h5.trans hi) _ l' (turnTo_line h (Nat.mod k 2) x)
          (hL.isHamPath hl) (emb_spec (free := false) h6
            (fun a _ _ => note_turnTo (by omega) h _ _ _) hf)
        exact ⟨m, hL.trans h7, h8.imp (fun h => by omega) id⟩
      · exact ⟨l', hL, .inr ⟨_, turnTo_line h k x, fits_plain.mp (emb_spec (free := false) hs
          (fun a _ _ => note_turnTo (by omega) h _ _ _) hf)⟩⟩
    · exact ⟨l', hL, .inl (by have := Nat.blt_eq.mp hs; omega)⟩
  · simp at hs

/-- Backbites lead from a plain row to another one. -/
theorem linked_plain (hp : p < n) (hq : q < n) (h : Line n p q G D f) {s x k i ms : ℕ}
    (hi : insideB (ringPar n p q) (plainRow n p q) = true)
    (hw : play (ringPar n p q) (moveKit n p q s x) k i ms (plainRow n p q) 0 0 = true) :
    Linked G (plain n p q f) (plain n p q (turnTo s x f)) := by
  refine play_spec (P := ringPar n p q) (Z := Linked G (plain n p q f) (plain n p q (turnTo s x f)))
    (ringWindow hp h) h (ringSmall hp hq).p (ringSmall hp hq).q
    (fun k r a b l' hs hr hf hL _ _ => ?_)
    hw (insideB_spec hi) (fits_plain.mpr rfl) .refl rfl (.refl _ _ f _)
  rwa [← fits_plain.mp (emb_spec (free := false) hs
    (fun a _ _ => note_turnTo (by omega) h _ _ _) hf)]

/-- Small facts to check beside a book: the cases `i` and `j` are the rows that begin with a rail
and with a joint, and the backbites `ms`, or none, lead from the plain row to the one seen from `t`,
or from `x` downwards. -/
def RingCheck (n p q : ℕ) (B : Lean.RArray ℕ) (N i j t x ms : ℕ) : Prop :=
  (i < N ∧ rowOf (B.get i) = [some 0, some p, none]) ∧
  (j < N ∧ rowOf (B.get j) = [some 0, some q, none]) ∧
  insideB (ringPar n p q) (plainRow n p q) = true ∧
  play (ringPar n p q) (moveKit n p q 0 t) 0 30 ms (plainRow n p q) 0 0 = true ∧
  play (ringPar n p q) (moveKit n p q 1 x) 0 30 99 (plainRow n p q) 0 0 = true

noncomputable instance (n p q : ℕ) (B : Lean.RArray ℕ) (N i j t x ms : ℕ) :
    Decidable (RingCheck n p q B N i j t x ms) := by
  unfold RingCheck; infer_instance

/-- **Steps `p` and `q` on `n` notes**: when a book passes, backbites link all rows. -/
theorem backbiteLinked_ring {B : Lean.RArray ℕ} {N i₀ j₀ t x ms : ℕ} (hp0 : 0 < p)
    (hp : p < n) (hq0 : 0 < q) (hq : q < n) (ht : Nat.Coprime t n)
    (hB : ∀ i < N, ∃ ops, passes (ringPar n p q) (ringKit n p q B) B i ops = true)
    (hc : RingCheck n p q B N i₀ j₀ t x ms) : BackbiteLinked (Tree.steps n p q) := by
  obtain ⟨⟨h3, e3⟩, ⟨h4, e4⟩, hi, hs, hd⟩ := hc
  have : NeZero n := ⟨by omega⟩
  have adj {v w : ZMod n} := adj_steps (v := v) (w := w) hp0 hp hq0 hq
  have L (s : ZMod n) := line (n := n) hp0 hp hq0 hq s
  have fits (f : ℤ → ZMod n) (k : ℕ) (l : List (ZMod n)) :
      Fits (note (ringPar n p q) f) [some 0, some k, none] (f 0 :: f k :: l) :=
    ⟨f k :: l, by simp [note], l, by simp [note], l, [], by simp, rfl⟩
  -- one round: from a row to one with fewer joints, or to a plain row
  have first : ∀ l, IsHamPath (Tree.steps n p q) l →
      Ended n p q (Tree.steps n p q) (rails n p) l := by
    intro l hl
    have hlen : n ≤ l.length := by
      have := Finset.card_le_card (fun v _ => mem_toFinset.mpr (hl.2.1 v) :
        (Finset.univ : Finset (ZMod n)) ⊆ l.toFinset)
      rw [Finset.card_univ, ZMod.card] at this
      exact this.trans (toFinset_card_le l)
    rcases l with _ | ⟨s, _ | ⟨u, l⟩⟩
    · simp at hlen; omega
    · simp at hlen; omega
    have h' := (L s).down 0
    have go := fun i hi f l => ended hp hq hB (G := Tree.steps n p q) (D := rails n p) i hi f l
    rcases adj.mp (isChain_cons_cons.mp hl.2.2).1 with e | e | e | e
    · exact go _ h3 _ _ (L s) hl (e3 ▸ by simpa [e] using fits (fun a => s + a) p l)
    · exact go _ h3 _ _ h' hl
        (e3 ▸ by simpa [e, sub_eq_add_neg] using fits (fun a => s + ((0 - a : ℤ) : ZMod n)) p l)
    · exact go _ h4 _ _ (L s) hl (e4 ▸ by simpa [e] using fits (fun a => s + a) q l)
    · exact go _ h4 _ _ h' hl
        (e4 ▸ by simpa [e, sub_eq_add_neg] using fits (fun a => s + ((0 - a : ℤ) : ZMod n)) q l)
  have all : ∀ l, IsHamPath (Tree.steps n p q) l → ∃ s : ZMod n,
      Linked (Tree.steps n p q) l (plain n p q fun a => s + a) := by
    intro l hl
    induction hj : joints (rails n p) l using Nat.strong_induction_on generalizing l with
    | _ j ih =>
    obtain ⟨l', h1, h2 | ⟨f, hf, rfl⟩⟩ := first l hl
    · obtain ⟨s, h5⟩ := ih _ (hj ▸ h2) l' (h1.isHamPath hl) rfl
      exact ⟨s, h1.trans h5⟩
    · obtain ⟨s, h5 | h5⟩ := hf.seen
      · exact ⟨s, by rwa [← funext h5]⟩
      · refine ⟨s - x, h1.trans ?_⟩
        have h6 := linked_plain hp hq hf hi hd
        have e : turnTo 1 x f = fun a : ℤ => s - x + (a : ZMod n) := by
          funext a
          change f (x - a) = _
          rw [h5]; push_cast; ring
        rwa [e] at h6
  have shift : ∀ (k : ℕ) (s : ZMod n), Linked (Tree.steps n p q) (plain n p q fun a => s + a)
      (plain n p q fun a => s + k * t + a) := by
    intro k
    induction k with
    | zero => intro s; simp only [Nat.cast_zero, zero_mul, add_zero]; exact .refl
    | succ k ih =>
      intro s
      have h6 := linked_plain hp hq (L (s + k * t)) hi hs
      have e : turnTo 0 t (fun a : ℤ => s + k * t + (a : ZMod n)) =
          fun a : ℤ => s + (k + 1 : ℕ) * t + (a : ZMod n) := by
        funext a
        change s + k * t + ((t + a : ℤ) : ZMod n) = _
        push_cast; ring
      exact (ih s).trans (e ▸ h6)
  intro l m hl hm
  obtain ⟨s, h1⟩ := all l hl
  obtain ⟨s', h2⟩ := all m hm
  have h5 := shift ((s' - s) * (t : ZMod n)⁻¹).val s
  have e : s + (((s' - s) * (t : ZMod n)⁻¹).val : ZMod n) * t = s' := by
    rw [ZMod.natCast_zmod_val, mul_assoc, mul_comm _ (t : ZMod n), ZMod.coe_mul_inv_eq_one t ht]
    ring
  rw [e] at h5
  exact (h1.trans h5).trans (h2.symm hm)

end Backbite.Ring
