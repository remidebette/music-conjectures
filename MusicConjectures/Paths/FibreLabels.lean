module

public import MusicConjectures.Paths.FibreExchange

/-!
# Two switches that cut a tour in two, and a run beside them

`Cut` lists switches in two gaps of the second tour after which it is in two closed walks, with two
given places on different ones (`Wheel.exists_cut`, `Wheel.Keeps.of_cut`). `exists_labels`: the
labels
of these two switches and of a run on the first tour can be chosen so that nothing is used twice and
a given edge of the first tour stays free, when the run has five switches or more.
-/

@[expose] public section

namespace FibreSwitches

open TurnBlocks

universe v

/-! ### The tables -/

/-- The switch along `t` with the label `x`, between the four places before it and the four after.
-/
def Glue (t x : Bool) (u v : Fin 4 → Bool) : Prop :=
  ∀ k, (label t k = x → u (plus (turnBy t) k) = u k ∧ v (plus (turnBy t) k) = v k) ∧
    (label t k = (!x) → v k = u k)

instance (t x : Bool) (u v : Fin 4 → Bool) : Decidable (Glue t x u v) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- Switches along `t₁`, `t₂` with the labels `l₁`, `l₂` that cut a tour with the shift `h`, `0` or
`a + b`, in two. The place `k` before the first one and the place `k` moved along `d` before the
second
one are on different sides. -/
def Cut (h : Fin 4) (d t₁ l₁ t₂ l₂ : Bool) (k : Fin 4) : Prop :=
  (h = 0 ∧ ((t₁ = d ∧ t₂ = (!d) ∧ l₁ = !label d k) ∨ (t₁ = (!d) ∧ t₂ = d ∧ l₂ = !label d k) ∨
    (t₁ = (!d) ∧ t₂ = (!d) ∧ l₂ = !l₁))) ∨ (h = 3 ∧ t₁ = d ∧ t₂ = !d)

instance (h : Fin 4) (d t₁ l₁ t₂ l₂ : Bool) (k : Fin 4) : Decidable (Cut h d t₁ l₁ t₂ l₂ k) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem cut_table : ∀ (h : Fin 4) (d t₁ l₁ t₂ l₂ : Bool) (k : Fin 4), Cut h d t₁ l₁ t₂ l₂ k →
    ∃ u v : Fin 4 → Bool, Glue t₁ l₁ u v ∧ Glue t₂ l₂ v (fun k => u (plus h k)) ∧
      u k ≠ v (plus (turnBy d) k) := by
  decide +kernel

theorem join_table : ∀ (h : Fin 4) (d t₁ l₁ t₂ l₂ : Bool) (k : Fin 4), Cut h d t₁ l₁ t₂ l₂ k →
    ∀ u v : Fin 4 → Bool, Glue t₁ l₁ u v → Glue t₂ l₂ v (fun k => u (plus h k)) →
      u k = v (plus (turnBy d) k) → ∀ l, u l = u k ∧ v l = u k := by
  decide +kernel

/-! ### Two switches on a tour -/

/-- One switch in the gap `0` and one in the gap `j`. -/
def both (j : ℕ) (t₁ l₁ t₂ l₂ : Bool) (i : ℕ) (t l : Bool) : Bool :=
  decide ((i = 0 ∧ t = t₁ ∧ l = l₁) ∨ (i = j ∧ t = t₂ ∧ l = l₂))

variable {A : Type v} [AddCommGroup A] {a b : A} {n j : ℕ} {P : Equiv.Perm A} {f : ℕ → Fin 4 → A}
  {h : Fin 4} {t₁ l₁ t₂ l₂ d : Bool} {k : Fin 4}

namespace Wheel

/-- The two walks of a tour cut in two. -/
theorem exists_cut (W : Wheel a b n P f h) (j0 : 0 < j) (jn : j < n) (C : Cut h d t₁ l₁ t₂ l₂ k) :
    ∃ G : A → Bool, W.Keeps (both j t₁ l₁ t₂ l₂) G ∧ G (f 0 k) ≠ G (f j (plus (turnBy d) k)) := by
  obtain ⟨u, v, g1, g2, ne⟩ := cut_table _ _ _ _ _ _ _ C
  let val : ℕ → Fin 4 → Bool := fun i k => if i = 0 then u k else if i ≤ j then v k else u (plus h
      k)
  let E := Equiv.ofBijective _ W.bij
  let G : A → Bool := fun z => val (E.symm z).1 (E.symm z).2
  have at_ : ∀ i ≤ n, ∀ k, G (f i k) = val i k := by
    intro i hi k
    rcases Nat.lt_or_ge i n with h1 | h1
    · have : E.symm (f i k) = (⟨i, h1⟩, k) := E.symm_apply_eq.2 rfl
      simp [G, this]
    · obtain rfl : i = n := by omega
      have h2 := W.turn 0 k
      rw [Nat.zero_add] at h2
      have : E.symm (f 0 (plus h k)) = (⟨0, W.pos⟩, plus h k) := E.symm_apply_eq.2 rfl
      have h3 : i ≠ 0 := by omega
      have h4 : ¬ i ≤ j := by omega
      simp [G, h2, this, val, h3, h4]
  have not_ : ∀ {x y : Bool}, x ≠ y → x = !y := by decide
  refine ⟨G, ⟨fun z h1 h2 => ?_, fun t z h1 => ?_, fun t z h1 => ?_⟩, ?_⟩
  · obtain ⟨i, hi, k, rfl⟩ := W.exists_at z
    rw [W.mark_at _ hi] at h1 h2
    have off : ∀ t, both j t₁ l₁ t₂ l₂ i t (label t k) = false := Bool.forall_bool.2 ⟨h1, h2⟩
    simp only [both, decide_eq_false_iff_not, not_or, not_and] at off
    rw [W.step, at_ _ hi, at_ _ hi.le]
    simp only [val]
    by_cases i0 : i = 0
    · subst i0
      have := (g1 k).2 (not_ ((off t₁).1 rfl rfl))
      simp [this, show 1 ≤ j from j0]
    · by_cases ij : i = j
      · subst ij
        have := (g2 k).2 (not_ ((off t₂).2 rfl rfl))
        simp [this, i0]
      · by_cases h3 : i ≤ j
        · have h4 : i + 1 ≤ j := by omega
          simp [i0, h3, h4]
        · have h4 : ¬ i + 1 ≤ j := by omega
          simp [i0, h3, h4]
  · obtain ⟨i, hi, k, rfl⟩ := W.exists_at z
    rw [W.mark_at _ hi] at h1
    rw [W.along_eq, at_ _ hi.le, at_ _ hi.le]
    simp only [both, decide_eq_true_eq] at h1
    rcases h1 with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩
    · simpa [val] using ((g1 k).1 e).1
    · have h3 : i ≠ 0 := by omega
      simpa [val, h3] using ((g2 k).1 e).1
  · obtain ⟨i, hi, k, rfl⟩ := W.exists_at z
    rw [W.mark_at _ hi] at h1
    rw [W.along_eq, W.step, W.step, at_ _ hi, at_ _ hi]
    simp only [both, decide_eq_true_eq] at h1
    rcases h1 with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩
    · have h3 : 0 + 1 ≤ j := by omega
      simpa [val, h3] using ((g1 k).1 e).2
    · simpa [val] using ((g2 k).1 e).2
  · rw [at_ _ (Nat.zero_le _), at_ _ jn.le]
    have h3 : j ≠ 0 := by omega
    simpa [val, h3] using ne

/-- A property kept on both sides of the cut, and the same at the two places, is constant. -/
theorem Keeps.of_cut {W : Wheel a b n P f h} {F : A → Bool} (K : W.Keeps (both j t₁ l₁ t₂ l₂) F)
    (j0 : 0 < j) (jn : j < n) (C : Cut h d t₁ l₁ t₂ l₂ k)
    (e : F (f 0 k) = F (f j (plus (turnBy d) k))) (z z' : A) : F z = F z' := by
  have off : ∀ i, i ≠ 0 → i ≠ j → ∀ k t, both j t₁ l₁ t₂ l₂ i t (label t k) = false :=
    fun i h1 h2 k t => by simp [both, h1, h2]
  have low : ∀ i, 1 ≤ i → i ≤ j → ∀ k, F (f j k) = F (f i k) := fun i h1 h2 k =>
    K.walk h2 jn.le fun l h3 h4 => off l (by omega) (by omega) k
  have high : ∀ i, j + 1 ≤ i → i ≤ n → ∀ k, F (f 0 (plus h k)) = F (f i k) := fun i h1 h2 k => by
    rw [← W.turn, Nat.zero_add]
    exact K.walk h2 le_rfl fun l h3 h4 => off l (by omega) (by omega) k
  have g1 : Glue t₁ l₁ (fun k => F (f 0 k)) fun k => F (f j k) := fun k => by
    refine ⟨fun e => ⟨K.low_at W.pos (by simp [both, e]), ?_⟩, fun e => ?_⟩
    · change F (f j _) = F (f j _)
      rw [low 1 le_rfl j0, low 1 le_rfl j0]
      exact K.high_at W.pos (by simp [both, e])
    · change F (f j k) = _
      rw [low 1 le_rfl j0]
      refine K.go_at W.pos fun t => ?_
      simp only [both, decide_eq_false_iff_not, not_or, not_and]
      refine ⟨?_, fun h1 => absurd h1 (by omega)⟩
      rintro - rfl
      rw [e]
      simp
  have g2 : Glue t₂ l₂ (fun k => F (f j k)) fun k => F (f 0 (plus h k)) := fun k => by
    refine ⟨fun e => ⟨K.low_at jn (by simp [both, e]), ?_⟩, fun e => ?_⟩
    · change F (f 0 _) = F (f 0 _)
      rw [high (j + 1) le_rfl jn, high (j + 1) le_rfl jn]
      exact K.high_at jn (by simp [both, e])
    · change F (f 0 _) = _
      rw [high (j + 1) le_rfl jn]
      refine K.go_at jn fun t => ?_
      simp only [both, decide_eq_false_iff_not, not_or, not_and]
      refine ⟨fun h1 => absurd h1 (by omega), ?_⟩
      rintro - rfl
      rw [e]
      simp
  have all := join_table _ _ _ _ _ _ _ C _ _ g1 g2 e
  have base : ∀ z, F z = F (f 0 k) := fun z => by
    obtain ⟨i, hi, l, rfl⟩ := W.exists_at z
    rcases Nat.eq_zero_or_pos i with rfl | h1
    · exact (all l).1
    rcases Nat.lt_or_ge j i with h2 | h2
    · rw [← high i h2 hi.le]
      exact (all _).1
    · rw [← low i h1 h2]
      exact (all l).2
  rw [base z, base z']

end Wheel

/-! ### The labels -/

/-- The direction of the switch `p` of a run. -/
def odd (p : ℕ) : Bool := decide (p % 2 = 1)

/-- A switch along `t` with the label `l` that arrives in the fibre `i` of the run, `κ` further,
takes no
edge of the run. -/
def Free (m : ℕ) (τ : ℕ → Bool) (i : ℕ) (κ : Fin 4) (t l : Bool) : Prop :=
  ∀ p < m, (p = i ∨ p + 1 = i) → t = odd p → τ p ≠ (label t κ ^^ l)

variable {m i : ℕ}

theorem exists_free (m i : ℕ) (τ : ℕ → Bool) (κ : Fin 4) (t : Bool) : ∃ l, Free m τ i κ t l := by
  obtain ⟨u, hu⟩ := exists_label m i τ t
  refine ⟨!(label t κ ^^ u), fun p h1 h2 h3 => ?_⟩
  rw [hu p h1 h2 h3]
  cases label t κ <;> cases u <;> decide

/-- The switch of the run along `t` at the fibre `i`, if there is one. -/
theorem exists_place (m i : ℕ) (t : Bool) : ∃ p, (∀ p' < m, (p' = i ∨ p' + 1 = i) → t = odd p' →
    p' = p) ∧ (p < m → (p = i ∨ p + 1 = i) ∧ t = odd p) := by
  by_cases h1 : ∃ p < m, (p = i ∨ p + 1 = i) ∧ t = odd p
  · obtain ⟨p, h2, h3, h4⟩ := h1
    refine ⟨p, fun p' _ h5 h6 => ?_, fun _ => ⟨h3, h4⟩⟩
    rw [h4, odd, odd, decide_eq_decide] at h6
    omega
  · exact ⟨m, fun p' h2 h3 h4 => absurd ⟨p', h2, h3, h4⟩ h1, fun h2 => absurd h2 (by omega)⟩

/-- Labels with two given values, and the last one as the first one asks. -/
theorem exists_run (hm : 2 ≤ m) (c w₁ w₂ : Bool) (p₁ p₂ : ℕ)
    (ne : p₁ < m → p₂ < m → p₁ ≠ p₂ ∧ ¬ (p₁ = 0 ∧ p₂ = m - 1) ∧ ¬ (p₂ = 0 ∧ p₁ = m - 1)) :
    ∃ τ : ℕ → Bool, (p₁ < m → τ p₁ = w₁) ∧ (p₂ < m → τ p₂ = w₂) ∧ (!τ (m - 1)) = (c ^^ τ 0) := by
  have m1 : m - 1 ≠ 0 := by omega
  let σ : ℕ → Bool := fun p => if p = p₁ then w₁ else if p = p₂ then w₂ else false
  have s1 : σ p₁ = w₁ := by simp [σ]
  have s2 : p₁ < m → p₂ < m → σ p₂ = w₂ := fun h1 h2 => by
    have := (ne h1 h2).1.symm
    simp [σ, this]
  have s2' : ¬ p₁ < m → p₂ < m → σ p₂ = w₂ := fun h1 h2 => by
    have : p₂ ≠ p₁ := by omega
    simp [σ, this]
  have s3 : p₂ < m → σ p₂ = w₂ := fun h2 => by
    by_cases h1 : p₁ < m
    exacts [s2 h1 h2, s2' h1 h2]
  by_cases h0 : p₁ = 0 ∨ p₂ = 0
  · refine ⟨fun p => if p = m - 1 then !(c ^^ σ 0) else σ p, fun h1 => ?_, fun h1 => ?_, ?_⟩
    · have : p₁ ≠ m - 1 := by rcases h0 with h0 | h0 <;> have := ne h1 <;> omega
      simp only [this, ite_false, s1]
    · have : p₂ ≠ m - 1 := by rcases h0 with h0 | h0 <;> have := fun h => ne h h1 <;> omega
      simp only [this, ite_false, s3 h1]
    · simp [m1.symm]
  · refine ⟨fun p => if p = 0 then !(c ^^ σ (m - 1)) else σ p, fun h1 => ?_, fun h1 => ?_, ?_⟩
    · have : p₁ ≠ 0 := by omega
      simp only [this, ite_false, s1]
    · have : p₂ ≠ 0 := by omega
      simp only [this, ite_false, s3 h1]
    · simp only [m1, ite_true, ite_false]
      cases c <;> cases σ (m - 1) <;> rfl

theorem move_table : ∀ (d x y : Bool) (k l : Fin 4),
    ∃ v, label d (plus v k) = x ∧ label (!d) (plus v l) = y := by decide

theorem move_table' : ∀ (d x : Bool) (k : Fin 4), ∃ v, label d (plus v k) = x := by decide

/-- **The labels.** The run has `m ≥ 5` switches, `m` odd; the two other switches arrive in the
fibres
`i₁` and `i₂`; the place `κ` of the gap `q` has to stay free, after a move `v` of the whole square.
-/
theorem exists_labels (hm : 5 ≤ m) (mo : m % 2 = 1) {i₁ i₂ q : ℕ} (hi : i₁ ≠ i₂) (hq : q < m)
    (κ₁ κ₂ κ k : Fin 4) (hh : h = 0 ∨ h = 3) (d c : Bool) :
    ∃ (τ : ℕ → Bool) (t₁ l₁ t₂ l₂ : Bool) (v : Fin 4), Cut h d t₁ l₁ t₂ l₂ (plus v k) ∧
      (!τ (m - 1)) = (c ^^ τ 0) ∧ Free m τ i₁ κ₁ t₁ l₁ ∧ Free m τ i₂ κ₂ t₂ l₂ ∧
      label (odd q) (plus v κ) ≠ τ q ∧ (t₁ = t₂ → l₁ ≠ l₂ ∧ h = 0) := by
  have nn : ∀ x : Bool, (!x) ≠ x := by decide
  have ends := exists_run (m := m) (by omega) c
  rcases hh with rfl | rfl
  swap
  · obtain ⟨τ, -, -, e⟩ := ends false false m m (fun h => absurd h (lt_irrefl _))
    obtain ⟨l₁, h1⟩ := exists_free m i₁ τ κ₁ d
    obtain ⟨l₂, h2⟩ := exists_free m i₂ τ κ₂ (!d)
    obtain ⟨v, h3⟩ := move_table' (odd q) (!τ q) κ
    exact ⟨τ, d, l₁, !d, l₂, v, Or.inr ⟨rfl, rfl, rfl⟩, e, h1, h2, by rw [h3]; exact nn _,
      fun h => absurd h.symm (nn d)⟩
  by_cases dq : odd q = d
  swap
  · have dq : odd q = !d := by revert dq; cases odd q <;> cases d <;> decide
    obtain ⟨τ, -, -, e⟩ := ends false false m m (fun h => absurd h (lt_irrefl _))
    obtain ⟨l₁, h1⟩ := exists_free m i₁ τ κ₁ d
    obtain ⟨l₂, h2⟩ := exists_free m i₂ τ κ₂ (!d)
    obtain ⟨v, h3, h4⟩ := move_table d (!l₁) (!τ q) k κ
    exact ⟨τ, d, l₁, !d, l₂, v, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, by rw [h3, Bool.not_not]⟩⟩, e, h1,
        h2,
      by rw [dq, h4]; exact nn _, fun h => absurd h.symm (nn d)⟩
  -- one switch along `d` with a label that the free gap allows
  have one_ : ∀ i (κ' : Fin 4) p, (∀ p' < m, (p' = i ∨ p' + 1 = i) → d = odd p' → p' = p) →
      (p < m → p ≠ q ∧ ¬ (p = 0 ∧ q = m - 1) ∧ ¬ (q = 0 ∧ p = m - 1)) →
      ∃ (τ : ℕ → Bool) (v : Fin 4), (!τ (m - 1)) = (c ^^ τ 0) ∧ Free m τ i κ' d false ∧
        label d (plus v k) = true ∧ label (odd q) (plus v κ) ≠ τ q := by
    intro i κ' p h1 h2
    obtain ⟨v, hv⟩ := move_table' d true k
    obtain ⟨τ, t1, t2, e⟩ := ends (!(label d κ' ^^ false)) (!label (odd q) (plus v κ)) p q
      fun h3 _ => h2 h3
    refine ⟨τ, v, e, fun p' h3 h4 h5 => ?_, hv, ?_⟩
    · obtain rfl := h1 p' h3 h4 h5
      rw [t1 h3]
      exact nn _
    · rw [t2 hq]
      exact (nn _).symm
  obtain ⟨p₁, u1, u1'⟩ := exists_place m i₁ d
  obtain ⟨p₂, u2, u2'⟩ := exists_place m i₂ d
  by_cases ok1 : p₁ < m → p₁ ≠ q ∧ ¬ (p₁ = 0 ∧ q = m - 1) ∧ ¬ (q = 0 ∧ p₁ = m - 1)
  · obtain ⟨τ, v, e, h1, h2, h3⟩ := one_ i₁ κ₁ p₁ u1 ok1
    obtain ⟨l₂, h4⟩ := exists_free m i₂ τ κ₂ (!d)
    exact ⟨τ, d, false, !d, l₂, v, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, by rw [h2]; rfl⟩⟩, e, h1, h4, h3,
      fun h => absurd h.symm (nn d)⟩
  by_cases ok2 : p₂ < m → p₂ ≠ q ∧ ¬ (p₂ = 0 ∧ q = m - 1) ∧ ¬ (q = 0 ∧ p₂ = m - 1)
  · obtain ⟨τ, v, e, h1, h2, h3⟩ := one_ i₂ κ₂ p₂ u2 ok2
    obtain ⟨l₁, h4⟩ := exists_free m i₁ τ κ₁ (!d)
    exact ⟨τ, !d, l₁, d, false, v, Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, by rw [h2]; rfl⟩)⟩, e, h4,
      h1, h3, fun h => absurd h (nn d)⟩
  -- two switches along the other direction
  obtain ⟨r₁, w1, w1'⟩ := exists_place m i₁ (!d)
  obtain ⟨r₂, w2, w2'⟩ := exists_place m i₂ (!d)
  have par : ∀ {p p' : ℕ}, d = odd p → (!d) = odd p' → p % 2 ≠ p' % 2 := by
    intro p p' h1 h2 h3
    refine nn d (h2.trans (Eq.trans ?_ h1.symm))
    simp only [odd, h3]
  have par' : ∀ {p p' : ℕ} {x : Bool}, x = odd p → x = odd p' → p % 2 = p' % 2 := by
    intro p p' x h1 h2
    have := h1.symm.trans h2
    rw [odd, odd, decide_eq_decide] at this
    omega
  obtain ⟨m1, ok1⟩ := Classical.not_imp.1 ok1
  obtain ⟨m2, ok2⟩ := Classical.not_imp.1 ok2
  obtain ⟨a1, b1⟩ := u1' m1
  obtain ⟨a2, b2⟩ := u2' m2
  obtain ⟨τ, t1, t2, e⟩ := ends (!(label (!d) κ₁ ^^ false)) (!(label (!d) κ₂ ^^ true)) r₁ r₂
    fun h1 h2 => by
      obtain ⟨a3, b3⟩ := w1' h1
      obtain ⟨a4, b4⟩ := w2' h2
      have c1 := par b1 b3
      have c2 := par b2 b4
      have c3 := par' b1 b2
      have c4 := par' b3 b4
      omega
  obtain ⟨v, h3⟩ := move_table' (odd q) (!τ q) κ
  refine ⟨τ, !d, false, !d, true, v, Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩, e,
    fun p h4 h5 h6 => ?_, fun p h4 h5 h6 => ?_, by rw [h3]; exact nn _, fun _ => ⟨by decide, rfl⟩⟩
  · obtain rfl := w1 p h4 h5 h6
    rw [t1 h4]
    exact nn _
  · obtain rfl := w2 p h4 h5 h6
    rw [t2 h4]
    exact nn _

end FibreSwitches
