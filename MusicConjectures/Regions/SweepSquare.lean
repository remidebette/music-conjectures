module

public import MusicConjectures.Regions.Data.SweepSquareData
public import MusicConjectures.Regions.SweepRegions
public import MusicConjectures.Regions.SweepStep

/-!
# The 12-note clock, square touching: the 747 regions again, by a sweep along the values

Source: MathOverflow question 92966 (D. Feldman, 2012); summary in our own words in
`notes/problems/mo-92966.md`, with the proof on paper in its section "Steps 4 and 3 by a sweep,
12 notes".

`count_twelve` has the statement of `TwelveNotes.count_twelve`: up to translation there are
exactly 747 regions (connected sets of cells with each note of the 12-note clock once) of the
pads `noteLattice 12 4 3` with square touching. The proof is a second one, much lighter for the
kernel (about 30 s for the file instead of about 5 min):
* the chart of the square pads: the cell `(a, b)` has the value `4a + 3b` and the turn
  `-(a + b)`; cells touch exactly when their values are `3` or `4` apart and their turns `1`
  apart (`chart`);
* the turns allowed for each gap, proved from paths of at most 11 steps (`okSound`);
* the window machine of `scripts/gen_sweep_tables.py` (`SweepSquareData`, 222 states), checked
  by the kernel against the move `stepS` of `SweepStep` (`step_machine`);
* the count of the words of 44 letters that it accepts with every note once, by the search of
  `SweepCount` (`cntM_count`, 98,000 nodes or so), and `count_of_machine` of `SweepRegions`.

Ours (no source): the statement in this form, the method and the proof.
-/

@[expose] public section

namespace Regions.Sweep.Square

open Regions.Sweep SweepSquareData FundamentalDomains NoteGrid Pointwise

/-- Touching on the square pads: values `3` or `4` apart, one turn down. -/
def kappa : ℕ → Option ℤ
  | 3 => some (-1)
  | 4 => some (-1)
  | _ => none

/-- The turns allowed for each gap. -/
def ok : ℕ → ℤ → Bool
  | 1, e => decide (-1 ≤ e ∧ e ≤ 1)
  | 2, e => decide (-2 ≤ e ∧ e ≤ 1)
  | 3, e => decide (-2 ≤ e ∧ e ≤ 0)
  | 4, e => decide (-2 ≤ e ∧ e ≤ 0)
  | _, _ => false

/-- The moves of the machine agree with `stepS`, up to the names of the pieces. -/
theorem step_machine : machine.StepOK 3 2 kappa ok 4 = true := by
  decide +kernel

/-- The flags `live` and `fin` of the table are sound (`Machine.BitsOK`). -/
theorem bits_machine : machine.BitsOK 4 := by
  unfold Machine.BitsOK; decide +kernel

instance (n : ℕ) (s : Option St) : Decidable (Accepting n s) := by
  unfold Accepting; infer_instance

/-- The flag `acc` of the table says exactly which states accept. -/
theorem acc_machine : ∀ i : Fin 222, machine.accB i = decide (Accepting 3 (machine.code i)) := by
  decide +kernel

/-- The search, run by the kernel. -/
theorem cntM_count : cntM machine 12 4 44 0 0 1 = 747 := by
  decide +kernel

/-- The words of 44 letters that the machine accepts with every note once: 747. -/
theorem accCard_count :
    accCard (stepC (L := 4) machine 12) (accC machine 12) 44 (0, 0, 1) = 747 := by
  rw [← cnt_eq bits_machine, ← cntM_eq, cntM_count]

/-! ### The machine and the grid -/

theorem spec_all (i : ℕ) (x : Letter 4) :
    Spec 3 2 kappa ok (machine.code i) x (machine.code (machine.qstep i x)) :=
  Machine.spec_of_stepOK step_machine i x

theorem acc_all (i : ℕ) : machine.accB i = true ↔ Accepting 3 (machine.code i) := by
  by_cases hi : i < 222
  · rw [acc_machine ⟨i, hi⟩, decide_eq_true_iff]
  · have h : machine.size ≤ i := by simp [machine]; omega
    rw [machine.accB_of_le h, machine.code_of_le h]
    simp [Accepting, isWin]

theorem kappa_eq_some {d : ℕ} {e : ℤ} : kappa d = some e ↔ (d = 3 ∨ d = 4) ∧ e = -1 := by
  unfold kappa
  split <;> simp_all [eq_comm]

theorem kappaNear : KappaNear 3 kappa := fun d hd => by
  unfold kappa; split <;> first | omega | rfl

/-- A reach on the square pads: `p` and `q` steps of `3` and `4` up, `r` and `s` down. -/
theorem reach_square {ℓ : ℕ} {a b : ℤ} (h : Reach kappa ℓ a b) :
    ∃ p q r s : ℕ, p + q + r + s ≤ ℓ ∧ a = 3 * p + 4 * q - 3 * r - 4 * s ∧
      b = -(p : ℤ) - q + r + s := by
  induction h with
  | zero ℓ => exact ⟨0, 0, 0, 0, by simp⟩
  | up _ hk ih =>
    obtain ⟨p, q, r, s, h1, h2, h3⟩ := ih
    obtain ⟨hd | hd, rfl⟩ := kappa_eq_some.1 hk <;> subst hd
    · exact ⟨p + 1, q, r, s, by omega, by push_cast; omega, by push_cast; omega⟩
    · exact ⟨p, q + 1, r, s, by omega, by push_cast; omega, by push_cast; omega⟩
  | down _ hk ih =>
    obtain ⟨p, q, r, s, h1, h2, h3⟩ := ih
    obtain ⟨hd | hd, rfl⟩ := kappa_eq_some.1 hk <;> subst hd
    · exact ⟨p, q, r + 1, s, by omega, by push_cast; omega, by push_cast; omega⟩
    · exact ⟨p, q, r, s + 1, by omega, by push_cast; omega, by push_cast; omega⟩

/-- **The turns allowed are sound**: in a region of 12 cells, two cells at most 4 values apart
have turns as `ok` says. -/
theorem okSound : OkSound 3 kappa ok 12 := by
  apply okSound_of_reach
  intro d e hr h1 h4
  obtain ⟨p, q, r, s, hl, ha, hb⟩ := reach_square hr
  have hd : d.toNat = 1 ∨ d.toNat = 2 ∨ d.toNat = 3 ∨ d.toNat = 4 := by omega
  rcases hd with hd | hd | hd | hd <;> rw [hd] <;> simp only [ok, decide_eq_true_eq] <;> omega

theorem range_ok (d : ℕ) (e : ℤ) (h1 : 1 ≤ d) (h4 : d ≤ 3 + 1) (h : ok d e = true) :
    0 ≤ e + 2 ∧ e + 2 < (4 : ℕ) := by
  have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp only [ok, decide_eq_true_eq] at h <;> omega

/-- The chart of the square pads: value `4a + 3b`, turn `-(a + b)`. -/
def chart : Chart (grid 2) kappa where
  val x := 4 * x 0 + 3 * x 1
  turn x := -(x 0 + x 1)
  pos v k := toV (v + 3 * k, -v - 4 * k)
  val_pos v k := by simp only [toV_apply_zero, toV_apply_one]; ring
  turn_pos v k := by simp only [toV_apply_zero, toV_apply_one]; ring
  pos_val_turn x := by
    rw [← toV_surjective x]; simp only [toV_apply_zero, toV_apply_one]; congr 1; ext <;> simp <;> ring
  val_add x y := by simp only [Pi.add_apply]; ring
  turn_add x y := by simp only [Pi.add_apply]; ring
  adj_iff v k v' k' := by
    rw [grid_adj_toV_iff]
    simp only [squareDirs, List.mem_cons, List.not_mem_nil, or_false, toV_injective.eq_iff,
      Prod.ext_iff, Prod.fst_add, Prod.snd_add, kappa_eq_some]
    constructor
    · rintro ⟨⟨a, b⟩, hd, h1, h2⟩
      simp only at hd h1 h2
      rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · rintro (⟨h1, h2 | h2, h3⟩ | ⟨h1, h2 | h2, h3⟩)
      · exact ⟨(0, 1), by simp, by simp only; omega, by simp only; omega⟩
      · exact ⟨(1, 0), by simp, by simp only; omega, by simp only; omega⟩
      · exact ⟨(0, -1), by simp, by simp only; omega, by simp only; omega⟩
      · exact ⟨(-1, 0), by simp, by simp only; omega, by simp only; omega⟩

theorem chart_note : chart.NoteOK 12 4 3 := fun x => by
  simp [chart, noteHom]

theorem noteHom_surjective : Function.Surjective (noteHom 12 4 3) := by
  intro z
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
  refine ⟨toV (k, -k), ?_⟩
  simp only [noteHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toV_apply_zero, toV_apply_one]
  congr 1
  ring

/-- **The count on the 12-note clock, square touching** (the statement of
`TwelveNotes.count_twelve`, proved by the sweep). Up to translation there are exactly 747
connected fundamental domains of the cells carrying the note of the origin (steps 4 and 3). -/
theorem count_twelve : ∃ F : Finset (Finset (Fin 2 → ℤ)), F.card = 747 ∧
    (∀ E ∈ F, IsConnectedDomain (noteLattice 12 4 3) E) ∧
    ∀ D, IsConnectedDomain (noteLattice 12 4 3) D → ∃! E, E ∈ F ∧ ∃ a : Fin 2 → ℤ, D = a +ᵥ E := by
  rw [← accCard_count]
  exact count_of_machine (C := chart) (o := 2) chart_note noteHom_surjective transInv_grid
    kappaNear okSound (N := 44) (by norm_num) range_ok machine spec_all acc_all
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Regions.Sweep.Square
