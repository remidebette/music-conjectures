module

public import KnownResults.Probability.HiddenMarkovModel.Backward
public import KnownResults.Probability.HiddenMarkovModel.Viterbi
public import TauCeti.Probability.HiddenMarkovModel.ObservedPosterior
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Posterior probabilities of a hidden Markov model

For Tau Ceti's hidden Markov models `M : TauCeti.HMM S Y` on a countable state space, with a
σ-finite reference measure, this file identifies the conditional laws of the hidden states given
the observations up to time `n` under the path law `M.jointLaw`:

* `TauCeti.HMM.map_restrict_jointLaw`: for a set `H` of state records of length `n + 1`, the
  observation record restricted to the event that the state record is in `H` has density
  `v ↦ ∑' x ∈ H, jointDensity x v` against the product of the reference measures; with `H` all
  records, the law of the observation record has density the likelihood
  (`map_obsRecord_jointLaw`). So the likelihood of the observations is nonzero and finite almost
  surely (`ae_likelihood_ne_zero`, `ae_likelihood_ne_top`).
* `TauCeti.HMM.condDistrib_state_ae_eq_smoothing`: **the smoothing probabilities are the
  posterior**: almost surely, for every `t ≤ n` and every state `s`, the conditional probability
  that the state at time `t` is `s` given the observations up to `n` is
  `smoothing y n t s = forward y t s * backward y n t s / likelihood y n`.
* `TauCeti.HMM.condDistrib_stateRecord_ae_eq`: the conditional probability of a whole state
  record is its joint density divided by the likelihood, so that almost surely
  (`isMostProbablePath_iff_condDistrib`) the most probable paths of `Viterbi.lean` are exactly the
  state records of largest posterior probability; in particular the Viterbi path is one.

The identity of a conditional law with a Radon–Nikodym derivative is Tau Ceti's
`ProbabilityTheory.condDistrib_apply_ae_eq_rnDeriv`; the densities are computed here by induction
on `n` from the Markov property of the pair chain (`jointLaw_map_prefix_succ`).

## Source

L. R. Rabiner, *A tutorial on hidden Markov models and selected applications in speech
recognition*, Proc. IEEE 77 (1989), https://doi.org/10.1109/5.18626, eqs. (26)–(27) p. 263, where
`γ_t(i)` is the probability of being in state `i` at time `t` given the observations. The proofs,
and the almost-sure statements, are ours.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open Classical

namespace TauCeti.HMM

theorem measurable_fin_snoc_prod {β : Type*} [MeasurableSpace β] {n : ℕ} :
    Measurable fun q : (Fin n → β) × β ↦ (Fin.snoc q.1 q.2 : Fin (n + 1) → β) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  induction i using Fin.lastCases with
  | last => simpa using measurable_snd
  | cast j =>
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

theorem lintegral_pi_fin_one {β : Type*} [MeasurableSpace β] (μ : Measure β)
    (F : (Fin 1 → β) → ℝ≥0∞) :
    ∫⁻ u, F u ∂(Measure.pi fun _ ↦ μ) = ∫⁻ a, F (fun _ ↦ a) ∂μ :=
  ((measurePreserving_funUnique μ (Fin 1)).symm.lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _) F).symm

theorem lintegral_pi_fin_snoc {β : Type*} [MeasurableSpace β] (μ : Measure β) [SigmaFinite μ]
    {n : ℕ} (F : (Fin (n + 1) → β) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ u, F u ∂(Measure.pi fun _ ↦ μ) =
      ∫⁻ v, ∫⁻ a, F (Fin.snoc v a) ∂μ ∂(Measure.pi fun _ ↦ μ) := by
  rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ)
      (Fin.last n)).symm.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _),
    lintegral_prod_symm
      (fun z ↦ F ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ β) (Fin.last n)).symm z))
      (hF.comp (MeasurableEquiv.measurable _)).aemeasurable]
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

theorem clamp_succ_of_le {n i : ℕ} (h : i ≤ n) : Fin.clamp i (n + 1) = (Fin.clamp i n).castSucc :=
  Fin.ext (by simp [Nat.min_eq_left h, Nat.min_eq_left (h.trans n.le_succ)])

theorem fst_snoc {S Y : Type*} {n : ℕ} (w : Fin (n + 1) → S × Y) (p : S × Y) :
    (fun i ↦ ((Fin.snoc w p : Fin (n + 2) → S × Y) i).1) = Fin.snoc (fun i ↦ (w i).1) p.1 := by
  funext i
  induction i using Fin.lastCases <;> simp

theorem snd_snoc {S Y : Type*} {n : ℕ} (w : Fin (n + 1) → S × Y) (p : S × Y) :
    (fun i ↦ ((Fin.snoc w p : Fin (n + 2) → S × Y) i).2) = Fin.snoc (fun i ↦ (w i).2) p.2 := by
  funext i
  induction i using Fin.lastCases <;> simp

variable {S Y : Type*} [MeasurableSpace Y] (M : HMM S Y)

/-- The joint density of a state record `x` and an observation record `v` of length `n + 1`. -/
def recordDensity (n : ℕ) (x : Fin (n + 1) → S) (v : Fin (n + 1) → Y) : ℝ≥0∞ :=
  M.jointDensity (fun i ↦ x (Fin.clamp i n)) (fun i ↦ v (Fin.clamp i n)) n

@[fun_prop]
theorem measurable_recordDensity (n : ℕ) (x : Fin (n + 1) → S) :
    Measurable (M.recordDensity n x) :=
  M.measurable_jointDensity_clamp _ n

theorem recordDensity_snoc (n : ℕ) (x : Fin (n + 1) → S) (s : S) (v : Fin (n + 1) → Y) (a : Y) :
    M.recordDensity (n + 1) (Fin.snoc x s) (Fin.snoc v a) =
      M.recordDensity n x v * M.trans (x (Fin.last n)) s * M.dens s a := by
  rw [recordDensity, M.jointDensity_snoc_clamp,
    M.jointDensity_congr (x' := fun i ↦ x (Fin.clamp i n)) (y' := fun i ↦ v (Fin.clamp i n))
      (fun _ _ ↦ rfl) (fun i hi ↦ by simp [clamp_succ_of_le hi])]
  simp [recordDensity, Fin.clamp_eq_last]

theorem recordDensity_zero (x : Fin 1 → S) (v : Fin 1 → Y) :
    M.recordDensity 0 x v = M.init (x 0) * M.dens (x 0) (v 0) := by
  simp [recordDensity, Fin.clamp_eq_last]

variable [MeasurableSpace S] [Countable S] [DiscreteMeasurableSpace S]

/-- The law of the state-observation pairs up to time `n`. -/
def recordLaw (n : ℕ) : Measure (Fin (n + 1) → S × Y) :=
  M.jointLaw.map fun ω i ↦ ω i

theorem recordLaw_zero :
    M.recordLaw 0 = (M.init.toMeasure ⊗ₘ M.emitKernel).map fun p (_ : Fin 1) ↦ p := by
  rw [← jointLaw_map_eval_zero, Measure.map_map (g := fun p (_ : Fin 1) ↦ p)
    (f := fun ω : ℕ → S × Y ↦ ω 0) (by fun_prop) (by fun_prop), recordLaw]
  congr 1
  funext ω i
  rw [Fin.fin_one_eq_zero i]
  rfl

theorem recordLaw_succ (n : ℕ) :
    M.recordLaw (n + 1) = (M.recordLaw n ⊗ₘ M.pairKernel.comap
      (fun w : Fin (n + 1) → S × Y ↦ w (Fin.last n)) (measurable_pi_apply _)).map
        fun q ↦ Fin.snoc q.1 q.2 := by
  simp only [recordLaw]
  rw [← jointLaw_map_prefix_succ, Measure.map_map measurable_fin_snoc_prod (by fun_prop)]
  congr 1
  funext ω i
  induction i using Fin.lastCases with
  | last => simp
  | cast j => simp

instance (n : ℕ) : IsProbabilityMeasure (M.recordLaw n) :=
  inferInstanceAs (IsProbabilityMeasure (M.jointLaw.map _))

theorem measurableSet_stateRecord_eq {n : ℕ} (x : Fin (n + 1) → S) :
    MeasurableSet {w : Fin (n + 1) → S × Y | (fun i ↦ (w i).1) = x} :=
  (by fun_prop : Measurable fun w : Fin (n + 1) → S × Y ↦ fun i ↦ (w i).1)
    (measurableSet_singleton x)

variable [SigmaFinite M.ref]

/-- The observation record restricted to the event that the state record is `x` has density
`recordDensity n x` against the product of the reference measures. -/
theorem map_restrict_recordLaw (n : ℕ) (x : Fin (n + 1) → S) :
    ((M.recordLaw n).restrict {w | (fun i ↦ (w i).1) = x}).map (fun w i ↦ (w i).2) =
      (Measure.pi fun _ : Fin (n + 1) ↦ M.ref).withDensity (M.recordDensity n x) := by
  induction n with
  | zero =>
    ext B hB
    rw [Measure.map_apply (by fun_prop) hB,
      Measure.restrict_apply' (measurableSet_stateRecord_eq x),
      withDensity_apply _ hB, recordLaw_zero, Measure.map_apply (by fun_prop)
        ((by fun_prop : Measurable fun w : Fin 1 → S × Y ↦ fun i ↦ (w i).2) hB |>.inter
          (measurableSet_stateRecord_eq x))]
    have hC : MeasurableSet {a : Y | (fun _ : Fin 1 ↦ a) ∈ B} :=
      (by fun_prop : Measurable fun a : Y ↦ fun _ : Fin 1 ↦ a) hB
    have hset : (fun p (_ : Fin 1) ↦ p) ⁻¹' ((fun w i ↦ (w i).2) ⁻¹' B ∩
        {w : Fin 1 → S × Y | (fun i ↦ (w i).1) = x}) =
          {x 0} ×ˢ {a : Y | (fun _ : Fin 1 ↦ a) ∈ B} := by
      ext ⟨s, a⟩
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_prod, mem_singleton_iff]
      rw [and_comm, funext_iff, Fin.forall_fin_one]
    rw [hset, Measure.compProd_apply_prod (measurableSet_singleton _) hC, lintegral_singleton,
      emitKernel_apply' _ _ hC, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      ← lintegral_indicator hC, ← lintegral_indicator hB, lintegral_pi_fin_one]
    rw [mul_comm, ← lintegral_const_mul' _ _ (PMF.apply_ne_top _ _)]
    congr 1
    funext a
    simp only [indicator_apply, mem_ofPred_eq,
      recordDensity_zero]
    split_ifs <;> simp
  | succ n ih =>
    obtain ⟨x, s, rfl⟩ : ∃ (x' : Fin (n + 1) → S) (s : S), x = Fin.snoc x' s :=
      ⟨Fin.init x, x (Fin.last _), (Fin.snoc_init_self x).symm⟩
    ext B hB
    set G : (Fin (n + 1) → Y) → ℝ≥0∞ := fun v ↦ M.trans (x (Fin.last n)) s *
      ∫⁻ a, B.indicator 1 (Fin.snoc v a : Fin (n + 2) → Y) * M.dens s a ∂M.ref with hGdef
    have hG : Measurable G := by
      refine measurable_const.mul ?_
      exact Measurable.lintegral_prod_right'
        (f := fun q : (Fin (n + 1) → Y) × Y ↦
          B.indicator 1 (Fin.snoc q.1 q.2 : Fin (n + 2) → Y) * (M.dens s q.2 : ℝ≥0∞))
        (((measurable_const.indicator hB).comp measurable_fin_snoc_prod).mul (by fun_prop))
    have hobs : Measurable fun w : Fin (n + 1) → S × Y ↦ fun i ↦ (w i).2 := by fun_prop
    have hset : MeasurableSet ((fun w i ↦ (w i).2) ⁻¹' B ∩
        {w : Fin (n + 2) → S × Y | (fun i ↦ (w i).1) = Fin.snoc x s}) :=
      ((by fun_prop : Measurable fun w : Fin (n + 2) → S × Y ↦ fun i ↦ (w i).2) hB).inter
        (measurableSet_stateRecord_eq _)
    rw [Measure.map_apply (by fun_prop) hB,
      Measure.restrict_apply' (measurableSet_stateRecord_eq _), withDensity_apply _ hB,
      recordLaw_succ, Measure.map_apply measurable_fin_snoc_prod hset,
      Measure.compProd_apply (measurable_fin_snoc_prod hset)]
    have key : ∀ w : Fin (n + 1) → S × Y,
        (M.pairKernel.comap (fun w : Fin (n + 1) → S × Y ↦ w (Fin.last n))
          (measurable_pi_apply _)) w (Prod.mk w ⁻¹' ((fun q ↦ Fin.snoc q.1 q.2) ⁻¹'
            ((fun w i ↦ (w i).2) ⁻¹' B ∩
              {w : Fin (n + 2) → S × Y | (fun i ↦ (w i).1) = Fin.snoc x s}))) =
        {w : Fin (n + 1) → S × Y | (fun i ↦ (w i).1) = x}.indicator
          (fun w ↦ G fun i ↦ (w i).2) w := by
      intro w
      rw [Kernel.comap_apply, pairKernel_apply]
      by_cases hw : (fun i ↦ (w i).1) = x
      · have hm : Measurable fun a : Y ↦ (Fin.snoc (fun i ↦ (w i).2) a : Fin (n + 2) → Y) :=
          measurable_fin_snoc_prod.comp (measurable_const.prodMk measurable_id :
            Measurable fun a : Y ↦ ((fun i ↦ (w i).2), a))
        have hC : MeasurableSet {a : Y | (Fin.snoc (fun i ↦ (w i).2) a : Fin (n + 2) → Y) ∈ B} :=
          hm hB
        have hS : Prod.mk w ⁻¹' ((fun q ↦ Fin.snoc q.1 q.2) ⁻¹'
            ((fun w i ↦ (w i).2) ⁻¹' B ∩
              {w : Fin (n + 2) → S × Y | (fun i ↦ (w i).1) = Fin.snoc x s})) =
            {s} ×ˢ {a : Y | (Fin.snoc (fun i ↦ (w i).2) a : Fin (n + 2) → Y) ∈ B} := by
          ext ⟨s', a⟩
          simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_singleton_iff,
            fst_snoc, snd_snoc, hw, Fin.snoc_inj, true_and]
          exact and_comm
        have hlast : (w (Fin.last n)).1 = x (Fin.last n) := congrFun hw _
        rw [hS, Measure.compProd_apply_prod (measurableSet_singleton _) hC, lintegral_singleton,
          emitKernel_apply' _ _ hC, transKernel_apply_singleton,
          indicator_of_mem (show w ∈ {w : Fin (n + 1) → S × Y | (fun i ↦ (w i).1) = x} from hw),
          hlast, mul_comm, ← lintegral_indicator hC]
        simp only [hGdef]
        congr 1
        congr 1
        funext a
        simp only [indicator_apply, mem_ofPred_eq, Pi.one_apply]
        split_ifs <;> simp
      · rw [indicator_of_notMem (show w ∉ {w : Fin (n + 1) → S × Y | (fun i ↦ (w i).1) = x}
          from hw)]
        convert measure_empty (μ := M.transKernel (w (Fin.last n)).1 ⊗ₘ M.emitKernel)
        ext ⟨s', a⟩
        simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, fst_snoc, Fin.snoc_inj,
          mem_empty_iff_false, iff_false, not_and]
        intros
        simp_all
    rw [lintegral_congr key, lintegral_indicator (measurableSet_stateRecord_eq x),
      ← lintegral_map hG hobs, ih, lintegral_withDensity_eq_lintegral_mul _
        (M.measurable_recordDensity n x) hG, ← lintegral_indicator hB,
      lintegral_pi_fin_snoc _ _ ((M.measurable_recordDensity _ _).indicator hB)]
    congr 1
    funext v
    simp only [hGdef, Pi.mul_apply]
    rw [← lintegral_const_mul' _ _ (PMF.apply_ne_top _ _),
      ← lintegral_const_mul' (M.recordDensity n x v) _ (M.jointDensity_ne_top _ _ _)]
    congr 1
    funext a
    simp only [indicator_apply, Pi.one_apply, recordDensity_snoc]
    split_ifs <;> simp [recordDensity, mul_assoc]


/-- For a set `H` of state records, the observation record restricted to the event that the
state record is in `H` has density `v ↦ ∑' x ∈ H, recordDensity n x v` against the product of the
reference measures. -/
theorem map_restrict_jointLaw (n : ℕ) (H : Set (Fin (n + 1) → S)) :
    (M.jointLaw.restrict ((fun ω (i : Fin (n + 1)) ↦ (ω i).1) ⁻¹' H)).map
        (fun ω (i : Fin (n + 1)) ↦ (ω i).2) =
      (Measure.pi fun _ : Fin (n + 1) ↦ M.ref).withDensity
        (fun v ↦ ∑' x, if x ∈ H then M.recordDensity n x v else 0) := by
  have hpre : Measurable fun (ω : ℕ → S × Y) (i : Fin (n + 1)) ↦ ω i := by fun_prop
  have hfst : Measurable fun w : Fin (n + 1) → S × Y ↦ fun i ↦ (w i).1 := by fun_prop
  have hsnd : Measurable fun w : Fin (n + 1) → S × Y ↦ fun i ↦ (w i).2 := by fun_prop
  have h1 : (M.jointLaw.restrict ((fun ω (i : Fin (n + 1)) ↦ (ω i).1) ⁻¹' H)).map
      (fun ω (i : Fin (n + 1)) ↦ (ω i).2) =
      ((M.recordLaw n).restrict ((fun w i ↦ (w i).1) ⁻¹' H)).map (fun w i ↦ (w i).2) := by
    rw [recordLaw, Measure.restrict_map hpre (hfst (Set.to_countable H).measurableSet),
      Measure.map_map hsnd hpre]
    rfl
  have hU : (fun w : Fin (n + 1) → S × Y ↦ fun i ↦ (w i).1) ⁻¹' H =
      ⋃ x, {w | (fun i ↦ (w i).1) = x ∧ x ∈ H} := by
    ext w
    simp
  have hm : ∀ x : Fin (n + 1) → S,
      MeasurableSet {w : Fin (n + 1) → S × Y | (fun i ↦ (w i).1) = x ∧ x ∈ H} := fun x ↦ by
    by_cases hx : x ∈ H
    · simpa [hx] using measurableSet_stateRecord_eq x
    · simp [hx]
  have hd : Pairwise (Function.onFun Disjoint fun x : Fin (n + 1) → S ↦
      {w : Fin (n + 1) → S × Y | (fun i ↦ (w i).1) = x ∧ x ∈ H}) := by
    intro x x' hxx'
    refine Set.disjoint_left.2 fun w hw hw' ↦ hxx' ?_
    exact hw.1.symm.trans hw'.1
  rw [h1, hU, Measure.restrict_iUnion hd hm, Measure.map_sum hsnd.aemeasurable]
  have hmeas : ∀ x : Fin (n + 1) → S,
      Measurable fun v ↦ if x ∈ H then M.recordDensity n x v else 0 := fun x ↦ by
    by_cases hx : x ∈ H
    · simpa [hx] using M.measurable_recordDensity n x
    · simp [hx]
  have h2 : (fun v : Fin (n + 1) → Y ↦ ∑' x, if x ∈ H then M.recordDensity n x v else 0) =
      ∑' x, fun v ↦ if x ∈ H then M.recordDensity n x v else 0 := by
    funext v
    rw [ENNReal.tsum_apply]
  rw [h2, withDensity_tsum hmeas]
  congr 1
  funext x
  by_cases hx : x ∈ H
  · simp only [hx, and_true, ↓reduceIte]
    exact M.map_restrict_recordLaw n x
  · simp [hx]

/-- The law of the observation record up to time `n` has density the likelihood against the
product of the reference measures. -/
theorem map_obsRecord_jointLaw (n : ℕ) :
    M.jointLaw.map (fun ω (i : Fin (n + 1)) ↦ (ω i).2) =
      (Measure.pi fun _ : Fin (n + 1) ↦ M.ref).withDensity
        (fun v ↦ M.likelihood (fun i ↦ v (Fin.clamp i n)) n) := by
  have := M.map_restrict_jointLaw n univ
  simp only [preimage_univ, Measure.restrict_univ, mem_univ, ↓reduceIte] at this
  rw [this]
  congr 1
  funext v
  rw [likelihood_eq_tsum]
  rfl

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] [SigmaFinite M.ref] in
theorem measurable_likelihood_clamp (n : ℕ) :
    Measurable fun v : Fin (n + 1) → Y ↦ M.likelihood (fun i ↦ v (Fin.clamp i n)) n :=
  (M.measurable_likelihood n).comp (by fun_prop)

instance (n : ℕ) : IsProbabilityMeasure ((Measure.pi fun _ : Fin (n + 1) ↦ M.ref).withDensity
    (fun v ↦ M.likelihood (fun i ↦ v (Fin.clamp i n)) n)) := by
  rw [← map_obsRecord_jointLaw]
  infer_instance

/-- Almost surely the likelihood of the observations is nonzero. -/
theorem ae_likelihood_ne_zero (n : ℕ) :
    ∀ᵐ v ∂(M.jointLaw.map fun ω (i : Fin (n + 1)) ↦ (ω i).2),
      M.likelihood (fun i ↦ v (Fin.clamp i n)) n ≠ 0 := by
  rw [map_obsRecord_jointLaw, ae_withDensity_iff (M.measurable_likelihood_clamp n)]
  exact .of_forall fun _ h ↦ h

theorem ae_likelihood_lt_top_pi (n : ℕ) :
    ∀ᵐ v ∂(Measure.pi fun _ : Fin (n + 1) ↦ M.ref),
      M.likelihood (fun i ↦ v (Fin.clamp i n)) n < ∞ := by
  refine ae_lt_top (M.measurable_likelihood_clamp n) ?_
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
  exact measure_ne_top _ _

/-- Almost surely the likelihood of the observations is finite. -/
theorem ae_likelihood_ne_top (n : ℕ) :
    ∀ᵐ v ∂(M.jointLaw.map fun ω (i : Fin (n + 1)) ↦ (ω i).2),
      M.likelihood (fun i ↦ v (Fin.clamp i n)) n ≠ ∞ := by
  rw [map_obsRecord_jointLaw, ae_withDensity_iff (M.measurable_likelihood_clamp n)]
  filter_upwards [M.ae_likelihood_lt_top_pi n] with v hv _ using hv.ne

omit [MeasurableSpace S] [Countable S] [DiscreteMeasurableSpace S] [SigmaFinite M.ref] in
/-- The derivative of the measure with density `f` with respect to the finite measure with
density `L ≥ f` is `f / L`. -/
theorem rnDeriv_withDensity_of_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f L : α → ℝ≥0∞} (hf : Measurable f) (hL : Measurable L) (hfL : ∀ a, f a ≤ L a)
    [IsFiniteMeasure (μ.withDensity L)] :
    (μ.withDensity f).rnDeriv (μ.withDensity L) =ᵐ[μ.withDensity L] fun a ↦ f a / L a := by
  have hLt : ∀ᵐ a ∂μ, L a < ∞ := by
    refine ae_lt_top hL ?_
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
    exact measure_ne_top _ _
  have : μ.withDensity f = (μ.withDensity L).withDensity fun a ↦ f a / L a := by
    rw [show (fun a ↦ f a / L a) = f / L from rfl, ← withDensity_mul _ hL (hf.div hL)]
    refine withDensity_congr_ae ?_
    filter_upwards [hLt] with a ha
    exact (ENNReal.mul_div_cancel' (fun h0 ↦ le_antisymm (h0 ▸ hfL a) zero_le)
      (fun h ↦ absurd h ha.ne)).symm
  rw [this]
  exact Measure.rnDeriv_withDensity _ (hf.div hL)

/-- Conditional probabilities of events on the state record, given the observations. -/
theorem condDistrib_ae_eq_div [Nonempty S] (n : ℕ) {Z : Type*} [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z] {g : (ℕ → S × Y) → Z} (hg : Measurable g) {A : Set Z}
    (hA : MeasurableSet A) (H : Set (Fin (n + 1) → S))
    (hH : g ⁻¹' A = (fun ω (i : Fin (n + 1)) ↦ (ω i).1) ⁻¹' H) :
    ∀ᵐ v ∂(M.jointLaw.map fun ω (i : Fin (n + 1)) ↦ (ω i).2),
      condDistrib g (fun ω (i : Fin (n + 1)) ↦ (ω i).2) M.jointLaw v A =
        (∑' x, if x ∈ H then M.recordDensity n x v else 0) /
          M.likelihood (fun i ↦ v (Fin.clamp i n)) n := by
  have h1 := condDistrib_apply_ae_eq_rnDeriv M.jointLaw
    (f := fun ω (i : Fin (n + 1)) ↦ (ω i).2)
    (by fun_prop : Measurable fun (ω : ℕ → S × Y) (i : Fin (n + 1)) ↦ (ω i).2).aemeasurable
    hg.aemeasurable hA
  rw [hH, map_restrict_jointLaw, map_obsRecord_jointLaw] at h1
  rw [map_obsRecord_jointLaw]
  have hmeas : Measurable fun v : Fin (n + 1) → Y ↦
      ∑' x, if x ∈ H then M.recordDensity n x v else 0 :=
    Measurable.tsum fun x ↦ by
      by_cases hx : x ∈ H
      · simpa [hx] using M.measurable_recordDensity n x
      · simp [hx]
  have hle : ∀ v : Fin (n + 1) → Y, (∑' x, if x ∈ H then M.recordDensity n x v else 0) ≤
      M.likelihood (fun i ↦ v (Fin.clamp i n)) n := fun v ↦ by
    rw [likelihood_eq_tsum]
    exact tsum_le_tsum fun x ↦ by split_ifs <;> simp [recordDensity]
  filter_upwards [h1, rnDeriv_withDensity_of_le _ hmeas (M.measurable_likelihood_clamp n) hle]
    with v h1 h2
  rw [h1, h2]

/-- **The smoothing probabilities are the posterior** (Rabiner (27)): almost surely, for every
state `s`, the conditional probability that the state at time `t ≤ n` is `s` given the
observations up to time `n` is `smoothing y n t s`, for `y` the observations. -/
theorem condDistrib_state_ae_eq_smoothing [Nonempty S] {n t : ℕ} (h : t ≤ n) :
    ∀ᵐ v ∂(M.jointLaw.map fun ω (i : Fin (n + 1)) ↦ (ω i).2), ∀ s,
      condDistrib (fun ω ↦ (ω t).1) (fun ω (i : Fin (n + 1)) ↦ (ω i).2) M.jointLaw v {s} =
        M.smoothing (fun i ↦ v (Fin.clamp i n)) n t s := by
  rw [ae_all_iff]
  intro s
  filter_upwards [M.condDistrib_ae_eq_div n (g := fun ω ↦ (ω t).1) (by fun_prop)
    (measurableSet_singleton s) {x | x ⟨t, Nat.lt_succ_of_le h⟩ = s} (by ext ω; simp)] with v hv
  rw [hv, smoothing, M.forward_mul_backward_eq_tsum _ h]
  rfl

/-- The conditional probability of a whole state record given the observations is its joint
density divided by the likelihood. -/
theorem condDistrib_stateRecord_ae_eq [Nonempty S] (n : ℕ) :
    ∀ᵐ v ∂(M.jointLaw.map fun ω (i : Fin (n + 1)) ↦ (ω i).2), ∀ x,
      condDistrib (fun ω (i : Fin (n + 1)) ↦ (ω i).1) (fun ω (i : Fin (n + 1)) ↦ (ω i).2)
        M.jointLaw v {x} =
        M.recordDensity n x v / M.likelihood (fun i ↦ v (Fin.clamp i n)) n := by
  rw [ae_all_iff]
  intro x
  filter_upwards [M.condDistrib_ae_eq_div n (g := fun ω (i : Fin (n + 1)) ↦ (ω i).1)
    (by fun_prop) (measurableSet_singleton x) {x} rfl] with v hv
  rw [hv]
  congr 1
  rw [tsum_eq_single x fun x' hx' ↦ by simp [hx']]
  simp

/-- **The most probable paths are the paths of largest posterior probability**: almost surely,
a state record is a most probable path for the observations (`IsMostProbablePath`, largest joint
density) if and only if no state record has a larger conditional probability given the
observations. In particular the Viterbi path has the largest posterior probability. -/
theorem isMostProbablePath_iff_condDistrib [Nonempty S] (n : ℕ) :
    ∀ᵐ v ∂(M.jointLaw.map fun ω (i : Fin (n + 1)) ↦ (ω i).2), ∀ x,
      M.IsMostProbablePath (fun i ↦ v (Fin.clamp i n)) n x ↔
        ∀ x', condDistrib (fun ω (i : Fin (n + 1)) ↦ (ω i).1)
            (fun ω (i : Fin (n + 1)) ↦ (ω i).2) M.jointLaw v {x'} ≤
          condDistrib (fun ω (i : Fin (n + 1)) ↦ (ω i).1)
            (fun ω (i : Fin (n + 1)) ↦ (ω i).2) M.jointLaw v {x} := by
  filter_upwards [M.condDistrib_stateRecord_ae_eq n, M.ae_likelihood_ne_zero n,
    M.ae_likelihood_ne_top n] with v hv h0 htop x
  simp only [hv, IsMostProbablePath]
  refine forall_congr' fun x' ↦ ?_
  rw [ENNReal.div_le_iff h0 htop, ENNReal.div_mul_cancel h0 htop]
  rfl

end TauCeti.HMM
