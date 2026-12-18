# Tau Ceti roadmap 3425: signal detection in Gaussian noise (closed)

The Tau Ceti roadmap pull request https://github.com/TauCetiProject/TauCetiRoadmap/pull/3425
(*SignalDetectionInGaussianNoise*, by Brett Koonce, branch `signal-detection-gaussian-noise` of
brettkoonce/TauCetiRoadmap, last head `063bbb5`) was closed unmerged on 2026-12-17 as outside
Tau Ceti's scope. Its `Suggested.lean` is copied in this folder under its Apache-2.0 licence, not
built here. **Every target there is a `sorry`: nothing is proved.** Its README (proof routes) is
not copied; below, in our words, are its targets, how it planned to prove them, and where they
stand at our pin (Mathlib, PaperLib, cslib, Tau Ceti, our library).

Sources it names: R. Nowak, *ECE 830 Statistical Signal Processing*, University of
Wisconsin–Madison, Fall 2010, Lecture 8 (scribe F. Ju): §1, §1.3, §3, Example 4; Fall 2011,
Lecture 6: Lemma 1, §1.1. E. Modiano, *16.36 Communication Systems Engineering*, MIT, Lectures 8
and 9 (matched filter). P. Schniter, *Non-coherent Detection of an AM Signal in Additive White
Gaussian Noise*, EE806 handout: slides "Likelihood ratio", "Envelope Detector", "Probability of
False Alarm", "Probability of Detection". B. Allen, W. G. Anderson, P. R. Brady, D. A. Brown and
J. D. E. Creighton, *FINDCHIRP*, Phys. Rev. D 85 (2012) 122006, arXiv:gr-qc/0509116v2: §IV,
Eqs. (4.1)–(4.2). T. Fawcett, *An introduction to ROC analysis*, Pattern Recognition Letters 27
(2006) 861–874: §5, p. 867, Fig. 6; §7, p. 868. C. Medlock and A. Oppenheim, *Optimal ROC curves
from score variable threshold tests*, arXiv:2012.08391v1: §1, §3, Eq. (7). (Which theorem goes
with which target: see the roadmap's README at the commit above.)

Words used below. A *matched filter* correlates the observation with the known signal, weighted
by the inverse noise covariance; its *deflection* `d` is the signal-to-noise ratio it achieves. A
*test* decides "signal present" from the observation; its *false-alarm probability* is the chance
it says so on noise alone, its *detection probability* the chance it says so when the signal is
there. The *ROC curve* (receiver operating characteristic) plots the best detection probability
against the false-alarm probability.

PaperLib is AI-written and agent-reviewed; its statements below were matched by name and should be
checked before relying on them.

| # | Target (our summary) | Planned route (our summary) | At our pin |
|---|---|---|---|
| 1.1 | the likelihood ratio of a known signal in Gaussian noise of covariance `S` against noise alone is the exponential of the matched filter minus half the squared deflection | quotient of the two Gaussian densities | partly: Tau Ceti `TauCeti.Probability.rnDeriv_multivariateGaussian` (`Probability/Distributions/Gaussian/Density.lean`, density against Lebesgue measure); the ratio of two shifted Gaussians is missing |
| 1.2 | the matched-filter threshold test has closed-form false-alarm and detection probabilities and is most powerful; the best detection at level `α` is `Φ(d − Φ⁻¹(1 − α))` | laws of the matched filter under both hypotheses, then the Neyman–Pearson lemma | partly: PaperLib `neyman_pearson_optimality` (`Statistics/HypothesisTesting/NeymanPearson/FundamentalLemma.lean`) and Tau Ceti `map_inner_multivariateGaussian` (`Gaussian/Transforms.lean`); the Gaussian statement is missing |
| 1.3 | among linear statistics, the matched filter maximizes the deflection, uniquely up to scaling | Cauchy–Schwarz for the inner product given by `S`, and its equality case | partly: the inequality is Mathlib `Matrix.PosDef.star_dotProduct_mulVec_mul_le` (`LinearAlgebra/Matrix/PosDef.lean`); the equality case is missing |
| 2.1 | for any score laws, the area under the ROC curve of the randomized threshold tests is the Mann–Whitney probability (ties counted half) | exact size of the randomized test from quantiles, then Fubini | partly: PaperLib `distributionalAuc` and `distributionalAuc_eq_measureReal_lt_add_half_eq` (`Statistics/Classification/RocAuc.lean`), and the trapezoidal form for finite samples; the integral of the ROC curve for arbitrary laws is missing |
| 3.1 | the slope of the Gaussian ROC is the likelihood ratio at the threshold; for `d > 0` the curve is strictly concave and above the diagonal | differentiate through the Gaussian quantile; the slope decreases | partly: PaperLib `lt_binormalRocCurve_of_pos`, `strictMonoOn_binormalRocCurve` (`Statistics/Classification/BinormalRoc.lean`); slope and concavity are missing |
| 3.2 | the area under the Gaussian ROC is `Φ(d/√2)` | 2.1 with the difference of two Gaussians | have: PaperLib `setIntegral_binormalRocCurve_Icc` with `distributionalAuc_gaussianReal_binormal` (`BinormalRoc.lean`) |
| 4.1 | with the phase uniform and white noise, the averaged likelihood ratio is `exp(−a²/2) I₀(a r)`, a function of the envelope `r` | average the 1.1 ratio over the phase; the integral of `exp(cos)` gives the Bessel function `I₀` | missing (Tau Ceti has `I₀` as `Real.besselI`) |
| 4.2 | maximized over the phase, the likelihood ratio is `exp(|a| r − a²/2)` | Cauchy–Schwarz in the plane | missing |
| 4.3 | the envelope test has false-alarm probability `exp(−τ²/2)`, detection probability Marcum's `Q₁(a, τ)`, and is most powerful against the random-phase signal | the envelope has a noncentral chi law; the ratio of 4.1 increases with the envelope, then Neyman–Pearson | partly: PaperLib `measureReal_norm_gt_multivariateGaussian_eq_marcumQ` (`Probability/Distributions/MarcumQ.lean`) gives the tail as a Marcum function; optimality is missing |

**Relevance here.** The matched filter is the textbook way to find a known waveform in noise:
correlate the input with a template and compare with a threshold, as when an audio frame is
compared with the expected spectrum of a note. Hearsight's Transcriptor (an audio analysis tool)
might use it to decide whether a given note is sounding. Layer 4 fits audio better than Layer 1,
since the phase of a partial is not known in advance and the envelope test does not need it. The
ROC layers give the trade-off between missed notes and false notes for a chosen threshold. All of
this assumes Gaussian noise, which real recordings only approximate.
