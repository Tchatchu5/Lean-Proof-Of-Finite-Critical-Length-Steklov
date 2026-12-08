module

public import Steklov.IntermediateRootRange
public import Steklov.LateObstructionLimits

/-!
# Uniform error control above a fixed fraction of the dimension

Write `κ = transitionDegree C d = floor(C exp(d)/d)`, with `C > 0`.
For every fixed positive margin `η`, this file proves the Taylor
smallness condition and strict error budget needed by the pair criterion,
uniformly for every `s ≥ d/8192` once `d` is sufficiently large.

Here `q = exp(-2s) ≤ exp(-d/4096)`. Every fixed power of `d` times
the latter exponential tends to zero. Also `d²/κ → 0`, by growth
of the transition degree. These two facts control all terms of the
error budget. The bound `(log d)/d → 0` places `s` above the growing
endpoint `(log d)/2 - 1`, where the root estimates are available.

With `B = rootErrorConstant` and `M = rootRemainderConstant`, define
`A = 4M + 160 + 256B³`. The application uses errors
`E₁ = 2Md²q` and `E₂ = 80dq`, so the full normalized error becomes
`Ad²q + 16B²d²/κ`. The final range lemma bounds this expression by
`16η` and bounds `d(2Bκq)/κ` by `log 2`.
-/

@[expose] public section

namespace Steklov

open Filter Topology

/-- Combine the reference-root sum error, squared-shift error, and
cubic Taylor coefficient into one absolute constant for the error budget. -/
noncomputable def transitionPairErrorConstant : ℝ :=
  4 * rootRemainderConstant + 160 + 256 * rootErrorConstant ^ 3

/-- Every natural power of the dimension times `exp(-bd)` tends to zero
for a fixed positive rate `b`. Specialize mathlib's real-power result
along the natural-number sequence and simplify the natural exponent. -/
lemma nat_polynomial_scaled_exp_decay (m : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun d : ℕ => (d : ℝ) ^ m * Real.exp (-b * (d : ℝ))) atTop (𝓝 0) := by
  have hDimensionTendsToInfinity : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hRealDecay :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m : ℝ) b hb).comp hDimensionTendsToInfinity
  convert hRealDecay using 1
  funext d
  simp only [Function.comp_apply, Real.rpow_natCast]

/-- For fixed `C, η > 0`, eventually every `s ≥ d/8192` lies above
the root-estimate endpoint, satisfies the Taylor smallness condition,
and has total normalized error strictly below `16η`. Prove these at
the exponential upper envelope `exp(-d/4096)`, then compare with `exp(-2s)`. -/
lemma near_transition_eventual_range {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, ∀ s : ℝ, (d : ℝ) / 8192 ≤ s →
      Real.log d / 2 - 1 ≤ s ∧
      (d : ℝ) * (2 * rootErrorConstant * (transitionDegree C d : ℝ) *
        Real.exp (-2 * s)) / transitionDegree C d ≤ Real.log 2 ∧
      transitionPairErrorConstant * (d : ℝ) ^ 2 * Real.exp (-2 * s) +
        16 * rootErrorConstant ^ 2 * (d : ℝ) ^ 2 / transitionDegree C d < 16 * η := by
  have hDimensionTendsToInfinity : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hLogRatio : Tendsto (fun d : ℕ => Real.log d / (d : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hDimensionTendsToInfinity
  have hLinearExponentialDecay :=
    nat_polynomial_scaled_exp_decay 1 (by norm_num : (0 : ℝ) < 1 / 4096)
  have hTaylorSmallness := hLinearExponentialDecay.const_mul (2 * rootErrorConstant)
  simp only [mul_zero] at hTaylorSmallness
  have hQuadraticExponentialDecay :=
    nat_polynomial_scaled_exp_decay 2 (by norm_num : (0 : ℝ) < 1 / 4096)
  have hTotalError := (hQuadraticExponentialDecay.const_mul transitionPairErrorConstant).add
    ((transitionDegree_polynomial_decay hC 2).const_mul (16 * rootErrorConstant ^ 2))
  simp only [mul_zero, add_zero] at hTotalError
  -- A single dimension threshold controls the logarithm, Taylor radius, and total error.
  filter_upwards [hLogRatio.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 8192)),
    hTaylorSmallness.eventually (eventually_lt_nhds (Real.log_pos (by norm_num : (1 : ℝ) < 2))),
    hTotalError.eventually (eventually_lt_nhds (show (0 : ℝ) < 16 * η by positivity)),
    transitionDegree_eventually_pos hC, eventually_ge_atTop (1 : ℕ)]
      with d hLogRatioSmall hTaylorSmallnessBound hTotalErrorBound
      hDegreePositiveNat hDimensionAtLeastOne
  intro s hParameterLower
  have hDimensionPositive : (0 : ℝ) < d := by exact_mod_cast hDimensionAtLeastOne
  have hDegreePositive : (0 : ℝ) < transitionDegree C d := by exact_mod_cast hDegreePositiveNat
  have hLogBound := (div_lt_iff₀ hDimensionPositive).mp hLogRatioSmall
  have hExponentialComparison : Real.exp (-2 * s) ≤ Real.exp (-(1 / 4096) * (d : ℝ)) := by
    apply Real.exp_le_exp.mpr
    linarith only [hParameterLower]
  have hGapConstantNonnegative : 0 ≤ rootErrorConstant := by
    linarith only [rootErrorConstant_ge_four]
  have hErrorConstantNonnegative : 0 ≤ transitionPairErrorConstant := by
    have hRemainderConstantPositive := rootRemainderConstant_pos
    dsimp [transitionPairErrorConstant]
    positivity
  -- The same exponential envelope bounds every admissible `s`, with no upper cutoff.
  have hTaylorWeightBound := mul_le_mul_of_nonneg_left hExponentialComparison
    (show 0 ≤ 2 * rootErrorConstant * d by positivity)
  have hErrorWeightBound := mul_le_mul_of_nonneg_left hExponentialComparison
    (show 0 ≤ transitionPairErrorConstant * (d : ℝ) ^ 2 by positivity)
  have hDegreeCancellation : (d : ℝ) * (2 * rootErrorConstant * (transitionDegree C d : ℝ) *
      Real.exp (-2 * s)) / transitionDegree C d =
        2 * rootErrorConstant * d * Real.exp (-2 * s) := by
    field_simp
  refine ⟨by linarith only [hLogBound, hParameterLower, hDimensionPositive], ?_, ?_⟩
  · rw [hDegreeCancellation]
    nlinarith only [hTaylorWeightBound, hTaylorSmallnessBound]
  · simp only [div_eq_mul_inv] at hTotalErrorBound ⊢
    nlinarith only [hErrorWeightBound, hTotalErrorBound]

end Steklov
