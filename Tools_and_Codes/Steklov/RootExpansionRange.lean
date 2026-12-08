module

public import Steklov.UniformRootExpansion

/-!
# Uniform root expansions above a growing endpoint

Fix any real `A` and put `r_d = (log d)/2 - A`.
The preceding file gives finite expansions under three conditions:
`s > 1`, `B exp(-2s) ≤ 1`, and `2sB exp(-2s) ≤ 1`, where
`B = rootErrorConstant`. This file verifies all three simultaneously
for every `s ≥ r_d`, once `d` is sufficiently large.

At the endpoint, `exp(-2r_d) = exp(2A)/d`. Thus the exponential and
its product with `r_d` tend to zero, using `1/d → 0` and
`(log d)/d → 0`, while `r_d → ∞`.
To extend the endpoint estimates over the whole unbounded interval,
use decrease of `exp(-2s)` and of `s exp(-2s)` for `s ≥ 1/2`.
The latter comparison is proved directly from `1 + x ≤ exp x`.

Finally apply both finite root expansions with the same absolute error
constant. This is the comparison-root part of the source's Lemma `roots`,
with `d = n - 1`; it concerns `rootA` and `rootB`, rather than a separate
approximation of the actual continuous degrees.
-/

@[expose] public section

namespace Steklov

open Filter Topology

/-- The weight `s exp(-2s)` decreases for `s ≥ 1/2`.
Use the exponential linear lower bound at `2(s - r)` and the
nonnegative correction `(2r - 1)(s - r)`, then multiply by `exp(-2s)`. -/
lemma mul_exp_neg_two_le {r s : ℝ} (hr : 1 / 2 ≤ r) (hrs : r ≤ s) :
    s * Real.exp (-2 * s) ≤ r * Real.exp (-2 * r) := by
  have hEndpointNonnegative : 0 ≤ r := by linarith
  have hExponentialLinearLower := Real.add_one_le_exp (2 * (s - r))
  have hScaledLinearLower := mul_le_mul_of_nonneg_left hExponentialLinearLower hEndpointNonnegative
  have hSlopeCorrectionNonnegative :=
    mul_nonneg (show 0 ≤ 2 * r - 1 by linarith) (sub_nonneg.mpr hrs)
  have hUnweightedComparison : s ≤ r * Real.exp (2 * (s - r)) := by
    nlinarith only [hScaledLinearLower, hSlopeCorrectionNonnegative]
  have hWeightedComparison :=
    mul_le_mul_of_nonneg_right hUnweightedComparison (Real.exp_pos (-2 * s)).le
  calc
    s * Real.exp (-2 * s) ≤ (r * Real.exp (2 * (s - r))) * Real.exp (-2 * s) := hWeightedComparison
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- For any fixed real `A`, all three hypotheses of the finite root
expansions hold eventually in `d`, simultaneously for every
`s ≥ (log d)/2 - A`. Prove decay at that endpoint, then use the
exponential weight comparisons to cover the entire interval. -/
theorem root_expansion_eventual_range (A : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ s : ℝ, Real.log d / 2 - A ≤ s →
      1 < s ∧ rootErrorConstant * Real.exp (-2 * s) ≤ 1 ∧
        2 * s * (rootErrorConstant * Real.exp (-2 * s)) ≤ 1 := by
  have hDimensionTendsToInfinity : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hEndpointTendsToInfinity : Tendsto (fun d : ℕ => Real.log d / 2 - A) atTop atTop := by
    have hEndpointLimit := tendsto_atTop_add_const_right atTop (-A)
      ((Real.tendsto_log_atTop.comp hDimensionTendsToInfinity).atTop_div_const
        (by norm_num : (0 : ℝ) < 2))
    simpa only [Function.comp_apply, sub_eq_add_neg] using hEndpointLimit
  have hReciprocalTendsToZero : Tendsto (fun d : ℕ => (d : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hDimensionTendsToInfinity
  have hLogRatioTendsToZero : Tendsto (fun d : ℕ => Real.log d / (d : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hDimensionTendsToInfinity
  have hEndpointExponential : Tendsto (fun d : ℕ => rootErrorConstant * (Real.exp (2 * A) / d))
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (hReciprocalTendsToZero.const_mul (Real.exp (2 * A))).const_mul rootErrorConstant
  have hEndpointProduct : Tendsto (fun d : ℕ =>
      2 * (Real.log d / 2 - A) * (rootErrorConstant * (Real.exp (2 * A) / d)))
      atTop (𝓝 0) := by
    have hEndpointLimit := ((hLogRatioTendsToZero.div_const 2).sub
      (hReciprocalTendsToZero.const_mul A)).mul_const (2 * rootErrorConstant * Real.exp (2 * A))
    simp only [zero_div, mul_zero, sub_zero, zero_mul] at hEndpointLimit
    apply hEndpointLimit.congr
    intro d
    ring
  -- All endpoint conditions hold beyond one common dimension threshold.
  filter_upwards [hEndpointTendsToInfinity.eventually (eventually_gt_atTop 1),
    hEndpointExponential.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)),
    hEndpointProduct.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop (1 : ℕ)]
      with d hEndpointAboveOne hEndpointExponentialSmall hEndpointProductSmall hDimensionAtLeastOne
  intro s hAboveEndpoint
  have hDimensionPositive : (0 : ℝ) < d := by exact_mod_cast hDimensionAtLeastOne
  have hConstantNonnegative : 0 ≤ rootErrorConstant := by linarith only [rootErrorConstant_ge_four]
  have hEndpointExponentialIdentity :
      Real.exp (-2 * (Real.log d / 2 - A)) = Real.exp (2 * A) / d := by
    rw [show -2 * (Real.log d / 2 - A) = 2 * A - Real.log d by ring,
      Real.exp_sub, Real.exp_log hDimensionPositive]
  -- Decrease of each weight extends its endpoint bound to every larger parameter.
  have hExponentialComparison :=
    Real.exp_le_exp.mpr (show -2 * s ≤ -2 * (Real.log d / 2 - A) by linarith)
  have hExponentialBound := mul_le_mul_of_nonneg_left hExponentialComparison hConstantNonnegative
  rw [hEndpointExponentialIdentity] at hExponentialBound
  have hProductComparison :=
    mul_exp_neg_two_le (show 1 / 2 ≤ Real.log d / 2 - A by linarith) hAboveEndpoint
  have hScaledProductComparison := mul_le_mul_of_nonneg_left hProductComparison
    (show 0 ≤ 2 * rootErrorConstant by positivity)
  rw [hEndpointExponentialIdentity] at hScaledProductComparison
  refine ⟨hEndpointAboveOne.trans_le hAboveEndpoint,
    hExponentialBound.trans hEndpointExponentialSmall.le, ?_⟩
  nlinarith only [hScaledProductComparison, hEndpointProductSmall]

/-- Both reference-root expansions hold uniformly above `(log d)/2 - A`,
eventually in `d`, with the same absolute cubic error bound.
Apply the preceding range theorem to the two finite expansions.
This proves the comparison-function part of the source's Lemma `roots`. -/
theorem comparison_roots_eventual_expansion (A : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ s : ℝ, Real.log d / 2 - A ≤ s →
      |rootA s - 1 - 2 * Real.exp (-2 * s) - (2 - 8 * s) * (Real.exp (-2 * s))^2| ≤
        (52 * rootErrorConstant + 14 * rootErrorConstant^2) *
          (1 + s)^2 * (Real.exp (-2 * s))^3 ∧
      |rootB s - 1 + 2 * Real.exp (-2 * s) - (2 - 8 * s) * (Real.exp (-2 * s))^2| ≤
        (52 * rootErrorConstant + 14 * rootErrorConstant^2) *
          (1 + s)^2 * (Real.exp (-2 * s))^3 := by
  filter_upwards [root_expansion_eventual_range A] with d hExpansionRange
  intro s hAboveEndpoint
  obtain ⟨hParameterAboveOne, hExponentialSmall, hScaledExponentialSmall⟩ :=
    hExpansionRange s hAboveEndpoint
  exact ⟨rootA_uniform_expansion hParameterAboveOne hExponentialSmall hScaledExponentialSmall,
    rootB_uniform_expansion hParameterAboveOne hExponentialSmall hScaledExponentialSmall⟩

end Steklov
