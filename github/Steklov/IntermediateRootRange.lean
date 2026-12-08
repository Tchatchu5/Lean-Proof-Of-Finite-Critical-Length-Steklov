module

public import Steklov.RootExpansionRange
public import Steklov.LateObstructionEstimate

/-!
# Uniform smallness for intermediate-time root estimates

The root expansions have cubic error constant
`M = 52B + 14B²`, where `B = rootErrorConstant`.
This file names that constant and supplies stronger smallness conditions
needed to compare the mean and squared shifts of the roots.

First, for any fixed real `A` and any positive tolerance, show that
`(1 + s) exp(-2s)` is eventually below that tolerance for every
`s ≥ (log d)/2 - A`. At the endpoint the weight equals
`exp(2A) ((1 - A)/d + (log d)/(2d))`, which tends to zero.
A previously proved affine exponential comparison extends the bound
to the whole interval.

Apply this with `A = 1` and three fixed tolerances to get, uniformly,
`Bq ≤ 1/4`, `8sq ≤ 1/2`, and `2M(1 + s)²q ≤ s`, where `q = exp(-2s)`.
Together with `s > 1` and `2sBq ≤ 1`, these are the inputs used by
the intermediate obstruction estimates. No block-degree assumption or
upper bound on `s` is needed for these range lemmas.
-/

@[expose] public section

namespace Steklov

open Filter Topology

/-- The absolute cubic-error coefficient from the reference-root expansions,
named here for the intermediate-time estimates. -/
noncomputable def rootRemainderConstant : ℝ :=
  52 * rootErrorConstant + 14 * rootErrorConstant ^ 2

/-- The remainder constant is positive because the common gap constant is
at least four. -/
lemma rootRemainderConstant_pos : 0 < rootRemainderConstant := by
  have hGapConstantBound := rootErrorConstant_ge_four
  dsimp [rootRemainderConstant]
  positivity

/-- For any fixed real `A` and positive tolerance `ε`, the weight
`(1 + s) exp(-2s)` is eventually at most `ε` throughout
`s ≥ (log d)/2 - A`. Prove decay at the endpoint using `1/d` and
`(log d)/d`, then apply the affine exponential comparison. -/
lemma root_weight_eventually_small (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ s : ℝ, Real.log d / 2 - A ≤ s →
      (1 + s) * Real.exp (-2 * s) ≤ ε := by
  have hDimensionTendsToInfinity : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hReciprocalTendsToZero : Tendsto (fun d : ℕ => (d : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hDimensionTendsToInfinity
  have hLogRatioTendsToZero : Tendsto (fun d : ℕ => Real.log d / (d : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hDimensionTendsToInfinity
  have hEndpointWeightTendsToZero := ((hReciprocalTendsToZero.const_mul (1 - A)).add
    (hLogRatioTendsToZero.div_const 2)).const_mul (Real.exp (2 * A))
  simp only [mul_zero, zero_div, add_zero] at hEndpointWeightTendsToZero
  have hUniformExpansionRange := root_expansion_eventual_range A
  filter_upwards [hEndpointWeightTendsToZero.eventually (eventually_lt_nhds hε),
    hUniformExpansionRange, eventually_ge_atTop (1 : ℕ)]
      with d hEndpointWeightSmall hExpansionRange hDimensionAtLeastOne
  intro s hAboveEndpoint
  have hDimensionPositive : (0 : ℝ) < d := by exact_mod_cast hDimensionAtLeastOne
  have hEndpointAboveOne := (hExpansionRange (Real.log d / 2 - A) (le_refl _)).1
  -- The affine exponential weight is decreasing above the large endpoint.
  have hWeightComparison := affine_mul_exp_neg_le (a := 2) (b := 1)
    (by linarith only [hEndpointAboveOne]) (by linarith only [hEndpointAboveOne]) hAboveEndpoint
  have hExponentialIdentity : Real.exp (-2 * (Real.log d / 2 - A)) = Real.exp (2 * A) / d := by
    rw [show -2 * (Real.log d / 2 - A) = 2 * A - Real.log d by ring,
      Real.exp_sub, Real.exp_log hDimensionPositive]
  rw [hExponentialIdentity] at hWeightComparison
  have hEndpointWeightIdentity : (Real.log d / 2 - A + 1) * (Real.exp (2 * A) / d) =
      Real.exp (2 * A) * ((1 - A) * (d : ℝ)⁻¹ + (Real.log d / (d : ℝ)) / 2) := by
    ring
  rw [hEndpointWeightIdentity] at hWeightComparison
  have hWeightBound := hWeightComparison.trans hEndpointWeightSmall.le
  simpa only [add_comm s 1] using hWeightBound

/-- All five smallness conditions for the intermediate root estimates hold
eventually on `s ≥ (log d)/2 - 1`. Apply the weight lemma at tolerances
`1/(8B)`, `1/16`, and `1/(4M)`; the last bound gives
`2M(1 + s)²q ≤ (1 + s)/2 ≤ s` since `s > 1`. -/
lemma intermediate_root_eventual_range :
    ∀ᶠ d : ℕ in atTop, ∀ s : ℝ, Real.log d / 2 - 1 ≤ s →
      1 < s ∧ rootErrorConstant * Real.exp (-2 * s) ≤ 1 / 4 ∧
      2 * s * (rootErrorConstant * Real.exp (-2 * s)) ≤ 1 ∧
      8 * s * Real.exp (-2 * s) ≤ 1 / 2 ∧
      2 * rootRemainderConstant * (1 + s) ^ 2 * Real.exp (-2 * s) ≤ s := by
  have hGapConstantPositive : 0 < rootErrorConstant := by linarith only [rootErrorConstant_ge_four]
  have hRemainderConstantPositive := rootRemainderConstant_pos
  filter_upwards [root_expansion_eventual_range 1,
    root_weight_eventually_small 1 (div_pos (by norm_num : (0 : ℝ) < 1)
      (by positivity : 0 < 8 * rootErrorConstant)),
    root_weight_eventually_small 1 (by norm_num : (0 : ℝ) < 1 / 16),
    root_weight_eventually_small 1 (div_pos (by norm_num : (0 : ℝ) < 1)
      (by positivity : 0 < 4 * rootRemainderConstant))]
      with d hExpansionRange hGapWeightSmall hWeightSmall hRemainderWeightSmall
  intro s hAboveEndpoint
  obtain ⟨hParameterAboveOne, _, hScaledExponentialSmall⟩ := hExpansionRange s hAboveEndpoint
  have hParameterPositive : 0 < s := by linarith only [hParameterAboveOne]
  have hExponentialPositive : 0 < Real.exp (-2 * s) := Real.exp_pos _
  have hExponentialBelowWeight : Real.exp (-2 * s) ≤ (1 + s) * Real.exp (-2 * s) := by
    nlinarith only [mul_nonneg hParameterPositive.le hExponentialPositive.le]
  -- The first tolerance gives the stronger bound `Bq ≤ 1/8`.
  have hGapBound := mul_le_mul_of_nonneg_left
    (hExponentialBelowWeight.trans (hGapWeightSmall s hAboveEndpoint)) hGapConstantPositive.le
  have hGapConstantCancellation : rootErrorConstant * (1 / (8 * rootErrorConstant)) = 1 / 8 := by
    field_simp
  rw [hGapConstantCancellation] at hGapBound
  have hProductBound : s * Real.exp (-2 * s) ≤ 1 / 16 := by
    have hWeightBound := hWeightSmall s hAboveEndpoint
    nlinarith only [hWeightBound, hExponentialPositive]
  have hRemainderBound := mul_le_mul_of_nonneg_left (hRemainderWeightSmall s hAboveEndpoint)
    (show 0 ≤ 2 * rootRemainderConstant * (1 + s) by positivity)
  -- The last tolerance absorbs one factor of `1 + s` into the cubic remainder.
  have hRemainderConstantCancellation :
      2 * rootRemainderConstant * (1 + s) * (1 / (4 * rootRemainderConstant)) = (1 + s) / 2 := by
    field_simp
    ring
  rw [hRemainderConstantCancellation] at hRemainderBound
  refine ⟨hParameterAboveOne, by linarith only [hGapBound], hScaledExponentialSmall,
    by linarith only [hProductBound], ?_⟩
  nlinarith only [hRemainderBound, hParameterAboveOne]

end Steklov
