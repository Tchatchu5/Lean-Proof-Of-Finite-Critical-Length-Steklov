module

public import Steklov.IntermediatePairGain
public import Steklov.IntermediateRootRange
public import Steklov.CenteredDegreeComparison
public import Steklov.ExponentialDegrees

/-!
# A curvature argument for the initial intermediate-time interval

Write `d = n - 1`, `α = d - 1`, `K = κ + α/2`, and `S = Kt`.
The centered reference degrees are `κ + K(rootA S - 1)` and
`κ + K(rootB S - 1)`. The actual Neumann degree is strictly above
the first; the actual Dirichlet degree equals the second.

First work with any center `κ ≤ K ≤ 2κ` and parameter `s` satisfying
the five conditions from `IntermediateRootRange`. For `q = exp(-2s)`,
the shifts `u = K(rootA s - 1)` and `v = K(rootB s - 1)` satisfy
`κq ≤ u ≤ κ` and `κ + v > 0`. The common root expansion gives
`(rootA s - 1) + (rootB s - 1) ≥ -17sq²`, hence
`u + v ≥ -34κsq²`. When `κ ≥ 16d` and `4096s ≤ d`, the preceding
pair-gain theorem therefore gives a strict polynomial gain.

Transfer that gain to the actual continuous degrees by polynomial
monotonicity, then use strict counting to put the first block value
below its limiting level.

Finally, for each fixed `C > 0` and `κ = floor(C exp(d)/d)`, all
hypotheses hold eventually throughout
`(log d)/2 - 1 ≤ κt ≤ d/8192`, with `t > 0`.
The factor two in `K ≤ 2κ` converts this upper bound into
`4096Kt ≤ d`. This extends the early obstruction to a fixed positive
fraction of the dimension, using curvature in place of the source's
separate logarithmic comparison on its initial intermediate interval.
-/

@[expose] public section

namespace Steklov

open Filter Topology

/-- Under the uniform root smallness conditions, the centered reference
degrees give a strict polynomial pair gain whenever `κ ≥ 16d` and
`4096s ≤ d`. Verify the shift-size, positivity, and sum-loss hypotheses
of `multiplicityPolynomial_pair_gain` using the reference-root bounds. -/
lemma comparison_polynomial_coarse_gain {d : ℕ} (hd : 4 ≤ d) {κ K s : ℝ}
    (hk : 0 < κ) (hkd : 16 * (d : ℝ) ≤ κ) (hK : κ ≤ K) (hK2 : K ≤ 2 * κ)
    (hsd : 4096 * s ≤ d)
    (hr : 1 < s ∧ rootErrorConstant * Real.exp (-2 * s) ≤ 1 / 4 ∧
      2 * s * (rootErrorConstant * Real.exp (-2 * s)) ≤ 1 ∧
      8 * s * Real.exp (-2 * s) ≤ 1 / 2 ∧
      2 * rootRemainderConstant * (1 + s) ^ 2 * Real.exp (-2 * s) ≤ s) :
    2 * multiplicityPolynomial d κ <
      multiplicityPolynomial d (κ + K * (rootA s - 1)) +
      multiplicityPolynomial d (κ + K * (rootB s - 1)) := by
  obtain ⟨hParameterAboveOne, hGapSmall, hScaledExponentialSmall, hLowerGapSmall,
    hRemainderSmall⟩ := hr
  let q := Real.exp (-2 * s)
  have hExponentialPositive : 0 < q := Real.exp_pos _
  have hParameterPositive : 0 < s := by linarith only [hParameterAboveOne]
  have hCenterPositive : 0 < K := hk.trans_le hK
  have hExpansionSmallness : rootErrorConstant * Real.exp (-2 * s) ≤ 1 := by
    linarith only [hGapSmall]
  have hExponentialAtMostHalf : Real.exp (-2 * s) ≤ 1 / 2 :=
    comparison_root_smallness hExpansionSmallness
  have hNeumannFirstBound := rootA_first_bound hParameterPositive hExponentialAtMostHalf
  have hDirichletFirstBound := rootB_first_bound hParameterAboveOne
  have hGapConstantNonnegative : 0 ≤ rootErrorConstant := by
    linarith only [rootErrorConstant_ge_four]
  have hNeumannGapBound : |rootA s - 1| ≤ rootErrorConstant * q := hNeumannFirstBound.trans
    (mul_le_mul_of_nonneg_right rootErrorConstant_ge_four hExponentialPositive.le)
  have hDirichletConstantBound : 2 * Real.exp 2 ≤ rootErrorConstant := by
    dsimp [rootErrorConstant]
    linarith
  have hDirichletGapBound : |rootB s - 1| ≤ rootErrorConstant * q :=
    hDirichletFirstBound.trans
      (mul_le_mul_of_nonneg_right hDirichletConstantBound hExponentialPositive.le)
  -- Both comparison degrees remain within half the base degree of `κ`.
  have hShiftMagnitudeBound : K * (rootErrorConstant * q) ≤ κ / 2 := by
    have hScaledSmallnessBound := mul_le_mul hK2 hGapSmall
      (mul_nonneg hGapConstantNonnegative hExponentialPositive.le) (by positivity : 0 ≤ 2 * κ)
    linarith only [hScaledSmallnessBound]
  have hNeumannGapLower :=
    rootA_first_lower hParameterPositive hExponentialAtMostHalf hLowerGapSmall
  have hUpperShiftLower : κ * q ≤ K * (rootA s - 1) :=
    (mul_le_mul_of_nonneg_right hK hExponentialPositive.le).trans
      (mul_le_mul_of_nonneg_left hNeumannGapLower hCenterPositive.le)
  have hUpperShiftUpper : K * (rootA s - 1) ≤ κ := by
    have hScaledGapBound :=
      mul_le_mul_of_nonneg_left (abs_le.mp hNeumannGapBound).2 hCenterPositive.le
    linarith only [hScaledGapBound, hShiftMagnitudeBound, hk]
  have hOtherDegreePositive : 0 < κ + K * (rootB s - 1) := by
    have hScaledGapBound :=
      mul_le_mul_of_nonneg_left (abs_le.mp hDirichletGapBound).1 hCenterPositive.le
    linarith only [hScaledGapBound, hShiftMagnitudeBound, hk]
  -- The shared quadratic coefficient limits the sum loss to `17sq²`.
  have hRootSumExpansion :=
    comparison_roots_sum_expansion hParameterAboveOne hExpansionSmallness hScaledExponentialSmall
  have hScaledRemainderBound := mul_le_mul_of_nonneg_right hRemainderSmall (sq_nonneg q)
  have hRootSumLower : -(17 * s * q ^ 2) ≤ (rootA s - 1) + (rootB s - 1) := by
    have hRootSumErrorLower := (abs_le.mp hRootSumExpansion).1
    change 2 * rootRemainderConstant * (1 + s) ^ 2 * q * q ^ 2 ≤ s * q ^ 2 at hScaledRemainderBound
    dsimp [rootRemainderConstant] at hScaledRemainderBound
    dsimp [q] at *
    nlinarith only [hRootSumErrorLower, hScaledRemainderBound, sq_nonneg (Real.exp (-2 * s))]
  have hCenteredRootSumLower := mul_le_mul_of_nonneg_left hRootSumLower hCenterPositive.le
  have hCenterLossBound := mul_le_mul_of_nonneg_right hK2 (show 0 ≤ 17 * s * q ^ 2 by positivity)
  have hShiftSumLower : -(34 * κ * s * q ^ 2) ≤ K * (rootA s - 1) + K * (rootB s - 1) := by
    nlinarith only [hCenteredRootSumLower, hCenterLossBound]
  exact multiplicityPolynomial_pair_gain hd hk hkd hExponentialPositive hParameterPositive
    hUpperShiftLower hUpperShiftUpper hOtherDegreePositive hShiftSumLower hsd

/-- A finite intermediate-time obstruction for the first block value.
At centered time `S = (κ + (d - 1)/2)t`, assume the stated root bounds
and `4096S ≤ d`. Transfer the comparison polynomial gain to the actual
Neumann and Dirichlet roots, then apply the polynomial counting criterion. -/
theorem coarse_intermediate_obstruction {d κ : ℕ} {t : ℝ}
    (hd : 4 ≤ d) (hkd : 16 * (d : ℝ) ≤ κ) (ht : 0 < t)
    (hκt : 1 < (κ : ℝ) * t)
    (hsd : 4096 * (((κ : ℝ) + ((d : ℝ) - 1) / 2) * t) ≤ d)
    (hr : 1 < ((κ : ℝ) + ((d : ℝ) - 1) / 2) * t ∧
      rootErrorConstant * Real.exp (-2 * (((κ : ℝ) + ((d : ℝ) - 1) / 2) * t)) ≤ 1 / 4 ∧
      2 * (((κ : ℝ) + ((d : ℝ) - 1) / 2) * t) *
        (rootErrorConstant * Real.exp (-2 * (((κ : ℝ) + ((d : ℝ) - 1) / 2) * t))) ≤ 1 ∧
      8 * (((κ : ℝ) + ((d : ℝ) - 1) / 2) * t) *
        Real.exp (-2 * (((κ : ℝ) + ((d : ℝ) - 1) / 2) * t)) ≤ 1 / 2 ∧
      2 * rootRemainderConstant * (1 + ((κ : ℝ) + ((d : ℝ) - 1) / 2) * t) ^ 2 *
        Real.exp (-2 * (((κ : ℝ) + ((d : ℝ) - 1) / 2) * t)) ≤
          ((κ : ℝ) + ((d : ℝ) - 1) / 2) * t) :
    mixedEigenvalue d (2 * cumulative d (κ - 1)) t < (κ : ℝ) + d - 1 := by
  have hDimensionAtLeastTwo : 2 ≤ d := by omega
  have hDimensionReal : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hShiftPositive : (0 : ℝ) < (d : ℝ) - 1 := by linarith only [hDimensionReal]
  have hDegreePositive : (0 : ℝ) < κ := by linarith only [hkd, hDimensionReal]
  let K := (κ : ℝ) + ((d : ℝ) - 1) / 2
  let S := K * t
  have hCenterAboveDegree : (κ : ℝ) ≤ K := by
    dsimp [K]
    linarith only [hShiftPositive]
  have hCenterAtMostTwiceDegree : K ≤ 2 * κ := by
    dsimp [K]
    linarith only [hkd, hDimensionReal]
  have hComparisonPolynomialGain := comparison_polynomial_coarse_gain hd hDegreePositive hkd
    hCenterAboveDegree hCenterAtMostTwiceDegree hsd hr
  obtain ⟨xN, hNeumannRootSpec, _⟩ :=
    exists_neumann_continuous_degree hShiftPositive hDegreePositive ht
  obtain ⟨xD, hDirichletRootSpec, _⟩ :=
    exists_dirichlet_continuous_degree hShiftPositive hDegreePositive ht hκt
  -- Use the same center for the Neumann lower bound and the exact Dirichlet formula.
  have hNeumannCenteredLower := neumann_continuous_degree_centered_lower hShiftPositive
    hDegreePositive ht hNeumannRootSpec.1 hNeumannRootSpec.2
  have hDirichletCenteredFormula := dirichlet_continuous_degree_exact hShiftPositive
    hDegreePositive ht hDirichletRootSpec.1 hDirichletRootSpec.2.2
  have hNeumannComparisonBelowRoot : (κ : ℝ) + K * (rootA S - 1) < xN := by
    change K * rootA S - ((d : ℝ) - 1) / 2 < xN at hNeumannCenteredLower
    dsimp [K] at hNeumannCenteredLower ⊢
    linarith only [hNeumannCenteredLower]
  have hDirichletComparisonEqualsRoot : (κ : ℝ) + K * (rootB S - 1) = xD := by
    change xD = K * rootB S - ((d : ℝ) - 1) / 2 at hDirichletCenteredFormula
    dsimp [K] at hDirichletCenteredFormula ⊢
    linarith only [hDirichletCenteredFormula]
  have hDirichletComparisonPositive : 0 < (κ : ℝ) + K * (rootB S - 1) := by
    rw [hDirichletComparisonEqualsRoot]
    exact hDirichletRootSpec.1
  have hNeumannComparisonPositive : 0 < (κ : ℝ) + K * (rootA S - 1) := by
    have hCenteredParameterPositive : 0 < S := lt_trans (by norm_num : (0 : ℝ) < 1) hr.1
    have hNeumannFactorAboveOne := (rootA_spec hCenteredParameterPositive).1
    have hCenterPositive : 0 < K := hDegreePositive.trans_le hCenterAboveDegree
    nlinarith only [hNeumannFactorAboveOne, hCenterPositive, hDegreePositive]
  have hNeumannPolynomialComparison := multiplicityPolynomial_monotoneOn hDimensionAtLeastTwo
    hNeumannComparisonPositive.le (hDegreePositive.trans hNeumannRootSpec.1).le
    hNeumannComparisonBelowRoot.le
  rw [hDirichletComparisonEqualsRoot] at hComparisonPolynomialGain
  have hActualPolynomialGain : 2 * multiplicityPolynomial d κ < multiplicityPolynomial d xN +
      multiplicityPolynomial d xD := by
    linarith only [hComparisonPolynomialGain, hNeumannPolynomialComparison]
  have hNeumannRootEquation : neumann ((d : ℝ) - 1) xN t = (κ : ℝ) + d - 1 := by
    simpa only [add_sub_assoc] using hNeumannRootSpec.2
  have hDirichletRootEquation : dirichlet ((d : ℝ) - 1) xD t = (κ : ℝ) + d - 1 := by
    simpa only [add_sub_assoc] using hDirichletRootSpec.2.2
  have hDegreeAtLeastOne : 1 ≤ κ := by exact_mod_cast (show (0 : ℝ) < κ from hDegreePositive)
  -- Strict rounding of the actual root degrees converts their gain into a count.
  exact polynomialDegrees_obstruction hDimensionAtLeastTwo hDegreeAtLeastOne ht
    (hDegreePositive.trans hNeumannRootSpec.1) hDirichletRootSpec.1
    hNeumannRootEquation hDirichletRootEquation hActualPolynomialGain

/-- For each fixed `C > 0`, eventually the first block value is strictly
below its limiting level at all positive times with
`(log d)/2 - 1 ≤ κt ≤ d/8192`, where `κ = floor(C exp(d)/d)`.
Degree growth gives `κ ≥ 16d`, and `K ≤ 2κ` places centered time in
the finite criterion's range. Uniform smallness supplies the root estimates. -/
theorem mixed_transition_middle_initial_obstruction {C : ℝ} (hC : 0 < C) :
    ∀ᶠ d : ℕ in atTop, ∀ t : ℝ, 0 < t →
      Real.log d / 2 - 1 ≤ (transitionDegree C d : ℝ) * t →
      (transitionDegree C d : ℝ) * t ≤ (d : ℝ) / 8192 →
      mixedEigenvalue d (2 * cumulative d (transitionDegree C d - 1)) t <
        (transitionDegree C d : ℝ) + d - 1 := by
  have hDegreeRatioEventuallySmall := (transitionDegree_polynomial_decay hC 1).eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  filter_upwards [hDegreeRatioEventuallySmall, transitionDegree_eventually_pos hC,
    intermediate_root_eventual_range, eventually_ge_atTop (4 : ℕ)]
      with d hDegreeRatioSmall hDegreePositiveNat hRootRange hd
  intro t ht hParameterLower hParameterUpper
  have hDimensionReal : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hDegreePositive : (0 : ℝ) < transitionDegree C d := by exact_mod_cast hDegreePositiveNat
  simp only [pow_one] at hDegreeRatioSmall
  have hDegreeLowerBound : 16 * (d : ℝ) ≤ transitionDegree C d := by
    have hRealDegreeRatioBound := (div_lt_iff₀ hDegreePositive).mp hDegreeRatioSmall
    linarith only [hRealDegreeRatioBound]
  have hUncenteredParameterAboveOne :=
    (hRootRange ((transitionDegree C d : ℝ) * t) hParameterLower).1
  have hCenterAboveDegree : (transitionDegree C d : ℝ) ≤
      (transitionDegree C d : ℝ) + ((d : ℝ) - 1) / 2 := by linarith only [hDimensionReal]
  have hCenterAtMostTwiceDegree : (transitionDegree C d : ℝ) + ((d : ℝ) - 1) / 2 ≤
      2 * transitionDegree C d := by linarith only [hDegreeLowerBound, hDimensionReal]
  -- Uniform root control persists at the larger centered parameter.
  have hCenteredParameterLower :=
    hParameterLower.trans (mul_le_mul_of_nonneg_right hCenterAboveDegree ht.le)
  have hCenteredParameterUpper := mul_le_mul_of_nonneg_right hCenterAtMostTwiceDegree ht.le
  have hCoarseParameterBound :
      4096 * (((transitionDegree C d : ℝ) + ((d : ℝ) - 1) / 2) * t) ≤ d := by
    nlinarith only [hCenteredParameterUpper, hParameterUpper]
  exact coarse_intermediate_obstruction hd hDegreeLowerBound ht hUncenteredParameterAboveOne
    hCoarseParameterBound (hRootRange _ hCenteredParameterLower)

end Steklov
