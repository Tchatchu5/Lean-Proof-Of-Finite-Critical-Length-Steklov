module

public import Steklov.TransitionPairCriterion
public import Steklov.ComparisonRootMoments
public import Steklov.NearTransitionRange
public import Steklov.CenteredDegreeComparison

/-!
# The obstruction up to a fixed margin below the quarter transition

For `d = n - 1` and block degree `κ`, use the common center
`K = κ + (d - 1)/2` and centered time `S = Kt`.
The reference degrees are `κ + K(rootA S - 1)` and
`κ + K(rootB S - 1)`.

First instantiate the finite pair criterion at a parameter `s` with
shifts `u = K(rootA s - 1)` and `v = K(rootB s - 1)`.
The root-moment bounds supply errors `E₁ = 2Md²q` and `E₂ = 80dq`,
where `q = exp(-2s)` and `M = rootRemainderConstant`.
The combined constant from `NearTransitionRange` is exactly their
contribution to the criterion's error budget.

Next transfer any such centered polynomial gain to the actual roots.
The Neumann root lies above its reference degree; the Dirichlet root
equals its reference degree. Polynomial monotonicity preserves the
gain, and strict root-degree counting gives the first mixed block
value strictly below its limiting level.

For every fixed `C, η > 0` and `κ = floor(C exp(d)/d)`, the final
result applies eventually whenever `t > 0`, `κt > 1`, and
`d/8192 ≤ S ≤ d/4 - η`. Uniform error control supplies all finite
hypotheses. This covers the remaining intermediate-time range in the
source's obstruction argument, using the centered comparison to keep
the cancellation between the two branches.
-/

@[expose] public section

namespace Steklov

open Filter Topology

/-- The centered reference degrees give a strict polynomial gain below
`d/4 - η` when the root conditions, Taylor smallness, and combined
error budget hold. Scale the two root-moment bounds and insert
`E₁ = 2Md²q`, `E₂ = 80dq` into the finite transition pair criterion. -/
lemma comparison_polynomial_transition_gain {d : ℕ} (hd : 4 ≤ d) {κ K s η : ℝ}
    (hk : 0 < κ) (hK : κ ≤ K) (hK2 : K ≤ 2 * κ) (hη : 0 < η)
    (hmargin : s ≤ (d : ℝ) / 4 - η)
    (hsmall : (d : ℝ) * (2 * rootErrorConstant * κ * Real.exp (-2 * s)) / κ ≤ Real.log 2)
    (herr : transitionPairErrorConstant * (d : ℝ) ^ 2 * Real.exp (-2 * s) +
      16 * rootErrorConstant ^ 2 * (d : ℝ) ^ 2 / κ < 16 * η)
    (hr : 1 < s ∧ rootErrorConstant * Real.exp (-2 * s) ≤ 1 / 4 ∧
      2 * s * (rootErrorConstant * Real.exp (-2 * s)) ≤ 1 ∧
      8 * s * Real.exp (-2 * s) ≤ 1 / 2 ∧
      2 * rootRemainderConstant * (1 + s) ^ 2 * Real.exp (-2 * s) ≤ s) :
    2 * multiplicityPolynomial d κ <
      multiplicityPolynomial d (κ + K * (rootA s - 1)) +
      multiplicityPolynomial d (κ + K * (rootB s - 1)) := by
  obtain ⟨hParameterAboveOne, hGapSmall, hScaledExponentialSmall, _, hRemainderSmall⟩ := hr
  have hDimensionAtLeastTwo : 2 ≤ d := by omega
  have hDimensionReal : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hCenterPositive : 0 < K := hk.trans_le hK
  let q := Real.exp (-2 * s)
  have hExponentialPositive : 0 < q := Real.exp_pos _
  have hGapConstantNonnegative : 0 ≤ rootErrorConstant := by
    linarith only [rootErrorConstant_ge_four]
  have hRemainderConstantPositive := rootRemainderConstant_pos
  have hExpansionSmallness : rootErrorConstant * Real.exp (-2 * s) ≤ 1 := by
    linarith only [hGapSmall]
  have hExponentialAtMostHalf := comparison_root_smallness hExpansionSmallness
  have hNeumannGapBound :=
    (rootA_first_bound (by linarith only [hParameterAboveOne]) hExponentialAtMostHalf).trans
    (mul_le_mul_of_nonneg_right rootErrorConstant_ge_four hExponentialPositive.le)
  have hDirichletConstantBound : 2 * Real.exp 2 ≤ rootErrorConstant := by
    dsimp [rootErrorConstant]
    linarith
  have hDirichletGapBound := (rootB_first_bound hParameterAboveOne).trans
    (mul_le_mul_of_nonneg_right hDirichletConstantBound hExponentialPositive.le)
  -- The same magnitude bound applies to either centered shift.
  have hScaledShiftBound (z : ℝ) (hz : |z| ≤ rootErrorConstant * q) :
      |K * z| ≤ 2 * rootErrorConstant * κ * q := by
    rw [abs_mul, abs_of_pos hCenterPositive]
    have hMagnitudeComparison := mul_le_mul hK2 hz (abs_nonneg z) (by positivity : 0 ≤ 2 * κ)
    nlinarith only [hMagnitudeComparison]
  -- Retain the signed sum and squared-shift estimates before applying the pair criterion.
  have hRootShiftMoments := comparison_roots_shift_moments hParameterAboveOne
    (show 1 + s ≤ d by linarith only [hmargin, hDimensionReal, hη])
    hExpansionSmallness hScaledExponentialSmall hRemainderSmall
  have hShiftSumLower := mul_le_mul_of_nonneg_left hRootShiftMoments.1 hCenterPositive.le
  have hSquaredShiftsLower := mul_le_mul_of_nonneg_left hRootShiftMoments.2 (sq_nonneg K)
  apply multiplicityPolynomial_transition_pair_gain hDimensionAtLeastTwo hk hK hK2
    hExponentialPositive hParameterAboveOne.le hGapConstantNonnegative
    (show 0 ≤ 2 * rootRemainderConstant * (d : ℝ) ^ 2 * q by positivity)
    (show 0 ≤ 80 * d * q by positivity)
    (hScaledShiftBound _ hNeumannGapBound) (hScaledShiftBound _ hDirichletGapBound)
    (show 2 * rootErrorConstant * q ≤ 1 / 2 by linarith only [hGapSmall]) hsmall
    (E₁ := 2 * rootRemainderConstant * (d : ℝ) ^ 2 * q) (E₂ := 80 * d * q)
  · convert hShiftSumLower using 1
    all_goals ring
  · convert hSquaredShiftsLower using 1
    all_goals ring
  · exact hmargin
  · convert herr using 1
    dsimp [transitionPairErrorConstant, q]
    ring

/-- A strict polynomial gain for the two centered reference degrees
implies that the first mixed block value is below its limiting level.
Construct the actual positive roots, transfer the gain by the centered
Neumann inequality and exact Dirichlet formula, then use strict counting. -/
lemma centered_polynomial_count_obstruction {d κ : ℕ} {t : ℝ}
    (hd : 2 ≤ d) (hκ : 1 ≤ κ) (ht : 0 < t) (hκt : 1 < (κ : ℝ) * t)
    (hpoly : 2 * multiplicityPolynomial d κ <
      multiplicityPolynomial d ((κ : ℝ) + ((κ : ℝ) + ((d : ℝ) - 1) / 2) *
        (rootA (((κ : ℝ) + ((d : ℝ) - 1) / 2) * t) - 1)) +
      multiplicityPolynomial d ((κ : ℝ) + ((κ : ℝ) + ((d : ℝ) - 1) / 2) *
        (rootB (((κ : ℝ) + ((d : ℝ) - 1) / 2) * t) - 1))) :
    mixedEigenvalue d (2 * cumulative d (κ - 1)) t < (κ : ℝ) + d - 1 := by
  have hDimensionReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hShiftPositive : (0 : ℝ) < (d : ℝ) - 1 := by linarith only [hDimensionReal]
  have hDegreePositive : (0 : ℝ) < κ := by exact_mod_cast (show 0 < κ by omega)
  let K := (κ : ℝ) + ((d : ℝ) - 1) / 2
  let S := K * t
  have hCenterPositive : 0 < K := by
    dsimp [K]
    positivity
  obtain ⟨xN, hNeumannRootSpec, _⟩ :=
    exists_neumann_continuous_degree hShiftPositive hDegreePositive ht
  obtain ⟨xD, hDirichletRootSpec, _⟩ :=
    exists_dirichlet_continuous_degree hShiftPositive hDegreePositive ht hκt
  -- Compare both roots at the common center, preserving their cancellation.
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
  have hNeumannComparisonPositive : 0 < (κ : ℝ) + K * (rootA S - 1) := by
    have hNeumannFactorAboveOne := (rootA_spec (mul_pos hCenterPositive ht)).1
    nlinarith only [hNeumannFactorAboveOne, hCenterPositive, hDegreePositive]
  have hNeumannPolynomialComparison := multiplicityPolynomial_monotoneOn hd
    hNeumannComparisonPositive.le (hDegreePositive.trans hNeumannRootSpec.1).le
    hNeumannComparisonBelowRoot.le
  change 2 * multiplicityPolynomial d κ <
    multiplicityPolynomial d ((κ : ℝ) + K * (rootA S - 1)) +
    multiplicityPolynomial d ((κ : ℝ) + K * (rootB S - 1)) at hpoly
  rw [hDirichletComparisonEqualsRoot] at hpoly
  have hActualPolynomialGain : 2 * multiplicityPolynomial d κ < multiplicityPolynomial d xN +
      multiplicityPolynomial d xD := by
    linarith only [hpoly, hNeumannPolynomialComparison]
  -- Actual root equations turn the polynomial gain into a strict multiplicity count.
  apply polynomialDegrees_obstruction hd hκ ht
    (hDegreePositive.trans hNeumannRootSpec.1) hDirichletRootSpec.1
  · simpa only [add_sub_assoc] using hNeumannRootSpec.2
  · simpa only [add_sub_assoc] using hDirichletRootSpec.2.2
  · exact hActualPolynomialGain

/-- For every fixed `C, η > 0`, eventually the first block value at
degree `floor(C exp(d)/d)` is below its limiting level whenever
`t > 0`, `κt > 1`, and `d/8192 ≤ Kt ≤ d/4 - η`.
Degree growth gives `κ ≤ K ≤ 2κ`; uniform root and error estimates
then verify the finite comparison and counting criteria. -/
theorem mixed_transition_centered_obstruction {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, ∀ t : ℝ, 0 < t → 1 < (transitionDegree C d : ℝ) * t →
      (d : ℝ) / 8192 ≤ centeredTransitionDegree C d * t →
      centeredTransitionDegree C d * t ≤ (d : ℝ) / 4 - η →
      mixedEigenvalue d (2 * cumulative d (transitionDegree C d - 1)) t <
        (transitionDegree C d : ℝ) + d - 1 := by
  have hDegreeRatioEventuallySmall := (transitionDegree_polynomial_decay hC 1).eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  filter_upwards [near_transition_eventual_range hC hη, intermediate_root_eventual_range,
    hDegreeRatioEventuallySmall, transitionDegree_eventually_pos hC, eventually_ge_atTop (4 : ℕ)]
      with d hNearRange hRootRange hDegreeRatioSmall hDegreePositiveNat hd
  intro t ht hκt hCenteredParameterLower hCenteredParameterUpper
  have hDegreePositive : (0 : ℝ) < transitionDegree C d := by exact_mod_cast hDegreePositiveNat
  have hDimensionReal : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hDegreeLowerBound : 16 * (d : ℝ) ≤ transitionDegree C d := by
    simp only [pow_one] at hDegreeRatioSmall
    have hRealDegreeRatioBound := (div_lt_iff₀ hDegreePositive).mp hDegreeRatioSmall
    linarith only [hRealDegreeRatioBound]
  have hCenterAboveDegree : (transitionDegree C d : ℝ) ≤ centeredTransitionDegree C d := by
    dsimp [centeredTransitionDegree]
    linarith only [hDimensionReal]
  have hCenterAtMostTwiceDegree : centeredTransitionDegree C d ≤ 2 * transitionDegree C d := by
    dsimp [centeredTransitionDegree]
    linarith only [hDegreeLowerBound, hDimensionReal]
  -- Uniform estimates at this centered time discharge every finite error hypothesis.
  obtain ⟨hGrowingEndpointLower, hTaylorSmallness, hErrorBudget⟩ :=
    hNearRange (centeredTransitionDegree C d * t) hCenteredParameterLower
  have hComparisonPolynomialGain := comparison_polynomial_transition_gain hd hDegreePositive
    hCenterAboveDegree hCenterAtMostTwiceDegree hη hCenteredParameterUpper
    hTaylorSmallness hErrorBudget (hRootRange _ hGrowingEndpointLower)
  apply centered_polynomial_count_obstruction (by omega : 2 ≤ d) hDegreePositiveNat ht hκt
  exact hComparisonPolynomialGain

end Steklov
