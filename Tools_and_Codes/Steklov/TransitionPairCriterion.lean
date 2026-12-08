module

public import Steklov.PolynomialPairTaylor
public import Steklov.MultiplicityCurvature

/-!
# A finite polynomial gain criterion near the quarter transition

Let `P` be the multiplicity polynomial, `d ≥ 2`, and `κ > 0`.
Keep the Taylor contributions of two shifts together: their sum controls
the linear term, and their sum of squares controls the quadratic term.
The center scale satisfies `κ ≤ K ≤ 2κ`; put `r = K/κ`.

The assumed lower bounds are
`u + v ≥ (4 - 16s - E₁)Kq²` and
`u² + v² ≥ (8 - E₂)K²q²`, with `q > 0`, `s ≥ 1`, and `E₁, E₂ ≥ 0`.
The common radius `H = 2Bκq` satisfies `H ≤ κ/2` and `dH/κ ≤ log 2`,
so the two-point Taylor lower bound applies on a positive interval.

## Leading contribution and error budget

After factoring out `P(κ)dq²`, the error-free coefficient is
`r(4 - 16s + 4(d - 1)r)`. Since `1 ≤ r ≤ 2` and
`s ≤ d/4 - η`, this coefficient is at least `16η`.
The lower shift-sum coefficient is nonpositive, so the upper bound
on `P'(κ)` controls its possible loss. For the quadratic term, keep
the leading curvature contribution and bound its error separately.

The four normalized losses are at most
`2E₁ + 2dE₂ + 16B²d²/κ + 256B³d²q`.
They represent the shift-sum error, squared-shift error, curvature error,
and cubic Taylor remainder. The strict budget in the statement puts
their sum below `16η`, giving `P(κ + u) + P(κ + v) > 2P(κ)`.
It also implies `η > 0`; this positivity is derived in the proof.
-/

@[expose] public section

namespace Steklov

/-- A strict polynomial pair gain follows from the stated lower bounds
on the sum and squared shifts when their normalized errors, curvature
error, and cubic Taylor remainder fit within the margin `16η`.
Retain both Taylor terms and use `1 ≤ K/κ ≤ 2` to compare the leading
coefficient with the distance below the quarter transition. -/
theorem multiplicityPolynomial_transition_pair_gain {d : ℕ} (hd : 2 ≤ d)
    {κ K u v q s B E₁ E₂ η : ℝ}
    (hk : 0 < κ) (hK : κ ≤ K) (hK2 : K ≤ 2 * κ)
    (hq : 0 < q) (hs : 1 ≤ s) (hB : 0 ≤ B)
    (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂)
    (hu : |u| ≤ 2 * B * κ * q) (hv : |v| ≤ 2 * B * κ * q)
    (hsize : 2 * B * q ≤ 1 / 2) (hsmall : (d : ℝ) * (2 * B * κ * q) / κ ≤ Real.log 2)
    (hmean : (4 - 16 * s - E₁) * K * q ^ 2 ≤ u + v)
    (hvariance : (8 - E₂) * K ^ 2 * q ^ 2 ≤ u ^ 2 + v ^ 2)
    (hmargin : s ≤ (d : ℝ) / 4 - η)
    (herror : E₁ * 2 + E₂ * (2 * d) +
      16 * B ^ 2 * (d : ℝ) ^ 2 / κ + 256 * B ^ 3 * (d : ℝ) ^ 2 * q < 16 * η) :
    2 * multiplicityPolynomial d κ <
      multiplicityPolynomial d (κ + u) + multiplicityPolynomial d (κ + v) := by
  have hDimensionPositive : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hDimensionReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hDimensionMinusOneNonnegative : 0 ≤ (d : ℝ) - 1 := by linarith only [hDimensionReal]
  have hPolynomialPositive := multiplicityPolynomial_pos hd hk
  have hCenterPositive : 0 < K := hk.trans_le hK
  have hTotalErrorNonnegative : 0 ≤ E₁ * 2 + E₂ * (2 * d) +
      16 * B ^ 2 * (d : ℝ) ^ 2 / κ + 256 * B ^ 3 * (d : ℝ) ^ 2 * q := by positivity
  have hMarginPositive : 0 < η := by linarith only [herror, hTotalErrorNonnegative]
  -- The common shift radius supplies the positive interval for both Taylor bounds.
  have hRadiusNonnegative : 0 ≤ 2 * B * κ * q := by positivity
  have hRadiusAtMostHalfDegree : 2 * B * κ * q ≤ κ / 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hsize hk.le]
  have hPairTaylorLower := multiplicityPolynomial_pair_taylor_lower hd hk
    hRadiusNonnegative hRadiusAtMostHalfDegree hu hv hsmall
  -- The lower bound on the shift sum is nonpositive, so use the upper derivative bound.
  have hFirstDerivativeBounds := multiplicityPolynomial_first_bounds hd hk
  have hShiftSumLowerNonpositive : (4 - 16 * s - E₁) * K * q ^ 2 ≤ 0 := by
    have hCoefficientNonpositive : 4 - 16 * s - E₁ ≤ 0 := by linarith only [hs, hE₁]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hCoefficientNonpositive hCenterPositive.le) (sq_nonneg q)
  have hLinearContributionLower :=
    (mul_le_mul_of_nonpos_left hFirstDerivativeBounds.2 hShiftSumLowerNonpositive).trans
    (mul_le_mul_of_nonneg_right hmean hFirstDerivativeBounds.1)
  -- Separate the leading curvature contribution from its normalized error.
  have hNormalizedCurvatureLower := (abs_le.mp (multiplicityPolynomial_second_error hd hk)).1
  have hCurvatureLower : multiplicityPolynomial d κ *
      ((d : ℝ) * ((d : ℝ) - 1) / κ ^ 2 - 4 * (d : ℝ) ^ 3 / κ ^ 3) ≤
        deriv (deriv (multiplicityPolynomial d)) κ := by
    have hNormalizedCurvatureBound :
        (d : ℝ) * ((d : ℝ) - 1) / κ ^ 2 - 4 * (d : ℝ) ^ 3 / κ ^ 3 ≤
        deriv (deriv (multiplicityPolynomial d)) κ / multiplicityPolynomial d κ := by
      linarith only [hNormalizedCurvatureLower]
    simpa only [mul_comm (multiplicityPolynomial d κ)] using
      (le_div_iff₀ hPolynomialPositive).mp hNormalizedCurvatureBound
  have hSquaredShiftsNonnegative : 0 ≤ u ^ 2 + v ^ 2 := add_nonneg (sq_nonneg u) (sq_nonneg v)
  have hQuadraticContributionLower := mul_le_mul_of_nonneg_left hCurvatureLower
    (div_nonneg hSquaredShiftsNonnegative (by norm_num : (0 : ℝ) ≤ 2))
  have hLeadingQuadraticLower := mul_le_mul_of_nonneg_right hvariance
    (show 0 ≤ multiplicityPolynomial d κ * ((d : ℝ) * ((d : ℝ) - 1) / κ ^ 2) / 2 by positivity)
  have hSquaredShiftsUpper : u ^ 2 + v ^ 2 ≤ 8 * B ^ 2 * κ ^ 2 * q ^ 2 := by
    have hUpperShiftSquare := (sq_le_sq₀ (abs_nonneg u) hRadiusNonnegative).mpr hu
    have hOtherShiftSquare := (sq_le_sq₀ (abs_nonneg v) hRadiusNonnegative).mpr hv
    simp only [sq_abs] at hUpperShiftSquare hOtherShiftSquare
    nlinarith only [hUpperShiftSquare, hOtherShiftSquare]
  have hCurvatureErrorUpper := mul_le_mul_of_nonneg_right hSquaredShiftsUpper
    (show 0 ≤ multiplicityPolynomial d κ * (4 * (d : ℝ) ^ 3 / κ ^ 3) / 2 by positivity)
  have hQuadraticContributionWithError : (8 - E₂) * K ^ 2 * q ^ 2 *
      (multiplicityPolynomial d κ * ((d : ℝ) * ((d : ℝ) - 1) / κ ^ 2) / 2) -
      16 * B ^ 2 * multiplicityPolynomial d κ * (d : ℝ) ^ 3 * q ^ 2 / κ ≤
        (u ^ 2 + v ^ 2) / 2 * deriv (deriv (multiplicityPolynomial d)) κ := by
    have hCurvatureErrorIdentity : (8 * B ^ 2 * κ ^ 2 * q ^ 2) *
        (multiplicityPolynomial d κ * (4 * (d : ℝ) ^ 3 / κ ^ 3) / 2) =
        16 * B ^ 2 * multiplicityPolynomial d κ * (d : ℝ) ^ 3 * q ^ 2 / κ := by
      field_simp
      ring
    rw [hCurvatureErrorIdentity] at hCurvatureErrorUpper
    nlinarith only [hQuadraticContributionLower, hLeadingQuadraticLower, hCurvatureErrorUpper]
  -- Normalize by `P(κ)dq²`; the ratio `K/κ` keeps the sharp leading coefficient.
  have hLeadingContributionsLower : 16 * η * multiplicityPolynomial d κ * d * q ^ 2 -
      (2 * E₁ + 2 * E₂ * d) * multiplicityPolynomial d κ * d * q ^ 2 ≤
      ((4 - 16 * s - E₁) * K * q ^ 2) * (multiplicityPolynomial d κ * d / κ) +
      (8 - E₂) * K ^ 2 * q ^ 2 *
        (multiplicityPolynomial d κ * ((d : ℝ) * ((d : ℝ) - 1) / κ ^ 2) / 2) := by
    have hCenterRatioLower : 1 ≤ K / κ := (le_div_iff₀ hk).mpr (by simpa only [one_mul] using hK)
    have hCenterRatioUpper : K / κ ≤ 2 := (div_le_iff₀ hk).mpr hK2
    have hErrorFreeCoefficientLower :
        16 * η ≤ (K / κ) * (4 - 16 * s + 4 * ((d : ℝ) - 1) * (K / κ)) := by
      have hDimensionCorrectionNonnegative := mul_nonneg hDimensionMinusOneNonnegative
        (show 0 ≤ K / κ - 1 by linarith only [hCenterRatioLower])
      have hInnerCoefficientLower : 16 * η ≤ 4 - 16 * s + 4 * ((d : ℝ) - 1) * (K / κ) := by
        nlinarith only [hDimensionCorrectionNonnegative, hmargin]
      have hRatioCorrectionNonnegative := mul_nonneg
        (show 0 ≤ K / κ - 1 by linarith only [hCenterRatioLower])
        (show 0 ≤ 4 - 16 * s + 4 * ((d : ℝ) - 1) * (K / κ) by
          linarith only [hInnerCoefficientLower, hMarginPositive])
      nlinarith only [hRatioCorrectionNonnegative, hInnerCoefficientLower]
    have hShiftSumErrorBound : E₁ * (K / κ) ≤ 2 * E₁ := by nlinarith only [hE₁, hCenterRatioUpper]
    have hSquaredShiftErrorBound : E₂ * ((d : ℝ) - 1) * (K / κ) ^ 2 / 2 ≤ 2 * E₂ * d := by
      have hCenterRatioSquareUpper : (K / κ) ^ 2 ≤ 4 := by
        nlinarith only [hCenterRatioLower, hCenterRatioUpper]
      have hScaledSquaredShiftError := mul_le_mul_of_nonneg_left hCenterRatioSquareUpper
        (show 0 ≤ E₂ * ((d : ℝ) - 1) / 2 by positivity)
      nlinarith only [hScaledSquaredShiftError, hE₂]
    have hScaledComparison := mul_le_mul_of_nonneg_right
      (show 16 * η - (2 * E₁ + 2 * E₂ * d) ≤
        (K / κ) * (4 - 16 * s - E₁) +
          (8 - E₂) * (K / κ) ^ 2 * ((d : ℝ) - 1) / 2 by
        nlinarith only [hErrorFreeCoefficientLower, hShiftSumErrorBound, hSquaredShiftErrorBound])
      (show 0 ≤ multiplicityPolynomial d κ * d * q ^ 2 by positivity)
    convert hScaledComparison using 1 <;> field_simp
  have hStrictErrorBudget := mul_lt_mul_of_pos_right herror
    (show 0 < multiplicityPolynomial d κ * d * q ^ 2 by positivity)
  -- Express the cubic remainder and all other losses in this same normalization.
  have hCubicRemainderIdentity :
      32 * multiplicityPolynomial d κ * (d : ℝ) ^ 3 * (2 * B * κ * q) ^ 3 / κ ^ 3 =
        256 * B ^ 3 * multiplicityPolynomial d κ * (d : ℝ) ^ 3 * q ^ 3 := by
    field_simp
    ring
  rw [hCubicRemainderIdentity] at hPairTaylorLower
  have hTotalErrorIdentity : (E₁ * 2 + E₂ * (2 * d) + 16 * B ^ 2 * (d : ℝ) ^ 2 / κ +
      256 * B ^ 3 * (d : ℝ) ^ 2 * q) * (multiplicityPolynomial d κ * d * q ^ 2) =
      (2 * E₁ + 2 * E₂ * d) * multiplicityPolynomial d κ * d * q ^ 2 +
      16 * B ^ 2 * multiplicityPolynomial d κ * (d : ℝ) ^ 3 * q ^ 2 / κ +
      256 * B ^ 3 * multiplicityPolynomial d κ * (d : ℝ) ^ 3 * q ^ 3 := by
    ring
  rw [hTotalErrorIdentity] at hStrictErrorBudget
  linarith only [hPairTaylorLower, hLinearContributionLower, hQuadraticContributionWithError,
    hLeadingContributionsLower, hStrictErrorBudget]

end Steklov
