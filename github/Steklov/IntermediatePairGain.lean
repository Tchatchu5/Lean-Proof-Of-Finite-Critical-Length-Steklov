module

public import Steklov.MultiplicityCurvature

/-!
# Polynomial gain from one positive shift and a controlled sum

Let `P` be the multiplicity polynomial with `d ≥ 4`, `κ > 0`, and
`κ ≥ 16d`. For positive `q` and `s`, assume the upper shift satisfies
`κq ≤ u ≤ κ`, the other evaluation point satisfies `κ + v > 0`,
and the sum of shifts is at least `-34κsq²`.

On `[κ, κ + u] ⊆ [κ, 2κ]`, use the curvature bound
`B = P(κ)d²/(16κ²)` to retain the gain `Bu²/2`.
At `κ + v`, use the tangent-line lower bound; no sign condition on
`v` is needed. Adding gives a linear term `(u + v)P'(κ)` and a
positive quadratic term from the upper shift alone.

The derivative bound `0 ≤ P'(κ) ≤ P(κ)d/κ` limits the possible
linear loss to `34sP(κ)dq²`, while the quadratic gain is at least
`P(κ)d²q²/32`. Their difference is positive when `d > 1088s`;
the stated finite criterion `4096s ≤ d` provides this strict margin.
Thus the sum of the two polynomial values exceeds `2P(κ)`.
-/

@[expose] public section

namespace Steklov

open Set

/-- A sufficiently large positive shift yields a strict pair gain despite
the allowed loss in the sum of shifts. Apply a quadratic lower bound
to `κ + u` and a tangent bound to the positive point `κ + v`, then
compare the explicit quadratic gain with the worst permitted linear loss. -/
theorem multiplicityPolynomial_pair_gain {d : ℕ} (hd : 4 ≤ d) {κ u v q s : ℝ}
    (hk : 0 < κ) (hkd : 16 * (d : ℝ) ≤ κ) (hq : 0 < q) (hs : 0 < s)
    (hu : κ * q ≤ u) (huκ : u ≤ κ) (hv : 0 < κ + v)
    (hsum : -(34 * κ * s * q ^ 2) ≤ u + v) (hsd : 4096 * s ≤ d) :
    2 * multiplicityPolynomial d κ <
      multiplicityPolynomial d (κ + u) + multiplicityPolynomial d (κ + v) := by
  have hDimensionAtLeastTwo : 2 ≤ d := by omega
  have hDimensionPositive : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hPolynomialPositive := multiplicityPolynomial_pos hDimensionAtLeastTwo hk
  have hUpperShiftPositive : 0 < u := (mul_pos hk hq).trans_le hu
  let B := multiplicityPolynomial d κ * (d : ℝ) ^ 2 / (16 * κ ^ 2)
  have hCurvatureNonnegative : 0 ≤ B := by
    dsimp [B]
    positivity
  -- Only the positive shift needs the quantitative curvature estimate.
  have hCurvatureBound (y : ℝ) (hy : y ∈ uIcc κ (κ + u)) :
      B ≤ deriv (deriv (multiplicityPolynomial d)) y := by
    rw [uIcc_of_le (by linarith only [hUpperShiftPositive] : κ ≤ κ + u)] at hy
    exact multiplicityPolynomial_upper_interval_curvature hd hk hkd
      ⟨hy.1, by linarith only [hy.2, huκ]⟩
  have hUpperTaylorBound := linear_taylor_lower
    ((multiplicityPolynomial_contDiff d).of_le (by simp))
    (B := B) (a := κ) (x := κ + u) hCurvatureBound
  have hOtherTangentBound := multiplicityPolynomial_tangent_lower hDimensionAtLeastTwo hk hv
  have hDerivativeBounds := multiplicityPolynomial_first_bounds hDimensionAtLeastTwo hk
  -- The sum may be negative, so use the upper derivative bound to limit its loss.
  have hActualLinearBound := mul_le_mul_of_nonneg_right hsum hDerivativeBounds.1
  have hSumLowerBoundNonpositive : -(34 * κ * s * q ^ 2) ≤ 0 := neg_nonpos.mpr (by positivity)
  have hWorstLinearBound :=
    mul_le_mul_of_nonpos_left hDerivativeBounds.2 hSumLowerBoundNonpositive
  have hLinearLossBound : -(34 * s * multiplicityPolynomial d κ * d * q ^ 2) ≤
      (u + v) * deriv (multiplicityPolynomial d) κ := by
    have hCancellationIdentity : -(34 * κ * s * q ^ 2) * (multiplicityPolynomial d κ * d / κ) =
        -(34 * s * multiplicityPolynomial d κ * d * q ^ 2) := by
      field_simp
    rw [hCancellationIdentity] at hWorstLinearBound
    exact hWorstLinearBound.trans hActualLinearBound
  have hUpperShiftSquareBound : κ ^ 2 * q ^ 2 ≤ u ^ 2 := by
    have hSquareComparison := (sq_le_sq₀ (mul_pos hk hq).le hUpperShiftPositive.le).mpr hu
    simpa only [mul_pow] using hSquareComparison
  have hQuadraticGainBound :
      multiplicityPolynomial d κ * (d : ℝ) ^ 2 * q ^ 2 / 32 ≤ u ^ 2 / 2 * B := by
    have hScaledSquareBound :=
      mul_le_mul_of_nonneg_right hUpperShiftSquareBound hCurvatureNonnegative
    have hCancellationIdentity : κ ^ 2 * q ^ 2 * B / 2 =
        multiplicityPolynomial d κ * (d : ℝ) ^ 2 * q ^ 2 / 32 := by
      dsimp [B]
      field_simp
      norm_num
    rw [← hCancellationIdentity]
    nlinarith only [hScaledSquareBound]
  have hDimensionMarginPositive : 0 < (d : ℝ) - 1088 * s := by linarith only [hsd, hs]
  -- The dimensional margin makes the quadratic gain strictly exceed the linear loss.
  have hPositiveGainProduct := mul_pos
    (mul_pos (mul_pos hPolynomialPositive hDimensionPositive) (sq_pos_of_pos hq))
    hDimensionMarginPositive
  have hNetGainPositive : 0 < multiplicityPolynomial d κ * (d : ℝ) ^ 2 * q ^ 2 / 32 -
      34 * s * multiplicityPolynomial d κ * d * q ^ 2 := by
    nlinarith only [hPositiveGainProduct]
  simp only [add_sub_cancel_left] at hUpperTaylorBound hOtherTangentBound
  linarith only [hUpperTaylorBound, hOtherTangentBound, hLinearLossBound,
    hQuadraticGainBound, hNetGainPositive]

end Steklov
