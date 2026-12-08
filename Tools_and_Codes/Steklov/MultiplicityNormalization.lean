module

public import Steklov.MultiplicityTaylor
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Normalize the first derivative by a discrete multiplicity

Here `d = n - 1`, and `m_κ` denotes `multiplicity d κ`.
The source's derivative expansions are normalized by this discrete
multiplicity. The interpolation identities give
`P(κ + 1) = cumulative d κ` and `P(κ + 1) - P(κ) = m_κ`.

## Bound the size of the cumulative count

A weighted binomial identity gives
`d * cumulative d κ ≤ (κ + d) * m_κ` for positive dimension and degree.
After casting to real numbers and dividing by positive quantities, this
bounds the ratio `P(κ + 1)/m_κ` by `(κ + d)/d`.

## Compare the derivative with the unit finite difference

The mean value theorem produces `c ∈ (κ, κ + 1)` with `P'(c) = m_κ`.
On the unit interval, the second derivative has absolute value at most
`B = P(κ + 1)d²/κ²`. Its bound implies
`|P'(c) - P'(κ)| ≤ B|c - κ| ≤ B`.

Divide by `m_κ > 0` and apply the cumulative ratio estimate to obtain
`|P'(κ)/m_κ - 1| ≤ d(κ + d)/κ²`.
This is a finite form of the source's first estimate in `P derivatives`;
when `κ ≥ d`, its right side is at most `2d/κ`.
-/

@[expose] public section

namespace Steklov

/-- Bound the cumulative count through positive degree `κ` by its last
term: `d * cumulative d κ ≤ (κ + d) * multiplicity d κ`.
Write `κ` as a successor, express the count and last term as binomial
sums, and use weighted binomial identities on the two summands. -/
theorem dimension_mul_cumulative_le {d κ : ℕ} (hd : 1 ≤ d) (hκ : 1 ≤ κ) :
    d * cumulative d κ ≤ (κ + d) * multiplicity d κ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : κ ≠ 0)
  rw [cumulative_eq_choose hd]
  simp only [multiplicity, Nat.succ_eq_add_one]
  have hDimensionPredecessor : d - 1 + 1 = d := by omega
  have hUpperChooseWeight := Nat.add_one_mul_choose_eq (k + d) (d - 1)
  have hLowerChooseWeight := Nat.add_one_mul_choose_eq (k + d - 1) (d - 1)
  rw [hDimensionPredecessor] at hUpperChooseWeight hLowerChooseWeight
  have hUpperArgument : k + 1 + d = k + d + 1 := by omega
  have hCenterArgument : k + d + 1 - 1 = k + d := by omega
  have hLowerArgument : k + d - 1 + 1 = k + d := by omega
  rw [hUpperArgument, hCenterArgument]
  rw [hLowerArgument] at hLowerChooseWeight
  nlinarith only [hUpperChooseWeight, hLowerChooseWeight,
    Nat.zero_le ((k + d - 1).choose (d - 1))]

/-- The real ratio of the cumulative count through `κ` to its last
multiplicity is at most `(κ + d)/d`. Cast the preceding integer bound
and divide by the positive dimension and multiplicity. -/
theorem cumulative_div_multiplicity_le {d κ : ℕ} (hd : 2 ≤ d) (hκ : 1 ≤ κ) :
    (cumulative d κ : ℝ) / multiplicity d κ ≤ ((κ : ℝ) + d) / d := by
  have hDimensionPositive : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hMultiplicityPositive : (0 : ℝ) < multiplicity d κ := by
    exact_mod_cast multiplicity_pos (by omega : 1 ≤ d) κ
  apply (div_le_div_iff₀ hMultiplicityPositive hDimensionPositive).2
  have hWeightedCount := dimension_mul_cumulative_le (by omega : 1 ≤ d) hκ
  exact_mod_cast (show cumulative d κ * d ≤ (κ + d) * multiplicity d κ by
    simpa only [Nat.mul_comm] using hWeightedCount)

/-- At positive integer `κ`, the unit difference `P(κ + 1) - P(κ)`
is exactly `m_κ`. Reindex the consecutive-difference theorem at `κ - 1`;
positivity of `κ` justifies casting its natural subtraction to ℝ. -/
lemma multiplicityPolynomial_unit_difference {d κ : ℕ} (hd : 2 ≤ d) (hκ : 1 ≤ κ) :
    multiplicityPolynomial d ((κ : ℝ) + 1) - multiplicityPolynomial d κ =
      (multiplicity d κ : ℝ) := by
  have hConsecutiveDifference := multiplicityPolynomial_step hd (κ - 1)
  have hUpperArgument : ((κ - 1 : ℕ) : ℝ) + 2 = (κ : ℝ) + 1 := by
    rw [Nat.cast_sub hκ, Nat.cast_one]
    ring
  have hBaseArgument : ((κ - 1 : ℕ) : ℝ) + 1 = (κ : ℝ) := by
    rw [Nat.cast_sub hκ, Nat.cast_one]
    ring
  rw [hUpperArgument, hBaseArgument, Nat.sub_add_cancel hκ] at hConsecutiveDifference
  exact hConsecutiveDifference

/-- Bound the relative difference between `P'(κ)` and the discrete
multiplicity `m_κ` by `d(κ + d)/κ²`.
The mean value theorem identifies `m_κ` with `P'(c)` on the unit interval.
Bound the variation of `P'` by its second derivative, divide by the
positive multiplicity, and use the cumulative-to-multiplicity ratio bound. -/
theorem multiplicityPolynomial_first_normalized_error {d κ : ℕ}
    (hd : 2 ≤ d) (hκ : 1 ≤ κ) :
    |deriv (multiplicityPolynomial d) κ / (multiplicity d κ : ℝ) - 1| ≤
      (d : ℝ) * ((κ : ℝ) + d) / (κ : ℝ)^2 := by
  have hDegreePositive : (0 : ℝ) < κ := by exact_mod_cast (show 0 < κ by omega)
  have hMultiplicityPositive : (0 : ℝ) < multiplicity d κ := by
    exact_mod_cast multiplicity_pos (by omega : 1 ≤ d) κ
  have hUpperPositive : (0 : ℝ) < (κ : ℝ) + 1 := by linarith only [hDegreePositive]
  have hUpperPolynomialPositive := multiplicityPolynomial_pos hd hUpperPositive
  let B := multiplicityPolynomial d ((κ : ℝ) + 1) * (d : ℝ)^2 / (κ : ℝ)^2
  have hBoundNonnegative : 0 ≤ B := by
    dsimp [B]
    positivity
  -- A common second-derivative bound controls variation throughout the unit interval.
  have hSecondDerivativeBound (y : ℝ) (hy : y ∈ Set.Icc (κ : ℝ) ((κ : ℝ) + 1)) :
      |deriv (deriv (multiplicityPolynomial d)) y| ≤ B := by
    have hPointPositive := hDegreePositive.trans_le hy.1
    have hPolynomialComparison :=
      multiplicityPolynomial_monotoneOn hd hPointPositive.le hUpperPositive.le hy.2
    calc
      _ ≤ multiplicityPolynomial d y * (d : ℝ)^2 / y^2 :=
        multiplicityPolynomial_second_bound hd hPointPositive
      _ ≤ multiplicityPolynomial d ((κ : ℝ) + 1) * (d : ℝ)^2 / y^2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hPolynomialComparison (by positivity)) (by positivity)
      _ ≤ B := div_le_div_of_nonneg_left (by positivity) (pow_pos hDegreePositive 2)
        (pow_le_pow_left₀ hDegreePositive.le hy.1 2)
  -- The slope over this interval is exactly the discrete multiplicity.
  obtain ⟨c, hMeanPoint, hDerivativeAtMeanPoint⟩ :=
    exists_deriv_eq_slope (multiplicityPolynomial d)
    (by linarith : (κ : ℝ) < (κ : ℝ) + 1)
    (multiplicityPolynomial_differentiable d).continuous.continuousOn
    (multiplicityPolynomial_differentiable d).differentiableOn
  rw [multiplicityPolynomial_unit_difference hd hκ,
    show (κ : ℝ) + 1 - κ = 1 by ring, div_one] at hDerivativeAtMeanPoint
  have hBaseInInterval : (κ : ℝ) ∈ Set.Icc (κ : ℝ) ((κ : ℝ) + 1) := by
    constructor <;> linarith
  have hMeanPointInInterval : c ∈ Set.Icc (κ : ℝ) ((κ : ℝ) + 1) :=
    ⟨hMeanPoint.1.le, hMeanPoint.2.le⟩
  -- Apply the derivative bound to `P'` between `κ` and the mean-value point.
  have hDerivativeVariation := Convex.norm_image_sub_le_of_norm_deriv_le
    (s := Set.Icc (κ : ℝ) ((κ : ℝ) + 1)) (x := (κ : ℝ)) (y := c)
    (fun y hy =>
      (multiplicityPolynomial_second_hasDerivAt hd
        (hDegreePositive.trans_le hy.1)).differentiableAt)
    (fun y hy => by
      rw [Real.norm_eq_abs]
      exact hSecondDerivativeBound y hy)
    (convex_Icc (κ : ℝ) ((κ : ℝ) + 1)) hBaseInInterval hMeanPointInInterval
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hDerivativeAtMeanPoint] at hDerivativeVariation
  have hMeanPointDistance : |c - (κ : ℝ)| ≤ 1 := by
    rw [abs_of_pos (sub_pos.mpr hMeanPoint.1)]
    linarith only [hMeanPoint.2]
  have hUnnormalizedError : |(multiplicity d κ : ℝ) - deriv (multiplicityPolynomial d) κ| ≤ B := by
    exact hDerivativeVariation.trans (by
      nlinarith only [mul_nonneg hBoundNonnegative (sub_nonneg.mpr hMeanPointDistance)])
  have hNormalizedErrorIdentity : deriv (multiplicityPolynomial d) κ / (multiplicity d κ : ℝ) - 1 =
      (deriv (multiplicityPolynomial d) κ - (multiplicity d κ : ℝ)) / multiplicity d κ := by
    field_simp
  rw [hNormalizedErrorIdentity, abs_div, abs_of_pos hMultiplicityPositive, abs_sub_comm]
  -- Divide the raw error by `m_κ`, then replace the cumulative ratio by its bound.
  calc
    _ ≤ B / multiplicity d κ :=
      div_le_div_of_nonneg_right hUnnormalizedError hMultiplicityPositive.le
    _ = ((cumulative d κ : ℝ) / multiplicity d κ) * ((d : ℝ)^2 / (κ : ℝ)^2) := by
      dsimp [B]
      rw [multiplicityPolynomial_nat hd]
      ring
    _ ≤ (((κ : ℝ) + d) / d) * ((d : ℝ)^2 / (κ : ℝ)^2) :=
      mul_le_mul_of_nonneg_right (cumulative_div_multiplicity_le hd hκ) (by positivity)
    _ = _ := by field_simp

end Steklov
