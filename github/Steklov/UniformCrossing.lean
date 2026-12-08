module

public import Steklov.CrossingLogSizes

/-!
# An explicit uniform error bound for the crossing-time expansion

Write `T` for the Dirichlet crossing at degree `κ - a - 1` minus the
Neumann crossing at degree `κ + a`. With `h = n - 2` and
`H = log (2κ/a)`, the source expands

`2κT = -1/a + (a/κ)(2H - 1) + error`.

This file gives an explicit finite error bound for `h ≥ 0`, `a ≥ 2`,
and `4(a + h + 1) ≤ κ`. Its coefficients are independent of all three
parameters. The bound is deliberately coarse, including a factor
`(h + 1)(H + 2)/κ`; later files show that it is small enough for the
source's asymptotic conclusion in the exponential degree regime.

## Separate the five errors

Let `r = (a + h + 1)/κ ≤ 1/4`. Normalize the two rates by `2κ`,
writing their reciprocal factors as `A = 1/(1 + zD)` and
`B = 1/(1 + zN)`. Then `2κT = A V - B U` exactly.

The proof bounds the logarithmic difference error, the deviation of
`U + V` from `2H`, the remaining shift term, and the two products of
reciprocal errors with logarithms. An exact algebraic decomposition
shows that these are all the errors; adding their bounds gives the result.

The second theorem multiplies by the positive offset `a`. It controls
`2κaT` around `-1 + (a²/κ)(2H - 1)`, the normalization used to
determine the sign of the crossing gap near the sharp transition.
-/

@[expose] public section

namespace Steklov

/-- Bound the error in `2κT = -1/a + (a/κ)(2 log (2κ/a) - 1)`.
The three explicit contributions have sizes `2/a²`,
`4(h + 1)(H + 2)/κ`, and `20(H + 2)r²`, where
`H = log (2κ/a)` and `r = (a + h + 1)/κ`.
The range ensures that all logarithm and reciprocal estimates apply. -/
theorem crossing_time_error {h κ a : ℝ}
    (hh : 0 ≤ h) (ha : 2 ≤ a) (hrange : 4 * (a + h + 1) ≤ κ) :
    |2 * κ * (dirichletCrossing h κ (κ - a - 1) -
        neumannCrossing h κ (κ + a)) + 1 / a -
        (a / κ) * (2 * Real.log (2 * κ / a) - 1)| ≤
      2 / a^2 + 4 * (h + 1) * (Real.log (2 * κ / a) + 2) / κ +
        20 * (Real.log (2 * κ / a) + 2) * ((a + h + 1) / κ)^2 := by
  let H := Real.log (2 * κ / a)
  let U := crossingU h κ a
  let V := crossingV h κ a
  let r := (a + h + 1) / κ
  -- The original rates are `2κ(1 + zD)` and `2κ(1 + zN)`.
  let zD := (h - 2 * a - 2) / (2 * κ)
  let zN := (h + 2 * a) / (2 * κ)
  let A := 1 / (1 + zD)
  let B := 1 / (1 + zN)
  have hOffsetPositive : 0 < a := by linarith
  have hDegreePositive : 0 < κ := by linarith
  have hRelativeSizeNonnegative : 0 ≤ r := by
    dsimp [r]
    positivity
  have hRelativeSizeSmall : r ≤ 1 / 4 := by
    dsimp [r]
    apply (div_le_iff₀ hDegreePositive).2
    linarith
  have hCommonLogNonnegative : 0 ≤ H := by
    apply Real.log_nonneg
    apply (le_div_iff₀ hOffsetPositive).2
    linarith
  -- Both reciprocal perturbations are bounded by `r`, hence by one quarter.
  have hDirichletRelativeBound : |zD| ≤ r := by
    dsimp [zD, r]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * κ)]
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * κ) hDegreePositive).2
    have hNumeratorBound : |h - 2 * a - 2| ≤ 2 * (a + h + 1) := by
      apply abs_le.mpr
      constructor <;> linarith
    nlinarith
  have hNeumannRelativeBound : |zN| ≤ r := by
    dsimp [zN, r]
    rw [abs_of_nonneg (by positivity)]
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * κ) hDegreePositive).2
    nlinarith [mul_nonneg (show 0 ≤ h + 2 by linarith) hDegreePositive.le]
  have hDirichletSquareBound : zD^2 ≤ r^2 := by nlinarith [sq_abs zD, abs_nonneg zD]
  have hNeumannSquareBound : zN^2 ≤ r^2 := by nlinarith [sq_abs zN, abs_nonneg zN]
  have hDirichletReciprocalError : |A - (1 - zD)| ≤ 2 * r^2 :=
    (inv_one_add_error (hDirichletRelativeBound.trans (by linarith))).trans (by linarith)
  have hNeumannReciprocalError : |B - (1 - zN)| ≤ 2 * r^2 :=
    (inv_one_add_error (hNeumannRelativeBound.trans (by linarith))).trans (by linarith)
  -- Each logarithm has size at most `H + 2`; their sum is close to `2H`.
  obtain ⟨hNeumannLogDeviation, hDirichletLogDeviation⟩ :=
    crossing_log_size_bounds (κ := κ) hh ha (by linarith)
  change |U - H| ≤ 4 * r at hNeumannLogDeviation
  change |V - H| ≤ 2 / a + 2 * r at hDirichletLogDeviation
  have hOffsetCorrectionBound : 2 / a ≤ 1 := by
    apply (div_le_iff₀ hOffsetPositive).2
    linarith only [ha]
  have hNeumannLogSize : |U| ≤ H + 2 := by
    rcases abs_le.mp hNeumannLogDeviation with ⟨hl, hu⟩
    apply abs_le.mpr
    constructor <;> linarith
  have hDirichletLogSize : |V| ≤ H + 2 := by
    rcases abs_le.mp hDirichletLogDeviation with ⟨hl, hu⟩
    apply abs_le.mpr
    constructor <;> linarith
  have hLogSumDeviation : |U + V - 2 * H| ≤ 2 / a + 6 * r := by
    have hTriangleBound := abs_add_le (U - H) (V - H)
    have hSumIdentity : U - H + (V - H) = U + V - 2 * H := by ring
    rw [hSumIdentity] at hTriangleBound
    linarith
  have hOffsetRelativeBound : a / κ ≤ r := by
    dsimp [r]
    apply (div_le_div_iff_of_pos_right hDegreePositive).2
    linarith
  -- Multiplication by `a/κ ≤ r` turns the logarithmic-sum deviation into an error.
  have hLogSumError : |(a / κ) * (U + V - 2 * H)| ≤ 2 / κ + 6 * r^2 := by
    rw [abs_mul, abs_of_pos (div_pos hOffsetPositive hDegreePositive)]
    calc
      _ ≤ (a / κ) * (2 / a + 6 * r) :=
        mul_le_mul_of_nonneg_left hLogSumDeviation (by positivity)
      _ = 2 / κ + 6 * (a / κ) * r := by field_simp
      _ ≤ _ := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hOffsetRelativeBound) hRelativeSizeNonnegative]
  -- Bound the remaining shift contribution using the sizes of `U` and `V`.
  have hShiftError : |((2 - h) * V + h * U) / (2 * κ)| ≤ (h + 1) * (H + 2) / κ := by
    have hShiftCoefficientBound : |2 - h| ≤ h + 2 := by
      apply abs_le.mpr
      constructor <;> linarith
    have hTriangleBound : |(2 - h) * V + h * U| ≤ (h + 2) * (H + 2) + h * (H + 2) := by
      calc
        _ ≤ |(2 - h) * V| + |h * U| := abs_add_le _ _
        _ = |2 - h| * |V| + h * |U| := by rw [abs_mul, abs_mul, abs_of_nonneg hh]
        _ ≤ _ := add_le_add
          (mul_le_mul hShiftCoefficientBound hDirichletLogSize (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left hNeumannLogSize hh)
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * κ)]
    calc
      _ ≤ ((h + 2) * (H + 2) + h * (H + 2)) / (2 * κ) :=
        div_le_div_of_nonneg_right hTriangleBound (by positivity)
      _ = _ := by ring
  -- Each quadratic reciprocal remainder is multiplied by a logarithm of size `H + 2`.
  have hDirichletProductError : |(A - (1 - zD)) * V| ≤ 2 * r^2 * (H + 2) := by
    rw [abs_mul]
    exact mul_le_mul hDirichletReciprocalError hDirichletLogSize (abs_nonneg _) (by positivity)
  have hNeumannProductError : |(B - (1 - zN)) * U| ≤ 2 * r^2 * (H + 2) := by
    rw [abs_mul]
    exact mul_le_mul hNeumannReciprocalError hNeumannLogSize (abs_nonneg _) (by positivity)
  have hLogDifferenceError := crossing_log_difference_error_uniform (κ := κ) hh ha (by linarith)
  change |V - U + 1 / a + a / κ| ≤ 2 / a^2 + (h + 1) / κ + 6 * r^2 at hLogDifferenceError
  -- This exact identity accounts for all five errors relative to the leading terms.
  have hErrorDecomposition : A * V - B * U + 1 / a - (a / κ) * (2 * H - 1) =
      (V - U + 1 / a + a / κ) + (a / κ) * (U + V - 2 * H) +
        ((2 - h) * V + h * U) / (2 * κ) +
        (A - (1 - zD)) * V - (B - (1 - zN)) * U := by
    dsimp [zD, zN]
    field_simp
    ring
  have hCombinedError : |A * V - B * U + 1 / a - (a / κ) * (2 * H - 1)| ≤
      (2 / a^2 + (h + 1) / κ + 6 * r^2) + (2 / κ + 6 * r^2) +
        (h + 1) * (H + 2) / κ + 4 * r^2 * (H + 2) := by
    rw [hErrorDecomposition]
    rcases abs_le.mp hLogDifferenceError with ⟨hDifferenceLower, hDifferenceUpper⟩
    rcases abs_le.mp hLogSumError with ⟨hSumLower, hSumUpper⟩
    rcases abs_le.mp hShiftError with ⟨hShiftLower, hShiftUpper⟩
    rcases abs_le.mp hDirichletProductError with ⟨hDirichletLower, hDirichletUpper⟩
    rcases abs_le.mp hNeumannProductError with ⟨hNeumannLower, hNeumannUpper⟩
    apply abs_le.mpr
    constructor <;>
      linarith only [hDifferenceLower, hDifferenceUpper, hSumLower, hSumUpper,
        hShiftLower, hShiftUpper, hDirichletLower, hDirichletUpper,
        hNeumannLower, hNeumannUpper]
  -- Collect the linear and quadratic contributions into the stated coarse constants.
  have hLinearCoefficientBound : ((h + 1) + 2 + (h + 1) * (H + 2)) / κ ≤
      4 * (h + 1) * (H + 2) / κ := by
    apply (div_le_div_iff_of_pos_right hDegreePositive).2
    nlinarith only [hh, hCommonLogNonnegative, mul_nonneg hh hCommonLogNonnegative]
  have hQuadraticCoefficientBound : (12 + 4 * (H + 2)) * r^2 ≤ 20 * (H + 2) * r^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 16 * (H + 2) - 12 by linarith) (sq_nonneg r)]
  have hDirichletRatePositive : 0 < 2 * κ - 2 * a - 2 + h := by linarith
  have hNeumannRatePositive : 0 < 2 * κ + 2 * a + h := by positivity
  -- Return from normalized reciprocals to the original crossing-time difference.
  have hNormalizedTimeIdentity : 2 * κ * (dirichletCrossing h κ (κ - a - 1) -
      neumannCrossing h κ (κ + a)) = A * V - B * U := by
    rw [crossing_difference_formula]
    dsimp [A, B, zD, zN, V, U]
    field_simp
    ring
  rw [hNormalizedTimeIdentity]
  change _ ≤ 2 / a^2 + 4 * (h + 1) * (H + 2) / κ + 20 * (H + 2) * r^2
  calc
    _ ≤ _ := hCombinedError
    _ = 2 / a^2 + ((h + 1) + 2 + (h + 1) * (H + 2)) / κ +
        (12 + 4 * (H + 2)) * r^2 := by ring
    _ ≤ _ := add_le_add (add_le_add (le_refl _) hLinearCoefficientBound) hQuadraticCoefficientBound

/-- Multiply the preceding crossing estimate by `a > 0` to control
`2κaT` around `-1 + (a²/κ)(2 log (2κ/a) - 1)`.
This is the source's normalization for deciding the crossing-gap sign;
subsequent asymptotic lemmas show that the explicit error is negligible. -/
theorem crossing_time_scaled_error {h κ a : ℝ}
    (hh : 0 ≤ h) (ha : 2 ≤ a) (hrange : 4 * (a + h + 1) ≤ κ) :
    |2 * κ * a * (dirichletCrossing h κ (κ - a - 1) -
        neumannCrossing h κ (κ + a)) + 1 -
        (a^2 / κ) * (2 * Real.log (2 * κ / a) - 1)| ≤
      2 / a + 4 * a * (h + 1) * (Real.log (2 * κ / a) + 2) / κ +
        20 * a * (Real.log (2 * κ / a) + 2) * ((a + h + 1) / κ)^2 := by
  have hOffsetPositive : 0 < a := by linarith
  have hTimeError := crossing_time_error hh ha hrange
  -- Factor out `a`, move it outside the absolute value, and multiply the bound.
  calc
    _ = |a * (2 * κ * (dirichletCrossing h κ (κ - a - 1) -
        neumannCrossing h κ (κ + a)) + 1 / a -
        (a / κ) * (2 * Real.log (2 * κ / a) - 1))| := by
      congr 1
      field_simp
    _ = a * |2 * κ * (dirichletCrossing h κ (κ - a - 1) -
        neumannCrossing h κ (κ + a)) + 1 / a -
        (a / κ) * (2 * Real.log (2 * κ / a) - 1)| := by
      rw [abs_mul, abs_of_pos hOffsetPositive]
    _ ≤ a * (2 / a^2 + 4 * (h + 1) * (Real.log (2 * κ / a) + 2) / κ +
        20 * (Real.log (2 * κ / a) + 2) * ((a + h + 1) / κ)^2) :=
      mul_le_mul_of_nonneg_left hTimeError hOffsetPositive.le
    _ = _ := by field_simp

end Steklov
