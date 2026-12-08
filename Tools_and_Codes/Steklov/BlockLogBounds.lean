module

public import Steklov.MultiplicityBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Explicit logarithmic error bounds for block indices

Here `d = n - 1 ≥ 2` is the boundary dimension, and `J` is the last
degree in a cumulative sum. The first index of the next degree block
is `2 * cumulative d J`.

Set `x = J + 1`. The cumulative product estimates place the count
between `(2/d!)x^d` and `(2/d!)(x + d)^d`, using a coarser upper
bound for a simpler logarithmic error. All quantities are positive,
so taking logarithms preserves the inequalities.

The leading expression for the logarithm of the block index is
`log 4 - log (d!) + d log (J + 1)`. The factor `4` combines the `2`
in the cumulative leading coefficient with the `2` for the block index.
The logarithmic error is nonnegative and at most
`d log ((x + d)/x) ≤ d²/x`, using `log z ≤ z - 1`.

This finite estimate is uniform in dimension and degree. In the later
degree-to-index argument, decay of `d²/(J + 1)` controls this error.
-/

@[expose] public section

namespace Steklov

/-- The logarithm of the first index of the degree-`J + 1` block differs
from `log 4 - log (d!) + d log (J + 1)` by an error in `[0, d²/(J + 1)]`.
Take logarithms of the positive cumulative bounds, expand the leading
product, and bound the remaining logarithmic ratio by `d/(J + 1)`. -/
theorem block_log_error_bounds {d : ℕ} (hd : 2 ≤ d) (J : ℕ) :
    0 ≤ Real.log (2 * (cumulative d J : ℝ)) -
      (Real.log 4 - Real.log (d.factorial : ℝ) + d * Real.log ((J : ℝ) + 1)) ∧
    Real.log (2 * (cumulative d J : ℝ)) -
      (Real.log 4 - Real.log (d.factorial : ℝ) + d * Real.log ((J : ℝ) + 1)) ≤
      (d : ℝ)^2 / ((J : ℝ) + 1) := by
  let x : ℝ := (J : ℝ) + 1
  have hShiftedDegreePositive : 0 < x := by
    dsimp [x]
    positivity
  have hFactorialPositive : (0 : ℝ) < d.factorial := by positivity
  have hDimensionNonnegative : (0 : ℝ) ≤ d := by positivity
  have hCumulativeLower := cumulative_lower hd J
  have hLeadingTermPositive : 0 < (2 / (d.factorial : ℝ)) * x^d :=
    mul_pos (div_pos (by norm_num) hFactorialPositive) (pow_pos hShiftedDegreePositive d)
  have hCumulativePositive : (0 : ℝ) < cumulative d J :=
    hLeadingTermPositive.trans_le hCumulativeLower
  have hCumulativeUpper := cumulative_upper hd J
  have hUpperArgumentBound : (J : ℝ) + (d : ℝ) / 2 ≤ x + d := by
    dsimp [x]
    linarith only [hDimensionNonnegative]
  have hCoarseCumulativeUpper : (cumulative d J : ℝ) ≤ (2 / (d.factorial : ℝ)) * (x + d)^d :=
    hCumulativeUpper.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hUpperArgumentBound d) (by positivity))
  -- Positivity allows the cumulative comparisons to pass through the logarithm.
  have hLogLower := Real.log_le_log hLeadingTermPositive hCumulativeLower
  have hLogUpper := Real.log_le_log hCumulativePositive hCoarseCumulativeUpper
  have hLogLeadingFormula (z : ℝ) (hz : 0 < z) :
      Real.log ((2 / (d.factorial : ℝ)) * z^d) =
        Real.log 2 - Real.log (d.factorial : ℝ) + d * Real.log z := by
    rw [Real.log_mul (ne_of_gt (div_pos (by norm_num) hFactorialPositive)) (pow_ne_zero _ hz.ne'),
      Real.log_div (by norm_num) hFactorialPositive.ne', Real.log_pow]
  rw [hLogLeadingFormula x hShiftedDegreePositive] at hLogLower
  rw [hLogLeadingFormula (x + d) (by positivity)] at hLogUpper
  have hLogFour : Real.log 4 = Real.log 2 + Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hLogBlockIndex : Real.log (2 * (cumulative d J : ℝ)) =
      Real.log 2 + Real.log (cumulative d J : ℝ) :=
    Real.log_mul (by norm_num) hCumulativePositive.ne'
  -- The upper and lower leading formulas differ only by a logarithmic ratio.
  have hLogRatioBound := Real.log_le_sub_one_of_pos
    (div_pos (show 0 < x + d by positivity) hShiftedDegreePositive)
  rw [Real.log_div (by positivity) hShiftedDegreePositive.ne'] at hLogRatioBound
  have hRatioDifference : (x + d) / x - 1 = (d : ℝ) / x := by
    field_simp
    ring
  rw [hRatioDifference] at hLogRatioBound
  have hScaledLogGap := mul_le_mul_of_nonneg_left hLogRatioBound hDimensionNonnegative
  have hDimensionSquareIdentity : (d : ℝ) * ((d : ℝ) / x) = (d : ℝ)^2 / x := by ring
  rw [hDimensionSquareIdentity] at hScaledLogGap
  rw [hLogBlockIndex, hLogFour]
  change 0 ≤ _ ∧ _ ≤ (d : ℝ)^2 / x
  constructor <;> linarith only [hLogLower, hLogUpper, hScaledLogGap]

end Steklov
