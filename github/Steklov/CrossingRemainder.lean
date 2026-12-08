module

public import Steklov.CrossingEstimates

/-!
# An explicit remainder for the difference of crossing logarithms

In the source's crossing expansion, set `h = n - 2` and
`H = log (2κ/a)`. The exact decompositions from `CrossingEstimates.lean`
allow the common term `H` to cancel in `V - U`.

The first theorem isolates the leading terms `-1/a - a/κ`. Its error is
the sum of four quadratic logarithmic remainders and a smaller linear
correction. Keeping `-a/κ` is essential: it contributes to the sharp
transition constant when the crossing-time difference is normalized.

The second theorem packages the individual smallness assumptions into
`h ≥ 0`, `a ≥ 2`, and `2(a + h + 1) ≤ κ`. The common relative size
`r = (a + h + 1)/κ ≤ 1/2` controls all three degree-dependent perturbations.
This gives a finite bound, with explicit constants, for the source's
expansion of `V - U`. Later files also expand the crossing denominators.
-/

@[expose] public section

namespace Steklov

/-- Approximate `V - U` by `-1/a - a/κ`, retaining four separate quadratic
logarithmic errors. The remaining linear correction is exactly
`-(1/(2κ) + h/(κ + a))`; its absolute value is at most `(h + 1)/κ`.
The four `hz` hypotheses put each perturbation in the range `|z| ≤ 1/2`. -/
theorem crossing_log_difference_error {h κ a : ℝ}
    (hh : 0 ≤ h) (hk : 0 < κ) (ha : 0 < a) (hak : a + 1 < κ)
    (hz0 : |1 / a| ≤ 1 / 2) (hz1 : |h / (κ + a)| ≤ 1 / 2)
    (hz2 : |(a + h) / (2 * κ)| ≤ 1 / 2)
    (hz3 : |(h - a - 1) / (2 * κ)| ≤ 1 / 2) :
    |crossingV h κ a - crossingU h κ a + 1 / a + a / κ| ≤
      2 * (1 / a)^2 + 2 * (h / (κ + a))^2 +
      2 * ((a + h) / (2 * κ))^2 + 2 * ((h - a - 1) / (2 * κ))^2 +
      (h + 1) / κ := by
  have hOffsetError := log_one_add_error hz0
  have hShiftError := log_one_add_error hz1
  have hNeumannError := log_one_add_error hz2
  have hDirichletError := log_one_add_error hz3
  -- Cancel the common logarithm, then separate each logarithm from its linear term.
  have hErrorDecomposition : crossingV h κ a - crossingU h κ a + 1 / a + a / κ =
      -(Real.log (1 + 1 / a) - 1 / a) +
      (Real.log (1 + (h - a - 1) / (2 * κ)) - (h - a - 1) / (2 * κ)) -
      (Real.log (1 + h / (κ + a)) - h / (κ + a)) -
      (Real.log (1 + (a + h) / (2 * κ)) - (a + h) / (2 * κ)) -
      (1 / (2 * κ) + h / (κ + a)) := by
    rw [crossingU_decomposition hh hk ha, crossingV_decomposition hh hk ha hak]
    field_simp
    ring
  have hLinearCorrectionNonnegative : 0 ≤ 1 / (2 * κ) + h / (κ + a) := by positivity
  have hShiftCorrectionBound : h / (κ + a) ≤ h / κ := by
    apply (div_le_div_iff₀ (by positivity : 0 < κ + a) hk).2
    nlinarith [mul_nonneg hh ha.le]
  have hReciprocalCorrectionBound : 1 / (2 * κ) ≤ 1 / κ := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * κ) hk).2
    linarith
  have hLinearCorrectionBound : 1 / (2 * κ) + h / (κ + a) ≤ (h + 1) / κ := by
    calc
      _ ≤ 1 / κ + h / κ := add_le_add hReciprocalCorrectionBound hShiftCorrectionBound
      _ = _ := by ring
  -- Turn the four absolute-error bounds into two-sided bounds and add them.
  rw [hErrorDecomposition]
  rcases abs_le.mp hOffsetError with ⟨hOffsetLower, hOffsetUpper⟩
  rcases abs_le.mp hShiftError with ⟨hShiftLower, hShiftUpper⟩
  rcases abs_le.mp hNeumannError with ⟨hNeumannLower, hNeumannUpper⟩
  rcases abs_le.mp hDirichletError with ⟨hDirichletLower, hDirichletUpper⟩
  apply abs_le.mpr
  constructor <;> linarith

/-- A uniform version of the logarithmic difference estimate on
`h ≥ 0`, `a ≥ 2`, `2(a + h + 1) ≤ κ`. Bound the three degree-dependent
perturbations by the same `r ≤ 1/2`, so their quadratic errors total at
most `6r²`; the offset perturbation contributes `2/a²`. -/
theorem crossing_log_difference_error_uniform {h κ a : ℝ}
    (hh : 0 ≤ h) (ha : 2 ≤ a) (hrange : 2 * (a + h + 1) ≤ κ) :
    |crossingV h κ a - crossingU h κ a + 1 / a + a / κ| ≤
      2 / a^2 + (h + 1) / κ + 6 * ((a + h + 1) / κ)^2 := by
  have hOffsetPositive : 0 < a := by linarith
  have hDegreePositive : 0 < κ := by linarith
  have hOffsetBelowDegree : a + 1 < κ := by linarith
  let r := (a + h + 1) / κ
  have hRelativeSizeNonnegative : 0 ≤ r := by
    dsimp [r]
    positivity
  have hRelativeSizeSmall : r ≤ 1 / 2 := by
    dsimp [r]
    apply (div_le_iff₀ hDegreePositive).2
    linarith
  -- The offset controls `1/a`; the common relative size controls the other arguments.
  have hOffsetSmall : |1 / a| ≤ 1 / 2 := by
    rw [abs_of_pos (by positivity : 0 < 1 / a)]
    apply (div_le_iff₀ hOffsetPositive).2
    linarith
  have hShiftRelativeBound : |h / (κ + a)| ≤ r := by
    rw [abs_of_nonneg (by positivity)]
    apply (div_le_div_iff₀ (by positivity : 0 < κ + a) hDegreePositive).2
    nlinarith [mul_nonneg (show 0 ≤ a + 1 by linarith) hDegreePositive.le,
      mul_nonneg (show 0 ≤ a + h + 1 by linarith) hOffsetPositive.le]
  have hNeumannRelativeBound : |(a + h) / (2 * κ)| ≤ r := by
    rw [abs_of_nonneg (by positivity)]
    dsimp [r]
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * κ) hDegreePositive).2
    nlinarith [mul_nonneg (show 0 ≤ a + h + 2 by linarith) hDegreePositive.le]
  have hDirichletRelativeBound : |(h - a - 1) / (2 * κ)| ≤ r := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * κ)]
    dsimp [r]
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * κ) hDegreePositive).2
    have hNumeratorBound : |h - a - 1| ≤ a + h + 1 := by
      apply abs_le.mpr
      constructor <;> linarith
    nlinarith [mul_nonneg (show 0 ≤ a + h + 1 by linarith) hDegreePositive.le]
  have hDetailedError := crossing_log_difference_error hh hDegreePositive hOffsetPositive
    hOffsetBelowDegree hOffsetSmall (hShiftRelativeBound.trans hRelativeSizeSmall)
    (hNeumannRelativeBound.trans hRelativeSizeSmall)
    (hDirichletRelativeBound.trans hRelativeSizeSmall)
  -- Squaring these absolute bounds gives three copies of `r²`.
  have hShiftSquareBound : (h / (κ + a))^2 ≤ r^2 := by
    nlinarith [sq_abs (h / (κ + a)), abs_nonneg (h / (κ + a))]
  have hNeumannSquareBound : ((a + h) / (2 * κ))^2 ≤ r^2 := by
    nlinarith [sq_abs ((a + h) / (2 * κ)), abs_nonneg ((a + h) / (2 * κ))]
  have hDirichletSquareBound : ((h - a - 1) / (2 * κ))^2 ≤ r^2 := by
    nlinarith [sq_abs ((h - a - 1) / (2 * κ)), abs_nonneg ((h - a - 1) / (2 * κ))]
  have hReciprocalSquare : (1 / a)^2 = 1 / a^2 := by ring
  rw [hReciprocalSquare] at hDetailedError
  change _ ≤ 2 / a^2 + (h + 1) / κ + 6 * r^2
  have hReciprocalCoefficient : 2 * (1 / a^2) = 2 / a^2 := by ring
  rw [hReciprocalCoefficient] at hDetailedError
  linarith

end Steklov
