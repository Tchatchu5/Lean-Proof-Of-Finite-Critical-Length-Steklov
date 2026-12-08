module

public import Steklov.CrossingRemainder

/-!
# Size bounds for crossing logarithms and reciprocal remainders

The crossing numerators `U` and `V` are both close to
`H = log (2κ/a)`. Under `h ≥ 0`, `a ≥ 2`, and `2(a + h + 1) ≤ κ`,
set `r = (a + h + 1)/κ ≤ 1/2`. The first lemma proves

* `|U - H| ≤ 4r`;
* `|V - H| ≤ 2/a + 2r`.

These follow from the exact logarithmic decompositions and
`|log (1 + z)| ≤ 2|z|`. They will control both `U + V - 2H` and the
logarithmic factors multiplying denominator errors.

The second lemma gives the matching reciprocal expansion:
`1/(1 + z) = 1 - z + error`, with absolute error at most `2z²`
when `|z| ≤ 1/2`. Together these estimates prepare the expansion of
the full crossing-time difference in `UniformCrossing.lean`.
-/

@[expose] public section

namespace Steklov

/-- Bound the deviations of both crossing logarithms from `log (2κ/a)`.
Each degree-dependent perturbation has absolute value at most
`r = (a + h + 1)/κ ≤ 1/2`. Apply the elementary logarithm bound and
the triangle inequality to the two exact decompositions. The extra
`2/a` for `V` comes from its offset correction `-log (1 + 1/a)`. -/
lemma crossing_log_size_bounds {h κ a : ℝ}
    (hh : 0 ≤ h) (ha : 2 ≤ a) (hrange : 2 * (a + h + 1) ≤ κ) :
    |crossingU h κ a - Real.log (2 * κ / a)| ≤ 4 * ((a + h + 1) / κ) ∧
    |crossingV h κ a - Real.log (2 * κ / a)| ≤
      2 / a + 2 * ((a + h + 1) / κ) := by
  have hOffsetPositive : 0 < a := by linarith
  have hDegreePositive : 0 < κ := by linarith
  have hOffsetBelowDegree : a + 1 < κ := by linarith
  let r := (a + h + 1) / κ
  have hRelativeSizeSmall : r ≤ 1 / 2 := by
    dsimp [r]
    apply (div_le_iff₀ hDegreePositive).2
    linarith
  -- Check that all four logarithm arguments lie in the controlled perturbation range.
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
  have hOffsetLogBound := abs_log_one_add_le hOffsetSmall
  have hShiftLogBound := abs_log_one_add_le (hShiftRelativeBound.trans hRelativeSizeSmall)
  have hNeumannLogBound := abs_log_one_add_le (hNeumannRelativeBound.trans hRelativeSizeSmall)
  have hDirichletLogBound := abs_log_one_add_le (hDirichletRelativeBound.trans hRelativeSizeSmall)
  rw [abs_of_pos (by positivity : 0 < 1 / a)] at hOffsetLogBound
  have hReciprocalCoefficient : 2 * (1 / a) = 2 / a := by ring
  rw [hReciprocalCoefficient] at hOffsetLogBound
  -- Cancel the common logarithm and add the absolute perturbation bounds.
  constructor
  · rw [crossingU_decomposition hh hDegreePositive hOffsetPositive]
    have hCancelCommonLog (H U V : ℝ) : H + U + V - H = U + V := by ring
    rw [hCancelCommonLog]
    exact (abs_add_le _ _).trans (by linarith)
  · rw [crossingV_decomposition hh hDegreePositive hOffsetPositive hOffsetBelowDegree]
    have hCancelCommonLog (H U V : ℝ) : H - U + V - H = -U + V := by ring
    rw [hCancelCommonLog]
    have hTriangleBound := abs_add_le (-Real.log (1 + 1 / a))
      (Real.log (1 + (h - a - 1) / (2 * κ)))
    rw [abs_neg] at hTriangleBound
    change _ ≤ 2 / a + 2 * r
    linarith

/-- For `|z| ≤ 1/2`, the first-order reciprocal error is at most `2z²`.
The exact error is `z²/(1 + z)`. Its denominator is at least `1/2`,
so the error is nonnegative and has the claimed quadratic bound. -/
lemma inv_one_add_error {z : ℝ} (hz : |z| ≤ 1 / 2) :
    |1 / (1 + z) - (1 - z)| ≤ 2 * z^2 := by
  have hPerturbationLower := (abs_le.mp hz).1
  have hDenominatorPositive : 0 < 1 + z := by linarith
  have hExactRemainder : 1 / (1 + z) - (1 - z) = z^2 / (1 + z) := by
    field_simp [hDenominatorPositive.ne']
    ring
  rw [hExactRemainder, abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ hDenominatorPositive).2
  have hDenominatorMargin : 0 ≤ z + 1 / 2 := by linarith only [hPerturbationLower]
  nlinarith [mul_nonneg (sq_nonneg z) hDenominatorMargin]

end Steklov
