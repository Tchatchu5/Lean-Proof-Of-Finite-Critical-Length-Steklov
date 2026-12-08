module

public import Steklov.TransitionRanges

/-!
# The explicit multiplicity and crossing remainders are negligible at order `1/d`

Fix `C > 0`, `u ≥ 0`, and write `κ`, `a`, and `H` for the rounded
degree, offset, and crossing logarithm. This file evaluates the finite
error bounds along these choices and proves that both are `o(1/d)`.

The multiplicity bound is
`E_F = 4d(a + 1)/κ + 80d²(a + 1)³/κ²`.
The crossing bound is
`E_T = 2/a + 4ad(H + 2)/κ + 20a(H + 2)((a + d)/κ)²`.

## Prove decay of the bounds, then of the actual errors

Factor the expressions through `v = sqrt κ`. The ratios `a/v`,
`(a + 1)/v`, and `(a + d)/v` tend to zero, as does every fixed
power of `d` divided by `v`. The logarithmic ratio `(H + 2)/d`
tends to `1/2`, and `d/a → 0`. Rewriting `dE_F` and `dE_T`
as products of these factors proves that each tends to zero.

Apply the finite estimates on the eventual range proved in
`TransitionRanges.lean`, multiply their absolute-error bounds by `d`,
and squeeze. The final two theorems establish the actual expansions

* `F/m_κ = -1 + (d - 1)a²/κ + o(1/d)`;
* `2κaT = -1 + (a²/κ)(2H - 1) + o(1/d)`.

The source's dimension shift is `h = n - 2 = d - 1`, so `h + 1 = d`
when the crossing bound is specialized. The separate later sign argument
combines these vanishing errors with the leading expressions.
-/

@[expose] public section

namespace Steklov

open Filter Topology

/-- The explicit multiplicity-defect error evaluated at the rounded
transition degree and offset, with `d = n - 1`. This is the right side
of `crossingMultiplicityDefect_uniform_error`. -/
noncomputable def transitionFError (C u : ℝ) (d : ℕ) : ℝ :=
  4 * d * ((transitionOffset C u d : ℝ) + 1) / transitionDegree C d +
    80 * (d : ℝ)^2 * ((transitionOffset C u d : ℝ) + 1)^3 / (transitionDegree C d : ℝ)^2

/-- The explicit scaled crossing-time error evaluated at the rounded
transition parameters. Substitute `h = d - 1` into the finite crossing
bound, so that each occurrence of `h + 1` becomes `d`. -/
noncomputable def transitionTError (C u : ℝ) (d : ℕ) : ℝ :=
  2 / (transitionOffset C u d : ℝ) +
    4 * (transitionOffset C u d : ℝ) * d * (transitionLog C u d + 2) / transitionDegree C d +
    20 * (transitionOffset C u d : ℝ) * (transitionLog C u d + 2) *
      (((transitionOffset C u d : ℝ) + d) / transitionDegree C d)^2

/-- The shifted offset ratio `(a + 1)/sqrt κ` tends to zero.
Add the offset-ratio limit and the reciprocal square-root decay. -/
lemma transitionOffset_plus_one_over_sqrt {C u : ℝ} (hC : 0 < C) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => ((transitionOffset C u d : ℝ) + 1) /
      Real.sqrt (transitionDegree C d : ℝ)) atTop (𝓝 0) := by
  have hLimit := (transitionOffset_over_sqrt_tendsto hC hu).add
    (transitionDegree_sqrt_polynomial_decay hC 0)
  simp only [pow_zero, add_zero] at hLimit
  apply hLimit.congr
  intro d
  ring

/-- The combined ratio `(a + d)/sqrt κ` tends to zero.
Add the offset-ratio limit and `d/sqrt κ → 0`. -/
lemma transitionOffset_plus_dimension_over_sqrt {C u : ℝ} (hC : 0 < C) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => ((transitionOffset C u d : ℝ) + d) /
      Real.sqrt (transitionDegree C d : ℝ)) atTop (𝓝 0) := by
  have hLimit := (transitionOffset_over_sqrt_tendsto hC hu).add
    (transitionDegree_sqrt_polynomial_decay hC 1)
  simp only [pow_one, add_zero] at hLimit
  apply hLimit.congr
  intro d
  ring

/-- The explicit multiplicity error is `o(1/d)`: `dE_F → 0`.
Factor its two terms using `sqrt κ`, the shifted offset ratio, and
polynomial-to-square-root decay; then verify the exact factorization
in the eventual positive-degree range. -/
theorem transitionFError_scaled_tendsto {C u : ℝ} (hC : 0 < C) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => (d : ℝ) * transitionFError C u d) atTop (𝓝 0) := by
  have hOffsetPlusOneLimit := transitionOffset_plus_one_over_sqrt hC hu
  -- Both terms become products of factors with known zero limits.
  have hLinearTerm :=
    ((transitionDegree_sqrt_polynomial_decay hC 2).mul hOffsetPlusOneLimit).const_mul 4
  have hCubicTerm :=
    ((transitionDegree_sqrt_polynomial_decay hC 3).mul (hOffsetPlusOneLimit.pow 3)).const_mul 80
  have hLimit := hLinearTerm.add hCubicTerm
  norm_num only [zero_mul, mul_zero, add_zero] at hLimit
  apply hLimit.congr'
  filter_upwards [transitionDegree_eventually_pos hC] with d hk
  have hDegreePositive : (0 : ℝ) < transitionDegree C d := by exact_mod_cast hk
  let v := Real.sqrt (transitionDegree C d : ℝ)
  have hRootDegreeSquared : v^2 = (transitionDegree C d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hRootDegreePositive : 0 < v := Real.sqrt_pos.mpr hDegreePositive
  dsimp [transitionFError]
  -- Substituting `v² = κ` identifies these products with the original error bound.
  change 4 * ((d : ℝ)^2 / v * (((transitionOffset C u d : ℝ) + 1) / v)) +
      80 * ((d : ℝ)^3 / v * ((((transitionOffset C u d : ℝ) + 1) / v)^3)) = _
  rw [← hRootDegreeSquared]
  field_simp

/-- The explicit crossing error is `o(1/d)`: `dE_T → 0`.
Use `d/a → 0` for its first term. Factor the remaining two terms into
polynomial-to-square-root decay, offset ratios, and the convergent
logarithmic ratio `(H + 2)/d`. -/
theorem transitionTError_scaled_tendsto {C u : ℝ} (hC : 0 < C) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => (d : ℝ) * transitionTError C u d) atTop (𝓝 0) := by
  have hOffsetRatioLimit := transitionOffset_over_sqrt_tendsto hC hu
  have hLogRatioLimit := transitionLog_shift_div_dimension hC hu
  have hOffsetPlusDimensionLimit := transitionOffset_plus_dimension_over_sqrt hC hu
  -- Keep the inverse-offset, linear-logarithm, and quadratic-logarithm terms separate.
  have hInverseOffsetTerm := (transitionOffset_inverse_decay hC hu).const_mul 2
  have hLinearLogTerm :=
    (((transitionDegree_sqrt_polynomial_decay hC 3).mul hOffsetRatioLimit).mul
      hLogRatioLimit).const_mul 4
  have hQuadraticLogTerm :=
    ((((transitionDegree_sqrt_polynomial_decay hC 2).mul hOffsetRatioLimit).mul
      hLogRatioLimit).mul (hOffsetPlusDimensionLimit.pow 2)).const_mul 20
  have hLimit := (hInverseOffsetTerm.add hLinearLogTerm).add hQuadraticLogTerm
  norm_num only [zero_mul, mul_zero, zero_add, add_zero] at hLimit
  apply hLimit.congr'
  filter_upwards [transitionDegree_eventually_pos hC, transitionOffset_eventually_pos hC hu,
    eventually_ge_atTop (1 : ℕ)] with d hk ha hd
  have hDegreePositive : (0 : ℝ) < transitionDegree C d := by exact_mod_cast hk
  have hOffsetPositive : (0 : ℝ) < transitionOffset C u d := by exact_mod_cast ha
  have hDimensionPositive : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let v := Real.sqrt (transitionDegree C d : ℝ)
  have hRootDegreeSquared : v^2 = (transitionDegree C d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hRootDegreePositive : 0 < v := Real.sqrt_pos.mpr hDegreePositive
  dsimp [transitionTError]
  change (2 * ((d : ℝ) / transitionOffset C u d) +
      4 * (((d : ℝ)^3 / v * ((transitionOffset C u d : ℝ) / v)) *
        ((transitionLog C u d + 2) / d))) +
      20 * ((((d : ℝ)^2 / v * ((transitionOffset C u d : ℝ) / v)) *
        ((transitionLog C u d + 2) / d)) *
        ((((transitionOffset C u d : ℝ) + d) / v)^2)) = _
  rw [← hRootDegreeSquared]
  field_simp

/-- The actual normalized multiplicity defect satisfies
`d(F/m_κ + 1 - (d - 1)a²/κ) → 0`.
On the proved eventual range, its absolute value is at most `dE_F`.
The preceding error-bound limit therefore proves the expansion by squeezing. -/
theorem transition_F_scaled_error {C u : ℝ} (hC : 0 < C) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => (d : ℝ) *
      (((crossingMultiplicityDefect d (transitionDegree C d) (transitionOffset C u d) : ℤ) : ℝ) /
        (multiplicity d (transitionDegree C d) : ℝ) + 1 -
        ((d : ℝ) - 1) * (transitionOffset C u d : ℝ)^2 / transitionDegree C d))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_
    (transitionFError_scaled_tendsto hC hu)
  filter_upwards [transition_ranges hC hu] with d hRangeConditions
  obtain ⟨hDimensionBound, hDegreeBound, hOffsetBound, hCombinedRange, hGrowthSmall⟩ :=
    hRangeConditions
  have hFiniteErrorBound :=
    crossingMultiplicityDefect_uniform_error (by omega : 2 ≤ d) hDegreeBound
      (by omega) (by omega) hGrowthSmall
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
  exact mul_le_mul_of_nonneg_left hFiniteErrorBound (Nat.cast_nonneg d)

/-- The actual crossing gap satisfies
`d(2κaT + 1 - (a²/κ)(2H - 1)) → 0`.
Specialize the finite crossing bound with shift `h = d - 1`, rewrite
the real crossing expression as the integer-index gap, and squeeze
the absolute error by the vanishing bound `dE_T`. -/
theorem transition_T_scaled_error {C u : ℝ} (hC : 0 < C) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => (d : ℝ) *
      (2 * (transitionDegree C d : ℝ) * transitionOffset C u d *
        crossingGap d (transitionDegree C d) (transitionOffset C u d) + 1 -
        ((transitionOffset C u d : ℝ)^2 / transitionDegree C d) *
          (2 * transitionLog C u d - 1))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_
    (transitionTError_scaled_tendsto hC hu)
  filter_upwards [transition_ranges hC hu] with d hRangeConditions
  obtain ⟨hDimensionBound, hDegreeBound, hOffsetBound, hCombinedRange, hGrowthSmall⟩ :=
    hRangeConditions
  have hDimensionReal : (3 : ℝ) ≤ d := by exact_mod_cast hDimensionBound
  have hOffsetReal : (2 : ℝ) ≤ transitionOffset C u d := by exact_mod_cast hOffsetBound
  have hIntervalRangeReal :
      (4 : ℝ) * ((transitionOffset C u d : ℝ) + d) ≤ transitionDegree C d := by
    exact_mod_cast hCombinedRange
  have hDimensionShiftNonnegative : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    linarith only [hDimensionReal]
  have hCrossingRange :
      4 * ((transitionOffset C u d : ℝ) + ((d : ℝ) - 1) + 1) ≤ transitionDegree C d := by
    linarith only [hIntervalRangeReal]
  have hFiniteErrorBound :=
    crossing_time_scaled_error hDimensionShiftNonnegative hOffsetReal hCrossingRange
  rw [← crossingGap_real_expression (by omega) (by omega)] at hFiniteErrorBound
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
  change |2 * (transitionDegree C d : ℝ) * transitionOffset C u d *
      crossingGap d (transitionDegree C d) (transitionOffset C u d) + 1 -
      ((transitionOffset C u d : ℝ)^2 / transitionDegree C d) *
        (2 * transitionLog C u d - 1)| ≤ _ at hFiniteErrorBound
  change _ ≤ (d : ℝ) * transitionTError C u d
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
  -- Unfold the recorded bound and normalize `(d - 1) + 1` to `d`.
  convert hFiniteErrorBound using 1
  dsimp [transitionTError, transitionLog]
  ring

end Steklov
