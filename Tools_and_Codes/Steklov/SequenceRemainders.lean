module

public import Steklov.SequenceLogBounds

/-!
# Remainder decay along arbitrary fast degree sequences

Let `K` satisfy `FastDegrees`, fix `u ≥ 0`, and write `a`, `H` for
the rounded offset and crossing logarithm at degree `K(d)`.
The explicit bounds are

* `E_F = 4d(a + 1)/K + 80d²(a + 1)³/K²`;
* `E_T = 2/a + 4ad(H + 2)/K + 20a(H + 2)((a + d)/K)²`.

This file proves `dE_F → 0` and `dE_T → 0`, then applies the finite
error estimates on the eventual range to prove decay of the actual errors.
Thus the source's two expansions hold along the chosen sequence with
errors `o(1/d)`.

Factor through `v = sqrt K`. The multiplicity terms use polynomial
decay and `(a + 1)/v → 0`. For the crossing terms, use `d/a → 0`
and the weighted logarithmic limits `d^m(H + 2)/v → 0`.
This accommodates degrees with no upper growth bound, where the
fixed-scale relation `H/d → 1/2` need not hold.
-/

@[expose] public section

namespace Steklov

open Filter Topology

/-- The finite multiplicity-defect error bound evaluated at `K(d)`
and its rounded offset. Its dimension-scaled value tends to zero. -/
noncomputable def sequenceFError (K : ℕ → ℕ) (u : ℝ) (d : ℕ) : ℝ :=
  4 * d * ((sequenceOffset K u d : ℝ) + 1) / K d +
    80 * (d : ℝ)^2 * ((sequenceOffset K u d : ℝ) + 1)^3 / (K d : ℝ)^2

/-- The finite scaled-crossing error bound evaluated at `K(d)`.
The dimension shift in the branch formulas is `d - 1`, so the
factor `h + 1` in the general bound becomes `d`. -/
noncomputable def sequenceTError (K : ℕ → ℕ) (u : ℝ) (d : ℕ) : ℝ :=
  2 / (sequenceOffset K u d : ℝ) +
    4 * (sequenceOffset K u d : ℝ) * d * (sequenceLog K u d + 2) / K d +
    20 * (sequenceOffset K u d : ℝ) * (sequenceLog K u d + 2) *
      (((sequenceOffset K u d : ℝ) + d) / K d)^2

/-- The shifted ratio `(a + 1)/sqrt K` tends to zero by adding
offset-ratio decay and reciprocal square-root decay. -/
lemma sequenceOffset_plus_one_over_sqrt {K : ℕ → ℕ} {u : ℝ}
    (hK : FastDegrees K) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => ((sequenceOffset K u d : ℝ) + 1) /
      Real.sqrt (K d : ℝ)) atTop (𝓝 0) := by
  have hLimit := (sequenceOffset_over_sqrt_tendsto hK hu).add
    (hK.sqrt_decay 0)
  simp only [pow_zero, add_zero] at hLimit
  apply hLimit.congr
  intro d
  ring

/-- The combined ratio `(a + d)/sqrt K` tends to zero by adding
the offset-ratio limit and `d/sqrt K → 0`. -/
lemma sequenceOffset_plus_dimension_over_sqrt {K : ℕ → ℕ} {u : ℝ}
    (hK : FastDegrees K) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => ((sequenceOffset K u d : ℝ) + d) /
      Real.sqrt (K d : ℝ)) atTop (𝓝 0) := by
  have hLimit := (sequenceOffset_over_sqrt_tendsto hK hu).add
    (hK.sqrt_decay 1)
  simp only [pow_one, add_zero] at hLimit
  apply hLimit.congr
  intro d
  ring

/-- The explicit multiplicity bound is `o(1/d)`: `dE_F → 0`.
Factor the two terms through `sqrt K` and use the fast-degree and
shifted-offset limits, then verify the exact algebra on the positive range. -/
theorem sequenceFError_scaled_tendsto {K : ℕ → ℕ} {u : ℝ}
    (hK : FastDegrees K) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => (d : ℝ) * sequenceFError K u d) atTop (𝓝 0) := by
  have hOffsetPlusOneLimit := sequenceOffset_plus_one_over_sqrt hK hu
  have hLinearTerm := ((hK.sqrt_decay 2).mul hOffsetPlusOneLimit).const_mul 4
  have hCubicTerm := ((hK.sqrt_decay 3).mul (hOffsetPlusOneLimit.pow 3)).const_mul 80
  have hLimit := hLinearTerm.add hCubicTerm
  norm_num only [zero_mul, mul_zero, add_zero] at hLimit
  apply hLimit.congr'
  filter_upwards [hK.pos] with d hk
  have hDegreePositive : (0 : ℝ) < K d := by exact_mod_cast hk
  let v := Real.sqrt (K d : ℝ)
  have hRootDegreeSquared : v^2 = (K d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hRootDegreePositive : 0 < v := Real.sqrt_pos.mpr hDegreePositive
  dsimp [sequenceFError]
  change 4 * ((d : ℝ)^2 / v * (((sequenceOffset K u d : ℝ) + 1) / v)) +
      80 * ((d : ℝ)^3 / v * ((((sequenceOffset K u d : ℝ) + 1) / v)^3)) = _
  rw [← hRootDegreeSquared]
  field_simp

/-- The explicit crossing bound is `o(1/d)`: `dE_T → 0`.
Its first term uses inverse-offset decay. The other two factor into
offset ratios and weighted logarithmic terms, which tend to zero
for any fast sequence without an upper bound on its degrees. -/
theorem sequenceTError_scaled_tendsto {K : ℕ → ℕ} {u : ℝ}
    (hK : FastDegrees K) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => (d : ℝ) * sequenceTError K u d) atTop (𝓝 0) := by
  have hOffsetRatioLimit := sequenceOffset_over_sqrt_tendsto hK hu
  have hOffsetPlusDimensionLimit := sequenceOffset_plus_dimension_over_sqrt hK hu
  -- Control the inverse-offset, linear-logarithm, and quadratic-logarithm terms separately.
  have hInverseOffsetTerm := (sequenceOffset_inverse_decay hK hu).const_mul 2
  have hLinearLogTerm := (hOffsetRatioLimit.mul (sequenceLog_weighted_decay hK hu 2)).const_mul 4
  have hQuadraticLogTerm :=
    ((hOffsetRatioLimit.mul (hOffsetPlusDimensionLimit.pow 2)).mul
      (sequenceLog_weighted_decay hK hu 1)).const_mul 20
  have hLimit := (hInverseOffsetTerm.add hLinearLogTerm).add hQuadraticLogTerm
  norm_num only [zero_mul, mul_zero, zero_add, add_zero] at hLimit
  apply hLimit.congr'
  filter_upwards [hK.pos, sequenceOffset_eventually_pos hK hu] with d hk ha
  have hDegreePositive : (0 : ℝ) < K d := by exact_mod_cast hk
  have hOffsetPositive : (0 : ℝ) < sequenceOffset K u d := by exact_mod_cast ha
  let v := Real.sqrt (K d : ℝ)
  have hRootDegreeSquared : v^2 = (K d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hRootDegreePositive : 0 < v := Real.sqrt_pos.mpr hDegreePositive
  dsimp [sequenceTError]
  simp only [pow_one]
  change (2 * ((d : ℝ) / sequenceOffset K u d) +
      4 * (((sequenceOffset K u d : ℝ) / v) *
        ((d : ℝ)^2 * (sequenceLog K u d + 2) / v))) +
      20 * ((((sequenceOffset K u d : ℝ) / v) *
        ((((sequenceOffset K u d : ℝ) + d) / v)^2)) *
        ((d : ℝ) * (sequenceLog K u d + 2) / v)) = _
  rw [← hRootDegreeSquared]
  field_simp

/-- The actual defect satisfies
`d(F/m_K + 1 - (d - 1)a²/K) → 0` along the fast sequence.
Apply the finite multiplicity bound on `sequence_ranges`, multiply
by the nonnegative dimension, and squeeze the absolute error by `dE_F`. -/
theorem sequence_F_scaled_error {K : ℕ → ℕ} {u : ℝ}
    (hK : FastDegrees K) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => (d : ℝ) *
      (((crossingMultiplicityDefect d (K d) (sequenceOffset K u d) : ℤ) : ℝ) /
        (multiplicity d (K d) : ℝ) + 1 -
        ((d : ℝ) - 1) * (sequenceOffset K u d : ℝ)^2 / K d))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_
    (sequenceFError_scaled_tendsto hK hu)
  filter_upwards [sequence_ranges hK hu] with d hRangeConditions
  obtain ⟨hDimensionBound, hDegreeBound, hOffsetBound, hCombinedRange, hGrowthSmall⟩ :=
    hRangeConditions
  have hFiniteErrorBound :=
    crossingMultiplicityDefect_uniform_error (by omega : 2 ≤ d) hDegreeBound
      (by omega) (by omega) hGrowthSmall
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
  exact mul_le_mul_of_nonneg_left hFiniteErrorBound (Nat.cast_nonneg d)

/-- The actual gap satisfies
`d(2KaT + 1 - (a²/K)(2H - 1)) → 0` along the fast sequence.
Use the general finite crossing estimate with shift `d - 1`, rewrite
the gap in integer-index notation, and squeeze its absolute error by `dE_T`. -/
theorem sequence_T_scaled_error {K : ℕ → ℕ} {u : ℝ}
    (hK : FastDegrees K) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => (d : ℝ) *
      (2 * (K d : ℝ) * sequenceOffset K u d *
        crossingGap d (K d) (sequenceOffset K u d) + 1 -
        ((sequenceOffset K u d : ℝ)^2 / K d) *
          (2 * sequenceLog K u d - 1))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_
    (sequenceTError_scaled_tendsto hK hu)
  filter_upwards [sequence_ranges hK hu] with d hRangeConditions
  obtain ⟨hDimensionBound, hDegreeBound, hOffsetBound, hCombinedRange, hGrowthSmall⟩ :=
    hRangeConditions
  have hDimensionReal : (3 : ℝ) ≤ d := by exact_mod_cast hDimensionBound
  have hOffsetReal : (2 : ℝ) ≤ sequenceOffset K u d := by exact_mod_cast hOffsetBound
  have hIntervalRangeReal : (4 : ℝ) * ((sequenceOffset K u d : ℝ) + d) ≤ K d := by
    exact_mod_cast hCombinedRange
  have hDimensionShiftNonnegative : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    linarith only [hDimensionReal]
  have hCrossingRange : 4 * ((sequenceOffset K u d : ℝ) + ((d : ℝ) - 1) + 1) ≤ K d := by
    linarith only [hIntervalRangeReal]
  have hFiniteErrorBound :=
    crossing_time_scaled_error hDimensionShiftNonnegative hOffsetReal hCrossingRange
  rw [← crossingGap_real_expression (by omega) (by omega)] at hFiniteErrorBound
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
  change |2 * (K d : ℝ) * sequenceOffset K u d *
      crossingGap d (K d) (sequenceOffset K u d) + 1 -
      ((sequenceOffset K u d : ℝ)^2 / K d) *
        (2 * sequenceLog K u d - 1)| ≤ _ at hFiniteErrorBound
  change _ ≤ (d : ℝ) * sequenceTError K u d
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
  -- The recorded error bound is the finite one after `(d - 1) + 1` simplifies to `d`.
  convert hFiniteErrorBound using 1
  dsimp [sequenceTError, sequenceLog]
  ring

end Steklov
