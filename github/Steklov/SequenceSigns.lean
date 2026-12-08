module

public import Steklov.SequenceRemainders

/-!
# Favourable crossing signs along arbitrary fast degree sequences

Let `K` be fast, fix `u ≥ 0`, and write `a`, `H`, `R = d a²/K`
for its rounded offset, crossing logarithm, and normalized ratio.
The actual multiplicity defect satisfies `d F/m_K → u - 1`, as in
the fixed-scale argument, because its leading term is `d(R - 1) - R`.

For the gap, assume the degree scale `S = Kd/exp d` is eventually
at least a fixed `C > 0`. The centered logarithm then has the lower
bound `2H - d ≥ log (4C) - log R`.

Write `E` for the vanishing scaled crossing error. The exact identity
`d(2KaT) = E + d(R - 1) + R(2H - d - 1)` bounds the scaled gap
below by an expression tending to `u + log (4C) - 1`.
If that limit is positive, the gap is eventually positive, after removing
the positive normalizing factors. This argument uses a lower scale bound
without requiring a scale limit or an upper bound on degrees.

Finally, `u < 1` gives a negative defect limit. Combine both signs
and the eventual integer ranges to supply the exact two-crossing conditions.
-/

@[expose] public section

namespace Steklov

open Filter Topology

/-- Along a fast sequence, the actual defect satisfies `d F/m_K → u - 1`.
Combine `d(R - 1) → u` and `R → 1` for its leading term, then add
the vanishing actual multiplicity error. -/
theorem sequence_F_sign_limit {K : ℕ → ℕ} {u : ℝ} (hK : FastDegrees K) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => (d : ℝ) *
      (((crossingMultiplicityDefect d (K d) (sequenceOffset K u d) : ℤ) : ℝ) /
        (multiplicity d (K d) : ℝ))) atTop (𝓝 (u - 1)) := by
  have hLeadingLimit :=
    (sequenceOffsetRatio_second_order hK hu).sub (sequenceOffsetRatio_tendsto hK hu)
  have hLeadingExpressionLimit : Tendsto (fun d : ℕ => (d : ℝ) *
      (-1 + ((d : ℝ) - 1) * (sequenceOffset K u d : ℝ)^2 / K d))
      atTop (𝓝 (u - 1)) := by
    apply hLeadingLimit.congr
    intro d
    dsimp [sequenceOffsetRatio]
    ring
  have hActualLimit := (sequence_F_scaled_error hK hu).add hLeadingExpressionLimit
  simp only [zero_add] at hActualLimit
  apply hActualLimit.congr
  intro d
  ring

/-- If the normalized degree scale stays above `C > 0` and
`u + log (4C) - 1 > 0`, the actual crossing gap is eventually positive.
Use the centered-log lower bound in the exact gap decomposition, obtain
a positive limiting lower expression, and divide out the positive factors. -/
theorem sequence_T_eventually_positive {K : ℕ → ℕ} {u C : ℝ}
    (hK : FastDegrees K) (hu : 0 ≤ u) (hC : 0 < C)
    (hgain : 0 < u + Real.log (4 * C) - 1)
    (hscale : ∀ᶠ d : ℕ in atTop, C ≤ degreeSequenceScale K d) :
    ∀ᶠ d : ℕ in atTop, 0 < crossingGap d (K d) (sequenceOffset K u d) := by
  let E : ℕ → ℝ := fun d => (d : ℝ) *
    (2 * (K d : ℝ) * sequenceOffset K u d * crossingGap d (K d) (sequenceOffset K u d) + 1 -
      ((sequenceOffset K u d : ℝ)^2 / K d) * (2 * sequenceLog K u d - 1))
  have hErrorLimit : Tendsto E atTop (𝓝 0) := sequence_T_scaled_error hK hu
  have hRatioLimit := sequenceOffsetRatio_tendsto hK hu
  have hSecondOrderRatioLimit := sequenceOffsetRatio_second_order hK hu
  have hLogRatioLimit :=
    (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hRatioLimit
  -- Replace the centered logarithm by its lower bound before taking a limit.
  have hLogMarginLimit :=
    ((tendsto_const_nhds (x := Real.log (4 * C))).sub hLogRatioLimit).sub_const 1
  have hLowerExpressionLimit := (hErrorLimit.add hSecondOrderRatioLimit).add
    (hRatioLimit.mul hLogMarginLimit)
  simp only [Real.log_one, sub_zero, zero_add, one_mul] at hLowerExpressionLimit
  rw [show u + (Real.log (4 * C) - 1) = u + Real.log (4 * C) - 1 by ring] at hLowerExpressionLimit
  have hLowerExpressionPositive := hLowerExpressionLimit.eventually (eventually_gt_nhds hgain)
  filter_upwards [hLowerExpressionPositive, sequenceLog_centered_lower hK hu hC hscale, hK.pos,
    sequenceOffset_eventually_pos hK hu, eventually_ge_atTop (1 : ℕ)]
      with d hLowerExpressionPositive hl hk ha hd
  simp only [Function.comp_apply] at hLowerExpressionPositive
  have hDimensionPositive : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hDegreePositive : (0 : ℝ) < K d := by exact_mod_cast hk
  have hOffsetPositive : (0 : ℝ) < sequenceOffset K u d := by exact_mod_cast ha
  have hRatioNonnegative : 0 ≤ sequenceOffsetRatio K u d := by
    dsimp [sequenceOffsetRatio]
    positivity
  have hCenteredLogLower : Real.log (4 * C) - Real.log (sequenceOffsetRatio K u d) - 1 ≤
      2 * sequenceLog K u d - d - 1 := by linarith only [hl]
  have hWeightedLogLower := mul_le_mul_of_nonneg_left hCenteredLogLower hRatioNonnegative
  have hGapDecomposition : (d : ℝ) *
      (2 * (K d : ℝ) * sequenceOffset K u d * crossingGap d (K d) (sequenceOffset K u d)) =
      (E d + (d : ℝ) * (sequenceOffsetRatio K u d - 1)) +
        sequenceOffsetRatio K u d * (2 * sequenceLog K u d - d - 1) := by
    dsimp [E, sequenceOffsetRatio]
    ring
  have hScaledGapPositive : 0 < (d : ℝ) *
      (2 * (K d : ℝ) * sequenceOffset K u d * crossingGap d (K d) (sequenceOffset K u d)) := by
    rw [hGapDecomposition]
    linarith only [hLowerExpressionPositive, hWeightedLogLower]
  have hScaledGapIdentity : (d : ℝ) *
      (2 * (K d : ℝ) * sequenceOffset K u d * crossingGap d (K d) (sequenceOffset K u d)) =
      ((d : ℝ) * (2 * (K d : ℝ) * sequenceOffset K u d)) *
        crossingGap d (K d) (sequenceOffset K u d) := by ring
  rw [hScaledGapIdentity] at hScaledGapPositive
  exact (mul_pos_iff_of_pos_left (by positivity)).mp hScaledGapPositive

/-- Along a fast sequence whose scale is eventually at least `C`, the
conditions `0 ≤ u < 1` and `u + log (4C) - 1 > 0` give favourable
crossing pairs eventually. Combine the gap sign with the strictly
negative normalized defect limit, then recover the integer defect sign. -/
theorem sequence_eventual_favourable_signs {K : ℕ → ℕ} {u C : ℝ}
    (hK : FastDegrees K) (hu : 0 ≤ u) (hu1 : u < 1) (hC : 0 < C)
    (hgain : 0 < u + Real.log (4 * C) - 1)
    (hscale : ∀ᶠ d : ℕ in atTop, C ≤ degreeSequenceScale K d) :
    ∀ᶠ d : ℕ in atTop,
      3 ≤ d ∧ 3 ≤ K d ∧ 1 ≤ sequenceOffset K u d ∧ sequenceOffset K u d ≤ K d - 2 ∧
      0 < crossingGap d (K d) (sequenceOffset K u d) ∧
      crossingMultiplicityDefect d (K d) (sequenceOffset K u d) ≤ 0 := by
  have hDefectNegative := (sequence_F_sign_limit hK hu).eventually
    (eventually_lt_nhds (show u - 1 < 0 by linarith))
  filter_upwards [sequence_ranges hK hu, hDefectNegative,
    sequence_T_eventually_positive hK hu hC hgain hscale] with d hd hDefectNegative hGapPositive
  obtain ⟨hd3, hkd, ha, hrange, _⟩ := hd
  have hDimensionPositive : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hMultiplicityPositive : (0 : ℝ) < multiplicity d (K d) := by
    exact_mod_cast multiplicity_pos (by omega : 1 ≤ d) (K d)
  -- Positive dimension and multiplicity let the normalized sign imply the integer sign.
  have hDefectNegativeReal :
      ((crossingMultiplicityDefect d (K d) (sequenceOffset K u d) : ℤ) : ℝ) < 0 := by
    have hNormalizedDefectNegative :
        ((crossingMultiplicityDefect d (K d) (sequenceOffset K u d) : ℤ) : ℝ) /
        (multiplicity d (K d) : ℝ) < 0 := by
      by_contra hDefectNotNegative
      have hProductNonnegative := mul_nonneg hDimensionPositive.le (le_of_not_gt hDefectNotNegative)
      linarith only [hProductNonnegative, hDefectNegative]
    have hNumeratorNegative := (div_lt_iff₀ hMultiplicityPositive).mp hNormalizedDefectNegative
    simpa only [zero_mul] using hNumeratorNegative
  have hDefectNegativeInteger : crossingMultiplicityDefect d (K d) (sequenceOffset K u d) < 0 := by
    exact_mod_cast hDefectNegativeReal
  exact ⟨hd3, by omega, by omega, by omega, hGapPositive, hDefectNegativeInteger.le⟩

end Steklov
