module

public import Steklov.TransitionRemainders

/-!
# The sign limits determining favourable crossings

Fix `C > 0`, `u ≥ 0`, and write `κ`, `a`, `H` for the rounded
transition degree, offset, and logarithm. The preceding files prove the
actual error terms are `o(1/d)`. This file adds those vanishing errors
to the leading expressions to obtain

* `d F/m_κ → u - 1`;
* `d(2κaT) → u + log (4C) - 1`.

For the offset ratio `R = d a²/κ`, the leading multiplicity term is
`d(R - 1) - R`. The leading crossing term is
`d(R - 1) + R(2H - d - 1)`. Thus the offset correction and the
centered logarithm give the two displayed limits directly.

If `u < 1` and `u + log (4C) - 1 > 0`, these limits are strictly
negative and positive. The actual expressions eventually have those
signs. Positivity of the dimension, degree, offset, and multiplicity
then removes the normalizing factors, giving `T > 0` and `F < 0`.
The final theorem records `F ≤ 0`, as required by the two-crossing criterion,
together with all its integer range conditions.
-/

@[expose] public section

namespace Steklov

open Filter Topology

/-- The actual normalized defect satisfies `d F/m_κ → u - 1`.
The leading expression equals `d(R - 1) - R`; combine the two ratio
limits and add the vanishing scaled multiplicity error. -/
theorem transition_F_sign_limit {C u : ℝ} (hC : 0 < C) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => (d : ℝ) *
      (((crossingMultiplicityDefect d (transitionDegree C d) (transitionOffset C u d) : ℤ) : ℝ) /
        (multiplicity d (transitionDegree C d) : ℝ))) atTop (𝓝 (u - 1)) := by
  have hLeadingLimit :=
    (transitionOffsetRatio_second_order hC hu).sub (transitionOffsetRatio_tendsto hC hu)
  have hLeadingExpressionLimit : Tendsto (fun d : ℕ => (d : ℝ) *
      (-1 + ((d : ℝ) - 1) * (transitionOffset C u d : ℝ)^2 / transitionDegree C d))
      atTop (𝓝 (u - 1)) := by
    apply hLeadingLimit.congr
    intro d
    dsimp [transitionOffsetRatio]
    ring
  have hActualLimit := (transition_F_scaled_error hC hu).add hLeadingExpressionLimit
  simp only [zero_add] at hActualLimit
  apply hActualLimit.congr
  intro d
  ring

/-- The actual crossing gap satisfies `d(2κaT) → u + log (4C) - 1`.
Write the leading expression as `d(R - 1) + R(2H - d - 1)`, use
the offset and centered-log limits, and add the vanishing scaled crossing error. -/
theorem transition_T_sign_limit {C u : ℝ} (hC : 0 < C) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => (d : ℝ) *
      (2 * (transitionDegree C d : ℝ) * transitionOffset C u d *
        crossingGap d (transitionDegree C d) (transitionOffset C u d)))
      atTop (𝓝 (u + Real.log (4 * C) - 1)) := by
  have hLeadingLimit := (transitionOffsetRatio_second_order hC hu).add
    ((transitionOffsetRatio_tendsto hC hu).mul ((transitionLog_centered_tendsto hC hu).sub_const 1))
  simp only [one_mul] at hLeadingLimit
  have hLeadingExpressionLimit : Tendsto (fun d : ℕ => (d : ℝ) *
      (-1 + ((transitionOffset C u d : ℝ)^2 / transitionDegree C d) *
        (2 * transitionLog C u d - 1)))
      atTop (𝓝 (u + Real.log (4 * C) - 1)) := by
    have hLimitValueIdentity : u + (Real.log (4 * C) - 1) = u + Real.log (4 * C) - 1 := by ring
    rw [hLimitValueIdentity] at hLeadingLimit
    apply hLeadingLimit.congr
    intro d
    dsimp [transitionOffsetRatio]
    ring
  have hActualLimit := (transition_T_scaled_error hC hu).add hLeadingExpressionLimit
  simp only [zero_add] at hActualLimit
  apply hActualLimit.congr
  intro d
  ring

/-- If `0 ≤ u < 1` and `u + log (4C) - 1 > 0`, the rounded choices
eventually satisfy all integer conditions of the two-crossing criterion,
with a positive gap and nonpositive defect. First obtain strict signs
from the limits, then remove positive normalizing factors and cast the
defect sign back to ℤ. -/
theorem transition_eventual_favourable_signs {C u : ℝ}
    (hC : 0 < C) (hu : 0 ≤ u) (hu1 : u < 1) (hgain : 0 < u + Real.log (4 * C) - 1) :
    ∀ᶠ d : ℕ in atTop,
      3 ≤ d ∧ 3 ≤ transitionDegree C d ∧ 1 ≤ transitionOffset C u d ∧
      transitionOffset C u d ≤ transitionDegree C d - 2 ∧
      0 < crossingGap d (transitionDegree C d) (transitionOffset C u d) ∧
      crossingMultiplicityDefect d (transitionDegree C d) (transitionOffset C u d) ≤ 0 := by
  have hDefectNegative := (transition_F_sign_limit hC hu).eventually
    (eventually_lt_nhds (show u - 1 < 0 by linarith))
  have hScaledGapPositive := (transition_T_sign_limit hC hu).eventually (eventually_gt_nhds hgain)
  filter_upwards [transition_ranges hC hu, hDefectNegative, hScaledGapPositive]
    with d hd hDefectNegative hScaledGapPositive
  obtain ⟨hd3, hkd, ha, hrange, hsmall⟩ := hd
  -- All normalizing factors are positive in the common eventual range.
  have hDimensionPositive : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hDegreePositive : (0 : ℝ) < transitionDegree C d := by
    exact_mod_cast (show 0 < transitionDegree C d by omega)
  have hOffsetPositive : (0 : ℝ) < transitionOffset C u d := by
    exact_mod_cast (show 0 < transitionOffset C u d by omega)
  have hMultiplicityPositive : (0 : ℝ) < multiplicity d (transitionDegree C d) := by
    exact_mod_cast multiplicity_pos (by omega : 1 ≤ d) (transitionDegree C d)
  have hDefectNegativeReal : ((crossingMultiplicityDefect d (transitionDegree C d)
      (transitionOffset C u d) : ℤ) : ℝ) < 0 := by
    have hNormalizedDefectNegative : ((crossingMultiplicityDefect d (transitionDegree C d)
        (transitionOffset C u d) : ℤ) : ℝ) /
        (multiplicity d (transitionDegree C d) : ℝ) < 0 := by
      by_contra hDefectNotNegative
      have hProductNonnegative := mul_nonneg hDimensionPositive.le (le_of_not_gt hDefectNotNegative)
      linarith only [hProductNonnegative, hDefectNegative]
    have hNumeratorNegative := (div_lt_iff₀ hMultiplicityPositive).mp hNormalizedDefectNegative
    simpa only [zero_mul] using hNumeratorNegative
  -- Reassociate the scaled gap so positivity isolates the unscaled gap.
  have hGapPositive : 0 < crossingGap d (transitionDegree C d) (transitionOffset C u d) := by
    have hScaledGapIdentity :
        (d : ℝ) * (2 * (transitionDegree C d : ℝ) * transitionOffset C u d *
        crossingGap d (transitionDegree C d) (transitionOffset C u d)) =
        ((d : ℝ) * (2 * (transitionDegree C d : ℝ) * transitionOffset C u d)) *
          crossingGap d (transitionDegree C d) (transitionOffset C u d) := by ring
    rw [hScaledGapIdentity] at hScaledGapPositive
    exact (mul_pos_iff_of_pos_left (by positivity)).mp hScaledGapPositive
  have hDefectNegativeInteger : crossingMultiplicityDefect d (transitionDegree C d)
      (transitionOffset C u d) < 0 := by
    exact_mod_cast hDefectNegativeReal
  exact ⟨hd3, by omega, by omega, by omega, hGapPositive, hDefectNegativeInteger.le⟩

end Steklov
