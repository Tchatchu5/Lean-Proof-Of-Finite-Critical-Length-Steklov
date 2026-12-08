module

public import Steklov.LateObstructionLimits
public import Steklov.RootExpansionRange

/-!
# A uniform late-time obstruction below the quarter threshold

Let `κ_d = floor(C exp(d)/d)`, with `C > 0`, and fix a real margin `η`.
The late endpoint `r_d = d/4 - η` eventually exceeds one and lies
above `(log d)/2 - 1`, where the uniform root expansions apply.

If `4C exp(4η) < 1`, the preceding limit makes the scaled deficit
envelope less than one eventually. For every positive time with
`κ_d t ≥ r_d`, centered time `K_d t` is still larger, so the finite
late-time criterion applies uniformly and puts the first block value
strictly below `κ_d + d - 1`.

Finally suppose `0 < C < 1/4`. Choose
`η = -log(4C)/8 > 0`. Then `log(4C) + 4η < 0`, which proves
`4C exp(4η) < 1`. This supplies the positive margin required by the
third time regime in the source's obstructed argument. The proof uses
the centered comparison and the explicit deficit envelope throughout.
-/

@[expose] public section

namespace Steklov

open Filter Topology

/-- For each fixed real `η`, the late endpoint eventually exceeds one
and the logarithmic root-estimate endpoint. Use `(log d)/d → 0`
and a linear lower bound on the dimension. -/
lemma lateTransitionStart_eventual_range (η : ℝ) :
    ∀ᶠ d : ℕ in atTop, 1 < lateTransitionStart η d ∧
      Real.log d / 2 - 1 ≤ lateTransitionStart η d := by
  have hDimensionTendsToInfinity : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hLogRatioTendsToZero : Tendsto (fun d : ℕ => Real.log d / (d : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hDimensionTendsToInfinity
  filter_upwards [hLogRatioTendsToZero.eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hDimensionTendsToInfinity.eventually_ge_atTop (8 * (η + 1)), eventually_ge_atTop (1 : ℕ)]
      with d hLogRatioSmall hDimensionLowerBound hDimensionAtLeastOne
  have hDimensionPositive : (0 : ℝ) < d := by exact_mod_cast hDimensionAtLeastOne
  have hLogBound := (div_lt_iff₀ hDimensionPositive).mp hLogRatioSmall
  dsimp [lateTransitionStart]
  constructor <;> linarith only [hLogBound, hDimensionLowerBound, hDimensionPositive]

/-- If `C > 0` and `4C exp(4η) < 1`, eventually the first block value
is strictly below its limiting level at every positive time with
`κ_d t ≥ d/4 - η`. The limit supplies the finite deficit bound;
uniform root estimates apply at every larger centered time. -/
theorem mixed_transition_late_obstruction_with_margin {C η : ℝ}
    (hC : 0 < C) (hmargin : 4 * C * Real.exp (4 * η) < 1) :
    ∀ᶠ d : ℕ in atTop, ∀ t : ℝ, 0 < t →
      lateTransitionStart η d ≤ (transitionDegree C d : ℝ) * t →
      mixedEigenvalue d (2 * cumulative d (transitionDegree C d - 1)) t <
        (transitionDegree C d : ℝ) + d - 1 := by
  have hDeficitEventuallyBelowOne :=
    (lateRootDeficitBound_tendsto hC η).eventually (eventually_lt_nhds hmargin)
  have hDegreeRatioEventuallySmall := (transitionDegree_polynomial_decay hC 1).eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hDeficitEventuallyBelowOne, hDegreeRatioEventuallySmall,
    transitionDegree_eventually_pos hC,
    lateTransitionStart_eventual_range η, root_expansion_eventual_range 1,
    eventually_ge_atTop (2 : ℕ)]
      with d hDeficitBelowOne hDegreeRatioSmall hDegreePositiveNat hStartRange hRootRange hd
  intro t ht hTimeLower
  have hDimensionReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hShiftPositive : (0 : ℝ) < (d : ℝ) - 1 := by linarith only [hDimensionReal]
  have hDegreePositive : (0 : ℝ) < transitionDegree C d := by exact_mod_cast hDegreePositiveNat
  have hDegreeAboveDimension : d < transitionDegree C d := by
    have hRealDegreeComparison := (div_lt_one hDegreePositive).mp hDegreeRatioSmall
    simp only [pow_one] at hRealDegreeComparison
    exact_mod_cast hRealDegreeComparison
  have hDegreeAtLeastTwo : 2 ≤ transitionDegree C d := by omega
  -- Moving to centered time only increases the parameter, preserving the late lower bound.
  have hCenteredTimeAboveTime : (transitionDegree C d : ℝ) * t ≤
      ((transitionDegree C d : ℝ) + ((d : ℝ) - 1) / 2) * t := by
    have hCenteredTimeCorrectionNonnegative := mul_nonneg (half_pos hShiftPositive).le ht.le
    nlinarith only [hCenteredTimeCorrectionNonnegative]
  have hCenteredTimeAboveStart := hTimeLower.trans hCenteredTimeAboveTime
  obtain ⟨_, hExponentialSmall, hScaledExponentialSmall⟩ := hRootRange
    (((transitionDegree C d : ℝ) + ((d : ℝ) - 1) / 2) * t)
    (hStartRange.2.trans hCenteredTimeAboveStart)
  apply late_time_obstruction_of_bound hd hDegreeAtLeastTwo ht
    (hStartRange.1.trans_le hTimeLower) hStartRange.1.le hCenteredTimeAboveStart
    hExponentialSmall hScaledExponentialSmall
  exact hDeficitBelowOne.le

/-- For each fixed `0 < C < 1/4`, choose a positive margin `η` such that
eventually every positive time with `κ_d t ≥ d/4 - η` is obstructed.
The choice `η = -log(4C)/8` makes the limiting deficit strictly less
than one, so the preceding uniform theorem applies. -/
theorem mixed_transition_late_obstruction {C : ℝ} (hC : 0 < C) (hCq : C < 1 / 4) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ d : ℕ in atTop, ∀ t : ℝ, 0 < t →
      lateTransitionStart η d ≤ (transitionDegree C d : ℝ) * t →
      mixedEigenvalue d (2 * cumulative d (transitionDegree C d - 1)) t <
        (transitionDegree C d : ℝ) + d - 1 := by
  have hScalePositive : 0 < 4 * C := by positivity
  have hLogScaleNegative : Real.log (4 * C) < 0 := Real.log_neg hScalePositive (by linarith)
  let η := -Real.log (4 * C) / 8
  have hMarginPositive : 0 < η := by
    dsimp [η]
    linarith only [hLogScaleNegative]
  -- Check the margin through its logarithm, using positivity of `4C` to undo `log`.
  have hLimitBelowOne : 4 * C * Real.exp (4 * η) < 1 := by
    have hExponentialBelowOne : Real.exp (Real.log (4 * C) + 4 * η) < 1 := by
      apply Real.exp_lt_one_iff.mpr
      dsimp [η]
      linarith only [hLogScaleNegative]
    rwa [Real.exp_add, Real.exp_log hScalePositive] at hExponentialBelowOne
  exact ⟨η, hMarginPositive, mixed_transition_late_obstruction_with_margin hC hLimitBelowOne⟩

end Steklov
