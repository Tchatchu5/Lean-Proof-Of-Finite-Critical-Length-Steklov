module

public import Steklov.TransitionLogLimits
public import Steklov.UniformMultiplicityDefect
public import Steklov.UniformCrossing

/-!
# Eventual validity of the finite multiplicity and crossing estimate ranges

Fix `C > 0`, `u ≥ 0`, and let `κ(d)`, `a(d)` be the rounded transition
degree and offset. The finite error estimates from earlier files require
explicit size and smallness conditions. This file proves those conditions
hold for all sufficiently large dimensions.

First, factor the ratios through `sqrt κ` to show `a/κ → 0` and
`da/κ → 0`. Adding `d/κ → 0` also gives `(a + d)/κ → 0`.
Combine these with `d/a → 0` to obtain, eventually,

* `d ≥ 3`, `κ ≥ d`, and `a ≥ 2`;
* `4(a + d) ≤ κ`;
* `d(a - 1)/(κ + 1) ≤ log 2`.

These are a common sufficient set of range conditions for the finite
`F` and `T` error estimates. The last comparison follows by bounding
its left side by `da/κ`, which tends to zero.

The final lemma rewrites the integer-index crossing gap in real-shift
notation. Its hypotheses justify casting natural subtraction, so the
degree `κ - a - 1` retains its intended value.
-/

@[expose] public section

namespace Steklov

open Filter Topology

/-- The offset is negligible relative to the degree: `a/κ → 0`.
Multiply `a/sqrt κ → 0` by `1/sqrt κ → 0`, then use
`(sqrt κ)² = κ` in the eventual positive-degree range. -/
lemma transitionOffset_over_degree_tendsto {C u : ℝ} (hC : 0 < C) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => (transitionOffset C u d : ℝ) / transitionDegree C d) atTop (𝓝 0) := by
  have hLimit := (transitionOffset_over_sqrt_tendsto hC hu).mul
    (transitionDegree_sqrt_polynomial_decay hC 0)
  simp only [pow_zero, zero_mul] at hLimit
  apply hLimit.congr'
  filter_upwards [transitionDegree_eventually_pos hC] with d hk
  have hDegreePositive : (0 : ℝ) < transitionDegree C d := by exact_mod_cast hk
  let v := Real.sqrt (transitionDegree C d : ℝ)
  have hRootDegreeSquared : v^2 = (transitionDegree C d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hRootDegreePositive : 0 < v := Real.sqrt_pos.mpr hDegreePositive
  change (transitionOffset C u d : ℝ) / v * (1 / v) = _
  rw [← hRootDegreeSquared]
  field_simp

/-- Even the dimension-weighted ratio satisfies `da/κ → 0`.
Multiply `d/sqrt κ → 0` by `a/sqrt κ → 0` and identify their product
with the desired ratio after the degree becomes positive. -/
lemma transitionOffset_dimension_over_degree_tendsto {C u : ℝ} (hC : 0 < C) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => (d : ℝ) * transitionOffset C u d / transitionDegree C d)
      atTop (𝓝 0) := by
  have hLimit := (transitionDegree_sqrt_polynomial_decay hC 1).mul
    (transitionOffset_over_sqrt_tendsto hC hu)
  simp only [pow_one, zero_mul] at hLimit
  apply hLimit.congr'
  filter_upwards [transitionDegree_eventually_pos hC] with d hk
  have hDegreePositive : (0 : ℝ) < transitionDegree C d := by exact_mod_cast hk
  let v := Real.sqrt (transitionDegree C d : ℝ)
  have hRootDegreeSquared : v^2 = (transitionDegree C d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hRootDegreePositive : 0 < v := Real.sqrt_pos.mpr hDegreePositive
  change (d : ℝ) / v * ((transitionOffset C u d : ℝ) / v) = _
  rw [← hRootDegreeSquared]
  field_simp

/-- The combined relative size `(a + d)/κ` tends to zero.
Add the separate limits for `a/κ` and `d/κ`. -/
lemma transitionOffset_plus_dimension_over_degree {C u : ℝ} (hC : 0 < C) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => ((transitionOffset C u d : ℝ) + d) / transitionDegree C d)
      atTop (𝓝 0) := by
  have hLimit := (transitionOffset_over_degree_tendsto hC hu).add
    (transitionDegree_polynomial_decay hC 1)
  simp only [pow_one, add_zero] at hLimit
  apply hLimit.congr
  intro d
  ring

/-- A common sufficient range for both finite error estimates holds
eventually for the rounded choices. Use ratio decay to get the integer
size bounds and the logarithmic smallness condition, checking positivity
before clearing denominators and casting back to natural inequalities. -/
theorem transition_ranges {C u : ℝ} (hC : 0 < C) (hu : 0 ≤ u) :
    ∀ᶠ d : ℕ in atTop,
      3 ≤ d ∧ d ≤ transitionDegree C d ∧ 2 ≤ transitionOffset C u d ∧
      4 * (transitionOffset C u d + d) ≤ transitionDegree C d ∧
      (d : ℝ) * ((transitionOffset C u d : ℝ) - 1) /
        ((transitionDegree C d : ℝ) + 1) ≤ Real.log 2 := by
  have hDegreeRatioSmall := (transitionDegree_polynomial_decay hC 1).eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  have hInverseOffsetSmall := (transitionOffset_inverse_decay hC hu).eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  have hCombinedRatioSmall := (transitionOffset_plus_dimension_over_degree hC hu).eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hWeightedOffsetSmall := (transitionOffset_dimension_over_degree_tendsto hC hu).eventually
    (eventually_lt_nhds (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
  -- Put all eventual comparisons in one dimension where the denominators are positive.
  filter_upwards [eventually_ge_atTop (3 : ℕ), transitionDegree_eventually_pos hC,
    transitionOffset_eventually_pos hC hu, hDegreeRatioSmall, hInverseOffsetSmall,
    hCombinedRatioSmall, hWeightedOffsetSmall] with d hd hk ha
      hDegreeRatioSmall hInverseOffsetSmall hCombinedRatioSmall hWeightedOffsetSmall
  have hDegreePositive : (0 : ℝ) < transitionDegree C d := by exact_mod_cast hk
  have hOffsetPositive : (0 : ℝ) < transitionOffset C u d := by exact_mod_cast ha
  simp only [pow_one] at hDegreeRatioSmall
  have hDegreeDominatesDimension : d < transitionDegree C d := by
    exact_mod_cast (div_lt_one hDegreePositive).mp hDegreeRatioSmall
  have hOffsetDominatesDimension : d < transitionOffset C u d := by
    exact_mod_cast (div_lt_one hOffsetPositive).mp hInverseOffsetSmall
  have hIntervalRange : 4 * (transitionOffset C u d + d) ≤ transitionDegree C d := by
    have hScaledSum := (div_lt_iff₀ hDegreePositive).mp hCombinedRatioSmall
    have hIntervalRangeReal :
        (4 : ℝ) * ((transitionOffset C u d : ℝ) + d) ≤ transitionDegree C d := by
      linarith only [hScaledSum]
    exact_mod_cast hIntervalRangeReal
  refine ⟨hd, hDegreeDominatesDimension.le, by omega, hIntervalRange, ?_⟩
  -- The growth-condition argument is no larger than the already small ratio `da/κ`.
  have hGrowthArgumentComparison : (d : ℝ) * ((transitionOffset C u d : ℝ) - 1) /
      ((transitionDegree C d : ℝ) + 1) ≤
      (d : ℝ) * transitionOffset C u d / transitionDegree C d := by
    apply (div_le_div_iff₀
      (by positivity : (0 : ℝ) < (transitionDegree C d : ℝ) + 1) hDegreePositive).2
    nlinarith only [mul_nonneg (Nat.cast_nonneg d) hDegreePositive.le,
      mul_nonneg (Nat.cast_nonneg d) hOffsetPositive.le]
  exact hGrowthArgumentComparison.trans hWeightedOffsetSmall.le

/-- Rewrite the crossing gap using real degrees `κ - a - 1` and `κ + a`.
The index range prevents natural subtraction from truncating, so the
integer definition matches the real formula used in `crossing_time_scaled_error`. -/
lemma crossingGap_real_expression {d κ a : ℕ} (haκ : a ≤ κ - 2) (hκ : 2 ≤ κ) :
    crossingGap d κ a = dirichletCrossing ((d : ℝ) - 1) κ ((κ : ℝ) - a - 1) -
      neumannCrossing ((d : ℝ) - 1) κ ((κ : ℝ) + a) := by
  unfold crossingGap
  rw [Nat.cast_sub (by omega : 1 ≤ κ - a), Nat.cast_one,
    Nat.cast_sub (by omega : a ≤ κ), Nat.cast_add]

end Steklov
