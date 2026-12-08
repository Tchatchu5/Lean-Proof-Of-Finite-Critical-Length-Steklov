module

public import Steklov.SequenceOffsetLimits
public import Steklov.TransitionRanges

/-!
# Finite-estimate ranges for arbitrary fast degree sequences

Let `K` satisfy `FastDegrees`, fix `u ≥ 0`, and write `a(d)` for the
rounded offset. The finite multiplicity and crossing estimates require
the same ranges as at a fixed exponential degree. This file proves
they eventually hold using only the fast-sequence growth properties.

Factor through `sqrt K` to obtain `a/K → 0` and `da/K → 0`.
Adding `d/K → 0` also gives `(a + d)/K → 0`. Together with
`d/a → 0` and eventual positivity, these imply

* `d ≥ 3`, `K(d) ≥ d`, and `a(d) ≥ 2`;
* `4(a(d) + d) ≤ K(d)`;
* `d(a(d) - 1)/(K(d) + 1) ≤ log 2`.

These bundled conditions permit the later proofs to apply the finite
error bounds at all sufficiently large dimensions for the chosen sequence.
-/

@[expose] public section

namespace Steklov

open Filter Topology

/-- The relative offset satisfies `a/K → 0`. Multiply `a/sqrt K → 0`
by `1/sqrt K → 0`, then use `(sqrt K)² = K` on the positive-degree range. -/
lemma sequenceOffset_over_degree_tendsto {K : ℕ → ℕ} {u : ℝ}
    (hK : FastDegrees K) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => (sequenceOffset K u d : ℝ) / K d) atTop (𝓝 0) := by
  have hLimit := (sequenceOffset_over_sqrt_tendsto hK hu).mul
    (hK.sqrt_decay 0)
  simp only [pow_zero, zero_mul] at hLimit
  apply hLimit.congr'
  filter_upwards [hK.pos] with d hk
  have hDegreePositive : (0 : ℝ) < K d := by exact_mod_cast hk
  let v := Real.sqrt (K d : ℝ)
  have hRootDegreeSquared : v^2 = (K d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hRootDegreePositive : 0 < v := Real.sqrt_pos.mpr hDegreePositive
  change (sequenceOffset K u d : ℝ) / v * (1 / v) = _
  rw [← hRootDegreeSquared]
  field_simp

/-- The dimension-weighted ratio `da/K` also tends to zero.
Factor it as `(d/sqrt K)(a/sqrt K)` and use the two known decay limits. -/
lemma sequenceOffset_dimension_over_degree_tendsto {K : ℕ → ℕ} {u : ℝ}
    (hK : FastDegrees K) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => (d : ℝ) * sequenceOffset K u d / K d)
      atTop (𝓝 0) := by
  have hLimit := (hK.sqrt_decay 1).mul
    (sequenceOffset_over_sqrt_tendsto hK hu)
  simp only [pow_one, zero_mul] at hLimit
  apply hLimit.congr'
  filter_upwards [hK.pos] with d hk
  have hDegreePositive : (0 : ℝ) < K d := by exact_mod_cast hk
  let v := Real.sqrt (K d : ℝ)
  have hRootDegreeSquared : v^2 = (K d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hRootDegreePositive : 0 < v := Real.sqrt_pos.mpr hDegreePositive
  change (d : ℝ) / v * ((sequenceOffset K u d : ℝ) / v) = _
  rw [← hRootDegreeSquared]
  field_simp

/-- The combined relative size `(a + d)/K` tends to zero by adding
the separate offset and dimension ratio limits. -/
lemma sequenceOffset_plus_dimension_over_degree {K : ℕ → ℕ} {u : ℝ}
    (hK : FastDegrees K) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => ((sequenceOffset K u d : ℝ) + d) / K d)
      atTop (𝓝 0) := by
  have hLimit := (sequenceOffset_over_degree_tendsto hK hu).add
    (hK.decay 1)
  simp only [pow_one, add_zero] at hLimit
  apply hLimit.congr
  intro d
  ring

/-- A common sufficient range for the finite `F` and `T` error estimates
holds eventually along any fast degree sequence. Turn small positive
ratios into integer size comparisons and bound the growth-condition
argument `d(a - 1)/(K + 1)` above by the vanishing ratio `da/K`. -/
theorem sequence_ranges {K : ℕ → ℕ} {u : ℝ}
    (hK : FastDegrees K) (hu : 0 ≤ u) :
    ∀ᶠ d : ℕ in atTop,
      3 ≤ d ∧ d ≤ K d ∧ 2 ≤ sequenceOffset K u d ∧
      4 * (sequenceOffset K u d + d) ≤ K d ∧
      (d : ℝ) * ((sequenceOffset K u d : ℝ) - 1) /
        ((K d : ℝ) + 1) ≤ Real.log 2 := by
  have hDegreeRatioSmall := (hK.decay 1).eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  have hInverseOffsetSmall := (sequenceOffset_inverse_decay hK hu).eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  have hCombinedRatioSmall := (sequenceOffset_plus_dimension_over_degree hK hu).eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hWeightedOffsetSmall := (sequenceOffset_dimension_over_degree_tendsto hK hu).eventually
    (eventually_lt_nhds (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
  -- Combine the eventual inequalities where degree and offset are positive.
  filter_upwards [eventually_ge_atTop (3 : ℕ), hK.pos,
    sequenceOffset_eventually_pos hK hu, hDegreeRatioSmall, hInverseOffsetSmall,
    hCombinedRatioSmall, hWeightedOffsetSmall] with d hd hk ha
      hDegreeRatioSmall hInverseOffsetSmall hCombinedRatioSmall hWeightedOffsetSmall
  have hDegreePositive : (0 : ℝ) < K d := by exact_mod_cast hk
  have hOffsetPositive : (0 : ℝ) < sequenceOffset K u d := by exact_mod_cast ha
  simp only [pow_one] at hDegreeRatioSmall
  have hDegreeDominatesDimension : d < K d := by
    exact_mod_cast (div_lt_one hDegreePositive).mp hDegreeRatioSmall
  have hOffsetDominatesDimension : d < sequenceOffset K u d := by
    exact_mod_cast (div_lt_one hOffsetPositive).mp hInverseOffsetSmall
  have hIntervalRange : 4 * (sequenceOffset K u d + d) ≤ K d := by
    have hScaledSum := (div_lt_iff₀ hDegreePositive).mp hCombinedRatioSmall
    have hIntervalRangeReal : (4 : ℝ) * ((sequenceOffset K u d : ℝ) + d) ≤ K d := by
      linarith only [hScaledSum]
    exact_mod_cast hIntervalRangeReal
  refine ⟨hd, hDegreeDominatesDimension.le, by omega, hIntervalRange, ?_⟩
  -- This comparison supplies the logarithmic growth condition from `da/K < log 2`.
  have hGrowthArgumentComparison : (d : ℝ) * ((sequenceOffset K u d : ℝ) - 1) /
      ((K d : ℝ) + 1) ≤
      (d : ℝ) * sequenceOffset K u d / K d := by
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < (K d : ℝ) + 1) hDegreePositive).2
    nlinarith only [mul_nonneg (Nat.cast_nonneg d) hDegreePositive.le,
      mul_nonneg (Nat.cast_nonneg d) hOffsetPositive.le]
  exact hGrowthArgumentComparison.trans hWeightedOffsetSmall.le

end Steklov
