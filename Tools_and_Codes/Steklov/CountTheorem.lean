module

public import Steklov.FullCount
public import Steklov.Blocks

/-!
# The counting conclusion for every sufficiently large eigenvalue index

This file assembles the numerical count deficit used in Theorem `explicit`
and the proof of Theorem `main` of `Steklov_critical_lengths_leo_style.tex`.
It uses the source's fixed choice `s = (n + 1) / 2` and the least positive
degree satisfying the corresponding sufficient certificate.

## Dimensions, degree threshold, and index bound

The ambient dimension is `n ≥ 3`; the boundary dimension is `d = n - 1 ≥ 2`.
The earlier files provide the positive degree threshold
`κ₀ = testCountThreshold d`. The source's sufficient index bound is

`K(n) = 2 * cumulative d (κ₀ - 1)`.

This is the first index of the degree-κ₀ block. The file also proves the
equivalent sum-of-binomial-coefficients formula displayed in the source.

## The common test length for a block

For a block of degree `κ ≥ 1`, put `Λ = κ + d - 1` and `s = (d + 2) / 2`.
The functions below define `testTime d κ = s / Λ` and
`testLength d κ = 2 * (exp (testTime d κ) - 1)`. The time and length are
positive, and `log (1 + testLength d κ / 2) = testTime d κ`.

## The final count argument

Given `k ≥ K(n)`, choose its degree `κ = blockDegree d k`. The block arithmetic
proves `κ ≥ κ₀` and

`2 * cumulative d (κ - 1) ≤ k < 2 * cumulative d κ`.

The full-count deficit at the test time gives
`fullAnnulusCount d κ (testTime d κ) < 2 * cumulative d (κ - 1) ≤ k`.
Rewrite the time using the positive test length to obtain the final theorem.

This is a statement about the complete multiplicity-weighted count of the
explicit mixed family. Later ordered-value arguments use this deficit to
locate the corresponding value above the block level. Identification with
the geometric Steklov problem is a separate formalization obligation.
-/

@[expose] public section

namespace Steklov

/-! ## The sufficient index bound and the block's test length -/

/-- The source's sufficient bound `K(n) = 2 * m_(≤ κ₀ - 1)`, with
`κ₀ = testCountThreshold (n - 1)`.
The intended domain is `n ≥ 3`. The degree threshold was chosen using the
fixed test parameter `(n + 1) / 2`; this bound is the start of its block. -/
noncomputable def criticalIndexBound (n : ℕ) : ℕ :=
  2 * cumulative (n - 1) (testCountThreshold (n - 1) - 1)

/-- The logarithmic test radius `s / (κ + d - 1)` for a block of degree `κ`,
where `s = (d + 2) / 2` and `d = n - 1`.
Every index in the same block uses this common time. -/
noncomputable def testTime (d κ : ℕ) : ℝ :=
  (((d : ℝ) + 2) / 2) / ((κ : ℝ) + d - 1)

/-- The meridian test length corresponding to `testTime d κ`.
The relation `L = 2 * (exp t - 1)` reverses the logarithmic substitution
`t = log (1 + L / 2)` used for the annulus expressions. -/
noncomputable def testLength (d κ : ℕ) : ℝ := 2 * (Real.exp (testTime d κ) - 1)

/-- For `d ≥ 2` and a positive block degree, the logarithmic test time is
positive: both its numerator and denominator are positive. -/
theorem testTime_pos {d κ : ℕ} (hd : 2 ≤ d) (hκ : 1 ≤ κ) :
    0 < testTime d κ := by
  have hdReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hκReal : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  unfold testTime
  have hNumeratorPositive : 0 < ((d : ℝ) + 2) / 2 := by positivity
  have hDenominatorPositive : 0 < (κ : ℝ) + d - 1 := by
    linarith only [hdReal, hκReal]
  exact div_pos hNumeratorPositive hDenominatorPositive

/-- The test meridian length is positive for `d ≥ 2` and `κ ≥ 1`.
A positive test time makes its exponential greater than one. -/
theorem testLength_pos {d κ : ℕ} (hd : 2 ≤ d) (hκ : 1 ≤ κ) :
    0 < testLength d κ := by
  unfold testLength
  have hExponentialAboveOne := Real.one_lt_exp_iff.mpr (testTime_pos hd hκ)
  have hRadiusGapPositive : 0 < Real.exp (testTime d κ) - 1 :=
    sub_pos.mpr hExponentialAboveOne
  exact mul_pos (by positivity) hRadiusGapPositive

/-- Converting the test length back to logarithmic radius recovers the test time.
Algebra gives `1 + L / 2 = exp t`, and `log (exp t) = t` for every real `t`.
Thus this identity needs no dimension or positivity assumptions. -/
theorem log_testLength (d κ : ℕ) :
    Real.log (1 + testLength d κ / 2) = testTime d κ := by
  unfold testLength
  have hRadiusIdentity :
      1 + 2 * (Real.exp (testTime d κ) - 1) / 2 = Real.exp (testTime d κ) := by ring
  rw [hRadiusIdentity, Real.log_exp]

/-! ## Basic properties of the sufficient index bound -/

/-- In ambient dimension `n ≥ 3`, the sufficient index bound is at least two.
Every cumulative sum contains at least the constant mode's weight one;
the earlier growth bound supplies this fact at degree `κ₀ - 1`. -/
theorem criticalIndexBound_ge_two {n : ℕ} (hn : 3 ≤ n) : 2 ≤ criticalIndexBound n := by
  have hCumulativeGrowth := cumulative_ge_degree (show 1 ≤ n - 1 by omega)
    (testCountThreshold (n - 1) - 1)
  unfold criticalIndexBound
  omega

/-- The source's binomial expression for `K(n)`, with
`κ₀ = testCountThreshold (n - 1)`.
Substitute the cumulative binomial identity at degree `κ₀ - 1`, then simplify
the natural-number indices using positivity of `κ₀` and `n ≥ 3`. -/
theorem criticalIndexBound_eq_choose {n : ℕ} (hn : 3 ≤ n) :
    criticalIndexBound n = 2 *
      ((testCountThreshold (n - 1) + n - 2).choose (n - 1) +
       (testCountThreshold (n - 1) + n - 3).choose (n - 1)) := by
  have hThresholdPositive :=
    (testCountThreshold_certificate (show 2 ≤ n - 1 by omega)).1
  rw [criticalIndexBound, cumulative_eq_choose (show 1 ≤ n - 1 by omega)]
  have hFirstIndexIdentity : testCountThreshold (n - 1) - 1 + (n - 1) =
      testCountThreshold (n - 1) + n - 2 := by omega
  have hSecondIndexIdentity : testCountThreshold (n - 1) + n - 2 - 1 =
      testCountThreshold (n - 1) + n - 3 := by omega
  rw [hFirstIndexIdentity, hSecondIndexIdentity]

/-! ## Count deficit for every index at or beyond K(n) -/

/-- Every index `k ≥ K(n)` belongs to a positive-degree block at or beyond
the certificate threshold, and its positive test length has full count below `k`.

The theorem returns the block degree, both block boundaries, and the positive
length. The count is taken at or below the block level, with the zero mode
omitted and all contributing degrees included.

Choose the block containing `k`, use `k ≥ K(n)` to place it beyond the degree
threshold, and combine the strict full-count deficit with the weak lower block
boundary. The logarithmic identity expresses the count in terms of the length. -/
theorem count_deficit_above_explicit_bound {n k : ℕ} (hn : 3 ≤ n)
    (hk : criticalIndexBound n ≤ k) :
    ∃ κ : ℕ, 1 ≤ κ ∧ testCountThreshold (n - 1) ≤ κ ∧
      2 * cumulative (n - 1) (κ - 1) ≤ k ∧ k < 2 * cumulative (n - 1) κ ∧
      0 < testLength (n - 1) κ ∧
      fullAnnulusCount (n - 1) κ
        (Real.log (1 + testLength (n - 1) κ / 2)) < k := by
  have hBoundaryDimension : 2 ≤ n - 1 := by omega
  have hBoundaryDimensionPositive : 1 ≤ n - 1 := by omega
  have hIndexAtLeastTwo : 2 ≤ k := (criticalIndexBound_ge_two hn).trans hk
  let κ : ℕ := blockDegree (n - 1) k
  have hBlockPositive : 1 ≤ κ :=
    blockDegree_pos hBoundaryDimensionPositive hIndexAtLeastTwo
  -- K(n) is the first index of the threshold block, so k cannot be in an earlier block.
  have hThresholdPositive := (testCountThreshold_certificate hBoundaryDimension).1
  have hBlockPastThreshold : testCountThreshold (n - 1) ≤ κ :=
    blockDegree_ge hBoundaryDimensionPositive hThresholdPositive hk
  have hBlockLowerBound : 2 * cumulative (n - 1) (κ - 1) ≤ k :=
    blockDegree_bottom hBoundaryDimensionPositive hIndexAtLeastTwo
  have hBlockUpperBound : k < 2 * cumulative (n - 1) κ :=
    blockDegree_top hBoundaryDimensionPositive
  have hTestLengthPositive := testLength_pos hBoundaryDimension hBlockPositive
  have hFullCountDeficit := fullAnnulusCount_test_deficit hBoundaryDimension hBlockPastThreshold
  refine ⟨κ, hBlockPositive, hBlockPastThreshold, hBlockLowerBound, hBlockUpperBound,
    hTestLengthPositive, ?_⟩
  -- The full count is strictly below the block's first index, which is at most k.
  rw [log_testLength]
  exact hFullCountDeficit.trans_le hBlockLowerBound

end Steklov
