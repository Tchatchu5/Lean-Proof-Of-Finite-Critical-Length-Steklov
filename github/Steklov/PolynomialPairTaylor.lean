module

public import Steklov.MultiplicityTaylor
public import Steklov.MultiplicityGrowth

/-!
# A two-point Taylor lower bound retaining both increment sums

Let `P` be the source's multiplicity polynomial with `d = n - 1 ≥ 2`.
For a positive center `κ` and increments bounded by `|u|, |v| ≤ H`,
the lower bound keeps the linear contribution `(u + v)P'(κ)` and
the quadratic contribution `(u² + v²)P''(κ)/2` together.
This is the finite Taylor step in the source's two-degree comparison.
Later root estimates control these two sums; keeping the linear sum
intact preserves the cancellation between the leading opposite increments.

Assume `0 ≤ H ≤ κ/2` and `dH/κ ≤ log 2`. The interval
`[κ - H, κ + H]` stays positive, its lower endpoint is at least `κ/2`,
and the polynomial at its upper endpoint is at most `2P(κ)`.
The single-point Taylor coefficient is therefore at most
`16P(κ)d³/κ³`: a factor `2` comes from polynomial growth and a
factor `8` from the reciprocal cube of the lower endpoint.

Each cubic remainder is at most `16P(κ)d³H³/κ³`. Taking the lower
side of both absolute-error bounds and adding gives the final loss
`32P(κ)d³H³/κ³`. The theorem is a finite inequality for arbitrary
bounded increments, without root or limit assumptions.
-/

@[expose] public section

namespace Steklov

open Set

/-- A lower bound for `P(κ + u) + P(κ + v)` that retains the exact
linear and quadratic Taylor terms at `κ`, with total cubic loss at
most `32P(κ)d³H³/κ³`. Use a common positive interval for both shifts,
bound the two individual remainders there, and add their lower bounds. -/
lemma multiplicityPolynomial_pair_taylor_lower {d : ℕ} (hd : 2 ≤ d)
    {κ u v H : ℝ} (hk : 0 < κ) (hH : 0 ≤ H) (hHk : H ≤ κ / 2)
    (hu : |u| ≤ H) (hv : |v| ≤ H)
    (hsmall : (d : ℝ) * H / κ ≤ Real.log 2) :
    2 * multiplicityPolynomial d κ + (u + v) * deriv (multiplicityPolynomial d) κ +
      (u ^ 2 + v ^ 2) / 2 * deriv (deriv (multiplicityPolynomial d)) κ -
      32 * multiplicityPolynomial d κ * (d : ℝ) ^ 3 * H ^ 3 / κ ^ 3 ≤
        multiplicityPolynomial d (κ + u) + multiplicityPolynomial d (κ + v) := by
  have hCenterPolynomialPositive := multiplicityPolynomial_pos hd hk
  have hLowerEndpointPositive : 0 < κ - H := by linarith only [hk, hHk]
  have hCenterInInterval : κ ∈ Icc (κ - H) (κ + H) := by
    constructor <;> linarith only [hH]
  have hShiftInInterval (w : ℝ) (hw : |w| ≤ H) : κ + w ∈ Icc (κ - H) (κ + H) := by
    obtain ⟨hShiftLower, hShiftUpper⟩ := abs_le.mp hw
    constructor <;> linarith only [hShiftLower, hShiftUpper]
  -- Control polynomial growth and the reciprocal cube on this same interval.
  have hUpperPolynomialBound := multiplicityPolynomial_growth_two hd hk
    (show κ ≤ κ + H by linarith only [hH]) (by simpa only [add_sub_cancel_left] using hsmall)
  have hRemainderCoefficientBound : multiplicityPolynomial d (κ + H) * (d : ℝ) ^ 3 / (κ - H) ^ 3 ≤
      16 * multiplicityPolynomial d κ * (d : ℝ) ^ 3 / κ ^ 3 := by
    have hDenominatorComparison : κ ^ 3 ≤ 8 * (κ - H) ^ 3 := by
      have hCubeComparison :=
        pow_le_pow_left₀ hk.le (show κ ≤ 2 * (κ - H) by linarith only [hHk]) 3
      nlinarith only [hCubeComparison]
    have hNumeratorComparison := mul_le_mul_of_nonneg_right hUpperPolynomialBound
      (show 0 ≤ (d : ℝ) ^ 3 by positivity)
    have hNumeratorNonnegative : 0 ≤ multiplicityPolynomial d κ * (d : ℝ) ^ 3 := by positivity
    apply (div_le_div_iff₀ (pow_pos hLowerEndpointPositive 3) (pow_pos hk 3)).mpr
    have hDenominatorProductComparison := mul_le_mul_of_nonneg_left hDenominatorComparison
      (show 0 ≤ 2 * (multiplicityPolynomial d κ * (d : ℝ) ^ 3) by positivity)
    have hNumeratorProductComparison :=
      mul_le_mul_of_nonneg_right hNumeratorComparison (pow_nonneg hk.le 3)
    nlinarith only [hDenominatorProductComparison, hNumeratorProductComparison]
  -- The common coefficient gives the same cubic error bound for either increment.
  have hSingleTaylorError (w : ℝ) (hw : |w| ≤ H) :
      |multiplicityPolynomial d (κ + w) - (multiplicityPolynomial d κ +
        w * deriv (multiplicityPolynomial d) κ +
        w ^ 2 / 2 * deriv (deriv (multiplicityPolynomial d)) κ)| ≤
          16 * multiplicityPolynomial d κ * (d : ℝ) ^ 3 * H ^ 3 / κ ^ 3 := by
    have hTaylorBound := multiplicityPolynomial_taylor_error hd hLowerEndpointPositive
      hCenterInInterval (hShiftInInterval w hw)
    simp only [add_sub_cancel_left] at hTaylorBound
    have hIncrementCubeBound := pow_le_pow_left₀ (abs_nonneg w) hw 3
    calc
      _ ≤ _ := hTaylorBound
      _ ≤ (16 * multiplicityPolynomial d κ * (d : ℝ) ^ 3 / κ ^ 3) * H ^ 3 :=
        mul_le_mul hRemainderCoefficientBound hIncrementCubeBound (by positivity) (by positivity)
      _ = _ := by ring
  -- Adding the lower sides keeps `u + v` and `u² + v²` in the final expression.
  have hFirstRemainderLower := (abs_le.mp (hSingleTaylorError u hu)).1
  have hSecondRemainderLower := (abs_le.mp (hSingleTaylorError v hv)).1
  linear_combination hFirstRemainderLower + hSecondRemainderLower

end Steklov
