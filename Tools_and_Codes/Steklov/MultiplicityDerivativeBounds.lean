module

public import Steklov.MultiplicityHigherDerivatives

/-!
# A leading-monomial approximation to the normalized second derivative

For the multiplicity polynomial `P` with `d = n - 1 ≥ 2`, the preceding
file gives `P''/P = M_1² - M_2` on `x > 0`. The leading monomial
`(2/d!)x^d` instead has normalized second derivative `d(d - 1)/x²`.
This file proves the finite error bound

`|P''(x)/P(x) - d(d - 1)/x²| ≤ 4d³/x³`.

## Compare the two moment contributions separately

The first-moment estimate is already known. A difference-of-squares
factorization also bounds the error in each squared reciprocal, and
summing over the `d` shifted factors gives
`0 ≤ d/x² - M_2 ≤ 2d²/x³`.

For the squared first moment, use
`(d/x)² - M_1² = (d/x - M_1)(d/x + M_1)`.
The first factor is at most `d²/x²` and the second at most `2d/x`.
Combining this with the second-moment error proves the stated bound.
The normalization here is by `P(x)`, not by the discrete multiplicity
`m_κ`; that comparison is established in subsequent files.
-/

@[expose] public section

namespace Steklov

open Finset

/-- For `x > 0` and shift `c ≥ 0`, the squared reciprocal decreases
by a quantity between zero and `2c/x³`. Factor the difference of
squares into the reciprocal difference and reciprocal sum, and bound
them by `c/x²` and `2/x`, respectively. -/
private lemma reciprocal_square_shift_error {x c : ℝ} (hx : 0 < x) (hc : 0 ≤ c) :
    0 ≤ 1 / x^2 - 1 / (x + c)^2 ∧
    1 / x^2 - 1 / (x + c)^2 ≤ 2 * c / x^3 := by
  have hReciprocalError := reciprocal_shift_error hx hc
  have hReciprocalSumNonnegative : 0 ≤ 1 / x + 1 / (x + c) := by positivity
  have hReciprocalSumBound : 1 / x + 1 / (x + c) ≤ 2 / x := by
    calc
      _ ≤ 1 / x + 1 / x := add_le_add (le_refl _) (by linarith only [hReciprocalError.1])
      _ = _ := by ring
  have hSquareDifference : 1 / x^2 - 1 / (x + c)^2 =
      (1 / x - 1 / (x + c)) * (1 / x + 1 / (x + c)) := by
    have hFactorization (u v : ℝ) : u^2 - v^2 = (u - v) * (u + v) := by ring
    simpa only [one_div_pow] using hFactorization (1 / x) (1 / (x + c))
  rw [hSquareDifference]
  constructor
  · exact mul_nonneg hReciprocalError.1 hReciprocalSumNonnegative
  · calc
      _ ≤ (c / x^2) * (2 / x) := mul_le_mul hReciprocalError.2 hReciprocalSumBound
        hReciprocalSumNonnegative (by positivity)
      _ = _ := by field_simp

/-- The second moment `M_2`, which is the sum of squared reciprocals,
is at most `d/x²`, with deficit at most `2d²/x³`.
All `d` shifts are nonnegative and at most `d`; bound each squared
reciprocal deficit by `2d/x³` and add the resulting inequalities. -/
theorem multiplicityMoment_two_error {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 < x) :
    0 ≤ (d : ℝ) / x^2 - multiplicityMoment d 2 x ∧
    (d : ℝ) / x^2 - multiplicityMoment d 2 x ≤ 2 * (d : ℝ)^2 / x^3 := by
  have hDimensionReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let c := ((d : ℝ) - 2) / 2
  have hLeadingShiftNonnegative : 0 ≤ c := by
    dsimp [c]
    linarith only [hDimensionReal]
  have hShiftBound : c ≤ d := by
    dsimp [c]
    linarith only [hDimensionReal]
  have hLeadingError := reciprocal_square_shift_error hx hLeadingShiftNonnegative
  have hLeadingErrorBound : 1 / x^2 - 1 / (x + c)^2 ≤ 2 * d / x^3 :=
    hLeadingError.2.trans (div_le_div_of_nonneg_right (by linarith : 2 * c ≤ 2 * d) (by positivity))
  -- Apply the same bound to each factor in the consecutive product.
  have hFactorError (r : ℕ) (hIndexMembership : r ∈ range (d - 1)) :
      0 ≤ 1 / x^2 - 1 / (x + (r : ℝ))^2 ∧
      1 / x^2 - 1 / (x + (r : ℝ))^2 ≤ 2 * d / x^3 := by
    have hFactorShiftError := reciprocal_square_shift_error hx (Nat.cast_nonneg r)
    have hIndexBound : (r : ℝ) ≤ d := by
      have hRangeBound := mem_range.mp hIndexMembership
      exact_mod_cast (show r ≤ d by omega)
    exact ⟨hFactorShiftError.1,
      hFactorShiftError.2.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩
  have hSumNonnegative : 0 ≤ ∑ r ∈ range (d - 1), (1 / x^2 - 1 / (x + (r : ℝ))^2) :=
    sum_nonneg (fun r hIndexMembership => (hFactorError r hIndexMembership).1)
  have hSumErrorBound : (∑ r ∈ range (d - 1), (1 / x^2 - 1 / (x + (r : ℝ))^2)) ≤
      (d - 1 : ℕ) * (2 * d / x^3) := by
    calc
      _ ≤ ∑ _r ∈ range (d - 1), (2 * d / x^3) :=
        sum_le_sum (fun r hIndexMembership => (hFactorError r hIndexMembership).2)
      _ = _ := by simp
  have hFactorCountCast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  -- The total deficit is exactly the sum of the `d` individual deficits.
  have hErrorDecomposition : (d : ℝ) / x^2 - multiplicityMoment d 2 x =
      (1 / x^2 - 1 / (x + c)^2) +
        ∑ r ∈ range (d - 1), (1 / x^2 - 1 / (x + (r : ℝ))^2) := by
    unfold multiplicityMoment
    simp only [one_div_pow]
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hFactorCountCast]
    ring
  rw [hErrorDecomposition]
  constructor
  · linarith only [hLeadingError.1, hSumNonnegative]
  · calc
      _ ≤ 2 * d / x^3 + (d - 1 : ℕ) * (2 * d / x^3) := add_le_add hLeadingErrorBound hSumErrorBound
      _ = _ := by
        rw [hFactorCountCast]
        ring

/-- Approximate `P''(x)/P(x)` by the leading monomial's normalized
second derivative `d(d - 1)/x²`, with error at most `4d³/x³`.
In `M_1² - M_2`, compare the square of the first moment and the
second moment separately with their unshifted values. The two deficits
are nonnegative; their absolute difference is bounded by their sum. -/
theorem multiplicityPolynomial_second_error {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 < x) :
    |deriv (deriv (multiplicityPolynomial d)) x / multiplicityPolynomial d x -
      (d : ℝ) * ((d : ℝ) - 1) / x^2| ≤ 4 * (d : ℝ)^3 / x^3 := by
  have hPolynomialPositive := multiplicityPolynomial_pos hd hx
  have hFirstMomentError := multiplicityLogSlope_error hd hx
  rw [← multiplicityMoment_one hd hx] at hFirstMomentError
  have hSecondMomentError := multiplicityMoment_two_error hd hx
  obtain ⟨hFirstMomentNonnegative, hFirstMomentBound⟩ := multiplicityMoment_bounds hd 1 hx
  simp only [pow_one] at hFirstMomentBound
  have hMomentSumBound : (d : ℝ) / x + multiplicityMoment d 1 x ≤ 2 * d / x := by
    calc
      _ ≤ (d : ℝ) / x + (d : ℝ) / x := add_le_add (le_refl _) hFirstMomentBound
      _ = _ := by ring
  -- Factor the difference of the first-moment squares to use the known slope error.
  have hSquareError : 0 ≤ ((d : ℝ) / x)^2 - (multiplicityMoment d 1 x)^2 ∧
      ((d : ℝ) / x)^2 - (multiplicityMoment d 1 x)^2 ≤ 2 * (d : ℝ)^3 / x^3 := by
    have hSquareDifference : ((d : ℝ) / x)^2 - (multiplicityMoment d 1 x)^2 =
        ((d : ℝ) / x - multiplicityMoment d 1 x) *
        ((d : ℝ) / x + multiplicityMoment d 1 x) := by ring
    rw [hSquareDifference]
    constructor
    · positivity
    · calc
        _ ≤ ((d : ℝ)^2 / x^2) * (2 * d / x) :=
          mul_le_mul hFirstMomentError.2 hMomentSumBound (by positivity) (by positivity)
        _ = _ := by field_simp
  have hDimensionReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hDimensionSquareBound : (d : ℝ)^2 ≤ (d : ℝ)^3 := by
    nlinarith only [mul_nonneg (sq_nonneg (d : ℝ)) (show 0 ≤ (d : ℝ) - 1 by linarith)]
  have hSecondMomentErrorBound : (d : ℝ) / x^2 - multiplicityMoment d 2 x ≤ 2 * (d : ℝ)^3 / x^3 :=
    hSecondMomentError.2.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  -- Cancel the positive polynomial value and subtract the leading-monomial expression.
  rw [multiplicityPolynomial_second_deriv hd hx, mul_div_cancel_left₀ _ hPolynomialPositive.ne']
  have hErrorDecomposition : (multiplicityMoment d 1 x)^2 - multiplicityMoment d 2 x -
      (d : ℝ) * ((d : ℝ) - 1) / x^2 =
      -(((d : ℝ) / x)^2 - (multiplicityMoment d 1 x)^2) +
        ((d : ℝ) / x^2 - multiplicityMoment d 2 x) := by
    field_simp
    ring
  rw [hErrorDecomposition]
  apply abs_le.mpr
  simp only [div_eq_mul_inv] at hSquareError hSecondMomentError hSecondMomentErrorBound ⊢
  constructor <;>
    linarith only [hSquareError.1, hSquareError.2, hSecondMomentError.1, hSecondMomentErrorBound]

end Steklov
