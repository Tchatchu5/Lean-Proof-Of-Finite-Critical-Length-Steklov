module

public import Steklov.MultiplicityMoments

/-!
# Second and third derivatives through reciprocal moments

Let `P` be the source's multiplicity polynomial with `d = n - 1 ≥ 2`,
and let `M_k` be the reciprocal moments from `MultiplicityMoments.lean`.
For `x > 0`, the identities `P' = P M_1` and `M_k' = -k M_{k+1}` give

* `P'' = P (M_1² - M_2)`;
* `P''' = P (M_1³ - 3M_1 M_2 + 2M_3)`.

The subtraction terms retain the cancellations needed in later estimates.
The proofs differentiate the explicit expressions and transfer their
derivatives to `deriv P` and `deriv (deriv P)` using equality on a
neighborhood of the positive point.

Since `M_2 ≤ M_1²`, the second derivative is nonnegative. The moment
bounds `0 ≤ M_k ≤ d/x^k` then give the uniform estimates
`|P''| ≤ P d²/x²` and `|P'''| ≤ 6P d³/x³`.
These estimates are relative to `P(x)` itself. Later files compare them
with the discrete multiplicity `m_κ` before applying Taylor's theorem
to the defect `F_n` in the source's crossing expansion.
-/

@[expose] public section

namespace Steklov

open Filter Topology

/-- Record `P' = P M_1` as a derivative assertion at a positive point.
Start from global differentiability of the polynomial and rewrite its
known derivative using the first moment's logarithmic-slope identity. -/
lemma multiplicityPolynomial_hasDerivAt {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (multiplicityPolynomial d)
      (multiplicityPolynomial d x * multiplicityMoment d 1 x) x := by
  have hPolynomialDerivative := (multiplicityPolynomial_differentiable d x).hasDerivAt
  rw [multiplicityPolynomial_deriv hd hx, ← multiplicityMoment_one hd hx] at hPolynomialDerivative
  exact hPolynomialDerivative

/-- Differentiating `P' = P M_1` gives `P'' = P(M_1² - M_2)`.
Use the product rule and `M_1' = -M_2`, simplify algebraically, and
transfer the derivative to `deriv P` using the formula on nearby positive points. -/
theorem multiplicityPolynomial_second_hasDerivAt {d : ℕ} (hd : 2 ≤ d)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (multiplicityPolynomial d))
      (multiplicityPolynomial d x *
        ((multiplicityMoment d 1 x)^2 - multiplicityMoment d 2 x)) x := by
  have hPolynomialDerivative := multiplicityPolynomial_hasDerivAt hd hx
  have hFirstMomentDerivative := multiplicityMoment_hasDerivAt hd 1 hx
  -- Differentiate the product expression before identifying it with `deriv P` nearby.
  have hFormulaDerivative :
      HasDerivAt (fun y => multiplicityPolynomial d y * multiplicityMoment d 1 y)
      (multiplicityPolynomial d x *
        ((multiplicityMoment d 1 x)^2 - multiplicityMoment d 2 x)) x := by
    convert hPolynomialDerivative.fun_mul hFirstMomentDerivative using 1
    norm_num
    ring
  apply hFormulaDerivative.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx] with y hy
  rw [multiplicityPolynomial_deriv hd hy, ← multiplicityMoment_one hd hy]

/-- The value of the second derivative in reciprocal-moment notation.
Extract the derivative value from the preceding `HasDerivAt` assertion. -/
theorem multiplicityPolynomial_second_deriv {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (multiplicityPolynomial d)) x = multiplicityPolynomial d x *
      ((multiplicityMoment d 1 x)^2 - multiplicityMoment d 2 x) :=
  (multiplicityPolynomial_second_hasDerivAt hd hx).deriv

/-- Differentiate the second-derivative formula to obtain
`P''' = P(M_1³ - 3M_1 M_2 + 2M_3)`.
Use `P' = P M_1`, `M_1' = -M_2`, and `M_2' = -2M_3`, then transfer
the resulting derivative using equality of the formulas near the positive point. -/
theorem multiplicityPolynomial_third_hasDerivAt {d : ℕ} (hd : 2 ≤ d)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (deriv (multiplicityPolynomial d)))
      (multiplicityPolynomial d x * ((multiplicityMoment d 1 x)^3 -
        3 * multiplicityMoment d 1 x * multiplicityMoment d 2 x +
        2 * multiplicityMoment d 3 x)) x := by
  have hPolynomialDerivative := multiplicityPolynomial_hasDerivAt hd hx
  have hFirstMomentDerivative := multiplicityMoment_hasDerivAt hd 1 hx
  have hSecondMomentDerivative := multiplicityMoment_hasDerivAt hd 2 hx
  have hFormulaDerivative : HasDerivAt (fun y => multiplicityPolynomial d y *
      ((multiplicityMoment d 1 y)^2 - multiplicityMoment d 2 y))
      (multiplicityPolynomial d x * ((multiplicityMoment d 1 x)^3 -
        3 * multiplicityMoment d 1 x * multiplicityMoment d 2 x +
        2 * multiplicityMoment d 3 x)) x := by
    convert hPolynomialDerivative.fun_mul
      ((hFirstMomentDerivative.fun_pow 2).fun_sub hSecondMomentDerivative) using 1
    norm_num
    ring
  apply hFormulaDerivative.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx] with y hy
  exact multiplicityPolynomial_second_deriv hd hy

/-- The value of the third derivative in reciprocal-moment notation.
Extract the value from the exact derivative assertion above. -/
theorem multiplicityPolynomial_third_deriv {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (deriv (multiplicityPolynomial d))) x =
      multiplicityPolynomial d x * ((multiplicityMoment d 1 x)^3 -
        3 * multiplicityMoment d 1 x * multiplicityMoment d 2 x +
        2 * multiplicityMoment d 3 x) :=
  (multiplicityPolynomial_third_hasDerivAt hd hx).deriv

/-- The second derivative is nonnegative on the positive real axis.
In the exact formula, `P > 0` and `M_1² - M_2 ≥ 0` by the moment
comparison. This is the derivative sign used for continuous convexity. -/
theorem multiplicityPolynomial_second_nonneg {d : ℕ} (hd : 2 ≤ d)
    {x : ℝ} (hx : 0 < x) : 0 ≤ deriv (deriv (multiplicityPolynomial d)) x := by
  rw [multiplicityPolynomial_second_deriv hd hx]
  exact mul_nonneg (multiplicityPolynomial_pos hd hx).le
    (sub_nonneg.mpr (multiplicityMoment_two_le_square hd hx))

/-- For `d ≥ 2` and `x > 0`, bound `|P'''(x)|` by `6P(x)d³/x³`.
Apply the triangle inequality to the exact moment expression, use
`M_k ≤ d/x^k`, and bound `d³ + 3d² + 2d` by `6d³`.
This finite estimate precedes normalization by the discrete multiplicity `m_κ`. -/
theorem multiplicityPolynomial_third_bound {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 < x) :
    |deriv (deriv (deriv (multiplicityPolynomial d))) x| ≤
      6 * multiplicityPolynomial d x * (d : ℝ)^3 / x^3 := by
  have hPolynomialPositive := multiplicityPolynomial_pos hd hx
  obtain ⟨hFirstMomentNonnegative, hFirstMomentBound⟩ := multiplicityMoment_bounds hd 1 hx
  obtain ⟨hSecondMomentNonnegative, hSecondMomentBound⟩ := multiplicityMoment_bounds hd 2 hx
  obtain ⟨hThirdMomentNonnegative, hThirdMomentBound⟩ := multiplicityMoment_bounds hd 3 hx
  simp only [pow_one] at hFirstMomentBound
  -- First bound the absolute moment expression, retaining only nonnegative terms.
  have hMomentTriangleBound : |(multiplicityMoment d 1 x)^3 -
      3 * multiplicityMoment d 1 x * multiplicityMoment d 2 x +
      2 * multiplicityMoment d 3 x| ≤
      (multiplicityMoment d 1 x)^3 +
      3 * multiplicityMoment d 1 x * multiplicityMoment d 2 x +
      2 * multiplicityMoment d 3 x := by
    apply abs_le.mpr
    constructor <;>
      nlinarith only [pow_nonneg hFirstMomentNonnegative 3, hThirdMomentNonnegative,
        mul_nonneg hFirstMomentNonnegative hSecondMomentNonnegative]
  have hFirstMomentCubeBound := pow_le_pow_left₀ hFirstMomentNonnegative hFirstMomentBound 3
  have hMomentProductBound := mul_le_mul hFirstMomentBound hSecondMomentBound
    hSecondMomentNonnegative (by positivity : 0 ≤ (d : ℝ) / x)
  have hDimensionReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hDimensionSquareBound : (d : ℝ)^2 ≤ (d : ℝ)^3 := by
    nlinarith only [mul_nonneg (sq_nonneg (d : ℝ)) (show 0 ≤ (d : ℝ) - 1 by linarith)]
  have hDimensionBound : (d : ℝ) ≤ (d : ℝ)^3 := by
    nlinarith only [hDimensionReal, hDimensionSquareBound]
  have hCoefficientBound : (d : ℝ)^3 + 3 * (d : ℝ)^2 + 2 * d ≤ 6 * (d : ℝ)^3 := by linarith
  -- All three terms now have denominator `x³`; only their dimension coefficients differ.
  have hMomentExpressionBound : |(multiplicityMoment d 1 x)^3 -
      3 * multiplicityMoment d 1 x * multiplicityMoment d 2 x +
      2 * multiplicityMoment d 3 x| ≤ 6 * (d : ℝ)^3 / x^3 := by
    calc
      _ ≤ _ := hMomentTriangleBound
      _ ≤ ((d : ℝ) / x)^3 + 3 * ((d : ℝ) / x) * ((d : ℝ) / x^2) +
          2 * ((d : ℝ) / x^3) := by
        nlinarith only [hFirstMomentCubeBound, hMomentProductBound, hThirdMomentBound]
      _ = ((d : ℝ)^3 + 3 * (d : ℝ)^2 + 2 * d) / x^3 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hCoefficientBound (by positivity)
  rw [multiplicityPolynomial_third_deriv hd hx, abs_mul, abs_of_pos hPolynomialPositive]
  calc
    _ ≤ multiplicityPolynomial d x * (6 * (d : ℝ)^3 / x^3) :=
      mul_le_mul_of_nonneg_left hMomentExpressionBound hPolynomialPositive.le
    _ = _ := by ring

/-- For `d ≥ 2` and `x > 0`, bound `|P''(x)|` by `P(x)d²/x²`.
Nonnegativity removes the absolute value. In `P'' = P(M_1² - M_2)`,
discard the nonnegative second moment and use `M_1² ≤ (d/x)²`. -/
theorem multiplicityPolynomial_second_bound {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 < x) :
    |deriv (deriv (multiplicityPolynomial d)) x| ≤
      multiplicityPolynomial d x * (d : ℝ)^2 / x^2 := by
  have hPolynomialPositive := multiplicityPolynomial_pos hd hx
  obtain ⟨hFirstMomentNonnegative, hFirstMomentDerivative⟩ := multiplicityMoment_bounds hd 1 hx
  have hSecondMomentNonnegative := (multiplicityMoment_bounds hd 2 hx).1
  simp only [pow_one] at hFirstMomentDerivative
  have hFirstMomentSquareBound := pow_le_pow_left₀ hFirstMomentNonnegative hFirstMomentDerivative 2
  rw [abs_of_nonneg (multiplicityPolynomial_second_nonneg hd hx),
    multiplicityPolynomial_second_deriv hd hx]
  calc
    _ ≤ multiplicityPolynomial d x * ((d : ℝ) / x)^2 :=
      mul_le_mul_of_nonneg_left
        (by linarith only [hFirstMomentSquareBound, hSecondMomentNonnegative])
        hPolynomialPositive.le
    _ = _ := by field_simp

end Steklov
