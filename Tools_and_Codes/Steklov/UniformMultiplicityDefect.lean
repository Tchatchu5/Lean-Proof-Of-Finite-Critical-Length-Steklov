module

public import Steklov.NormalizedMultiplicity

/-!
# A finite uniform expansion and sign test for the multiplicity defect

Write `F` for the source's integer defect `F_n(κ, a)`, `P` for its
interpolation polynomial, and `m_κ` for the discrete multiplicity.
Here `d = n - 1 ≥ 2`. This file proves the explicit inequality

`|F/m_κ + 1 - (d - 1)a²/κ| ≤ 4d(a + 1)/κ + 80d²(a + 1)³/κ²`.

It is the finite estimate behind equation `F expansion`. Later limit
arguments show that this error is `o(1/d)` in the required ranges.

## Control the normalized Taylor remainder first

Assume `κ ≥ d`, `a ≥ 1`, `2(a + 1) ≤ κ`, and
`d(a - 1)/(κ + 1) ≤ log 2`. On the Taylor interval
`[l, u] = [κ - a - 1, κ + a]`, the lower endpoint is at least `κ/2`.
The growth condition gives `P(u) ≤ 2P(κ + 1)`, and the cumulative
ratio estimate then gives `P(u)/m_κ ≤ 4κ/d`. These comparisons bound
the normalized cubic remainder coefficient by `32d²/κ²`.

## Then replace derivatives by their leading terms

Use `P'/m_κ ≈ 1` and `P''/m_κ ≈ (d - 1)/κ`. An exact identity
splits the total error into the Taylor remainder, the first-derivative
error, the weighted second-derivative error, and the offset correction
from `a² + a + 1/2`. Collecting their bounds gives the constants `4` and `80`.

Finally, if the explicit error is less than the negative leading margin
`1 - (d - 1)a²/κ`, the integer defect is strictly negative.
Neither an asymptotic expansion nor a defect sign is assumed here.
-/

@[expose] public section

namespace Steklov

/-- Divide the two-shift Taylor error by `m_κ` and bound it by
`(32d²/κ²)(a³ + (a + 1)³)`.
The range keeps the lower endpoint at least `κ/2`; the smallness
condition bounds `P(κ + a)` by `2P(κ + 1)`. Combine these with
the cumulative-to-multiplicity ratio before dividing the Taylor estimate. -/
lemma crossingMultiplicityDefect_normalized_taylor {d κ a : ℕ}
    (hd : 2 ≤ d) (hkd : d ≤ κ) (ha : 1 ≤ a) (hhalf : 2 * (a + 1) ≤ κ)
    (hsmall : (d : ℝ) * ((a : ℝ) - 1) / ((κ : ℝ) + 1) ≤ Real.log 2) :
    |((crossingMultiplicityDefect d κ a : ℤ) : ℝ) / (multiplicity d κ : ℝ) +
      deriv (multiplicityPolynomial d) κ / (multiplicity d κ : ℝ) -
      ((a : ℝ) ^ 2 + a + 1 / 2) *
        (deriv (deriv (multiplicityPolynomial d)) κ / (multiplicity d κ : ℝ))| ≤
      (32 * (d : ℝ) ^ 2 / (κ : ℝ) ^ 2) * ((a : ℝ) ^ 3 + ((a : ℝ) + 1) ^ 3) := by
  have hκ : 3 ≤ κ := by omega
  have haκ : a ≤ κ - 2 := by omega
  have hDegreePositive : (0 : ℝ) < κ := by exact_mod_cast (show 0 < κ by omega)
  have hDimensionPositive : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hDegreeBoundReal : (d : ℝ) ≤ κ := by exact_mod_cast hkd
  have hOffsetPositiveReal : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hMultiplicityPositive : (0 : ℝ) < multiplicity d κ := by
    exact_mod_cast multiplicity_pos (by omega : 1 ≤ d) κ
  have hIntervalRangeReal : (2 : ℝ) * ((a : ℝ) + 1) ≤ κ := by exact_mod_cast hhalf
  let l := (κ : ℝ) - a - 1
  let u := (κ : ℝ) + a
  let C := multiplicityPolynomial d u * (d : ℝ) ^ 3 / l^3
  -- The lower endpoint controls reciprocal powers; the upper value controls `P`.
  have hLowerEndpointBound : (κ : ℝ) / 2 ≤ l := by
    dsimp [l]
    linarith only [hIntervalRangeReal]
  have hLowerPositive : 0 < l := lt_of_lt_of_le (by positivity) hLowerEndpointBound
  have hUpperGrowthBound := multiplicityPolynomial_growth_two hd
    (show (0 : ℝ) < (κ : ℝ) + 1 by linarith)
    (show (κ : ℝ) + 1 ≤ u by
      dsimp [u]
      linarith only [hOffsetPositiveReal]) (by
      have hGrowthIncrement : u - ((κ : ℝ) + 1) = (a : ℝ) - 1 := by
        dsimp [u]
        ring
      rwa [hGrowthIncrement])
  have hPolynomialRatioBound :
      multiplicityPolynomial d u / (multiplicity d κ : ℝ) ≤ 4 * (κ : ℝ) / d := by
    calc
      _ ≤ (2 * multiplicityPolynomial d ((κ : ℝ) + 1)) / (multiplicity d κ : ℝ) :=
        div_le_div_of_nonneg_right hUpperGrowthBound hMultiplicityPositive.le
      _ = 2 * ((cumulative d κ : ℝ) / multiplicity d κ) := by
        rw [multiplicityPolynomial_nat hd]
        ring
      _ ≤ 2 * (((κ : ℝ) + d) / d) :=
        mul_le_mul_of_nonneg_left (cumulative_div_multiplicity_le hd (by omega)) (by norm_num)
      _ ≤ _ := by
        rw [show 2 * (((κ : ℝ) + d) / d) = (2 * ((κ : ℝ) + d)) / d by ring]
        apply (div_le_div_iff_of_pos_right hDimensionPositive).2
        linarith
  have hRemainderCoefficientBound :
      C / (multiplicity d κ : ℝ) ≤ 32 * (d : ℝ) ^ 2 / (κ : ℝ) ^ 2 := by
    calc
      _ = (multiplicityPolynomial d u / (multiplicity d κ : ℝ)) * (d : ℝ) ^ 3 / l^3 := by
        dsimp [C]
        ring
      _ ≤ (4 * (κ : ℝ) / d) * (d : ℝ) ^ 3 / l^3 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hPolynomialRatioBound (by positivity))
          (by positivity)
      _ ≤ (4 * (κ : ℝ) / d) * (d : ℝ) ^ 3 / ((κ : ℝ) / 2) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) hLowerEndpointBound 3)
      _ = _ := by
        field_simp
        ring
  -- Apply these interval comparisons to the already proved unnormalized Taylor error.
  have hTaylorError := crossingMultiplicityDefect_taylor_error hd hκ haκ
  change |((crossingMultiplicityDefect d κ a : ℤ) : ℝ) +
      deriv (multiplicityPolynomial d) κ -
      ((a : ℝ) ^ 2 + a + 1 / 2) * deriv (deriv (multiplicityPolynomial d)) κ| ≤
      C * ((a : ℝ) ^ 3 + ((a : ℝ) + 1) ^ 3) at hTaylorError
  have hNormalizationIdentity :
      ((crossingMultiplicityDefect d κ a : ℤ) : ℝ) / (multiplicity d κ : ℝ) +
      deriv (multiplicityPolynomial d) κ / (multiplicity d κ : ℝ) -
      ((a : ℝ) ^ 2 + a + 1 / 2) *
        (deriv (deriv (multiplicityPolynomial d)) κ / (multiplicity d κ : ℝ)) =
      (((crossingMultiplicityDefect d κ a : ℤ) : ℝ) +
        deriv (multiplicityPolynomial d) κ -
        ((a : ℝ) ^ 2 + a + 1 / 2) * deriv (deriv (multiplicityPolynomial d)) κ) /
        (multiplicity d κ : ℝ) := by ring
  rw [hNormalizationIdentity, abs_div, abs_of_pos hMultiplicityPositive]
  calc
    _ ≤ (C * ((a : ℝ) ^ 3 + ((a : ℝ) + 1) ^ 3)) / (multiplicity d κ : ℝ) :=
      div_le_div_of_nonneg_right hTaylorError hMultiplicityPositive.le
    _ = (C / (multiplicity d κ : ℝ)) * ((a : ℝ) ^ 3 + ((a : ℝ) + 1) ^ 3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hRemainderCoefficientBound (by positivity)

/-- Approximate `F_n/m_κ` by `-1 + (d - 1)a²/κ`, with error at most
`4d(a + 1)/κ + 80d²(a + 1)³/κ²` throughout the stated finite range.
Combine the normalized Taylor remainder with both derivative estimates
and the remaining offset correction. The constants do not depend on
dimension; decay of this bound is proved separately in the later limit arguments. -/
theorem crossingMultiplicityDefect_uniform_error {d κ a : ℕ}
    (hd : 2 ≤ d) (hkd : d ≤ κ) (ha : 1 ≤ a) (hhalf : 2 * (a + 1) ≤ κ)
    (hsmall : (d : ℝ) * ((a : ℝ) - 1) / ((κ : ℝ) + 1) ≤ Real.log 2) :
    |((crossingMultiplicityDefect d κ a : ℤ) : ℝ) / (multiplicity d κ : ℝ) + 1 -
      ((d : ℝ) - 1) * (a : ℝ) ^ 2 / κ| ≤
      4 * d * ((a : ℝ) + 1) / κ + 80 * (d : ℝ) ^ 2 * ((a : ℝ) + 1) ^ 3 / (κ : ℝ) ^ 2 := by
  have hκ : 1 ≤ κ := by omega
  have hDegreePositive : (0 : ℝ) < κ := by exact_mod_cast (show 0 < κ by omega)
  have hDimensionPositive : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hDimensionReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hDegreeBoundReal : (d : ℝ) ≤ κ := by exact_mod_cast hkd
  have hOffsetNonnegative : (0 : ℝ) ≤ a := by positivity
  -- `S` and `D` are normalized derivatives; `I` is the leading second derivative.
  let S := deriv (multiplicityPolynomial d) κ / (multiplicity d κ : ℝ)
  let D := deriv (deriv (multiplicityPolynomial d)) κ / (multiplicity d κ : ℝ)
  let I := ((d : ℝ) - 1) / κ
  let q := (a : ℝ) ^ 2 + a + 1 / 2
  -- The two error scales are `b = d/κ` and `e = d²/κ²`.
  let b := (d : ℝ) / κ
  let e := (d : ℝ) ^ 2 / (κ : ℝ) ^ 2
  let T := ((crossingMultiplicityDefect d κ a : ℤ) : ℝ) / (multiplicity d κ : ℝ) + S - q * D
  have hLinearScaleNonnegative : 0 ≤ b := by
    dsimp [b]
    positivity
  have hQuadraticScaleNonnegative : 0 ≤ e := by
    dsimp [e]
    positivity
  have hTaylorWeightNonnegative : 0 ≤ q := by
    dsimp [q]
    positivity
  have hTargetNonnegative : 0 ≤ I := by
    dsimp [I]
    apply div_nonneg _ hDegreePositive.le
    linarith only [hDimensionReal]
  have hTargetBound : I ≤ b := by
    apply (div_le_div_iff_of_pos_right hDegreePositive).2
    linarith
  -- Bound each analytic contribution before assembling the exact error identity.
  have hTaylorError : |T| ≤ 32 * e * ((a : ℝ) ^ 3 + ((a : ℝ) + 1) ^ 3) := by
    have hNormalizedTaylor := crossingMultiplicityDefect_normalized_taylor hd hkd ha hhalf hsmall
    dsimp [T, S, q, D, e]
    convert hNormalizedTaylor using 1
    ring
  have hFirstDerivativeError : |1 - S| ≤ 2 * b := by
    rw [abs_sub_comm]
    calc
      _ ≤ (d : ℝ) * ((κ : ℝ) + d) / (κ : ℝ) ^ 2 :=
        multiplicityPolynomial_first_normalized_error hd hκ
      _ ≤ (d : ℝ) * (2 * κ) / (κ : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hDimensionPositive.le) (sq_nonneg _)
      _ = _ := by
        dsimp [b]
        field_simp
  have hSecondDerivativeError : |D - I| ≤ 12 * e := by
    have hNormalizedSecond := multiplicityPolynomial_second_normalized_error hd hkd
    dsimp [D, I, e]
    convert hNormalizedSecond using 1
    ring
  have hWeightedDerivativeError : |q * (D - I)| ≤ q * (12 * e) := by
    rw [abs_mul, abs_of_nonneg hTaylorWeightNonnegative]
    exact mul_le_mul_of_nonneg_left hSecondDerivativeError hTaylorWeightNonnegative
  have hOffsetCorrection : |((a : ℝ) + 1 / 2) * I| ≤ ((a : ℝ) + 1 / 2) * b := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hTargetBound (by positivity)
  -- These four terms account exactly for the error relative to the leading expression.
  have hErrorDecomposition :
      ((crossingMultiplicityDefect d κ a : ℤ) : ℝ) / (multiplicity d κ : ℝ) + 1 -
      ((d : ℝ) - 1) * (a : ℝ) ^ 2 / κ =
      ((T + (1 - S)) + q * (D - I)) + ((a : ℝ) + 1 / 2) * I := by
    dsimp [T, q, I]
    ring
  rw [hErrorDecomposition]
  have hTriangleBound : |((T + (1 - S)) + q * (D - I)) + ((a : ℝ) + 1 / 2) * I| ≤
      |T| + |1 - S| + |q * (D - I)| + |((a : ℝ) + 1 / 2) * I| := by
    have hTaylorAndFirst := abs_add_le T (1 - S)
    have hAddSecond := abs_add_le (T + (1 - S)) (q * (D - I))
    have hAddOffset := abs_add_le ((T + (1 - S)) + q * (D - I))
      (((a : ℝ) + 1 / 2) * I)
    linarith only [hTaylorAndFirst, hAddSecond, hAddOffset]
  -- Collect cubic contributions at scale `e` and linear contributions at scale `b`.
  have hCubicCoefficientBound : 32 * ((a : ℝ) ^ 3 + ((a : ℝ) + 1) ^ 3) + 12 * q ≤
      80 * ((a : ℝ) + 1) ^ 3 := by
    dsimp [q]
    nlinarith only [hOffsetNonnegative, pow_nonneg hOffsetNonnegative 3, sq_nonneg (a : ℝ)]
  have hLinearCoefficientBound : 2 + ((a : ℝ) + 1 / 2) ≤ 4 * ((a : ℝ) + 1) := by linarith
  calc
    _ ≤ _ := hTriangleBound
    _ ≤ 32 * e * ((a : ℝ) ^ 3 + ((a : ℝ) + 1) ^ 3) + 2 * b + q * (12 * e) +
        ((a : ℝ) + 1 / 2) * b := by
      linarith only [hTaylorError, hFirstDerivativeError,
        hWeightedDerivativeError, hOffsetCorrection]
    _ = (2 + ((a : ℝ) + 1 / 2)) * b +
        (32 * ((a : ℝ) ^ 3 + ((a : ℝ) + 1) ^ 3) + 12 * q) * e := by ring
    _ ≤ (4 * ((a : ℝ) + 1)) * b + (80 * ((a : ℝ) + 1) ^ 3) * e :=
      add_le_add (mul_le_mul_of_nonneg_right hLinearCoefficientBound hLinearScaleNonnegative)
        (mul_le_mul_of_nonneg_right hCubicCoefficientBound hQuadraticScaleNonnegative)
    _ = _ := by
      dsimp [b, e]
      ring

/-- If the explicit error is strictly smaller than
`1 - (d - 1)a²/κ`, then the integer defect is negative.
The uniform estimate first gives negativity after division by `m_κ`;
its positivity and the order-preserving cast to ℝ then give the integer sign. -/
theorem crossingMultiplicityDefect_neg_of_error {d κ a : ℕ}
    (hd : 2 ≤ d) (hkd : d ≤ κ) (ha : 1 ≤ a) (hhalf : 2 * (a + 1) ≤ κ)
    (hsmall : (d : ℝ) * ((a : ℝ) - 1) / ((κ : ℝ) + 1) ≤ Real.log 2)
    (hmargin : 4 * d * ((a : ℝ) + 1) / κ +
      80 * (d : ℝ) ^ 2 * ((a : ℝ) + 1) ^ 3 / (κ : ℝ) ^ 2 <
      1 - ((d : ℝ) - 1) * (a : ℝ) ^ 2 / κ) :
    crossingMultiplicityDefect d κ a < 0 := by
  have hUniformError := crossingMultiplicityDefect_uniform_error hd hkd ha hhalf hsmall
  have hUpperErrorBound := (le_abs_self _).trans hUniformError
  have hMultiplicityPositive : (0 : ℝ) < multiplicity d κ := by
    exact_mod_cast multiplicity_pos (by omega : 1 ≤ d) κ
  have hNormalizedNegative : ((crossingMultiplicityDefect d κ a : ℤ) : ℝ) /
      (multiplicity d κ : ℝ) < 0 := by linarith only [hUpperErrorBound, hmargin]
  have hDefectNegativeReal : ((crossingMultiplicityDefect d κ a : ℤ) : ℝ) < 0 := by
    have hNumeratorNegative := (div_lt_iff₀ hMultiplicityPositive).mp hNormalizedNegative
    simpa only [zero_mul] using hNumeratorNegative
  exact_mod_cast hDefectNegativeReal

end Steklov
