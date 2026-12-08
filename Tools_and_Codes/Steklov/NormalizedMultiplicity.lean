module

public import Steklov.MultiplicityGrowth

/-!
# The second derivative normalized by the discrete multiplicity

Let `P` be the source's multiplicity polynomial with `d = n - 1 ≥ 2`.
The previous estimates compare `P''/P` with `d(d - 1)/κ²`. Here the
denominator is changed from `P(κ)` to the discrete multiplicity `m_κ`.
For `κ ≥ d`, the resulting estimate is

`|P''(κ)/m_κ - (d - 1)/κ| ≤ 12d²/κ²`.

This gives an explicit, sharper version of the source's second estimate
in `P derivatives`, whose stated remainder is `O(d³/κ²)`.

## Keep the normalization errors separate

At degree `κ`, write `R = P/m_κ`, `S = P'/m_κ`, `N = P''/P`,
`L = P'/P`, and `I = (d - 1)/κ`. The relation `S = R L` gives
the exact error identity

`P''/m_κ - I = R(N - I L) + I(S - 1)`.

The established estimates bound `R` by `2κ/d`, `|S - 1|` by `2d/κ`,
and `|N - I L|` by `5d³/κ³`. The last bound combines the normalized
second-derivative estimate with the logarithmic-slope error.
The two terms in the identity then contribute `10d²/κ²` and `2d²/κ²`.
-/

@[expose] public section

namespace Steklov

/-- For `κ ≥ d ≥ 2`, approximate `P''(κ)/m_κ` by `(d - 1)/κ`
with absolute error at most `12d²/κ²`.
Use the exact normalization identity from the module description to
combine the polynomial ratio, first-derivative error, and the residual
`N - I L`. The constant is independent of dimension and degree. -/
theorem multiplicityPolynomial_second_normalized_error {d κ : ℕ}
    (hd : 2 ≤ d) (hkd : d ≤ κ) :
    |deriv (deriv (multiplicityPolynomial d)) κ / (multiplicity d κ : ℝ) -
      ((d : ℝ) - 1) / κ| ≤ 12 * (d : ℝ)^2 / (κ : ℝ)^2 := by
  have hκ : 1 ≤ κ := by omega
  have hDegreePositive : (0 : ℝ) < κ := by exact_mod_cast (show 0 < κ by omega)
  have hDimensionPositive : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hDimensionReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hDegreeBoundReal : (d : ℝ) ≤ κ := by exact_mod_cast hkd
  have hMultiplicityPositive : (0 : ℝ) < multiplicity d κ := by
    exact_mod_cast multiplicity_pos (by omega : 1 ≤ d) κ
  have hPolynomialPositive := multiplicityPolynomial_pos hd hDegreePositive
  -- Ratios at the fixed degree: `S = R * L`, while `I` is the desired leading term.
  let R := multiplicityPolynomial d κ / (multiplicity d κ : ℝ)
  let S := deriv (multiplicityPolynomial d) κ / (multiplicity d κ : ℝ)
  let N := deriv (deriv (multiplicityPolynomial d)) κ / multiplicityPolynomial d κ
  let L := multiplicityLogSlope d κ
  let I := ((d : ℝ) - 1) / κ
  have hPolynomialRatioNonnegative : 0 ≤ R := by
    dsimp [R]
    positivity
  have hTargetNonnegative : 0 ≤ I := by
    dsimp [I]
    apply div_nonneg _ hDegreePositive.le
    linarith only [hDimensionReal]
  have hTargetBound : I ≤ (d : ℝ) / κ := by
    apply (div_le_div_iff_of_pos_right hDegreePositive).2
    linarith
  -- The count ratio and the first normalized derivative both simplify when `d ≤ κ`.
  have hPolynomialRatioBound : R ≤ 2 * (κ : ℝ) / d := by
    calc
      R ≤ (multiplicityPolynomial d ((κ : ℝ) + 1)) / (multiplicity d κ : ℝ) := by
        apply div_le_div_of_nonneg_right _ hMultiplicityPositive.le
        exact multiplicityPolynomial_monotoneOn hd hDegreePositive.le
          (show 0 ≤ (κ : ℝ) + 1 by linarith) (by linarith)
      _ = (cumulative d κ : ℝ) / multiplicity d κ := by rw [multiplicityPolynomial_nat hd]
      _ ≤ ((κ : ℝ) + d) / d := cumulative_div_multiplicity_le hd hκ
      _ ≤ _ := by
        apply (div_le_div_iff_of_pos_right hDimensionPositive).2
        linarith only [hDegreeBoundReal]
  have hFirstDerivativeError : |S - 1| ≤ 2 * (d : ℝ) / κ := by
    calc
      _ ≤ (d : ℝ) * ((κ : ℝ) + d) / (κ : ℝ)^2 :=
        multiplicityPolynomial_first_normalized_error hd hκ
      _ ≤ (d : ℝ) * (2 * κ) / (κ : ℝ)^2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hDimensionPositive.le) (sq_nonneg _)
      _ = _ := by field_simp
  have hLogSlopeError := multiplicityLogSlope_error hd hDegreePositive
  change 0 ≤ (d : ℝ) / κ - L ∧ (d : ℝ) / κ - L ≤ (d : ℝ)^2 / (κ : ℝ)^2 at hLogSlopeError
  have hSecondDerivativeError := multiplicityPolynomial_second_error hd hDegreePositive
  change |N - (d : ℝ) * ((d : ℝ) - 1) / (κ : ℝ)^2| ≤
    4 * (d : ℝ)^3 / (κ : ℝ)^3 at hSecondDerivativeError
  have hLogSlopeCorrection : I * ((d : ℝ) / κ - L) ≤ (d : ℝ)^3 / (κ : ℝ)^3 := by
    calc
      _ ≤ ((d : ℝ) / κ) * ((d : ℝ)^2 / (κ : ℝ)^2) :=
        mul_le_mul hTargetBound hLogSlopeError.2 hLogSlopeError.1 (by positivity)
      _ = _ := by field_simp
  have hResidualBound : |N - I * L| ≤ 5 * (d : ℝ)^3 / (κ : ℝ)^3 := by
    have hResidualDecomposition :
        N - I * L = (N - (d : ℝ) * ((d : ℝ) - 1) / (κ : ℝ)^2) +
          I * ((d : ℝ) / κ - L) := by
      dsimp [I]
      field_simp
      ring
    rw [hResidualDecomposition]
    have hTriangleBound := abs_add_le (N - (d : ℝ) * ((d : ℝ) - 1) / (κ : ℝ)^2)
      (I * ((d : ℝ) / κ - L))
    rw [abs_of_nonneg (mul_nonneg hTargetNonnegative hLogSlopeError.1)] at hTriangleBound
    simp only [div_eq_mul_inv] at hTriangleBound hSecondDerivativeError hLogSlopeCorrection ⊢
    linarith only [hTriangleBound, hSecondDerivativeError, hLogSlopeCorrection]
  -- The derivative identity `P' = P * L` makes the middle terms cancel exactly.
  have hNormalizationIdentity :
      deriv (deriv (multiplicityPolynomial d)) κ / (multiplicity d κ : ℝ) - I =
      R * (N - I * L) + I * (S - 1) := by
    dsimp [R, N, L, S]
    rw [multiplicityPolynomial_deriv hd hDegreePositive]
    field_simp
    ring
  change |deriv (deriv (multiplicityPolynomial d)) κ / (multiplicity d κ : ℝ) - I| ≤ _
  rw [hNormalizationIdentity]
  calc
    _ ≤ |R * (N - I * L)| + |I * (S - 1)| := abs_add_le _ _
    _ = R * |N - I * L| + I * |S - 1| := by
      rw [abs_mul, abs_of_nonneg hPolynomialRatioNonnegative,
        abs_mul, abs_of_nonneg hTargetNonnegative]
    _ ≤ (2 * (κ : ℝ) / d) * (5 * (d : ℝ)^3 / (κ : ℝ)^3) +
        ((d : ℝ) / κ) * (2 * (d : ℝ) / κ) :=
      add_le_add (mul_le_mul hPolynomialRatioBound hResidualBound (abs_nonneg _) (by positivity))
        (mul_le_mul hTargetBound hFirstDerivativeError (abs_nonneg _) (by positivity))
    _ = _ := by
      field_simp
      ring

end Steklov
