module

public import Steklov.MultiplicityTaylor
public import Steklov.LowerTaylor

/-!
# Derivative and curvature bounds for the intermediate obstruction

Let `P` be the source's multiplicity polynomial with `d = n - 1`.
The first lemma bounds `P'` between zero and `P(κ)d/κ` at positive `κ`.

For `d ≥ 4` and `κ ≥ 16d`, the second lemma gives a common positive
lower bound for the second derivative on `[κ, 2κ]`:

`P''(x) ≥ P(κ)d²/(16κ²)`.

Use the normalized estimate for `P''/P`: its leading coefficient is
at least `3d²/4`, and its error is at most `d²/(4x²)` in this range.
Retain the coarse lower bound `d²/(4x²)`, multiply by `P(x)`, and
use `P(x) ≥ P(κ)` and `x ≤ 2κ` to make the bound uniform.

The last lemma uses nonnegative second derivative to put the graph above
its tangent line at any positive base point, for either direction of
increment. Later pair-gain arguments use the positive curvature bound
above the center and the tangent bound on the other side.
-/

@[expose] public section

namespace Steklov

open Set

/-- At positive real degree `κ`, the polynomial derivative satisfies
`0 ≤ P'(κ) ≤ P(κ)d/κ` for `d ≥ 2`. Rewrite `P' = P M_1` and multiply
the known first-moment bounds by the positive polynomial value. -/
lemma multiplicityPolynomial_first_bounds {d : ℕ} (hd : 2 ≤ d) {κ : ℝ} (hk : 0 < κ) :
    0 ≤ deriv (multiplicityPolynomial d) κ ∧
      deriv (multiplicityPolynomial d) κ ≤ multiplicityPolynomial d κ * d / κ := by
  have hPolynomialPositive := multiplicityPolynomial_pos hd hk
  obtain ⟨hMomentNonnegative, hMomentBound⟩ := multiplicityMoment_bounds hd 1 hk
  rw [multiplicityPolynomial_deriv hd hk, ← multiplicityMoment_one hd hk]
  simp only [pow_one] at hMomentBound
  constructor
  · exact mul_nonneg hPolynomialPositive.le hMomentNonnegative
  · simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hMomentBound hPolynomialPositive.le

/-- For `d ≥ 4`, `κ ≥ 16d`, and `x ∈ [κ, 2κ]`, the second derivative
is at least `P(κ)d²/(16κ²)`. The normalized leading term dominates
its explicit error; monotonicity of `P` and the upper bound on `x`
then give a common lower bound over this interval. -/
lemma multiplicityPolynomial_upper_interval_curvature {d : ℕ} (hd : 4 ≤ d)
    {κ x : ℝ} (hk : 0 < κ) (hkd : 16 * (d : ℝ) ≤ κ) (hx : x ∈ Icc κ (2 * κ)) :
    multiplicityPolynomial d κ * (d : ℝ) ^ 2 / (16 * κ ^ 2) ≤
      deriv (deriv (multiplicityPolynomial d)) x := by
  have hDimensionAtLeastTwo : 2 ≤ d := by omega
  have hDimensionReal : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hPointPositive : 0 < x := hk.trans_le hx.1
  have hPolynomialPositive := multiplicityPolynomial_pos hDimensionAtLeastTwo hPointPositive
  have hCenterPolynomialPositive := multiplicityPolynomial_pos hDimensionAtLeastTwo hk
  have hPolynomialComparison :=
    multiplicityPolynomial_monotoneOn hDimensionAtLeastTwo hk.le hPointPositive.le hx.1
  have hNormalizedErrorLower :=
    (abs_le.mp (multiplicityPolynomial_second_error hDimensionAtLeastTwo hPointPositive)).1
  -- The dimension lower bound controls the leading term; the degree controls its error.
  have hLeadingCoefficientBound : (3 / 4 : ℝ) * (d : ℝ) ^ 2 ≤ (d : ℝ) * ((d : ℝ) - 1) := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg d) (show 0 ≤ (d : ℝ) - 4 by linarith)]
  have hLeadingTermBound := div_le_div_of_nonneg_right hLeadingCoefficientBound (sq_nonneg x)
  have hRelativeDimensionBound : 4 * (d : ℝ) / x ≤ 1 / 4 := by
    apply (div_le_iff₀ hPointPositive).mpr
    linarith only [hkd, hx.1]
  have hRemainderBound : 4 * (d : ℝ) ^ 3 / x ^ 3 ≤ (1 / 4) * ((d : ℝ) ^ 2 / x ^ 2) := by
    have hScaledRelativeDimension := mul_le_mul_of_nonneg_left hRelativeDimensionBound
      (show 0 ≤ (d : ℝ) ^ 2 / x ^ 2 by positivity)
    convert hScaledRelativeDimension using 1 <;> field_simp
  have hNormalizedCurvature : (d : ℝ) ^ 2 / (4 * x ^ 2) ≤
      deriv (deriv (multiplicityPolynomial d)) x / multiplicityPolynomial d x := by
    have hQuarterScaleIdentity :
        (d : ℝ) ^ 2 / (4 * x ^ 2) = (1 / 4) * ((d : ℝ) ^ 2 / x ^ 2) := by ring
    rw [hQuarterScaleIdentity]
    have hLeadingTermScaledBound : (3 / 4) * ((d : ℝ) ^ 2 / x ^ 2) ≤
        (d : ℝ) * ((d : ℝ) - 1) / x ^ 2 := by
      simpa only [mul_div_assoc] using hLeadingTermBound
    linarith only [hNormalizedErrorLower, hRemainderBound, hLeadingTermScaledBound,
      show 0 ≤ (d : ℝ) ^ 2 / x ^ 2 by positivity]
  -- Undo normalization and replace the moving value and denominator by fixed bounds.
  have hPointwiseCurvature := (le_div_iff₀ hPolynomialPositive).mp hNormalizedCurvature
  have hDenominatorComparison : 4 * x ^ 2 ≤ 16 * κ ^ 2 := by
    have hSquareUpperBound := pow_le_pow_left₀ hPointPositive.le hx.2 2
    nlinarith only [hSquareUpperBound]
  calc
    multiplicityPolynomial d κ * (d : ℝ) ^ 2 / (16 * κ ^ 2) ≤
        multiplicityPolynomial d κ * (d : ℝ) ^ 2 / (4 * x ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hDenominatorComparison
    _ ≤ multiplicityPolynomial d x * (d : ℝ) ^ 2 / (4 * x ^ 2) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hPolynomialComparison (sq_nonneg _)) (by positivity)
    _ = ((d : ℝ) ^ 2 / (4 * x ^ 2)) * multiplicityPolynomial d x := by ring
    _ ≤ _ := hPointwiseCurvature

/-- At positive real base and evaluation points, `P(x)` is at least its
tangent value `P(κ) + (x - κ)P'(κ)`. The joining interval stays positive,
where the second derivative is nonnegative. Apply `linear_taylor_lower`
with curvature bound zero. -/
lemma multiplicityPolynomial_tangent_lower {d : ℕ} (hd : 2 ≤ d) {κ x : ℝ}
    (hk : 0 < κ) (hx : 0 < x) :
    multiplicityPolynomial d κ + (x - κ) * deriv (multiplicityPolynomial d) κ ≤
      multiplicityPolynomial d x := by
  have hJoiningIntervalPositive (y : ℝ) (hy : y ∈ uIcc κ x) : 0 < y := by
    rcases le_total κ x with hForward | hBackward
    · rw [uIcc_of_le hForward] at hy
      exact hk.trans_le hy.1
    · rw [uIcc_of_ge hBackward] at hy
      exact hx.trans_le hy.1
  have hTangentBound := linear_taylor_lower (B := 0)
    ((multiplicityPolynomial_contDiff d).of_le (by simp)) (fun y hy =>
      multiplicityPolynomial_second_nonneg hd (hJoiningIntervalPositive y hy))
  simpa only [mul_zero, add_zero] using hTangentBound

end Steklov
