module

public import Steklov.RootFunctions

/-!
# Fixed-point equations and first bounds for the comparison roots

Write `a = rootA s`, `b = rootB s`, and `q = exp (-2s)`.
These are the source's hyperbolic comparison factors, with `a > 1` for
`s > 0` and `0 < b < 1` for `s > 1`.

First rewrite their profile equations as

* `a - 1 = (a + 1) exp (-2sa)`;
* `1 - b = (b + 1) exp (-2sb)`.

These exact identities give `|b - 1| ≤ 2 exp(2) q` for every `s > 1`,
and `|a - 1| ≤ 4q` when `q ≤ 1/2`. For the Dirichlet factor, the
coth-profile bound gives `sb > s - 1`, which controls the exponential.
For the Neumann factor, `a > 1` first gives `a - 1 ≤ (a + 1)q`;
the smallness of `q` then bounds `a` by three.

Finally, when also `8sq ≤ 1/2`, the Neumann gap is at least `q`.
Use the upper gap bound to show `exp (-2s(a - 1)) ≥ 1/2`, then
return to the fixed-point identity.

All constants are independent of dimension. The upper gap bounds supply
the initial control needed by the signed Taylor estimate in `RootTaylor`.
-/

@[expose] public section

namespace Steklov

/-- Rewrite the Neumann profile equation as the exact exponential identity
`a - 1 = (a + 1) exp (-2sa)`. Clear the positive exponential denominator,
cancel the nonzero parameter, and multiply by the reciprocal exponential. -/
lemma rootA_fixed_point {s : ℝ} (hs : 0 < s) :
    rootA s - 1 = (rootA s + 1) * Real.exp (-2 * s * rootA s) := by
  have hProfileEquation := (rootA_spec hs).2
  rw [tanhProfile_eq_exp] at hProfileEquation
  have hDenominatorNonzero : Real.exp (2 * (s * rootA s)) + 1 ≠ 0 := by positivity
  have hClearedEquation := (div_eq_iff hDenominatorNonzero).mp hProfileEquation
  have hExponentialEquation :
      (rootA s - 1) * Real.exp (2 * (s * rootA s)) = rootA s + 1 := by
    apply mul_left_cancel₀ hs.ne'
    nlinarith only [hClearedEquation]
  have hReciprocalExponential :
      Real.exp (-2 * s * rootA s) = (Real.exp (2 * (s * rootA s)))⁻¹ := by
    rw [show -2 * s * rootA s = -(2 * (s * rootA s)) by ring, Real.exp_neg]
  rw [hReciprocalExponential, ← hExponentialEquation]
  field_simp

/-- Rewrite the positive Dirichlet profile equation as
`1 - b = (b + 1) exp (-2sb)`. The positive profile argument makes
`exp (2sb) - 1` nonzero, so the coth denominator can be cleared. -/
lemma rootB_fixed_point {s : ℝ} (hs : 1 < s) :
    1 - rootB s = (rootB s + 1) * Real.exp (-2 * s * rootB s) := by
  have hRootSpec := rootB_spec hs
  have hParameterPositive : 0 < s := by linarith only [hs]
  have hProfileEquation := hRootSpec.2.2
  rw [cothProfile_eq_exp (mul_pos hParameterPositive hRootSpec.1)] at hProfileEquation
  have hDenominatorNonzero : Real.exp (2 * (s * rootB s)) - 1 ≠ 0 := by
    have hExponentialAboveOne := Real.one_lt_exp_iff.mpr
      (mul_pos (by positivity : 0 < 2 * s) hRootSpec.1)
    rw [mul_assoc] at hExponentialAboveOne
    linarith
  have hClearedEquation := (div_eq_iff hDenominatorNonzero).mp hProfileEquation
  have hExponentialEquation :
      (1 - rootB s) * Real.exp (2 * (s * rootB s)) = rootB s + 1 := by
    apply mul_left_cancel₀ hParameterPositive.ne'
    nlinarith only [hClearedEquation]
  have hReciprocalExponential :
      Real.exp (-2 * s * rootB s) = (Real.exp (2 * (s * rootB s)))⁻¹ := by
    rw [show -2 * s * rootB s = -(2 * (s * rootB s)) by ring, Real.exp_neg]
  rw [hReciprocalExponential, ← hExponentialEquation]
  field_simp

/-- For every `s > 1`, the Dirichlet gap satisfies
`|b - 1| ≤ 2 exp(2) exp(-2s)`. The coth-profile estimate bounds `sb`
from below by `s - 1`; the fixed-point identity and `b + 1 ≤ 2` finish. -/
theorem rootB_first_bound {s : ℝ} (hs : 1 < s) :
    |rootB s - 1| ≤ 2 * Real.exp 2 * Real.exp (-2 * s) := by
  have hRootSpec := rootB_spec hs
  have hParameterPositive : 0 < s := by linarith
  have hProfileUpperBound := cothProfile_lt_add_one (mul_pos hParameterPositive hRootSpec.1)
  rw [hRootSpec.2.2] at hProfileUpperBound
  have hExponentUpperBound : -2 * s * rootB s ≤ 2 + (-2 * s) := by
    linarith only [hProfileUpperBound]
  have hExponentialUpperBound := Real.exp_le_exp.mpr hExponentUpperBound
  rw [Real.exp_add] at hExponentialUpperBound
  rw [abs_of_nonpos (by linarith only [hRootSpec.2.1]), neg_sub, rootB_fixed_point hs]
  have hExponentialNonnegative : 0 ≤ Real.exp (-2 * s * rootB s) := (Real.exp_pos _).le
  calc
    (rootB s + 1) * Real.exp (-2 * s * rootB s) ≤
        2 * Real.exp (-2 * s * rootB s) :=
      mul_le_mul_of_nonneg_right (by linarith) hExponentialNonnegative
    _ ≤ _ := by linarith only [hExponentialUpperBound]

/-- If `s > 0` and `exp(-2s) ≤ 1/2`, the Neumann gap is at most
`4 exp(-2s)`. First use the fixed-point equation to bound `a` by three,
then substitute `a + 1 ≤ 4` into the same equation. -/
theorem rootA_first_bound {s : ℝ} (hs : 0 < s) (hq : Real.exp (-2 * s) ≤ 1 / 2) :
    |rootA s - 1| ≤ 4 * Real.exp (-2 * s) := by
  have hRootAboveOne := (rootA_spec hs).1
  have hFixedPoint := rootA_fixed_point hs
  have hExponentialComparison : Real.exp (-2 * s * rootA s) ≤ Real.exp (-2 * s) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [hRootAboveOne, hs]
  have hRootSumNonnegative : 0 ≤ rootA s + 1 := by linarith only [hRootAboveOne]
  have hGapUpperBound := mul_le_mul_of_nonneg_left hExponentialComparison hRootSumNonnegative
  rw [← hFixedPoint] at hGapUpperBound
  have hRootAtMostThree : rootA s ≤ 3 := by
    have hSmallnessBound := mul_le_mul_of_nonneg_left hq hRootSumNonnegative
    linarith only [hGapUpperBound, hSmallnessBound]
  rw [abs_of_nonneg (by linarith only [hRootAboveOne])]
  have hFinalGapBound := mul_le_mul_of_nonneg_right (show rootA s + 1 ≤ 4 by linarith)
    (Real.exp_pos (-2 * s)).le
  linarith only [hGapUpperBound, hFinalGapBound]

/-- Under the two stated smallness conditions, the Neumann gap is at least
`exp(-2s)`. The upper gap bound gives `2s(a - 1) ≤ 1/2`, hence
`exp(-2s(a - 1)) ≥ 1/2`; substitute this into the fixed-point equation. -/
lemma rootA_first_lower {s : ℝ} (hs : 0 < s)
    (hq : Real.exp (-2 * s) ≤ 1 / 2)
    (hsq : 8 * s * Real.exp (-2 * s) ≤ 1 / 2) :
    Real.exp (-2 * s) ≤ rootA s - 1 := by
  have hRootAboveOne := (rootA_spec hs).1
  have hGapUpperBound := rootA_first_bound hs hq
  rw [abs_of_nonneg (by linarith only [hRootAboveOne])] at hGapUpperBound
  have hExponentSmall : 2 * s * (rootA s - 1) ≤ 1 / 2 := by
    have hScaledBound := mul_le_mul_of_nonneg_left hGapUpperBound (show 0 ≤ 2 * s by positivity)
    nlinarith only [hScaledBound, hsq]
  have hExponentialLinearLower := Real.add_one_le_exp (-2 * s * (rootA s - 1))
  have hExponentialAtLeastHalf : 1 / 2 ≤ Real.exp (-2 * s * (rootA s - 1)) := by
    linarith only [hExponentialLinearLower, hExponentSmall]
  have hExponentialSplit : Real.exp (-2 * s * rootA s) =
      Real.exp (-2 * s) * Real.exp (-2 * s * (rootA s - 1)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hFixedPoint := rootA_fixed_point hs
  rw [hExponentialSplit] at hFixedPoint
  have hScaledExponentialLower :=
    mul_le_mul_of_nonneg_left hExponentialAtLeastHalf (Real.exp_pos (-2 * s)).le
  have hFixedPointLowerBound :=
    mul_le_mul_of_nonneg_left hScaledExponentialLower (show 0 ≤ rootA s + 1 by linarith)
  have hGapProductNonnegative :=
    mul_nonneg (show 0 ≤ rootA s - 1 by linarith) (Real.exp_pos (-2 * s)).le
  nlinarith only [hFixedPointLowerBound, hFixedPoint, hGapProductNonnegative]

end Steklov
