module

public import Steklov.ContinuousDegrees

/-!
# An exact centered comparison for the obstructed regime

Write `c = α/2` and `K = κ + c`. The positive Dirichlet continuous
degree has the exact formula `K rootB (Kt) - c`. This file proves
that the Neumann continuous degree is strictly greater than
`K rootA (Kt) - c`, using the same center and profile parameter.

## Turn the branch equation into a strict profile comparison

For the actual Neumann root `x > κ`, set `z = x + c`, `v = zt`,
and `R = z coth v`. The root equation is exactly
`z² + cK = (K + c)R`. Rearranging gives

`(K + c)(z² - KR) = c(z² - K²) > 0`.

The strict sign follows from `c > 0` and `z > K > 0`.
Clearing the positive hyperbolic denominators then gives
`Kt < tanhProfile v`. The reference argument `(Kt) rootA (Kt)`
has profile value `Kt`, so strict profile monotonicity puts it below `v`.
Canceling `t > 0` yields the desired degree bound.

Using the same center for both branches retains the cancellation in
their combined degree comparison. The result is a finite one-sided
estimate without a separate asymptotic approximation error.
-/

@[expose] public section

namespace Steklov

/-- The actual Neumann continuous degree is strictly above
`(κ + α/2) rootA ((κ + α/2)t) - α/2`.
Normalize the exact branch equation at the common center, extract a
strict tanh-profile inequality, and compare with the unique reference root. -/
theorem neumann_continuous_degree_centered_lower {α κ t x : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (ht : 0 < t)
    (hx : κ < x) (hroot : neumann α x t = κ + α) :
    (κ + α / 2) * rootA ((κ + α / 2) * t) - α / 2 < x := by
  let c := α / 2
  let K := κ + c
  let z := x + c
  let v := z * t
  let R := z * Real.cosh v / Real.sinh v
  have hShiftPositive : 0 < c := by
    dsimp [c]
    positivity
  have hCenterPositive : 0 < K := by
    dsimp [K]
    positivity
  have hShiftedDegreePositive : 0 < z := by
    dsimp [z]
    linarith only [hx, hκ, hShiftPositive]
  have hShiftedDegreeAboveCenter : K < z := by
    dsimp [K, z]
    linarith only [hx]
  have hProfileArgumentPositive : 0 < v := mul_pos hShiftedDegreePositive ht
  have hSinhPositive : 0 < Real.sinh v := Real.sinh_pos_iff.mpr hProfileArgumentPositive
  have hCoshPositive : 0 < Real.cosh v := Real.cosh_pos v
  have hShiftedDenominatorPositive := shiftedCoth_pos hα (hκ.trans hx).le ht
  rw [neumann_eq_div_shiftedCoth hα (hκ.trans hx).le ht] at hroot
  have hBranchEquation := (div_eq_iff hShiftedDenominatorPositive.ne').mp hroot
  -- The exact centered identity retains the dimension correction before taking signs.
  have hCenteredEquation : z^2 + c * K = (K + c) * R := by
    dsimp [z, c, K, R, v, shiftedCoth] at *
    linear_combination hBranchEquation
  have hSquareComparison : K^2 < z^2 :=
    (sq_lt_sq₀ hCenterPositive.le hShiftedDegreePositive.le).mpr hShiftedDegreeAboveCenter
  have hGapIdentity : (K + c) * (z^2 - K * R) = c * (z^2 - K^2) := by
    linear_combination K * hCenteredEquation
  have hGapProductPositive : 0 < (K + c) * (z^2 - K * R) := by
    rw [hGapIdentity]
    exact mul_pos hShiftPositive (sub_pos.mpr hSquareComparison)
  -- Clear positive hyperbolic denominators to compare the tanh profile with `Kt`.
  have hProfileProductBelowSquare : K * R < z^2 :=
    sub_pos.mp ((mul_pos_iff_of_pos_left
      (add_pos hCenterPositive hShiftPositive)).mp hGapProductPositive)
  have hHyperbolicComparison : K * Real.cosh v < z * Real.sinh v := by
    have hClearedComparison : K * (z * Real.cosh v) < z^2 * Real.sinh v := by
      apply (div_lt_iff₀ hSinhPositive).mp
      simpa only [R, mul_div_assoc] using hProfileProductBelowSquare
    apply (mul_lt_mul_iff_right₀ hShiftedDegreePositive).mp
    convert hClearedComparison using 1 <;> ring
  have hProfileAboveLevel : K * t < tanhProfile v := by
    unfold tanhProfile
    apply (lt_div_iff₀ hCoshPositive).mpr
    have hScaledHyperbolicComparison := mul_lt_mul_of_pos_right hHyperbolicComparison ht
    dsimp [v]
    nlinarith only [hScaledHyperbolicComparison]
  have hParameterPositive : 0 < K * t := mul_pos hCenterPositive ht
  have hReferenceRootSpec := rootA_spec hParameterPositive
  have hReferenceArgumentPositive : 0 < (K * t) * rootA (K * t) := by
    have hReferenceRootPositive : 0 < rootA (K * t) := by
      linarith only [hReferenceRootSpec.1]
    exact mul_pos hParameterPositive hReferenceRootPositive
  -- The reference argument has profile value `Kt`; the actual one has larger value.
  have hArgumentComparison : (K * t) * rootA (K * t) < v := by
    by_contra hArgumentNotAbove
    have hProfileComparison := tanhProfile_strictMono.monotoneOn
      hProfileArgumentPositive hReferenceArgumentPositive (le_of_not_gt hArgumentNotAbove)
    rw [hReferenceRootSpec.2] at hProfileComparison
    linarith only [hProfileComparison, hProfileAboveLevel]
  have hScaledDegreeComparison : (K * rootA (K * t)) * t < z * t := by
    convert hArgumentComparison using 1
    ring
  have hCenteredDegreeComparison := (mul_lt_mul_iff_left₀ ht).mp hScaledDegreeComparison
  dsimp [K, c, z] at hCenteredDegreeComparison
  linarith only [hCenteredDegreeComparison]

end Steklov
