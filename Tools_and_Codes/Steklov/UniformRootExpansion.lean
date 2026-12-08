module

public import Steklov.RootTaylor

/-!
# Uniform quadratic expansions of the comparison roots

For `s > 1`, put `q = exp (-2s)` and `B = 2 exp(2) + 4`.
This single numerical constant dominates both first gap bounds from
`ComparisonRootBounds`. Under the explicit conditions `Bq ≤ 1` and
`2sBq ≤ 1`, specialize `signed_root_second_order` to obtain

* `rootA s = 1 + 2q + (2 - 8s)q² + errorA`;
* `rootB s = 1 - 2q + (2 - 8s)q² + errorB`.

Each absolute error is at most `M(1 + s)²q³`, where
`M = 52B + 14B²`. These are finite inequalities with absolute constants.
The next file, `RootExpansionRange`, proves that the smallness conditions
hold uniformly on the source's growing range `s ≥ (log d)/2 - A`.

The final theorem adds the two expansions. The opposite linear terms
cancel, leaving the common quadratic contribution `(4 - 16s)q²`
and an error at most `2M(1 + s)²q³`. This cancellation is essential
for the late-time estimate of the sum of continuous degrees.
-/

@[expose] public section

namespace Steklov

/-- A fixed numerical bound dominating the Neumann constant `4` and the
Dirichlet constant `2 exp(2)`. It is independent of `s` and dimension. -/
noncomputable def rootErrorConstant : ℝ := 2 * Real.exp 2 + 4

/-- The common gap constant is at least four, by positivity of the exponential. -/
lemma rootErrorConstant_ge_four : 4 ≤ rootErrorConstant := by
  dsimp [rootErrorConstant]
  linarith only [Real.exp_pos 2]

/-- The common condition `B exp(-2s) ≤ 1` implies `exp(-2s) ≤ 1/2`,
as required by the Neumann first bound. Use `B ≥ 4` and positivity;
no separate assumption on `s` is needed for this implication. -/
lemma comparison_root_smallness {s : ℝ}
    (hq : rootErrorConstant * Real.exp (-2 * s) ≤ 1) :
    Real.exp (-2 * s) ≤ 1 / 2 := by
  have hConstantComparison := mul_le_mul_of_nonneg_right rootErrorConstant_ge_four
    (Real.exp_pos (-2 * s)).le
  linarith only [hConstantComparison, hq]

/-- The Neumann comparison root has linear term `2q` and quadratic term
`(2 - 8s)q²`, with the stated cubic error. Bound its gap by the common
constant, factor its exponential at one, and use the signed estimate with `ε = 1`. -/
theorem rootA_uniform_expansion {s : ℝ} (hs : 1 < s)
    (hq : rootErrorConstant * Real.exp (-2 * s) ≤ 1)
    (hsq : 2 * s * (rootErrorConstant * Real.exp (-2 * s)) ≤ 1) :
    |rootA s - 1 - 2 * Real.exp (-2 * s) - (2 - 8 * s) * (Real.exp (-2 * s))^2| ≤
      (52 * rootErrorConstant + 14 * rootErrorConstant^2) *
        (1 + s)^2 * (Real.exp (-2 * s))^3 := by
  have hParameterPositive : 0 < s := by linarith only [hs]
  have hGapBound : |rootA s - 1| ≤ rootErrorConstant * Real.exp (-2 * s) :=
    (rootA_first_bound hParameterPositive (comparison_root_smallness hq)).trans
      (mul_le_mul_of_nonneg_right rootErrorConstant_ge_four (Real.exp_pos _).le)
  -- Factor out `q`; the remaining exponential depends only on the gap from one.
  have hExponentialSplit : Real.exp (-2 * s * rootA s) =
      Real.exp (-2 * s) * Real.exp (-2 * s * (rootA s - 1)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hFixedPoint := rootA_fixed_point hParameterPositive
  rw [hExponentialSplit] at hFixedPoint
  have hSignedRootEquation : rootA s - 1 = (1 : ℝ) * (2 + (rootA s - 1)) *
      Real.exp (-2 * s) * Real.exp (-2 * s * (rootA s - 1)) := by
    linear_combination hFixedPoint
  simpa only [mul_one] using signed_root_second_order hParameterPositive.le (Real.exp_pos _).le
    (by linarith only [rootErrorConstant_ge_four]) (by norm_num : |(1 : ℝ)| = 1)
    hGapBound hq hsq hSignedRootEquation

/-- The Dirichlet comparison root has linear term `-2q` and the same
quadratic term `(2 - 8s)q²`. Its fixed-point equation gives the signed
estimate with `ε = -1`, under the same smallness conditions and error constant. -/
theorem rootB_uniform_expansion {s : ℝ} (hs : 1 < s)
    (hq : rootErrorConstant * Real.exp (-2 * s) ≤ 1)
    (hsq : 2 * s * (rootErrorConstant * Real.exp (-2 * s)) ≤ 1) :
    |rootB s - 1 + 2 * Real.exp (-2 * s) - (2 - 8 * s) * (Real.exp (-2 * s))^2| ≤
      (52 * rootErrorConstant + 14 * rootErrorConstant^2) *
        (1 + s)^2 * (Real.exp (-2 * s))^3 := by
  have hParameterPositive : 0 < s := by linarith only [hs]
  have hConstantComparison : 2 * Real.exp 2 ≤ rootErrorConstant := by
    dsimp [rootErrorConstant]
    linarith
  have hGapBound : |rootB s - 1| ≤ rootErrorConstant * Real.exp (-2 * s) :=
    (rootB_first_bound hs).trans
      (mul_le_mul_of_nonneg_right hConstantComparison (Real.exp_pos _).le)
  have hExponentialSplit : Real.exp (-2 * s * rootB s) =
      Real.exp (-2 * s) * Real.exp (-2 * s * (rootB s - 1)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hFixedPoint := rootB_fixed_point hs
  rw [hExponentialSplit] at hFixedPoint
  -- The fixed-point identity is for `1 - b`; reversing the gap supplies `ε = -1`.
  have hSignedRootEquation : rootB s - 1 = (-1 : ℝ) * (2 + (rootB s - 1)) *
      Real.exp (-2 * s) * Real.exp (-2 * s * (rootB s - 1)) := by
    linear_combination -hFixedPoint
  have hSignedExpansion := signed_root_second_order hParameterPositive.le (Real.exp_pos _).le
    (by linarith only [rootErrorConstant_ge_four]) (by norm_num : |(-1 : ℝ)| = 1)
    hGapBound hq hsq hSignedRootEquation
  convert hSignedExpansion using 1
  congr 1
  ring

/-- Adding the expansions cancels the linear terms exactly:
`a + b - 2 = (4 - 16s)q²` up to twice the individual error bound.
Apply the triangle inequality to the sum of the two quadratic remainders. -/
theorem comparison_roots_sum_expansion {s : ℝ} (hs : 1 < s)
    (hq : rootErrorConstant * Real.exp (-2 * s) ≤ 1)
    (hsq : 2 * s * (rootErrorConstant * Real.exp (-2 * s)) ≤ 1) :
    |rootA s + rootB s - 2 - (4 - 16 * s) * (Real.exp (-2 * s))^2| ≤
      2 * (52 * rootErrorConstant + 14 * rootErrorConstant^2) *
        (1 + s)^2 * (Real.exp (-2 * s))^3 := by
  have hNeumannExpansion := rootA_uniform_expansion hs hq hsq
  have hDirichletExpansion := rootB_uniform_expansion hs hq hsq
  have hSumOfErrorsIdentity : rootA s + rootB s - 2 - (4 - 16 * s) * (Real.exp (-2 * s))^2 =
      (rootA s - 1 - 2 * Real.exp (-2 * s) - (2 - 8 * s) * (Real.exp (-2 * s))^2) +
      (rootB s - 1 + 2 * Real.exp (-2 * s) - (2 - 8 * s) * (Real.exp (-2 * s))^2) := by
    ring
  rw [hSumOfErrorsIdentity]
  exact (abs_add_le _ _).trans (by linarith only [hNeumannExpansion, hDirichletExpansion])

end Steklov
