module

public import Steklov.IntermediateRootRange

/-!
# Sums of the comparison-root shifts and their squares

Write `q = exp(-2s)`, `A = rootA s - 1`, `D = rootB s - 1`, and
`M = rootRemainderConstant`. The quadratic root expansions give opposite
linear terms and the same quadratic coefficient `2 - 8s`.

First absorb the quadratic term and cubic remainder into the finite bounds
`|A - 2q| ≤ 10(1 + s)q²` and `|D + 2q| ≤ 10(1 + s)q²`.
The hypothesis `2M(1 + s)²q ≤ s` controls the cubic remainder.

If also `1 + s ≤ d`, keep the cancellation in the root sum to obtain
`A + D ≥ (4 - 16s - 2Md²q)q²`. For the sum of squares, use the
one-sided first-order errors and nonnegativity of their squares to get
`A² + D² ≥ (8 - 80dq)q²`.

These are sums of shifts and squared shifts, without statistical
normalization. They supply the first two terms of the polynomial Taylor
estimate used later near the transition. Keeping the signed root sum
retains the coefficient `4 - 16s` that separate absolute gap bounds lose.
-/

@[expose] public section

namespace Steklov

/-- Each reference root differs from its linear approximation by at most
`10(1 + s)q²`. Bound the common quadratic coefficient by `8s`, absorb
the cubic remainder using `hM`, and apply the same argument to both expansions. -/
lemma comparison_roots_first_order_errors {s : ℝ} (hs : 1 < s)
    (hq : rootErrorConstant * Real.exp (-2 * s) ≤ 1)
    (hsq : 2 * s * (rootErrorConstant * Real.exp (-2 * s)) ≤ 1)
    (hM : 2 * rootRemainderConstant * (1 + s) ^ 2 * Real.exp (-2 * s) ≤ s) :
    |rootA s - 1 - 2 * Real.exp (-2 * s)| ≤ 10 * (1 + s) * (Real.exp (-2 * s)) ^ 2 ∧
    |rootB s - 1 + 2 * Real.exp (-2 * s)| ≤ 10 * (1 + s) * (Real.exp (-2 * s)) ^ 2 := by
  let q := Real.exp (-2 * s)
  have hExponentialNonnegative : 0 ≤ q := (Real.exp_pos _).le
  have hScaledRemainderBound := mul_le_mul_of_nonneg_right hM (sq_nonneg q)
  have hQuadraticCoefficientBound : |2 - 8 * s| ≤ 8 * s := by
    rw [abs_le]
    constructor <;> linarith only [hs]
  -- Absorb the quadratic term in either root expansion with the same bound.
  have hFirstOrderErrorBound (δ : ℝ) (hδ : |δ - (2 - 8 * s) * q ^ 2| ≤
      rootRemainderConstant * (1 + s) ^ 2 * q ^ 3) : |δ| ≤ 10 * (1 + s) * q ^ 2 := by
    have hErrorWithQuadraticTerm :
        |δ| ≤ rootRemainderConstant * (1 + s) ^ 2 * q ^ 3 + 8 * s * q ^ 2 := by
      calc
        |δ| = |(δ - (2 - 8 * s) * q ^ 2) + (2 - 8 * s) * q ^ 2| := by
          congr 1
          ring
        _ ≤ |δ - (2 - 8 * s) * q ^ 2| + |(2 - 8 * s) * q ^ 2| := abs_add_le _ _
        _ ≤ _ := by
          apply add_le_add hδ
          rw [abs_mul, abs_of_nonneg (sq_nonneg q)]
          exact mul_le_mul_of_nonneg_right hQuadraticCoefficientBound (sq_nonneg q)
    change 2 * rootRemainderConstant * (1 + s) ^ 2 * q * q ^ 2 ≤ s * q ^ 2 at hScaledRemainderBound
    have hWeightNonnegative := mul_nonneg (show 0 ≤ 1 + s by linarith only [hs]) (sq_nonneg q)
    nlinarith only [hErrorWithQuadraticTerm, hScaledRemainderBound, hWeightNonnegative]
  exact ⟨hFirstOrderErrorBound _ (rootA_uniform_expansion hs hq hsq),
    hFirstOrderErrorBound _ (rootB_uniform_expansion hs hq hsq)⟩

/-- Lower bounds for the sum of root shifts and the sum of their squares,
with `q = exp(-2s)` and `1 + s ≤ d`. Use the sum expansion for the
first bound; for the second, expand the nonnegative squares of the
first-order errors. Replace `1 + s` by `d` in both error estimates. -/
lemma comparison_roots_shift_moments {d : ℕ} {s : ℝ} (hs : 1 < s)
    (hsd : 1 + s ≤ d)
    (hq : rootErrorConstant * Real.exp (-2 * s) ≤ 1)
    (hsq : 2 * s * (rootErrorConstant * Real.exp (-2 * s)) ≤ 1)
    (hM : 2 * rootRemainderConstant * (1 + s) ^ 2 * Real.exp (-2 * s) ≤ s) :
    (4 - 16 * s - 2 * rootRemainderConstant * (d : ℝ) ^ 2 * Real.exp (-2 * s)) *
        (Real.exp (-2 * s)) ^ 2 ≤ (rootA s - 1) + (rootB s - 1) ∧
    (8 - 80 * d * Real.exp (-2 * s)) * (Real.exp (-2 * s)) ^ 2 ≤
      (rootA s - 1) ^ 2 + (rootB s - 1) ^ 2 := by
  let q := Real.exp (-2 * s)
  have hExponentialPositive : 0 < q := Real.exp_pos _
  have hRemainderConstantPositive := rootRemainderConstant_pos
  have hSumExpansionLower := (abs_le.mp (comparison_roots_sum_expansion hs hq hsq)).1
  -- Preserve the signed sum and enlarge only its remainder using `1 + s ≤ d`.
  have hDimensionRemainderBound : 2 * rootRemainderConstant * (1 + s) ^ 2 * q ^ 3 ≤
      2 * rootRemainderConstant * (d : ℝ) ^ 2 * q ^ 3 := by
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hExponentialPositive.le 3)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by linarith only [hs]) hsd 2
  have hSumOfShiftsLower : (4 - 16 * s - 2 * rootRemainderConstant * (d : ℝ) ^ 2 * q) * q ^ 2 ≤
      (rootA s - 1) + (rootB s - 1) := by
    change -(2 * rootRemainderConstant * (1 + s) ^ 2 * q ^ 3) ≤
      rootA s + rootB s - 2 - (4 - 16 * s) * q ^ 2 at hSumExpansionLower
    nlinarith only [hSumExpansionLower, hDimensionRemainderBound]
  obtain ⟨hNeumannError, hDirichletError⟩ := comparison_roots_first_order_errors hs hq hsq hM
  have hNeumannErrorLower := (abs_le.mp hNeumannError).1
  have hDirichletErrorUpper := (abs_le.mp hDirichletError).2
  -- Opposite error directions give lower bounds for the two squared shifts.
  have hScaledNeumannError :=
    mul_le_mul_of_nonneg_left hNeumannErrorLower (show 0 ≤ 4 * q by positivity)
  have hScaledDirichletError :=
    mul_le_mul_of_nonneg_left hDirichletErrorUpper (show 0 ≤ 4 * q by positivity)
  have hNeumannErrorSquareNonnegative := sq_nonneg ((rootA s - 1) - 2 * q)
  have hDirichletErrorSquareNonnegative := sq_nonneg ((rootB s - 1) + 2 * q)
  have hSumOfSquaresLower :
      8 * q ^ 2 - 80 * (1 + s) * q ^ 3 ≤ (rootA s - 1) ^ 2 + (rootB s - 1) ^ 2 := by
    change 4 * q * -(10 * (1 + s) * q ^ 2) ≤ 4 * q * (rootA s - 1 - 2 * q) at hScaledNeumannError
    change 4 * q * (rootB s - 1 + 2 * q) ≤ 4 * q * (10 * (1 + s) * q ^ 2) at hScaledDirichletError
    nlinarith only [hScaledNeumannError, hScaledDirichletError,
      hNeumannErrorSquareNonnegative, hDirichletErrorSquareNonnegative]
  have hDimensionCorrectionBound :=
    mul_le_mul_of_nonneg_right hsd (show 0 ≤ 80 * q ^ 3 by positivity)
  refine ⟨hSumOfShiftsLower, ?_⟩
  change (8 - 80 * d * q) * q ^ 2 ≤ _
  nlinarith only [hSumOfSquaresLower, hDimensionCorrectionBound]

end Steklov
