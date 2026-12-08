module

public import Steklov.CenteredDegreeComparison
public import Steklov.UniformRootExpansion
public import Steklov.ContinuousObstruction

/-!
# A finite decreasing bound for the late-time degree deficit

Write `d = n - 1`, `α = d - 1`, `K = κ + α/2`, and `S = Kt`.
The exact centered comparisons give
`x_N > K rootA S - α/2` and `x_D = K rootB S - α/2`, hence

`2κ - x_N - x_D < K(2 - rootA S - rootB S)`.

For `M = 52B + 14B²`, with `B = rootErrorConstant`, the root-sum
expansion bounds the reference deficit by
`D(S) = 16S exp(-4S) + 2M(1 + S)² exp(-6S)`.
Dropping the negative term `-4 exp(-4S)` gives this convenient upper bound.

First prove a general affine exponential comparison and use it to show
that `D` is decreasing above one. If `S ≥ r ≥ 1`, the same bound
`K D(r)` therefore works at every later centered time. Under the
finite condition `K D(r) ≤ 1`, the strict Neumann comparison gives
`x_N + x_D > 2κ - 1`, even when the bound equals one.
The continuous-degree counting criterion then puts the first block
value strictly below its limiting level.

This proves the finite analytic step of the source's late-time argument
without separate approximation errors for the actual root degrees.
-/

@[expose] public section

namespace Steklov

/-- An explicit upper envelope for `2 - rootA r - rootB r` on the
domain of the root-sum expansion. Its leading term is `16r exp(-4r)`;
the second term bounds the combined cubic remainder. -/
noncomputable def lateRootDeficitBound (r : ℝ) : ℝ :=
  16 * r * Real.exp (-4 * r) +
    2 * (52 * rootErrorConstant + 14 * rootErrorConstant^2) *
      (1 + r)^2 * Real.exp (-6 * r)

/-- Under the stated endpoint and slope conditions, the affine weight
`(s + b) exp(-as)` is bounded by its value at `r` whenever `r ≤ s`.
Apply `1 + x ≤ exp x` at `a(s - r)` and use the nonnegative
correction `(a(r + b) - 1)(s - r)` before multiplying by `exp(-as)`. -/
lemma affine_mul_exp_neg_le {a b r s : ℝ} (hr : 0 ≤ r + b)
    (ha : 1 ≤ a * (r + b)) (hrs : r ≤ s) :
    (s + b) * Real.exp (-a * s) ≤ (r + b) * Real.exp (-a * r) := by
  have hExponentialLinearLower := Real.add_one_le_exp (a * (s - r))
  have hScaledLinearLower := mul_le_mul_of_nonneg_left hExponentialLinearLower hr
  have hSlopeCorrectionNonnegative := mul_nonneg (show 0 ≤ a * (r + b) - 1 by linarith only [ha])
    (sub_nonneg.mpr hrs)
  have hUnweightedComparison : s + b ≤ (r + b) * Real.exp (a * (s - r)) := by
    nlinarith only [hScaledLinearLower, hSlopeCorrectionNonnegative]
  have hWeightedComparison :=
    mul_le_mul_of_nonneg_right hUnweightedComparison (Real.exp_pos (-a * s)).le
  calc
    (s + b) * Real.exp (-a * s) ≤
        ((r + b) * Real.exp (a * (s - r))) * Real.exp (-a * s) := hWeightedComparison
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- The deficit envelope is decreasing for parameters at least one.
Compare the leading weight directly, and compare the remainder by
squaring the nonnegative weight `(1 + s) exp(-3s)`. -/
lemma lateRootDeficitBound_decreasing {r s : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s) :
    lateRootDeficitBound s ≤ lateRootDeficitBound r := by
  have hLaterParameterAtLeastOne : 1 ≤ s := hr.trans hrs
  have hLeadingWeightComparison := affine_mul_exp_neg_le (a := 4) (b := 0)
    (by linarith only [hr]) (by linarith only [hr]) hrs
  simp only [add_zero] at hLeadingWeightComparison
  have hRemainderWeightComparison := affine_mul_exp_neg_le (a := 3) (b := 1)
    (by linarith only [hr]) (by linarith only [hr]) hrs
  -- The second envelope term is the square of a simpler nonnegative weight.
  have hSquaredRemainderComparison :
      (1 + s)^2 * Real.exp (-6 * s) ≤ (1 + r)^2 * Real.exp (-6 * r) := by
    have hSquaredWeightComparison := (sq_le_sq₀ (by positivity : 0 ≤ (s + 1) * Real.exp (-3 * s))
      (by positivity : 0 ≤ (r + 1) * Real.exp (-3 * r))).mpr hRemainderWeightComparison
    have hExponentialSquareIdentity (v : ℝ) : (Real.exp (-3 * v))^2 = Real.exp (-6 * v) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [mul_pow, mul_pow, hExponentialSquareIdentity s, hExponentialSquareIdentity r]
      at hSquaredWeightComparison
    convert hSquaredWeightComparison using 1 <;> ring
  have hRemainderCoefficientNonnegative :
      0 ≤ 2 * (52 * rootErrorConstant + 14 * rootErrorConstant^2) := by
    have hGapConstantBound := rootErrorConstant_ge_four
    positivity
  have hLeadingTermComparison :=
    mul_le_mul_of_nonneg_left hLeadingWeightComparison (by norm_num : (0 : ℝ) ≤ 16)
  have hRemainderTermComparison :=
    mul_le_mul_of_nonneg_left hSquaredRemainderComparison hRemainderCoefficientNonnegative
  simpa only [lateRootDeficitBound, mul_assoc] using
    add_le_add hLeadingTermComparison hRemainderTermComparison

/-- If the scaled deficit envelope at `r ≥ 1` is at most one, the first
block value is strictly below its limiting level at every admissible
centered time `S ≥ r`. Construct the actual roots, bound their deficit
using the reference-root sum and monotonicity, and apply strict degree counting. -/
theorem late_time_obstruction_of_bound {d κ : ℕ} {t r : ℝ}
    (hd : 2 ≤ d) (hκ : 2 ≤ κ) (ht : 0 < t) (hκt : 1 < (κ : ℝ) * t)
    (hr : 1 ≤ r) (hrs : r ≤ ((κ : ℝ) + ((d : ℝ) - 1) / 2) * t)
    (hq : rootErrorConstant *
      Real.exp (-2 * (((κ : ℝ) + ((d : ℝ) - 1) / 2) * t)) ≤ 1)
    (hsq : 2 * (((κ : ℝ) + ((d : ℝ) - 1) / 2) * t) *
      (rootErrorConstant * Real.exp (-2 * (((κ : ℝ) + ((d : ℝ) - 1) / 2) * t))) ≤ 1)
    (hbound : ((κ : ℝ) + ((d : ℝ) - 1) / 2) * lateRootDeficitBound r ≤ 1) :
    mixedEigenvalue d (2 * cumulative d (κ - 1)) t < (κ : ℝ) + d - 1 := by
  let α := (d : ℝ) - 1
  let K := (κ : ℝ) + α / 2
  let S := K * t
  have hShiftPositive : 0 < α := by
    have hDimensionReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [α]
    linarith
  have hDegreePositive : (0 : ℝ) < κ := by exact_mod_cast (show 0 < κ by omega)
  have hCenterPositive : 0 < K := by
    dsimp [K]
    positivity
  have hCenteredParameterAboveOne : 1 < S := by
    have hCenteredTimeCorrectionPositive := mul_pos (half_pos hShiftPositive) ht
    dsimp [S, K]
    linarith only [hκt, hCenteredTimeCorrectionPositive]
  obtain ⟨xN, hNeumannRootSpec, _⟩ :=
    exists_neumann_continuous_degree hShiftPositive hDegreePositive ht
  obtain ⟨xD, hDirichletRootSpec, _⟩ :=
    exists_dirichlet_continuous_degree hShiftPositive hDegreePositive ht hκt
  -- The common center keeps the reference-root cancellation exact.
  have hNeumannCenteredLower := neumann_continuous_degree_centered_lower hShiftPositive
    hDegreePositive ht hNeumannRootSpec.1 hNeumannRootSpec.2
  have hDirichletCenteredFormula := dirichlet_continuous_degree_exact hShiftPositive
    hDegreePositive ht hDirichletRootSpec.1 hDirichletRootSpec.2.2
  change K * rootA S - α / 2 < xN at hNeumannCenteredLower
  change xD = K * rootB S - α / 2 at hDirichletCenteredFormula
  have hRootSumExpansion := comparison_roots_sum_expansion hCenteredParameterAboveOne hq hsq
  have hExponentialSquare : (Real.exp (-2 * S))^2 = Real.exp (-4 * S) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hExponentialCube : (Real.exp (-2 * S))^3 = Real.exp (-6 * S) := by
    rw [pow_succ, hExponentialSquare, ← Real.exp_add]
    congr 1
    ring
  rw [hExponentialSquare, hExponentialCube] at hRootSumExpansion
  -- Take the lower side of the root-sum expansion and discard the negative correction.
  have hReferenceDeficitBound : 2 - rootA S - rootB S ≤ lateRootDeficitBound S := by
    have hRootSumErrorLower := (abs_le.mp hRootSumExpansion).1
    have hExponentialPositive := Real.exp_pos (-4 * S)
    dsimp [lateRootDeficitBound]
    linarith only [hRootSumErrorLower, hExponentialPositive]
  have hDeficitComparison := lateRootDeficitBound_decreasing hr hrs
  have hScaledDeficitBound := mul_le_mul_of_nonneg_left
    (hReferenceDeficitBound.trans hDeficitComparison) hCenterPositive.le
  -- Strictness comes from the Neumann comparison, even if the envelope equals one.
  have hActualDegreeSumLower : (2 : ℝ) * κ - 1 < xN + xD := by
    change K * lateRootDeficitBound r ≤ 1 at hbound
    dsimp [K, α] at hNeumannCenteredLower hDirichletCenteredFormula hScaledDeficitBound hbound
    nlinarith only [hNeumannCenteredLower, hDirichletCenteredFormula, hScaledDeficitBound, hbound]
  have hNeumannRootEquation : neumann ((d : ℝ) - 1) xN t = (κ : ℝ) + d - 1 := by
    simpa only [α, add_sub_assoc] using hNeumannRootSpec.2
  have hDirichletRootEquation : dirichlet ((d : ℝ) - 1) xD t = (κ : ℝ) + d - 1 := by
    simpa only [α, add_sub_assoc] using hDirichletRootSpec.2.2
  exact continuousDegrees_obstruction hd hκ ht hNeumannRootSpec.1 hDirichletRootSpec.1
    hNeumannRootEquation hDirichletRootEquation hActualDegreeSumLower

end Steklov
