module

public import Steklov.ContinuousDegreeComparison
public import Steklov.MultiplicityLowerGrowth
public import Steklov.RootExpansionRange
public import Steklov.ExponentialDegrees

/-!
# The early-time obstruction from the Neumann branch alone

Write `d = n - 1 ≥ 2`, `α = d - 1`, and let `κ` be the block degree.
The target level is `κ + d - 1`, and the first block index is
`2 cumulative d (κ - 1)`. This file puts that ordered mixed value
strictly below the target at every sufficiently early positive time.

## From a test degree to a strict count

Let `P` denote the multiplicity polynomial. If a positive test degree `y`
has Neumann value below the target and `P(y) > 2P(κ)`, round it to
`ceil y - 1`. This integer remains strictly below `y`, and its cumulative
multiplicity is at least `P(y)`. Integer strictness supplies the extra
unit needed for the count, which includes the single zero mode.

For the finite criterion, assume `κ ≥ d²` and `rootA s₀ > 1 + 4/d`.
At reference time `t₀ = s₀/κ`, the continuous-root comparison puts
`z = κ(1 + 4/d) - (d - 1)` strictly below the Neumann root.
The polynomial growth lemma gives `P(z) > 2P(κ)`.
Time monotonicity keeps the test value below the target for all
`0 < κt ≤ s₀`.

Finally choose `s₀ = (log d)/2 - 1`, so `exp(-2s₀) = exp(2)/d`,
and the lower root-gap bound, with `exp(2) > 4`, gives the required
reference-root inequality eventually. For every fixed `C > 0`, the
transition degree `floor (C exp(d)/d)` eventually exceeds `d²`.
This proves the early regime of the source's obstructed argument without
requiring the existence of a Dirichlet root or assuming `C < 1/4`.
-/

@[expose] public section

namespace Steklov

open Filter Topology

/-- A positive test degree with Neumann value below the block level and
polynomial value greater than `2P(κ)` puts the first mixed block value
below that level. Round strictly below the test degree, convert the
strict real polynomial inequality into an integer count, and use degree increase. -/
lemma mixedEigenvalue_lt_of_neumann_polynomial {d κ : ℕ} {t y : ℝ}
    (hd : 2 ≤ d) (hκ : 1 ≤ κ) (ht : 0 < t) (hy : 0 < y)
    (hN : neumann ((d : ℝ) - 1) y t < (κ : ℝ) + d - 1)
    (hP : 2 * multiplicityPolynomial d κ < multiplicityPolynomial d y) :
    mixedEigenvalue d (2 * cumulative d (κ - 1)) t < (κ : ℝ) + d - 1 := by
  have hRoundedPolynomialBound := multiplicityPolynomial_rounding_lower hd hy
  rw [multiplicityPolynomial_nat_pos hd hκ] at hP
  -- Strictness between integer counts supplies the extra unit, including the zero mode.
  have hNeumannCount : 2 * cumulative d (κ - 1) + 1 ≤ cumulative d (⌈y⌉₊ - 1) := by
    have hRealCountComparison : (2 : ℝ) * cumulative d (κ - 1) < (cumulative d (⌈y⌉₊ - 1) : ℝ) :=
      hP.trans_le hRoundedPolynomialBound
    have hStrictCountComparison : 2 * cumulative d (κ - 1) < cumulative d (⌈y⌉₊ - 1) := by
      exact_mod_cast hRealCountComparison
    omega
  apply mixedEigenvalue_lt_of_neumann_count hd ht hNeumannCount
  have hShiftPositive : (0 : ℝ) < (d : ℝ) - 1 := by
    have hDimensionReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  exact (neumann_strictMono_degree hShiftPositive ht (Nat.cast_nonneg _) hy.le
    (strict_degree_rounding hy).1).trans hN

/-- If `κ ≥ d²` and `rootA s₀ > 1 + 4/d`, the first block value is
strictly below its limiting level whenever `0 < κt ≤ s₀`.
Use the positive test degree `κ(1 + 4/d) - (d - 1)` at time `s₀/κ`,
apply the polynomial gain, and extend to earlier times by branch monotonicity. -/
theorem early_time_obstruction {d κ : ℕ} {s₀ t : ℝ}
    (hd : 2 ≤ d) (hκ : d ^ 2 ≤ κ) (hs₀ : 0 < s₀)
    (ha : 1 + 4 / (d : ℝ) < rootA s₀) (ht : 0 < t) (hts : (κ : ℝ) * t ≤ s₀) :
    mixedEigenvalue d (2 * cumulative d (κ - 1)) t < (κ : ℝ) + d - 1 := by
  have hDimensionPositive : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hDimensionReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hDegreeLowerBound : (d : ℝ)^2 ≤ κ := by exact_mod_cast hκ
  have hDegreePositive : (0 : ℝ) < κ :=
    (sq_pos_of_pos hDimensionPositive).trans_le hDegreeLowerBound
  have hShiftPositive : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  -- This test degree has the polynomial gain and lies below the reference-time root.
  let z := (κ : ℝ) * (1 + 4 / d) - ((d : ℝ) - 1)
  have hTestDegreePositive : 0 < z := by
    have hScaledDegreeBound : 4 * (d : ℝ) ≤ 4 * κ / (d : ℝ) := by
      apply (le_div_iff₀ hDimensionPositive).mpr
      nlinarith only [hDegreeLowerBound]
    rw [mul_comm (4 : ℝ) (κ : ℝ)] at hScaledDegreeBound
    dsimp [z]
    rw [mul_add, mul_one, ← mul_div_assoc]
    linarith only [hScaledDegreeBound, hDegreePositive, hDimensionPositive]
  let t₀ := s₀ / κ
  have hReferenceTimePositive : 0 < t₀ := div_pos hs₀ hDegreePositive
  obtain ⟨x, hRootSpec, _⟩ :=
    exists_neumann_continuous_degree hShiftPositive hDegreePositive hReferenceTimePositive
  have hReferenceParameterIdentity : (κ : ℝ) * t₀ = s₀ := by
    dsimp [t₀]
    field_simp
  have hRootLowerBound := neumann_continuous_degree_lower hShiftPositive hDegreePositive
    hReferenceTimePositive hRootSpec.1 hRootSpec.2
  rw [hReferenceParameterIdentity] at hRootLowerBound
  have hTestBelowRoot : z < x := by
    have hScaledRootComparison := mul_lt_mul_of_pos_left ha hDegreePositive
    dsimp [z]
    linarith only [hRootLowerBound, hScaledRootComparison]
  have hTestValueAtReferenceTime := neumann_strictMono_degree hShiftPositive hReferenceTimePositive
    hTestDegreePositive.le (hDegreePositive.trans hRootSpec.1).le hTestBelowRoot
  change neumann ((d : ℝ) - 1) z t₀ < neumann ((d : ℝ) - 1) x t₀ at hTestValueAtReferenceTime
  rw [hRootSpec.2] at hTestValueAtReferenceTime
  have hTimeComparison : t ≤ t₀ := (le_div_iff₀ hDegreePositive).mpr (by simpa [mul_comm] using hts)
  -- Earlier times only lower the Neumann value at this same test degree.
  have hTestValueTimeComparison :=
    (neumann_strictMono hShiftPositive hTestDegreePositive).monotoneOn
      ht hReferenceTimePositive hTimeComparison
  have hDegreeAtLeastOne : 1 ≤ κ := by
    have hDegreePositiveNat : 0 < κ := by exact_mod_cast hDegreePositive
    omega
  apply mixedEigenvalue_lt_of_neumann_polynomial hd hDegreeAtLeastOne ht hTestDegreePositive
  · exact hTestValueTimeComparison.trans_lt
      (by simpa only [add_sub_assoc] using hTestValueAtReferenceTime)
  · exact multiplicityPolynomial_early_gain hd hDegreeLowerBound

/-- At `s₀ = (log d)/2 - 1`, eventually `s₀ > 0` and
`rootA s₀ > 1 + 4/d`. Uniform smallness permits the lower root-gap
bound `rootA s₀ - 1 ≥ exp(2)/d`; the strict margin follows from `exp(2) > 4`. -/
lemma rootA_early_parameter_gt :
    ∀ᶠ d : ℕ in atTop, 0 < Real.log d / 2 - 1 ∧
      1 + 4 / (d : ℝ) < rootA (Real.log d / 2 - 1) := by
  have hExpOneAboveTwo : (2 : ℝ) < Real.exp 1 := by
    have hStrictExponentialLower := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith only [hStrictExponentialLower]
  have hExpTwoAboveFour : (4 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith only [hExpOneAboveTwo]
  have hConstantAtLeastEight : 8 ≤ rootErrorConstant := by
    dsimp [rootErrorConstant]
    linarith only [hExpTwoAboveFour]
  filter_upwards [root_expansion_eventual_range 1, eventually_ge_atTop (1 : ℕ)]
      with d hExpansionRange hDimensionAtLeastOne
  let s := Real.log d / 2 - 1
  obtain ⟨hParameterAboveOne, hExponentialSmall, hScaledExponentialSmall⟩ :=
    hExpansionRange s (le_refl _)
  have hParameterPositive : 0 < s := by linarith only [hParameterAboveOne]
  have hLowerBoundSmallness : 8 * s * Real.exp (-2 * s) ≤ 1 / 2 := by
    have hConstantCorrectionNonnegative :=
      mul_nonneg (show 0 ≤ 2 * s * Real.exp (-2 * s) by positivity)
      (show 0 ≤ rootErrorConstant - 8 by linarith only [hConstantAtLeastEight])
    nlinarith only [hConstantCorrectionNonnegative, hScaledExponentialSmall]
  have hRootGapLowerBound := rootA_first_lower hParameterPositive
    (comparison_root_smallness hExponentialSmall) hLowerBoundSmallness
  have hDimensionPositive : (0 : ℝ) < d := by exact_mod_cast hDimensionAtLeastOne
  have hExponentialIdentity : Real.exp (-2 * s) = Real.exp 2 / d := by
    dsimp [s]
    rw [show -2 * (Real.log d / 2 - 1) = 2 - Real.log d by ring,
      Real.exp_sub, Real.exp_log hDimensionPositive]
  rw [hExponentialIdentity] at hRootGapLowerBound
  have hScaledGapComparison := div_lt_div_of_pos_right hExpTwoAboveFour hDimensionPositive
  exact ⟨hParameterPositive, by linarith only [hRootGapLowerBound, hScaledGapComparison]⟩

/-- For every fixed `C > 0`, the first block value at degree
`κ = floor (C exp(d)/d)` is strictly below its limiting level for all
`0 < κt ≤ (log d)/2 - 1`, eventually in `d`. Polynomial decay relative
to `κ` gives `κ ≥ d²`, so the finite criterion applies to the preceding root bound. -/
theorem mixed_transition_early_obstruction {C : ℝ} (hC : 0 < C) :
    ∀ᶠ d : ℕ in atTop, ∀ t : ℝ, 0 < t →
      (transitionDegree C d : ℝ) * t ≤ Real.log d / 2 - 1 →
      mixedEigenvalue d (2 * cumulative d (transitionDegree C d - 1)) t <
        (transitionDegree C d : ℝ) + d - 1 := by
  have hDegreeRatioEventuallySmall := (transitionDegree_polynomial_decay hC 2).eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hDegreeRatioEventuallySmall, transitionDegree_eventually_pos hC,
    rootA_early_parameter_gt,
    eventually_ge_atTop (2 : ℕ)] with d hDegreeRatioSmall hDegreePositiveNat hEarlyRootBound hd
  have hDegreePositive : (0 : ℝ) < transitionDegree C d := by exact_mod_cast hDegreePositiveNat
  have hDegreeLowerBound : d^2 ≤ transitionDegree C d := by
    have hRealDegreeLowerBound := (div_lt_one hDegreePositive).mp hDegreeRatioSmall
    exact_mod_cast hRealDegreeLowerBound.le
  intro t ht hts
  exact early_time_obstruction hd hDegreeLowerBound hEarlyRootBound.1 hEarlyRootBound.2 ht hts

end Steklov
