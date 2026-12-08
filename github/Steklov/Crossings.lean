module

public import Steklov.Annulus

/-!
# Exact crossing times for the mixed branches

This file proves formulas `tD` and `tN` in
`Steklov_critical_lengths_leo_style.tex`, including positivity and uniqueness
of the times at which an explicit branch reaches the level `κ + α`.
Here `α = n - 2 > 0`, and the degree `j` and level parameter `κ` are real.

## Solve first for the exponential

Write `W = exp ((2j + α)t)`. The Dirichlet crossing equation gives
`W * (κ - j) = j + κ + α`, so for `0 ≤ j < κ` its time is

`log ((j + κ + α) / (κ - j)) / (2j + α)`.

The Neumann equation gives
`W * j * (j - κ) = (j + α) * (j + κ + α)`, so for `0 < κ < j` its time is

`log (((j + α) * (j + κ + α)) / (j * (j - κ))) / (2j + α)`.

In both cases the ratio is greater than one and the rate `2j + α` is
positive. The time is therefore positive, and exponentiating recovers the
ratio. Substitute that identity into the branch formula and clear its
nonzero denominator to verify the crossing equation.

Finally, strict decrease of Dirichlet and strict increase of positive-degree
Neumann in time make these the unique positive crossing times. Later files
compare a pair of these times to find a strict count deficit.
-/

@[expose] public section

namespace Steklov

/-- The Dirichlet time at which degree `j` reaches level `κ + α`, on the
intended domain `α > 0`, `0 ≤ j < κ`. The definition is a total real formula;
the following lemmas establish the domain-dependent crossing properties. -/
noncomputable def dirichletCrossing (α κ j : ℝ) : ℝ :=
  Real.log ((j + κ + α) / (κ - j)) / (2 * j + α)

/-- The Neumann time at which degree `j` reaches level `κ + α`, on the
intended domain `α > 0`, `0 < κ < j`. The numerator ratio comes from solving
the crossing equation for `exp ((2j + α)t)`. -/
noncomputable def neumannCrossing (α κ j : ℝ) : ℝ :=
  Real.log (((j + α) * (j + κ + α)) / (j * (j - κ))) / (2 * j + α)

/-! ## The Dirichlet crossing: signs, exponential identity, and value -/

/-- For `0 ≤ j < κ`, the Dirichlet logarithm's ratio is greater than one.
The denominator `κ - j` is positive, and the numerator exceeds it by `2j + α`. -/
lemma dirichletCrossing_ratio_gt_one {α κ j : ℝ} (hα : 0 < α) (hj : 0 ≤ j)
    (hjk : j < κ) : 1 < (j + κ + α) / (κ - j) := by
  apply (lt_div_iff₀ (sub_pos.mpr hjk)).mpr
  linarith only [hα, hj]

/-- The Dirichlet crossing time is positive, since its logarithm and its
rate `2j + α` are positive. This includes the degree-zero Dirichlet branch. -/
theorem dirichletCrossing_pos {α κ j : ℝ} (hα : 0 < α) (hj : 0 ≤ j)
    (hjk : j < κ) : 0 < dirichletCrossing α κ j := by
  have hRatePositive : 0 < 2 * j + α := by linarith only [hα, hj]
  have hLogPositive := Real.log_pos (dirichletCrossing_ratio_gt_one hα hj hjk)
  exact div_pos hLogPositive hRatePositive

/-- Exponentiating the Dirichlet crossing time recovers its solved ratio.
Cancel the nonzero rate, then use `exp (log R) = R` for the positive ratio. -/
lemma dirichletCrossing_exp {α κ j : ℝ} (hα : 0 < α) (hj : 0 ≤ j) (hjk : j < κ) :
    Real.exp ((2 * j + α) * dirichletCrossing α κ j) = (j + κ + α) / (κ - j) := by
  have hRateNonzero : 2 * j + α ≠ 0 := by linarith only [hα, hj]
  have hRatioAboveOne := dirichletCrossing_ratio_gt_one hα hj hjk
  have hRatioPositive : 0 < (j + κ + α) / (κ - j) := by linarith only [hRatioAboveOne]
  unfold dirichletCrossing
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hRateNonzero, Real.exp_log hRatioPositive]

/-- Formula `tD` gives exactly the level `κ + α` in the Dirichlet branch.
At the positive crossing time the original denominator is nonzero. Substitute
the solved exponential ratio and verify the remaining rational identity. -/
theorem dirichletCrossing_spec {α κ j : ℝ} (hα : 0 < α) (hj : 0 ≤ j) (hjk : j < κ) :
    dirichlet α j (dirichletCrossing α κ j) = κ + α := by
  have hCrossingPositive := dirichletCrossing_pos hα hj hjk
  have hRatePositive : 0 < 2 * j + α := by linarith only [hα, hj]
  have hExponentialAboveOne : 1 < Real.exp ((2 * j + α) * dirichletCrossing α κ j) :=
    Real.one_lt_exp_iff.mpr (mul_pos hRatePositive hCrossingPositive)
  have hDenominatorNonzero :
      Real.exp ((2 * j + α) * dirichletCrossing α κ j) - 1 ≠ 0 :=
    (sub_pos.mpr hExponentialAboveOne).ne'
  unfold dirichlet
  apply (div_eq_iff hDenominatorNonzero).mpr
  rw [dirichletCrossing_exp hα hj hjk]
  field_simp [(sub_pos.mpr hjk).ne']
  ring

/-! ## The Neumann crossing: signs, exponential identity, and value -/

/-- For `0 < κ < j`, the Neumann logarithm's ratio is greater than one.
Its denominator is positive. The numerator exceeds it by
`α * (2j + κ + α) + 2jκ`, a sum of positive terms. -/
lemma neumannCrossing_ratio_gt_one {α κ j : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    (hkj : κ < j) : 1 < ((j + α) * (j + κ + α)) / (j * (j - κ)) := by
  have hjPositive : 0 < j := hκ.trans hkj
  have hDimensionCorrectionPositive : 0 < α * (2 * j + κ + α) :=
    mul_pos hα (by linarith only [hjPositive, hκ, hα])
  have hDegreeLevelProductPositive := mul_pos hjPositive hκ
  apply (lt_div_iff₀ (mul_pos hjPositive (sub_pos.mpr hkj))).mpr
  nlinarith only [hDimensionCorrectionPositive, hDegreeLevelProductPositive]

/-- The Neumann crossing time is positive because its ratio exceeds one
and its rate is positive for `j > κ > 0`. -/
theorem neumannCrossing_pos {α κ j : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hkj : κ < j) :
    0 < neumannCrossing α κ j := by
  have hRatePositive : 0 < 2 * j + α := by linarith only [hα, hκ, hkj]
  have hLogPositive := Real.log_pos (neumannCrossing_ratio_gt_one hα hκ hkj)
  exact div_pos hLogPositive hRatePositive

/-- Exponentiating the Neumann crossing time recovers its solved ratio.
The positive ratio justifies cancellation of `exp` and `log`. -/
lemma neumannCrossing_exp {α κ j : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hkj : κ < j) :
    Real.exp ((2 * j + α) * neumannCrossing α κ j) =
      ((j + α) * (j + κ + α)) / (j * (j - κ)) := by
  have hRateNonzero : 2 * j + α ≠ 0 := by linarith only [hα, hκ, hkj]
  have hRatioAboveOne := neumannCrossing_ratio_gt_one hα hκ hkj
  have hRatioPositive : 0 < ((j + α) * (j + κ + α)) / (j * (j - κ)) := by
    linarith only [hRatioAboveOne]
  unfold neumannCrossing
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hRateNonzero, Real.exp_log hRatioPositive]

/-- Formula `tN` gives exactly the level `κ + α` in the Neumann branch.
The original denominator is positive. Substitute the solved exponential ratio,
clear the nonzero factors `j` and `j - κ`, and check the polynomial identity. -/
theorem neumannCrossing_spec {α κ j : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hkj : κ < j) :
    neumann α j (neumannCrossing α κ j) = κ + α := by
  have hjPositive : 0 < j := hκ.trans hkj
  have hExponentialPositive := Real.exp_pos ((2 * j + α) * neumannCrossing α κ j)
  have hDenominatorPositive :
      0 < j * Real.exp ((2 * j + α) * neumannCrossing α κ j) + j + α := by positivity
  unfold neumann
  apply (div_eq_iff hDenominatorPositive.ne').mpr
  rw [neumannCrossing_exp hα hκ hkj]
  field_simp [hjPositive.ne', (sub_pos.mpr hkj).ne']
  ring

/-! ## Strict time monotonicity gives uniqueness -/

/-- Any positive time at which the Dirichlet branch reaches the level is
the stated crossing time. Strict decrease makes that branch injective on
positive times, and `dirichletCrossing_spec` supplies the comparison value. -/
theorem dirichletCrossing_unique {α κ j t : ℝ} (hα : 0 < α) (hj : 0 ≤ j)
    (hjk : j < κ) (ht : 0 < t) (heq : dirichlet α j t = κ + α) :
    t = dirichletCrossing α κ j := by
  have hCrossingPositive := dirichletCrossing_pos hα hj hjk
  have hCrossingValue := dirichletCrossing_spec hα hj hjk
  exact (dirichlet_strictAnti hα hj).injOn ht hCrossingPositive
    (heq.trans hCrossingValue.symm)

/-- Any positive time at which the positive-degree Neumann branch reaches
the level is the stated crossing time. Use injectivity from strict increase
and the crossing equation already proved. -/
theorem neumannCrossing_unique {α κ j t : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    (hkj : κ < j) (ht : 0 < t) (heq : neumann α j t = κ + α) :
    t = neumannCrossing α κ j := by
  have hCrossingPositive := neumannCrossing_pos hα hκ hkj
  have hCrossingValue := neumannCrossing_spec hα hκ hkj
  exact (neumann_strictMono hα (hκ.trans hkj)).injOn ht hCrossingPositive
    (heq.trans hCrossingValue.symm)

end Steklov
