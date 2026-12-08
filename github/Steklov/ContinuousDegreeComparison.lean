module

public import Steklov.ContinuousDegrees

/-!
# A coarse lower bound for the actual Neumann continuous degree

For `α > 0`, real degree `x ≥ 0`, and time `t > 0`, compare the
explicit Neumann branch with a shifted tanh expression:

`N(α,x,t) ≤ (x + α) tanh ((x + α)t)`.

The proof first bounds the rational branch using its own exponential,
then enlarges that exponential to the one in the shifted tanh formula.
All denominators are positive on the stated domain.

At a continuous root with value `κ + α`, this comparison gives the
strict lower degree bound `κ rootA (κt) - α < x`.
Use that expression as a test degree: if it is positive, its Neumann
value is at most `κ`, strictly below the root level. Degree monotonicity
therefore puts it below the actual root. If the test degree is nonpositive,
the conclusion follows directly from `x > κ > 0`.

This coarse bound is sufficient when the Neumann branch alone supplies
the early-time obstruction. The centered comparison in the next file
keeps a common shift for both branches, as needed closer to the transition.
-/

@[expose] public section

namespace Steklov

/-- Bound the Neumann branch by `(x + α) tanh ((x + α)t)` for
`α > 0`, `x ≥ 0`, and `t > 0`. Compare the positive rational
denominators and then use the exponential form of tanh, with its
larger exponential argument. -/
lemma neumann_le_shifted_tanh {α x t : ℝ}
    (hα : 0 < α) (hx : 0 ≤ x) (ht : 0 < t) :
    neumann α x t ≤ (x + α) * Real.tanh ((x + α) * t) := by
  let E := Real.exp ((2 * x + α) * t)
  let W := Real.exp (2 * ((x + α) * t))
  have hExponentialAboveOne : 1 < E := Real.one_lt_exp_iff.mpr (mul_pos (by linarith) ht)
  have hExponentialComparison : E ≤ W := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_pos hα ht]
  have hNeumannDenominatorPositive : 0 < x * E + x + α := by positivity
  have hFirstDenominatorPositive : 0 < E + 1 := by linarith
  have hSecondDenominatorPositive : 0 < W + 1 := by linarith
  have hRatioComparison : (E - 1) / (E + 1) ≤ (W - 1) / (W + 1) := by
    apply (div_le_div_iff₀ hFirstDenominatorPositive hSecondDenominatorPositive).mpr
    nlinarith only [hExponentialComparison]
  -- Separate the rational branch comparison from the increase in the tanh argument.
  calc
    neumann α x t ≤ (x + α) * ((E - 1) / (E + 1)) := by
      unfold neumann
      change x * (x + α) * (E - 1) / (x * E + x + α) ≤ _
      simp only [← mul_div_assoc]
      apply (div_le_div_iff₀ hNeumannDenominatorPositive hFirstDenominatorPositive).mpr
      nlinarith only [mul_nonneg (mul_nonneg hα.le (show 0 ≤ x + α by linarith))
        (show 0 ≤ E - 1 by linarith)]
    _ ≤ (x + α) * ((W - 1) / (W + 1)) :=
      mul_le_mul_of_nonneg_left hRatioComparison (by linarith)
    _ = _ := by rw [Real.tanh_eq_sinh_div_cosh, sinh_div_cosh_eq_exp]

/-- A Neumann continuous root lies strictly above `κ rootA (κt) - α`.
At a positive test degree given by this expression, the shifted-tanh
bound is exactly `κ`, below the root value `κ + α`. Use degree
monotonicity; a nonpositive test degree is already below the positive root. -/
theorem neumann_continuous_degree_lower {α κ t x : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (ht : 0 < t)
    (hx : κ < x) (hroot : neumann α x t = κ + α) :
    κ * rootA (κ * t) - α < x := by
  let z := κ * rootA (κ * t) - α
  by_cases hz : 0 < z
  · have hBranchComparison := neumann_le_shifted_tanh hα hz.le ht
    have hProfileArgumentIdentity : (z + α) * t = (κ * t) * rootA (κ * t) := by
      dsimp [z]
      ring
    have hDegreeShiftIdentity : z + α = κ * rootA (κ * t) := by
      dsimp [z]
      ring
    rw [hProfileArgumentIdentity, hDegreeShiftIdentity, mul_assoc,
      rootA_equation (mul_pos hκ ht), mul_one] at hBranchComparison
    by_contra hRootNotAboveTest
    have hDegreesOrdered : x ≤ z := le_of_not_gt hRootNotAboveTest
    have hDegreeComparison := (neumann_strictMono_degree hα ht).monotoneOn
      (hκ.trans hx).le hz.le hDegreesOrdered
    rw [hroot] at hDegreeComparison
    linarith only [hBranchComparison, hDegreeComparison, hα]
  · have hTestDegreeNonpositive : z ≤ 0 := le_of_not_gt hz
    exact hTestDegreeNonpositive.trans_lt (hκ.trans hx)

end Steklov
