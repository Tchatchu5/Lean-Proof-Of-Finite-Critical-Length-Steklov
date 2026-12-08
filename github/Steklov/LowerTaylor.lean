module

public import Steklov.QuadraticTaylor
public import Mathlib.Tactic.Linarith

/-!
# A lower Taylor bound from a lower bound on the second derivative

Let `f` be a `C²` real function. If `f'' ≥ B` throughout the closed
interval joining `a` and `x`, then

`f(a) + (x - a)f'(a) + (x - a)² B/2 ≤ f(x)`.

The endpoints may occur in either order, and `B` may be any real lower
bound. For distinct endpoints, the first-order Taylor formula with
Lagrange remainder expresses the error as `(x - a)² f''(y)/2` at an
interior point. Since the square is nonnegative, the bound at that
point gives the inequality. Coincident endpoints give equality.

The multiplicity-polynomial argument uses this lemma with a positive
second-derivative bound above the central degree, and with `B = 0`
to obtain a tangent-line bound on the other side.
-/

@[expose] public section

namespace Steklov

open Set

/-- A lower bound `B` for `f''` on the joining interval gives a quadratic
correction to the tangent-line lower bound, valid for either sign of
`x - a`. Apply the first-order Lagrange remainder at an interior point
and multiply its derivative bound by the nonnegative squared increment. -/
theorem linear_taylor_lower {f : ℝ → ℝ} {a x B : ℝ}
    (hf : ContDiff ℝ 2 f) (hB : ∀ y ∈ uIcc a x, B ≤ deriv (deriv f) y) :
    f a + (x - a) * deriv f a + (x - a) ^ 2 / 2 * B ≤ f x := by
  by_cases hEqualPoints : a = x
  · subst x
    simp
  have hDistinctPoints : a ≠ x := hEqualPoints
  have hIntervalUniqueDiff := uniqueDiffOn_uIcc hDistinctPoints
  -- Rewrite Mathlib's within-interval Taylor polynomial using the ordinary derivative.
  have hFirstWithinDerivative : iteratedDerivWithin 1 f (uIcc a x) a = deriv f a := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hIntervalUniqueDiff
      (hf.of_le (by norm_num)).contDiffAt left_mem_uIcc, iteratedDeriv_one]
  have hLinearTaylorPolynomial :
      taylorWithinEval f 1 (uIcc a x) a x = f a + (x - a) * deriv f a := by
    rw [show (1 : ℕ) = 0 + 1 by rfl, taylorWithinEval_succ,
      taylor_within_zero_eval, hFirstWithinDerivative]
    norm_num [smul_eq_mul]
  -- The remainder point lies inside the interval where the derivative bound holds.
  obtain ⟨y, hRemainderPoint, hLagrangeRemainder⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hDistinctPoints hf.contDiffOn
  have hSecondDerivativeLower := hB y ⟨hRemainderPoint.1.le, hRemainderPoint.2.le⟩
  have hSecondDerivativeIdentity : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [hLinearTaylorPolynomial, hSecondDerivativeIdentity] at hLagrangeRemainder
  norm_num only [show (1 + 1 : ℕ) = 2 by rfl, Nat.factorial, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat] at hLagrangeRemainder
  have hWeightedCurvature :=
    mul_le_mul_of_nonneg_left hSecondDerivativeLower (sq_nonneg (x - a))
  nlinarith only [hLagrangeRemainder, hWeightedCurvature]

end Steklov
