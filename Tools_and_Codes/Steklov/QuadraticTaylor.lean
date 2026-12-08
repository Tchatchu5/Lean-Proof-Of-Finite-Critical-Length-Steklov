module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A scalar quadratic Taylor estimate for either direction of increment

This file restates Mathlib's Lagrange remainder theorem in ordinary
first-, second-, and third-derivative notation. If `f` is `C³` and
`|f'''| ≤ B` on the closed interval joining `x₀` and `x`, then

`|f(x) - (f(x₀) + (x - x₀)f'(x₀) + (x - x₀)² f''(x₀)/2)|`
`≤ B |x - x₀|³/6`.

The unordered interval `uIcc x₀ x` is the interval between the smaller
and larger endpoint. Thus the same statement handles positive and
negative increments, as needed for the source's shifts `a` and `-a - 1`.

If the endpoints coincide the error is zero. Otherwise, identify the
within-interval derivatives used by Mathlib's Taylor polynomial with
ordinary derivatives. Lagrange's theorem supplies an interior point
where the third derivative gives the exact remainder; the assumed
interval bound then gives the inequality.
-/

@[expose] public section

namespace Steklov

open Set

/-- A `C³` real function has quadratic Taylor error at most
`B * |x - x₀|³/6` when its third derivative has absolute value at most
`B` throughout the interval joining the endpoints.
No ordering of `x₀` and `x` is required. The interval bound itself
implies `B ≥ 0`, so no separate sign assumption is needed. -/
theorem quadratic_taylor_error {f : ℝ → ℝ} {x₀ x B : ℝ}
    (hf : ContDiff ℝ 3 f)
    (hB : ∀ y ∈ uIcc x₀ x, |deriv (deriv (deriv f)) y| ≤ B) :
    |f x - (f x₀ + (x - x₀) * deriv f x₀ +
      (x - x₀)^2 / 2 * deriv (deriv f) x₀)| ≤ B * |x - x₀|^3 / 6 := by
  by_cases hEqualPoints : x₀ = x
  · subst x
    simp
  have hDistinctPoints : x₀ ≠ x := hEqualPoints
  have hIntervalUniqueDiff := uniqueDiffOn_uIcc hDistinctPoints
  -- On a nondegenerate interval, the within derivatives equal the ordinary ones.
  have hFirstWithinDerivative : iteratedDerivWithin 1 f (uIcc x₀ x) x₀ = deriv f x₀ := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hIntervalUniqueDiff
      (hf.of_le (by norm_num)).contDiffAt (left_mem_uIcc), iteratedDeriv_one]
  have hSecondWithinDerivative : iteratedDerivWithin 2 f (uIcc x₀ x) x₀ = deriv (deriv f) x₀ := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hIntervalUniqueDiff
      (hf.of_le (by norm_num)).contDiffAt (left_mem_uIcc)]
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hTaylorPolynomial : taylorWithinEval f 2 (uIcc x₀ x) x₀ x =
      f x₀ + (x - x₀) * deriv f x₀ + (x - x₀)^2 / 2 * deriv (deriv f) x₀ := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, taylorWithinEval_succ,
      taylorWithinEval_succ, taylor_within_zero_eval,
      hFirstWithinDerivative, hSecondWithinDerivative]
    norm_num [smul_eq_mul]
    left
    ring
  -- The Lagrange remainder is evaluated at a point strictly between the endpoints.
  obtain ⟨y, hRemainderPoint, hLagrangeRemainder⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 2) hDistinctPoints hf.contDiffOn
  have hThirdDerivativeBound := hB y ⟨hRemainderPoint.1.le, hRemainderPoint.2.le⟩
  rw [← hTaylorPolynomial, hLagrangeRemainder]
  have hThirdDerivativeIdentity : iteratedDeriv 3 f = deriv (deriv (deriv f)) := by
    rw [show (3 : ℕ) = (1 + 1) + 1 by rfl, iteratedDeriv_succ,
      iteratedDeriv_succ, iteratedDeriv_one]
  -- Expand `3! = 6`, take absolute values, and apply the bound at that point.
  norm_num only [show (2 + 1 : ℕ) = 3 by rfl, Nat.factorial, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one, hThirdDerivativeIdentity, abs_div, abs_mul, abs_pow]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hThirdDerivativeBound (by positivity)) (by norm_num)

end Steklov
