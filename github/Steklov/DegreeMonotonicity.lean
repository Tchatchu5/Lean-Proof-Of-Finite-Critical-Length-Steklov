module

public import Steklov.Localization

/-!
# Strict increase of the annulus expressions with degree

Fix a dimension parameter `α = n - 2 > 0` and a logarithmic radius
`t = log (1 + L / 2) > 0`. This file proves that the explicit Dirichlet and
Neumann branches from `Annulus.lean` are strictly increasing as functions of
the real degree `x` on `[0, ∞)`, including degree zero.

These are the explicit-expression statements of Lemma `monotone degree` in
`Steklov_critical_lengths_leo_style.tex`. The source proves them by comparing
radial Rayleigh quotients. Here we use the formulas directly:

* Rewrite the Dirichlet branch as
  `cothProfile ((x + α / 2) * t) / t + α / 2`. Increasing `x` increases the
  positive profile argument; the profile is strictly increasing by
  `Hyperbolic.lean`. Division by positive `t` preserves this inequality.
* Differentiate the Neumann quotient with respect to `x`. Its derivative has
  a positive numerator and a positive denominator for `x > 0`. Continuity at
  `x = 0` lets the derivative criterion give strict increase on the whole
  closed half-line.

The import `Localization.lean` supplies the shifted-coth representation used
in the first argument. Later files use degree monotonicity to obtain unique
continuous degrees at a prescribed level and to count integer degrees below it.
-/

@[expose] public section

namespace Steklov

/-! ## The Dirichlet branch: use the increasing coth profile -/

/-- At fixed positive time, the Dirichlet expression is strictly increasing
on the nonnegative real degrees.

After the change of variable `z = (x + α / 2) * t`, the expression is
`cothProfile z / t + α / 2`. All three operations preserve strict increase:
the change of variable, the coth profile, and division by positive `t`.
The profile argument is positive even when `x = 0`, because `α > 0`. -/
theorem dirichlet_strictMono_degree {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    StrictMonoOn (fun x => dirichlet α x t) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hxNonnegative : 0 ≤ x := hx
  have hyNonnegative : 0 ≤ y := hy
  -- Express the branch in terms of the profile from the preceding file.
  have hRepresentation (z : ℝ) (hz : 0 ≤ z) :
      dirichlet α z t = cothProfile ((z + α / 2) * t) / t + α / 2 := by
    rw [dirichlet_eq_shiftedCoth hα hz ht]
    dsimp [shiftedCoth, cothProfile]
    field_simp
    ring
  change dirichlet α x t < dirichlet α y t
  rw [hRepresentation x hxNonnegative, hRepresentation y hyNonnegative]
  -- The shifted, scaled arguments stay positive and retain the degree order.
  have hArgumentX : 0 < (x + α / 2) * t :=
    mul_pos (by linarith only [hxNonnegative, hα]) ht
  have hArgumentY : 0 < (y + α / 2) * t :=
    mul_pos (by linarith only [hyNonnegative, hα]) ht
  have hArgumentOrder : (x + α / 2) * t < (y + α / 2) * t :=
    mul_lt_mul_of_pos_right (by linarith only [hxy] : x + α / 2 < y + α / 2) ht
  have hProfileOrder := cothProfile_strictMono hArgumentX hArgumentY hArgumentOrder
  have hQuotientOrder := div_lt_div_of_pos_right hProfileOrder ht
  linarith only [hQuotientOrder]

/-! ## The Neumann branch: compute the derivative and check its sign -/

/-- The derivative of the Neumann expression with respect to its real degree.

Writing `W = exp ((2x + α)t)`, the numerator is
`(W - 1) * (x² W + (x + α)²) + 2t x(x + α) W (2x + α)`.
This form makes positivity transparent when `x > 0` and `t > 0`.

The quotient rule is valid also at `x = 0`: for `α > 0` and `x ≥ 0`,
the original denominator `x W + x + α` is positive. This endpoint case
will supply continuity on the closed half-line in the next theorem. -/
lemma neumann_hasDerivAt_degree {α x t : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (_ht : 0 < t) :
    HasDerivAt (fun y => neumann α y t)
      (((Real.exp ((2 * x + α) * t) - 1) *
          (x ^ 2 * Real.exp ((2 * x + α) * t) + (x + α) ^ 2) +
        2 * t * x * (x + α) * Real.exp ((2 * x + α) * t) * (2 * x + α)) /
        (x * Real.exp ((2 * x + α) * t) + x + α) ^ 2) x := by
  -- Differentiate the exponent, then apply the chain rule for exp.
  have hExponentDerivative :
      HasDerivAt (fun y : ℝ => (2 * y + α) * t) (2 * t) x := by
    simpa using (((hasDerivAt_id x).const_mul 2).add_const α).mul_const t
  have hExponentialDerivative := hExponentDerivative.exp
  -- Apply the product and sum rules to the numerator and denominator separately.
  have hNumeratorDerivative :=
    ((hasDerivAt_id x).mul ((hasDerivAt_id x).add_const α)).mul
      (hExponentialDerivative.sub_const 1)
  have hDenominatorDerivative :=
    (((hasDerivAt_id x).mul hExponentialDerivative).add (hasDerivAt_id x)).add_const α
  have hDenominatorPositive :
      0 < x * Real.exp ((2 * x + α) * t) + x + α := by positivity
  -- Use the quotient rule, then rearrange its numerator into the displayed form.
  convert hNumeratorDerivative.div hDenominatorDerivative hDenominatorPositive.ne' using 1
  · rfl
  · apply congrArg (fun z : ℝ => z / (x * Real.exp ((2 * x + α) * t) + x + α) ^ 2)
    dsimp
    ring

/-- At fixed positive time, the Neumann expression is strictly increasing
on the nonnegative real degrees, including its zero mode at `x = 0`.

The derivative criterion on `[0, ∞)` requires continuity at every point of
that interval and a positive derivative only on its interior `(0, ∞)`.
The preceding derivative formula provides both facts. -/
theorem neumann_strictMono_degree {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    StrictMonoOn (fun x => neumann α x t) (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  -- Differentiability supplies continuity, including at the endpoint x = 0.
  · intro x hx
    exact (neumann_hasDerivAt_degree hα hx ht).continuousAt.continuousWithinAt
  -- In the interior, every factor in the derivative has the required sign.
  · intro x hx
    have hxPositive : 0 < x := by simpa using hx
    rw [(neumann_hasDerivAt_degree hα hxPositive.le ht).deriv]
    have hRatePositive : 0 < 2 * x + α := by linarith only [hxPositive, hα]
    have hExponentialAboveOne : 1 < Real.exp ((2 * x + α) * t) :=
      Real.one_lt_exp_iff.mpr (mul_pos hRatePositive ht)
    have hExponentialGap : 0 < Real.exp ((2 * x + α) * t) - 1 :=
      sub_pos.mpr hExponentialAboveOne
    -- The numerator is a sum of two positive terms; the denominator is a square
    -- of the positive original denominator.
    have hFirstTerm : 0 < (Real.exp ((2 * x + α) * t) - 1) *
        (x ^ 2 * Real.exp ((2 * x + α) * t) + (x + α) ^ 2) := by positivity
    have hSecondTerm : 0 <
        2 * t * x * (x + α) * Real.exp ((2 * x + α) * t) * (2 * x + α) := by
      positivity
    have hDenominatorSquare :
        0 < (x * Real.exp ((2 * x + α) * t) + x + α) ^ 2 := by positivity
    exact div_pos (add_pos hFirstTerm hSecondTerm) hDenominatorSquare

end Steklov
