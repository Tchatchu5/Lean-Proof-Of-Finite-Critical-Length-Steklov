module

public import Steklov.MultiplicityPolynomial
public import Mathlib.Analysis.Calculus.LogDeriv

/-!
# The first derivative and logarithmic slope of the multiplicity polynomial

For `d = n - 1 ≥ 2` and `x > 0`, the interpolation polynomial `P(x)`
is positive. Its logarithmic derivative is therefore `P'(x)/P(x)`.
The product formula turns it into a sum of `d` reciprocal factors:

`2/(2x + d - 2) + ∑ r = 0, ..., d - 2, 1/(x + r)`.

The first term is also `1/(x + (d - 2)/2)`. Thus each term is a
nonnegative shift of `1/x`, making the slope no larger than `d/x`.

## Quantify the effect of each shift

For `c ≥ 0`, the exact reciprocal difference is
`1/x - 1/(x + c) = c/(x(x + c))`. It lies between zero and `c/x²`.
Every shift in the polynomial is at most `d`, so adding the `d` errors
gives `0 ≤ d/x - P'(x)/P(x) ≤ d²/x²`.

This is the source's first logarithmic-derivative estimate. The next
file treats higher powers of the same reciprocals, allowing later files
to differentiate the slope and obtain second and third derivatives.
-/

@[expose] public section

namespace Steklov

open Finset

/-- The sum of reciprocal linear factors in the source's logarithmic
derivative of `P_n`, with `d = n - 1`. The leading factor contributes
`2/(2x + d - 2)` and the consecutive product contributes `d - 1` terms. -/
noncomputable def multiplicityLogSlope (d : ℕ) (x : ℝ) : ℝ :=
  2 / (2 * x + d - 2) + ∑ r ∈ range (d - 1), 1 / (x + (r : ℝ))

/-- The interpolation formula is differentiable on all of ℝ: it is a
finite product of affine functions divided by a fixed nonzero factorial. -/
lemma multiplicityPolynomial_differentiable (d : ℕ) :
    Differentiable ℝ (multiplicityPolynomial d) := by
  unfold multiplicityPolynomial
  fun_prop

/-- The interpolation polynomial is strictly positive for positive
arguments and `d ≥ 2`. Its existing leading-monomial lower bound is
strictly positive, which avoids a separate product-positivity argument. -/
lemma multiplicityPolynomial_pos {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 < x) :
    0 < multiplicityPolynomial d x := by
  exact lt_of_lt_of_le (mul_pos (by positivity) (pow_pos hx d))
    (multiplicityPolynomial_bounds hd hx.le).1

/-- The logarithmic derivative `P'(x)/P(x)` equals the explicit reciprocal
sum for `d ≥ 2`, `x > 0`. Positivity makes the factors nonzero; apply
the product rule for logarithmic derivatives to the leading coefficient
and the consecutive product, then differentiate each affine factor. -/
theorem multiplicityPolynomial_logDeriv {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 < x) :
    logDeriv (multiplicityPolynomial d) x = multiplicityLogSlope d x := by
  have hDimensionReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hCoefficientPositive : 0 < (2 * x + d - 2) / (d.factorial : ℝ) := by
    apply div_pos _ (by positivity)
    linarith
  have hProductPositive : 0 < ∏ r ∈ range (d - 1), (x + (r : ℝ)) := by
    apply prod_pos
    intros
    positivity
  have hCoefficientDerivative : HasDerivAt (fun y : ℝ => (2 * y + d - 2) / (d.factorial : ℝ))
      (2 / (d.factorial : ℝ)) x := by
    convert ((((hasDerivAt_id x).const_mul 2).add_const (d : ℝ)).sub_const 2).div_const
      (d.factorial : ℝ) using 1 <;> simp
  -- Split the logarithmic derivative of the coefficient times the product.
  change logDeriv (fun y : ℝ => ((2 * y + d - 2) / (d.factorial : ℝ)) *
    ∏ r ∈ range (d - 1), (y + (r : ℝ))) x = _
  rw [logDeriv_fun_mul x hCoefficientPositive.ne' hProductPositive.ne'
    hCoefficientDerivative.differentiableAt (by fun_prop)]
  have hCoefficientLogDerivative : logDeriv (fun y : ℝ => (2 * y + d - 2) / (d.factorial : ℝ)) x =
      2 / (2 * x + d - 2) := by
    rw [logDeriv_apply, hCoefficientDerivative.deriv]
    field_simp
  rw [hCoefficientLogDerivative, logDeriv_fun_prod (by intros; positivity) (by intros; fun_prop)]
  -- Each affine factor `y + r` has derivative one, hence slope `1/(x + r)`.
  unfold multiplicityLogSlope
  congr 1
  apply sum_congr rfl
  intro r hr
  have hFactorDerivative : HasDerivAt (fun y : ℝ => y + (r : ℝ)) 1 x := by
    simpa only [id_eq] using (hasDerivAt_id x).add_const (r : ℝ)
  rw [logDeriv_apply, hFactorDerivative.deriv]

/-- Recover the first derivative as `P'(x) = P(x) * multiplicityLogSlope d x`.
Multiply the logarithmic-derivative identity by the positive, hence nonzero,
polynomial value. This product form is useful for subsequent differentiation. -/
theorem multiplicityPolynomial_deriv {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 < x) :
    deriv (multiplicityPolynomial d) x = multiplicityPolynomial d x * multiplicityLogSlope d x := by
  have hLogDerivative := multiplicityPolynomial_logDeriv hd hx
  rw [logDeriv_apply] at hLogDerivative
  have hPolynomialPositive := multiplicityPolynomial_pos hd hx
  simpa only [mul_comm] using (div_eq_iff hPolynomialPositive.ne').mp hLogDerivative

/-- A nonnegative shift `c` decreases `1/x` by a quantity between zero
and `c/x²`, for `x > 0`. Use the exact difference `c/(x(x + c))`
and compare its positive denominator with `x²`. -/
lemma reciprocal_shift_error {x c : ℝ} (hx : 0 < x) (hc : 0 ≤ c) :
    0 ≤ 1 / x - 1 / (x + c) ∧ 1 / x - 1 / (x + c) ≤ c / x^2 := by
  have hExactDifference : 1 / x - 1 / (x + c) = c / (x * (x + c)) := by
    field_simp
    ring
  rw [hExactDifference]
  constructor
  · positivity
  · apply (div_le_div_iff₀ (by positivity : 0 < x * (x + c)) (by positivity : 0 < x^2)).2
    nlinarith [mul_nonneg (sq_nonneg c) hx.le]

/-- Compare the logarithmic slope with `d/x`, the slope of the leading
monomial. The difference is nonnegative and at most `d²/x²`.
Rewrite the leading reciprocal with shift `(d - 2)/2`; all `d` shifts
are nonnegative and at most `d`, so each contributes at most `d/x²`. -/
theorem multiplicityLogSlope_error {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 < x) :
    0 ≤ (d : ℝ) / x - multiplicityLogSlope d x ∧
    (d : ℝ) / x - multiplicityLogSlope d x ≤ (d : ℝ)^2 / x^2 := by
  have hDimensionReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let c := ((d : ℝ) - 2) / 2
  have hShiftNonnegative : 0 ≤ c := by
    dsimp [c]
    linarith only [hDimensionReal]
  have hShiftBound : c ≤ d := by
    dsimp [c]
    linarith only [hDimensionReal]
  have hLeadingError := reciprocal_shift_error hx hShiftNonnegative
  have hLeadingErrorBound : 1 / x - 1 / (x + c) ≤ (d : ℝ) / x^2 :=
    hLeadingError.2.trans (div_le_div_of_nonneg_right hShiftBound (sq_nonneg x))
  -- Each factor in the consecutive product satisfies the same error bound.
  have hFactorError (r : ℕ) (hr : r ∈ range (d - 1)) :
      0 ≤ 1 / x - 1 / (x + (r : ℝ)) ∧
      1 / x - 1 / (x + (r : ℝ)) ≤ (d : ℝ) / x^2 := by
    have hReciprocalError := reciprocal_shift_error hx (Nat.cast_nonneg r)
    have hIndexBound : (r : ℝ) ≤ d := by
      have hRangeBound := mem_range.mp hr
      exact_mod_cast (show r ≤ d by omega)
    exact ⟨hReciprocalError.1,
      hReciprocalError.2.trans (div_le_div_of_nonneg_right hIndexBound (sq_nonneg x))⟩
  have hSumNonnegative : 0 ≤ ∑ r ∈ range (d - 1), (1 / x - 1 / (x + (r : ℝ))) :=
    sum_nonneg (fun r hr => (hFactorError r hr).1)
  have hSumErrorBound : (∑ r ∈ range (d - 1), (1 / x - 1 / (x + (r : ℝ)))) ≤
      (d - 1 : ℕ) * ((d : ℝ) / x^2) := by
    calc
      _ ≤ ∑ _r ∈ range (d - 1), ((d : ℝ) / x^2) :=
        sum_le_sum (fun r hr => (hFactorError r hr).2)
      _ = _ := by simp
  have hFactorCountCast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hLeadingReciprocalIdentity : 2 / (2 * x + d - 2) = 1 / (x + c) := by
    have hDenominatorIdentity : 2 * x + d - 2 = 2 * (x + c) := by
      dsimp [c]
      ring
    rw [hDenominatorIdentity]
    field_simp
  -- There are exactly `1 + (d - 1) = d` reciprocal errors to sum.
  have hErrorDecomposition : (d : ℝ) / x - multiplicityLogSlope d x =
      (1 / x - 1 / (x + c)) +
        ∑ r ∈ range (d - 1), (1 / x - 1 / (x + (r : ℝ))) := by
    unfold multiplicityLogSlope
    rw [hLeadingReciprocalIdentity, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
      hFactorCountCast]
    ring
  rw [hErrorDecomposition]
  constructor
  · linarith only [hLeadingError.1, hSumNonnegative]
  · calc
      _ ≤ (d : ℝ) / x^2 + (d - 1 : ℕ) * ((d : ℝ) / x^2) :=
        add_le_add hLeadingErrorBound hSumErrorBound
      _ = _ := by
        rw [hFactorCountCast]
        ring

end Steklov
