module

public import Steklov.MultiplicityDerivativeBounds
public import Steklov.QuadraticTaylor

/-!
# A finite Taylor remainder for the multiplicity defect

Let `P` denote the source's polynomial `P_n`, with `d = n - 1 ≥ 2`.
The previous files give a pointwise bound for its third derivative.
Here that bound is made uniform on a positive interval `[l, u]`:
replace `P(y)` by `P(u)` and the denominator `y³` by `l³`.

Applying the quadratic Taylor lemma then gives, for any two points
`κ` and `x` in that interval, an error at most
`P(u) d³/l³ * |x - κ|³`. The factor `6` in the derivative bound
cancels the factorial `3!` in Taylor's remainder.

## Apply Taylor twice to the source's defect

The exact polynomial expression for `F_n` is
`P(κ + a) + P(κ - a - 1) - 2P(κ)`. Choose the positive interval
`[κ - a - 1, κ + a]` and expand both endpoint values at `κ`.
The increments `a` and `-a - 1` sum to `-1`, and half the sum of
their squares is `a² + a + 1/2`. Thus the leading terms are

`F_n = -P'(κ) + (a² + a + 1/2)P''(κ) + error`.

The final theorem bounds the error by the sum of the two cubic
remainders, without asymptotic notation. Its range `κ ≥ 3`, `a ≤ κ - 2`
ensures that the lower endpoint is positive. Normalization by the
discrete multiplicity `m_κ` is prepared in the next files.
-/

@[expose] public section

namespace Steklov

open Set

/-- The interpolation polynomial is smooth on all of ℝ for every natural
dimension parameter. Its formula is a finite product of affine factors
and a coefficient with a constant factorial denominator. -/
lemma multiplicityPolynomial_contDiff (d : ℕ) : ContDiff ℝ ⊤ (multiplicityPolynomial d) := by
  unfold multiplicityPolynomial
  fun_prop

/-- Bound `|P'''(y)|` uniformly for `y ∈ [l, u]` with `l > 0`.
Start with `6P(y)d³/y³`, use monotonicity to replace `P(y)` by `P(u)`,
and use `y ≥ l` to enlarge the reciprocal denominator to `1/l³`. -/
theorem multiplicityPolynomial_third_interval {d : ℕ} (hd : 2 ≤ d)
    {l u y : ℝ} (hl : 0 < l) (hy : y ∈ Icc l u) :
    |deriv (deriv (deriv (multiplicityPolynomial d))) y| ≤
      6 * multiplicityPolynomial d u * (d : ℝ)^3 / l^3 := by
  have hPointPositive : 0 < y := hl.trans_le hy.1
  have hUpperPositive : 0 < u := hPointPositive.trans_le hy.2
  have hUpperPolynomialPositive := multiplicityPolynomial_pos hd hUpperPositive
  have hPolynomialComparison :=
    multiplicityPolynomial_monotoneOn hd hPointPositive.le hUpperPositive.le hy.2
  calc
    _ ≤ 6 * multiplicityPolynomial d y * (d : ℝ)^3 / y^3 :=
      multiplicityPolynomial_third_bound hd hPointPositive
    _ ≤ 6 * multiplicityPolynomial d u * (d : ℝ)^3 / y^3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPolynomialComparison (by norm_num))
        (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hl 3)
      (pow_le_pow_left₀ hl.le hy.1 3)

/-- For any base point `κ` and evaluation point `x` in a positive interval
`[l, u]`, the quadratic Taylor error is at most `P(u)d³/l³ * |x - κ|³`.
The joining interval lies in `[l, u]` in either endpoint order. Apply
the uniform third-derivative bound there and cancel Taylor's factor `6`. -/
theorem multiplicityPolynomial_taylor_error {d : ℕ} (hd : 2 ≤ d)
    {l u κ x : ℝ} (hl : 0 < l) (hκ : κ ∈ Icc l u) (hx : x ∈ Icc l u) :
    |multiplicityPolynomial d x - (multiplicityPolynomial d κ +
      (x - κ) * deriv (multiplicityPolynomial d) κ +
      (x - κ)^2 / 2 * deriv (deriv (multiplicityPolynomial d)) κ)| ≤
      (multiplicityPolynomial d u * (d : ℝ)^3 / l^3) * |x - κ|^3 := by
  have hThirdDerivativeBound : ∀ y ∈ uIcc κ x,
      |deriv (deriv (deriv (multiplicityPolynomial d))) y| ≤
        6 * multiplicityPolynomial d u * (d : ℝ)^3 / l^3 := by
    intro y hy
    apply multiplicityPolynomial_third_interval hd hl
    -- Check the joining interval in either order, including negative increments.
    rcases le_total κ x with hForward | hBackward
    · rw [uIcc_of_le hForward] at hy
      exact ⟨hκ.1.trans hy.1, hy.2.trans hx.2⟩
    · rw [uIcc_of_ge hBackward] at hy
      exact ⟨hx.1.trans hy.1, hy.2.trans hκ.2⟩
  have hTaylorBound := quadratic_taylor_error (x₀ := κ) (x := x)
    ((multiplicityPolynomial_contDiff d).of_le (by simp)) hThirdDerivativeBound
  calc
    _ ≤ _ := hTaylorBound
    _ = _ := by ring

/-- The source's two-increment Taylor expansion of the defect, with an
explicit cubic error before division by `m_κ`.
Expand at `κ` with increments `a` and `-a - 1`, sum the remainders,
and use their absolute-value bounds. The resulting coefficient of
`P''(κ)` is `a² + a + 1/2`, while the linear coefficient is `-1`. -/
theorem crossingMultiplicityDefect_taylor_error {d κ a : ℕ}
    (hd : 2 ≤ d) (hκ : 3 ≤ κ) (haκ : a ≤ κ - 2) :
    |((crossingMultiplicityDefect d κ a : ℤ) : ℝ) +
      deriv (multiplicityPolynomial d) κ -
      ((a : ℝ)^2 + a + 1 / 2) * deriv (deriv (multiplicityPolynomial d)) κ| ≤
      (multiplicityPolynomial d ((κ : ℝ) + a) * (d : ℝ)^3 /
        ((κ : ℝ) - a - 1)^3) * ((a : ℝ)^3 + ((a : ℝ) + 1)^3) := by
  have hOffsetNonnegative : (0 : ℝ) ≤ a := by positivity
  have hOffsetRangeReal : (a : ℝ) + 2 ≤ κ := by exact_mod_cast (show a + 2 ≤ κ by omega)
  have hLowerPositive : (0 : ℝ) < (κ : ℝ) - a - 1 := by linarith
  -- Both evaluation points and the center lie in the same positive interval.
  have hCenterInInterval : (κ : ℝ) ∈ Icc ((κ : ℝ) - a - 1) ((κ : ℝ) + a) := by
    constructor <;> linarith
  have hUpperInInterval : (κ : ℝ) + a ∈ Icc ((κ : ℝ) - a - 1) ((κ : ℝ) + a) := by
    constructor <;> linarith
  have hLowerInInterval : (κ : ℝ) - a - 1 ∈ Icc ((κ : ℝ) - a - 1) ((κ : ℝ) + a) := by
    constructor <;> linarith
  have hUpperTaylorBound :=
    multiplicityPolynomial_taylor_error hd hLowerPositive hCenterInInterval hUpperInInterval
  have hLowerTaylorBound :=
    multiplicityPolynomial_taylor_error hd hLowerPositive hCenterInInterval hLowerInInterval
  have hUpperIncrement : (κ : ℝ) + a - κ = (a : ℝ) := by ring
  have hLowerIncrement : (κ : ℝ) - a - 1 - κ = -((a : ℝ) + 1) := by ring
  rw [hUpperIncrement, abs_of_nonneg hOffsetNonnegative] at hUpperTaylorBound
  rw [hLowerIncrement, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (a : ℝ) + 1)]
    at hLowerTaylorBound
  -- The defect error is exactly the sum of the two individual Taylor errors.
  have hErrorDecomposition : ((crossingMultiplicityDefect d κ a : ℤ) : ℝ) +
      deriv (multiplicityPolynomial d) κ -
      ((a : ℝ)^2 + a + 1 / 2) * deriv (deriv (multiplicityPolynomial d)) κ =
      (multiplicityPolynomial d ((κ : ℝ) + a) - (multiplicityPolynomial d κ +
        (a : ℝ) * deriv (multiplicityPolynomial d) κ +
        (a : ℝ)^2 / 2 * deriv (deriv (multiplicityPolynomial d)) κ)) +
      (multiplicityPolynomial d ((κ : ℝ) - a - 1) - (multiplicityPolynomial d κ +
        (-((a : ℝ) + 1)) * deriv (multiplicityPolynomial d) κ +
        (-((a : ℝ) + 1))^2 / 2 * deriv (deriv (multiplicityPolynomial d)) κ)) := by
    rw [crossingMultiplicityDefect_polynomial hd hκ haκ]
    ring
  rw [hErrorDecomposition]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add hUpperTaylorBound hLowerTaylorBound
    _ = _ := by ring

end Steklov
