module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Hyperbolic comparison functions

The annulus expressions can be rewritten using hyperbolic functions. This file
provides the two scalar profiles used in those rewritings and in the comparison
root equations:

* `tanhProfile x = x * tanh x`;
* `cothProfile x = x * coth x`, expressed as a quotient of `cosh` and `sinh`.

The variable `x` here is the argument of a profile. In later applications it is
often a product of a shifted degree and logarithmic radius, rather than the
degree variable from `Annulus.lean` itself.

## Domain and role in the proof

Both profiles are strictly increasing on `(0, ∞)`. This will make their positive
comparison roots unique and allow inequalities between function values to be
converted into inequalities between arguments. The `tanh` profile enters the
Neumann comparison equation; the `coth` profile enters the Dirichlet equation.

We use `cothProfile` on positive arguments, where its denominator is positive.
At zero, Lean's total division makes the displayed expression evaluate to zero;
the bounds and monotonicity statements below concern positive arguments.

## Proof outline

1. Compute each derivative using the quotient rule and `cosh² x - sinh² x = 1`.
2. Show the derivatives are positive on `(0, ∞)`.
3. Express both profiles in exponentials to connect them to the annulus formulas.
4. Prove `1 < cothProfile x < x + 1` for `x > 0`. These inequalities help bracket
   the Dirichlet comparison root in later files.
-/

@[expose] public section
namespace Steklov

/-- The comparison function `x * tanh x`, written using `sinh` and `cosh`.
Its denominator is positive for every real `x`. Positive arguments are the
domain used for monotonicity and the comparison-root equations. -/
noncomputable def tanhProfile (x : ℝ) : ℝ := x * Real.sinh x / Real.cosh x

/-- The comparison function `x * coth x`, written as `x * cosh x / sinh x`.
The intended domain is `x > 0`, so `sinh x > 0`. Keeping the quotient explicit
lets the proofs use Mathlib's derivative and exponential identities directly. -/
noncomputable def cothProfile (x : ℝ) : ℝ := x * Real.cosh x / Real.sinh x

/-! ## Derivative formulas -/

/-- The derivative of `x * coth x` is
`(cosh x * sinh x - x) / sinh² x` on the positive axis.

`HasDerivAt` records both differentiability and the value of the derivative.
The numerator simplifies by the identity `cosh² x - sinh² x = 1`. -/
lemma cothProfile_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt cothProfile
      ((Real.cosh x * Real.sinh x - x) / Real.sinh x ^ 2) x := by
  have hDenominator : Real.sinh x ≠ 0 := (Real.sinh_pos_iff.mpr hx).ne'
  have hNumerator := (hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)
  have hQuotient := hNumerator.div (Real.hasDerivAt_sinh x) hDenominator
  -- Apply the quotient rule, then identify the simplified derivative numerator.
  convert hQuotient using 1
  · rfl
  · apply congrArg (fun z : ℝ => z / Real.sinh x ^ 2)
    dsimp
    have hIdentity := congrArg (fun z : ℝ => x * z) (Real.cosh_sq_sub_sinh_sq x)
    nlinarith only [hIdentity]

/-- The derivative of `x * tanh x` is
`(sinh x * cosh x + x) / cosh² x` for every real `x`.
As in the `coth` case, the quotient rule simplifies using `cosh² x - sinh² x = 1`. -/
lemma tanhProfile_hasDerivAt (x : ℝ) :
    HasDerivAt tanhProfile
      ((Real.sinh x * Real.cosh x + x) / Real.cosh x ^ 2) x := by
  have hNumerator := (hasDerivAt_id x).mul (Real.hasDerivAt_sinh x)
  have hQuotient := hNumerator.div
    (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  convert hQuotient using 1
  · rfl
  · apply congrArg (fun z : ℝ => z / Real.cosh x ^ 2)
    dsimp
    have hIdentity := congrArg (fun z : ℝ => x * z) (Real.cosh_sq_sub_sinh_sq x)
    nlinarith only [hIdentity]

/-! ## Strict increase on the positive axis -/

/-- The Dirichlet comparison profile `x * coth x` is strictly increasing for
positive `x`.

Its derivative denominator is positive. For the numerator, `sinh (2x) > 2x`
and the double-angle formula give `cosh x * sinh x > x`. -/
theorem cothProfile_strictMono : StrictMonoOn cothProfile (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro x hx
    -- Differentiability gives continuity on the positive interval.
    exact (cothProfile_hasDerivAt hx).continuousAt.continuousWithinAt
  · intro x hx
    have hxPositive : 0 < x := by simpa using hx
    have hSinhPositive : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hxPositive
    have hNumerator : 0 < Real.cosh x * Real.sinh x - x := by
      have hDoubleAngle := Real.self_lt_sinh_iff.mpr
        (show 0 < 2 * x by linarith only [hxPositive])
      rw [Real.sinh_two_mul] at hDoubleAngle
      linarith only [hDoubleAngle]
    rw [(cothProfile_hasDerivAt hxPositive).deriv]
    exact div_pos hNumerator (sq_pos_of_pos hSinhPositive)

/-- The Neumann comparison profile `x * tanh x` is strictly increasing for
positive `x`. In its derivative formula, both the numerator terms and the
denominator are positive on this interval. -/
theorem tanhProfile_strictMono : StrictMonoOn tanhProfile (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro x hx
    exact (tanhProfile_hasDerivAt x).continuousAt.continuousWithinAt
  · intro x hx
    have hxPositive : 0 < x := by simpa using hx
    have hSinhPositive : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hxPositive
    have hCoshPositive : 0 < Real.cosh x := Real.cosh_pos x
    have hNumerator : 0 < Real.sinh x * Real.cosh x + x :=
      add_pos (mul_pos hSinhPositive hCoshPositive) hxPositive
    rw [(tanhProfile_hasDerivAt x).deriv]
    exact div_pos hNumerator (sq_pos_of_pos hCoshPositive)

/-! ## Exponential forms of the hyperbolic expressions -/

/-- On positive arguments, `coth x = (exp (2x) + 1) / (exp (2x) - 1)`.
The assumptions ensure that both denominators are nonzero, so clearing them
is legitimate. The remaining identity follows from the definitions of `sinh`
and `cosh`, together with `exp (2x) = exp x * exp x`. -/
theorem cosh_div_sinh_eq_exp {x : ℝ} (hx : 0 < x) :
    Real.cosh x / Real.sinh x = (Real.exp (2 * x) + 1) / (Real.exp (2 * x) - 1) := by
  have hSinhDenominator : Real.sinh x ≠ 0 := (Real.sinh_pos_iff.mpr hx).ne'
  have hExponential : 1 < Real.exp (2 * x) :=
    Real.one_lt_exp_iff.mpr (show 0 < 2 * x by linarith only [hx])
  have hExpDenominator : Real.exp (2 * x) - 1 ≠ 0 := by
    linarith only [hExponential]
  apply (div_eq_div_iff hSinhDenominator hExpDenominator).mpr
  -- Expand the hyperbolic functions and use `exp (-x) = 1 / exp x`.
  rw [Real.cosh_eq, Real.sinh_eq, show 2 * x = x + x by ring, Real.exp_add,
    Real.exp_neg]
  field_simp

/-- For every real argument, `tanh x = (exp (2x) - 1) / (exp (2x) + 1)`.
Unlike the `coth` quotient, both denominators are positive for every real `x`. -/
theorem sinh_div_cosh_eq_exp (x : ℝ) :
    Real.sinh x / Real.cosh x = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
  have hCoshDenominator : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hExpDenominator : Real.exp (2 * x) + 1 ≠ 0 := by positivity
  apply (div_eq_div_iff hCoshDenominator hExpDenominator).mpr
  rw [Real.cosh_eq, Real.sinh_eq, show 2 * x = x + x by ring, Real.exp_add,
    Real.exp_neg]
  field_simp

/-- Rewrite the whole Neumann comparison profile in exponentials.
This is the preceding `tanh` identity multiplied by the argument `x`. -/
lemma tanhProfile_eq_exp (x : ℝ) :
    tanhProfile x = x * (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
  unfold tanhProfile
  rw [mul_div_assoc, sinh_div_cosh_eq_exp, mul_div_assoc]

/-- Rewrite the whole Dirichlet comparison profile in exponentials.
This is the preceding `coth` identity multiplied by the positive argument `x`. -/
lemma cothProfile_eq_exp {x : ℝ} (hx : 0 < x) :
    cothProfile x = x * (Real.exp (2 * x) + 1) / (Real.exp (2 * x) - 1) := by
  unfold cothProfile
  rw [mul_div_assoc, cosh_div_sinh_eq_exp hx, mul_div_assoc]

/-! ## Bounds used to bracket the Dirichlet comparison root -/

/-- For `x > 0`, the Dirichlet comparison profile is strictly less than `x + 1`.

After rewriting in exponentials, the desired inequality reduces to
`2x + 1 < exp (2x)`. This bound helps bracket roots and justify the paper's
explicit choice of the comparison parameter `s`. -/
theorem cothProfile_lt_add_one {x : ℝ} (hx : 0 < x) : cothProfile x < x + 1 := by
  rw [cothProfile_eq_exp hx]
  have hExponential := Real.add_one_lt_exp (show 2 * x ≠ 0 by linarith only [hx])
  have hDenominator : 0 < Real.exp (2 * x) - 1 := by
    linarith only [hExponential, hx]
  apply (div_lt_iff₀ hDenominator).mpr
  nlinarith only [hExponential]

/-- For `x > 0`, the Dirichlet comparison profile is strictly greater than one.

Consider `difference x = x * cosh x - sinh x`. Its value at zero is zero and its
derivative is `x * sinh x`, which is positive for `x > 0`. Thus `difference x`
is positive there. Dividing by the positive `sinh x` gives the desired bound. -/
theorem one_lt_cothProfile {x : ℝ} (hx : 0 < x) : 1 < cothProfile x := by
  let difference : ℝ → ℝ := fun y => y * Real.cosh y - Real.sinh y
  have hDifferenceDerivative : ∀ z : ℝ, HasDerivAt difference
      (z * Real.sinh z) z := by
    intro z
    convert ((hasDerivAt_id z).mul (Real.hasDerivAt_cosh z)).sub
      (Real.hasDerivAt_sinh z) using 1
    · rfl
    · simp
  have hDifferenceIncreasing : StrictMonoOn difference (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · intro z hz
      exact (hDifferenceDerivative z).continuousAt.continuousWithinAt
    · intro z hz
      have hzPositive : 0 < z := by simpa using hz
      rw [(hDifferenceDerivative z).deriv]
      exact mul_pos hzPositive (Real.sinh_pos_iff.mpr hzPositive)
  -- Compare the positive argument with zero, where the difference vanishes.
  have hDifference := hDifferenceIncreasing (show (0 : ℝ) ∈ Set.Ici 0 by simp) hx.le hx
  have hPositive : 0 < x * Real.cosh x - Real.sinh x := by
    simpa only [difference, zero_mul, Real.sinh_zero, sub_zero] using hDifference
  unfold cothProfile
  apply (lt_div_iff₀ (Real.sinh_pos_iff.mpr hx)).mpr
  simpa only [one_mul] using sub_pos.mp hPositive

end Steklov
