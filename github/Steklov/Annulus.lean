module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The two explicit annulus expressions

This file introduces the real-valued Dirichlet and Neumann expressions from
Proposition `SD SN` of `Steklov_critical_lengths_leo_style.tex` and proves the
properties collected in its Lemma `monotone`.

## Parameters and notation

* `α = n - 2` encodes the dimension; the geometric problem has `α > 0`.
* `x` is the degree. Integer degrees label the spherical harmonics. Allowing
  real degrees `x ≥ 0` will later let us locate and count crossings of a level.
* `t = log R = log (1 + L / 2)` is the logarithmic radius, where `L` is the
  meridian length. Thus positive lengths correspond to `t > 0`, and
  `R^(2x+α) = exp ((2x+α)t)` explains the exponentials in the definitions.

We work with explicit functions of real variables. The geometric identification
with mixed boundary-value spectra is a separate formalization obligation.

## Proof outline

First rewrite each expression as its limiting level `x + α` plus or minus a
correction. Positivity of the correction places the two branches on opposite
sides of that level. For the Dirichlet branch and positive-degree Neumann
branches, the correction denominators grow with `t`, so the corrections decrease
to zero. This proves both time monotonicity and the limits.

The degree-zero Neumann expression is constantly zero. Consequently its strict
time monotonicity and limit `x + α` are stated only for `x > 0`.
-/

@[expose] public section

namespace Steklov

/-- The explicit Dirichlet branch at degree `x` and logarithmic radius `t`.

The intended domain is `α > 0`, `x ≥ 0`, `t > 0`. On that domain the denominator
is positive. The definition itself is a total real-valued function, as usual in
Lean: hypotheses ensuring the intended domain appear in the lemmas below. -/
noncomputable def dirichlet (α x t : ℝ) : ℝ :=
  ((x + α) * Real.exp ((2 * x + α) * t) + x) /
    (Real.exp ((2 * x + α) * t) - 1)

/-- The explicit Neumann branch at degree `x` and logarithmic radius `t`.

For `α > 0` and `x ≥ 0` its denominator is positive. Degree zero gives the
constant zero branch; positive degrees give positive values when `t > 0`. -/
noncomputable def neumann (α x t : ℝ) : ℝ :=
  x * (x + α) * (Real.exp ((2 * x + α) * t) - 1) /
    (x * Real.exp ((2 * x + α) * t) + x + α)

/-! ## Positivity facts used in the proofs -/

/-- On the intended domain the exponential factor is greater than one,
so the Dirichlet denominator `exp ((2x+α)t) - 1` is positive. -/
private lemma radius_gt_one {α x t : ℝ} (hα : 0 < α) (hx : 0 ≤ x)
    (ht : 0 < t) : 1 < Real.exp ((2 * x + α) * t) := by
  have hRate : 0 < 2 * x + α := by linarith only [hα, hx]
  have hExponent : 0 < (2 * x + α) * t := mul_pos hRate ht
  exact Real.one_lt_exp_iff.mpr hExponent

/-- The Neumann denominator stays positive because its exponential term and
degree term are nonnegative, and the dimension term `α` is strictly positive. -/
private lemma neumann_denominator_pos {α x t : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    0 < x * Real.exp ((2 * x + α) * t) + x + α := by
  have hExponential : 0 < Real.exp ((2 * x + α) * t) := Real.exp_pos _
  positivity

/-! ## Rewriting each branch around its limiting level -/

/-- The Dirichlet expression is `x + α` plus an explicit positive correction.

This is the first gap identity in the source's Lemma `monotone`. It is the
starting point for the upper-branch inequality, time monotonicity, and limit. -/
theorem dirichlet_gap {α x t : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (ht : 0 < t) :
    dirichlet α x t = x + α + (2 * x + α) /
      (Real.exp ((2 * x + α) * t) - 1) := by
  have hExponential := radius_gt_one hα hx ht
  have hDenominator : Real.exp ((2 * x + α) * t) - 1 ≠ 0 := by
    linarith only [hExponential]
  unfold dirichlet
  -- Clear the nonzero denominator, then check the polynomial identity.
  apply (div_eq_iff hDenominator).mpr
  conv_rhs => rw [add_mul, div_mul_cancel₀ _ hDenominator]
  ring

/-- The Neumann expression is `x + α` multiplied by one minus a positive
correction. This is the second gap identity in Lemma `monotone`.

Keeping `x + α` outside the parentheses makes the later time-monotonicity and
limit proofs direct comparisons of the correction fractions. -/
theorem neumann_gap {α x t : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (_ht : 0 < t) :
    neumann α x t = (x + α) * (1 - (2 * x + α) /
      (x * Real.exp ((2 * x + α) * t) + x + α)) := by
  have hDenominator := neumann_denominator_pos (t := t) hα hx
  unfold neumann
  -- The rational identity follows after clearing the positive denominator.
  field_simp [hDenominator.ne']
  ring

/-! ## Signs and comparison with the limiting level -/

/-- At every positive time, the Dirichlet branch lies strictly above `x + α`.
The statement includes degree zero. -/
theorem dirichlet_gt_limit {α x t : ℝ} (hα : 0 < α) (hx : 0 ≤ x)
    (ht : 0 < t) : x + α < dirichlet α x t := by
  rw [dirichlet_gap hα hx ht]
  have hExponential := radius_gt_one hα hx ht
  have hRate : 0 < 2 * x + α := by linarith only [hα, hx]
  have hDenominator : 0 < Real.exp ((2 * x + α) * t) - 1 := by
    linarith only [hExponential]
  have hCorrection : 0 < (2 * x + α) / (Real.exp ((2 * x + α) * t) - 1) :=
    div_pos hRate hDenominator
  linarith only [hCorrection]

/-- At every positive time, the Neumann branch lies strictly below `x + α`.
This also includes degree zero, where the expression is zero and `α > 0`. -/
theorem neumann_lt_limit {α x t : ℝ} (hα : 0 < α) (hx : 0 ≤ x)
    (ht : 0 < t) : neumann α x t < x + α := by
  rw [neumann_gap hα hx ht]
  have hLevel : 0 < x + α := by linarith only [hx, hα]
  have hRate : 0 < 2 * x + α := by linarith only [hx, hα]
  have hDenominator := neumann_denominator_pos (t := t) hα hx
  have hCorrection : 0 < (2 * x + α) /
      (x * Real.exp ((2 * x + α) * t) + x + α) := div_pos hRate hDenominator
  -- Multiplying a positive level by `1 - correction` lowers its value.
  nlinarith only [mul_pos hLevel hCorrection]

/-- The Neumann branch in degree zero is identically zero.
The `[simp]` attribute lets Lean use this identity automatically when simplifying. -/
@[simp] theorem neumann_zero (α t : ℝ) : neumann α 0 t = 0 := by
  simp [neumann]

/-- Every positive-degree Neumann value is positive at positive time.
This uses the original quotient rather than the gap identity: both its
numerator and denominator have an immediate positive factorization. -/
theorem neumann_pos {α x t : ℝ} (hα : 0 < α) (hx : 0 < x)
    (ht : 0 < t) : 0 < neumann α x t := by
  have hExponential := radius_gt_one hα hx.le ht
  have hShiftedDegree : 0 < x + α := add_pos hx hα
  have hExponentialGap : 0 < Real.exp ((2 * x + α) * t) - 1 := by
    linarith only [hExponential]
  have hNumerator : 0 < x * (x + α) * (Real.exp ((2 * x + α) * t) - 1) :=
    mul_pos (mul_pos hx hShiftedDegree) hExponentialGap
  have hDenominator := neumann_denominator_pos (t := t) hα hx.le
  unfold neumann
  exact div_pos hNumerator hDenominator

/-! ## Monotonicity as the length increases -/

/-- For each fixed nonnegative degree, the Dirichlet branch strictly decreases
on positive times. Its correction has a fixed positive numerator and a
strictly increasing positive denominator. -/
theorem dirichlet_strictAnti {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    StrictAntiOn (dirichlet α x) (Set.Ioi 0) := by
  intro t ht u hu htu
  rw [dirichlet_gap hα hx ht, dirichlet_gap hα hx hu]
  have hRate : 0 < 2 * x + α := by linarith only [hα, hx]
  have hExponential : Real.exp ((2 * x + α) * t) < Real.exp ((2 * x + α) * u) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left htu hRate)
  have hAtEarlierTime := radius_gt_one hα hx ht
  have hEarlierDenominator : 0 < Real.exp ((2 * x + α) * t) - 1 := by
    linarith only [hAtEarlierTime]
  have hDenominatorGrowth : Real.exp ((2 * x + α) * t) - 1 <
      Real.exp ((2 * x + α) * u) - 1 := by linarith only [hExponential]
  have hCorrection : (2 * x + α) / (Real.exp ((2 * x + α) * u) - 1) <
      (2 * x + α) / (Real.exp ((2 * x + α) * t) - 1) :=
    div_lt_div_of_pos_left hRate hEarlierDenominator hDenominatorGrowth
  linarith only [hCorrection]

/-- For each fixed positive degree, the Neumann branch strictly increases
on positive times. The correction is subtracted, so its decrease makes the
Neumann value increase. Degree zero is excluded because it is constant. -/
theorem neumann_strictMono {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    StrictMonoOn (neumann α x) (Set.Ioi 0) := by
  intro t ht u hu htu
  rw [neumann_gap hα hx.le ht, neumann_gap hα hx.le hu]
  have hRate : 0 < 2 * x + α := by linarith only [hα, hx]
  have hLevel : 0 < x + α := add_pos hx hα
  have hExponential : Real.exp ((2 * x + α) * t) < Real.exp ((2 * x + α) * u) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left htu hRate)
  have hEarlierDenominator := neumann_denominator_pos (t := t) hα hx.le
  have hDenominatorGrowth :
      x * Real.exp ((2 * x + α) * t) + x + α <
      x * Real.exp ((2 * x + α) * u) + x + α := by
    have hScaled := mul_lt_mul_of_pos_left hExponential hx
    linarith only [hScaled]
  have hCorrection := div_lt_div_of_pos_left hRate hEarlierDenominator
    (show x * Real.exp ((2 * x + α) * t) + x + α <
      x * Real.exp ((2 * x + α) * u) + x + α from hDenominatorGrowth)
  have hFactor :
      1 - (2 * x + α) / (x * Real.exp ((2 * x + α) * t) + x + α) <
      1 - (2 * x + α) / (x * Real.exp ((2 * x + α) * u) + x + α) := by
    linarith only [hCorrection]
  exact mul_lt_mul_of_pos_left hFactor hLevel

/-! ## Limits at infinite length -/

open Filter Topology

/-- As logarithmic radius tends to infinity, the Dirichlet branch tends to
`x + α`. The positive correction in `dirichlet_gap` tends to zero because
its denominator tends to infinity. This includes degree zero. -/
theorem dirichlet_tendsto {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    Tendsto (dirichlet α x) atTop (𝓝 (x + α)) := by
  have hRate : 0 < 2 * x + α := by linarith only [hα, hx]
  have hExponential : Tendsto (fun t : ℝ => Real.exp ((2 * x + α) * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hRate)
  have hDenominator :
      Tendsto (fun t : ℝ => Real.exp ((2 * x + α) * t) - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-1 : ℝ) hExponential
  have hCorrection := hDenominator.const_div_atTop (2 * x + α)
  have hSum := (tendsto_const_nhds (x := x + α)).add hCorrection
  have hLimit : Tendsto (fun t : ℝ => x + α +
      (2 * x + α) / (Real.exp ((2 * x + α) * t) - 1)) atTop (𝓝 (x + α)) := by
    simpa using hSum
  -- The gap identity is valid at every positive time, hence eventually at infinity.
  apply hLimit.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (dirichlet_gap hα hx ht).symm

/-- As logarithmic radius tends to infinity, a positive-degree Neumann branch
tends to `x + α` from below. Positivity of `x` makes its denominator diverge;
the degree-zero branch instead stays zero by `neumann_zero`. -/
theorem neumann_tendsto {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    Tendsto (neumann α x) atTop (𝓝 (x + α)) := by
  have hRate : 0 < 2 * x + α := by linarith only [hα, hx]
  have hExponential : Tendsto (fun t : ℝ => Real.exp ((2 * x + α) * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hRate)
  have hDenominator : Tendsto (fun t : ℝ => x * Real.exp ((2 * x + α) * t) + x + α)
      atTop atTop :=
    tendsto_atTop_add_const_right atTop α
      (tendsto_atTop_add_const_right atTop x (hExponential.const_mul_atTop hx))
  have hCorrection := hDenominator.const_div_atTop (2 * x + α)
  have hLimit : Tendsto (fun t : ℝ => (x + α) * (1 - (2 * x + α) /
      (x * Real.exp ((2 * x + α) * t) + x + α))) atTop (𝓝 (x + α)) := by
    simpa using (tendsto_const_nhds (x := x + α)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hCorrection)
  -- Replace the rewritten expression by the original branch on positive times.
  apply hLimit.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (neumann_gap hα hx.le ht).symm

end Steklov
