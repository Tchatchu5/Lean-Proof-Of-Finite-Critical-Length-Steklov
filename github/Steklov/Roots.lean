module

public import Steklov.PowerGap
public import Steklov.Threshold
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Constructing the comparison roots and the deficit at the test parameter

The source defines comparison factors by `a * tanh (s * a) = 1` for `s > 0`
and `b * coth (s * b) = 1` for `s > 1`. Put `u = s * a` and `v = s * b`.
Their equations become `u * tanh u = s` and `v * coth v = s`.
This file constructs such `u` and `v`, with explicit bounds, using exponentials.
The corresponding functions `rootA` and `rootB`, and their uniqueness, are
treated in `RootFunctions.lean`.

## Existence by a sign change

Clearing the root equations' denominators gives continuous residual functions:

* Neumann: `(u - s) * exp (2u) - (u + s)`. It is negative at `u = s`
  and positive at `u = s + 1`, so a root lies in `(s, s + 1)`.
* Dirichlet: `(s - v) * exp (2v) - (s + v)`. For `s > 1`, it is positive
  at `v = s - 1` and negative at `v = s`, so a root lies in `(s - 1, s)`.

In each case, `exp z > 1 + z` for nonzero `z` supplies the less immediate
endpoint sign. The intermediate value theorem first gives a root in the
closed interval. The strict endpoint signs then exclude both endpoints.

## The parameter used for the explicit test length

For an integer `d ≥ 1`, choose `s = (d + 2) / 2`. In the application,
`d = n - 1`, the boundary dimension. The Dirichlet bound gives
`v > s - 1 = d / 2`, which verifies the cutoff in the power comparison from
`PowerGap.lean`. Normalize by setting `a = u / s` and `b = v / s` to obtain
the particular case of the source's Lemma `a b` needed for the test length:
`a > 1`, `0 < b < 1`, and `a^d + b^d < 2`.
-/

@[expose] public section

namespace Steklov

open Set

/-! ## Construct the rescaled roots in explicit intervals -/

/-- For every `s > 0`, a rescaled Neumann root `u` exists in `(s, s + 1)`.

The displayed exponential equation is `u * tanh u = s`. Its residual changes
sign across the interval, so existence follows from the intermediate value
theorem. The lower bound later gives `a = u / s > 1`. -/
theorem exists_neumann_root {s : ℝ} (hs : 0 < s) :
    ∃ u : ℝ, s < u ∧ u < s + 1 ∧
      s = u * (Real.exp (2 * u) - 1) / (Real.exp (2 * u) + 1) := by
  -- Use a residual with no division, so continuity is immediate.
  let residual : ℝ → ℝ := fun u => (u - s) * Real.exp (2 * u) - (u + s)
  have hContinuous : Continuous residual := by
    dsimp [residual]
    fun_prop
  have hLeftSign : residual s < 0 := by
    dsimp [residual]
    linarith only [hs]
  have hExponentialLower :=
    Real.add_one_lt_exp (show 2 * (s + 1) ≠ 0 by linarith only [hs])
  have hRightSign : 0 < residual (s + 1) := by
    dsimp [residual]
    nlinarith only [hExponentialLower]
  -- Zero is between the endpoint values, so it is attained on the interval.
  obtain ⟨u, huInInterval, hResidualZero⟩ :=
    intermediate_value_Icc (show s ≤ s + 1 by linarith)
      hContinuous.continuousOn ⟨hLeftSign.le, hRightSign.le⟩
  -- A zero cannot occur at either endpoint because the signs there are strict.
  have hLowerBound : s < u := by
    rcases eq_or_lt_of_le huInInterval.1 with hEndpoint | hStrict
    · subst u
      linarith only [hLeftSign, hResidualZero]
    · exact hStrict
  have hUpperBound : u < s + 1 := by
    rcases eq_or_lt_of_le huInInterval.2 with hEndpoint | hStrict
    · rw [hEndpoint] at hResidualZero
      linarith only [hRightSign, hResidualZero]
    · exact hStrict
  -- Recover the quotient equation from the vanishing residual.
  have hDenominatorPositive : 0 < Real.exp (2 * u) + 1 := by positivity
  refine ⟨u, hLowerBound, hUpperBound, ?_⟩
  apply (eq_div_iff hDenominatorPositive.ne').mpr
  dsimp [residual] at hResidualZero
  nlinarith only [hResidualZero]

/-- For every `s > 1`, a rescaled Dirichlet root `v` exists in `(s - 1, s)`.

The displayed exponential equation is `v * coth v = s`. The residual again
changes sign, now from positive to negative. Since `s - 1 > 0`, the root is
positive and the denominator `exp (2v) - 1` is nonzero. The lower bound will
also verify the power comparison's cutoff at the test parameter. -/
theorem exists_dirichlet_root {s : ℝ} (hs : 1 < s) :
    ∃ v : ℝ, s - 1 < v ∧ v < s ∧
      s = v * (Real.exp (2 * v) + 1) / (Real.exp (2 * v) - 1) := by
  let residual : ℝ → ℝ := fun v => (s - v) * Real.exp (2 * v) - (s + v)
  have hContinuous : Continuous residual := by
    dsimp [residual]
    fun_prop
  have hExponentialLower :=
    Real.add_one_lt_exp (show 2 * (s - 1) ≠ 0 by linarith only [hs])
  have hLeftSign : 0 < residual (s - 1) := by
    dsimp [residual]
    nlinarith only [hExponentialLower]
  have hRightSign : residual s < 0 := by
    dsimp [residual]
    linarith only [hs]
  -- The primed intermediate value theorem handles the reversed endpoint signs.
  obtain ⟨v, hvInInterval, hResidualZero⟩ :=
    intermediate_value_Icc' (show s - 1 ≤ s by linarith)
      hContinuous.continuousOn ⟨hRightSign.le, hLeftSign.le⟩
  have hLowerBound : s - 1 < v := by
    rcases eq_or_lt_of_le hvInInterval.1 with hEndpoint | hStrict
    · subst v
      linarith only [hLeftSign, hResidualZero]
    · exact hStrict
  have hUpperBound : v < s := by
    rcases eq_or_lt_of_le hvInInterval.2 with hEndpoint | hStrict
    · rw [hEndpoint] at hResidualZero
      linarith only [hRightSign, hResidualZero]
    · exact hStrict
  -- Positivity of the root justifies returning to the quotient equation.
  have hvPositive : 0 < v := by linarith only [hs, hLowerBound]
  have hExponentialAboveOne : 1 < Real.exp (2 * v) :=
    Real.one_lt_exp_iff.mpr (by linarith only [hvPositive])
  have hDenominatorPositive : 0 < Real.exp (2 * v) - 1 :=
    sub_pos.mpr hExponentialAboveOne
  refine ⟨v, hLowerBound, hUpperBound, ?_⟩
  apply (eq_div_iff hDenominatorPositive.ne').mpr
  dsimp [residual] at hResidualZero
  nlinarith only [hResidualZero]

/-! ## Normalize the roots and apply the power comparison -/

/-- At `s = (d + 2) / 2`, the comparison factors exist and satisfy
`a^d + b^d < 2` for every integer `d ≥ 1`.

Choose the rescaled roots from the preceding theorems. Their interval bounds
give `a = u / s > 1` and `0 < b = v / s < 1`, as well as `d ≤ 2v`.
The latter is exactly the cutoff needed by
`power_sum_lt_two_of_root_equations` from `PowerGap.lean`.

The two equations below are the source's `a * tanh (s * a) = 1` and
`b * coth (s * b) = 1`, written using exponentials. This packages the root
existence and the strict deficit needed at the explicit test length. -/
theorem exists_comparison_roots (d : ℕ) (hd : 1 ≤ d) :
    ∃ a b : ℝ, 1 < a ∧ 0 < b ∧ b < 1 ∧
      a * (Real.exp (2 * (((d : ℝ) + 2) / 2) * a) - 1) /
        (Real.exp (2 * (((d : ℝ) + 2) / 2) * a) + 1) = 1 ∧
      b * (Real.exp (2 * (((d : ℝ) + 2) / 2) * b) + 1) /
        (Real.exp (2 * (((d : ℝ) + 2) / 2) * b) - 1) = 1 ∧
      a ^ d + b ^ d < 2 := by
  let s : ℝ := ((d : ℝ) + 2) / 2
  have hdReal : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsAboveOne : 1 < s := by
    dsimp [s]
    linarith only [hdReal]
  have hsPositive : 0 < s := by linarith only [hsAboveOne]
  obtain ⟨u, hNeumannLower, _, hNeumannRoot⟩ := exists_neumann_root hsPositive
  obtain ⟨v, hDirichletLower, hDirichletUpper, hDirichletRoot⟩ :=
    exists_dirichlet_root hsAboveOne
  have huPositive : 0 < u := hsPositive.trans hNeumannLower
  have hvPositive : 0 < v := by linarith only [hsAboveOne, hDirichletLower]
  -- The lower bound v > s - 1 verifies the cutoff d ≤ 2v for this choice of s.
  have hPowerCutoff : (d : ℝ) ≤ 2 * v := by
    dsimp [s] at hDirichletLower
    linarith only [hDirichletLower]
  have hPowerDeficit := power_sum_lt_two_of_root_equations hd huPositive hvPositive
    hsPositive hPowerCutoff hNeumannRoot hDirichletRoot
  -- Take a = u/s and b = v/s; only their normalized equations remain to check.
  have hNormalizedNeumannLower : 1 < u / s :=
    (lt_div_iff₀ hsPositive).mpr (by simpa using hNeumannLower)
  have hNormalizedDirichletPositive : 0 < v / s := div_pos hvPositive hsPositive
  have hNormalizedDirichletUpper : v / s < 1 :=
    (div_lt_one hsPositive).mpr hDirichletUpper
  refine ⟨u / s, v / s, hNormalizedNeumannLower, hNormalizedDirichletPositive,
    hNormalizedDirichletUpper, ?_, ?_, hPowerDeficit⟩
  -- Divide the rescaled Neumann equation by s, using s * (u/s) = u.
  · change (u / s) * (Real.exp (2 * s * (u / s)) - 1) /
        (Real.exp (2 * s * (u / s)) + 1) = 1
    have hRescaledExponent : 2 * s * (u / s) = 2 * u := by field_simp
    rw [hRescaledExponent]
    have hDenominatorPositive : 0 < Real.exp (2 * u) + 1 := by positivity
    have hRootIdentity := (eq_div_iff hDenominatorPositive.ne').mp hNeumannRoot
    apply (div_eq_one_iff_eq hDenominatorPositive.ne').mpr
    rw [div_mul_eq_mul_div]
    apply (div_eq_iff hsPositive.ne').mpr
    nlinarith only [hRootIdentity]
  -- The Dirichlet normalization also needs exp (2v) - 1 > 0, since v > 0.
  · change (v / s) * (Real.exp (2 * s * (v / s)) + 1) /
        (Real.exp (2 * s * (v / s)) - 1) = 1
    have hRescaledExponent : 2 * s * (v / s) = 2 * v := by field_simp
    rw [hRescaledExponent]
    have hDenominatorPositive : 0 < Real.exp (2 * v) - 1 := by
      have hExponentialAboveOne : 1 < Real.exp (2 * v) :=
        Real.one_lt_exp_iff.mpr (by linarith only [hvPositive])
      exact sub_pos.mpr hExponentialAboveOne
    have hRootIdentity := (eq_div_iff hDenominatorPositive.ne').mp hDirichletRoot
    apply (div_eq_one_iff_eq hDenominatorPositive.ne').mpr
    rw [div_mul_eq_mul_div]
    apply (div_eq_iff hsPositive.ne').mpr
    nlinarith only [hRootIdentity]

end Steklov
