module

public import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# The logarithmic form of Stirling's formula used for block indices

This file derives `log (d!)/d - log d → -1` from Mathlib's Stirling theorem.
It is the factorial contribution to the linear coefficient in the final
logarithmic index asymptotic.

Mathlib uses the normalized sequence
`stirlingSeq d = d! / (sqrt (2d) * (d / exp 1)^d)`, which tends to `sqrt π`.
Its logarithm therefore has a finite limit. For positive `d`, the exact
logarithmic formula rearranges to

`log (d!)/d - log d = log (stirlingSeq d)/d`
`  + (log 2/d + log d/d)/2 - 1`.

All three terms before the constant `-1` tend to zero: a convergent
logarithmic sequence times `1/d`, a fixed constant times `1/d`, and
`log d/d`. The final algebraic identity is needed only for `d ≥ 1`,
which holds eventually as the natural dimension tends to infinity.
-/

@[expose] public section

namespace Steklov

open Filter Topology

/-- The normalized logarithmic factorial satisfies
`log (d!)/d - log d → -1` as natural `d` tends to infinity.
Take the logarithm of Mathlib's convergent Stirling sequence, divide
by `d`, and use the exact logarithmic formula to separate the vanishing terms. -/
theorem log_factorial_normalized_tendsto :
    Tendsto (fun d : ℕ => Real.log (d.factorial : ℝ) / d - Real.log d)
      atTop (𝓝 (-1)) := by
  have hDimensionTendsToInfinity : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hReciprocalTendsToZero : Tendsto (fun d : ℕ => (d : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hDimensionTendsToInfinity
  -- Logarithm is continuous at the positive limit `sqrt π`.
  have hLogStirlingLimit := (Real.continuousAt_log (Real.sqrt_pos.2 Real.pi_pos).ne').tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi
  have hStirlingTermTendsToZero : Tendsto (fun d : ℕ => Real.log (Stirling.stirlingSeq d) / d)
      atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hLogStirlingLimit.mul hReciprocalTendsToZero
  have hLogTermTendsToZero : Tendsto (fun d : ℕ => Real.log (d : ℝ) / d) atTop (𝓝 0) := by
    convert (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      hDimensionTendsToInfinity using 1
    funext d
    simp only [Function.comp_apply, pow_one, one_mul, add_zero]
  have hConstantTermTendsToZero : Tendsto (fun d : ℕ => Real.log 2 / (d : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hReciprocalTendsToZero
  -- Combine the vanishing terms before matching the target expression algebraically.
  have hSquareRootTermTendsToZero :=
    (hConstantTermTendsToZero.add hLogTermTendsToZero).const_mul (1 / 2 : ℝ)
  have hDecomposedLimit := (hStirlingTermTendsToZero.add hSquareRootTermTendsToZero).sub
    (tendsto_const_nhds (x := (1 : ℝ)))
  norm_num only [zero_add, add_zero, mul_zero, zero_sub] at hDecomposedLimit
  apply hDecomposedLimit.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
  have hDimensionPositive : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hStirlingLogFormula := Stirling.log_stirlingSeq_formula d
  rw [Real.log_div hDimensionPositive.ne' (Real.exp_ne_zero 1), Real.log_exp,
    Real.log_mul (by norm_num) hDimensionPositive.ne'] at hStirlingLogFormula
  -- For positive `d`, the logarithmic Stirling formula gives the exact rearrangement.
  field_simp
  nlinarith only [hStirlingLogFormula]

end Steklov
