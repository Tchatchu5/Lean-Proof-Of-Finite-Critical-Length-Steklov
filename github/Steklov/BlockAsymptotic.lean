module

public import Steklov.BlockLogBounds
public import Steklov.LogFactorial

/-!
# Convert an exponential degree scale to a logarithmic block-index asymptotic

Let `d = n - 1` and let `J(d)` be the last degree in a cumulative sum.
The first index of the next block is `2 * cumulative d (J d)`.
Assume the degree scale satisfies

`log (J(d) + 1) = d - log d + c + o(1)`

and `d²/(J(d) + 1) → 0`. Then the index satisfies

`log (2 * cumulative d (J d)) = d² - 2d log d + (1 + c)d + o(d)`.

## Separate the three contributions and the bounded error

The finite logarithmic estimate from `BlockLogBounds.lean` expresses
the log index as `log 4 - log (d!) + d log (J(d) + 1) + error`.
Squeeze the error to zero and then divide it by `d`. After centering
and dividing the whole expression by `d`, the remaining terms are

* `log 4/d → 0`;
* `-(log (d!)/d - log d) → 1` by Stirling's formula;
* `log (J(d) + 1) - d + log d → c` by the degree hypothesis.

Their sum tends to `1 + c`. The quarter-scale corollary substitutes
`c = -log 4`, giving the source's coefficient `1 - log 4`.
The degree sequence is an input here; later transition and minimum-index
arguments verify the degree scales and use this conversion in the final sandwich.
-/

@[expose] public section

namespace Steklov

open Filter Topology

/-- Convert a degree sequence with
`log (J(d) + 1) - d + log d → c` and `d²/(J(d) + 1) → 0`
into the block-index expansion `d² - 2d log d + (1 + c)d + o(d)`.
Squeeze the finite logarithmic error to zero, combine the degree and
factorial limits, and identify their sum with the centered normalized index. -/
theorem block_index_log_asymptotic (J : ℕ → ℕ) (c : ℝ)
    (hdegree : Tendsto (fun d : ℕ => Real.log ((J d : ℝ) + 1) - d + Real.log d)
      atTop (𝓝 c))
    (hsmall : Tendsto (fun d : ℕ => (d : ℝ)^2 / ((J d : ℝ) + 1)) atTop (𝓝 0)) :
    Tendsto (fun d : ℕ =>
      (Real.log (2 * (cumulative d (J d) : ℝ)) - (d : ℝ)^2 +
        2 * d * Real.log d) / d) atTop (𝓝 (1 + c)) := by
  let logError : ℕ → ℝ := fun d => Real.log (2 * (cumulative d (J d) : ℝ)) -
    (Real.log 4 - Real.log (d.factorial : ℝ) + d * Real.log ((J d : ℝ) + 1))
  -- The finite error bounds apply eventually, since `d ≥ 2` eventually.
  have hLogErrorTendsToZero : Tendsto logError atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with d hd
      exact (block_log_error_bounds hd (J d)).1
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with d hd
      exact (block_log_error_bounds hd (J d)).2
  have hReciprocalTendsToZero : Tendsto (fun d : ℕ => (d : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hNormalizedErrorTendsToZero : Tendsto (fun d : ℕ => logError d / d) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hLogErrorTendsToZero.mul hReciprocalTendsToZero
  have hConstantTermTendsToZero : Tendsto (fun d : ℕ => Real.log 4 / (d : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hReciprocalTendsToZero
  -- The coefficient `1 + c` is the sum of the factorial contribution and degree scale.
  have hCombinedLimit :=
    ((hConstantTermTendsToZero.sub log_factorial_normalized_tendsto).add hdegree).add
      hNormalizedErrorTendsToZero
  have hExpandedLimit : Tendsto (fun d : ℕ => Real.log 4 / d -
      (Real.log (d.factorial : ℝ) / d - Real.log d) +
      (Real.log ((J d : ℝ) + 1) - d + Real.log d) + logError d / d)
      atTop (𝓝 (1 + c)) := by simpa using hCombinedLimit
  apply hExpandedLimit.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
  have hDimensionNonzero : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  -- For positive dimension, expanding the error gives the exact normalized expression.
  dsimp [logError]
  field_simp
  ring

/-- At quarter scale, `c = -log 4`, the normalized log block index tends
to `1 - log 4`. This is the conversion used for the coefficient in the
source's minimum-index formula, once the relevant degree bounds are established. -/
theorem quarter_scale_block_index (J : ℕ → ℕ)
    (hdegree : Tendsto (fun d : ℕ => Real.log ((J d : ℝ) + 1) - d + Real.log d)
      atTop (𝓝 (-Real.log 4)))
    (hsmall : Tendsto (fun d : ℕ => (d : ℝ)^2 / ((J d : ℝ) + 1)) atTop (𝓝 0)) :
    Tendsto (fun d : ℕ =>
      (Real.log (2 * (cumulative d (J d) : ℝ)) - (d : ℝ)^2 +
        2 * d * Real.log d) / d) atTop (𝓝 (1 - Real.log 4)) := by
  simpa [sub_eq_add_neg] using block_index_log_asymptotic J (-Real.log 4) hdegree hsmall

end Steklov
