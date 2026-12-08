module

public import Steklov.Crossings
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Quantitative logarithmic estimates for the crossing expansion

This file supplies exact decompositions and elementary remainder bounds for
the crossing-time expansion in `Steklov_critical_lengths_leo_style.tex`.
The scalar shift `h` corresponds to `n - 2`; it is a real number here.
The level parameter `κ` and offset `a` are also real in these formulas.

## A controlled logarithmic perturbation

For `|z| ≤ 1/2`, prove `|log (1 + z) - z| ≤ 2z²` from Mathlib's logarithm
remainder estimate. Its denominator `1 - |z|` is at least one half.
The triangle inequality then gives `|log (1 + z)| ≤ 2|z|` on the same range.
These explicit bounds are later applied to the small relative perturbations.

## Separate the large logarithm from those perturbations

The Neumann and Dirichlet crossing numerators are called `U` and `V` in the
source. Both are written in terms of the common logarithm `log (2κ / a)`:

* `U` adds `log (1 + h/(κ + a))` and `log (1 + (a + h)/(2κ))`.
* `V` subtracts `log (1 + 1/a)` and adds
  `log (1 + (h - a - 1)/(2κ))`.

These are exact identities. Their hypotheses ensure that all factors used
when splitting the logarithms are positive. The final theorem expresses
the crossing-time difference using `U`, `V`, and their respective rates.
Subsequent files combine these formulas with explicit range bounds to control
the remainder in the source's expansion of `T_n(κ, a)`.
-/

@[expose] public section

namespace Steklov

/-- On `|z| ≤ 1/2`, the error in replacing `log (1 + z)` by `z` is at most
`2z²`. Use Mathlib's first-order remainder with argument `-z`, simplify the
finite sum, and bound the reciprocal denominator using `1 - |z| ≥ 1/2`. -/
lemma log_one_add_error {z : ℝ} (hz : |z| ≤ 1 / 2) :
    |Real.log (1 + z) - z| ≤ 2 * z^2 := by
  have hTaylorBound := Real.abs_log_sub_add_sum_range_le (x := -z)
    (by rw [abs_neg]; linarith only [hz]) 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one,
    sub_neg_eq_add, abs_neg] at hTaylorBound
  have hErrorIdentity : -z + Real.log (1 + z) = Real.log (1 + z) - z := by ring
  rw [hErrorIdentity, show (1 + 1 : ℕ) = 2 by rfl, sq_abs] at hTaylorBound
  apply hTaylorBound.trans
  have hDenominatorPositive : 0 < 1 - |z| := by linarith only [hz]
  apply (div_le_iff₀ hDenominatorPositive).2
  have hSquareNonnegative : 0 ≤ z^2 := sq_nonneg z
  have hRangeMarginNonnegative : 0 ≤ 1 / 2 - |z| := sub_nonneg.mpr hz
  nlinarith [mul_nonneg hSquareNonnegative hRangeMarginNonnegative]

/-- On `|z| ≤ 1/2`, the logarithm is bounded in absolute value by `2|z|`.
Add the first-order error to `|z|` using the triangle inequality, and use
`2z² ≤ |z|` on this range. -/
lemma abs_log_one_add_le {z : ℝ} (hz : |z| ≤ 1 / 2) :
    |Real.log (1 + z)| ≤ 2 * |z| := by
  have hLogarithmError := log_one_add_error hz
  have hSquareBound : 2 * z^2 ≤ |z| := by
    rw [← sq_abs]
    nlinarith [abs_nonneg z]
  calc
    |Real.log (1 + z)| = |(Real.log (1 + z) - z) + z| := by
      congr 1
      ring
    _ ≤ |Real.log (1 + z) - z| + |z| := abs_add_le _ _
    _ ≤ 2 * |z| := by linarith only [hLogarithmError, hSquareBound]

/-! ## Exact logarithmic numerators and decompositions -/

/-- The source's Neumann logarithm `U` at degree `κ + a`, with shift `h`.
Its crossing time divides this logarithm by `2κ + 2a + h`. -/
noncomputable def crossingU (h κ a : ℝ) : ℝ :=
  Real.log (((κ + a + h) * (2 * κ + a + h)) / ((κ + a) * a))

/-- The source's Dirichlet logarithm `V` at degree `κ - a - 1`, with shift `h`.
Its crossing time divides this logarithm by `2κ - 2a - 2 + h`. -/
noncomputable def crossingV (h κ a : ℝ) : ℝ :=
  Real.log ((2 * κ - a - 1 + h) / (a + 1))

/-- Decompose `U` into the common logarithm `log (2κ/a)` and two relative
perturbation logarithms. Factor its ratio algebraically, then split the
logarithm of the positive product. No smallness assumption is needed for this identity. -/
theorem crossingU_decomposition {h κ a : ℝ} (hh : 0 ≤ h) (hk : 0 < κ) (ha : 0 < a) :
    crossingU h κ a = Real.log (2 * κ / a) +
      Real.log (1 + h / (κ + a)) + Real.log (1 + (a + h) / (2 * κ)) := by
  have hRatioFactorization : ((κ + a + h) * (2 * κ + a + h)) / ((κ + a) * a) =
      (2 * κ / a) * (1 + h / (κ + a)) * (1 + (a + h) / (2 * κ)) := by
    field_simp
    ring
  unfold crossingU
  rw [hRatioFactorization, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]

/-- Decompose `V` into the common logarithm, the offset correction
`-log (1 + 1/a)`, and a relative numerator perturbation.
The range `a + 1 < κ` makes the potentially negative perturbation greater
than `-1`, so its logarithm has positive argument. Factor the ratio, split
the quotient and product logarithms, and rearrange. -/
theorem crossingV_decomposition {h κ a : ℝ} (hh : 0 ≤ h) (hk : 0 < κ)
    (ha : 0 < a) (hak : a + 1 < κ) :
    crossingV h κ a = Real.log (2 * κ / a) - Real.log (1 + 1 / a) +
      Real.log (1 + (h - a - 1) / (2 * κ)) := by
  have hPerturbationPositive : 0 < 1 + (h - a - 1) / (2 * κ) := by
    have hPerturbationRatio :
        1 + (h - a - 1) / (2 * κ) = (2 * κ + h - a - 1) / (2 * κ) := by
      field_simp
      ring
    rw [hPerturbationRatio]
    exact div_pos (by linarith only [hh, hk, hak]) (by positivity)
  have hRatioFactorization : (2 * κ - a - 1 + h) / (a + 1) =
      ((2 * κ / a) * (1 + (h - a - 1) / (2 * κ))) / (1 + 1 / a) := by
    field_simp
    ring
  unfold crossingV
  rw [hRatioFactorization, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) hPerturbationPositive.ne']
  ring

/-- Express the crossing-time difference as `V` and `U` divided by their
respective rates. Unfold the real formulas and normalize the polynomial
arguments. This algebraic identity splits no logarithms; the positivity
conditions needed to interpret the formulas as crossing times are proved separately. -/
theorem crossing_difference_formula (h κ a : ℝ) :
    dirichletCrossing h κ (κ - a - 1) - neumannCrossing h κ (κ + a) =
      crossingV h κ a / (2 * κ - 2 * a - 2 + h) -
        crossingU h κ a / (2 * κ + 2 * a + h) := by
  unfold dirichletCrossing neumannCrossing crossingV crossingU
  congr 1
  · congr 2 <;> ring
  · congr 2 <;> ring

end Steklov
