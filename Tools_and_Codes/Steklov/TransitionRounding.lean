module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Quantified nearest-integer rounding for the favourable transition

The source chooses an integer offset nearest to
`sqrt (κ/d * (1 + u/d))`. This file first treats an arbitrary nonnegative
real number `x`: rounding by `floor (x + 1/2)` has error at most `1/2`,
and its squared value differs from `x²` by at most `x + 1/4`.

For `κ > 0`, round `sqrt (κr)` and divide the squared error by `κ`.
The resulting error in `a²/κ` is at most `(sqrt (κr) + 1/4)/κ`.
Substitute `r = 1/d + u/d²` to obtain the source's rounding estimate
with every term explicit. The parameters `κ`, `d`, and `u` in that
finite estimate are real, with `κ > 0`, `d > 0`, and `u ≥ 0`.

Later limits show that the error is `o(1/d²)` at the exponential degree
scale. The inequalities here are finite and require no limit argument.
-/

@[expose] public section

namespace Steklov

/-- Round a nonnegative real number to a nearest natural integer by
`floor (x + 1/2)`, choosing the larger integer at a half-integer tie.
The definition is total; the error lemmas use `x ≥ 0`. -/
noncomputable def nearestNat (x : ℝ) : ℕ := ⌊x + 1 / 2⌋₊

/-- For `x ≥ 0`, the rounded natural integer differs from `x` by at
most `1/2`. The two natural-floor inequalities give the two sides
of the absolute-value bound. -/
lemma nearestNat_error {x : ℝ} (hx : 0 ≤ x) : |(nearestNat x : ℝ) - x| ≤ 1 / 2 := by
  have hFloorUpper := Nat.floor_le (show 0 ≤ x + 1 / 2 by linarith)
  have hFloorLower := Nat.lt_floor_add_one (x + 1 / 2)
  apply abs_le.mpr
  change -(1 / 2) ≤ (⌊x + 1 / 2⌋₊ : ℝ) - x ∧
    (⌊x + 1 / 2⌋₊ : ℝ) - x ≤ 1 / 2
  constructor <;> linarith only [hFloorUpper, hFloorLower]

/-- The error in the rounded square is at most `x + 1/4` for `x ≥ 0`.
Factor `a² - x² = (a - x)(a + x)`, bound the first factor in absolute
value by `1/2`, and use `a + x ≤ 2x + 1/2` for the nonnegative second factor. -/
lemma nearestNat_square_error {x : ℝ} (hx : 0 ≤ x) :
    |(nearestNat x : ℝ)^2 - x^2| ≤ x + 1 / 4 := by
  have hRoundingError := nearestNat_error hx
  have hRoundedNonnegative : (0 : ℝ) ≤ nearestNat x := by positivity
  have hSquareDifferenceIdentity : (nearestNat x : ℝ)^2 - x^2 =
      ((nearestNat x : ℝ) - x) * ((nearestNat x : ℝ) + x) := by ring
  rw [hSquareDifferenceIdentity, abs_mul,
    abs_of_nonneg (show 0 ≤ (nearestNat x : ℝ) + x by positivity)]
  have hSumBound : (nearestNat x : ℝ) + x ≤ 2 * x + 1 / 2 := by
    have hRoundedUpper := (abs_le.mp hRoundingError).2
    linarith only [hRoundedUpper]
  calc
    _ ≤ (1 / 2) * (2 * x + 1 / 2) :=
      mul_le_mul hRoundingError hSumBound (by positivity) (by norm_num)
    _ = _ := by ring

/-- When `a` is the nearest natural integer to `sqrt (κr)`, the error
in `a²/κ` relative to `r` is at most `(sqrt (κr) + 1/4)/κ`.
For `κ > 0`, `r ≥ 0`, the square root squares to `κr`; divide the
preceding squared error by the positive degree parameter. -/
theorem rounded_ratio_error {κ r : ℝ} (hk : 0 < κ) (hr : 0 ≤ r) :
    |(nearestNat (Real.sqrt (κ * r)) : ℝ)^2 / κ - r| ≤
      (Real.sqrt (κ * r) + 1 / 4) / κ := by
  have hSquareRootSquared := Real.sq_sqrt (mul_nonneg hk.le hr)
  have hRoundingError := nearestNat_square_error (Real.sqrt_nonneg (κ * r))
  have hRatioErrorIdentity : (nearestNat (Real.sqrt (κ * r)) : ℝ)^2 / κ - r =
      ((nearestNat (Real.sqrt (κ * r)) : ℝ)^2 - (Real.sqrt (κ * r))^2) / κ := by
    rw [hSquareRootSquared]
    field_simp
  rw [hRatioErrorIdentity, abs_div, abs_of_pos hk]
  exact div_le_div_of_nonneg_right hRoundingError hk.le

/-- The source's offset choice, with target ratio `1/d + u/d²` and
an explicit rounding error. Apply `rounded_ratio_error` with this
nonnegative target and rewrite the radicand as `κ/d * (1 + u/d)`. -/
theorem transition_rounding_error {κ d u : ℝ} (hk : 0 < κ) (hd : 0 < d)
    (hu : 0 ≤ u) :
    |(nearestNat (Real.sqrt (κ / d * (1 + u / d))) : ℝ)^2 / κ -
        (1 / d + u / d^2)| ≤
      (Real.sqrt (κ / d * (1 + u / d)) + 1 / 4) / κ := by
  have hTargetNonnegative : 0 ≤ 1 / d + u / d^2 := by positivity
  have hRoundingError := rounded_ratio_error hk hTargetNonnegative
  have hRadicandIdentity : κ * (1 / d + u / d^2) = κ / d * (1 + u / d) := by ring
  simpa only [hRadicandIdentity] using hRoundingError

end Steklov
