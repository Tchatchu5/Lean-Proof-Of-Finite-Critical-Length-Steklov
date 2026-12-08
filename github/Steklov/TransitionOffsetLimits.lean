module

public import Steklov.ExponentialDegrees

/-!
# The rounded offset and its second-order transition scale

Fix `C > 0` and `u ≥ 0`, and write `κ(d) = floor (C exp d/d)`.
The source chooses the nearest integer offset
`a(d) = nearestNat (sqrt (κ(d)/d * (1 + u/d)))`.
Define its target squared ratio `r(d) = 1/d + u/d²` and its normalized
ratio `R(d) = d a(d)²/κ(d)`.

## Preserve the second-order correction through rounding

The unrounded square root factors as `sqrt κ * sqrt r`.
The half-unit rounding error, divided by `sqrt κ`, tends to zero;
thus `a/sqrt κ → 0`. More precisely, the squared rounding estimate gives

`d² |a²/κ - r| ≤ (d²/sqrt κ) sqrt r + d²/(4κ) → 0`.

Both decay factors involving `κ` follow from its exponential scale.
Consequently `d(R - 1) → u`, so the correction `u/d` in `R` survives
rounding. Multiplying this convergent expression by `1/d` also gives `R → 1`.

The positive ratio makes the integer offsets eventually positive.
Finally, `(d/a)² = (d³/κ)/R` eventually, and the right side tends to
zero. Taking square roots gives `d/a → 0`, which controls an inverse-offset
term in the crossing-time remainder.
-/

@[expose] public section

namespace Steklov

open Filter Topology

/-- The nearest-integer offset chosen in the source's favourable argument,
at the rounded exponential degree. The intended parameters are fixed
`C > 0`, `u ≥ 0`, with natural dimension `d` tending to infinity. -/
noncomputable def transitionOffset (C u : ℝ) (d : ℕ) : ℕ :=
  nearestNat (Real.sqrt ((transitionDegree C d : ℝ) / d * (1 + u / d)))

/-- The normalized squared offset ratio `R(d) = d a(d)²/κ(d)`.
Its limit is one, and its first correction satisfies `d(R - 1) → u`. -/
noncomputable def transitionOffsetRatio (C u : ℝ) (d : ℕ) : ℝ :=
  (d : ℝ) * (transitionOffset C u d : ℝ)^2 / transitionDegree C d

/-- The unrounded target for `a²/κ`, namely `1/d + u/d²`.
Separating this target makes the second-order rounding error explicit. -/
noncomputable def transitionTarget (u : ℝ) (d : ℕ) : ℝ := 1 / d + u / (d : ℝ)^2

/-- The reciprocal of the natural dimension tends to zero. Transfer
the real reciprocal limit along the natural-to-real cast. -/
lemma nat_inverse_tendsto_zero : Tendsto (fun d : ℕ => 1 / (d : ℝ)) atTop (𝓝 0) := by
  convert (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop :
    Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop)) using 1
  funext d
  simp only [Function.comp_apply, one_div]

/-- For `u ≥ 0`, both terms in the target ratio are nonnegative. -/
lemma transitionTarget_nonneg {u : ℝ} (hu : 0 ≤ u) (d : ℕ) : 0 ≤ transitionTarget u d := by
  unfold transitionTarget
  positivity

/-- For any fixed real `u`, the target ratio tends to zero because
both `1/d` and `u/d²` tend to zero. -/
lemma transitionTarget_tendsto (u : ℝ) : Tendsto (transitionTarget u) atTop (𝓝 0) := by
  have hLimit := nat_inverse_tendsto_zero.add ((nat_inverse_tendsto_zero.pow 2).const_mul u)
  norm_num only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, add_zero] at hLimit
  convert hLimit using 1
  funext d
  dsimp [transitionTarget]
  rw [one_div_pow]
  ring

/-- The offset radicand is exactly `κ(d) * transitionTarget u d`.
This algebraic factorization separates the degree scale from the target ratio. -/
lemma transitionOffset_radicand (C u : ℝ) (d : ℕ) :
    (transitionDegree C d : ℝ) / d * (1 + u / d) =
      (transitionDegree C d : ℝ) * transitionTarget u d := by
  unfold transitionTarget
  ring

/-- Factor the unrounded offset as `sqrt κ(d) * sqrt r(d)`.
The degree is a natural number, hence nonnegative, as required by
the square-root product identity. -/
lemma transitionOffset_sqrt_factor (C u : ℝ) (d : ℕ) :
    Real.sqrt ((transitionDegree C d : ℝ) / d * (1 + u / d)) =
      Real.sqrt (transitionDegree C d : ℝ) * Real.sqrt (transitionTarget u d) := by
  rw [transitionOffset_radicand, Real.sqrt_mul (Nat.cast_nonneg _)]

/-- The rounded offset divided by `sqrt κ` tends to zero.
Its difference from `sqrt r` is bounded by `1/(2 sqrt κ)` after
the degree becomes positive. Both that bound and `sqrt r` tend to zero. -/
theorem transitionOffset_over_sqrt_tendsto {C u : ℝ} (hC : 0 < C) (_hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => (transitionOffset C u d : ℝ) /
      Real.sqrt (transitionDegree C d : ℝ)) atTop (𝓝 0) := by
  have hTargetSquareRootLimit :
      Tendsto (fun d : ℕ => Real.sqrt (transitionTarget u d)) atTop (𝓝 0) := by
    have hLimit := Real.continuous_sqrt.continuousAt.tendsto.comp (transitionTarget_tendsto u)
    simp only [Real.sqrt_zero] at hLimit
    convert hLimit using 1
    funext d
    simp only [Function.comp_apply]
  have hHalfUnitErrorLimit : Tendsto (fun d : ℕ => (1 / 2 : ℝ) /
      Real.sqrt (transitionDegree C d : ℝ)) atTop (𝓝 0) := by
    have hLimit := (transitionDegree_sqrt_polynomial_decay hC 0).const_mul (1 / 2 : ℝ)
    simp only [pow_zero, mul_zero] at hLimit
    convert hLimit using 1
    funext d
    ring
  have hNormalizedDifferenceLimit : Tendsto (fun d : ℕ => (transitionOffset C u d : ℝ) /
      Real.sqrt (transitionDegree C d : ℝ) - Real.sqrt (transitionTarget u d)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_ hHalfUnitErrorLimit
    filter_upwards [transitionDegree_eventually_pos hC] with d hk
    have hDegreePositive : (0 : ℝ) < transitionDegree C d := by exact_mod_cast hk
    have hDegreeSquareRootPositive := Real.sqrt_pos.mpr hDegreePositive
    have hRoundingError := nearestNat_error (Real.sqrt_nonneg
      ((transitionDegree C d : ℝ) / d * (1 + u / d)))
    change |(transitionOffset C u d : ℝ) -
      Real.sqrt ((transitionDegree C d : ℝ) / d * (1 + u / d))| ≤ 1 / 2 at hRoundingError
    have hNormalizedDifferenceIdentity :
        (transitionOffset C u d : ℝ) / Real.sqrt (transitionDegree C d : ℝ) -
        Real.sqrt (transitionTarget u d) =
        ((transitionOffset C u d : ℝ) -
          Real.sqrt ((transitionDegree C d : ℝ) / d * (1 + u / d))) /
          Real.sqrt (transitionDegree C d : ℝ) := by
      rw [transitionOffset_sqrt_factor]
      field_simp
    rw [hNormalizedDifferenceIdentity, abs_div, abs_of_pos hDegreeSquareRootPositive]
    exact div_le_div_of_nonneg_right hRoundingError hDegreeSquareRootPositive.le
  have hLimit := hNormalizedDifferenceLimit.add hTargetSquareRootLimit
  simp only [add_zero] at hLimit
  apply hLimit.congr
  intro d
  ring

/-- Rounding changes `a²/κ` from its target by `o(1/d²)`:
multiply the exact ratio error by `d²` and squeeze its absolute value
by `(d²/sqrt κ) sqrt r + d²/(4κ)`, whose two terms tend to zero. -/
theorem transitionOffset_second_order_error {C u : ℝ} (hC : 0 < C) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => (d : ℝ)^2 *
      ((transitionOffset C u d : ℝ)^2 / transitionDegree C d - transitionTarget u d))
      atTop (𝓝 0) := by
  have hTargetSquareRootLimit :
      Tendsto (fun d : ℕ => Real.sqrt (transitionTarget u d)) atTop (𝓝 0) := by
    have hLimit := Real.continuous_sqrt.continuousAt.tendsto.comp (transitionTarget_tendsto u)
    simp only [Real.sqrt_zero] at hLimit
    convert hLimit using 1
    funext d
    simp only [Function.comp_apply]
  have hErrorBoundLimit : Tendsto (fun d : ℕ =>
      ((d : ℝ)^2 / Real.sqrt (transitionDegree C d : ℝ)) * Real.sqrt (transitionTarget u d) +
        (1 / 4 : ℝ) * ((d : ℝ)^2 / transitionDegree C d)) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero, add_zero] using
      ((transitionDegree_sqrt_polynomial_decay hC 2).mul hTargetSquareRootLimit).add
        ((transitionDegree_polynomial_decay hC 2).const_mul (1 / 4 : ℝ))
  rw [tendsto_zero_iff_abs_tendsto_zero]
  -- The finite rounding bound is applied only after both dimension and degree are positive.
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_ hErrorBoundLimit
  filter_upwards [transitionDegree_eventually_pos hC, eventually_ge_atTop (1 : ℕ)] with d hk hd
  have hDegreePositive : (0 : ℝ) < transitionDegree C d := by exact_mod_cast hk
  have hDimensionPositive : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hRoundingError := transition_rounding_error hDegreePositive hDimensionPositive hu
  change |(transitionOffset C u d : ℝ)^2 / transitionDegree C d - transitionTarget u d| ≤
      (Real.sqrt ((transitionDegree C d : ℝ) / d * (1 + u / d)) + 1 / 4) /
        transitionDegree C d at hRoundingError
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (d : ℝ)^2 * ((Real.sqrt ((transitionDegree C d : ℝ) / d * (1 + u / d)) + 1 / 4) /
        transitionDegree C d) := mul_le_mul_of_nonneg_left hRoundingError (sq_nonneg _)
    _ = _ := by
      rw [transitionOffset_sqrt_factor]
      have hSquareRootRatio := Real.sqrt_div_self' (x := (transitionDegree C d : ℝ))
      calc
        _ = (d : ℝ)^2 * Real.sqrt (transitionTarget u d) *
            (Real.sqrt (transitionDegree C d : ℝ) / transitionDegree C d) +
            (1 / 4 : ℝ) * ((d : ℝ)^2 / transitionDegree C d) := by ring
        _ = _ := by
          rw [hSquareRootRatio]
          ring

/-- The correction in the normalized squared ratio survives rounding:
`d(R - 1) → u`. Add `u` to the second-order rounding error and use
the exact target identity after the dimension becomes nonzero. -/
theorem transitionOffsetRatio_second_order {C u : ℝ} (hC : 0 < C) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => (d : ℝ) * (transitionOffsetRatio C u d - 1)) atTop (𝓝 u) := by
  have hLimit := (transitionOffset_second_order_error hC hu).const_add u
  simp only [add_zero] at hLimit
  apply hLimit.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
  have hDimensionNonzero : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  dsimp [transitionOffsetRatio, transitionTarget]
  field_simp
  ring

/-- The normalized squared offset ratio tends to one. Multiply
`d(R - 1) → u` by `1/d → 0` to obtain `R - 1 → 0`, then add one. -/
theorem transitionOffsetRatio_tendsto {C u : ℝ} (hC : 0 < C) (hu : 0 ≤ u) :
    Tendsto (transitionOffsetRatio C u) atTop (𝓝 1) := by
  have hLimit := (transitionOffsetRatio_second_order hC hu).mul nat_inverse_tendsto_zero
  simp only [mul_zero] at hLimit
  have hNormalizedDifferenceLimit :
      Tendsto (fun d : ℕ => transitionOffsetRatio C u d - 1) atTop (𝓝 0) := by
    apply hLimit.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
    have hDimensionNonzero : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    field_simp
  have hRatioLimit := hNormalizedDifferenceLimit.add_const 1
  simp only [zero_add] at hRatioLimit
  apply hRatioLimit.congr
  intro d
  ring

/-- The natural offsets are positive in all sufficiently large dimensions.
Their normalized squared ratio is eventually positive because it tends
to one, whereas a zero offset would make that ratio zero. -/
lemma transitionOffset_eventually_pos {C u : ℝ} (hC : 0 < C) (hu : 0 ≤ u) :
    ∀ᶠ d : ℕ in atTop, 0 < transitionOffset C u d := by
  have hRatioEventuallyPositive := (transitionOffsetRatio_tendsto hC hu).eventually
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hRatioEventuallyPositive] with d hd
  by_contra hOffsetNotPositive
  have hOffsetZero : transitionOffset C u d = 0 := by omega
  simp only [transitionOffsetRatio, hOffsetZero, Nat.cast_zero,
    zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, zero_div, lt_self_iff_false] at hd

/-- The reciprocal offset absorbs a factor of the dimension: `d/a → 0`.
Divide `d³/κ → 0` by `R → 1`, identify the quotient with `(d/a)²`
in the eventual nonzero range, and take square roots. This controls
the inverse-offset term in the later crossing-time remainder. -/
theorem transitionOffset_inverse_decay {C u : ℝ} (hC : 0 < C) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => (d : ℝ) / transitionOffset C u d) atTop (𝓝 0) := by
  have hLimit := (transitionDegree_polynomial_decay hC 3).div
    (transitionOffsetRatio_tendsto hC hu) (by norm_num : (1 : ℝ) ≠ 0)
  norm_num only [zero_div] at hLimit
  have hSquareRootLimit := Real.continuous_sqrt.continuousAt.tendsto.comp hLimit
  simp only [Real.sqrt_zero] at hSquareRootLimit
  apply hSquareRootLimit.congr'
  filter_upwards [transitionOffset_eventually_pos hC hu,
    transitionDegree_eventually_pos hC] with d ha hk
  have hOffsetNonzero : (transitionOffset C u d : ℝ) ≠ 0 := by
    exact_mod_cast (show transitionOffset C u d ≠ 0 by omega)
  have hDegreeNonzero : (transitionDegree C d : ℝ) ≠ 0 := by
    exact_mod_cast (show transitionDegree C d ≠ 0 by omega)
  have hSquaredRatioIdentity :
      ((d : ℝ)^3 / transitionDegree C d) / transitionOffsetRatio C u d =
      ((d : ℝ) / transitionOffset C u d)^2 := by
    dsimp [transitionOffsetRatio]
    by_cases hd0 : d = 0
    · subst d
      simp
    · have hDimensionNonzero : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
      field_simp
  simp only [Function.comp_apply, Pi.div_apply]
  rw [hSquaredRatioIdentity, Real.sqrt_sq (by positivity)]

end Steklov
