module

public import Steklov.FastDegreeSequences

/-!
# Rounded offsets for arbitrary fast degree sequences

Let `K : ℕ → ℕ` satisfy `FastDegrees K`, and fix `u ≥ 0`.
The source's offset construction is now evaluated at `κ = K(d)`:
`a(d) = nearestNat (sqrt (K(d)/d * (1 + u/d)))`.
The target remains `r(d) = 1/d + u/d²`, and the normalized squared
ratio is `R(d) = d a(d)²/K(d)`.

The finite rounding inequalities from `TransitionRounding.lean` apply
unchanged. Factor the unrounded offset as `sqrt K * sqrt r`, divide
the half-unit error by `sqrt K`, and obtain `a/sqrt K → 0`.
For the squared ratio, the bound is

`d² |a²/K - r| ≤ (d²/sqrt K) sqrt r + d²/(4K) → 0`.

The required degree decay follows from `FastDegrees`, so an explicit
exponential formula for `K` is unnecessary. The target correction
survives as `d(R - 1) → u`; consequently `R → 1` and the natural
offsets are eventually positive. Finally, the identity
`(d/a)² = (d³/K)/R` gives `d/a → 0` after taking square roots.

These limits prepare the finite error estimates for degrees with no
upper growth bound. Only the stated fast-sequence properties are used.
-/

@[expose] public section

namespace Steklov

open Filter Topology

/-- The nearest-integer offset at degree `K(d)`, with the same target
as the source's favourable construction. The later limits use
`FastDegrees K` and a fixed nonnegative parameter `u`. -/
noncomputable def sequenceOffset (K : ℕ → ℕ) (u : ℝ) (d : ℕ) : ℕ :=
  nearestNat (Real.sqrt ((K d : ℝ) / d * (1 + u / d)))

/-- The normalized squared offset ratio `R(d) = d a(d)²/K(d)`.
It tends to one and retains the correction `d(R - 1) → u`. -/
noncomputable def sequenceOffsetRatio (K : ℕ → ℕ) (u : ℝ) (d : ℕ) : ℝ :=
  (d : ℝ) * (sequenceOffset K u d : ℝ)^2 / K d

/-- Factor the offset radicand exactly as `K(d) * transitionTarget u d`.
This separates the degree from the target `1/d + u/d²`. -/
lemma sequenceOffset_radicand (K : ℕ → ℕ) (u : ℝ) (d : ℕ) :
    (K d : ℝ) / d * (1 + u / d) =
      (K d : ℝ) * transitionTarget u d := by
  unfold transitionTarget
  ring

/-- The unrounded offset equals `sqrt K(d) * sqrt r(d)`.
Use the radicand identity and nonnegativity of the natural degree
to apply the square-root product formula. -/
lemma sequenceOffset_sqrt_factor (K : ℕ → ℕ) (u : ℝ) (d : ℕ) :
    Real.sqrt ((K d : ℝ) / d * (1 + u / d)) =
      Real.sqrt (K d : ℝ) * Real.sqrt (transitionTarget u d) := by
  rw [sequenceOffset_radicand, Real.sqrt_mul (Nat.cast_nonneg _)]

/-- The rounded offset satisfies `a/sqrt K → 0`.
Its difference from `sqrt r` is bounded by `1/(2 sqrt K)` on the
eventual positive-degree range; both the bound and `sqrt r` tend to zero. -/
theorem sequenceOffset_over_sqrt_tendsto {K : ℕ → ℕ} {u : ℝ} (hK : FastDegrees K) (_hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => (sequenceOffset K u d : ℝ) /
      Real.sqrt (K d : ℝ)) atTop (𝓝 0) := by
  have hTargetSquareRootLimit :
      Tendsto (fun d : ℕ => Real.sqrt (transitionTarget u d)) atTop (𝓝 0) := by
    have hLimit := Real.continuous_sqrt.continuousAt.tendsto.comp (transitionTarget_tendsto u)
    simp only [Real.sqrt_zero] at hLimit
    convert hLimit using 1
    funext d
    simp only [Function.comp_apply]
  have hHalfUnitErrorLimit : Tendsto (fun d : ℕ => (1 / 2 : ℝ) /
      Real.sqrt (K d : ℝ)) atTop (𝓝 0) := by
    have hLimit := (hK.sqrt_decay 0).const_mul (1 / 2 : ℝ)
    simp only [pow_zero, mul_zero] at hLimit
    convert hLimit using 1
    funext d
    ring
  have hNormalizedDifferenceLimit : Tendsto (fun d : ℕ => (sequenceOffset K u d : ℝ) /
      Real.sqrt (K d : ℝ) - Real.sqrt (transitionTarget u d)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_ hHalfUnitErrorLimit
    filter_upwards [hK.pos] with d hk
    have hDegreePositive : (0 : ℝ) < K d := by exact_mod_cast hk
    have hDegreeSquareRootPositive := Real.sqrt_pos.mpr hDegreePositive
    have hRoundingError := nearestNat_error (Real.sqrt_nonneg
      ((K d : ℝ) / d * (1 + u / d)))
    change |(sequenceOffset K u d : ℝ) -
      Real.sqrt ((K d : ℝ) / d * (1 + u / d))| ≤ 1 / 2 at hRoundingError
    have hNormalizedDifferenceIdentity :
        (sequenceOffset K u d : ℝ) / Real.sqrt (K d : ℝ) -
        Real.sqrt (transitionTarget u d) =
        ((sequenceOffset K u d : ℝ) -
          Real.sqrt ((K d : ℝ) / d * (1 + u / d))) /
          Real.sqrt (K d : ℝ) := by
      rw [sequenceOffset_sqrt_factor]
      field_simp
    rw [hNormalizedDifferenceIdentity, abs_div, abs_of_pos hDegreeSquareRootPositive]
    exact div_le_div_of_nonneg_right hRoundingError hDegreeSquareRootPositive.le
  have hLimit := hNormalizedDifferenceLimit.add hTargetSquareRootLimit
  simp only [add_zero] at hLimit
  apply hLimit.congr
  intro d
  ring

/-- The squared-ratio rounding error is `o(1/d²)` along a fast sequence.
Multiply the finite ratio error by `d²` and squeeze its absolute value
by `(d²/sqrt K)sqrt r + d²/(4K)`, using the fast-sequence decay limits. -/
theorem sequenceOffset_second_order_error {K : ℕ → ℕ} {u : ℝ} (hK : FastDegrees K) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => (d : ℝ)^2 *
      ((sequenceOffset K u d : ℝ)^2 / K d - transitionTarget u d))
      atTop (𝓝 0) := by
  have hTargetSquareRootLimit :
      Tendsto (fun d : ℕ => Real.sqrt (transitionTarget u d)) atTop (𝓝 0) := by
    have hLimit := Real.continuous_sqrt.continuousAt.tendsto.comp (transitionTarget_tendsto u)
    simp only [Real.sqrt_zero] at hLimit
    convert hLimit using 1
    funext d
    simp only [Function.comp_apply]
  have hErrorBoundLimit : Tendsto (fun d : ℕ =>
      ((d : ℝ)^2 / Real.sqrt (K d : ℝ)) * Real.sqrt (transitionTarget u d) +
        (1 / 4 : ℝ) * ((d : ℝ)^2 / K d)) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero, add_zero] using
      ((hK.sqrt_decay 2).mul hTargetSquareRootLimit).add
        ((hK.decay 2).const_mul (1 / 4 : ℝ))
  rw [tendsto_zero_iff_abs_tendsto_zero]
  -- Apply the finite rounding inequality where dimension and degree are positive.
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_ hErrorBoundLimit
  filter_upwards [hK.pos, eventually_ge_atTop (1 : ℕ)] with d hk hd
  have hDegreePositive : (0 : ℝ) < K d := by exact_mod_cast hk
  have hDimensionPositive : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hRoundingError := transition_rounding_error hDegreePositive hDimensionPositive hu
  change |(sequenceOffset K u d : ℝ)^2 / K d - transitionTarget u d| ≤
      (Real.sqrt ((K d : ℝ) / d * (1 + u / d)) + 1 / 4) /
        K d at hRoundingError
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (d : ℝ)^2 * ((Real.sqrt ((K d : ℝ) / d * (1 + u / d)) + 1 / 4) /
        K d) := mul_le_mul_of_nonneg_left hRoundingError (sq_nonneg _)
    _ = _ := by
      rw [sequenceOffset_sqrt_factor]
      have hSquareRootRatio := Real.sqrt_div_self' (x := (K d : ℝ))
      calc
        _ = (d : ℝ)^2 * Real.sqrt (transitionTarget u d) *
            (Real.sqrt (K d : ℝ) / K d) +
            (1 / 4 : ℝ) * ((d : ℝ)^2 / K d) := by ring
        _ = _ := by
          rw [hSquareRootRatio]
          ring

/-- The target correction survives rounding for arbitrary fast degrees:
`d(R - 1) → u`. Add `u` to the second-order error limit and use the
exact target identity in the eventual nonzero-dimension range. -/
theorem sequenceOffsetRatio_second_order {K : ℕ → ℕ} {u : ℝ} (hK : FastDegrees K) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => (d : ℝ) * (sequenceOffsetRatio K u d - 1)) atTop (𝓝 u) := by
  have hLimit := (sequenceOffset_second_order_error hK hu).const_add u
  simp only [add_zero] at hLimit
  apply hLimit.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
  have hDimensionNonzero : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  dsimp [sequenceOffsetRatio, transitionTarget]
  field_simp
  ring

/-- The normalized squared offset ratio tends to one.
Multiply `d(R - 1) → u` by `1/d → 0`, then add one. -/
theorem sequenceOffsetRatio_tendsto {K : ℕ → ℕ} {u : ℝ} (hK : FastDegrees K) (hu : 0 ≤ u) :
    Tendsto (sequenceOffsetRatio K u) atTop (𝓝 1) := by
  have hLimit := (sequenceOffsetRatio_second_order hK hu).mul nat_inverse_tendsto_zero
  simp only [mul_zero] at hLimit
  have hNormalizedDifferenceLimit :
      Tendsto (fun d : ℕ => sequenceOffsetRatio K u d - 1) atTop (𝓝 0) := by
    apply hLimit.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
    have hDimensionNonzero : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    field_simp
  have hRatioLimit := hNormalizedDifferenceLimit.add_const 1
  simp only [zero_add] at hRatioLimit
  apply hRatioLimit.congr
  intro d
  ring

/-- The natural offsets are eventually positive: a zero offset would
make its squared ratio zero, contradicting convergence of that ratio to one. -/
lemma sequenceOffset_eventually_pos {K : ℕ → ℕ} {u : ℝ} (hK : FastDegrees K) (hu : 0 ≤ u) :
    ∀ᶠ d : ℕ in atTop, 0 < sequenceOffset K u d := by
  have hRatioEventuallyPositive := (sequenceOffsetRatio_tendsto hK hu).eventually
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hRatioEventuallyPositive] with d hd
  by_contra hOffsetNotPositive
  have hOffsetZero : sequenceOffset K u d = 0 := by omega
  simp only [sequenceOffsetRatio, hOffsetZero, Nat.cast_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    mul_zero, zero_div, lt_self_iff_false] at hd

/-- The reciprocal offset absorbs a factor of dimension: `d/a → 0`.
Divide `d³/K → 0` by `R → 1`, identify the quotient with `(d/a)²`
when the degree and offset are nonzero, and take square roots. -/
theorem sequenceOffset_inverse_decay {K : ℕ → ℕ} {u : ℝ} (hK : FastDegrees K) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => (d : ℝ) / sequenceOffset K u d) atTop (𝓝 0) := by
  have hLimit := (hK.decay 3).div
    (sequenceOffsetRatio_tendsto hK hu) (by norm_num : (1 : ℝ) ≠ 0)
  norm_num only [zero_div] at hLimit
  have hSquareRootLimit := Real.continuous_sqrt.continuousAt.tendsto.comp hLimit
  simp only [Real.sqrt_zero] at hSquareRootLimit
  apply hSquareRootLimit.congr'
  filter_upwards [sequenceOffset_eventually_pos hK hu,
    hK.pos] with d ha hk
  have hOffsetNonzero : (sequenceOffset K u d : ℝ) ≠ 0 := by
    exact_mod_cast (show sequenceOffset K u d ≠ 0 by omega)
  have hDegreeNonzero : (K d : ℝ) ≠ 0 := by
    exact_mod_cast (show K d ≠ 0 by omega)
  have hSquaredRatioIdentity : ((d : ℝ)^3 / K d) / sequenceOffsetRatio K u d =
      ((d : ℝ) / sequenceOffset K u d)^2 := by
    dsimp [sequenceOffsetRatio]
    by_cases hd0 : d = 0
    · subst d
      simp
    · have hDimensionNonzero : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
      field_simp
  simp only [Function.comp_apply, Pi.div_apply]
  rw [hSquaredRatioIdentity, Real.sqrt_sq (by positivity)]

end Steklov
