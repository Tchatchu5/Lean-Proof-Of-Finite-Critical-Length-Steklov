module

public import Steklov.LateObstructionEstimate
public import Steklov.ExponentialDegrees
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The limiting late-time deficit at the exponential degree scale

For fixed `C > 0`, let `κ_d = floor(C exp(d)/d)` and
`K_d = κ_d + (d - 1)/2`. The shift is negligible at the exponential
scale: `K_d d / exp(d) → C`, and consequently `K_d / exp(d) → 0`.

For any fixed real `η`, put `r_d = d/4 - η`. The leading part of
`K_d lateRootDeficitBound r_d` factors exactly as

`16K_d r_d exp(-4r_d) =
  (K_d d / exp(d))(4 - 16η/d) exp(4η)`

for positive dimensions, so it tends to `4C exp(4η)`.
The remainder factors into a constant, `K_d/exp(d)`, and
`(1 + r_d)² exp(-d/2)`. Expanding this quadratic and using
polynomial-exponential decay shows that it tends to zero.

Adding proves the explicit deficit limit needed in the source's Lemma
`end`. Combined with the decreasing envelope from the preceding file,
this limit controls every later time uniformly. No positivity assumption
on `η` is needed for the definitions or limit statements in this file.
-/

@[expose] public section

namespace Steklov

open Filter Topology

/-- The centered degree `K_d = κ_d + (d - 1)/2`, with
`κ_d = transitionDegree C d`. The definition is total for all dimensions. -/
noncomputable def centeredTransitionDegree (C : ℝ) (d : ℕ) : ℝ :=
  (transitionDegree C d : ℝ) + ((d : ℝ) - 1) / 2

/-- The late-time endpoint `r_d = d/4 - η`. It eventually exceeds one
for each fixed real `η`; that range property is proved in the next file. -/
noncomputable def lateTransitionStart (η : ℝ) (d : ℕ) : ℝ := (d : ℝ) / 4 - η

/-- The centered degree has the same limiting normalized scale as `κ_d`.
The correction `(d² - d)/(2 exp(d))` tends to zero. -/
lemma centeredTransitionDegree_scale {C : ℝ} (hC : 0 < C) :
    Tendsto (fun d : ℕ => centeredTransitionDegree C d * d / Real.exp d)
      atTop (𝓝 C) := by
  have hDegreeAndShiftLimit := (transitionDegree_scale_tendsto hC).add
    (((nat_polynomial_exp_decay 2).sub (nat_polynomial_exp_decay 1)).div_const 2)
  simp only [sub_self, zero_div, add_zero] at hDegreeAndShiftLimit
  apply hDegreeAndShiftLimit.congr
  intro d
  dsimp [transitionScale, centeredTransitionDegree]
  ring

/-- Every fixed natural power of `d` times `exp(-d/2)` tends to zero.
Specialize mathlib's real-power exponential decay along natural dimensions. -/
lemma nat_polynomial_half_exp_decay (m : ℕ) :
    Tendsto (fun d : ℕ => (d : ℝ)^m * Real.exp (-(1 / 2) * (d : ℝ))) atTop (𝓝 0) := by
  have hDimensionTendsToInfinity : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hRealDecay := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m : ℝ) (1 / 2)
    (by norm_num)).comp hDimensionTendsToInfinity
  convert hRealDecay using 1
  funext d
  simp only [Function.comp_apply, Real.rpow_natCast]

/-- The centered degree divided by `exp(d)` tends to zero.
Multiply its convergent normalized scale by `1/d`, then cancel the
dimension on the eventual range `d ≥ 1`. -/
lemma centeredTransitionDegree_exp_decay {C : ℝ} (hC : 0 < C) :
    Tendsto (fun d : ℕ => centeredTransitionDegree C d / Real.exp d) atTop (𝓝 0) := by
  have hReciprocalTendsToZero : Tendsto (fun d : ℕ => (d : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hProductLimit := (centeredTransitionDegree_scale hC).mul hReciprocalTendsToZero
  simp only [mul_zero] at hProductLimit
  apply hProductLimit.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hDimensionAtLeastOne
  have hDimensionNonzero : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  field_simp

/-- For fixed `C > 0` and any real `η`, the scaled deficit envelope
at `r_d = d/4 - η` tends to `4C exp(4η)`. Factor the leading term
using the centered scale and show that the cubic remainder vanishes
by polynomial-exponential decay. -/
theorem lateRootDeficitBound_tendsto {C : ℝ} (hC : 0 < C) (η : ℝ) :
    Tendsto (fun d : ℕ => centeredTransitionDegree C d *
      lateRootDeficitBound (lateTransitionStart η d)) atTop (𝓝 (4 * C * Real.exp (4 * η))) := by
  have hReciprocalTendsToZero : Tendsto (fun d : ℕ => (d : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hCenteredScaleLimit := centeredTransitionDegree_scale hC
  -- Factor the leading term into the centered scale and a factor tending to four.
  have hLinearFactorLimit :=
    (tendsto_const_nhds (x := (4 : ℝ))).sub (hReciprocalTendsToZero.const_mul (16 * η))
  have hFactoredLeadingLimit :=
    (hCenteredScaleLimit.mul hLinearFactorLimit).mul_const (Real.exp (4 * η))
  simp only [mul_zero, sub_zero] at hFactoredLeadingLimit
  have hLeadingTermLimit : Tendsto (fun d : ℕ => 16 * centeredTransitionDegree C d *
      lateTransitionStart η d * Real.exp (-4 * lateTransitionStart η d))
      atTop (𝓝 (4 * C * Real.exp (4 * η))) := by
    have hFactoredLeadingLimitReordered : Tendsto (fun d : ℕ =>
        (centeredTransitionDegree C d * d / Real.exp d) *
          (4 - (16 * η) * (d : ℝ)⁻¹) * Real.exp (4 * η))
        atTop (𝓝 (4 * C * Real.exp (4 * η))) := by
      simpa only [mul_comm C 4] using hFactoredLeadingLimit
    apply hFactoredLeadingLimitReordered.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hDimensionAtLeastOne
    have hDimensionNonzero : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hExponentialFactorization :
        Real.exp (-4 * lateTransitionStart η d) = Real.exp (4 * η) / Real.exp d := by
      have hExponentIdentity : -4 * lateTransitionStart η d = 4 * η - d := by
        dsimp [lateTransitionStart]
        ring
      rw [hExponentIdentity, Real.exp_sub]
    rw [hExponentialFactorization]
    dsimp [lateTransitionStart]
    field_simp
    ring
  -- Expand the quadratic weight into three polynomial-exponential decay terms.
  have hQuadraticWeightDecay : Tendsto (fun d : ℕ => (1 + lateTransitionStart η d)^2 *
      Real.exp (-(1 / 2) * (d : ℝ))) atTop (𝓝 0) := by
    have hExpandedQuadraticDecay := (((nat_polynomial_half_exp_decay 2).div_const 16).add
      ((nat_polynomial_half_exp_decay 1).mul_const ((1 - η) / 2))).add
      ((nat_polynomial_half_exp_decay 0).mul_const ((1 - η)^2))
    simp only [zero_div, zero_mul, add_zero] at hExpandedQuadraticDecay
    apply hExpandedQuadraticDecay.congr
    intro d
    dsimp [lateTransitionStart]
    ring
  have hFactoredRemainderLimit :=
    ((centeredTransitionDegree_exp_decay hC).mul hQuadraticWeightDecay).mul_const
      (2 * (52 * rootErrorConstant + 14 * rootErrorConstant^2) * Real.exp (6 * η))
  simp only [mul_zero, zero_mul] at hFactoredRemainderLimit
  have hRemainderTermLimit : Tendsto (fun d : ℕ =>
      2 * (52 * rootErrorConstant + 14 * rootErrorConstant^2) * centeredTransitionDegree C d *
        (1 + lateTransitionStart η d)^2 * Real.exp (-6 * lateTransitionStart η d))
        atTop (𝓝 0) := by
    apply hFactoredRemainderLimit.congr
    intro d
    have hExponentialFactorization : Real.exp (-6 * lateTransitionStart η d) =
        Real.exp (6 * η) / Real.exp d * Real.exp (-(1 / 2) * (d : ℝ)) := by
      rw [← Real.exp_sub, ← Real.exp_add]
      congr 1
      dsimp [lateTransitionStart]
      ring
    rw [hExponentialFactorization]
    ring
  -- Add the limiting leading contribution and the vanishing remainder.
  have hCombinedLimit := hLeadingTermLimit.add hRemainderTermLimit
  simp only [add_zero] at hCombinedLimit
  apply hCombinedLimit.congr
  intro d
  dsimp [lateRootDeficitBound]
  ring

end Steklov
