module

public import Steklov.Warping
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Variational energy comparisons for the tent approximation

This file integrates the scalar density estimates from `Warping.lean`.
In the geometric application, `d = n - 1 ≥ 2` is the boundary dimension,
`L > 0` is the meridian length, and `h` is a warping profile.
The nonnegative functions `A` and `B` represent the squared radial and angular
derivatives after integration over the sphere. The energy is

`integral (r = 0, ..., L), A r * h r ^ d + B r * h r ^ (d - 2)`.

## Comparison and convergence

For continuous nonnegative coefficients, integrating the pointwise density
comparison proves monotonicity in a nonnegative profile. The tent and its
smooth approximations satisfy the uniform two-sided comparison

`(1 - ε)^d * E(tent) ≤ E(smoothTent ε) ≤ E(tent)`, for `0 < ε ≤ 1`.

The lower factor comes from the relative profile bound and tends to one as
`ε` tends to zero. It is independent of the coefficient functions. Squeezing
between the two energy bounds proves convergence for fixed continuous `A, B`.

## Integrable coefficient version and scope

The last results allow interval-integrable `A, B` that are nonnegative almost
everywhere on `[0, L]`. Continuous profiles have bounded powers there, so the
products remain integrable. Apply the same pointwise estimates almost everywhere
and use monotonicity of the interval integral to obtain the two-sided comparison.

These results supply the energy estimates in Proposition `degenerated` of
`Steklov_critical_lengths_leo_style.tex`. The coefficients are abstract real
functions; Sobolev traces, the boundary denominator, and a spectral min-max
identification require separate formalization.
-/

@[expose] public section

namespace Steklov

open Set MeasureTheory Filter Topology

/-! ## Define the energy and prove monotonicity for continuous coefficients -/

/-- The interval integral of the radial and angular energy terms for a profile.
In the geometric application `d ≥ 2`, so the natural exponents `d` and `d - 2`
agree with the nonnegative exponents in the warped-product energy formula. -/
noncomputable def warpedEnergy (d : ℕ) (L : ℝ) (h A B : ℝ → ℝ) : ℝ :=
  ∫ r in 0..L, A r * h r ^ d + B r * h r ^ (d - 2)

/-- Continuous profiles and coefficients give a continuous polynomial density
on the meridian interval. Sums, products, and natural powers preserve continuity. -/
lemma energyDensity_continuousOn {d : ℕ} {L : ℝ} {h A B : ℝ → ℝ}
    (hh : ContinuousOn h (Icc 0 L)) (hA : ContinuousOn A (Icc 0 L))
    (hB : ContinuousOn B (Icc 0 L)) :
    ContinuousOn (fun r => A r * h r ^ d + B r * h r ^ (d - 2)) (Icc 0 L) :=
  (hA.mul (hh.pow d)).add (hB.mul (hh.pow (d - 2)))

/-- Ordered nonnegative continuous profiles give ordered energies when the
continuous coefficients are nonnegative on `[0, L]` and `L ≥ 0`.
Continuity makes both densities interval-integrable. Integrate the pointwise
comparison from `energy_density_mono`. The polynomial statement allows any
natural `d`; the intended geometric application has `d = n - 1 ≥ 2`. -/
theorem warpedEnergy_mono {d : ℕ} {L : ℝ} (hL : 0 ≤ L) {h H A B : ℝ → ℝ}
    (hh : ContinuousOn h (Icc 0 L)) (hH : ContinuousOn H (Icc 0 L))
    (hA : ContinuousOn A (Icc 0 L)) (hB : ContinuousOn B (Icc 0 L))
    (hh0 : ∀ r ∈ Icc 0 L, 0 ≤ h r) (hhH : ∀ r ∈ Icc 0 L, h r ≤ H r)
    (hA0 : ∀ r ∈ Icc 0 L, 0 ≤ A r) (hB0 : ∀ r ∈ Icc 0 L, 0 ≤ B r) :
    warpedEnergy d L h A B ≤ warpedEnergy d L H A B := by
  unfold warpedEnergy
  apply intervalIntegral.integral_mono_on hL
    ((energyDensity_continuousOn hh hA hB).intervalIntegrable_of_Icc hL)
    ((energyDensity_continuousOn hH hA hB).intervalIntegrable_of_Icc hL)
  intro r hr
  exact energy_density_mono d (hh0 r hr) (hhH r hr) (hA0 r hr) (hB0 r hr)

/-- The tent profile is continuous everywhere, since it is one plus the
minimum of two continuous affine functions. -/
lemma continuous_tent (L : ℝ) : Continuous (tent L) := by
  unfold tent
  fun_prop

/-! ## Uniform energy comparison and convergence for continuous coefficients -/

/-- For `d ≥ 2`, `L > 0`, and `0 < ε ≤ 1`, the smoothed energy is between
`(1 - ε)^d` times the tent energy and the tent energy itself.

Integrate the common lower density factor with `q = 1 - ε`. For the upper
bound, use profile monotonicity and `smoothTent ≤ tent`. The multiplicative
factor is independent of the continuous nonnegative coefficients `A, B`. -/
theorem smoothTent_energy_comparison {d : ℕ} (hd : 2 ≤ d) {L ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hε1 : ε ≤ 1) {A B : ℝ → ℝ}
    (hA : ContinuousOn A (Icc 0 L)) (hB : ContinuousOn B (Icc 0 L))
    (hA0 : ∀ r ∈ Icc 0 L, 0 ≤ A r) (hB0 : ∀ r ∈ Icc 0 L, 0 ≤ B r) :
    (1 - ε) ^ d * warpedEnergy d L (tent L) A B ≤
      warpedEnergy d L (smoothTent L ε) A B ∧
    warpedEnergy d L (smoothTent L ε) A B ≤ warpedEnergy d L (tent L) A B := by
  have hTentContinuous := (continuous_tent L).continuousOn (s := Icc 0 L)
  have hSmoothContinuous := (smoothTent_contDiff hε L).continuous.continuousOn (s := Icc 0 L)
  have hScaleNonnegative : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  have hScaleAtMostOne : 1 - ε ≤ 1 := by linarith only [hε]
  have hTentNonnegative : ∀ r ∈ Icc 0 L, 0 ≤ tent L r := by
    intro r hr
    exact (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_tent hr)
  have hSmoothNonnegative : ∀ r ∈ Icc 0 L, 0 ≤ smoothTent L ε r := by
    intro r hr
    exact (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_smoothTent hL.le hr ε)
  constructor
  · have hScaledTentDensityContinuous :=
      (energyDensity_continuousOn (d := d) hTentContinuous hA hB).const_mul ((1 - ε) ^ d)
    have hSmoothDensityContinuous := energyDensity_continuousOn (d := d) hSmoothContinuous hA hB
    have hLowerIntegralOrder := intervalIntegral.integral_mono_on (μ := volume) hL.le
      (hScaledTentDensityContinuous.intervalIntegrable_of_Icc hL.le)
      (hSmoothDensityContinuous.intervalIntegrable_of_Icc hL.le)
      (fun r hr => energy_density_relative_lower hd hScaleNonnegative hScaleAtMostOne
        (hTentNonnegative r hr)
        (smoothTent_relative_lower hL.le hε.le hr) (hA0 r hr) (hB0 r hr))
    simpa only [intervalIntegral.integral_const_mul, warpedEnergy] using hLowerIntegralOrder
  · exact warpedEnergy_mono hL.le hSmoothContinuous hTentContinuous hA hB hSmoothNonnegative
      (fun r hr => smoothTent_le_tent hL hε hr) hA0 hB0

/-- For fixed continuous nonnegative coefficients, the smoothed energy tends
to the tent energy as `ε` tends to zero through positive values.
The two-sided comparison holds eventually, since `0 < ε < 1` eventually.
Its lower factor tends to one and its upper energy is constant, so squeezing
proves the limit without exchanging a limit and an integral. -/
theorem smoothTent_energy_tendsto {d : ℕ} (hd : 2 ≤ d) {L : ℝ} (hL : 0 < L)
    {A B : ℝ → ℝ} (hA : ContinuousOn A (Icc 0 L)) (hB : ContinuousOn B (Icc 0 L))
    (hA0 : ∀ r ∈ Icc 0 L, 0 ≤ A r) (hB0 : ∀ r ∈ Icc 0 L, 0 ≤ B r) :
    Tendsto (fun ε : ℝ => warpedEnergy d L (smoothTent L ε) A B)
      (𝓝[>] 0) (𝓝 (warpedEnergy d L (tent L) A B)) := by
  have hEpsilonTendstoZero : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hLowerBoundTendsto : Tendsto (fun ε : ℝ => (1 - ε) ^ d * warpedEnergy d L (tent L) A B)
      (𝓝[>] 0) (𝓝 (warpedEnergy d L (tent L) A B)) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hEpsilonTendstoZero).pow d).mul
      (tendsto_const_nhds (x := warpedEnergy d L (tent L) A B))
  have hEventuallySmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hEventuallyPositive : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hEventualComparison : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (1 - ε) ^ d * warpedEnergy d L (tent L) A B ≤
          warpedEnergy d L (smoothTent L ε) A B ∧
        warpedEnergy d L (smoothTent L ε) A B ≤ warpedEnergy d L (tent L) A B := by
    filter_upwards [hEventuallySmall, hEventuallyPositive] with ε hε1 hε
    exact smoothTent_energy_comparison hd hL hε hε1.le hA hB hA0 hB0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLowerBoundTendsto tendsto_const_nhds
    (hEventualComparison.mono fun ε h => h.1) (hEventualComparison.mono fun ε h => h.2)

/-! ## The same comparison for integrable coefficients -/

/-- A continuous profile on the compact meridian interval and interval-integrable
coefficients give an interval-integrable density. Its natural powers are
continuous bounded multipliers; add the two resulting integrable products. -/
lemma energyDensity_intervalIntegrable {d : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {h A B : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 L))
    (hA : IntervalIntegrable A volume 0 L) (hB : IntervalIntegrable B volume 0 L) :
    IntervalIntegrable (fun r => A r * h r ^ d + B r * h r ^ (d - 2)) volume 0 L := by
  have hProfileOnUnorderedInterval : ContinuousOn h (uIcc 0 L) := by
    simpa only [uIcc_of_le hL] using hh
  exact (hA.mul_continuousOn (hProfileOnUnorderedInterval.pow d)).add
    (hB.mul_continuousOn (hProfileOnUnorderedInterval.pow (d - 2)))

/-- The two-sided energy comparison also holds for interval-integrable
coefficients that are nonnegative almost everywhere on `[0, L]`.

The tent and smoothed densities are integrable by continuity of the profiles.
On almost every point of the interval, apply the scalar comparisons with the
given coefficient signs. Monotonicity of the interval integral then proves
both bounds, with the same coefficient-independent factor `(1 - ε)^d`. -/
theorem smoothTent_energy_comparison_integrable {d : ℕ} (hd : 2 ≤ d) {L ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hε1 : ε ≤ 1) {A B : ℝ → ℝ}
    (hA : IntervalIntegrable A volume 0 L) (hB : IntervalIntegrable B volume 0 L)
    (hA0 : ∀ᵐ r ∂volume.restrict (Icc 0 L), 0 ≤ A r)
    (hB0 : ∀ᵐ r ∂volume.restrict (Icc 0 L), 0 ≤ B r) :
    (1 - ε) ^ d * warpedEnergy d L (tent L) A B ≤
      warpedEnergy d L (smoothTent L ε) A B ∧
    warpedEnergy d L (smoothTent L ε) A B ≤ warpedEnergy d L (tent L) A B := by
  have hTentDensityIntegrable := energyDensity_intervalIntegrable (d := d) hL.le
    (continuous_tent L).continuousOn hA hB
  have hSmoothDensityIntegrable := energyDensity_intervalIntegrable (d := d) hL.le
    (smoothTent_contDiff hε L).continuous.continuousOn hA hB
  have hAlmostEverywhereInInterval : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) L), r ∈ Icc 0 L :=
    ae_restrict_mem measurableSet_Icc
  constructor
  · have hScaledTentIntegrable := hTentDensityIntegrable.const_mul ((1 - ε) ^ d)
    have hLowerDensityOrder : (fun r => (1 - ε) ^ d *
        (A r * tent L r ^ d + B r * tent L r ^ (d - 2))) ≤ᵐ[volume.restrict (Icc 0 L)]
        (fun r => A r * smoothTent L ε r ^ d + B r * smoothTent L ε r ^ (d - 2)) := by
      filter_upwards [hAlmostEverywhereInInterval, hA0, hB0]
        with r hr hRadialNonnegative hAngularNonnegative
      have hTentNonnegative : 0 ≤ tent L r :=
        (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_tent hr)
      exact energy_density_relative_lower hd (sub_nonneg.mpr hε1)
        (show 1 - ε ≤ 1 by linarith only [hε]) hTentNonnegative
        (smoothTent_relative_lower hL.le hε.le hr) hRadialNonnegative hAngularNonnegative
    have hLowerIntegralOrder := intervalIntegral.integral_mono_ae_restrict hL.le
      hScaledTentIntegrable hSmoothDensityIntegrable hLowerDensityOrder
    simpa only [intervalIntegral.integral_const_mul, warpedEnergy] using hLowerIntegralOrder
  · have hUpperDensityOrder : (fun r => A r * smoothTent L ε r ^ d +
        B r * smoothTent L ε r ^ (d - 2)) ≤ᵐ[volume.restrict (Icc 0 L)]
        (fun r => A r * tent L r ^ d + B r * tent L r ^ (d - 2)) := by
      filter_upwards [hAlmostEverywhereInInterval, hA0, hB0]
        with r hr hRadialNonnegative hAngularNonnegative
      have hSmoothNonnegative : 0 ≤ smoothTent L ε r :=
        (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_smoothTent hL.le hr ε)
      exact energy_density_mono d hSmoothNonnegative
        (smoothTent_le_tent hL hε hr) hRadialNonnegative hAngularNonnegative
    exact intervalIntegral.integral_mono_ae_restrict hL.le
      hSmoothDensityIntegrable hTentDensityIntegrable hUpperDensityOrder

end Steklov
