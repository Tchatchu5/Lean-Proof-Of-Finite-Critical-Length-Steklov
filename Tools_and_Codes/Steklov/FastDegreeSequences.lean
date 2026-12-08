module

public import Steklov.TransitionOffsetLimits
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Degree sequences that dominate every fixed polynomial

To extend the favourable result to every larger degree, later arguments
consider an arbitrary sequence `K(d)`. The proposition `FastDegrees K`
records eventual positivity and `d^m/K(d) → 0` for every natural power `m`.
It requires no monotonicity or upper growth bound.

Every sequence eventually above `floor (C exp d / d)` for fixed `C > 0`
satisfies these properties by comparison. The abstract condition also
applies more broadly to any eventually positive sequence with the stated
polynomial decay, so the later estimates can use exactly those properties.

Taking square roots gives decay relative to `sqrt K` and then to the
fourth root `sqrt (sqrt K)`. The sequence also eventually exceeds the
dimension and therefore tends to infinity.

## Absorb logarithms even at arbitrarily large degrees

The logarithmic factor need not be bounded by a multiple of `d`.
Instead, factor `d^m log K/sqrt K` as
`(d^m/K^(1/4)) * (log K/K^(1/4))`.
The first factor tends to zero by fourth-root decay, and the second
by the real logarithm-versus-positive-power estimate composed with `K → ∞`.
This prepares the crossing-error bounds without any upper bound on the degrees.
-/

@[expose] public section

namespace Steklov

open Filter Topology

/-- An eventually positive natural degree sequence with
`d^m/K(d) → 0` for every fixed natural power `m`.
These are growth properties to be proved for a sequence, rather than
a prescribed formula or a monotonicity condition. -/
structure FastDegrees (K : ℕ → ℕ) : Prop where
  /-- The degree is nonzero in all sufficiently large dimensions. -/
  pos : ∀ᶠ d : ℕ in atTop, 0 < K d
  /-- Every fixed dimension power is negligible relative to the degree. -/
  decay : ∀ m : ℕ, Tendsto (fun d : ℕ => (d : ℝ)^m / (K d : ℝ)) atTop (𝓝 0)

namespace FastDegrees

/-- A sequence eventually above a positive fixed exponential transition
scale is fast. The lower bound gives eventual positivity; compare
reciprocal degrees and squeeze each polynomial ratio to zero. -/
lemma of_transition_lower {K : ℕ → ℕ} {C : ℝ} (hC : 0 < C)
    (hK : ∀ᶠ d : ℕ in atTop, transitionDegree C d ≤ K d) : FastDegrees K := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hK, transitionDegree_eventually_pos hC] with d hdk hd
    omega
  · intro m
    apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_
      (transitionDegree_polynomial_decay hC m)
    filter_upwards [hK, transitionDegree_eventually_pos hC] with d hdk hd
    have hThresholdDegreePositive : (0 : ℝ) < transitionDegree C d := by exact_mod_cast hd
    have hDegreeLowerBoundReal : (transitionDegree C d : ℝ) ≤ K d := by exact_mod_cast hdk
    exact div_le_div_of_nonneg_left (by positivity) hThresholdDegreePositive hDegreeLowerBoundReal

/-- Every fixed dimension power is negligible relative to `sqrt K(d)`.
Apply the defining decay at power `2m` and take square roots. -/
lemma sqrt_decay {K : ℕ → ℕ} (hK : FastDegrees K) (m : ℕ) :
    Tendsto (fun d : ℕ => (d : ℝ)^m / Real.sqrt (K d : ℝ)) atTop (𝓝 0) := by
  have hLimit := Real.continuous_sqrt.continuousAt.tendsto.comp (hK.decay (2 * m))
  simp only [Real.sqrt_zero] at hLimit
  convert hLimit using 1
  funext d
  have hSquarePowerIdentity : (d : ℝ)^(2 * m) = ((d : ℝ)^m)^2 := by
    rw [← pow_mul]
    congr 1
    omega
  rw [Function.comp_apply, hSquarePowerIdentity, Real.sqrt_div (by positivity),
    Real.sqrt_sq (by positivity)]

/-- Every fixed dimension power is negligible relative to the fourth
root `sqrt (sqrt K(d))`. Repeat the square-root argument at power `2m`. -/
lemma quarter_decay {K : ℕ → ℕ} (hK : FastDegrees K) (m : ℕ) :
    Tendsto (fun d : ℕ => (d : ℝ)^m / Real.sqrt (Real.sqrt (K d : ℝ))) atTop (𝓝 0) := by
  have hLimit := Real.continuous_sqrt.continuousAt.tendsto.comp (hK.sqrt_decay (2 * m))
  simp only [Real.sqrt_zero] at hLimit
  convert hLimit using 1
  funext d
  have hSquarePowerIdentity : (d : ℝ)^(2 * m) = ((d : ℝ)^m)^2 := by
    rw [← pow_mul]
    congr 1
    omega
  rw [Function.comp_apply, hSquarePowerIdentity, Real.sqrt_div (by positivity),
    Real.sqrt_sq (by positivity)]

/-- A fast sequence eventually exceeds the dimension. The ratio `d/K(d)`
is eventually below one, and eventual positivity permits clearing its denominator. -/
lemma eventually_dimension_le {K : ℕ → ℕ} (hK : FastDegrees K) :
    ∀ᶠ d : ℕ in atTop, d ≤ K d := by
  have hRatioEventuallySmall :=
    (hK.decay 1).eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hRatioEventuallySmall, hK.pos] with d hd hk
  have hDegreePositive : (0 : ℝ) < K d := by exact_mod_cast hk
  simp only [pow_one] at hd
  have hDegreeDominatesDimension : d < K d := by exact_mod_cast (div_lt_one hDegreePositive).mp hd
  omega

/-- A fast degree sequence tends to infinity, since it eventually bounds
the dimension below and the natural dimensions themselves tend to infinity. -/
lemma tendsto_atTop {K : ℕ → ℕ} (hK : FastDegrees K) :
    Tendsto (fun d : ℕ => (K d : ℝ)) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  have hDimensionTendsToInfinity : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  filter_upwards [hK.eventually_dimension_le, hDimensionTendsToInfinity.eventually_ge_atTop b]
    with d hd hb
  have hDimensionBoundReal : (d : ℝ) ≤ K d := by exact_mod_cast hd
  exact hb.trans hDimensionBoundReal

/-- Even with a logarithmic degree factor, the weighted ratio
`d^m log K(d)/sqrt K(d)` tends to zero. Split the square-root denominator
into two fourth roots, use polynomial decay for one factor and
`log x/x^(1/4) → 0` for the other, then multiply their limits. -/
lemma weighted_log_decay {K : ℕ → ℕ} (hK : FastDegrees K) (m : ℕ) :
    Tendsto (fun d : ℕ => (d : ℝ)^m * Real.log (K d : ℝ) / Real.sqrt (K d : ℝ))
      atTop (𝓝 0) := by
  have hRealLogDecay :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
  have hComposedLogDecay := hRealLogDecay.comp hK.tendsto_atTop
  have hFourthRootLogDecay : Tendsto (fun d : ℕ => Real.log (K d : ℝ) /
      Real.sqrt (Real.sqrt (K d : ℝ))) atTop (𝓝 0) := by
    convert hComposedLogDecay using 1
    funext d
    simp only [Function.comp_apply]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (Nat.cast_nonneg (K d))]
    norm_num
  -- Multiply the two fourth-root ratios and identify their product in the positive range.
  have hLimit := (hK.quarter_decay m).mul hFourthRootLogDecay
  simp only [zero_mul] at hLimit
  apply hLimit.congr'
  filter_upwards [hK.pos] with d hd
  have hDegreePositive : (0 : ℝ) < K d := by exact_mod_cast hd
  let v := Real.sqrt (Real.sqrt (K d : ℝ))
  have hFourthRootSquared : v^2 = Real.sqrt (K d : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hFourthRootPositive : 0 < v := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hDegreePositive)
  change (d : ℝ)^m / v * (Real.log (K d : ℝ) / v) = _
  rw [← hFourthRootSquared]
  field_simp

end FastDegrees
end Steklov
