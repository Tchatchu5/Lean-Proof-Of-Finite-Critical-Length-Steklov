module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The maximal tent warping function and its smooth approximations

This file proves scalar warping and energy-density estimates used in Proposition
`degenerated` of `Steklov_critical_lengths_leo_style.tex`.
The meridian coordinate is `r ∈ [0, L]`, with endpoint radius one.

## The tent and its smooth approximations

Any warping function with endpoint values one and derivative bounded in
absolute value by one lies below `tent L r = 1 + min r (L - r)`.
The mean-value bound from each endpoint gives the two linear upper bounds.

The tent is also `1 + L/2 - |r - L/2|`. Replace the absolute value by
`sqrt ((r - L/2)^2 + ε^2)` and normalize at the endpoints to obtain
`smoothTent`. For `ε > 0` this profile is smooth, equals one at both ends,
stays at least one on the interval, and has derivative of absolute value
strictly less than one. These are the analytic profile properties used for
the source's smooth hypersurface approximation.

The scalar bound `0 ≤ sqrt (x^2 + ε^2) - |x| ≤ ε` gives the uniform error
`|smoothTent - tent| ≤ ε`. The profiles lie below the tent, and the error
also gives the relative lower bound `(1 - ε) * tent ≤ smoothTent`.

## Energy-density consequences

For boundary dimension `d = n - 1 ≥ 2`, the radial and angular terms in the
warped energy density have nonnegative exponents `d` and `d - 2`:

`A * h^d + B * h^(d - 2)`, with `A, B ≥ 0`.

Increasing nonnegative `h` increases this density. If `q * H ≤ h` with
`0 ≤ q ≤ 1`, both terms have a common lower factor `q^d`; the angular term
uses `q^d ≤ q^(d - 2)`. `WarpedEnergy.lean` integrates these pointwise bounds.
These scalar results supply ingredients for the geometric comparison; no
function-space or spectral min-max identification is asserted here.
-/

@[expose] public section

namespace Steklov

open Set
open scoped ContDiff

/-! ## The tent bounds every admissible profile -/

/-- The tent profile `1 + min r (L - r)` used for the degenerated maximizing
metric. On `[0, L]` it follows the two unit-slope lines meeting at `L / 2`. -/
def tent (L r : ℝ) : ℝ := 1 + min r (L - r)

/-- A profile with endpoint values one and absolute derivative at most one
lies below the tent on `[0, L]`.
The derivative bound controls the change from each endpoint. Combine the
resulting upper bounds `1 + r` and `1 + L - r` by taking their minimum.
Derivatives are taken within the interval, including at its endpoints. -/
theorem warping_le_tent {L : ℝ} (hL : 0 < L) {h h' : ℝ → ℝ}
    (hf : ∀ r ∈ Icc 0 L, HasDerivWithinAt h (h' r) (Icc 0 L) r)
    (hbound : ∀ r ∈ Icc 0 L, |h' r| ≤ 1) (h0 : h 0 = 1) (h1 : h L = 1)
    {r : ℝ} (hr : r ∈ Icc 0 L) : h r ≤ tent L r := by
  have hDerivativeNormBound : ∀ r ∈ Icc 0 L, ‖h' r‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs] using hbound
  have hFromLeft := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hDerivativeNormBound
    (convex_Icc 0 L) (show 0 ∈ Icc 0 L from ⟨le_rfl, hL.le⟩) hr
  have hFromRight := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hDerivativeNormBound
    (convex_Icc 0 L) (show L ∈ Icc 0 L from ⟨hL.le, le_rfl⟩) hr
  simp only [Real.norm_eq_abs, h0, h1, sub_zero, one_mul,
    abs_of_nonneg hr.1, abs_of_nonpos (sub_nonpos.mpr hr.2)] at hFromLeft hFromRight
  have hFromLeftUpper := (abs_le.mp hFromLeft).2
  have hFromRightUpper := (abs_le.mp hFromRight).2
  unfold tent
  have hMinimumBound : h r - 1 ≤ min r (L - r) :=
    le_min hFromLeftUpper (by linarith only [hFromRightUpper])
  linarith only [hMinimumBound]

/-- The tent can be expressed using the distance to the midpoint.
Check which of its two linear pieces realizes the minimum; the identity
holds for all real `L` and `r`. -/
lemma tent_eq_abs (L r : ℝ) : tent L r = 1 + L / 2 - |r - L / 2| := by
  unfold tent
  by_cases hLeftSide : r ≤ L - r
  · rw [min_eq_left hLeftSide, abs_of_nonpos (by linarith only [hLeftSide])]
    ring
  · rw [min_eq_right (le_of_not_ge hLeftSide), abs_of_nonneg (by linarith)]
    ring

/-! ## Smooth profiles, endpoint normalization, and approximation error -/

/-- The source's square-root smoothing of the tent, normalized to equal one
at both endpoints. Positive `ε` smooths the midpoint corner. Its formula is
defined on all real `r`; the profile estimates specify the meridian interval. -/
noncomputable def smoothTent (L ε r : ℝ) : ℝ :=
  1 + Real.sqrt ((L / 2) ^ 2 + ε ^ 2) - Real.sqrt ((r - L / 2) ^ 2 + ε ^ 2)

/-- Replacing `|x|` by `sqrt (x^2 + ε^2)` adds a quantity between zero and `ε`
when `ε ≥ 0`. Compare squares, using nonnegativity of the square root and
absolute value. This scalar bound controls both smoothing correction terms. -/
lemma sqrt_sq_add_gap {x ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ Real.sqrt (x ^ 2 + ε ^ 2) - |x| ∧
      Real.sqrt (x ^ 2 + ε ^ 2) - |x| ≤ ε := by
  have hSquareRootIdentity := Real.sq_sqrt (show 0 ≤ x ^ 2 + ε ^ 2 by positivity)
  have hRootNonnegative := Real.sqrt_nonneg (x ^ 2 + ε ^ 2)
  have hAbsoluteNonnegative := abs_nonneg x
  have hAbsoluteSquareIdentity := sq_abs x
  have hAbsoluteBelowRoot : |x| ≤ Real.sqrt (x ^ 2 + ε ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε])
  constructor
  · linarith
  · nlinarith [mul_nonneg hAbsoluteNonnegative hε]

/-- The smoothed profile has value one at the left endpoint for all `L` and `ε`.
The two square roots agree there because their centered arguments differ by sign. -/
@[simp] theorem smoothTent_zero (L ε : ℝ) : smoothTent L ε 0 = 1 := by
  unfold smoothTent
  rw [zero_sub, neg_sq]
  ring

/-- The smoothed profile has value one at the right endpoint for all `L` and `ε`.
The centered argument at `r = L` is `L / 2`, so the square roots cancel. -/
@[simp] theorem smoothTent_end (L ε : ℝ) : smoothTent L ε L = 1 := by
  unfold smoothTent
  rw [show L - L / 2 = L / 2 by ring]
  ring

/-- On the meridian interval, the smoothed profile is at least one.
The squared distance to the midpoint is at most `(L / 2)^2`, so its
subtracted square root is at most the endpoint normalization term. -/
theorem one_le_smoothTent {L r : ℝ} (_hL : 0 ≤ L) (hr : r ∈ Icc 0 L) (ε : ℝ) :
    1 ≤ smoothTent L ε r := by
  have hInteriorProductNonnegative : 0 ≤ r * (L - r) :=
    mul_nonneg hr.1 (sub_nonneg.mpr hr.2)
  have hSquaredDistanceBound : (r - L / 2) ^ 2 ≤ (L / 2) ^ 2 := by
    nlinarith only [hInteriorProductNonnegative]
  have hRootComparison : Real.sqrt ((r - L / 2) ^ 2 + ε ^ 2) ≤
      Real.sqrt ((L / 2) ^ 2 + ε ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith only [hSquaredDistanceBound])
  unfold smoothTent
  linarith only [hRootComparison]

/-- The smoothed profile differs from the tent by at most `ε`, uniformly in `r`.
Each square-root correction lies in `[0, ε]`; their difference therefore
lies in `[-ε, ε]`. This bound holds on all real `r` for `L ≥ 0`, `ε ≥ 0`. -/
theorem smoothTent_error {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (r : ℝ) :
    |smoothTent L ε r - tent L r| ≤ ε := by
  obtain ⟨hEndpointGapNonnegative, hEndpointGapUpper⟩ := sqrt_sq_add_gap (x := L / 2) hε
  obtain ⟨hPointGapNonnegative, hPointGapUpper⟩ := sqrt_sq_add_gap (x := r - L / 2) hε
  rw [abs_of_nonneg (by linarith only [hL] : 0 ≤ L / 2)]
    at hEndpointGapNonnegative hEndpointGapUpper
  rw [tent_eq_abs]
  unfold smoothTent
  apply abs_le.mpr
  constructor <;> linarith

/-! ## Smoothness and the strict derivative bound -/

/-- For positive `ε`, the smoothed profile is infinitely differentiable on ℝ.
The inner polynomial is smooth and has strictly positive radicand, so the
square-root composition is smooth everywhere. -/
theorem smoothTent_contDiff {ε : ℝ} (hε : 0 < ε) (L : ℝ) :
    ContDiff ℝ ∞ (smoothTent L ε) := by
  unfold smoothTent
  have hRadicandPositive : ∀ r : ℝ, 0 < (r - L / 2) ^ 2 + ε ^ 2 := by
    intro r
    nlinarith [sq_nonneg (r - L / 2), sq_pos_of_pos hε]
  have hInnerSmooth : ContDiff ℝ ∞ (fun r : ℝ => (r - L / 2) ^ 2 + ε ^ 2) := by fun_prop
  exact contDiff_const.sub (hInnerSmooth.sqrt (fun r => (hRadicandPositive r).ne'))

/-- The derivative is the negative centered coordinate divided by its smoothed
absolute value. Apply the chain rule to the square root and subtract it from
the constant endpoint normalization term. -/
lemma smoothTent_hasDerivAt {ε : ℝ} (hε : 0 < ε) (L r : ℝ) :
    HasDerivAt (smoothTent L ε)
      (-(r - L / 2) / Real.sqrt ((r - L / 2) ^ 2 + ε ^ 2)) r := by
  have hRadicandPositive : 0 < (r - L / 2) ^ 2 + ε ^ 2 := by positivity
  have hInnerDerivative := (((hasDerivAt_id r).sub_const (L / 2)).pow 2).add_const (ε ^ 2)
  have hRootDerivative := hInnerDerivative.sqrt hRadicandPositive.ne'
  have hDifferenceDerivative :=
    (hasDerivAt_const r (1 + Real.sqrt ((L / 2) ^ 2 + ε ^ 2))).sub hRootDerivative
  convert hDifferenceDerivative using 1
  · rfl
  · simp
    ring

/-- For positive `ε`, the smoothed profile has absolute derivative strictly
less than one. The derivative numerator has absolute value `|r - L/2|`,
strictly less than its denominator because `ε^2 > 0`.
This is the strict slope condition used to construct smooth revolution profiles. -/
theorem smoothTent_abs_deriv_lt_one {ε : ℝ} (hε : 0 < ε) (L r : ℝ) :
    |deriv (smoothTent L ε) r| < 1 := by
  rw [(smoothTent_hasDerivAt hε L r).deriv, abs_div, abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hRadicandPositive : 0 < (r - L / 2) ^ 2 + ε ^ 2 := by positivity
  apply (div_lt_one (Real.sqrt_pos.mpr hRadicandPositive)).mpr
  have hStrictRootOrder : Real.sqrt ((r - L / 2) ^ 2) <
      Real.sqrt ((r - L / 2) ^ 2 + ε ^ 2) :=
    (Real.sqrt_lt_sqrt_iff (by positivity)).mpr (by nlinarith [sq_pos_of_pos hε])
  simpa only [Real.sqrt_sq_eq_abs] using hStrictRootOrder

/-! ## Pointwise and relative comparisons with the tent -/

/-- The smoothed profile lies below the tent on the meridian interval.
Apply the general endpoint-and-derivative comparison using the proved
endpoint identities and the strict derivative bound. -/
theorem smoothTent_le_tent {L ε r : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hr : r ∈ Icc 0 L) : smoothTent L ε r ≤ tent L r := by
  apply warping_le_tent hL
    (h' := fun x => deriv (smoothTent L ε) x) ?_ ?_
    (smoothTent_zero L ε) (smoothTent_end L ε) hr
  · intro x hx
    exact (smoothTent_hasDerivAt hε L x).differentiableAt.hasDerivAt.hasDerivWithinAt
  · intro x hx
    exact (smoothTent_abs_deriv_lt_one hε L x).le

/-- The tent is at least one on the meridian interval, since both distances
to the endpoints are nonnegative there. -/
theorem one_le_tent {L r : ℝ} (hr : r ∈ Icc 0 L) : 1 ≤ tent L r := by
  unfold tent
  have hMinimumNonnegative : 0 ≤ min r (L - r) := le_min hr.1 (sub_nonneg.mpr hr.2)
  linarith only [hMinimumNonnegative]

/-- The uniform additive error gives the relative lower bound
`(1 - ε) * tent ≤ smoothTent` on the interval.
The error gives `tent - ε ≤ smoothTent`, and `tent ≥ 1` implies
`(1 - ε) * tent ≤ tent - ε` for `ε ≥ 0`. -/
theorem smoothTent_relative_lower {L ε r : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hr : r ∈ Icc 0 L) : (1 - ε) * tent L r ≤ smoothTent L ε r := by
  have hLowerError := (abs_le.mp (smoothTent_error hL hε r)).1
  have hTentLower := one_le_tent hr
  have hAdditiveLower : tent L r - ε ≤ smoothTent L ε r := by linarith only [hLowerError]
  calc
    (1 - ε) * tent L r ≤ tent L r - ε := by
      nlinarith only [mul_nonneg hε (sub_nonneg.mpr hTentLower)]
    _ ≤ smoothTent L ε r := hAdditiveLower

/-! ## Scalar energy-density estimates -/

/-- Increasing a nonnegative profile value increases the polynomial energy
density when `A, B ≥ 0`. Apply monotonicity of natural powers to both terms.
In the geometric application `d = n - 1 ≥ 2`; algebraically the statement
holds for every natural `d`, with `d - 2` interpreted as natural subtraction. -/
theorem energy_density_mono (d : ℕ) {h H A B : ℝ} (hh : 0 ≤ h) (hhH : h ≤ H)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A * h ^ d + B * h ^ (d - 2) ≤ A * H ^ d + B * H ^ (d - 2) := by
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hhH d) hA)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hhH (d - 2)) hB)

/-- If `q * H ≤ h`, `H ≥ 0`, and `0 ≤ q ≤ 1`, the density at `h` is at
least `q^d` times the density at `H`, for `d ≥ 2` and `A, B ≥ 0`.

The radial term follows directly by raising `q * H ≤ h` to `d`. The angular
term first gives a factor `q^(d - 2)`, which is at least `q^d` because `q ≤ 1`.
This gives the same lower factor for both terms, independent of `A` and `B`. -/
theorem energy_density_relative_lower {d : ℕ} (hd : 2 ≤ d) {q h H A B : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hH : 0 ≤ H) (hqh : q * H ≤ h)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    q ^ d * (A * H ^ d + B * H ^ (d - 2)) ≤ A * h ^ d + B * h ^ (d - 2) := by
  have hWarpingNonnegative : 0 ≤ h := (mul_nonneg hq hH).trans hqh
  have hRadialPowerBound := pow_le_pow_left₀ (mul_nonneg hq hH) hqh d
  have hAngularPowerBound := pow_le_pow_left₀ (mul_nonneg hq hH) hqh (d - 2)
  rw [mul_pow] at hRadialPowerBound hAngularPowerBound
  have hScalePowersOrdered : q ^ d ≤ q ^ (d - 2) :=
    pow_le_pow_of_le_one hq hq1 (by omega)
  have hAngularUniformBound : q ^ d * H ^ (d - 2) ≤ h ^ (d - 2) :=
    (mul_le_mul_of_nonneg_right hScalePowersOrdered (pow_nonneg hH _)).trans hAngularPowerBound
  have hRadialTermBound := mul_le_mul_of_nonneg_left hRadialPowerBound hA
  have hAngularTermBound := mul_le_mul_of_nonneg_left hAngularUniformBound hB
  nlinarith only [hRadialTermBound, hAngularTermBound]

end Steklov
