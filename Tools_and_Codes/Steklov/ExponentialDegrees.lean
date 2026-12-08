module

public import Steklov.TransitionRounding
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The exponentially large integer degrees at the transition

Here `d = n - 1` is the boundary dimension. For a fixed positive scale `C`,
the source chooses the integer degree `κ(d) = floor (C exp d / d)`.
This file defines that natural floor and its normalized scale `κ(d)d/exp d`.

The floor changes the real degree by less than one. After normalization,
the error is at most `d/exp d`, which tends to zero. Squeezing between
`C - d/exp d` and `C` therefore gives `κ(d)d/exp d → C`.
The positive limit also makes the integer degrees eventually positive.

Every fixed power of `d` is negligible compared with `exp d`. Dividing
that decay by the positive limiting degree scale gives `d^m/κ(d) → 0`.
Apply the same estimate with power `2m` and take square roots to obtain
`d^m/sqrt κ(d) → 0`. These two families of limits control the rounding
and Taylor errors in subsequent transition arguments.
-/

@[expose] public section

namespace Steklov

open Filter Topology

/-- The source's integer degree `floor (C exp d / d)`, with `d = n - 1`.
The natural floor is a total definition; the transition estimates below
use a fixed `C > 0` and eventually positive dimensions and degrees. -/
noncomputable def transitionDegree (C : ℝ) (d : ℕ) : ℕ :=
  ⌊C * Real.exp (d : ℝ) / d⌋₊

/-- Normalize the rounded degree by its exponential scale:
`transitionDegree C d * d / exp d`. For `C > 0`, this tends to `C`. -/
noncomputable def transitionScale (C : ℝ) (d : ℕ) : ℝ :=
  (transitionDegree C d : ℝ) * d / Real.exp (d : ℝ)

/-- Every fixed natural power of the dimension is negligible compared
with its exponential. Transfer Mathlib's real-variable exponential decay
to natural dimensions and rewrite `exp (-d)` as `1/exp d`. -/
lemma nat_polynomial_exp_decay (m : ℕ) :
    Tendsto (fun d : ℕ => (d : ℝ)^m / Real.exp (d : ℝ)) atTop (𝓝 0) := by
  have hDimensionTendsToInfinity : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hExponentialDecay :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp hDimensionTendsToInfinity
  convert hExponentialDecay using 1
  funext d
  simp only [Function.comp_apply, Real.exp_neg, div_eq_mul_inv]

/-- The normalized rounded degree tends to the fixed positive scale `C`.
The floor bounds put it between `C - d/exp d` and `C`, and the gap
tends to zero. The two comparisons are needed only for `d ≥ 1`. -/
theorem transitionDegree_scale_tendsto {C : ℝ} (hC : 0 < C) :
    Tendsto (transitionScale C) atTop (𝓝 C) := by
  have hRoundingScaleTendsToZero :
      Tendsto (fun d : ℕ => (d : ℝ) / Real.exp (d : ℝ)) atTop (𝓝 0) := by
    simpa only [pow_one] using nat_polynomial_exp_decay 1
  have hLowerBoundTendsToScale :
      Tendsto (fun d : ℕ => C - (d : ℝ) / Real.exp (d : ℝ)) atTop (𝓝 C) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hRoundingScaleTendsToZero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLowerBoundTendsToScale tendsto_const_nhds
  -- Lower comparison: the natural floor is greater than the real degree minus one.
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
    have hDimensionPositive : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    let x := C * Real.exp (d : ℝ) / d
    let b := (d : ℝ) / Real.exp (d : ℝ)
    have hUnroundedDegreeNonnegative : 0 ≤ x := by
      dsimp [x]
      positivity
    have hRoundingScaleNonnegative : 0 ≤ b := by
      dsimp [b]
      positivity
    have hFloorBound : x - 1 ≤ (transitionDegree C d : ℝ) := by
      have hFloorSuccessor := Nat.lt_floor_add_one x
      change x < (transitionDegree C d : ℝ) + 1 at hFloorSuccessor
      linarith only [hFloorSuccessor]
    have hNormalizationIdentity : x * b = C := by
      dsimp [x, b]
      field_simp
    have hScaledFloorBound := mul_le_mul_of_nonneg_right hFloorBound hRoundingScaleNonnegative
    rw [show transitionScale C d = (transitionDegree C d : ℝ) * b by
      dsimp [transitionScale, b]
      ring]
    change C - b ≤ (transitionDegree C d : ℝ) * b
    linarith only [hScaledFloorBound, hNormalizationIdentity]
  -- Upper comparison: the floor is at most the nonnegative real degree.
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
    have hDimensionPositive : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    let x := C * Real.exp (d : ℝ) / d
    let b := (d : ℝ) / Real.exp (d : ℝ)
    have hUnroundedDegreeNonnegative : 0 ≤ x := by
      dsimp [x]
      positivity
    have hRoundingScaleNonnegative : 0 ≤ b := by
      dsimp [b]
      positivity
    have hFloorBound : (transitionDegree C d : ℝ) ≤ x := Nat.floor_le hUnroundedDegreeNonnegative
    have hNormalizationIdentity : x * b = C := by
      dsimp [x, b]
      field_simp
    have hScaledFloorBound := mul_le_mul_of_nonneg_right hFloorBound hRoundingScaleNonnegative
    rw [show transitionScale C d = (transitionDegree C d : ℝ) * b by
      dsimp [transitionScale, b]
      ring]
    change (transitionDegree C d : ℝ) * b ≤ C
    linarith only [hScaledFloorBound, hNormalizationIdentity]

/-- For fixed `C > 0`, the rounded degree is positive in all sufficiently
large dimensions. Its normalized scale is eventually positive; a zero
degree would make that scale zero and contradict this fact. -/
lemma transitionDegree_eventually_pos {C : ℝ} (hC : 0 < C) :
    ∀ᶠ d : ℕ in atTop, 0 < transitionDegree C d := by
  have hScaleEventuallyPositive :=
    (transitionDegree_scale_tendsto hC).eventually (eventually_gt_nhds hC)
  filter_upwards [hScaleEventuallyPositive] with d hd
  by_contra hDegreeNotPositive
  have hDegreeZero : transitionDegree C d = 0 := by omega
  simp only [transitionScale, hDegreeZero, Nat.cast_zero, zero_mul, zero_div,
    lt_self_iff_false] at hd

/-- For fixed `C > 0`, every fixed natural power of `d` is negligible
compared with the rounded degree. Divide the decay of `d^(m + 1)/exp d`
by the normalized degree scale, whose limit is the nonzero number `C`. -/
theorem transitionDegree_polynomial_decay {C : ℝ} (hC : 0 < C) (m : ℕ) :
    Tendsto (fun d : ℕ => (d : ℝ)^m / (transitionDegree C d : ℝ)) atTop (𝓝 0) := by
  have hQuotientLimit := (nat_polynomial_exp_decay (m + 1)).div
    (transitionDegree_scale_tendsto hC) hC.ne'
  simp only [zero_div] at hQuotientLimit
  apply hQuotientLimit.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ), transitionDegree_eventually_pos hC] with d hd hk
  have hDimensionNonzero : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hDegreeNonzero : (transitionDegree C d : ℝ) ≠ 0 := by
    exact_mod_cast (show transitionDegree C d ≠ 0 by omega)
  dsimp [transitionScale]
  rw [pow_succ]
  field_simp

/-- Every fixed natural power of `d` is negligible even compared with
the square root of the degree. Apply polynomial decay at exponent `2m`
and use continuity of square root to recover `d^m/sqrt κ`. -/
theorem transitionDegree_sqrt_polynomial_decay {C : ℝ} (hC : 0 < C) (m : ℕ) :
    Tendsto (fun d : ℕ => (d : ℝ)^m / Real.sqrt (transitionDegree C d : ℝ)) atTop (𝓝 0) := by
  have hQuotientLimit := Real.continuous_sqrt.continuousAt.tendsto.comp
    (transitionDegree_polynomial_decay hC (2 * m))
  simp only [Real.sqrt_zero] at hQuotientLimit
  convert hQuotientLimit using 1
  funext d
  have hSquarePowerIdentity : (d : ℝ)^(2 * m) = ((d : ℝ)^m)^2 := by
    rw [← pow_mul]
    congr 1
    omega
  rw [Function.comp_apply, hSquarePowerIdentity, Real.sqrt_div (by positivity),
    Real.sqrt_sq (by positivity)]

end Steklov
