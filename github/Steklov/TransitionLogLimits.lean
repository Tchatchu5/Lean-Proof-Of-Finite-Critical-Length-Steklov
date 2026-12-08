module

public import Steklov.TransitionOffsetLimits

/-!
# The logarithmic scale that produces the quarter constant

Fix `C > 0`, `u ≥ 0`, and write `κ`, `a` for the rounded degree and
offset. The crossing expansion uses `H = log (2κ/a)`.
The degree scale `S = κd/exp d` tends to `C`, while the offset ratio
`R = d a²/κ` tends to one. For positive dimension, degree, and offset,
the exact identity is

`2H - d = log (4S) - log R`.

It follows that `2H - d → log (4C)`. The factor `4` comes from
squaring `2κ/a`; it is the logarithmic source of the sharp quarter
scale in the later sign argument.

Dividing the centered limit by `d` gives `H/d → 1/2`. Adding the
fixed shift `2` does not change that normalized limit, so also
`(H + 2)/d → 1/2`. These bounded logarithmic ratios are used to
control the explicit crossing remainder in subsequent files.
-/

@[expose] public section

namespace Steklov

open Filter Topology

/-- The source's crossing logarithm `H = log (2κ/a)` evaluated at the
rounded exponential degree and nearest-integer offset. -/
noncomputable def transitionLog (C u : ℝ) (d : ℕ) : ℝ :=
  Real.log (2 * (transitionDegree C d : ℝ) / transitionOffset C u d)

/-- For positive dimension, degree, and offset, express `2H - d` as
`log (4S) - log R`, where `S` and `R` are the normalized degree and
squared-offset ratios. First verify the rational identity, then apply
the logarithm product, quotient, power, and exponential identities. -/
lemma transitionLog_identity {C u : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hk : 0 < transitionDegree C d) (ha : 0 < transitionOffset C u d) :
    2 * transitionLog C u d - d =
      Real.log (4 * transitionScale C d) - Real.log (transitionOffsetRatio C u d) := by
  have hDimensionPositive : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hDegreePositive : (0 : ℝ) < transitionDegree C d := by exact_mod_cast hk
  have hOffsetPositive : (0 : ℝ) < transitionOffset C u d := by exact_mod_cast ha
  have hRatioPositive : 0 < transitionOffsetRatio C u d := by
    dsimp [transitionOffsetRatio]
    positivity
  have hScalePositive : 0 < transitionScale C d := by
    dsimp [transitionScale]
    positivity
  have hRatioIdentity : 4 * transitionScale C d / transitionOffsetRatio C u d =
      (2 * (transitionDegree C d : ℝ) / transitionOffset C u d)^2 / Real.exp (d : ℝ) := by
    dsimp [transitionScale, transitionOffsetRatio]
    field_simp
    ring
  symm
  rw [← Real.log_div (by positivity : 4 * transitionScale C d ≠ 0) hRatioPositive.ne',
    hRatioIdentity,
    Real.log_div (by positivity) (Real.exp_ne_zero _), Real.log_pow, Real.log_exp]
  rfl

/-- The centered crossing logarithm satisfies `2H - d → log (4C)`.
Continuity of logarithm at the positive limits `4C` and `1` gives
the limit of the exact identity, valid eventually by degree and offset positivity. -/
theorem transitionLog_centered_tendsto {C u : ℝ} (hC : 0 < C) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => 2 * transitionLog C u d - d) atTop (𝓝 (Real.log (4 * C))) := by
  have hLogScaleLimit := (Real.continuousAt_log (by positivity : 4 * C ≠ 0)).tendsto.comp
    ((transitionDegree_scale_tendsto hC).const_mul 4)
  have hLogRatioLimit := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
    (transitionOffsetRatio_tendsto hC hu)
  have hCenteredLimit := hLogScaleLimit.sub hLogRatioLimit
  simp only [Real.log_one, sub_zero] at hCenteredLimit
  apply hCenteredLimit.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ), transitionDegree_eventually_pos hC,
    transitionOffset_eventually_pos hC hu] with d hd hk ha
  exact (transitionLog_identity hd hk ha).symm

/-- The crossing logarithm divided by dimension tends to `1/2`.
Multiply the finite centered limit by `1/d → 0`, add one, and divide
by two; the resulting expression equals `H/d` when `d` is nonzero. -/
lemma transitionLog_div_dimension {C u : ℝ} (hC : 0 < C) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => transitionLog C u d / d) atTop (𝓝 (1 / 2)) := by
  have hNormalizedCenteredLimit :=
    (transitionLog_centered_tendsto hC hu).mul nat_inverse_tendsto_zero
  simp only [mul_zero] at hNormalizedCenteredLimit
  have hLimit := (hNormalizedCenteredLimit.add_const 1).div_const 2
  norm_num only [zero_add] at hLimit
  apply hLimit.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
  have hDimensionNonzero : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  field_simp
  ring

/-- The shifted ratio `(H + 2)/d` has the same limit `1/2`.
The added term is `2/d`, which tends to zero. This form matches the
logarithmic factor in the finite crossing-time error bound. -/
lemma transitionLog_shift_div_dimension {C u : ℝ} (hC : 0 < C) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => (transitionLog C u d + 2) / d) atTop (𝓝 (1 / 2)) := by
  have hLimit := (transitionLog_div_dimension hC hu).add (nat_inverse_tendsto_zero.const_mul 2)
  norm_num only [mul_zero, add_zero] at hLimit
  apply hLimit.congr
  intro d
  ring

end Steklov
