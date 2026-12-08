module

public import Steklov.SequenceRanges

/-!
# Logarithmic control without an upper bound on degrees

Let `K` be a fast degree sequence, fix `u ≥ 0`, and write `a` for
its rounded offset. Define `H = log (2K/a)` and the degree scale
`S = Kd/exp d`. The offset ratio is `R = d a²/K`.
For positive dimension, degree, and offset, the exact identity remains

`2H - d = log (4S) - log R`.

Unlike a fixed exponential scale, an arbitrary fast sequence need not
have `H/d → 1/2`. Instead, eventual offset bounds give
`0 ≤ H ≤ log 2 + log K`. Combining this with fast-sequence logarithmic
decay proves `d^m(H + 2)/sqrt K → 0` for every natural `m`.
This suffices to control the crossing errors at arbitrarily large degrees.

The sign argument needs a lower bound as well. If a fixed `C > 0`
satisfies `C ≤ S` eventually, logarithm monotonicity gives
`log (4C) - log R ≤ 2H - d`. This extra scale hypothesis is used
only for that final lower bound; convergence of the scale is unnecessary.
-/

@[expose] public section

namespace Steklov

open Filter Topology

/-- The crossing logarithm `H = log (2K(d)/a(d))` for the arbitrary
degree sequence and its rounded offset. -/
noncomputable def sequenceLog (K : ℕ → ℕ) (u : ℝ) (d : ℕ) : ℝ :=
  Real.log (2 * (K d : ℝ) / sequenceOffset K u d)

/-- The degree scale `S(d) = K(d)d/exp d`. Later sign estimates use
an eventual positive lower bound for this scale. -/
noncomputable def degreeSequenceScale (K : ℕ → ℕ) (d : ℕ) : ℝ :=
  (K d : ℝ) * d / Real.exp (d : ℝ)

/-- The exact centered-log identity `2H - d = log (4S) - log R`.
For positive dimension, degree, and offset, verify the rational identity
relating `S/R` to `(2K/a)²/exp d`, then take logarithms. -/
lemma sequenceLog_identity {K : ℕ → ℕ} {u : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hk : 0 < K d) (ha : 0 < sequenceOffset K u d) :
    2 * sequenceLog K u d - d = Real.log (4 * degreeSequenceScale K d) -
      Real.log (sequenceOffsetRatio K u d) := by
  have hDimensionPositive : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hDegreePositive : (0 : ℝ) < K d := by exact_mod_cast hk
  have hOffsetPositive : (0 : ℝ) < sequenceOffset K u d := by exact_mod_cast ha
  have hRatioPositive : 0 < sequenceOffsetRatio K u d := by
    dsimp [sequenceOffsetRatio]
    positivity
  have hScalePositive : 0 < degreeSequenceScale K d := by
    dsimp [degreeSequenceScale]
    positivity
  have hRatioIdentity : 4 * degreeSequenceScale K d / sequenceOffsetRatio K u d =
      (2 * (K d : ℝ) / sequenceOffset K u d)^2 / Real.exp (d : ℝ) := by
    dsimp [degreeSequenceScale, sequenceOffsetRatio]
    field_simp
    ring
  symm
  rw [← Real.log_div (by positivity : 4 * degreeSequenceScale K d ≠ 0) hRatioPositive.ne',
    hRatioIdentity,
    Real.log_div (by positivity) (Real.exp_ne_zero _), Real.log_pow, Real.log_exp]
  rfl

/-- The crossing logarithm eventually lies between zero and
`log 2 + log K(d)`. The range theorem gives `a ≥ 1` and `a ≤ 2K`;
these bound the positive logarithm argument between one and `2K`. -/
lemma sequenceLog_bounds {K : ℕ → ℕ} {u : ℝ} (hK : FastDegrees K) (hu : 0 ≤ u) :
    ∀ᶠ d : ℕ in atTop, 0 ≤ sequenceLog K u d ∧
      sequenceLog K u d ≤ Real.log 2 + Real.log (K d : ℝ) := by
  filter_upwards [sequence_ranges hK hu] with d hRangeConditions
  obtain ⟨hDimensionBound, hDegreeBound, hOffsetBound, hCombinedRange, _⟩ := hRangeConditions
  have hDegreePositive : (0 : ℝ) < K d := by exact_mod_cast (show 0 < K d by omega)
  have hOffsetPositive : (0 : ℝ) < sequenceOffset K u d := by
    exact_mod_cast (show 0 < sequenceOffset K u d by omega)
  have hOffsetAtLeastOne : (1 : ℝ) ≤ sequenceOffset K u d := by
    exact_mod_cast (show 1 ≤ sequenceOffset K u d by omega)
  have hOffsetUpperBound : (sequenceOffset K u d : ℝ) ≤ 2 * K d := by
    exact_mod_cast (show sequenceOffset K u d ≤ 2 * K d by omega)
  constructor
  · apply Real.log_nonneg
    exact (le_div_iff₀ hOffsetPositive).2 (by simpa using hOffsetUpperBound)
  · have hRatioUpperBound : 2 * (K d : ℝ) / sequenceOffset K u d ≤ 2 * K d := by
      apply (div_le_iff₀ hOffsetPositive).2
      nlinarith only [mul_nonneg (show 0 ≤ 2 * (K d : ℝ) by positivity)
        (sub_nonneg.mpr hOffsetAtLeastOne)]
    have hLogComparison := Real.log_le_log
      (by positivity : 0 < 2 * (K d : ℝ) / sequenceOffset K u d) hRatioUpperBound
    rw [Real.log_mul (by norm_num) hDegreePositive.ne'] at hLogComparison
    exact hLogComparison

/-- For every natural `m`, the weighted logarithmic ratio
`d^m(H + 2)/sqrt K(d)` tends to zero.
Squeeze it between zero and the bound from `H ≤ log 2 + log K`;
fast-sequence weighted-log and square-root decay control that upper bound. -/
theorem sequenceLog_weighted_decay {K : ℕ → ℕ} {u : ℝ} (hK : FastDegrees K)
    (hu : 0 ≤ u) (m : ℕ) :
    Tendsto (fun d : ℕ => (d : ℝ)^m * (sequenceLog K u d + 2) / Real.sqrt (K d : ℝ))
      atTop (𝓝 0) := by
  have hCombinedLimit :=
    (hK.weighted_log_decay m).add ((hK.sqrt_decay m).const_mul (Real.log 2 + 2))
  simp only [mul_zero, add_zero] at hCombinedLimit
  have hUpperBoundLimit : Tendsto (fun d : ℕ =>
      (d : ℝ)^m * (Real.log 2 + Real.log (K d : ℝ) + 2) / Real.sqrt (K d : ℝ))
      atTop (𝓝 0) := by
    apply hCombinedLimit.congr
    intro d
    ring
  apply squeeze_zero' ?_ ?_ hUpperBoundLimit
  · filter_upwards [sequenceLog_bounds hK hu] with d hd
    have hLogNonnegative := hd.1
    positivity
  · filter_upwards [sequenceLog_bounds hK hu] with d hd
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left (by linarith only [hd.2]) (by positivity)

/-- An eventual scale lower bound `C ≤ S`, with `C > 0`, gives
`log (4C) - log R ≤ 2H - d` eventually. Use the exact centered-log
identity and monotonicity of logarithm at positive arguments.
This is the lower estimate later used to prove the crossing-gap sign. -/
lemma sequenceLog_centered_lower {K : ℕ → ℕ} {u C : ℝ}
    (hK : FastDegrees K) (hu : 0 ≤ u) (hC : 0 < C)
    (hscale : ∀ᶠ d : ℕ in atTop, C ≤ degreeSequenceScale K d) :
    ∀ᶠ d : ℕ in atTop, Real.log (4 * C) - Real.log (sequenceOffsetRatio K u d) ≤
      2 * sequenceLog K u d - d := by
  filter_upwards [hscale, hK.pos, sequenceOffset_eventually_pos hK hu,
    eventually_ge_atTop (1 : ℕ)] with d hScaleLowerBound hk ha hd
  rw [sequenceLog_identity hd hk ha]
  have hLogComparison := Real.log_le_log (by positivity : 0 < 4 * C)
    (mul_le_mul_of_nonneg_left hScaleLowerBound (by norm_num : (0 : ℝ) ≤ 4))
  linarith only [hLogComparison]

end Steklov
