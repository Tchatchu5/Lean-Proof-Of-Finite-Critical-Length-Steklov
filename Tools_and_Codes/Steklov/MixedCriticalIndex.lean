module

public import Steklov.UniformFavourableTransition
public import Steklov.BlockAsymptotic

/-!
# The least index beyond which every mixed value has a finite maximum

For `d = n - 1 ≥ 2`, finite critical length means that some positive
finite meridian length maximizes the mixed value over all positive
lengths. No uniqueness or strict gain over the limit is included in
this definition. Define `mixedCriticalIndex d` as the smallest positive
index beyond which every index has such a maximizing length.

The existing explicit large-index theorem first makes this minimum
well defined. `Nat.find` then supplies its specification and minimality.
The value is extended by one for `d < 2`; the mathematical results
about its minimum property use `d ≥ 2`.

## Upper comparison and logarithmic scale

For fixed `C > 1/4`, the uniform favourable theorem gives finite
maxima at every index beyond the first transition-block index
`I_C(d) = 2 cumulative d (floor(C exp(d)/d) - 1)`.
Minimality therefore gives `mixedCriticalIndex d ≤ I_C(d)` eventually.

The rounded degree scale and the earlier block-index asymptotic give
`(log I_C(d) - d² + 2d log d)/d → 1 + log C` for every fixed `C > 0`.
Monotonicity of the logarithm transfers the upper comparison to the
actual minimum. To approach the sharp coefficient, choose
`C = exp(ε/2)/4 > 1/4` and use another error of size `ε/2`.
This gives the eventual upper coefficient `1 - log 4 + ε`.

The matching lower comparison and convergence are proved in
`SharpCriticalIndex`. The construction here is the actual least
tail threshold of the explicit mixed family, without identifying that
family with the geometric Steklov spectrum.
-/

@[expose] public section

namespace Steklov

open Filter Topology

/-- Finite critical length means attainment of the global maximum at a
positive finite length among all positive lengths. The definition does
not require a unique maximizer or a strict gain over the limit at infinity. -/
def MixedFiniteCriticalLength (d k : ℕ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ M : ℝ, 0 < M → mixedLengthValue d k M ≤ mixedLengthValue d k L

/-- For `d ≥ 2`, there is a positive index beyond which every mixed
value has a finite critical length. Take the maximum of one and the
existing explicit large-index bound, then apply its finite-maximum theorem. -/
lemma mixed_eventual_finite_exists {d : ℕ} (hd : 2 ≤ d) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K ≤ k → MixedFiniteCriticalLength d k := by
  refine ⟨max 1 (criticalIndexBound (d + 1)), le_max_left _ _, ?_⟩
  intro k hk
  have hAboveExplicitBound : criticalIndexBound (d + 1) ≤ k := (le_max_right _ _).trans hk
  obtain ⟨κ, _, _, _, _, L, hL, _, hmax⟩ :=
    mixedLengthValue_has_finite_maximum (by omega : 3 ≤ d + 1) hAboveExplicitBound
  simpa only [Nat.add_sub_cancel] using (show MixedFiniteCriticalLength ((d + 1) - 1) k
    from ⟨L, hL, hmax⟩)

/-- The least positive index beyond which every mixed value has a finite
critical length, corresponding to `K_min` with `n = d + 1` for the
explicit family. Choose the least witness when `d ≥ 2`; return one
outside that dimensional range to make the definition total. -/
noncomputable def mixedCriticalIndex (d : ℕ) : ℕ := by
  classical
  exact if hd : 2 ≤ d then Nat.find (mixed_eventual_finite_exists hd) else 1

/-- The chosen minimum is positive, and every index at or above it has
a finite critical length. Unfold the definition and apply `Nat.find_spec`. -/
lemma mixedCriticalIndex_spec {d : ℕ} (hd : 2 ≤ d) :
    1 ≤ mixedCriticalIndex d ∧
      ∀ k : ℕ, mixedCriticalIndex d ≤ k → MixedFiniteCriticalLength d k := by
  classical
  unfold mixedCriticalIndex
  rw [dite_eq_left hd]
  exact Nat.find_spec (mixed_eventual_finite_exists hd)

/-- Any positive index whose entire tail has finite critical lengths is
at least the chosen minimum. This is the minimality property of `Nat.find`. -/
lemma mixedCriticalIndex_le {d K : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K)
    (hfinite : ∀ k : ℕ, K ≤ k → MixedFiniteCriticalLength d k) :
    mixedCriticalIndex d ≤ K := by
  classical
  unfold mixedCriticalIndex
  rw [dite_eq_left hd]
  exact Nat.find_min' (mixed_eventual_finite_exists hd) ⟨hK, hfinite⟩

/-- For every fixed `C > 1/4`, eventually the actual minimum is at most
the first transition-block index. The favourable theorem covers every
later index, so that first index is an admissible positive tail threshold. -/
theorem mixedCriticalIndex_upper {C : ℝ} (hC : 1 / 4 < C) :
    ∀ᶠ d : ℕ in atTop,
      mixedCriticalIndex d ≤ 2 * cumulative d (transitionDegree C d - 1) := by
  filter_upwards [mixed_transition_above_quarter_all_indices hC,
    eventually_ge_atTop (2 : ℕ)] with d hAllLaterIndicesFinite hDimensionAtLeastTwo
  apply mixedCriticalIndex_le hDimensionAtLeastTwo
  · have hCumulativeLower := cumulative_ge_degree (by omega : 1 ≤ d) (transitionDegree C d - 1)
    omega
  · intro k hk
    obtain ⟨L, hL, _, hmax⟩ := hAllLaterIndicesFinite k hk
    exact ⟨L, hL, hmax⟩

/-- For every fixed `C > 0`, the first transition-block index has normalized
logarithmic limit `1 + log C`. Check the degree and smallness hypotheses
of the block-index conversion using the rounded transition scale. -/
theorem transition_block_index_asymptotic {C : ℝ} (hC : 0 < C) :
    Tendsto (fun d : ℕ =>
      (Real.log (2 * (cumulative d (transitionDegree C d - 1) : ℝ)) - (d : ℝ)^2 +
        2 * d * Real.log d) / d) atTop (𝓝 (1 + Real.log C)) := by
  -- The natural subtraction becomes the intended predecessor only for positive degrees.
  have hPreviousDegreeSuccessor (d : ℕ) (hDegreeAtLeastOne : 1 ≤ transitionDegree C d) :
      ((transitionDegree C d - 1 : ℕ) : ℝ) + 1 = transitionDegree C d := by
    rw [Nat.cast_sub hDegreeAtLeastOne, Nat.cast_one]
    ring
  apply block_index_log_asymptotic (fun d => transitionDegree C d - 1) (Real.log C)
  -- Continuity of log transfers the positive normalized degree scale to `log C`.
  · have hLogScaleLimit := (Real.continuousAt_log hC.ne').tendsto.comp
      (transitionDegree_scale_tendsto hC)
    apply hLogScaleLimit.congr'
    filter_upwards [transitionDegree_eventually_pos hC, eventually_ge_atTop (1 : ℕ)]
      with d hDegreeAtLeastOne hDimensionAtLeastOne
    have hDegreePositive : (0 : ℝ) < transitionDegree C d := by exact_mod_cast hDegreeAtLeastOne
    have hDimensionPositive : (0 : ℝ) < d := by exact_mod_cast hDimensionAtLeastOne
    simp only [Function.comp_apply]
    rw [hPreviousDegreeSuccessor d hDegreeAtLeastOne]
    dsimp [transitionScale]
    rw [Real.log_div (mul_pos hDegreePositive hDimensionPositive).ne' (Real.exp_pos _).ne',
      Real.log_mul hDegreePositive.ne' hDimensionPositive.ne', Real.log_exp]
    ring
  · apply (transitionDegree_polynomial_decay hC 2).congr'
    filter_upwards [transitionDegree_eventually_pos hC] with d hDegreeAtLeastOne
    rw [hPreviousDegreeSuccessor d hDegreeAtLeastOne]

/-- For fixed `C > 1/4` and `ε > 0`, the minimum's normalized logarithm
is eventually below `1 + log C + ε`. Combine the block-index limit
with the upper index comparison, using positivity to take logarithms. -/
theorem mixedCriticalIndex_log_upper {C ε : ℝ} (hC : 1 / 4 < C) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop,
      (Real.log (mixedCriticalIndex d : ℝ) - (d : ℝ)^2 +
        2 * d * Real.log d) / d < 1 + Real.log C + ε := by
  have hBlockLogUpper := (transition_block_index_asymptotic (show 0 < C by linarith)).eventually
    (eventually_lt_nhds (show 1 + Real.log C < 1 + Real.log C + ε by linarith))
  filter_upwards [hBlockLogUpper, mixedCriticalIndex_upper hC, eventually_ge_atTop (2 : ℕ)]
      with d hBlockLogUpper hIndexUpperBound hd
  have hDimensionPositive : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hMinimumPositive : (0 : ℝ) < mixedCriticalIndex d := by
    exact_mod_cast (mixedCriticalIndex_spec hd).1
  -- Positivity justifies taking logs; division by the positive dimension preserves order.
  have hRealIndexUpperBound : (mixedCriticalIndex d : ℝ) ≤
      2 * (cumulative d (transitionDegree C d - 1) : ℝ) := by exact_mod_cast hIndexUpperBound
  have hLogIndexUpperBound := Real.log_le_log hMinimumPositive hRealIndexUpperBound
  have hCenteredLogUpperBound :
      Real.log (mixedCriticalIndex d : ℝ) - (d : ℝ)^2 + 2 * d * Real.log d ≤
        Real.log (2 * (cumulative d (transitionDegree C d - 1) : ℝ)) - (d : ℝ)^2 +
          2 * d * Real.log d := by linarith only [hLogIndexUpperBound]
  exact (div_le_div_of_nonneg_right hCenteredLogUpperBound hDimensionPositive.le).trans_lt
    hBlockLogUpper

/-- The normalized logarithm of the actual minimum is eventually below
`1 - log 4 + ε` for any `ε > 0`. Choose `C = exp(ε/2)/4` and split
the allowed error between the scale and the block-index upper estimate. -/
theorem mixedCriticalIndex_sharp_log_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop,
      (Real.log (mixedCriticalIndex d : ℝ) - (d : ℝ)^2 +
        2 * d * Real.log d) / d < 1 - Real.log 4 + ε := by
  let C := Real.exp (ε / 2) / 4
  have hExponentialAboveOne : 1 < Real.exp (ε / 2) := Real.one_lt_exp_iff.mpr (by linarith)
  have hScaleAboveQuarter : 1 / 4 < C := by
    dsimp [C]
    linarith
  have hLogScaleIdentity : Real.log C = ε / 2 - Real.log 4 := by
    dsimp [C]
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num : (4 : ℝ) ≠ 0), Real.log_exp]
  filter_upwards [mixedCriticalIndex_log_upper hScaleAboveQuarter (show 0 < ε / 2 by linarith)]
    with d hScaleUpperBound
  rw [hLogScaleIdentity] at hScaleUpperBound
  linarith only [hScaleUpperBound]

end Steklov
