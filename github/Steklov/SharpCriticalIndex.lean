module

public import Steklov.ObstructedTransition
public import Steklov.MixedCriticalIndex

/-!
# The sharp asymptotic formula for the actual mixed-family minimum

With `d = n - 1`, prove
`log K_min = d² - 2d log d + (1 - log 4)d + o(d)`, where
`K_min = mixedCriticalIndex d` is the least positive tail threshold
for finite global attainment in the explicit mixed family.

## From obstruction to a lower bound for the true minimum

A function strictly below its limit at every positive finite length
cannot have a finite global maximum: such a maximum would also bound
the limit from above. Apply this to the below-quarter block, using
its known length limit. The supremum over positive lengths is exactly
that limit, and no finite length attains it.

For every fixed `0 < C < 1/4`, its first block index must therefore
lie strictly below `mixedCriticalIndex d` eventually. Otherwise the
minimum's tail specification would give finite attainment at this
obstructed index. This needs no assertion that all earlier indices
are obstructed.

## Match the logarithmic upper and lower bounds

The block-index asymptotic transfers the lower comparison to a bound
with coefficient `1 + log C`. Choose `C = exp(-ε/2)/4` to obtain
the sharp lower coefficient `1 - log 4 - ε`. Combine it with the
upper coefficient from `MixedCriticalIndex` to prove convergence of
the centered normalized logarithm to `1 - log 4`.

Finally divide the expansion by another factor of `d`. Since
`(log d)/d → 0`, it follows that `log K_min / d² → 1`.
All transition estimates are proved inputs; no counting or asymptotic
certificate is assumed in the final theorems. Identification with
the original geometric Steklov spectrum remains a separate obligation.
-/

@[expose] public section

namespace Steklov

open Filter Topology

/-- Strict inequality below the limiting level at every positive finite
length rules out finite global attainment. If a finite maximum existed,
passing its upper bound to the limit would contradict the strict inequality. -/
lemma not_mixedFiniteCriticalLength_of_strict_limit {d k : ℕ} {level : ℝ}
    (hlim : Tendsto (mixedLengthValue d k) atTop (𝓝 level))
    (hbelow : ∀ L : ℝ, 0 < L → mixedLengthValue d k L < level) :
    ¬ MixedFiniteCriticalLength d k := by
  rintro ⟨L, hL, hmax⟩
  have hLimitBelowMaximum : level ≤ mixedLengthValue d k L := le_of_tendsto hlim (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    exact hmax M hM)
  exact (not_lt_of_ge hLimitBelowMaximum) (hbelow L hL)

/-- For fixed `0 < C < 1/4`, eventually the first transition-block value
converges to its block level as length tends to infinity and has no finite
critical length. Locate that index in its degree block, apply the block
limit, and combine it with strict obstruction at every finite length. -/
theorem mixed_transition_below_quarter_no_finite {C : ℝ} (hC : 0 < C) (hCq : C < 1 / 4) :
    ∀ᶠ d : ℕ in atTop,
      Tendsto (mixedLengthValue d (2 * cumulative d (transitionDegree C d - 1))) atTop
        (𝓝 ((transitionDegree C d : ℝ) + d - 1)) ∧
      ¬ MixedFiniteCriticalLength d (2 * cumulative d (transitionDegree C d - 1)) := by
  filter_upwards [mixed_transition_below_quarter hC hCq,
    transitionDegree_eventually_pos hC, eventually_ge_atTop (2 : ℕ)]
      with d hFiniteValuesBelowLimit hDegreeAtLeastOne hDimensionAtLeastTwo
  have hFirstIndexBelowBlockEnd : 2 * cumulative d (transitionDegree C d - 1) <
      2 * cumulative d (transitionDegree C d) := by
    have hCumulativeStrictIncrease := cumulative_strictMono (by omega : 1 ≤ d)
      (show transitionDegree C d - 1 < transitionDegree C d by omega)
    omega
  have hLengthLimit := (mixedEigenvalue_tendsto_block hDimensionAtLeastTwo hDegreeAtLeastOne
    (le_refl _) hFirstIndexBelowBlockEnd).comp log_radius_tendsto
  exact ⟨hLengthLimit,
    not_mixedFiniteCriticalLength_of_strict_limit hLengthLimit hFiniteValuesBelowLimit⟩

/-- Eventually the obstructed block's global bound equals its limiting
level, and every positive finite value is strictly smaller. Bound the
nonempty set of finite values from above by the level, and pass their
supremum bound through the length limit for the reverse inequality. -/
theorem mixed_transition_below_quarter_at_infinity {C : ℝ}
    (hC : 0 < C) (hCq : C < 1 / 4) :
    ∀ᶠ d : ℕ in atTop,
      mixedGlobalBound d (2 * cumulative d (transitionDegree C d - 1)) =
        (transitionDegree C d : ℝ) + d - 1 ∧
      ∀ L : ℝ, 0 < L →
        mixedLengthValue d (2 * cumulative d (transitionDegree C d - 1)) L <
          mixedGlobalBound d (2 * cumulative d (transitionDegree C d - 1)) := by
  filter_upwards [mixed_transition_below_quarter hC hCq,
    mixed_transition_below_quarter_no_finite hC hCq]
      with d hFiniteValuesBelowLevel hLimitAndNonattainment
  let k := 2 * cumulative d (transitionDegree C d - 1)
  let level := (transitionDegree C d : ℝ) + d - 1
  have hValueSetNonempty : (mixedLengthValue d k '' Set.Ioi 0).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ (by norm_num : (0 : ℝ) < 1)⟩
  have hValueSetBoundedAbove : BddAbove (mixedLengthValue d k '' Set.Ioi 0) := by
    refine ⟨level, ?_⟩
    rintro y ⟨L, hL, rfl⟩
    exact (hFiniteValuesBelowLevel L hL).le
  -- Finite values give the upper bound; the limit recovers the reverse bound on the supremum.
  have hGlobalBoundUpper : mixedGlobalBound d k ≤ level := by
    apply csSup_le hValueSetNonempty
    rintro y ⟨L, hL, rfl⟩
    exact (hFiniteValuesBelowLevel L hL).le
  have hGlobalBoundLower : level ≤ mixedGlobalBound d k :=
    le_of_tendsto hLimitAndNonattainment.1 (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      exact le_csSup hValueSetBoundedAbove (Set.mem_image_of_mem _ hL))
  have hGlobalBoundEqualsLevel := le_antisymm hGlobalBoundUpper hGlobalBoundLower
  refine ⟨hGlobalBoundEqualsLevel, ?_⟩
  intro L hL
  rw [hGlobalBoundEqualsLevel]
  exact hFiniteValuesBelowLevel L hL

/-- For every fixed `0 < C < 1/4`, eventually the first transition-block
index is strictly below the actual minimum. Otherwise the minimum's tail
specification would give finite attainment at an index known to have none. -/
theorem mixedCriticalIndex_lower {C : ℝ} (hC : 0 < C) (hCq : C < 1 / 4) :
    ∀ᶠ d : ℕ in atTop,
      2 * cumulative d (transitionDegree C d - 1) < mixedCriticalIndex d := by
  filter_upwards [mixed_transition_below_quarter_no_finite hC hCq,
    eventually_ge_atTop (2 : ℕ)] with d hObstructedBlock hDimensionAtLeastTwo
  by_contra hMinimumNotAboveBlock
  have hFiniteAtBlock :=
    (mixedCriticalIndex_spec hDimensionAtLeastTwo).2 _ (le_of_not_gt hMinimumNotAboveBlock)
  exact hObstructedBlock.2 hFiniteAtBlock

/-- For fixed `0 < C < 1/4` and `ε > 0`, the minimum's normalized
logarithm is eventually above `1 + log C - ε`. Take logarithms of
the lower index comparison and use the transition-block logarithmic limit. -/
lemma mixedCriticalIndex_log_lower {C ε : ℝ} (hC : 0 < C) (hCq : C < 1 / 4) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop,
      1 + Real.log C - ε < (Real.log (mixedCriticalIndex d : ℝ) - (d : ℝ) ^ 2 +
        2 * d * Real.log d) / d := by
  have hBlockLogLower := (transition_block_index_asymptotic hC).eventually
    (eventually_gt_nhds (show 1 + Real.log C - ε < 1 + Real.log C by linarith))
  filter_upwards [hBlockLogLower, mixedCriticalIndex_lower hC hCq,
    eventually_ge_atTop (2 : ℕ)] with d hBlockLogLower hIndexLowerBound hd
  have hDimensionPositive : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hCumulativeLower := cumulative_ge_degree (by omega : 1 ≤ d) (transitionDegree C d - 1)
  have hBlockIndexPositive : (0 : ℝ) < 2 * (cumulative d (transitionDegree C d - 1) : ℝ) := by
    exact_mod_cast (show 0 < 2 * cumulative d (transitionDegree C d - 1) by omega)
  have hRealIndexLowerBound :
      2 * (cumulative d (transitionDegree C d - 1) : ℝ) ≤ mixedCriticalIndex d := by
    exact_mod_cast hIndexLowerBound.le
  have hLogIndexLowerBound := Real.log_le_log hBlockIndexPositive hRealIndexLowerBound
  have hCenteredLogLowerBound :
      Real.log (2 * (cumulative d (transitionDegree C d - 1) : ℝ)) - (d : ℝ) ^ 2 +
        2 * d * Real.log d ≤ Real.log (mixedCriticalIndex d : ℝ) - (d : ℝ) ^ 2 +
          2 * d * Real.log d := by linarith only [hLogIndexLowerBound]
  exact hBlockLogLower.trans_le
    (div_le_div_of_nonneg_right hCenteredLogLowerBound hDimensionPositive.le)

/-- The normalized logarithm is eventually above `1 - log 4 - ε`
for any `ε > 0`. Choose `C = exp(-ε/2)/4 < 1/4` and allocate
the other half of the error to the preceding lower estimate. -/
theorem mixedCriticalIndex_sharp_log_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop,
      1 - Real.log 4 - ε < (Real.log (mixedCriticalIndex d : ℝ) - (d : ℝ) ^ 2 +
        2 * d * Real.log d) / d := by
  let C := Real.exp (-ε / 2) / 4
  have hScalePositive : 0 < C := by
    dsimp [C]
    positivity
  have hExponentialBelowOne : Real.exp (-ε / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hScaleBelowQuarter : C < 1 / 4 := by
    dsimp [C]
    linarith only [hExponentialBelowOne]
  have hLogScaleIdentity : Real.log C = -ε / 2 - Real.log 4 := by
    dsimp [C]
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num : (4 : ℝ) ≠ 0), Real.log_exp]
  filter_upwards [mixedCriticalIndex_log_lower hScalePositive hScaleBelowQuarter
    (show 0 < ε / 2 by positivity)]
    with d hScaleLowerBound
  rw [hLogScaleIdentity] at hScaleLowerBound
  linarith only [hScaleLowerBound]

/-- The sharp asymptotic for the actual minimum of the explicit mixed
family: `(log K_min - d² + 2d log d)/d → 1 - log 4`.
For each positive tolerance, combine the proved eventual sharp lower
and upper bounds. Here `d = n - 1`; the statement has no hypotheses. -/
theorem mixedCriticalIndex_log_asymptotic :
    Tendsto (fun d : ℕ => (Real.log (mixedCriticalIndex d : ℝ) - (d : ℝ) ^ 2 +
      2 * d * Real.log d) / d) atTop (𝓝 (1 - Real.log 4)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  -- The two proved bounds put the normalized logarithm inside every ε-neighborhood.
  filter_upwards [mixedCriticalIndex_sharp_log_lower hε,
    mixedCriticalIndex_sharp_log_upper hε] with d hSharpLower hSharpUpper
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith only [hSharpLower], by linarith only [hSharpUpper]⟩

/-- The leading quadratic growth is `log K_min / d² → 1`.
Divide the centered asymptotic by `d`, use `(log d)/d → 0`, and
identify the expressions on the eventual range of positive dimensions. -/
theorem mixedCriticalIndex_log_quadratic :
    Tendsto (fun d : ℕ => Real.log (mixedCriticalIndex d : ℝ) / (d : ℝ)^2)
      atTop (𝓝 1) := by
  have hReciprocalTendsToZero : Tendsto (fun d : ℕ => (d : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hDimensionTendsToInfinity : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hLogRatioTendsToZero : Tendsto (fun d : ℕ => Real.log d / (d : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hDimensionTendsToInfinity
  -- `log K_min / d² = 1 - 2 log d / d + U_d/d` on positive dimensions.
  have hCombinedLimit :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (hLogRatioTendsToZero.mul_const 2)).add
      (mixedCriticalIndex_log_asymptotic.mul hReciprocalTendsToZero)
  simp only [zero_mul, sub_zero, mul_zero, add_zero] at hCombinedLimit
  apply hCombinedLimit.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hDimensionAtLeastOne
  have hDimensionNonzero : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  field_simp
  ring

end Steklov
