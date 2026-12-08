module

public import Steklov.SequenceSigns

/-!
# Uniform finite attainment above the quarter transition

For fixed `C > 1/4`, this file proves that every degree at or above
`floor (C exp d/d)` has favourable crossings, uniformly once the
dimension is sufficiently large. The two-crossing theorem then gives
strict gain above the limiting level and a finite global maximum for
every index in every such block of the explicit mixed family.

## Turn a sequence result into a uniform degree statement

In each dimension, choose a bad degree above the threshold if one
exists; otherwise use the threshold itself. This chosen sequence is
always above the threshold, hence is fast. Choose an intermediate
constant `C₀ = (C + 1/4)/2`, so `1/4 < C₀ < C`.
The normalized threshold tends to `C`, making the chosen sequence's
scale eventually at least `C₀`. The sequence sign theorem therefore
makes its degrees favourable eventually. A bad degree in one of those
dimensions would have been selected, giving a contradiction.

The strict slack `C₀ < C` handles flooring: a rounded threshold need
not have normalized scale at least `C` itself. The same intermediate
constant repairs that rounding step in the LaTeX transition proof.

Finally, apply the time maximum theorem to each block and convert to
length. The block-degree construction then supplies the conclusion for
every index at or beyond the threshold block's first index.
-/

@[expose] public section

namespace Steklov

open Filter Topology

/-- A degree at least three with an admissible offset giving a positive
crossing gap and a nonpositive multiplicity defect. Together with the
dimension condition, these are the hypotheses of the exact two-crossing test. -/
def FavourableCrossings (d κ : ℕ) : Prop :=
  3 ≤ κ ∧ ∃ a : ℕ, 1 ≤ a ∧ a ≤ κ - 2 ∧
    0 < crossingGap d κ a ∧ crossingMultiplicityDefect d κ a ≤ 0

/-- A fast degree sequence whose scale is eventually at least `C > 1/4`
has favourable crossings eventually. Choose `u = 1 - δ` with
`δ = min (1, log (4C))/2` and apply the sequence sign theorem. -/
lemma fast_above_quarter_crossings {K : ℕ → ℕ} {C : ℝ}
    (hC : 1 / 4 < C) (hK : FastDegrees K)
    (hscale : ∀ᶠ d : ℕ in atTop, C ≤ degreeSequenceScale K d) :
    ∀ᶠ d : ℕ in atTop, 3 ≤ d ∧ FavourableCrossings d (K d) := by
  have hScalePositive : 0 < C := by linarith
  have hLogScalePositive : 0 < Real.log (4 * C) := Real.log_pos (by linarith)
  let δ := min 1 (Real.log (4 * C)) / 2
  let u := 1 - δ
  have hDeltaPositive : 0 < δ := div_pos (lt_min (by norm_num) hLogScalePositive) (by norm_num)
  have hDeltaAtMostHalf : δ ≤ 1 / 2 := by
    have hMinimumAtMostOne := min_le_left (1 : ℝ) (Real.log (4 * C))
    dsimp [δ]
    linarith only [hMinimumAtMostOne]
  have hDeltaLogBound : δ ≤ Real.log (4 * C) / 2 := by
    have hMinimumAtMostLog := min_le_right (1 : ℝ) (Real.log (4 * C))
    dsimp [δ]
    linarith only [hMinimumAtMostLog]
  have hu : 0 ≤ u := by
    dsimp [u]
    linarith only [hDeltaAtMostHalf]
  have hu1 : u < 1 := by
    dsimp [u]
    linarith only [hDeltaPositive]
  have hStrictGain : 0 < u + Real.log (4 * C) - 1 := by
    dsimp [u]
    linarith only [hDeltaLogBound, hLogScalePositive]
  filter_upwards [sequence_eventual_favourable_signs hK hu hu1 hScalePositive hStrictGain hscale]
    with d hd
  exact ⟨hd.1, hd.2.1, sequenceOffset K u d, hd.2.2⟩

/-- If `K` eventually bounds the rounded degree at scale `C > 0`,
its normalized scale is eventually at least every fixed `C₀ < C`.
The threshold scale converges to `C`; multiply the degree comparison
by the nonnegative normalization factor `d/exp d`. -/
lemma degreeSequenceScale_lower_of_transition {K : ℕ → ℕ} {C C₀ : ℝ}
    (hC : 0 < C) (hC₀ : C₀ < C)
    (hK : ∀ᶠ d : ℕ in atTop, transitionDegree C d ≤ K d) :
    ∀ᶠ d : ℕ in atTop, C₀ ≤ degreeSequenceScale K d := by
  have hs := (transitionDegree_scale_tendsto hC).eventually (eventually_gt_nhds hC₀)
  filter_upwards [hs, hK] with d hs hk
  have hDegreeBoundReal : (transitionDegree C d : ℝ) ≤ K d := by exact_mod_cast hk
  have hScaledDegreeComparison := mul_le_mul_of_nonneg_right hDegreeBoundReal
    (show 0 ≤ (d : ℝ) / Real.exp d by positivity)
  dsimp [degreeSequenceScale, transitionScale] at *
  simp only [← mul_div_assoc] at hScaledDegreeComparison
  exact hs.le.trans hScaledDegreeComparison

/-- For fixed `C > 1/4`, all degrees above the rounded threshold have
favourable crossings in every sufficiently large dimension.
Choose one bad degree per dimension when possible, use a smaller scale
`C₀` to show that sequence is eventually favourable, and contradict its choice. -/
theorem above_quarter_uniform_crossings {C : ℝ} (hC : 1 / 4 < C) :
    ∀ᶠ d : ℕ in atTop, 3 ≤ d ∧ ∀ κ : ℕ,
      transitionDegree C d ≤ κ → FavourableCrossings d κ := by
  classical
  -- The fallback keeps the selected degree above the threshold even when no bad one exists.
  let K : ℕ → ℕ := fun d =>
    if h : ∃ κ : ℕ, transitionDegree C d ≤ κ ∧ ¬ FavourableCrossings d κ then
      Classical.choose h else transitionDegree C d
  have hK : ∀ d, transitionDegree C d ≤ K d := by
    intro d
    dsimp [K]
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact le_refl _
  have hScalePositive : 0 < C := by linarith
  -- This slack is necessary because flooring can put the scale slightly below `C`.
  let C₀ := (C + 1 / 4) / 2
  have hC₀ : 1 / 4 < C₀ := by
    dsimp [C₀]
    linarith only [hC]
  have hC₀C : C₀ < C := by
    dsimp [C₀]
    linarith only [hC]
  have hSelectedSequenceFavourable := fast_above_quarter_crossings hC₀
    (FastDegrees.of_transition_lower hScalePositive (Eventually.of_forall hK))
    (degreeSequenceScale_lower_of_transition hScalePositive hC₀C (Eventually.of_forall hK))
  filter_upwards [hSelectedSequenceFavourable] with d hd
  refine ⟨hd.1, ?_⟩
  intro κ hk
  by_contra hbad
  have hBadDegreeExists : ∃ κ : ℕ, transitionDegree C d ≤ κ ∧ ¬ FavourableCrossings d κ :=
    ⟨κ, hk, hbad⟩
  have hSelectedDegreeBad : ¬ FavourableCrossings d (K d) := by
    dsimp [K]
    rw [dite_eq_left hBadDegreeExists]
    exact (Classical.choose_spec hBadDegreeExists).2
  exact hSelectedDegreeBad hd.2

/-- Every block at or above the rounded threshold has the stated limit
and, for each of its indices, a finite positive maximizing length whose
value strictly exceeds that limit. Use the uniform crossing pair, apply
the maximum theorem in time, and transfer it through `L = 2(exp t - 1)`. -/
theorem mixed_transition_above_quarter_uniform {C : ℝ} (hC : 1 / 4 < C) :
    ∀ᶠ d : ℕ in atTop, ∀ κ k : ℕ,
      transitionDegree C d ≤ κ →
      2 * cumulative d (κ - 1) ≤ k → k < 2 * cumulative d κ →
      Tendsto (mixedLengthValue d k) atTop (𝓝 ((κ : ℝ) + d - 1)) ∧
      ∃ L : ℝ, 0 < L ∧ (κ : ℝ) + d - 1 < mixedLengthValue d k L ∧
        ∀ M : ℝ, 0 < M → mixedLengthValue d k M ≤ mixedLengthValue d k L := by
  filter_upwards [above_quarter_uniform_crossings hC] with d hd
  intro κ k hk hbottom htop
  obtain ⟨hκ, a, ha, hak, hgap, hF⟩ := hd.2 κ hk
  have hDimensionAtLeastTwo : 2 ≤ d := by omega
  obtain ⟨t, hTimePositive, hStrictGain, hTimeMaximum⟩ :=
    twoCrossings_finite_maximum hDimensionAtLeastTwo hκ ha hak hgap hF hbottom htop
  have hLimitAtInfinity : Tendsto (mixedLengthValue d k) atTop (𝓝 ((κ : ℝ) + d - 1)) :=
    (mixedEigenvalue_tendsto_block hDimensionAtLeastTwo (by omega) hbottom htop).comp
      log_radius_tendsto
  let L := 2 * (Real.exp t - 1)
  -- The change of variables preserves positivity and transfers every competing length to time.
  have hLengthPositive : 0 < L := by
    have hExponentialAboveOne := Real.one_lt_exp_iff.mpr hTimePositive
    dsimp [L]
    linarith
  have hLogLengthIdentity : Real.log (1 + L / 2) = t := by
    dsimp [L]
    rw [show 1 + 2 * (Real.exp t - 1) / 2 = Real.exp t by ring, Real.log_exp]
  refine ⟨hLimitAtInfinity, L, hLengthPositive, ?_, ?_⟩
  · unfold mixedLengthValue
    rwa [hLogLengthIdentity]
  · intro M hM
    unfold mixedLengthValue
    rw [hLogLengthIdentity]
    exact hTimeMaximum _ (Real.log_pos (by linarith))

/-- Every index at or beyond the first index of the threshold block has
a finite positive global maximizing length with strict gain above its
own block level. Locate its block, show that degree is above the threshold,
and apply the uniform block theorem. -/
theorem mixed_transition_above_quarter_all_indices {C : ℝ} (hC : 1 / 4 < C) :
    ∀ᶠ d : ℕ in atTop, ∀ k : ℕ,
      2 * cumulative d (transitionDegree C d - 1) ≤ k →
      ∃ L : ℝ, 0 < L ∧
        (blockDegree d k : ℝ) + d - 1 < mixedLengthValue d k L ∧
        ∀ M : ℝ, 0 < M → mixedLengthValue d k M ≤ mixedLengthValue d k L := by
  have hScalePositive : 0 < C := by linarith
  filter_upwards [mixed_transition_above_quarter_uniform hC,
    transitionDegree_eventually_pos hScalePositive, eventually_ge_atTop (3 : ℕ)]
      with d hd hκ hd3
  intro k hk
  have hd1 : 1 ≤ d := by omega
  have hCumulativeLowerBound := cumulative_ge_degree hd1 (transitionDegree C d - 1)
  have hIndexAtLeastTwo : 2 ≤ k := by omega
  have hBlockBottom := blockDegree_bottom hd1 hIndexAtLeastTwo
  have hBlockTop := blockDegree_top (k := k) hd1
  have hBlockDegreeAboveThreshold := blockDegree_ge hd1 hκ hk
  exact (hd (blockDegree d k) k hBlockDegreeAboveThreshold hBlockBottom hBlockTop).2

end Steklov
