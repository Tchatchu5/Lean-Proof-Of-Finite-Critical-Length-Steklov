module

public import Steklov.TransitionSigns

/-!
# Favourable crossings and finite maxima at a fixed scale above one quarter

For fixed `C > 1/4`, the logarithm `log (4C)` is positive. Choose
`δ = min (1, log (4C))/2` and `u = 1 - δ`. Then `0 ≤ u < 1`,
the defect sign limit is `-δ < 0`, and the crossing sign limit is
`log (4C) - δ > 0`.

The sign theorem supplies an admissible offset at
`κ(d) = floor (C exp d / d)` in every sufficiently large dimension.
The two-crossing criterion gives a strict gain above the block's
limiting level and a positive maximizing time for each index in that block.
Convert time to meridian length by `L = 2(exp t - 1)`; the inverse
relation `log (1 + L/2) = t` transfers global maximality to length.

These results concern the explicit ordered mixed family at this fixed-scale
block. The final corollary extracts strict gain for its first index.
Uniformity over every larger block is proved in `UniformFavourableTransition`,
and the below-quarter obstruction is proved in `ObstructedTransition`.
-/

@[expose] public section

namespace Steklov

open Filter Topology

/-- For fixed `C > 1/4`, admissible favourable crossing pairs exist
eventually at the rounded exponential degree. Choose
`δ = min (1, log (4C))/2` and `u = 1 - δ`, verify the two strict
sign margins, and use the rounded offset supplied by the sign theorem. -/
theorem above_quarter_eventual_crossings {C : ℝ} (hC : 1 / 4 < C) :
    ∀ᶠ d : ℕ in atTop, 3 ≤ d ∧ ∃ a : ℕ,
      3 ≤ transitionDegree C d ∧ 1 ≤ a ∧ a ≤ transitionDegree C d - 2 ∧
      0 < crossingGap d (transitionDegree C d) a ∧
      crossingMultiplicityDefect d (transitionDegree C d) a ≤ 0 := by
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
  -- The same offset parameter makes the defect negative and the crossing gap positive.
  have hu : 0 ≤ u := by
    dsimp [u]
    linarith only [hDeltaAtMostHalf]
  have hu1 : u < 1 := by
    dsimp [u]
    linarith only [hDeltaPositive]
  have hStrictGain : 0 < u + Real.log (4 * C) - 1 := by
    dsimp [u]
    linarith only [hDeltaLogBound, hLogScalePositive]
  have hFavourableSigns := transition_eventual_favourable_signs hScalePositive hu hu1 hStrictGain
  filter_upwards [hFavourableSigns] with d hd
  exact ⟨hd.1, transitionOffset C u d, hd.2⟩

/-- Above one quarter, every index in the selected rounded-degree block
has the stated limit at infinity and attains a global maximum at a finite
positive length, with value strictly above that limit. Apply the
two-crossing maximum theorem in time, then transfer its conclusion
through `L = 2(exp t - 1)` to the explicit mixed family in length. -/
theorem mixed_transition_above_quarter {C : ℝ} (hC : 1 / 4 < C) :
    ∀ᶠ d : ℕ in atTop, ∀ k : ℕ,
      2 * cumulative d (transitionDegree C d - 1) ≤ k →
      k < 2 * cumulative d (transitionDegree C d) →
      Tendsto (mixedLengthValue d k) atTop
        (𝓝 ((transitionDegree C d : ℝ) + d - 1)) ∧
      ∃ L : ℝ, 0 < L ∧
        (transitionDegree C d : ℝ) + d - 1 < mixedLengthValue d k L ∧
        ∀ M : ℝ, 0 < M → mixedLengthValue d k M ≤ mixedLengthValue d k L := by
  filter_upwards [above_quarter_eventual_crossings hC] with d hd
  obtain ⟨hd3, a, hκ, ha, hak, hgap, hF⟩ := hd
  intro k hbottom htop
  have hDimensionAtLeastTwo : 2 ≤ d := by omega
  obtain ⟨t, hTimePositive, hStrictGain, hTimeMaximum⟩ :=
    twoCrossings_finite_maximum hDimensionAtLeastTwo hκ ha hak hgap hF hbottom htop
  have hLimitAtInfinity : Tendsto (mixedLengthValue d k) atTop
      (𝓝 ((transitionDegree C d : ℝ) + d - 1)) :=
    (mixedEigenvalue_tendsto_block hDimensionAtLeastTwo (by omega) hbottom htop).comp
      log_radius_tendsto
  -- Positive time gives positive length, and the logarithmic change of variables is exact.
  let L := 2 * (Real.exp t - 1)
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

/-- The first index of the selected block has a finite positive length
where its value is strictly above the limiting level. Cumulative strict
growth puts that first index inside the block, so the preceding theorem applies. -/
theorem mixed_transition_above_quarter_first {C : ℝ} (hC : 1 / 4 < C) :
    ∀ᶠ d : ℕ in atTop, ∃ L : ℝ, 0 < L ∧
      (transitionDegree C d : ℝ) + d - 1 <
        mixedLengthValue d (2 * cumulative d (transitionDegree C d - 1)) L := by
  have hScalePositive : 0 < C := by linarith
  filter_upwards [mixed_transition_above_quarter hC, eventually_ge_atTop (2 : ℕ),
    transitionDegree_eventually_pos hScalePositive] with d hd hDimensionAtLeastTwo hk
  have htop : 2 * cumulative d (transitionDegree C d - 1) <
      2 * cumulative d (transitionDegree C d) := by
    have hCumulativeGrowth := cumulative_strictMono (by omega : 1 ≤ d)
      (show transitionDegree C d - 1 < transitionDegree C d by omega)
    omega
  obtain ⟨_, L, hLengthPositive, hStrictGain, _⟩ := hd _ (le_refl _) htop
  exact ⟨L, hLengthPositive, hStrictGain⟩

end Steklov
