module

public import Steklov.EarlyObstruction
public import Steklov.IntermediateCoarse
public import Steklov.NearTransitionObstruction
public import Steklov.LateObstruction

/-!
# Assemble the obstruction at every positive time below quarter scale

Fix `0 < C < 1/4`, write `κ_d = floor(C exp(d)/d)`, and let
`K_d = κ_d + (d - 1)/2`. The preceding files prove obstruction in
early, coarse intermediate, near-transition, and late time ranges.
Here a single eventual dimension threshold makes those ranges cover
every `t > 0`.

The late theorem gives a fixed margin `η > 0`, with obstruction when
`κ_d t ≥ d/4 - η`. The near-transition theorem uses centered time
`K_d t`, so first control the change of parameter. Whenever
`κ_d t ≤ d/4`, the added shift is at most `d²/(8κ_d)`, hence
eventually at most `η/2`. Apply the near-transition result with
margin `η/2` to cover the remaining times below the late endpoint.

The case split first handles `κ_d t ≤ (log d)/2 - 1`, then
`κ_d t ≤ d/8192`, then the late range. Every remaining time lies
in the near-transition range after the centered shift comparison.
This proves that the first block value is strictly below its limiting
level at every positive time. Finally substitute `t = log(1 + L/2)`
to obtain the statement for every positive finite meridian length.

These are the below-quarter conclusions for the explicit mixed family.
The limit and failure of finite attainment are established in
`SharpCriticalIndex` using the already proved block limits.
-/

@[expose] public section

namespace Steklov

open Filter Topology

/-- The change from original to centered time is eventually at most `η/2`
throughout `0 < κ_d t ≤ d/4`. Bound `t` by `d/(4κ_d)`, then use
`d²/κ_d → 0` to control the added dimension shift uniformly in time. -/
lemma centered_time_eventual_shift {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, ∀ t : ℝ, 0 < t →
      (transitionDegree C d : ℝ) * t ≤ (d : ℝ) / 4 →
      centeredTransitionDegree C d * t ≤ (transitionDegree C d : ℝ) * t + η / 2 := by
  have hDegreeRatioEventuallySmall := (transitionDegree_polynomial_decay hC 2).eventually
    (eventually_lt_nhds (show (0 : ℝ) < 4 * η by positivity))
  filter_upwards [hDegreeRatioEventuallySmall, transitionDegree_eventually_pos hC,
    eventually_ge_atTop (2 : ℕ)]
      with d hDegreeRatioSmall hDegreePositiveNat hd
  intro t ht hOriginalTimeUpper
  have hDegreePositive : (0 : ℝ) < transitionDegree C d := by exact_mod_cast hDegreePositiveNat
  have hDimensionPositive : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hDimensionReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hTimeUpper : t ≤ (d : ℝ) / (4 * transitionDegree C d) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * transitionDegree C d)).mpr
    nlinarith only [hOriginalTimeUpper]
  have hCenteredShiftUpper := mul_le_mul (show ((d : ℝ) - 1) / 2 ≤ (d : ℝ) / 2 by linarith)
    hTimeUpper ht.le (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2)
  have hShiftScaleIdentity : ((d : ℝ) / 2) * ((d : ℝ) / (4 * transitionDegree C d)) =
      ((d : ℝ) ^ 2 / transitionDegree C d) / 8 := by ring
  rw [hShiftScaleIdentity] at hCenteredShiftUpper
  have hCenteredShiftSmall : ((d : ℝ) - 1) / 2 * t ≤ η / 2 := by
    linarith only [hCenteredShiftUpper, hDegreeRatioSmall]
  dsimp [centeredTransitionDegree]
  nlinarith only [hCenteredShiftSmall]

/-- For each fixed `0 < C < 1/4`, eventually the first index of the
degree-`floor(C exp(d)/d)` block is strictly below its limiting level
at every `t > 0`. Combine the four time regimes, using the centered
shift bound and half the late margin to cover the remaining interval. -/
theorem mixed_transition_below_quarter_time {C : ℝ} (hC : 0 < C) (hCq : C < 1 / 4) :
    ∀ᶠ d : ℕ in atTop, ∀ t : ℝ, 0 < t →
      mixedEigenvalue d (2 * cumulative d (transitionDegree C d - 1)) t <
        (transitionDegree C d : ℝ) + d - 1 := by
  obtain ⟨η, hMarginPositive, hLateEventually⟩ := mixed_transition_late_obstruction hC hCq
  -- Reserve half the late margin to absorb the change to centered time.
  filter_upwards [mixed_transition_early_obstruction hC,
    mixed_transition_middle_initial_obstruction hC,
    mixed_transition_centered_obstruction hC (show 0 < η / 2 by positivity),
    hLateEventually, centered_time_eventual_shift hC hMarginPositive,
    root_expansion_eventual_range 1, eventually_ge_atTop (2 : ℕ)]
      with d hEarlyObstruction hCoarseObstruction hNearObstruction hLateObstruction
      hShiftBound hRootRange hd
  intro t ht
  -- The first three branches use their original-time criteria directly.
  by_cases hInEarlyRange : (transitionDegree C d : ℝ) * t ≤ Real.log d / 2 - 1
  · exact hEarlyObstruction t ht hInEarlyRange
  have hAboveEarlyEndpoint : Real.log d / 2 - 1 ≤ (transitionDegree C d : ℝ) * t :=
    (lt_of_not_ge hInEarlyRange).le
  by_cases hInCoarseRange : (transitionDegree C d : ℝ) * t ≤ (d : ℝ) / 8192
  · exact hCoarseObstruction t ht hAboveEarlyEndpoint hInCoarseRange
  by_cases hInLateRange : lateTransitionStart η d ≤ (transitionDegree C d : ℝ) * t
  · exact hLateObstruction t ht hInLateRange
  -- Remaining times meet both near-transition endpoints after shifting the parameter.
  have hBelowLateEndpoint : (transitionDegree C d : ℝ) * t < (d : ℝ) / 4 - η :=
    lt_of_not_ge hInLateRange
  have hDimensionShiftNonnegative : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have hDimensionReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith only [hDimensionReal]
  have hCenteredTimeAboveOriginal :
      (transitionDegree C d : ℝ) * t ≤ centeredTransitionDegree C d * t := by
    have hCenteredShiftNonnegative :=
      mul_nonneg (div_nonneg hDimensionShiftNonnegative (by norm_num : (0 : ℝ) ≤ 2)) ht.le
    dsimp [centeredTransitionDegree]
    nlinarith only [hCenteredShiftNonnegative]
  have hCenteredTimeLower : (d : ℝ) / 8192 ≤ centeredTransitionDegree C d * t :=
    (lt_of_not_ge hInCoarseRange).le.trans hCenteredTimeAboveOriginal
  have hOriginalTimeUpper : (transitionDegree C d : ℝ) * t ≤ (d : ℝ) / 4 := by
    linarith only [hBelowLateEndpoint, hMarginPositive]
  have hCenteredShiftUpper := hShiftBound t ht hOriginalTimeUpper
  have hCenteredTimeUpper : centeredTransitionDegree C d * t ≤ (d : ℝ) / 4 - η / 2 := by
    linarith only [hCenteredShiftUpper, hBelowLateEndpoint]
  exact hNearObstruction t ht (hRootRange _ hAboveEarlyEndpoint).1
    hCenteredTimeLower hCenteredTimeUpper

/-- For each fixed `0 < C < 1/4`, eventually every positive finite
length gives a first-block value strictly below the limiting level.
Apply the time theorem at `log(1 + L/2)`, which is positive when `L > 0`. -/
theorem mixed_transition_below_quarter {C : ℝ} (hC : 0 < C) (hCq : C < 1 / 4) :
    ∀ᶠ d : ℕ in atTop, ∀ L : ℝ, 0 < L →
      mixedLengthValue d (2 * cumulative d (transitionDegree C d - 1)) L <
        (transitionDegree C d : ℝ) + d - 1 := by
  filter_upwards [mixed_transition_below_quarter_time hC hCq] with d hTimeObstruction
  intro L hL
  exact hTimeObstruction _ (Real.log_pos (by linarith : (1 : ℝ) < 1 + L / 2))

end Steklov
