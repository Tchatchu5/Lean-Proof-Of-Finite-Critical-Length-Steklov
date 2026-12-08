module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Tactic.Linarith

/-!
# A finite maximizing length

This file proves the final compactness argument in Lemma `continuity` of
`Steklov_critical_lengths_leo_style.tex` for a general real-valued function
on positive arguments. It is later applied to the constructed explicit
ordered family after its continuity and endpoint limits have been proved.

## Hypotheses and conclusion

Suppose `f` is continuous on `(0, ∞)`, tends to zero at the positive side of
zero, and tends to a real value `A` at infinity. If a positive argument `p`
satisfies both `0 < f p` and `A < f p`, then some positive finite argument `q`
attains a global maximum of `f` over all positive arguments.

Both strict comparisons are used: the value at `p` is above the limiting
value at each endpoint. The theorem treats these analytic properties as
hypotheses; their verification depends on the function to which it is applied.

## Proof outline

The two limits put `f x` strictly below `f p` for all sufficiently small
positive `x` and for all sufficiently large `x`. Choose a compact interval
`[a, b]` containing `p`, with `a > 0`, so that every positive argument outside
the interval lies in one of these endpoint ranges.

Continuity gives a maximum at `q` on `[a, b]`. Its value is at least `f p`.
Outside the interval, the strict endpoint bounds put every value below
`f p`, hence below `f q`. Inside, compact maximality gives the comparison
directly. Thus this same `q` is a global positive-argument maximizer.
-/

@[expose] public section

namespace Steklov

open Set Filter Topology

/-- A continuous function on positive arguments, tending to zero at the left
endpoint and to `A` at infinity, attains a global maximum if some value lies
strictly above both limits.

Use the endpoint limits to bound the function below `f p` outside a compact
interval containing `p`. Its compact maximum is then a maximum over the
whole positive half-line. The conclusion returns a positive real maximizer
and its comparison with every positive argument. -/
theorem exists_positive_maximum {f : ℝ → ℝ} {A p : ℝ}
    (hf : ContinuousOn f (Ioi 0))
    (hzero : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hinfty : Tendsto f atTop (𝓝 A))
    (hp : 0 < p) (hfp : 0 < f p) (hAp : A < f p) :
    ∃ q : ℝ, 0 < q ∧ ∀ x : ℝ, 0 < x → f x ≤ f q := by
  -- The witness value strictly dominates all sufficiently near-endpoint values.
  have hNearZeroBelowWitness : ∀ᶠ x in 𝓝[>] (0 : ℝ), f x < f p :=
    hzero.eventually (eventually_lt_nhds hfp)
  obtain ⟨δ, hDeltaInPositiveSet, hNearZeroBound⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mp hNearZeroBelowWitness
  have hDeltaPositive : 0 < δ := hDeltaInPositiveSet
  have hNearInfinityBelowWitness : ∀ᶠ x : ℝ in atTop, f x < f p :=
    hinfty.eventually (eventually_lt_nhds hAp)
  obtain ⟨T, hBeyondThresholdBound⟩ := eventually_atTop.mp hNearInfinityBelowWitness
  -- The endpoints keep p inside and all positive arguments outside in the two tails.
  let a := min p (δ / 2)
  let b := max p T
  have hLeftPositive : 0 < a := lt_min hp (by linarith only [hDeltaPositive])
  have hLeftBeforeWitness : a ≤ p := min_le_left _ _
  have hWitnessBeforeRight : p ≤ b := le_max_left _ _
  have hWitnessInInterval : p ∈ Icc a b := ⟨hLeftBeforeWitness, hWitnessBeforeRight⟩
  have hContinuousOnInterval : ContinuousOn f (Icc a b) :=
    hf.mono (fun x hx => hLeftPositive.trans_le hx.1)
  obtain ⟨q, hMaximizerInInterval, hMaximumOnInterval⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨p, hWitnessInInterval⟩ hContinuousOnInterval
  have hWitnessBelowMaximum : f p ≤ f q := hMaximumOnInterval hWitnessInInterval
  refine ⟨q, hLeftPositive.trans_le hMaximizerInInterval.1, fun x hx => ?_⟩
  -- Below a, the small-argument estimate applies because a ≤ δ/2 < δ.
  by_cases hBeforeInterval : x < a
  · have hBeforeDelta : x < δ := by
      have hLeftBeforeHalfDelta : a ≤ δ / 2 := min_le_right _ _
      linarith only [hBeforeInterval, hLeftBeforeHalfDelta, hDeltaPositive]
    exact (hNearZeroBound ⟨hx, hBeforeDelta⟩).le.trans hWitnessBelowMaximum
  -- Above b, the large-argument estimate applies because T ≤ b.
  · by_cases hAfterInterval : b < x
    · have hPastThreshold : T ≤ x := (le_max_right p T).trans hAfterInterval.le
      exact (hBeyondThresholdBound x hPastThreshold).le.trans hWitnessBelowMaximum
    -- Every remaining argument lies in the compact interval itself.
    · exact hMaximumOnInterval ⟨le_of_not_gt hBeforeInterval, le_of_not_gt hAfterInterval⟩

end Steklov
