module

public import Steklov.SpectrumContinuity

/-!
# Nonnegativity and the zero-length limit of the ordered mixed spectrum

This file proves that each constructed ordered value tends to zero as the
positive logarithmic time tends to zero. This is the small-length limit in
the source's Lemma `continuity` of `Steklov_critical_lengths_leo_style.tex`,
expressed first in time rather than meridian length.

The boundary dimension is `d = n - 1 ≥ 2`, and the zero-based index `k`
includes the constant Neumann mode. All branch values are nonnegative at
positive times, so every ordered value has lower bound zero.

## A fixed finite upper bound

Select one Neumann copy at each degree `0, ..., k`. These `k + 1` labels
bound the `k`th statistic by any common upper bound on their values.
At positive times, their sum is such a bound because each summand is
nonnegative. Thus the ordered value is squeezed between zero and

`sum (j = 0, ..., k), neumann (d - 1) j t`.

Every fixed Neumann branch tends to zero: its quotient is continuous at
time zero, its denominator there is `2j + d - 1 > 0`, and its numerator
vanishes there. The finite sum consequently tends to zero, proving the
ordered-value limit by squeezing.

This uses only a fixed finite collection of Neumann branches for the upper
bound. It does not require the Dirichlet branches to have finite limits at
zero or the same sample to represent the ordered value at all small times.
-/

@[expose] public section

namespace Steklov

open Finset Set Filter Topology

/-! ## Nonnegativity of branches and ordered values -/

/-- The Neumann expression is nonnegative on `α > 0`, `x ≥ 0`, `t > 0`.
Degree zero is identically zero; at positive degree the branch is positive. -/
lemma neumann_nonneg {α x t : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (ht : 0 < t) :
    0 ≤ neumann α x t := by
  rcases eq_or_lt_of_le hx with hDegreeZero | hDegreePositive
  · rw [← hDegreeZero, neumann_zero]
  · exact (neumann_pos hα hDegreePositive ht).le

/-- Every labelled mixed value is nonnegative when `d ≥ 2` and `t > 0`.
The Dirichlet branch lies above its positive limiting level, and the Neumann
branch is nonnegative by the preceding lemma. -/
lemma mixedValue_nonneg {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) (i : MixedLabel d) :
    0 ≤ mixedValue d t i := by
  have hdReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hDimensionPositive : 0 < (d : ℝ) - 1 := by linarith only [hdReal]
  unfold mixedValue
  split
  · have hDirichletAboveLimit := dirichlet_gt_limit hDimensionPositive (Nat.cast_nonneg i.1) ht
    have hDegreeNonnegative : 0 ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    linarith only [hDirichletAboveLimit, hDegreeNonnegative, hDimensionPositive]
  · exact neumann_nonneg hDimensionPositive (Nat.cast_nonneg i.1) ht

/-- Every ordered value is nonnegative on positive times for `d ≥ 2`.
Its defining cutoff gives a valid finite rank, and every label in that
sample is nonnegative, so the finite-statistic lower-bound theorem applies. -/
theorem mixedEigenvalue_nonneg {d : ℕ} (hd : 2 ≤ d) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    0 ≤ mixedEigenvalue d k t := by
  have hRankBeforeCutoff := index_lt_degreeCutoff (k := k) hd ht
  have hRankValid := hRankBeforeCutoff.trans_le (mixedSample_card_ge (show 1 ≤ d by omega))
  exact le_finiteEigenvalue hRankValid _ (fun i hi => mixedValue_nonneg hd ht i)

/-! ## A finite Neumann collection bounds the ranked value -/

/-- A common upper bound `c` for the Neumann values through degree `k` is
an upper bound for the `k`th statistic of any sample with `N > k`.

Choose one multiplicity copy of the Neumann branch at each such degree.
They are `k + 1` distinct labels below the bound, so the weak counting
equivalence applies. This counting lemma allows arbitrary real time and bound;
only the stated endpoint-wise comparisons are used. -/
lemma sampleEigenvalue_le_of_neumann {d N k : ℕ} (hd : 1 ≤ d) (hkN : k < N)
    (t c : ℝ) (hbound : ∀ j : ℕ, j ≤ k → neumann ((d : ℝ) - 1) j t ≤ c) :
    sampleEigenvalue d N k t ≤ c := by
  classical
  have hRankValid := hkN.trans_le (mixedSample_card_ge hd)
  let firstNeumannLabels : Fin (k + 1) → MixedLabel d := fun j =>
    ⟨j, ⟨⟨0, multiplicity_pos hd j⟩, false⟩⟩
  have hLabelMapInjective : Function.Injective firstNeumannLabels := by
    intro i j hLabelsEqual
    exact Fin.ext (congrArg Sigma.fst hLabelsEqual)
  let selectedLabels := Finset.univ.image firstNeumannLabels
  have hSelectedCardinality : selectedLabels.card = k + 1 := by
    simp [selectedLabels, card_image_of_injective _ hLabelMapInjective]
  have hSelectedBelowBound : selectedLabels ⊆
      (mixedSample d N).filter (fun i => mixedValue d t i ≤ c) := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    have hjInDegreeRange : (j : ℕ) < N := by omega
    have hLabelInSample : firstNeumannLabels j ∈ mixedSample d N := mem_sigma.mpr
      ⟨Finset.mem_range.mpr hjInDegreeRange, Finset.mem_univ _⟩
    refine mem_filter.mpr ⟨hLabelInSample, ?_⟩
    exact hbound j (by omega)
  apply (finiteEigenvalue_le_iff hRankValid (mixedValue d t) c).mpr
  have hLabelCountLower := Finset.card_le_card hSelectedBelowBound
  omega

/-! ## The Neumann limits squeeze the ordered family to zero -/

/-- A fixed nonnegative-degree Neumann branch tends to zero as positive time
decreases to zero. Its denominator is nonzero at zero, so the quotient is
continuous there, and direct substitution gives value zero. Restrict this
continuity limit to the right-hand neighborhood. -/
lemma neumann_tendsto_zero {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    Tendsto (neumann α x) (𝓝[>] 0) (𝓝 0) := by
  have hDenominatorAtZeroNonzero : x * Real.exp ((2 * x + α) * 0) + x + α ≠ 0 := by
    positivity
  have hContinuousAtZero : ContinuousAt (neumann α x) 0 := by
    unfold neumann
    fun_prop (disch := assumption)
  have hValueAtZero : neumann α x 0 = 0 := by simp [neumann]
  simpa only [hValueAtZero] using hContinuousAtZero.tendsto.mono_left nhdsWithin_le_nhds

/-- For each index, the ordered explicit mixed value tends to zero as time
approaches zero through positive values.

The value is nonnegative and at most the sum of the Neumann values through
degree `k`. That is a fixed finite sum of functions tending to zero. Apply
the squeeze theorem with inequalities valid on the right-hand neighborhood. -/
theorem mixedEigenvalue_tendsto_zero {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    Tendsto (mixedEigenvalue d k) (𝓝[>] 0) (𝓝 0) := by
  have hdReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hDimensionPositive : 0 < (d : ℝ) - 1 := by linarith only [hdReal]
  have hFiniteSumsTendsto (m : ℕ) : Tendsto
      (fun t => ∑ j ∈ range m, neumann ((d : ℝ) - 1) j t) (𝓝[>] 0) (𝓝 0) := by
    induction m with
    | zero =>
      simp only [sum_range_zero]
      exact tendsto_const_nhds
    | succ m hInduction =>
      simp only [sum_range_succ]
      simpa only [add_zero] using
        hInduction.add (neumann_tendsto_zero hDimensionPositive (Nat.cast_nonneg m))
  have hUpperSumTendsto := hFiniteSumsTendsto (k + 1)
  have hPositiveTimes : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpperSumTendsto
  · filter_upwards [hPositiveTimes] with t ht
    exact mixedEigenvalue_nonneg hd k ht
  · filter_upwards [hPositiveTimes] with t ht
    -- The defining cutoff includes all the selected Neumann degrees through k.
    have hRankBeforeCutoff := index_lt_degreeCutoff (k := k) hd ht
    apply sampleEigenvalue_le_of_neumann (by omega : 1 ≤ d) hRankBeforeCutoff
    intro j hj
    exact single_le_sum (fun l hl => neumann_nonneg hDimensionPositive (Nat.cast_nonneg l) ht)
      (Finset.mem_range.mpr (by omega))

end Steklov
