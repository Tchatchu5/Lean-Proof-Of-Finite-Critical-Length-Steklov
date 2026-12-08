module

public import Steklov.SpectrumContinuity

/-!
# The limit at infinity and its block multiplicities

This file proves the positive-degree block formula in Lemma `limit` of
`Steklov_critical_lengths_leo_style.tex` for the constructed explicit family.
Here `d = n - 1 ≥ 2` is the boundary dimension and all indices are zero-based,
including the constant Neumann mode at index zero.

## Labelled limits

Every Dirichlet label of degree `j` tends to `j + d - 1`. The Neumann label
of degree zero stays zero; positive-degree Neumann labels have the same
limits as their Dirichlet counterparts. Thus the labelled limits are zero
once, `d - 1` once, then `j + d - 1` with multiplicity `2 * multiplicity d j`
at each positive degree `j`.

At the level `κ + d - 1` with `κ ≥ 1`, the labels at or below the level
are exactly those of degrees through `κ`. The strictly smaller limits are
exactly those of degrees below `κ`. Their counts are respectively
`2 * cumulative d κ` and `2 * cumulative d (κ - 1)`.

## Locate the finite limiting statistic

If the index `k` lies in the degree-κ block, these two counts force the
statistic of a sufficiently large sample of limits to equal `κ + d - 1`:
the weak count gives the upper bound, and the strict count rules out a
smaller statistic. Labels retain every multiplicity, including tied limits.

## Pass to the ordered family

Use the fixed sample chosen at time one, which computes the ordered value
for all times at least one by `SpectrumContinuity.lean`. Every labelled value
in it converges, and finite order statistics commute with limits.
Identify the statistic of those limits by the block count, then transfer
the limit through the eventual equality with the full ordered family.
-/

@[expose] public section

namespace Steklov

open Finset Set Filter Topology

/-! ## Limits of individual labels and their degree comparisons -/

/-- The limiting value attached to a mixed label when `d ≥ 2`.
Dirichlet labels tend to their degree plus `d - 1`. The same holds for
positive-degree Neumann labels, while the Neumann zero mode remains zero. -/
noncomputable def mixedLimitValue (d : ℕ) (i : MixedLabel d) : ℝ :=
  if i.2.2 then (i.1 : ℝ) + d - 1 else if i.1 = 0 then 0 else (i.1 : ℝ) + d - 1

/-- Each labelled mixed value tends to its assigned limit as time tends to
infinity. Apply the branch limit formulas, treating the constant Neumann
mode separately because its limit is zero. -/
lemma mixedValue_tendsto {d : ℕ} (hd : 2 ≤ d) (i : MixedLabel d) :
    Tendsto (fun t => mixedValue d t i) atTop (𝓝 (mixedLimitValue d i)) := by
  have hdReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hDimensionPositive : 0 < (d : ℝ) - 1 := by linarith only [hdReal]
  unfold mixedValue mixedLimitValue
  split
  · simpa only [add_sub_assoc] using dirichlet_tendsto hDimensionPositive (Nat.cast_nonneg i.1)
  · by_cases hZeroDegree : i.1 = 0
    · simp only [hZeroDegree, ite_true, Nat.cast_zero, neumann_zero]
      exact tendsto_const_nhds
    · rw [ite_eq_right hZeroDegree]
      simpa only [add_sub_assoc] using neumann_tendsto hDimensionPositive
        (show 0 < (i.1 : ℝ) by exact_mod_cast (Nat.pos_of_ne_zero hZeroDegree))

/-- At a positive-degree block level, a labelled limit is at or below the
level exactly when its degree is at most `κ`.
Cancel the common shift for the ordinary branches. The zero mode also
satisfies both sides because the block degree and level are positive. -/
lemma mixedLimitValue_le_iff {d κ : ℕ} (hd : 2 ≤ d) (hκ : 1 ≤ κ) (i : MixedLabel d) :
    mixedLimitValue d i ≤ (κ : ℝ) + d - 1 ↔ i.1 ≤ κ := by
  have hdReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hκReal : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hLevelPositive : 0 < (κ : ℝ) + d - 1 := by linarith only [hdReal, hκReal]
  unfold mixedLimitValue
  split
  · constructor
    · intro hValueBound
      exact_mod_cast (show (i.1 : ℝ) ≤ κ by linarith only [hValueBound])
    · intro hDegreeBound
      have hDegreeBoundReal : (i.1 : ℝ) ≤ κ := by exact_mod_cast hDegreeBound
      linarith only [hDegreeBoundReal]
  · split
    · rename_i hZeroDegree
      simp only [hZeroDegree]
      constructor
      · intro _
        exact Nat.zero_le _
      · intro _
        exact hLevelPositive.le
    · constructor
      · intro hValueBound
        exact_mod_cast (show (i.1 : ℝ) ≤ κ by linarith only [hValueBound])
      · intro hDegreeBound
        have hDegreeBoundReal : (i.1 : ℝ) ≤ κ := by exact_mod_cast hDegreeBound
        linarith only [hDegreeBoundReal]

/-- A labelled limit is strictly below a positive-degree block level exactly
when its degree is strictly below `κ`. This strict comparison determines
the first index of the block, including the zero mode in the count. -/
lemma mixedLimitValue_lt_iff {d κ : ℕ} (hd : 2 ≤ d) (hκ : 1 ≤ κ) (i : MixedLabel d) :
    mixedLimitValue d i < (κ : ℝ) + d - 1 ↔ i.1 < κ := by
  have hdReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hκReal : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hLevelPositive : 0 < (κ : ℝ) + d - 1 := by linarith only [hdReal, hκReal]
  unfold mixedLimitValue
  split
  · constructor
    · intro hValueBound
      exact_mod_cast (show (i.1 : ℝ) < κ by linarith only [hValueBound])
    · intro hDegreeBound
      have hDegreeBoundReal : (i.1 : ℝ) < κ := by exact_mod_cast hDegreeBound
      linarith only [hDegreeBoundReal]
  · split
    · rename_i hZeroDegree
      simp only [hZeroDegree]
      constructor
      · intro _
        omega
      · intro _
        exact hLevelPositive
    · constructor
      · intro hValueBound
        exact_mod_cast (show (i.1 : ℝ) < κ by linarith only [hValueBound])
      · intro hDegreeBound
        have hDegreeBoundReal : (i.1 : ℝ) < κ := by exact_mod_cast hDegreeBound
        linarith only [hDegreeBoundReal]

/-! ## Count labels at and below a block level -/

/-- Including all degrees through `κ` gives `2 * cumulative d κ` labels.
Each degree contributes its multiplicity in both branches, so this is the
finite-sample cardinality formula summed through that degree. -/
lemma mixedSample_card_succ (d κ : ℕ) : (mixedSample d (κ + 1)).card = 2 * cumulative d κ := by
  rw [mixedSample_card, cumulative, mul_sum]

/-- In a sample containing degree `κ`, the limits at or below its block level
are exactly all labels through that degree. Use the weak degree comparison
and the fact that the sample already includes every such degree. -/
lemma mixedLimit_filter_le {d κ N : ℕ} (hd : 2 ≤ d) (hκ : 1 ≤ κ) (hN : κ < N) :
    (mixedSample d N).filter (fun i => mixedLimitValue d i ≤ (κ : ℝ) + d - 1) =
      mixedSample d (κ + 1) := by
  classical
  ext i
  simp only [mem_filter, mixedSample, mem_sigma, Finset.mem_range, Finset.mem_univ, and_true,
    mixedLimitValue_le_iff hd hκ]
  omega

/-- In a sample containing all degrees below `κ`, the limits strictly below
the block level are exactly those labels. The condition `κ ≤ N` is sufficient
here because labels of degree `κ` are excluded by the strict comparison. -/
lemma mixedLimit_filter_lt {d κ N : ℕ} (hd : 2 ≤ d) (hκ : 1 ≤ κ) (hN : κ ≤ N) :
    (mixedSample d N).filter (fun i => mixedLimitValue d i < (κ : ℝ) + d - 1) =
      mixedSample d κ := by
  classical
  ext i
  simp only [mem_filter, mixedSample, mem_sigma, Finset.mem_range, Finset.mem_univ, and_true,
    mixedLimitValue_lt_iff hd hκ]
  omega

/-- A valid block index has statistic `κ + d - 1` in the finite family of
labelled limits, provided the sample includes all degrees through `κ`.

There are enough labels at or below the level to give the weak upper bound.
There are too few strictly below it to allow a smaller statistic. The two
block boundaries are exactly the corresponding cardinality comparisons. -/
lemma finite_limit_statistic_eq {d κ N k : ℕ} (hd : 2 ≤ d) (hκ : 1 ≤ κ) (hN : κ < N)
    (hbottom : 2 * cumulative d (κ - 1) ≤ k) (htop : k < 2 * cumulative d κ) :
    finiteEigenvalue (mixedSample d N) k (mixedLimitValue d) = (κ : ℝ) + d - 1 := by
  classical
  have hBlockSampleIncluded : mixedSample d (κ + 1) ⊆ mixedSample d N :=
    mixedSample_mono d (by omega)
  have hRankInBlockSample : k < (mixedSample d (κ + 1)).card := by
    rw [mixedSample_card_succ]
    exact htop
  have hRankValid := hRankInBlockSample.trans_le (card_le_card hBlockSampleIncluded)
  apply le_antisymm
  · apply (finiteEigenvalue_le_iff hRankValid _ _).mpr
    rw [mixedLimit_filter_le hd hκ hN, mixedSample_card_succ]
    omega
  · by_contra hNotAtLeastLevel
    have hStrictCount := (finiteEigenvalue_lt_iff hRankValid _ _).mp
      (lt_of_not_ge hNotAtLeastLevel)
    rw [mixedLimit_filter_lt hd hκ hN.le] at hStrictCount
    have hLowerSampleCardinality : (mixedSample d κ).card = 2 * cumulative d (κ - 1) := by
      simpa only [Nat.sub_add_cancel hκ] using mixedSample_card_succ d (κ - 1)
    rw [hLowerSampleCardinality] at hStrictCount
    omega

/-! ## The ordered value tends to its block level -/

/-- The source's block limit formula for the explicit ordered family:
an index in the degree-κ block tends to `κ + d - 1` as time tends to infinity.

The fixed sample chosen at time one includes the required block degrees and
computes the ordered value for all later times. Pass the individual label
limits through its finite statistic, identify that limiting statistic by
the block counts, and use eventual equality with the full ordered family. -/
theorem mixedEigenvalue_tendsto_block {d κ k : ℕ} (hd : 2 ≤ d) (hκ : 1 ≤ κ)
    (hbottom : 2 * cumulative d (κ - 1) ≤ k) (htop : k < 2 * cumulative d κ) :
    Tendsto (mixedEigenvalue d k) atTop (𝓝 ((κ : ℝ) + d - 1)) := by
  let N := degreeCutoff d (k + 1) 1
  have hRankInSample : k < N := index_lt_degreeCutoff hd (by norm_num)
  have hCumulativeGrowth := cumulative_ge_degree (show 1 ≤ d by omega) (κ - 1)
  have hBlockDegreesInSample : κ < N := by omega
  have hFiniteLimit := finiteEigenvalue_tendsto (mixedSample d N) k
    (fun i t => mixedValue d t i) (mixedLimitValue d) (fun i => mixedValue_tendsto hd i)
  rw [finite_limit_statistic_eq hd hκ hBlockDegreesInSample hbottom htop] at hFiniteLimit
  have hEventualSample :
      (fun t => sampleEigenvalue d N k t) =ᶠ[atTop] mixedEigenvalue d k := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact (mixedEigenvalue_fixed_sample hd (by norm_num) ht).symm
  exact hFiniteLimit.congr' hEventualSample

end Steklov
