module

public import Steklov.MixedSamples

/-!
# The ordered mixed spectrum

This file constructs the zero-based ordered family of the explicit mixed
annulus expressions, with their numerical multiplicities. Here `d = n - 1 ≥ 2`
is the boundary dimension, `t > 0` is logarithmic time, and index zero includes
the constant Neumann mode.

## A finite construction of each ordered value

`sampleEigenvalue d N k t` is the `k`th statistic of all mixed labels with
degrees less than `N`. To define the corresponding value of the whole family,
we need a finite sample that includes every label capable of affecting this rank.

First choose one Neumann label at each degree `0, ..., k`. These are `k + 1`
distinct labels with values at most `k + d`, so that number bounds the sample's
`k`th statistic whenever `k < N`.

Use the cutoff from `FullCount.lean` at level `k + d`, obtained by setting its
block parameter to `k + 1`. This cutoff exceeds `k`, so the rank is valid.
Every omitted label has value strictly above `k + d`, hence above the ranked
value. The finite stability theorem shows that enlarging the sample changes
nothing. This defines `mixedEigenvalue` without an infinite sorting operation.

## Counting consequences

A common sufficiently large sample lets us compare different ranks and prove
that the constructed family is nondecreasing. A full nonzero count smaller
than `k` forces its value at index `k` above the block level: if it were at or
below the level, the exact labelled count would be at least `k + 1`, including
the zero mode, which contradicts the count deficit.

The last theorem applies this implication at the source's prescribed test
length for every index at or beyond `criticalIndexBound n`. The comparison
level is later identified with the limit at infinity. These results provide
the ordered explicit-family version of the source's counting argument in
`Steklov_critical_lengths_leo_style.tex`; geometric identification is separate.
-/

@[expose] public section

namespace Steklov

open Finset

/-! ## Bounds that make a finite sample sufficient -/

/-- The zero-based `k`th labelled value of degrees `0, ..., N - 1`, with both
branches and all multiplicities, including the zero mode.
This uses the finite order statistic and inherits its zero default at invalid ranks. -/
noncomputable def sampleEigenvalue (d N k : ℕ) (t : ℝ) : ℝ :=
  finiteEigenvalue (mixedSample d N) k (mixedValue d t)

/-- If `k < N`, the finite statistic is at most `k + d` for `d ≥ 2`, `t > 0`.
Select one copy of the Neumann value at each degree through `k`. These labels
are distinct, belong to the sample, and have values below their degree plus
`d - 1`. The weak counting equivalence then bounds the ranked value. -/
lemma sampleEigenvalue_upper {d N k : ℕ} (hd : 2 ≤ d) (hkN : k < N)
    {t : ℝ} (ht : 0 < t) : sampleEigenvalue d N k t ≤ (k : ℝ) + d := by
  classical
  have hdPositive : 1 ≤ d := by omega
  have hRankValid : k < (mixedSample d N).card := hkN.trans_le (mixedSample_card_ge hdPositive)
  -- At each degree through k, select copy zero of the Neumann branch.
  let firstNeumannLabels : Fin (k + 1) → MixedLabel d := fun j =>
    ⟨j, ⟨⟨0, multiplicity_pos hdPositive j⟩, false⟩⟩
  have hLabelMapInjective : Function.Injective firstNeumannLabels := by
    intro i j hLabelsEqual
    exact Fin.ext (congrArg Sigma.fst hLabelsEqual)
  let selectedLabels := univ.image firstNeumannLabels
  have hSelectedCardinality : selectedLabels.card = k + 1 := by
    simp [selectedLabels, card_image_of_injective _ hLabelMapInjective]
  have hSelectedBelowBound : selectedLabels ⊆
      (mixedSample d N).filter (fun i => mixedValue d t i ≤ (k : ℝ) + d) := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    have hjInDegreeRange : (j : ℕ) < N := by omega
    have hLabelInSample : firstNeumannLabels j ∈ mixedSample d N :=
      mem_sigma.mpr ⟨mem_range.mpr hjInDegreeRange, mem_univ _⟩
    refine mem_filter.mpr ⟨hLabelInSample, ?_⟩
    change neumann ((d : ℝ) - 1) (j : ℝ) t ≤ (k : ℝ) + d
    have hdReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hBelowLimit := neumann_lt_limit (show 0 < (d : ℝ) - 1 by linarith)
      (Nat.cast_nonneg (j : ℕ)) ht
    have hDegreeAtMostRank : (j : ℝ) ≤ k := by
      exact_mod_cast (show (j : ℕ) ≤ k by omega)
    linarith only [hBelowLimit, hDegreeAtMostRank]
  apply (finiteEigenvalue_le_iff hRankValid (mixedValue d t) _).mpr
  have hLabelCountLower := card_le_card hSelectedBelowBound
  omega

/-- The cutoff used for rank `k` includes degree `k`, so its sample contains
enough labels for the rank to be valid.
For `k > 0`, the Neumann value at degree `k` lies below the cutoff level
`k + d`. For `k = 0`, the cutoff is positive directly by its definition. -/
lemma index_lt_degreeCutoff {d k : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) :
    k < degreeCutoff d (k + 1) t := by
  by_cases hkZero : k = 0
  · subst k
    unfold degreeCutoff
    omega
  · have hkPositive : 0 < k := by omega
    have hdReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hBelowLimit := neumann_lt_limit (show 0 < (d : ℝ) - 1 by linarith)
      (Nat.cast_nonneg k) ht
    apply contributing_degree_lt_cutoff hd (show 1 ≤ k + 1 by omega) ht
    right
    refine ⟨hkPositive, ?_⟩
    push_cast
    linarith only [hBelowLimit]

/-- Every label whose degree is at or beyond the cutoff has value strictly
above the corresponding block level.
Otherwise the contributing-degree lemma would put its degree below the cutoff.
The cutoff is at least one, ensuring that an omitted Neumann degree is positive. -/
lemma mixedValue_gt_cutoff {d κ : ℕ} (hd : 2 ≤ d) (hκ : 1 ≤ κ) {t : ℝ}
    (ht : 0 < t) (i : MixedLabel d) (hi : degreeCutoff d κ t ≤ i.1) :
    (κ : ℝ) + d - 1 < mixedValue d t i := by
  have hCutoffPositive : 1 ≤ degreeCutoff d κ t := by
    unfold degreeCutoff
    omega
  by_contra hNotAbove
  have hValueBound := le_of_not_gt hNotAbove
  unfold mixedValue at hValueBound
  split at hValueBound
  · have hDegreeTooSmall := contributing_degree_lt_cutoff hd hκ ht (Or.inl hValueBound)
    omega
  · have hDegreeTooSmall := contributing_degree_lt_cutoff hd hκ ht
      (Or.inr ⟨show 0 < i.1 by omega, hValueBound⟩)
    omega

/-! ## Define the ordered family and prove stability and monotonicity -/

/-- The zero-based ordered value of the explicit mixed family, retaining all
multiplicity labels. Evaluate the finite statistic at the cutoff for level
`k + d`. On the intended domain `d ≥ 2`, `t > 0`, that rank is valid and
the following stability theorem identifies it with every larger sample. -/
noncomputable def mixedEigenvalue (d k : ℕ) (t : ℝ) : ℝ :=
  sampleEigenvalue d (degreeCutoff d (k + 1) t) k t

/-- Any sample at or beyond the defining cutoff gives the same ordered value.

The statistic of the cutoff sample is at most `k + d`, while every new label
is strictly above that level. Apply finite order-statistic stability to the
nested samples. This justifies the finite construction of the whole ordered family. -/
theorem mixedEigenvalue_eq_sample {d N k : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t)
    (hN : degreeCutoff d (k + 1) t ≤ N) : mixedEigenvalue d k t = sampleEigenvalue d N k t := by
  classical
  have hRankBeforeCutoff := index_lt_degreeCutoff (k := k) hd ht
  have hRankValid := hRankBeforeCutoff.trans_le (mixedSample_card_ge (show 1 ≤ d by omega))
  have hStatisticUpper := sampleEigenvalue_upper hd hRankBeforeCutoff ht
  unfold mixedEigenvalue sampleEigenvalue at *
  symm
  apply finiteEigenvalue_stable hRankValid (mixedSample_mono d hN) (mixedValue d t)
  intro i hi hOutsideOriginalSample
  have hDegreePastCutoff : degreeCutoff d (k + 1) t ≤ i.1 := by
    by_contra hNotPastCutoff
    apply hOutsideOriginalSample
    exact mem_sigma.mpr ⟨mem_range.mpr (lt_of_not_ge hNotPastCutoff), mem_univ _⟩
  have hTailAboveLevel :=
    mixedValue_gt_cutoff hd (show 1 ≤ k + 1 by omega) ht i hDegreePastCutoff
  push_cast at hTailAboveLevel
  linarith only [hStatisticUpper, hTailAboveLevel]

/-- At a positive time, the constructed family is nondecreasing in its index,
including repeated values. Use one sample containing both defining cutoffs
and apply monotonicity of finite order statistics to that common sample. -/
theorem mixedEigenvalue_monotone {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) :
    Monotone (fun k => mixedEigenvalue d k t) := by
  intro k l hkl
  let N := max (degreeCutoff d (k + 1) t) (degreeCutoff d (l + 1) t)
  change mixedEigenvalue d k t ≤ mixedEigenvalue d l t
  rw [mixedEigenvalue_eq_sample (N := N) hd ht (le_max_left _ _),
    mixedEigenvalue_eq_sample (N := N) hd ht (le_max_right _ _)]
  have hLaterRankInRange : l < N :=
    (index_lt_degreeCutoff (k := l) hd ht).trans_le (le_max_right _ _)
  have hLaterRankValid := hLaterRankInRange.trans_le (mixedSample_card_ge (by omega : 1 ≤ d))
  exact finiteEigenvalue_mono_index hLaterRankValid hkl _

/-! ## Transfer the full count deficit to the ordered value -/

/-- A full nonzero count below `k` at a block level puts the ordered value
at index `k` strictly above that level.

Take a sample large enough for the ordered value and the full count. If the
value were at or below the level, at least `k + 1` labels would be counted.
The labelled count is the stabilized nonzero count plus one zero mode,
contradicting the assumed deficit. -/
theorem mixedEigenvalue_gt_of_count {d κ k : ℕ} (hd : 2 ≤ d) (hκ : 1 ≤ κ)
    {t : ℝ} (ht : 0 < t) (hcount : fullAnnulusCount d κ t < k) :
    (κ : ℝ) + d - 1 < mixedEigenvalue d k t := by
  classical
  let N := max (degreeCutoff d (k + 1) t) (degreeCutoff d κ t)
  rw [mixedEigenvalue_eq_sample (N := N) (k := k) hd ht (le_max_left _ _)]
  have hRankInDegreeRange : k < N :=
    (index_lt_degreeCutoff (k := k) hd ht).trans_le (le_max_left _ _)
  have hRankValid := hRankInDegreeRange.trans_le (mixedSample_card_ge (show 1 ≤ d by omega))
  have hSampleNonempty : 1 ≤ N := by omega
  have hdReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hκReal : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hLevelNonnegative : 0 ≤ (κ : ℝ) + d - 1 := by linarith only [hdReal, hκReal]
  by_contra hNotAbove
  have hStatisticAtOrBelow := le_of_not_gt hNotAbove
  have hLabelCount := (finiteEigenvalue_le_iff hRankValid (mixedValue d t) _).mp
    hStatisticAtOrBelow
  rw [mixedSample_filter_card, allMixedCount_eq_annulusCount hSampleNonempty hLevelNonnegative,
    annulusCount_stabilizes hd hκ ht (le_max_right _ _)] at hLabelCount
  omega

/-- Every index at or beyond `K(n)` has a prescribed positive finite test
length where its ordered value is strictly above its block level.

Use the block and full count deficit from `CountTheorem.lean`, then apply the
preceding theorem. The logarithmic test-length identity gives positive time.
The comparison level is proved later to be the family's limit at infinity. -/
theorem mixedEigenvalue_test_gain {n k : ℕ} (hn : 3 ≤ n) (hk : criticalIndexBound n ≤ k) :
    ∃ κ : ℕ, 1 ≤ κ ∧
      2 * cumulative (n - 1) (κ - 1) ≤ k ∧ k < 2 * cumulative (n - 1) κ ∧
      0 < testLength (n - 1) κ ∧
      (κ : ℝ) + (n - 1 : ℕ) - 1 <
        mixedEigenvalue (n - 1) k (Real.log (1 + testLength (n - 1) κ / 2)) := by
  obtain ⟨κ, hBlockPositive, _, hBlockLower, hBlockUpper, hLengthPositive, hCountDeficit⟩ :=
    count_deficit_above_explicit_bound hn hk
  refine ⟨κ, hBlockPositive, hBlockLower, hBlockUpper, hLengthPositive, ?_⟩
  apply mixedEigenvalue_gt_of_count (by omega : 2 ≤ n - 1) hBlockPositive ?_ hCountDeficit
  rw [log_testLength]
  exact testTime_pos (by omega) hBlockPositive

end Steklov
