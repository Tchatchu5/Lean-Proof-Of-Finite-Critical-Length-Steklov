module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Tactic.Linarith

/-!
# Order statistics with labelled multiplicities

This file develops finite order statistics for real values attached to distinct
labels. In the spectral application, labels distinguish copies of an eigenvalue
with multiplicity. Equal real values therefore retain their separate positions.
The results apply to arbitrary real-valued samples.

## The min-max description

For a finite label set `S`, the zero-based `k`th statistic is the minimum,
over subsets of `k + 1` labels, of the largest value on that subset.
Choosing the first `k + 1` values gives the usual ranked value; any other such
subset has a largest value at least as large. No ordering of labels or choice
between tied values is needed.

`sampleMaximum` returns zero on an empty set, and `finiteEigenvalue` returns
zero when `k ≥ S.card`. These conventions make the definitions total.
The counting, attainment, and stability theorems assume a valid rank
`k < S.card`, so only nonempty subsets occur in their min-max descriptions.

## Results and their role in the source

The two counting equivalences say that the statistic is at or below a level,
or strictly below it, exactly when at least `k + 1` labels satisfy the
corresponding comparison. These are the finite labelled versions of the
counting principle in `Steklov_critical_lengths_leo_style.tex`.

The statistic is attained by a labelled value, increases weakly with the rank,
and stays unchanged when every newly added label has a value strictly above it.
Finally, finite maxima and minima preserve continuity and limits. Applying
those facts to the min-max formula proves the finite rearrangement statements
used in the source's Lemmas `continuity` and `limit`, including when values
cross or their limits coincide.
-/

@[expose] public section

namespace Steklov

open Finset

variable {ι : Type*}

/-! ## Define maxima and ranked values using finite extrema -/

/-- The maximum labelled value on a nonempty finite set, extended by zero
on the empty set. Every subset used at a valid rank has positive cardinality,
so the empty-set convention does not enter the order-statistic proofs. -/
noncomputable def sampleMaximum (S : Finset ι) (v : ι → ℝ) : ℝ :=
  if hS : S.Nonempty then S.sup' hS v else 0

/-- The zero-based `k`th value of the finite labelled sample, counting ties
according to the number of labels carrying each value.

For a valid rank, minimize the maximum over subsets of size `k + 1`.
The family of such subsets is nonempty because `k + 1 ≤ S.card`.
For an invalid rank, return the fixed default zero. -/
noncomputable def finiteEigenvalue (S : Finset ι) (k : ℕ) (v : ι → ℝ) : ℝ :=
  if hk : k < S.card then
    (S.powersetCard (k + 1)).inf'
      (powersetCard_nonempty.mpr (by omega)) (fun T => sampleMaximum T v)
  else 0

/-- A finite set of `k + 1` labels is nonempty. This supplies the nonemptiness
proof required to take its finite maximum at a valid rank. -/
lemma subset_nonempty_of_card {T : Finset ι} {k : ℕ} (hT : T.card = k + 1) :
    T.Nonempty := card_pos.mp (by omega)

/-! ## Exact counting characterizations -/

/-- At a valid rank, the statistic is at or below `level` exactly when at
least `k + 1` labels have values at or below that level.

A subset whose maximum is at most the level supplies that many counted labels.
Conversely, select `k + 1` counted labels; their maximum bounds the minimum
in the definition of the statistic. Distinct labels preserve multiplicities. -/
theorem finiteEigenvalue_le_iff {S : Finset ι} {k : ℕ} (hk : k < S.card)
    (v : ι → ℝ) (level : ℝ) :
    finiteEigenvalue S k v ≤ level ↔ k + 1 ≤ (S.filter (fun i => v i ≤ level)).card := by
  classical
  rw [finiteEigenvalue, dite_eq_left hk, inf'_le_iff]
  constructor
  · rintro ⟨T, hInSubsetFamily, hMaximumBound⟩
    obtain ⟨hSubset, hCardinality⟩ := mem_powersetCard.mp hInSubsetFamily
    have hNonempty := subset_nonempty_of_card hCardinality
    rw [sampleMaximum, dite_eq_left hNonempty] at hMaximumBound
    have hIncludedBelowLevel : T ⊆ S.filter (fun i => v i ≤ level) := by
      intro i hi
      exact mem_filter.mpr ⟨hSubset hi, (le_sup' v hi).trans hMaximumBound⟩
    have hCardinalityBound := card_le_card hIncludedBelowLevel
    omega
  · intro hcount
    obtain ⟨T, hCountedSubset, hCardinality⟩ := exists_subset_card_eq hcount
    have hNonempty := subset_nonempty_of_card hCardinality
    refine ⟨T, mem_powersetCard.mpr
      ⟨hCountedSubset.trans (filter_subset _ _), hCardinality⟩, ?_⟩
    rw [sampleMaximum, dite_eq_left hNonempty]
    exact sup'_le hNonempty v (fun i hi => (mem_filter.mp (hCountedSubset hi)).2)

/-- At a valid rank, the statistic is strictly below `level` exactly when
at least `k + 1` labels have values strictly below it.

Use the same subset argument as for the weak comparison. Finiteness ensures
that the maximum of the selected strictly smaller values is still strictly
smaller, so the strict comparison is preserved in both directions. -/
theorem finiteEigenvalue_lt_iff {S : Finset ι} {k : ℕ} (hk : k < S.card)
    (v : ι → ℝ) (level : ℝ) :
    finiteEigenvalue S k v < level ↔ k + 1 ≤ (S.filter (fun i => v i < level)).card := by
  classical
  rw [finiteEigenvalue, dite_eq_left hk, inf'_lt_iff]
  constructor
  · rintro ⟨T, hInSubsetFamily, hMaximumBound⟩
    obtain ⟨hSubset, hCardinality⟩ := mem_powersetCard.mp hInSubsetFamily
    have hNonempty := subset_nonempty_of_card hCardinality
    rw [sampleMaximum, dite_eq_left hNonempty] at hMaximumBound
    have hIncludedBelowLevel : T ⊆ S.filter (fun i => v i < level) := by
      intro i hi
      exact mem_filter.mpr ⟨hSubset hi, (le_sup' v hi).trans_lt hMaximumBound⟩
    have hCardinalityBound := card_le_card hIncludedBelowLevel
    omega
  · intro hcount
    obtain ⟨T, hCountedSubset, hCardinality⟩ := exists_subset_card_eq hcount
    have hNonempty := subset_nonempty_of_card hCardinality
    refine ⟨T, mem_powersetCard.mpr
      ⟨hCountedSubset.trans (filter_subset _ _), hCardinality⟩, ?_⟩
    rw [sampleMaximum, dite_eq_left hNonempty, sup'_lt_iff]
    exact fun i hi => (mem_filter.mp (hCountedSubset hi)).2

/-! ## Attainment, monotonicity in rank, and stability -/

/-- Every statistic at a valid rank equals one of the sample's labelled values.
The finite minimum is attained by a subset, and that subset's finite maximum
is attained by one of its labels. Compose these two equalities. -/
theorem finiteEigenvalue_mem {S : Finset ι} {k : ℕ} (hk : k < S.card) (v : ι → ℝ) :
    ∃ i ∈ S, finiteEigenvalue S k v = v i := by
  classical
  unfold finiteEigenvalue
  rw [dite_eq_left hk]
  obtain ⟨T, hInSubsetFamily, hMinimumAttained⟩ := exists_mem_eq_inf'
    (powersetCard_nonempty.mpr (show k + 1 ≤ S.card by omega))
    (fun T : Finset ι => sampleMaximum T v)
  obtain ⟨hSubset, hCardinality⟩ := mem_powersetCard.mp hInSubsetFamily
  have hNonempty := subset_nonempty_of_card hCardinality
  obtain ⟨i, hi, hMaximumAttained⟩ := exists_mem_eq_sup' hNonempty v
  refine ⟨i, hSubset hi, hMinimumAttained.trans ?_⟩
  rw [sampleMaximum, dite_eq_left hNonempty]
  exact hMaximumAttained

/-- A common lower bound for all labelled values is a lower bound for every
valid statistic. Use its attainment by a label and apply the given bound. -/
theorem le_finiteEigenvalue {S : Finset ι} {k : ℕ} (hk : k < S.card)
    (v : ι → ℝ) {c : ℝ} (hv : ∀ i ∈ S, c ≤ v i) : c ≤ finiteEigenvalue S k v := by
  obtain ⟨i, hi, hAttained⟩ := finiteEigenvalue_mem hk v
  rw [hAttained]
  exact hv i hi

/-- The finite statistics are nondecreasing with their zero-based rank,
including repeated values. At the later ranked value, at least `l + 1`
labels are counted, hence at least `k + 1` when `k ≤ l`. -/
theorem finiteEigenvalue_mono_index {S : Finset ι} {k l : ℕ} (hl : l < S.card)
    (hkl : k ≤ l) (v : ι → ℝ) : finiteEigenvalue S k v ≤ finiteEigenvalue S l v := by
  have hkValid := hkl.trans_lt hl
  apply (finiteEigenvalue_le_iff hkValid v _).mpr
  have hCountAtLaterRank :=
    (finiteEigenvalue_le_iff hl v _).mp (le_refl (finiteEigenvalue S l v))
  omega

/-- Enlarging a sample leaves its valid `k`th statistic unchanged when every
new label has a value strictly above the old statistic.

Adding labels can only lower the statistic. At the potentially smaller value,
the strict bound on new labels excludes all of them from the weak count.
Thus both samples have the same relevant count, giving the reverse inequality. -/
theorem finiteEigenvalue_stable {S T : Finset ι} {k : ℕ} (hk : k < S.card)
    (hST : S ⊆ T) (v : ι → ℝ)
    (htail : ∀ i ∈ T, i ∉ S → finiteEigenvalue S k v < v i) :
    finiteEigenvalue T k v = finiteEigenvalue S k v := by
  classical
  have hLargerRankValid : k < T.card := hk.trans_le (card_le_card hST)
  have hLargerStatisticBelow : finiteEigenvalue T k v ≤ finiteEigenvalue S k v := by
    apply (finiteEigenvalue_le_iff hLargerRankValid v _).mpr
    exact ((finiteEigenvalue_le_iff hk v _).mp le_rfl).trans
      (card_le_card (filter_subset_filter _ hST))
  apply le_antisymm hLargerStatisticBelow
  apply (finiteEigenvalue_le_iff hk v _).mpr
  have hFilteredSetsEqual : S.filter (fun i => v i ≤ finiteEigenvalue T k v) =
      T.filter (fun i => v i ≤ finiteEigenvalue T k v) := by
    ext i
    simp only [mem_filter]
    constructor
    · exact fun hi => ⟨hST hi.1, hi.2⟩
    · intro hi
      have hInOriginalSample : i ∈ S := by
        by_contra hNewLabel
        have hTailAboveOriginal := htail i hi.1 hNewLabel
        have hTailAboveLarger := hLargerStatisticBelow.trans_lt hTailAboveOriginal
        exact (not_lt_of_ge hi.2) hTailAboveLarger
      exact ⟨hInOriginalSample, hi.2⟩
  rw [hFilteredSetsEqual]
  exact (finiteEigenvalue_le_iff hLargerRankValid v _).mp le_rfl

/-! ## Continuity and limits from finite maxima and minima -/

/-- If every labelled value depends continuously on a parameter, so does
every finite statistic. At a valid rank, take a finite minimum of finite
maxima of continuous functions. At an invalid rank, the function is constant zero. -/
theorem finiteEigenvalue_continuous {X : Type*} [TopologicalSpace X]
    (S : Finset ι) (k : ℕ) (v : ι → X → ℝ) (hv : ∀ i, Continuous (v i)) :
    Continuous (fun x => finiteEigenvalue S k (fun i => v i x)) := by
  classical
  by_cases hk : k < S.card
  · simp only [finiteEigenvalue, dite_eq_left hk]
    apply Continuous.finset_inf'_apply
    intro T hT
    have hSubsetNonempty := subset_nonempty_of_card (mem_powersetCard.mp hT).2
    simp only [sampleMaximum, dite_eq_left hSubsetNonempty]
    exact Continuous.finset_sup'_apply hSubsetNonempty (fun i hi => hv i)
  · simp only [finiteEigenvalue, dite_eq_right hk]
    exact continuous_const

/-- Continuity of the labelled functions on a domain gives continuity of each
finite statistic on that domain. This version is used for positive times or
lengths, where the expressions need only be continuous on their intended domain. -/
theorem finiteEigenvalue_continuousOn {X : Type*} [TopologicalSpace X]
    (S : Finset ι) (k : ℕ) (v : ι → X → ℝ) {U : Set X}
    (hv : ∀ i, ContinuousOn (v i) U) :
    ContinuousOn (fun x => finiteEigenvalue S k (fun i => v i x)) U := by
  classical
  by_cases hk : k < S.card
  · simp only [finiteEigenvalue, dite_eq_left hk]
    apply ContinuousOn.finset_inf'_apply
    intro T hT
    have hSubsetNonempty := subset_nonempty_of_card (mem_powersetCard.mp hT).2
    simp only [sampleMaximum, dite_eq_left hSubsetNonempty]
    exact ContinuousOn.finset_sup'_apply hSubsetNonempty (fun i hi => hv i)
  · simp only [finiteEigenvalue, dite_eq_right hk]
    exact continuousOn_const

/-- If each labelled value converges to its corresponding limit, the statistic
converges to the same ranked statistic of the labelled limits.

Finite maxima and minima commute with these limits. Keeping labels retains
all multiplicities, even when distinct functions have equal limits. Invalid
ranks give constant zero on both sides. -/
theorem finiteEigenvalue_tendsto {X : Type*} {F : Filter X}
    (S : Finset ι) (k : ℕ) (v : ι → X → ℝ) (w : ι → ℝ)
    (hv : ∀ i, Filter.Tendsto (v i) F (nhds (w i))) :
    Filter.Tendsto (fun x => finiteEigenvalue S k (fun i => v i x)) F
      (nhds (finiteEigenvalue S k w)) := by
  classical
  by_cases hk : k < S.card
  · simp only [finiteEigenvalue, dite_eq_left hk]
    apply Filter.Tendsto.finset_inf'_nhds_apply
    intro T hT
    have hSubsetNonempty := subset_nonempty_of_card (mem_powersetCard.mp hT).2
    simp only [sampleMaximum, dite_eq_left hSubsetNonempty]
    exact Filter.Tendsto.finset_sup'_nhds_apply hSubsetNonempty (fun i hi => hv i)
  · simp only [finiteEigenvalue, dite_eq_right hk]
    exact tendsto_const_nhds

end Steklov
