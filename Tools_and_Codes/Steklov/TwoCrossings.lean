module

public import Steklov.Crossings
public import Steklov.DegreeMonotonicity
public import Steklov.MixedMain

/-!
# The two-crossing criterion underlying the favourable transition regime

This file proves the explicit-family version of Lemma `two crossings` in
`Steklov_critical_lengths_leo_style.tex`. Here `d = n - 1 ≥ 2`, `κ ≥ 3`,
and the integer offset satisfies `1 ≤ a ≤ κ - 2`.

## The two quantities to compare

`crossingGap` is `T_n(κ, a)`: the Dirichlet crossing at degree `κ - a - 1`
minus the Neumann crossing at degree `κ + a`. A positive gap gives a time
strictly between these crossings. `crossingMultiplicityDefect` is `F_n(κ, a)`,
the sum of the two possible cumulative counts minus the block's first index.
It takes values in ℤ so its subtraction retains negative defects.

## Strict count deficit between the crossings

Choose the midpoint time. The Neumann endpoint branch has already increased
above the level `Λ = κ + d - 1`, and the Dirichlet endpoint branch has not
yet decreased to that level. Degree monotonicity therefore bounds every
contributing Neumann degree by `κ + a - 1` and every Dirichlet degree by
`κ - a - 2`. The actual sets may be smaller; their total weights are bounded
by the corresponding cumulative sums.

If the multiplicity defect is nonpositive, the count including zero is at
most `2 * cumulative d (κ - 1)`. Removing the single zero mode makes the
nonzero count strictly smaller. This is why a weak defect condition suffices.

The count deficit puts every index at or beyond the block's first index
above this fixed level at the same time. For an index in the degree-κ block,
the level is its limit at infinity. Continuity and the endpoint limits then
give a positive finite maximizing time, corresponding to a finite meridian
length under `L = 2 * (exp t - 1)`.
-/

@[expose] public section

namespace Steklov

open Finset

/-- The source's crossing gap `T_n(κ, a)`, with `d = n - 1`.
A positive value means the selected Neumann branch crosses the level before
the selected Dirichlet branch, leaving an open interval of test times. -/
noncomputable def crossingGap (d κ a : ℕ) : ℝ :=
  dirichletCrossing ((d : ℝ) - 1) κ ((κ - a - 1 : ℕ) : ℝ) -
    neumannCrossing ((d : ℝ) - 1) κ ((κ + a : ℕ) : ℝ)

/-- The source's multiplicity defect `F_n(κ, a)`, computed in ℤ so that
subtraction is not truncated. It compares the cumulative degree bounds for
the two branches with the first index of the degree-κ block. -/
def crossingMultiplicityDefect (d κ a : ℕ) : ℤ :=
  (cumulative d (κ + a - 1) : ℤ) + cumulative d (κ - a - 2) -
    2 * cumulative d (κ - 1)

/-- A finite set of degrees bounded by `J` has total weight at most the
cumulative weight through `J`. Include the set in `range (J + 1)` and use
nonnegativity of the natural-number weights. No initial-range equality is needed. -/
lemma sum_multiplicity_le_cumulative (d : ℕ) (S : Finset ℕ) (J : ℕ)
    (hbound : ∀ j ∈ S, j ≤ J) : (∑ j ∈ S, multiplicity d j) ≤ cumulative d J := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (hbound j hj))
  · intros
    exact Nat.zero_le _

/-- A positive crossing gap and nonpositive multiplicity defect give a
positive time with full nonzero count strictly below the block's first index.

Choose the midpoint of the two positive crossing times. Time and degree
monotonicity bound all contributing degrees, and the defect bounds their
total weight including zero. Subtract that one zero mode to obtain strictness. -/
theorem twoCrossings_count_deficit {d κ a : ℕ} (hd : 2 ≤ d) (hκ : 3 ≤ κ)
    (ha : 1 ≤ a) (_haκ : a ≤ κ - 2) (hgap : 0 < crossingGap d κ a)
    (hdefect : crossingMultiplicityDefect d κ a ≤ 0) :
    ∃ t : ℝ, 0 < t ∧ fullAnnulusCount d κ t < 2 * cumulative d (κ - 1) := by
  classical
  let α : ℝ := (d : ℝ) - 1
  let Λ : ℝ := (κ : ℝ) + α
  let tN := neumannCrossing α κ ((κ + a : ℕ) : ℝ)
  let tD := dirichletCrossing α κ ((κ - a - 1 : ℕ) : ℝ)
  have hdReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hκReal : (3 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hDimensionPositive : 0 < α := by
    dsimp [α]
    linarith only [hdReal]
  have hBlockPositiveReal : (0 : ℝ) < κ := by linarith only [hκReal]
  have hNeumannDegreeAbove : (κ : ℝ) < (κ + a : ℕ) := by
    exact_mod_cast (show κ < κ + a by omega)
  have hDirichletDegreeBelow : ((κ - a - 1 : ℕ) : ℝ) < κ := by
    exact_mod_cast (show κ - a - 1 < κ by omega)
  have hNeumannTimePositive : 0 < tN :=
    neumannCrossing_pos hDimensionPositive hBlockPositiveReal hNeumannDegreeAbove
  have hDirichletTimePositive : 0 < tD :=
    dirichletCrossing_pos hDimensionPositive (Nat.cast_nonneg _) hDirichletDegreeBelow
  have hCrossingOrder : tN < tD := by
    change 0 < tD - tN at hgap
    exact sub_pos.mp hgap
  let t := (tN + tD) / 2
  have hTimePositive : 0 < t := by
    dsimp [t]
    linarith only [hNeumannTimePositive, hDirichletTimePositive]
  have hAfterNeumann : tN < t := by
    dsimp [t]
    linarith only [hCrossingOrder]
  have hBeforeDirichlet : t < tD := by
    dsimp [t]
    linarith only [hCrossingOrder]
  have hNeumannCrossing :=
    neumannCrossing_spec hDimensionPositive hBlockPositiveReal hNeumannDegreeAbove
  have hDirichletCrossing := dirichletCrossing_spec hDimensionPositive
    (Nat.cast_nonneg (κ - a - 1)) hDirichletDegreeBelow
  -- At the midpoint, both selected endpoint branches are strictly above the level.
  have hNeumannAboveLevel : Λ < neumann α ((κ + a : ℕ) : ℝ) t := by
    have hTimeComparison := neumann_strictMono hDimensionPositive
      (hBlockPositiveReal.trans hNeumannDegreeAbove)
      hNeumannTimePositive hTimePositive hAfterNeumann
    rw [hNeumannCrossing] at hTimeComparison
    exact hTimeComparison
  have hDirichletAboveLevel : Λ < dirichlet α ((κ - a - 1 : ℕ) : ℝ) t := by
    have hTimeComparison := dirichlet_strictAnti hDimensionPositive
      (Nat.cast_nonneg (κ - a - 1)) hTimePositive hDirichletTimePositive hBeforeDirichlet
    rw [hDirichletCrossing] at hTimeComparison
    exact hTimeComparison
  -- Degree monotonicity excludes each selected endpoint and every larger degree.
  have hNeumannDegreeBound (j : ℕ) (hj : neumann α j t ≤ Λ) : j ≤ κ + a - 1 := by
    have hBeforeEndpoint : j < κ + a := by
      by_contra hNotBefore
      have hDegreesOrdered : ((κ + a : ℕ) : ℝ) ≤ j := by
        exact_mod_cast (Nat.le_of_not_gt hNotBefore)
      have hValueOrder := (neumann_strictMono_degree hDimensionPositive hTimePositive).monotoneOn
        (Nat.cast_nonneg (κ + a)) (Nat.cast_nonneg j) hDegreesOrdered
      linarith only [hValueOrder, hNeumannAboveLevel, hj]
    omega
  have hDirichletDegreeBound (j : ℕ) (hj : dirichlet α j t ≤ Λ) : j ≤ κ - a - 2 := by
    have hBeforeEndpoint : j < κ - a - 1 := by
      by_contra hNotBefore
      have hDegreesOrdered : ((κ - a - 1 : ℕ) : ℝ) ≤ j := by
        exact_mod_cast (Nat.le_of_not_gt hNotBefore)
      have hValueOrder := (dirichlet_strictMono_degree hDimensionPositive hTimePositive).monotoneOn
        (Nat.cast_nonneg (κ - a - 1)) (Nat.cast_nonneg j) hDegreesOrdered
      linarith only [hValueOrder, hDirichletAboveLevel, hj]
    omega
  let N := degreeCutoff d κ t
  have hSamplePositive : 1 ≤ N := by
    dsimp [N, degreeCutoff]
    omega
  have hDirichletWeightBound :
      (∑ j ∈ range N, if dirichlet α j t ≤ Λ then multiplicity d j else 0) ≤
      cumulative d (κ - a - 2) := by
    rw [← sum_filter]
    exact sum_multiplicity_le_cumulative d _ _
      (fun j hj => hDirichletDegreeBound j (mem_filter.mp hj).2)
  have hNeumannWeightBound :
      (∑ j ∈ range N, if neumann α j t ≤ Λ then multiplicity d j else 0) ≤
      cumulative d (κ + a - 1) := by
    rw [← sum_filter]
    exact sum_multiplicity_le_cumulative d _ _
      (fun j hj => hNeumannDegreeBound j (mem_filter.mp hj).2)
  have hLabelCountUpper :
      allMixedCount d N t Λ ≤ cumulative d (κ + a - 1) + cumulative d (κ - a - 2) := by
    unfold allMixedCount
    change (∑ j ∈ range N, if dirichlet α j t ≤ Λ then multiplicity d j else 0) +
      (∑ j ∈ range N, if neumann α j t ≤ Λ then multiplicity d j else 0) ≤ _
    omega
  have hLevelNonnegative : 0 ≤ Λ := by
    dsimp [Λ]
    linarith only [hBlockPositiveReal, hDimensionPositive]
  -- Including zero gives a weak bound; removing its single label makes it strict.
  rw [allMixedCount_eq_annulusCount hSamplePositive hLevelNonnegative] at hLabelCountUpper
  have hMultiplicityBound : cumulative d (κ + a - 1) + cumulative d (κ - a - 2) ≤
      2 * cumulative d (κ - 1) := by
    unfold crossingMultiplicityDefect at hdefect
    omega
  have hStrictNonzeroCount : annulusCount d N t Λ < 2 * cumulative d (κ - 1) := by omega
  refine ⟨t, hTimePositive, ?_⟩
  have hLevelIdentity : (κ : ℝ) + d - 1 = Λ := by
    dsimp [Λ, α]
    ring
  unfold fullAnnulusCount
  rw [hLevelIdentity]
  change annulusCount d N t Λ < _
  exact hStrictNonzeroCount

/-- One crossing pair gives a common positive time where every index at or
beyond the block's first index is above the fixed level `κ + d - 1`.
The strict count deficit is smaller than each such index. In particular,
this gives gain over the limiting level for all indices in the degree-κ block. -/
theorem twoCrossings_test_gain {d κ a : ℕ} (hd : 2 ≤ d) (hκ : 3 ≤ κ)
    (ha : 1 ≤ a) (haκ : a ≤ κ - 2) (hgap : 0 < crossingGap d κ a)
    (hdefect : crossingMultiplicityDefect d κ a ≤ 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ k : ℕ, 2 * cumulative d (κ - 1) ≤ k →
      (κ : ℝ) + d - 1 < mixedEigenvalue d k t := by
  obtain ⟨t, hTimePositive, hCountDeficit⟩ := twoCrossings_count_deficit hd hκ ha haκ hgap hdefect
  exact ⟨t, hTimePositive, fun k hk =>
    mixedEigenvalue_gt_of_count hd (by omega) hTimePositive (hCountDeficit.trans_le hk)⟩

/-- For an index in the degree-κ block, the two-crossing test gives a positive
finite maximizing time with value strictly above the block limit.
Combine its test gain with the zero-time limit, block limit at infinity,
and continuity, then apply the general compactness theorem. -/
theorem twoCrossings_finite_maximum {d κ a k : ℕ} (hd : 2 ≤ d) (hκ : 3 ≤ κ)
    (ha : 1 ≤ a) (haκ : a ≤ κ - 2) (hgap : 0 < crossingGap d κ a)
    (hdefect : crossingMultiplicityDefect d κ a ≤ 0)
    (hbottom : 2 * cumulative d (κ - 1) ≤ k) (htop : k < 2 * cumulative d κ) :
    ∃ t : ℝ, 0 < t ∧ (κ : ℝ) + d - 1 < mixedEigenvalue d k t ∧
      ∀ s : ℝ, 0 < s → mixedEigenvalue d k s ≤ mixedEigenvalue d k t := by
  obtain ⟨p, hTestTimePositive, hTestGains⟩ := twoCrossings_test_gain hd hκ ha haκ hgap hdefect
  have hGainAtIndex := hTestGains k hbottom
  have hLevelPositive : (0 : ℝ) < (κ : ℝ) + d - 1 := by
    have hdReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hκReal : (3 : ℝ) ≤ κ := by exact_mod_cast hκ
    linarith only [hdReal, hκReal]
  obtain ⟨t, hMaximizingTimePositive, hTimeMaximum⟩ := exists_positive_maximum
    (mixedEigenvalue_continuousOn hd k) (mixedEigenvalue_tendsto_zero hd k)
    (mixedEigenvalue_tendsto_block hd (by omega) hbottom htop)
    hTestTimePositive (hLevelPositive.trans hGainAtIndex) hGainAtIndex
  exact ⟨t, hMaximizingTimePositive,
    hGainAtIndex.trans_le (hTimeMaximum p hTestTimePositive), hTimeMaximum⟩

end Steklov
