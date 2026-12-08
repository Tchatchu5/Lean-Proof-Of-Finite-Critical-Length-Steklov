module

public import Steklov.Blocks

/-!
# Balancing pairs of degrees and retaining a strict counting margin

This file proves the integer inequality labeled `convexity` in the obstructed
regime of `Steklov_critical_lengths_leo_style.tex`. Write `M(j)` for
`cumulative d j`, where `d = n - 1 ≥ 2` is the boundary dimension. For natural
degrees `κ ≥ 2`, `p ≥ κ`, and `p + q ≥ 2κ - 2`, the goal is

`M(p) + M(q) ≥ M(κ) + M(κ - 2) ≥ 2 * M(κ - 1) + 1`.

In the application, `p` and `q` come from the integer cutoffs for the two
branches. The extra unit matters: after removing the zero mode, the remaining
count is still at least `2 * M(κ - 1)`, the first index of the degree-κ block.

## Proof outline

* Prove that the numerical multiplicities strictly increase when `d ≥ 2`.
  Pascal's identity supplies a positive increment in one binomial coefficient;
  the other coefficient is nondecreasing.
* Moving from `(p, q)` to `(p - 1, q + 1)` removes multiplicity `m_p` and
  adds `m_(q + 1)`. If `q + 1 ≤ p`, this cannot increase the sum of cumulative
  multiplicities.
* Under the constraints above, the pair `(κ, κ - 2)` gives a lower bound.
  When `q ≥ κ - 2`, monotonicity suffices. Otherwise balance one step and
  induct on the decreasing deficit `κ - 2 - q`.
* The two sum recurrences show that the excess of
  `M(κ) + M(κ - 2)` over `2 * M(κ - 1)` is the positive difference between
  consecutive multiplicities. Since these are integers, the excess is at least one.

The deficit induction keeps all indices natural. In particular, it also covers
`p > 2κ - 2`, when the original LaTeX argument's instruction to lower `q` until
`p + q = 2κ - 2` would require a negative index. The intended inequality is
preserved; the proof balances only while the smaller index is below `κ - 2`.
-/

@[expose] public section

namespace Steklov

/-! ## Increasing multiplicities make balancing decrease the cumulative pair -/

/-- For boundary dimension `d ≥ 2`, the numerical multiplicities strictly
increase with degree.

Compare each degree with its successor. The zero-degree case uses its weight
one directly. For positive degrees, Pascal's identity gives a strictly positive
increment in the first coefficient, while the second coefficient does not decrease. -/
theorem multiplicity_strictMono {d : ℕ} (hd : 2 ≤ d) : StrictMono (multiplicity d) := by
  apply strictMono_nat_of_lt_succ
  intro j
  cases j with
  | zero =>
    have hFirstCoefficientPositive := Nat.choose_pos (show d - 1 ≤ d by omega)
    simpa [multiplicity] using Nat.lt_add_of_pos_left hFirstCoefficientPositive (n := 1)
  | succ j =>
    have hPascalStep := Nat.choose_succ_succ (j + d) (d - 2)
    have hLowerIndex : d - 2 + 1 = d - 1 := by omega
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, hLowerIndex] at hPascalStep
    have hIncrementPositive := Nat.choose_pos (show d - 2 ≤ j + d by omega)
    have hSecondCoefficientOrder := Nat.choose_le_choose (d - 1)
      (show j + d - 1 ≤ j + d by omega)
    -- Match the successor indices so the coefficient comparisons can be added.
    simp only [multiplicity]
    have hIndexRearrangement : j + 1 + d = j + d + 1 := by omega
    rw [hIndexRearrangement]
    have hIndexCancellation : j + d + 1 - 1 = j + d := by omega
    rw [hIndexCancellation]
    omega

/-- Moving one degree from `p` to `q` cannot increase the cumulative pair sum
when `p ≥ 1` and `q + 1 ≤ p`.

The recurrence removes `multiplicity d p` from the first sum and adds
`multiplicity d (q + 1)` to the second. Monotonicity compares these weights,
so the new pair `(p - 1, q + 1)` has no larger sum. -/
theorem cumulative_balance {d p q : ℕ} (hd : 2 ≤ d) (hp : 1 ≤ p)
    (hqp : q + 1 ≤ p) :
    cumulative d (p - 1) + cumulative d (q + 1) ≤ cumulative d p + cumulative d q := by
  have hMultiplicityOrder := (multiplicity_strictMono hd).monotone hqp
  have hLargerRecurrence := cumulative_succ d (p - 1)
  have hSmallerRecurrence := cumulative_succ d q
  rw [Nat.sub_add_cancel hp] at hLargerRecurrence
  omega

/-! ## The constrained pair minimum and its extra unit -/

/-- Under `p ≥ κ ≥ 2` and `p + q ≥ 2κ - 2`, the cumulative pair sum is
at least the value at `(κ, κ - 2)`.

Induct on the natural-number deficit `κ - 2 - q`. If `q` has reached its
target, monotonicity proves the result. Otherwise the sum constraint allows
one balancing step that retains `p - 1 ≥ κ` and decreases the deficit.
Apply the induction hypothesis to that pair and then `cumulative_balance`.
This argument also works when `p > 2κ - 2`, with no negative indices. -/
theorem cumulative_pair_minimum {d κ p q : ℕ} (hd : 2 ≤ d) (hκ : 2 ≤ κ)
    (hp : κ ≤ p) (hsum : 2 * κ - 2 ≤ p + q) :
    cumulative d κ + cumulative d (κ - 2) ≤ cumulative d p + cumulative d q := by
  -- Name the distance of the smaller degree from its target.
  generalize hDeficit : κ - 2 - q = r
  induction r using Nat.strong_induction_on generalizing p q with
  | h r hInduction =>
    by_cases hSmallerAtTarget : κ - 2 ≤ q
    · exact Nat.add_le_add (cumulative_monotone d hp)
        (cumulative_monotone d hSmallerAtTarget)
    -- Below the target, moving one degree preserves the constraints and progresses.
    · have hNextLargerBound : κ ≤ p - 1 := by omega
      have hNextSumBound : 2 * κ - 2 ≤ (p - 1) + (q + 1) := by omega
      have hDeficitDecreases : κ - 2 - (q + 1) < r := by omega
      have hBalancedPairLower :=
        hInduction _ hDeficitDecreases hNextLargerBound hNextSumBound rfl
      have hpPositive : 1 ≤ p := by omega
      have hCanBalance : q + 1 ≤ p := by omega
      exact hBalancedPairLower.trans (cumulative_balance hd hpPositive hCanBalance)

/-- The source's inequality `convexity`, retaining the extra unit needed
after removing the zero mode from the count.

The constrained pair minimum reduces the problem to `(κ, κ - 2)`.
The cumulative recurrences and the strict increase from `m_(κ - 1)` to `m_κ`
show that this pair exceeds `2 * cumulative d (κ - 1)` by at least one. -/
theorem cumulative_pair_obstruction {d κ p q : ℕ} (hd : 2 ≤ d) (hκ : 2 ≤ κ)
    (hp : κ ≤ p) (hsum : 2 * κ - 2 ≤ p + q) :
    2 * cumulative d (κ - 1) + 1 ≤ cumulative d p + cumulative d q := by
  have hPairMinimum := cumulative_pair_minimum hd hκ hp hsum
  have hMultiplicityGap := (multiplicity_strictMono hd) (show κ - 1 < κ by omega)
  have hUpperRecurrence := cumulative_succ d (κ - 1)
  have hLowerRecurrence := cumulative_succ d (κ - 2)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ κ)] at hUpperRecurrence
  have hPredecessorIndex : κ - 2 + 1 = κ - 1 := by omega
  rw [hPredecessorIndex] at hLowerRecurrence
  -- A strict gap between natural-number multiplicities is at least one unit.
  have hBasePairExtraUnit :
      2 * cumulative d (κ - 1) + 1 ≤ cumulative d κ + cumulative d (κ - 2) := by
    omega
  exact hBasePairExtraUnit.trans hPairMinimum

end Steklov
