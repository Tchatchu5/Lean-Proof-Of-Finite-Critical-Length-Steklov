module

public import Steklov.StrictCounting

/-!
# Rounding continuous degrees in the late-time obstruction

This file turns the continuous-degree sum estimate into the integer obstruction
from `StrictCounting.lean`. It formalizes the rounding step in the source's
late-time argument, following the definition of `j_N(s)` and `j_D(s)` in
`Steklov_critical_lengths_leo_style.tex`.

## Why the ceiling is followed by subtraction of one

For a positive real root degree `x`, the largest integer strictly below `x`
is `ceil x - 1`. When `x` is itself an integer, this excludes the degree whose
branch value equals the level. In Lean we use the natural ceiling `⌈x⌉₊`;
positivity ensures that subtracting one does not truncate the intended result.
The rounding bounds are `ceil x - 1 < x ≤ (ceil x - 1) + 1`.

## From real roots to the first block index

Here `d = n - 1 ≥ 2`, `κ ≥ 2`, and `t > 0`. Suppose the Neumann and Dirichlet
root degrees `xN` and `xD` give the block level `κ + d - 1`, with `κ < xN`
and `0 < xD`. Set `p = ⌈xN⌉₊ - 1` and `q = ⌈xD⌉₊ - 1`.

The inequalities `κ < xN ≤ p + 1` imply `κ ≤ p`. If
`2κ - 1 < xN + xD`, the upper rounding bounds give `2κ - 3 < p + q`.
Since the degrees are integers, this yields `2κ - 2 ≤ p + q`.

Both rounded degrees are strictly below their roots, so degree monotonicity
makes their branch values strictly smaller than the level. Apply
`twoDegrees_obstruction` to put the first block index strictly below that level.
The root equations and strict real sum bound are analytic inputs to this
criterion; later estimates establish them in the required regimes.
-/

@[expose] public section

namespace Steklov

/-- For positive `x`, the natural degree `⌈x⌉₊ - 1` is strictly below `x`,
and its successor is at least `x`.
Positivity gives `⌈x⌉₊ ≥ 1`, allowing natural subtraction to be cast to real
subtraction. The two usual ceiling inequalities then give the result. -/
lemma strict_degree_rounding {x : ℝ} (hx : 0 < x) :
    ((⌈x⌉₊ - 1 : ℕ) : ℝ) < x ∧ x ≤ ((⌈x⌉₊ - 1 : ℕ) : ℝ) + 1 := by
  have hCeilingPositive : 1 ≤ ⌈x⌉₊ := Nat.one_le_ceil_iff.mpr hx
  rw [Nat.cast_sub hCeilingPositive, Nat.cast_one]
  constructor
  · have hCeilingUpper := Nat.ceil_lt_add_one hx.le
    linarith only [hCeilingUpper]
  · have hCeilingLower := Nat.le_ceil x
    linarith only [hCeilingLower]

/-- Positive continuous root degrees with `κ < xN` and `xN + xD > 2κ - 1`
force the first index of the degree-κ block strictly below its limiting level.

Round each root down strictly using `ceil - 1`. The rounded Neumann degree
is at least `κ`, and integrality turns the real sum estimate into the integer
sum required by `twoDegrees_obstruction`. Degree monotonicity gives the strict
endpoint comparisons, including when either root degree is an integer. -/
theorem continuousDegrees_obstruction {d κ : ℕ} {t xN xD : ℝ}
    (hd : 2 ≤ d) (hκ : 2 ≤ κ) (ht : 0 < t)
    (hNκ : (κ : ℝ) < xN) (hDpos : 0 < xD)
    (hNroot : neumann ((d : ℝ) - 1) xN t = (κ : ℝ) + d - 1)
    (hDroot : dirichlet ((d : ℝ) - 1) xD t = (κ : ℝ) + d - 1)
    (hsum : (2 : ℝ) * κ - 1 < xN + xD) :
    mixedEigenvalue d (2 * cumulative d (κ - 1)) t < (κ : ℝ) + d - 1 := by
  let p : ℕ := ⌈xN⌉₊ - 1
  let q : ℕ := ⌈xD⌉₊ - 1
  have hBlockPositiveReal : (0 : ℝ) < κ := by exact_mod_cast (show 0 < κ by omega)
  obtain ⟨hNeumannRoundedBelow, hNeumannCovered⟩ :=
    strict_degree_rounding (hBlockPositiveReal.trans hNκ)
  obtain ⟨hDirichletRoundedBelow, hDirichletCovered⟩ := strict_degree_rounding hDpos
  -- An integer strictly below the successor of p is at most p.
  have hNeumannPastBlock : κ ≤ p := by
    have hBlockBelowSuccessor : (κ : ℝ) < (p : ℝ) + 1 := hNκ.trans_le hNeumannCovered
    have hNaturalSuccessorBound : κ < p + 1 := by exact_mod_cast hBlockBelowSuccessor
    exact Nat.le_of_lt_succ hNaturalSuccessorBound
  -- Rounding loses at most two units; integrality recovers the required weak bound.
  have hRoundedSumBound : 2 * κ - 2 ≤ p + q := by
    have hRealRoundedSum : (2 : ℝ) * κ - 3 < (p : ℝ) + q := by
      linarith only [hsum, hNeumannCovered, hDirichletCovered]
    by_contra hSumTooSmall
    have hNaturalSumUpper : p + q + 1 ≤ 2 * κ - 2 := by omega
    have hCastSumUpper : ((p + q + 1 : ℕ) : ℝ) ≤ ((2 * κ - 2 : ℕ) : ℝ) := by
      exact_mod_cast hNaturalSumUpper
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * κ)] at hCastSumUpper
    push_cast at hCastSumUpper
    linarith only [hRealRoundedSum, hCastSumUpper]
  have hDimensionPositive : (0 : ℝ) < (d : ℝ) - 1 := by
    have hdReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith only [hdReal]
  apply twoDegrees_obstruction hd hκ ht hNeumannPastBlock hRoundedSumBound
  -- Strictly smaller degrees give strictly smaller branch values than at the roots.
  · rw [← hNroot]
    exact neumann_strictMono_degree hDimensionPositive ht (Nat.cast_nonneg p)
      (le_of_lt (hBlockPositiveReal.trans hNκ)) hNeumannRoundedBelow
  · rw [← hDroot]
    exact dirichlet_strictMono_degree hDimensionPositive ht (Nat.cast_nonneg q)
      hDpos.le hDirichletRoundedBelow

end Steklov
