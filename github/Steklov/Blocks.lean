module

public import Steklov.Multiplicity

/-!
# Cumulative growth and the block containing an index

This file supplies the integer arithmetic behind the blocks in the source's
Lemma `limit` and Remark `blocks` of `Steklov_critical_lengths_leo_style.tex`.
Here `d = n - 1` is the boundary dimension, and `cumulative d J` is the sum
of the numerical multiplicities through degree `J`.

For a positive degree `κ`, its block consists of the indices

`2 * cumulative d (κ - 1) ≤ k < 2 * cumulative d κ`.

The strict upper bound is equivalent to the source's inclusive endpoint
`2 * cumulative d κ - 1`. The factor two reflects the two mixed branches.
In the source's indexing, zero is included at index zero and the Dirichlet
degree-zero value has index one; positive-degree blocks cover `k ≥ 2`.
The results here establish the arithmetic assignment of blocks. Their role
in the limiting ordered values is proved elsewhere in the project.

## Proof outline

For `d ≥ 1`, every multiplicity is positive. Adding one degree therefore
strictly increases the cumulative sum, and counting at least one unit per
degree gives `J + 1 ≤ cumulative d J`.

This growth guarantees that, for every index `k`, some degree `J` satisfies
`k < 2 * cumulative d J`; choosing `J = k` already suffices. Define
`blockDegree d k` to be the least such degree using `Nat.find`.

The defining inequality gives the block's upper boundary. For `k ≥ 2`, the
chosen degree is positive, because degree zero only covers indices below two.
The preceding degree cannot satisfy the defining inequality, by minimality;
its failure gives the block's lower boundary. The last theorem shows that
an index beyond the start of a given block belongs to that block or a later one.
-/

@[expose] public section

namespace Steklov

open Finset

/-! ## Positive weights and growth of the cumulative sum -/

/-- Every numerical degree multiplicity is positive when `d ≥ 1`.
The zero-degree value is one. For a positive degree, the first binomial
coefficient in the defining sum is already positive. -/
theorem multiplicity_pos {d : ℕ} (hd : 1 ≤ d) (j : ℕ) : 0 < multiplicity d j := by
  cases j with
  | zero => simp
  | succ j =>
    change 0 < (j + d).choose (d - 1) + (j + d - 1).choose (d - 1)
    have hFirstCoefficientPositive : 0 < (j + d).choose (d - 1) :=
      Nat.choose_pos (by omega)
    omega

/-- Extending the cumulative sum through degree `J + 1` adds exactly the
multiplicity of that new degree. This is the finite-sum recurrence used below. -/
theorem cumulative_succ (d J : ℕ) :
    cumulative d (J + 1) = cumulative d J + multiplicity d (J + 1) := by
  exact sum_range_succ _ _

/-- The cumulative sum is nondecreasing for every natural `d`.
The shorter index range is contained in the longer one, and all numerical
multiplicities are nonnegative because they are natural numbers. -/
theorem cumulative_monotone (d : ℕ) : Monotone (cumulative d) := by
  intro i j hij
  unfold cumulative
  have hRangeInclusion := range_mono (Nat.add_le_add_right hij 1)
  exact sum_le_sum_of_subset_of_nonneg hRangeInclusion
    (by intros; exact Nat.zero_le _)

/-- For `d ≥ 1`, the cumulative sum is strictly increasing with the last degree.
It is enough to compare consecutive degrees: the sum recurrence adds a
strictly positive multiplicity at every step. -/
theorem cumulative_strictMono {d : ℕ} (hd : 1 ≤ d) : StrictMono (cumulative d) := by
  apply strictMono_nat_of_lt_succ
  intro J
  rw [cumulative_succ]
  exact Nat.lt_add_of_pos_right (multiplicity_pos hd _)

/-- For `d ≥ 1`, the cumulative sum through degree `J` is at least `J + 1`.
There are `J + 1` degrees, each contributing at least one. Induction using
the sum recurrence proves this growth bound, which guarantees block existence. -/
theorem cumulative_ge_degree {d : ℕ} (hd : 1 ≤ d) (J : ℕ) :
    J + 1 ≤ cumulative d J := by
  induction J with
  | zero => simp
  | succ J hInduction =>
    rw [cumulative_succ]
    have hNewMultiplicityPositive := multiplicity_pos hd (J + 1)
    omega

/-! ## Choose the block degree and prove its two boundaries -/

/-- For `d ≥ 1`, choose the least degree `J` with `k < 2 * cumulative d J`.
For indices `k ≥ 2`, this is the positive degree of the block containing `k`.

The growth bound proves existence with witness `J = k`. `Nat.find` selects
the least witness, and the following theorems establish the upper and lower
block boundaries. The definition returns zero for `d = 0`. -/
noncomputable def blockDegree (d k : ℕ) : ℕ :=
  if hd : 1 ≤ d then Nat.find (show ∃ J, k < 2 * cumulative d J from
    ⟨k, by have := cumulative_ge_degree hd k; omega⟩) else 0

/-- The chosen block degree satisfies its defining strict upper boundary.
Supply the existence proof and use `Nat.find_spec` to obtain the property
of the least witness. -/
theorem blockDegree_top {d k : ℕ} (hd : 1 ≤ d) :
    k < 2 * cumulative d (blockDegree d k) := by
  have hCoveringDegreeExists : ∃ J, k < 2 * cumulative d J := by
    refine ⟨k, ?_⟩
    have hCumulativeGrowth := cumulative_ge_degree hd k
    omega
  unfold blockDegree
  rw [dite_eq_left hd]
  exact Nat.find_spec hCoveringDegreeExists

/-- An index `k ≥ 2` has a positive block degree when `d ≥ 1`.
If the degree were zero, its upper boundary would say `k < 2`, since the
cumulative multiplicity at degree zero is one. -/
theorem blockDegree_pos {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k) :
    1 ≤ blockDegree d k := by
  have hUpperBoundary := blockDegree_top (k := k) hd
  by_contra hNotPositive
  have hDegreeZero : blockDegree d k = 0 := by omega
  rw [hDegreeZero, cumulative_zero] at hUpperBoundary
  omega

/-- For an index `k ≥ 2`, the chosen block degree satisfies its lower boundary
`2 * cumulative d (blockDegree d k - 1) ≤ k`.

The degree is positive, so its predecessor is strictly smaller. Minimality
means that this predecessor fails `k < 2 * cumulative d J`. Negating that
strict inequality gives the required weak lower boundary. -/
theorem blockDegree_bottom {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k) :
    2 * cumulative d (blockDegree d k - 1) ≤ k := by
  classical
  have hDegreePositive := blockDegree_pos hd hk
  have hCoveringDegreeExists : ∃ J, k < 2 * cumulative d J := by
    refine ⟨k, ?_⟩
    have hCumulativeGrowth := cumulative_ge_degree hd k
    omega
  -- Name the chosen least witness once, instead of repeating its existence proof.
  have hChosenDegree : blockDegree d k = Nat.find hCoveringDegreeExists := by
    unfold blockDegree
    rw [dite_eq_left hd]
  rw [hChosenDegree] at hDegreePositive ⊢
  have hPredecessorSmaller :
      Nat.find hCoveringDegreeExists - 1 < Nat.find hCoveringDegreeExists := by omega
  have hPredecessorNotCovering := Nat.find_min hCoveringDegreeExists hPredecessorSmaller
  exact Nat.le_of_not_gt hPredecessorNotCovering

/-- An index at or beyond the first index of a positive-degree block `κ₀`
has block degree at least `κ₀`.

If its degree were at most `κ₀ - 1`, monotonicity of the cumulative sum and
the chosen block's upper boundary would place the index strictly below
`2 * cumulative d (κ₀ - 1)`, contradicting the hypothesis. -/
theorem blockDegree_ge {d k κ₀ : ℕ} (hd : 1 ≤ d) (hκ₀ : 1 ≤ κ₀)
    (hk : 2 * cumulative d (κ₀ - 1) ≤ k) : κ₀ ≤ blockDegree d k := by
  by_contra hEarlierBlock
  have hDegreeBeforeStart : blockDegree d k ≤ κ₀ - 1 := by omega
  have hUpperBoundary := blockDegree_top (k := k) hd
  have hCumulativeOrder := cumulative_monotone d hDegreeBeforeStart
  omega

end Steklov
