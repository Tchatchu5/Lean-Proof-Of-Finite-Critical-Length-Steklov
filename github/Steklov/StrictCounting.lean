module

public import Steklov.MultiplicityConvexity
public import Steklov.DegreeMonotonicity
public import Steklov.MixedMain

/-!
# Strict counting and the integer obstruction criterion

This file converts strictly contributing integer degree ranges into strict
upper bounds for the ordered explicit mixed family. It supplies the counting
step used in the obstructed regime of `Steklov_critical_lengths_leo_style.tex`.
Here `d = n - 1 ≥ 2` is the boundary dimension and `t > 0` is logarithmic time.

## Labels and the zero mode

A mixed label records a degree, a copy within its multiplicity, and a Boolean
branch selector. `true` selects Dirichlet and `false` selects Neumann.
`mixedSample d N` includes both branches through degree `N - 1`, including
the single constant Neumann mode. Thus a zero-based rank `k` lies strictly
below a level when at least `k + 1` labels lie strictly below it.

This convention agrees with the source's strict nonzero count after subtracting
the single zero mode. In particular, the extra unit from
`cumulative_pair_obstruction` is retained when passing to the ordered value.

## Proof outline

First count the labels below a level degree by degree. A contributing branch
supplies exactly `multiplicity d j` labels. Next, a branch value at degree `p`
strictly below the level puts all its values through degree `p` below that
level, by degree monotonicity. These initial ranges supply cumulative counts.

Choose a sample large enough both to compute the ordered value and to include
the specified ranges. The strict counting equivalence from `OrderStatistic.lean`
then gives the bound for the ordered value. One theorem uses both branches,
and a second uses only Neumann. The last theorem applies the pair obstruction
to the first index `2 * cumulative d (κ - 1)` of a block of degree `κ ≥ 2`.
-/

@[expose] public section

namespace Steklov

open Finset

/-! ## Strict counts of labels and initial degree ranges -/

/-- The number of mixed labels strictly below `level` is the sum of the
Dirichlet and Neumann multiplicities for the degrees satisfying that strict
comparison. This identity includes Neumann degree zero.

Split the sample by degree. For each degree, count the copies of each of the
two branches, then sum those counts over the degree range. -/
theorem mixedSample_strict_filter_card (d N : ℕ) (t level : ℝ) :
    ((mixedSample d N).filter (fun i => mixedValue d t i < level)).card =
      ((∑ j ∈ range N, if dirichlet ((d : ℝ) - 1) j t < level then multiplicity d j else 0) +
        ∑ j ∈ range N, if neumann ((d : ℝ) - 1) j t < level then multiplicity d j else 0) := by
  classical
  unfold mixedSample
  rw [filter_sigma, card_sigma]
  -- At one degree, the multiplicity labels and branch labels form a product.
  have hDegreeCount (j : ℕ) :
      ((univ : Finset (Fin (multiplicity d j) × Bool)).filter
        (fun p => mixedValue d t ⟨j, p⟩ < level)).card =
      (if dirichlet ((d : ℝ) - 1) j t < level then multiplicity d j else 0) +
      (if neumann ((d : ℝ) - 1) j t < level then multiplicity d j else 0) := by
    rw [← univ_product_univ]
    change (((univ : Finset (Fin (multiplicity d j))) ×ˢ (univ : Finset Bool)).filter
      (fun p => (if p.2 then dirichlet ((d : ℝ) - 1) j t else
        neumann ((d : ℝ) - 1) j t) < level)).card = _
    rw [filter_product_right (fun b : Bool =>
      (if b then dirichlet ((d : ℝ) - 1) j t else neumann ((d : ℝ) - 1) j t) < level),
      card_product]
    -- Each branch contributes either all its multiplicity labels or none.
    by_cases hDirichlet : dirichlet ((d : ℝ) - 1) j t < level <;>
      by_cases hNeumann : neumann ((d : ℝ) - 1) j t < level <;>
      simp [Fintype.univ_bool, filter_insert, filter_singleton,
        hDirichlet, hNeumann, Nat.mul_two]
  simp_rw [hDegreeCount]
  rw [sum_add_distrib]

/-- If every degree through `p` satisfies `P` and `p < N`, the weighted
conditional sum through degree `N - 1` is at least `cumulative d p`.
On the shorter range every condition is true; enlarging the range adds
nonnegative weights. This local helper works for either branch predicate. -/
private lemma sum_range_ite_lower (d N p : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hpN : p < N) (hP : ∀ j ≤ p, P j) :
    cumulative d p ≤ ∑ j ∈ range N, if P j then multiplicity d j else 0 := by
  calc
    cumulative d p = ∑ j ∈ range (p + 1), if P j then multiplicity d j else 0 := by
      unfold cumulative
      apply sum_congr rfl
      intro j hj
      have hjBeforeEndpoint : j ≤ p := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [ite_eq_left (hP j hjBeforeEndpoint)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; positivity)

/-! ## Initial ranges force an ordered value below the level -/

/-- If the Neumann range through `p` and Dirichlet range through `q` supply
at least `k + 1` labels strictly below a level, the zero-based ordered value
at index `k` is strictly below that level.

It suffices to check the two endpoint branch values: degree monotonicity
puts all earlier degrees below the same level. The Neumann range includes
the zero mode. The chosen sample contains both ranges and is large enough
for the stable finite representation of `mixedEigenvalue`. -/
theorem mixedEigenvalue_lt_of_degree_counts {d p q k : ℕ} {t level : ℝ}
    (hd : 2 ≤ d) (ht : 0 < t)
    (hcount : k + 1 ≤ cumulative d p + cumulative d q)
    (hN : neumann ((d : ℝ) - 1) p t < level)
    (hD : dirichlet ((d : ℝ) - 1) q t < level) :
    mixedEigenvalue d k t < level := by
  classical
  let N := max (degreeCutoff d (k + 1) t) (max p q + 1)
  have hSampleLargeEnough : degreeCutoff d (k + 1) t ≤ N := le_max_left _ _
  have hpInSample : p < N := lt_of_lt_of_le (by omega : p < max p q + 1) (le_max_right _ _)
  have hqInSample : q < N := lt_of_lt_of_le (by omega : q < max p q + 1) (le_max_right _ _)
  have hDimensionPositive : (0 : ℝ) < (d : ℝ) - 1 := by
    have hdReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith only [hdReal]
  -- Every degree through a strictly contributing endpoint also contributes strictly.
  have hNeumannCountLower := sum_range_ite_lower d N p
    (fun j => neumann ((d : ℝ) - 1) j t < level) hpInSample (by
      intro j hj
      exact ((neumann_strictMono_degree hDimensionPositive ht).monotoneOn
        (Nat.cast_nonneg j) (Nat.cast_nonneg p) (by exact_mod_cast hj)).trans_lt hN)
  have hDirichletCountLower := sum_range_ite_lower d N q
    (fun j => dirichlet ((d : ℝ) - 1) j t < level) hqInSample (by
      intro j hj
      exact ((dirichlet_strictMono_degree hDimensionPositive ht).monotoneOn
        (Nat.cast_nonneg j) (Nat.cast_nonneg q) (by exact_mod_cast hj)).trans_lt hD)
  -- Use a valid finite rank and turn the value comparison into a strict label count.
  have hRankInSample : k < (mixedSample d N).card :=
    (((index_lt_degreeCutoff hd ht).trans_le hSampleLargeEnough).trans_le
      (mixedSample_card_ge (by omega : 1 ≤ d)))
  rw [mixedEigenvalue_eq_sample hd ht hSampleLargeEnough]
  unfold sampleEigenvalue
  apply (finiteEigenvalue_lt_iff hRankInSample _ _).2
  rw [mixedSample_strict_filter_card]
  omega

/-- A Neumann range through `p` containing at least `k + 1` labels strictly
below a level already puts the ordered value at index `k` below it.

Degree monotonicity and the endpoint bound supply the Neumann count. The
Dirichlet count is nonnegative, so it can be left unused. This handles regimes
where the Neumann branch alone gives the required obstruction. -/
theorem mixedEigenvalue_lt_of_neumann_count {d p k : ℕ} {t level : ℝ}
    (hd : 2 ≤ d) (ht : 0 < t) (hcount : k + 1 ≤ cumulative d p)
    (hN : neumann ((d : ℝ) - 1) p t < level) : mixedEigenvalue d k t < level := by
  classical
  let N := max (degreeCutoff d (k + 1) t) (p + 1)
  have hSampleLargeEnough : degreeCutoff d (k + 1) t ≤ N := le_max_left _ _
  have hpInSample : p < N := lt_of_lt_of_le (by omega : p < p + 1) (le_max_right _ _)
  have hDimensionPositive : (0 : ℝ) < (d : ℝ) - 1 := by
    have hdReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith only [hdReal]
  have hNeumannCountLower := sum_range_ite_lower d N p
    (fun j => neumann ((d : ℝ) - 1) j t < level) hpInSample (by
      intro j hj
      exact ((neumann_strictMono_degree hDimensionPositive ht).monotoneOn
        (Nat.cast_nonneg j) (Nat.cast_nonneg p) (by exact_mod_cast hj)).trans_lt hN)
  have hRankInSample : k < (mixedSample d N).card :=
    (((index_lt_degreeCutoff hd ht).trans_le hSampleLargeEnough).trans_le
      (mixedSample_card_ge (by omega : 1 ≤ d)))
  rw [mixedEigenvalue_eq_sample hd ht hSampleLargeEnough]
  unfold sampleEigenvalue
  apply (finiteEigenvalue_lt_iff hRankInSample _ _).2
  rw [mixedSample_strict_filter_card]
  omega

/-! ## Apply the integer pair obstruction at the first block index -/

/-- Two strictly contributing endpoint degrees with `p ≥ κ` and
`p + q ≥ 2κ - 2` put the first index of the degree-κ block below its limiting
level, for `κ ≥ 2`.

The pair obstruction gives at least `2 * cumulative d (κ - 1) + 1` labels,
including the single zero mode. Apply the two-range strict counting theorem.
The endpoints need only satisfy the stated inequalities; maximality is not required. -/
theorem twoDegrees_obstruction {d κ p q : ℕ} {t : ℝ}
    (hd : 2 ≤ d) (hκ : 2 ≤ κ) (ht : 0 < t)
    (hp : κ ≤ p) (hsum : 2 * κ - 2 ≤ p + q)
    (hN : neumann ((d : ℝ) - 1) p t < (κ : ℝ) + d - 1)
    (hD : dirichlet ((d : ℝ) - 1) q t < (κ : ℝ) + d - 1) :
    mixedEigenvalue d (2 * cumulative d (κ - 1)) t < (κ : ℝ) + d - 1 := by
  exact mixedEigenvalue_lt_of_degree_counts hd ht
    (cumulative_pair_obstruction hd hκ hp hsum) hN hD

end Steklov
