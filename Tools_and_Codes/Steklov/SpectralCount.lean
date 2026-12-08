module

public import Steklov.RootFunctions
public import Steklov.Localization
public import Steklov.MultiplicityBounds

/-!
# Strict spectral count deficit at the explicit test time

This file combines comparison roots, degree localization, and multiplicity
bounds to prove the count estimate in Theorem `explicit` of
`Steklov_critical_lengths_leo_style.tex`, at the choice `s = (d + 2) / 2`.

## Parameters and count

* `d = n - 1 ≥ 2` is the boundary dimension, so `α = d - 1 = n - 2`.
* `κ ≥ 1` is a block degree, with limiting level `Λ = κ + d - 1`.
* The test time is `t = s / Λ`, with `s = (d + 2) / 2 > 1`.
* `N` truncates the degree range to `0, ..., N - 1`.

`annulusCount d N t level` sums the numerical multiplicities of the explicit
Dirichlet and positive-degree Neumann values at or below `level`. Excluding
Neumann degree zero removes its constant zero branch. The results concern this
explicit family; its identification with geometric spectra is a separate step.

## Proof outline

First, any finite set of degrees with `j + d/2 < X` has total multiplicity
strictly below `(2 / d!) * X^d`. For a nonempty set, take its largest degree,
bound by the cumulative sum, and apply `cumulative_upper`. Handle the empty
set using positivity of the proposed bound.

Degree localization gives `j + d/2 < Λ * rootB s + 1/2` for contributing
Dirichlet degrees and the analogous bound with `rootA` for Neumann. Applying
the finite-set estimate twice bounds the total count by

`(2 / d!) * ((Λ * rootA s + 1/2)^d + (Λ * rootB s + 1/2)^d)`.

If the sum of powers is below `2 * κ^d`, the lower multiplicity estimate at
degree `κ - 1` places this count strictly below the block's first index
`2 * cumulative d (κ - 1)`.

Finally, `root_power_sum_at_test` and the limit argument in `Threshold.lean`
provide an integer threshold. `testCountThreshold` chooses the least positive
degree satisfying the normalized inequality. Its inequality persists at larger
degrees by `normalizedCount_antitone`.

All count bounds hold for every truncation `N`. `FullCount.lean` later proves
that these finite counts stabilize once every contributing degree is included.
-/

@[expose] public section

namespace Steklov

open Finset

/-! ## A strict degree cutoff gives a strict multiplicity bound -/

/-- A finite set of degrees satisfying `j + d/2 < X` has total multiplicity
strictly below `(2 / d!) * X^d`, for `d ≥ 2` and `X > 0`.

If the set is nonempty, its total weight is at most the cumulative weight
through its maximum. The cumulative upper bound and the strict cutoff at that
maximum give the result. If the set is empty, the left side is zero. -/
lemma sum_multiplicity_lt {d : ℕ} (hd : 2 ≤ d) (S : Finset ℕ) {X : ℝ}
    (hX : 0 < X) (hbound : ∀ j ∈ S, (j : ℝ) + (d : ℝ) / 2 < X) :
    ((∑ j ∈ S, multiplicity d j : ℕ) : ℝ) < (2 / (d.factorial : ℝ)) * X ^ d := by
  by_cases hNonempty : S.Nonempty
  · let maxDegree := S.max' hNonempty
    have hIncludedInPrefix : S ⊆ range (maxDegree + 1) := by
      intro j hj
      exact mem_range.mpr (Nat.lt_succ_of_le (S.le_max' j hj))
    have hWeightBound : (∑ j ∈ S, multiplicity d j) ≤ cumulative d maxDegree :=
      sum_le_sum_of_subset_of_nonneg hIncludedInPrefix (by intros; exact Nat.zero_le _)
    have hMaximumCutoff := hbound maxDegree (S.max'_mem hNonempty)
    have hPowerBound :=
      pow_lt_pow_left₀ hMaximumCutoff (by positivity) (show d ≠ 0 by omega)
    have hCoefficientPositive : (0 : ℝ) < 2 / d.factorial := by positivity
    calc
      _ ≤ (cumulative d maxDegree : ℝ) := by exact_mod_cast hWeightBound
      _ ≤ _ := cumulative_upper hd maxDegree
      _ < _ := mul_lt_mul_of_pos_left hPowerBound hCoefficientPositive
  · have hEmpty : S = ∅ := not_nonempty_iff_eq_empty.mp hNonempty
    subst S
    simp only [sum_empty, Nat.cast_zero]
    positivity

/-! ## Count the two branches at the test time -/

/-- The multiplicity-weighted count at or below `level`, for degrees less than `N`.

The first sum includes all Dirichlet degrees in the prefix. The second includes
only positive Neumann degrees, so the zero mode is omitted. On the intended
domain `d ≥ 2` and `t > 0`, these are precisely the nonzero explicit branches.
The comparison here is weak (`≤`); strict counts are treated in later files. -/
noncomputable def annulusCount (d N : ℕ) (t level : ℝ) : ℕ :=
  (∑ j ∈ (range N).filter (fun j : ℕ => dirichlet ((d : ℝ) - 1) (j : ℝ) t ≤ level),
    multiplicity d j) +
  ∑ j ∈ (range N).filter (fun j : ℕ => 0 < j ∧ neumann ((d : ℝ) - 1) (j : ℝ) t ≤ level),
    multiplicity d j

/-- The count bound from the proof of Theorem `explicit`, at `s = (d + 2) / 2`.

Localize each contributing degree, convert the shift `(d - 1)/2` to `d/2`
by adding `1/2`, and apply `sum_multiplicity_lt` to each branch. The resulting
strict inequality is independent of the degree truncation `N`. -/
theorem annulusCount_test_bound {d κ : ℕ} (hd : 2 ≤ d) (hκ : 1 ≤ κ) (N : ℕ) :
    (annulusCount d N
      ((((d : ℝ) + 2) / 2) / ((κ : ℝ) + d - 1)) ((κ : ℝ) + d - 1) : ℝ) <
    (2 / (d.factorial : ℝ)) *
      ((((κ : ℝ) + d - 1) * rootA (((d : ℝ) + 2) / 2) + 1 / 2) ^ d +
       (((κ : ℝ) + d - 1) * rootB (((d : ℝ) + 2) / 2) + 1 / 2) ^ d) := by
  let s : ℝ := ((d : ℝ) + 2) / 2
  let α : ℝ := (d : ℝ) - 1
  let Λ : ℝ := (κ : ℝ) + d - 1
  have hdReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hκReal : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hsAboveOne : 1 < s := by
    dsimp [s]
    linarith only [hdReal]
  have hsPositive : 0 < s := by linarith only [hsAboveOne]
  have hDimensionPositive : 0 < α := by
    dsimp [α]
    linarith only [hdReal]
  have hLevelAboveDimension : α < Λ := by
    dsimp [α, Λ]
    linarith only [hκReal]
  have hLevelPositive : 0 < Λ := hDimensionPositive.trans hLevelAboveDimension
  obtain ⟨hRootALower, hRootAEquation⟩ := rootA_spec hsPositive
  obtain ⟨hRootBPositive, _, hRootBEquation⟩ := rootB_spec hsAboveOne
  have hRootAPositive : 0 < rootA s := by linarith only [hRootALower]
  let dirichletDegrees :=
    (range N).filter (fun j : ℕ => dirichlet α (j : ℝ) (s / Λ) ≤ Λ)
  let neumannDegrees :=
    (range N).filter (fun j : ℕ => 0 < j ∧ neumann α (j : ℝ) (s / Λ) ≤ Λ)
  -- Localization uses α/2; the multiplicity bound uses d/2 = α/2 + 1/2.
  have hDirichletCutoff :
      ∀ j ∈ dirichletDegrees, (j : ℝ) + (d : ℝ) / 2 < Λ * rootB s + 1 / 2 := by
    intro j hj
    have hLocalization := dirichlet_localization hDimensionPositive hLevelAboveDimension
      hsPositive (Nat.cast_nonneg j) (mul_pos hsPositive hRootBPositive)
      hRootBEquation (mem_filter.mp hj).2
    rw [mul_div_cancel_left₀ _ hsPositive.ne'] at hLocalization
    dsimp [α] at hLocalization
    linarith only [hLocalization]
  have hNeumannCutoff :
      ∀ j ∈ neumannDegrees, (j : ℝ) + (d : ℝ) / 2 < Λ * rootA s + 1 / 2 := by
    intro j hj
    have hjPositive : 0 < (j : ℝ) := by exact_mod_cast (mem_filter.mp hj).2.1
    have hLocalization := neumann_localization hDimensionPositive hLevelAboveDimension
      hsPositive hjPositive (mul_pos hsPositive hRootAPositive)
      hRootAEquation (mem_filter.mp hj).2.2
    rw [mul_div_cancel_left₀ _ hsPositive.ne'] at hLocalization
    dsimp [α] at hLocalization
    linarith only [hLocalization]
  have hDirichletCountBound := sum_multiplicity_lt hd dirichletDegrees
    (X := Λ * rootB s + 1 / 2) (by positivity) hDirichletCutoff
  have hNeumannCountBound := sum_multiplicity_lt hd neumannDegrees
    (X := Λ * rootA s + 1 / 2) (by positivity) hNeumannCutoff
  -- Add the two strict bounds, with casts moved through the finite sums.
  change (((∑ j ∈ dirichletDegrees, multiplicity d j) +
    ∑ j ∈ neumannDegrees, multiplicity d j : ℕ) : ℝ) < _
  push_cast
  push_cast at hDirichletCountBound hNeumannCountBound
  dsimp [Λ, s] at hDirichletCountBound hNeumannCountBound
  nlinarith only [hDirichletCountBound, hNeumannCountBound]

/-- The source's explicit degree inequality puts the count strictly below
`2 * cumulative d (κ - 1)`, the first index of the degree-κ block.

Multiply the certificate by positive `2 / d!` and combine it with the count
bound. The lower bound for `cumulative d (κ - 1)` then gives the desired
comparison. The argument works for every truncation `N`. -/
theorem annulusCount_lt_block {d κ : ℕ} (hd : 2 ≤ d) (hκ : 1 ≤ κ) (N : ℕ)
    (hcertificate :
      (((κ : ℝ) + d - 1) * rootA (((d : ℝ) + 2) / 2) + 1 / 2) ^ d +
      (((κ : ℝ) + d - 1) * rootB (((d : ℝ) + 2) / 2) + 1 / 2) ^ d <
        2 * (κ : ℝ) ^ d) :
    annulusCount d N
      ((((d : ℝ) + 2) / 2) / ((κ : ℝ) + d - 1)) ((κ : ℝ) + d - 1) <
        2 * cumulative d (κ - 1) := by
  have hCountBound := annulusCount_test_bound hd hκ N
  have hCoefficientPositive : (0 : ℝ) < 2 / d.factorial := by positivity
  have hScaledCertificate := mul_lt_mul_of_pos_left hcertificate hCoefficientPositive
  have hCumulativeLower := cumulative_lower hd (κ - 1)
  have hPredecessorCast : ((κ - 1 : ℕ) : ℝ) + 1 = κ := by
    rw [Nat.cast_sub hκ, Nat.cast_one]
    ring
  rw [hPredecessorCast] at hCumulativeLower
  have hRealCountDeficit : (annulusCount d N
      ((((d : ℝ) + 2) / 2) / ((κ : ℝ) + d - 1)) ((κ : ℝ) + d - 1) : ℝ) <
      (2 * cumulative d (κ - 1) : ℕ) := by
    push_cast
    nlinarith only [hCountBound, hScaledCertificate, hCumulativeLower]
  exact_mod_cast hRealCountDeficit

/-! ## Obtain a threshold from the constructed roots -/

/-- For every `d ≥ 2`, some positive integer threshold gives a strict count
deficit at every larger degree and every truncation.

The constructed roots have a power deficit at `s = (d + 2) / 2`.
`exists_degree_threshold` turns it into normalized degree certificates;
undo normalization and apply `annulusCount_lt_block`. -/
theorem exists_test_count_threshold (d : ℕ) (hd : 2 ≤ d) :
    ∃ κ₀ : ℕ, 1 ≤ κ₀ ∧ ∀ κ : ℕ, κ₀ ≤ κ → ∀ N : ℕ,
      annulusCount d N
        ((((d : ℝ) + 2) / 2) / ((κ : ℝ) + d - 1)) ((κ : ℝ) + d - 1) <
          2 * cumulative d (κ - 1) := by
  have hPowerDeficit := root_power_sum_at_test (show 1 ≤ d by omega)
  obtain ⟨κ₀, hThresholdPositive, hCertificates⟩ := exists_degree_threshold d ((d : ℝ) - 1)
    (rootA (((d : ℝ) + 2) / 2)) (rootB (((d : ℝ) + 2) / 2)) hPowerDeficit
  refine ⟨κ₀, hThresholdPositive, fun κ hκ N =>
    annulusCount_lt_block hd (hThresholdPositive.trans hκ) N ?_⟩
  have hDegreePositive : 0 < (κ : ℝ) := by exact_mod_cast (show 0 < κ by omega)
  have hDegreeCertificate := (normalizedCount_lt_iff d ((d : ℝ) - 1)
    (rootA (((d : ℝ) + 2) / 2)) (rootB (((d : ℝ) + 2) / 2)) hDegreePositive).mp
      (hCertificates κ hκ)
  simpa only [← add_sub_assoc] using hDegreeCertificate

/-- At least one positive degree satisfies the normalized certificate at the
test parameter. Take the threshold supplied by convergence and use its own
certificate. This existence proof is used to define the least such degree. -/
theorem exists_test_degree_certificate (d : ℕ) (hd : 2 ≤ d) :
    ∃ κ : ℕ, 1 ≤ κ ∧ normalizedCount d ((d : ℝ) - 1)
      (rootA (((d : ℝ) + 2) / 2)) (rootB (((d : ℝ) + 2) / 2)) κ < 2 := by
  obtain ⟨κ, hDegreePositive, hCertificates⟩ := exists_degree_threshold d ((d : ℝ) - 1)
    (rootA (((d : ℝ) + 2) / 2)) (rootB (((d : ℝ) + 2) / 2))
    (root_power_sum_at_test (show 1 ≤ d by omega))
  exact ⟨κ, hDegreePositive, hCertificates κ le_rfl⟩

/-! ## Select the least certificate and prove persistence -/

/-- For `d ≥ 2`, the least positive integer degree satisfying the normalized
certificate at `s = (d + 2) / 2`.

Existence was proved above. `Nat.find` selects the least witness of the
conjunction of positivity and the certificate. The definition returns one
for `d < 2`; the specification theorems concern the intended domain `d ≥ 2`. -/
noncomputable def testCountThreshold (d : ℕ) : ℕ := by
  classical
  exact if hd : 2 ≤ d then Nat.find (exists_test_degree_certificate d hd) else 1

/-- The chosen threshold is positive and satisfies the normalized degree
certificate. Unfold the positive-dimension branch and apply `Nat.find_spec`. -/
theorem testCountThreshold_certificate {d : ℕ} (hd : 2 ≤ d) :
    1 ≤ testCountThreshold d ∧ normalizedCount d ((d : ℝ) - 1)
      (rootA (((d : ℝ) + 2) / 2)) (rootB (((d : ℝ) + 2) / 2))
        (testCountThreshold d) < 2 := by
  classical
  unfold testCountThreshold
  rw [dite_eq_left hd]
  exact Nat.find_spec (exists_test_degree_certificate d hd)

/-- Any positive degree satisfying the normalized certificate is at least
`testCountThreshold d`. This is minimality among these degree certificates,
as supplied by `Nat.find_min'`. -/
theorem testCountThreshold_minimal {d κ : ℕ} (hd : 2 ≤ d) (hκ : 1 ≤ κ)
    (hcert : normalizedCount d ((d : ℝ) - 1)
      (rootA (((d : ℝ) + 2) / 2)) (rootB (((d : ℝ) + 2) / 2)) κ < 2) :
    testCountThreshold d ≤ κ := by
  classical
  unfold testCountThreshold
  rw [dite_eq_left hd]
  exact Nat.find_min' (exists_test_degree_certificate d hd) ⟨hκ, hcert⟩

/-- The chosen least certificate gives a strict count deficit at every larger
degree, uniformly over all truncations.

The comparison factors and dimension shift are nonnegative. Therefore the
normalized expression is nonincreasing in the positive degree variable.
Its value remains below two beyond the chosen threshold; undo normalization
and apply the certified count bound. -/
theorem testCountThreshold_spec {d : ℕ} (hd : 2 ≤ d) :
    1 ≤ testCountThreshold d ∧ ∀ κ : ℕ, testCountThreshold d ≤ κ → ∀ N : ℕ,
      annulusCount d N
        ((((d : ℝ) + 2) / 2) / ((κ : ℝ) + d - 1)) ((κ : ℝ) + d - 1) <
          2 * cumulative d (κ - 1) := by
  obtain ⟨hThresholdPositive, hThresholdCertificate⟩ := testCountThreshold_certificate hd
  refine ⟨hThresholdPositive, fun κ hκ N =>
    annulusCount_lt_block hd (hThresholdPositive.trans hκ) N ?_⟩
  let s : ℝ := ((d : ℝ) + 2) / 2
  have hdReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hsAboveOne : 1 < s := by
    dsimp [s]
    linarith only [hdReal]
  have hsPositive : 0 < s := by linarith only [hsAboveOne]
  have hRootANonnegative : 0 ≤ rootA s := by
    have hRootALower := (rootA_spec hsPositive).1
    linarith only [hRootALower]
  have hRootBNonnegative : 0 ≤ rootB s := (rootB_spec hsAboveOne).1.le
  have hDimensionNonnegative : 0 ≤ (d : ℝ) - 1 := by linarith only [hdReal]
  have hThresholdPositiveReal : (0 : ℝ) < testCountThreshold d := by
    exact_mod_cast (show 0 < testCountThreshold d by omega)
  have hDegreePositiveReal : (0 : ℝ) < κ := by exact_mod_cast (show 0 < κ by omega)
  have hDegreeOrderReal : (testCountThreshold d : ℝ) ≤ κ := by exact_mod_cast hκ
  -- A larger degree cannot increase the normalized expression.
  have hNormalizedComparison := normalizedCount_antitone d hDimensionNonnegative
    hRootANonnegative hRootBNonnegative hThresholdPositiveReal hDegreePositiveReal hDegreeOrderReal
  have hDegreeCertificate := (normalizedCount_lt_iff d ((d : ℝ) - 1)
    (rootA s) (rootB s) hDegreePositiveReal).mp
      (hNormalizedComparison.trans_lt hThresholdCertificate)
  simpa only [s, ← add_sub_assoc] using hDegreeCertificate

end Steklov
