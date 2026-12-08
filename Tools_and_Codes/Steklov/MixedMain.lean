module

public import Steklov.SpectrumInfinity
public import Steklov.SpectrumZero
public import Steklov.Attainment

/-!
# Finite critical lengths for the ordered mixed-expression family

This file assembles the conclusion of Theorem `main` in
`Steklov_critical_lengths_leo_style.tex` for the explicitly constructed
mixed-expression family. The ambient dimension is `n ≥ 3`, the boundary
dimension is `d = n - 1`, and the index satisfies `k ≥ criticalIndexBound n`.

## From logarithmic time to meridian length

`mixedLengthValue d k L` evaluates the ordered value at
`t = log (1 + L / 2)`. Positive lengths give positive times, and the logarithmic
radius tends to infinity as `L` does. `mixedGlobalBound` is the supremum of
these values over positive lengths.

## Assemble the finite maximum

The preceding files provide a positive test time whose value exceeds the
block level, continuity on positive times, the zero-time limit zero, and the
infinite-time limit equal to that block level. Apply `exists_positive_maximum`
to obtain a positive maximizing time `q`. The length `L = 2 * (exp q - 1)`
is positive and recovers time `q` under the logarithmic substitution.
Every positive competing length gives a positive time, so maximality transfers
to all positive lengths. The strict test gain also transfers to the maximum.

Finally, the attained maximum bounds the image over positive lengths and
belongs to that image. These two facts identify it with `mixedGlobalBound`.

This proves strict gain over the limit and finite attainment for the defined
family, with the source's sufficient index bound. Identifying this family
with the supremum of smooth warped-product Steklov spectra remains a separate
geometric formalization obligation.
-/

@[expose] public section

namespace Steklov

open Set Filter Topology

/-! ## Express the ordered family in length and define its supremum -/

/-- The ordered mixed value as a function of meridian length, using the
logarithmic radius `log (1 + L / 2)`. Positive lengths correspond to the
positive-time domain of the preceding results. -/
noncomputable def mixedLengthValue (d k : ℕ) (L : ℝ) : ℝ :=
  mixedEigenvalue d k (Real.log (1 + L / 2))

/-- The supremum of the constructed value over positive meridian lengths.
The main theorem below proves that, in its stated index range, this set is
nonempty, bounded above, and attains its supremum at a finite positive length. -/
noncomputable def mixedGlobalBound (d k : ℕ) : ℝ :=
  sSup (mixedLengthValue d k '' Ioi 0)

/-- The logarithmic radius tends to infinity with the meridian length.
The affine radius `1 + L / 2` tends to infinity, and composition with the
logarithm preserves this divergence. -/
lemma log_radius_tendsto : Tendsto (fun L : ℝ => Real.log (1 + L / 2)) atTop atTop := by
  have hRadiusDiverges : Tendsto (fun L : ℝ => 1 + L / 2) atTop atTop :=
    (tendsto_atTop_add_const_left atTop 1 (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)))
  exact Real.tendsto_log_atTop.comp hRadiusDiverges

/-! ## The test gain and endpoint limits give a finite maximizing length -/

/-- For every index at or beyond the source's sufficient bound, return its
degree block, exact limit at infinity, and a positive finite maximizing length
whose value is strictly above that limit.

Apply the general compactness theorem in logarithmic time, where all its
hypotheses have already been proved, then use `L = 2 * (exp q - 1)` to transfer
the maximizer and its comparison with all positive arguments to meridian length. -/
theorem mixedLengthValue_has_finite_maximum {n k : ℕ} (hn : 3 ≤ n)
    (hk : criticalIndexBound n ≤ k) :
    ∃ κ : ℕ, 1 ≤ κ ∧
      2 * cumulative (n - 1) (κ - 1) ≤ k ∧ k < 2 * cumulative (n - 1) κ ∧
      Tendsto (mixedLengthValue (n - 1) k) atTop (𝓝 ((κ : ℝ) + (n : ℝ) - 2)) ∧
      ∃ L : ℝ, 0 < L ∧ (κ : ℝ) + (n : ℝ) - 2 < mixedLengthValue (n - 1) k L ∧
        ∀ M : ℝ, 0 < M → mixedLengthValue (n - 1) k M ≤ mixedLengthValue (n - 1) k L := by
  have hBoundaryDimension : 2 ≤ n - 1 := by omega
  obtain ⟨κ, hBlockPositive, hBlockLower, hBlockUpper, _, hTestGain⟩ :=
    mixedEigenvalue_test_gain hn hk
  have hLevelIdentity : (κ : ℝ) + (n - 1 : ℕ) - 1 = (κ : ℝ) + (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  have hBlockLimit := mixedEigenvalue_tendsto_block hBoundaryDimension hBlockPositive
    hBlockLower hBlockUpper
  rw [hLevelIdentity] at hBlockLimit hTestGain
  have hTestTimePositive : 0 < testTime (n - 1) κ :=
    testTime_pos hBoundaryDimension hBlockPositive
  rw [log_testLength] at hTestGain
  have hnReal : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hBlockPositiveReal : (1 : ℝ) ≤ κ := by exact_mod_cast hBlockPositive
  have hLevelPositive : 0 < (κ : ℝ) + (n : ℝ) - 2 := by
    linarith only [hnReal, hBlockPositiveReal]
  -- The witness dominates both endpoint limits, so compactness gives a time maximum.
  obtain ⟨q, hMaximizingTimePositive, hTimeMaximum⟩ :=
    exists_positive_maximum (mixedEigenvalue_continuousOn hBoundaryDimension k)
      (mixedEigenvalue_tendsto_zero hBoundaryDimension k) hBlockLimit hTestTimePositive
      (hLevelPositive.trans hTestGain) hTestGain
  let L : ℝ := 2 * (Real.exp q - 1)
  have hLengthPositive : 0 < L := by
    dsimp [L]
    exact mul_pos (by positivity) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hMaximizingTimePositive))
  have hLogLengthIdentity : Real.log (1 + L / 2) = q := by
    dsimp [L]
    rw [show 1 + 2 * (Real.exp q - 1) / 2 = Real.exp q by ring, Real.log_exp]
  refine ⟨κ, hBlockPositive, hBlockLower, hBlockUpper, hBlockLimit.comp log_radius_tendsto,
    L, hLengthPositive, ?_, ?_⟩
  · unfold mixedLengthValue
    rw [hLogLengthIdentity]
    exact hTestGain.trans_le (hTimeMaximum _ hTestTimePositive)
  · intro M hM
    unfold mixedLengthValue
    rw [hLogLengthIdentity]
    have hCompetingTimePositive : 0 < Real.log (1 + M / 2) :=
      Real.log_pos (by linarith only [hM])
    exact hTimeMaximum _ hCompetingTimePositive

/-! ## Identify the attained value with the global supremum -/

/-- The constructed mixed family's supremum is strictly above its block limit
and is attained at a positive finite length for `n ≥ 3`, `k ≥ K(n)`.

All root, certificate, count, and maximizer existence facts are supplied by
earlier proofs. The attained maximum makes the positive-length image nonempty
and bounded above; the two supremum inequalities identify it with that value. -/
theorem mixedSpectrum_main {n k : ℕ} (hn : 3 ≤ n) (hk : criticalIndexBound n ≤ k) :
    ∃ κ : ℕ, 1 ≤ κ ∧
      Tendsto (mixedLengthValue (n - 1) k) atTop (𝓝 ((κ : ℝ) + (n : ℝ) - 2)) ∧
      (κ : ℝ) + (n : ℝ) - 2 < mixedGlobalBound (n - 1) k ∧
      ∃ L : ℝ, 0 < L ∧ mixedLengthValue (n - 1) k L = mixedGlobalBound (n - 1) k := by
  obtain ⟨κ, hBlockPositive, _, _, hLengthLimit, L, hLengthPositive, hStrictGain, hGlobalMaximum⟩ :=
    mixedLengthValue_has_finite_maximum hn hk
  have hMaximumInImage :
      mixedLengthValue (n - 1) k L ∈ mixedLengthValue (n - 1) k '' Ioi 0 :=
    mem_image_of_mem _ hLengthPositive
  have hImageNonempty : (mixedLengthValue (n - 1) k '' Ioi 0).Nonempty := ⟨_, hMaximumInImage⟩
  have hImageUpperBound : ∀ y ∈ mixedLengthValue (n - 1) k '' Ioi 0,
      y ≤ mixedLengthValue (n - 1) k L := by
    rintro y ⟨M, hM, rfl⟩
    exact hGlobalMaximum M hM
  have hImageBounded : BddAbove (mixedLengthValue (n - 1) k '' Ioi 0) := ⟨_, hImageUpperBound⟩
  have hSupremumEqualsMaximum :
      mixedGlobalBound (n - 1) k = mixedLengthValue (n - 1) k L := by
    exact le_antisymm (csSup_le hImageNonempty hImageUpperBound)
      (le_csSup hImageBounded hMaximumInImage)
  refine ⟨κ, hBlockPositive, hLengthLimit, ?_, L, hLengthPositive, hSupremumEqualsMaximum.symm⟩
  rw [hSupremumEqualsMaximum]
  exact hStrictGain

end Steklov
