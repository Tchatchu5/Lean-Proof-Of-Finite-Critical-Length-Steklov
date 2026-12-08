module

public import Steklov.MixedSpectrum

/-!
# Locally uniform finite reduction and continuity of the ordered mixed spectrum

This file proves continuity of each ordered explicit mixed value at positive
logarithmic times, supplying the finite-rearrangement part of the source's
Lemma `continuity` in `Steklov_critical_lengths_leo_style.tex`.
The boundary dimension is `d = n - 1 ≥ 2`, and the index `k` is zero-based.

## Continuity of a fixed sample

Each labelled branch value is a quotient of continuous functions. At `t > 0`,
its denominator is nonzero: the Dirichlet denominator is a positive exponential
gap, and the Neumann denominator is a sum with positive dimension term.
Finite labelled order statistics therefore give continuity for every fixed sample.

## One sample works on an interval of times

The defining cutoff depends on time. Instead of trying to prove continuity
through that changing cutoff, fix `t₀ > 0` and use the cutoff at `t₀` for every
`t ≥ t₀`. The sample's `k`th value is always at most `k + d`.

Every omitted degree stays above this bound:

* For Dirichlet, the degree is already larger than `k + d`, by the cutoff
  estimate; its branch value lies above its degree plus `d - 1`.
* For Neumann, its value is above `k + d` at `t₀`, and its positive-degree
  branch is nondecreasing in time.

Finite order-statistic stability then identifies the ordered family with this
single finite sample for the whole interval `[t₀, ∞)`.

## Continuity at an arbitrary positive time

At a point `t > 0`, take `t₀ = t / 2`. In a neighborhood of `t`, all times
exceed `t₀`, so the ordered value agrees there with the same continuous finite
sample. This proves continuity on `(0, ∞)` without imposing any separation
between values or excluding crossings and multiplicities.
-/

@[expose] public section

namespace Steklov

open Finset Set Filter Topology

/-! ## Each labelled value and each fixed finite statistic is continuous -/

/-- A fixed labelled branch value is continuous on positive times.
Verify that both possible quotient denominators are nonzero, then apply
continuity of the elementary expressions in the selected branch. -/
lemma mixedValue_continuousOn {d : ℕ} (hd : 2 ≤ d) (i : MixedLabel d) :
    ContinuousOn (fun t => mixedValue d t i) (Ioi 0) := by
  intro t ht
  have htPositive : 0 < t := ht
  have hdReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hDegreeNonnegative : 0 ≤ (i.1 : ℝ) := Nat.cast_nonneg _
  have hDimensionPositive : 0 < (d : ℝ) - 1 := by linarith only [hdReal]
  have hRatePositive : 0 < 2 * (i.1 : ℝ) + ((d : ℝ) - 1) := by
    linarith only [hDegreeNonnegative, hDimensionPositive]
  have hExponentialAboveOne :
      1 < Real.exp ((2 * (i.1 : ℝ) + ((d : ℝ) - 1)) * t) :=
    Real.one_lt_exp_iff.mpr (mul_pos hRatePositive htPositive)
  have hDirichletDenominatorNonzero :
      Real.exp ((2 * (i.1 : ℝ) + ((d : ℝ) - 1)) * t) - 1 ≠ 0 :=
    (sub_pos.mpr hExponentialAboveOne).ne'
  have hNeumannDenominatorNonzero :
      (i.1 : ℝ) * Real.exp ((2 * (i.1 : ℝ) + ((d : ℝ) - 1)) * t) +
      (i.1 : ℝ) + ((d : ℝ) - 1) ≠ 0 := by positivity
  apply ContinuousAt.continuousWithinAt
  unfold mixedValue
  split
  · unfold dirichlet
    fun_prop (disch := assumption)
  · unfold neumann
    fun_prop (disch := assumption)

/-- Every fixed finite mixed sample has continuous order statistics on
positive times. Apply the finite-statistic continuity theorem to the labelled
branch functions. This includes the constant default at invalid finite ranks. -/
theorem sampleEigenvalue_continuousOn {d : ℕ} (hd : 2 ≤ d) (N k : ℕ) :
    ContinuousOn (sampleEigenvalue d N k) (Ioi 0) := by
  exact finiteEigenvalue_continuousOn _ _ (fun i t => mixedValue d t i)
    (fun i => mixedValue_continuousOn hd i)

/-! ## Stable finite representations from uniform bounds on omitted labels -/

/-- A sample with `N > k` represents the full ordered value when every label
of degree at least `N` lies above the fixed upper bound `k + d`.

Enlarge it to contain the defining cutoff. The smaller sample's statistic
is at most `k + d`, so every added label is strictly above it. Apply finite
stability and identify the larger sample with the constructed ordered family. -/
lemma mixedEigenvalue_eq_sample_of_tail {d N k : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht : 0 < t) (hkN : k < N)
    (htail : ∀ i : MixedLabel d, N ≤ i.1 → (k : ℝ) + d < mixedValue d t i) :
    mixedEigenvalue d k t = sampleEigenvalue d N k t := by
  classical
  let largerTruncation := max N (degreeCutoff d (k + 1) t)
  rw [mixedEigenvalue_eq_sample (N := largerTruncation) hd ht (le_max_right _ _)]
  have hRankValid := hkN.trans_le (mixedSample_card_ge (show 1 ≤ d by omega))
  have hStatisticUpper := sampleEigenvalue_upper hd hkN ht
  apply finiteEigenvalue_stable hRankValid (mixedSample_mono d (le_max_left _ _)) (mixedValue d t)
  intro i hi hOutsideOriginalSample
  have hOmittedDegree : N ≤ i.1 := by
    by_contra hNotOmitted
    apply hOutsideOriginalSample
    exact mem_sigma.mpr ⟨mem_range.mpr (lt_of_not_ge hNotOmitted), mem_univ _⟩
  exact hStatisticUpper.trans_lt (htail i hOmittedDegree)

/-- The degree cutoff lies strictly above its real block level.
The positive level multiplied by `rootA > 1` is already larger than the level.
Its natural ceiling is at least that product, and the cutoff adds one more. -/
lemma cutoff_gt_level {d κ : ℕ} (hd : 2 ≤ d) (hκ : 1 ≤ κ) {t : ℝ} (ht : 0 < t) :
    (κ : ℝ) + d - 1 < (degreeCutoff d κ t : ℝ) := by
  have hdReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hκReal : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hLevelPositive : 0 < (κ : ℝ) + d - 1 := by linarith only [hdReal, hκReal]
  have hRootALower := (rootA_spec (mul_pos hLevelPositive ht)).1
  have hLevelBelowComparison : (κ : ℝ) + d - 1 <
      ((κ : ℝ) + d - 1) * rootA (((κ : ℝ) + d - 1) * t) := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hRootALower hLevelPositive
  have hCeilingBound :=
    Nat.le_ceil (((κ : ℝ) + d - 1) * rootA (((κ : ℝ) + d - 1) * t))
  have hLevelBelowCeiling := hLevelBelowComparison.trans_le hCeilingBound
  unfold degreeCutoff
  push_cast
  linarith only [hLevelBelowCeiling]

/-- The cutoff sample chosen at `t₀ > 0` computes the ordered value at
every later time `t ≥ t₀`.

Omitted Dirichlet labels stay high because their degrees exceed `k + d`
and their values exceed their limiting levels. Omitted positive-degree
Neumann labels are already high at `t₀` and increase with time. Apply the
criterion for a sufficient finite sample. -/
theorem mixedEigenvalue_fixed_sample {d k : ℕ} (hd : 2 ≤ d) {t₀ t : ℝ}
    (ht₀ : 0 < t₀) (htt₀ : t₀ ≤ t) :
    mixedEigenvalue d k t = sampleEigenvalue d (degreeCutoff d (k + 1) t₀) k t := by
  have ht : 0 < t := ht₀.trans_le htt₀
  apply mixedEigenvalue_eq_sample_of_tail hd ht (index_lt_degreeCutoff hd ht₀)
  intro i hi
  have hdReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hDimensionPositive : 0 < (d : ℝ) - 1 := by linarith only [hdReal]
  have hCutoffAboveLevel := cutoff_gt_level hd (show 1 ≤ k + 1 by omega) ht₀
  have hDegreeAboveCutoff : ((degreeCutoff d (k + 1) t₀ : ℕ) : ℝ) ≤ i.1 := by
    exact_mod_cast hi
  have hCutoffPositive : 1 ≤ degreeCutoff d (k + 1) t₀ := by
    unfold degreeCutoff
    omega
  have hDegreePositive : 0 < (i.1 : ℝ) := by exact_mod_cast (show 0 < i.1 by omega)
  unfold mixedValue
  split
  · have hDirichletAboveLimit :=
      dirichlet_gt_limit hDimensionPositive (Nat.cast_nonneg i.1) ht
    push_cast at hCutoffAboveLevel
    linarith only [hDirichletAboveLimit, hCutoffAboveLevel,
      hDegreeAboveCutoff, hDimensionPositive]
  · have hValueAtStart := mixedValue_gt_cutoff hd (show 1 ≤ k + 1 by omega) ht₀ i hi
    have hNeumannTimeOrder :=
      (neumann_strictMono hDimensionPositive hDegreePositive).monotoneOn ht₀ ht htt₀
    unfold mixedValue at hValueAtStart
    split at hValueAtStart
    · contradiction
    · push_cast at hValueAtStart
      linarith only [hValueAtStart, hNeumannTimeOrder]

/-! ## Local finite reduction proves continuity -/

/-- Each ordered value of the explicit mixed family is continuous on positive
times. Near a time `t > 0`, the fixed sample chosen at `t / 2` computes it.
That sample's statistic is continuous, and agreement in a neighborhood transfers
continuity to the constructed ordered value, including at crossings. -/
theorem mixedEigenvalue_continuousOn {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    ContinuousOn (mixedEigenvalue d k) (Ioi 0) := by
  intro t ht
  have htPositive : 0 < t := ht
  have hHalfPositive : 0 < t / 2 := by linarith only [htPositive]
  let N := degreeCutoff d (k + 1) (t / 2)
  have hFiniteSampleContinuousAt : ContinuousAt (sampleEigenvalue d N k) t :=
    (sampleEigenvalue_continuousOn hd N k t ht).continuousAt (Ioi_mem_nhds ht)
  -- The whole neighborhood above t/2 uses this same sample, not a changing cutoff.
  have hLocalEquality : mixedEigenvalue d k =ᶠ[𝓝 t] sampleEigenvalue d N k := by
    filter_upwards [eventually_gt_nhds (show t / 2 < t by linarith only [htPositive])]
      with u hu
    exact mixedEigenvalue_fixed_sample hd hHalfPositive hu.le
  have hPointEquality : mixedEigenvalue d k t = sampleEigenvalue d N k t :=
    mixedEigenvalue_fixed_sample hd hHalfPositive (by linarith only [htPositive])
  apply ContinuousAt.continuousWithinAt
  change Tendsto (mixedEigenvalue d k) (𝓝 t) (𝓝 (mixedEigenvalue d k t))
  rw [hPointEquality]
  exact hFiniteSampleContinuousAt.congr' hLocalEquality.symm

end Steklov
