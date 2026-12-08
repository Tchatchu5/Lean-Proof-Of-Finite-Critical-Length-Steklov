module

public import Steklov.SpectralCount

/-!
# Finiteness and stabilization of the full mixed count

`SpectralCount.lean` bounds the multiplicity-weighted count through any finite
degree truncation. This file proves that a sufficiently large truncation
includes every value at or below the block level `Λ = κ + d - 1`. Thus the
finite count becomes a well-defined full count of the explicit mixed family.

Here `d = n - 1 ≥ 2` is the boundary dimension, `κ ≥ 1` is a block degree,
and `t > 0` is any logarithmic radius. Put `s = Λ * t > 0`.

## Bounding all contributing degrees

The Neumann comparison factor satisfies `rootA s > 1`. Both branches have
their contributing degrees strictly below `Λ * rootA s`:

* A Dirichlet value at most `Λ` has `j + d - 1 < Λ`, by the gap inequality
  from `Annulus.lean`. Consequently `j < Λ < Λ * rootA s`.
* For a positive-degree Neumann value at most `Λ`, localization gives
  `j + (d - 1)/2 < Λ * rootA s`. Removing the positive shift bounds `j`.

Round this real bound up to a natural number and add one to define
`degreeCutoff`. Every contributing degree is strictly below this cutoff.
Using only `rootA` makes the cutoff available for every `s > 0`, including
the range where the positive Dirichlet comparison root is unavailable.

## Stabilization and the test-time deficit

For any predicate whose satisfying indices are all below a cutoff `C`,
filtering `range N` is the same as filtering `range C` whenever `C ≤ N`.
Apply this fact to each branch's contributing-degree predicate. The weighted
sums therefore agree, proving that `fullAnnulusCount` is independent of any
larger truncation.

This supplies finiteness at the block levels for the count introduced in the
source near Lemma `counting` of `Steklov_critical_lengths_leo_style.tex`, using
the explicit expressions. The final theorem specializes the uniform deficit
from `SpectralCount.lean` to the cutoff defining the full count.
-/

@[expose] public section

namespace Steklov

open Finset

/-! ## A finite cutoff for every contributing degree -/

/-- A natural-number cutoff containing all degrees contributing at or below
the block level `Λ = κ + d - 1`, on the domain `d ≥ 2`, `κ ≥ 1`, `t > 0`.

The real bound is `Λ * rootA (Λ * t)`. The notation `⌈...⌉₊` takes its
natural-number ceiling; the extra one leaves a margin for the strict cutoff.
The definition is total, and the next lemma proves its intended property. -/
noncomputable def degreeCutoff (d κ : ℕ) (t : ℝ) : ℕ :=
  ⌈((κ : ℝ) + d - 1) * rootA (((κ : ℝ) + d - 1) * t)⌉₊ + 1

/-- Any degree whose Dirichlet value or positive-degree Neumann value is at
most the block level lies strictly below `degreeCutoff d κ t`.

First bound the degree by `Λ * rootA (Λ * t)`, using the Dirichlet gap
inequality or Neumann localization. Compare that bound with its natural-number
ceiling and then with the cutoff one unit above the ceiling. -/
lemma contributing_degree_lt_cutoff {d κ j : ℕ} {t : ℝ}
    (hd : 2 ≤ d) (hκ : 1 ≤ κ) (ht : 0 < t)
    (hj : dirichlet ((d : ℝ) - 1) j t ≤ (κ : ℝ) + d - 1 ∨
      (0 < j ∧ neumann ((d : ℝ) - 1) j t ≤ (κ : ℝ) + d - 1)) :
    j < degreeCutoff d κ t := by
  let α : ℝ := (d : ℝ) - 1
  let Λ : ℝ := (κ : ℝ) + d - 1
  have hdReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hκReal : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hDimensionPositive : 0 < α := by
    dsimp [α]
    linarith only [hdReal]
  have hLevelAboveDimension : α < Λ := by
    dsimp [α, Λ]
    linarith only [hκReal]
  have hLevelPositive : 0 < Λ := hDimensionPositive.trans hLevelAboveDimension
  have hParameterPositive : 0 < Λ * t := mul_pos hLevelPositive ht
  obtain ⟨hRootALower, hRootAEquation⟩ := rootA_spec hParameterPositive
  have hRootAPositive : 0 < rootA (Λ * t) := by linarith only [hRootALower]
  have hRealDegreeBound : (j : ℝ) < Λ * rootA (Λ * t) := by
    rcases hj with hDirichletBound | ⟨hjPositive, hNeumannBound⟩
    -- Dirichlet already lies above its limiting level j + α.
    · have hAboveLimit := dirichlet_gt_limit hDimensionPositive (Nat.cast_nonneg j) ht
      change dirichlet α (j : ℝ) t ≤ Λ at hDirichletBound
      have hDegreeBelowLevel : (j : ℝ) < Λ := by
        linarith only [hAboveLimit, hDirichletBound, hDimensionPositive]
      have hLevelBelowComparison : Λ < Λ * rootA (Λ * t) := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left hRootALower hLevelPositive
      exact hDegreeBelowLevel.trans hLevelBelowComparison
    -- Rewrite t as s/Λ with s = Λ*t to apply Neumann localization.
    · have hjPositiveReal : 0 < (j : ℝ) := by exact_mod_cast hjPositive
      have hTimeIdentity : (Λ * t) / Λ = t := mul_div_cancel_left₀ t hLevelPositive.ne'
      change neumann α (j : ℝ) t ≤ Λ at hNeumannBound
      rw [← hTimeIdentity] at hNeumannBound
      have hLocalization := neumann_localization hDimensionPositive hLevelAboveDimension
        hParameterPositive hjPositiveReal (mul_pos hParameterPositive hRootAPositive)
        hRootAEquation hNeumannBound
      rw [mul_div_cancel_left₀ _ hParameterPositive.ne'] at hLocalization
      linarith only [hLocalization, hDimensionPositive]
  -- Turn the real degree bound into a bound by a finite natural-number cutoff.
  have hCeilingBound : Λ * rootA (Λ * t) ≤ (⌈Λ * rootA (Λ * t)⌉₊ : ℝ) := Nat.le_ceil _
  have hDegreeBelowCeiling : j < ⌈Λ * rootA (Λ * t)⌉₊ := by
    exact_mod_cast hRealDegreeBound.trans_le hCeilingBound
  exact hDegreeBelowCeiling.trans (Nat.lt_succ_self _)

/-! ## Filtering stabilizes beyond a cutoff -/

/-- If every index satisfying `P` lies below `C`, filtering any prefix of
length `N ≥ C` gives exactly the same finite set as filtering `range C`.

For the forward inclusion, use the bound on satisfying indices. For the
reverse inclusion, use `C ≤ N`. The predicate itself is unchanged. -/
lemma filter_range_stable (P : ℕ → Prop) [DecidablePred P] {C N : ℕ}
    (hbound : ∀ j, P j → j < C) (hN : C ≤ N) :
    (range N).filter P = (range C).filter P := by
  ext j
  simp only [mem_filter, mem_range]
  constructor
  · intro hInLargerPrefix
    exact ⟨hbound j hInLargerPrefix.2, hInLargerPrefix.2⟩
  · intro hInCutoffPrefix
    exact ⟨hInCutoffPrefix.1.trans_le hN, hInCutoffPrefix.2⟩

/-- The full multiplicity-weighted count at the block level `κ + d - 1`.

Evaluate the truncated count at `degreeCutoff`, which contains every
contributing degree on the intended domain. The next theorem proves that
any larger degree truncation gives this same count. -/
noncomputable def fullAnnulusCount (d κ : ℕ) (t : ℝ) : ℕ :=
  annulusCount d (degreeCutoff d κ t) t ((κ : ℝ) + d - 1)

/-- Once `N` reaches the explicit cutoff, `annulusCount` equals the full count
at the block level.

Apply the contributing-degree bound to each branch separately, then use
`filter_range_stable` to identify their filtered degree sets. Equality of
these sets gives equality of the two multiplicity-weighted sums. -/
theorem annulusCount_stabilizes {d κ N : ℕ} {t : ℝ}
    (hd : 2 ≤ d) (hκ : 1 ≤ κ) (ht : 0 < t) (hN : degreeCutoff d κ t ≤ N) :
    annulusCount d N t ((κ : ℝ) + d - 1) = fullAnnulusCount d κ t := by
  classical
  unfold fullAnnulusCount annulusCount
  -- The Dirichlet predicate has no contributing degree beyond the cutoff.
  rw [filter_range_stable _ (fun j hj =>
      contributing_degree_lt_cutoff hd hκ ht (Or.inl hj)) hN]
  -- The same bound applies to the positive-degree Neumann predicate.
  rw [filter_range_stable _ (fun j hj =>
      contributing_degree_lt_cutoff hd hκ ht (Or.inr hj)) hN]

/-- At the test time `((d + 2) / 2) / (κ + d - 1)`, every degree at or above
`testCountThreshold d` has full count strictly below its block's first index.

The preceding file's deficit holds for every truncation. Specialize it to
the cutoff used to define `fullAnnulusCount`; stabilization proves that no
contributing degree is omitted by this choice. -/
theorem fullAnnulusCount_test_deficit {d κ : ℕ} (hd : 2 ≤ d)
    (hκ : testCountThreshold d ≤ κ) :
    fullAnnulusCount d κ ((((d : ℝ) + 2) / 2) / ((κ : ℝ) + d - 1)) <
      2 * cumulative d (κ - 1) := by
  exact (testCountThreshold_spec hd).2 κ hκ _

end Steklov
