module

public import Steklov.RootFunctions
public import Steklov.DegreeMonotonicity
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The actual continuous degrees at a block level

Fix a positive dimension shift `α = n - 2`, block degree `κ > 0`,
and time `t > 0`. The target level is `κ + α`.
This file constructs roots in the real degree variable of the mixed
branch expressions, the source's continuous degrees `x_N` and `x_D`.

The Neumann value at `κ` is below the target. A large enough test
degree has value above it, as follows from the existing localization
bound. Continuity gives a root above `κ`, and strict degree monotonicity
gives uniqueness.

The Dirichlet value at `κ` is above the target. A positive root below
`κ` exists exactly when the degree-zero value is strictly below the
target. The sufficient condition `κt > 1` gives this inequality using
`D(0,t) < 1/t + α`.

## Exact formula and ordering in time

Writing `c = α/2`, the Dirichlet root is exactly
`(κ + c) rootB ((κ + c)t) - c`. Normalize its coth-profile equation
and use uniqueness of the reference root. The required profile parameter
is greater than one as a consequence of the actual root equation.

Finally, increasing time moves the Neumann root strictly down and
the Dirichlet root strictly up. Compare time values at a fixed degree,
then use strict degree monotonicity to order the roots. These statements
are about roots of the explicit mixed expressions; `rootA` and `rootB`
are the separate hyperbolic reference roots used to compare them.
-/

@[expose] public section

namespace Steklov

open Set

/-- For `α, κ, t > 0`, there is a unique real degree `x > κ` with
Neumann value `κ + α`. Choose an upper test degree beyond the
localization bound, apply the intermediate value theorem, and use
strict degree monotonicity for uniqueness. -/
theorem exists_neumann_continuous_degree {α κ t : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (ht : 0 < t) :
    ∃! x : ℝ, κ < x ∧ neumann α x t = κ + α := by
  let Λ := κ + α
  let s := Λ * t
  have hLevelPositive : 0 < Λ := by
    dsimp [Λ]
    positivity
  have hParameterPositive : 0 < s := mul_pos hLevelPositive ht
  have hComparisonRootSpec := rootA_spec hParameterPositive
  have hComparisonRootPositive : 0 < rootA s := by linarith only [hComparisonRootSpec.1]
  let y := κ + Λ * rootA s + 1
  have hUpperDegreeAboveCenter : κ < y := by
    have hPositiveRootProduct := mul_pos hLevelPositive hComparisonRootPositive
    dsimp [y]
    linarith only [hPositiveRootProduct]
  have hUpperDegreePositive : 0 < y := hκ.trans hUpperDegreeAboveCenter
  -- A value still below the level would contradict localization at the chosen degree.
  have hRightValueAboveLevel : Λ < neumann α y t := by
    by_contra hRightValueNotAbove
    have hLocalizationHypothesis : neumann α y (s / Λ) ≤ Λ := by
      rw [show s / Λ = t by
        dsimp [s]
        field_simp]
      exact le_of_not_gt hRightValueNotAbove
    have hLevelAboveShift : α < Λ := by
      dsimp [Λ]
      linarith only [hκ]
    have hLocalizedDegree := neumann_localization hα hLevelAboveShift
      hParameterPositive hUpperDegreePositive (mul_pos hParameterPositive hComparisonRootPositive)
      hComparisonRootSpec.2 hLocalizationHypothesis
    rw [mul_div_cancel_left₀ _ hParameterPositive.ne'] at hLocalizedDegree
    dsimp [y] at hLocalizedDegree
    linarith
  have hLeftValueBelowLevel : neumann α κ t < Λ := neumann_lt_limit hα hκ.le ht
  -- Continuity supplies a root on the interval; the strict left inequality excludes `κ`.
  have hBranchContinuous : ContinuousOn (fun x => neumann α x t) (Icc κ y) := by
    intro x hx
    exact (neumann_hasDerivAt_degree hα (hκ.le.trans hx.1) ht).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hRootValue⟩ := intermediate_value_Icc hUpperDegreeAboveCenter.le
    hBranchContinuous ⟨hLeftValueBelowLevel.le, hRightValueAboveLevel.le⟩
  have hRootAboveCenter : κ < x := by
    rcases eq_or_lt_of_le hx.1 with h | h
    · subst x
      linarith
    · exact h
  refine ⟨x, ⟨hRootAboveCenter, hRootValue⟩, ?_⟩
  intro z hOtherRoot
  exact (neumann_strictMono_degree hα ht).injOn (hκ.trans hOtherRoot.1).le
    (hκ.trans hRootAboveCenter).le (hOtherRoot.2.trans hRootValue.symm)

/-- A positive Dirichlet root strictly below `κ` exists exactly when
the degree-zero value is below `κ + α`. Necessity follows from strict
degree increase; sufficiency uses continuity between zero and `κ`,
with strict endpoint inequalities excluding both endpoints. -/
theorem exists_dirichlet_continuous_degree_iff {α κ t : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (ht : 0 < t) :
    (∃ x : ℝ, 0 < x ∧ x < κ ∧ dirichlet α x t = κ + α) ↔
      dirichlet α 0 t < κ + α := by
  constructor
  · rintro ⟨x, hx, _, hRootValue⟩
    rw [← hRootValue]
    exact dirichlet_strictMono_degree hα ht (le_refl 0) hx.le hx
  · intro hZeroDegreeBelowLevel
    have hCenterValueAboveLevel := dirichlet_gt_limit hα hκ.le ht
    have hBranchContinuous : ContinuousOn (fun x => dirichlet α x t) (Icc 0 κ) := by
      apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · intro x hx
        have hExponentialAboveOne : 1 < Real.exp ((2 * x + α) * t) :=
          Real.one_lt_exp_iff.mpr (mul_pos (by linarith [hx.1]) ht)
        linarith
    obtain ⟨x, hx, hRootValue⟩ := intermediate_value_Icc hκ.le hBranchContinuous
      ⟨hZeroDegreeBelowLevel.le, hCenterValueAboveLevel.le⟩
    have hRootPositive : 0 < x := by
      rcases eq_or_lt_of_le hx.1 with h | h
      · subst x
        linarith
      · exact h
    have hRootBelowCenter : x < κ := by
      rcases eq_or_lt_of_le hx.2 with h | h
      · rw [h] at hRootValue
        linarith
      · exact h
    exact ⟨x, hRootPositive, hRootBelowCenter, hRootValue⟩

/-- If `κt > 1`, there is a unique Dirichlet continuous degree in `(0, κ)`.
The coth-profile estimate gives `D(0,t) < 1/t + α < κ + α`.
Apply the existence criterion and then strict degree monotonicity for uniqueness. -/
theorem exists_dirichlet_continuous_degree {α κ t : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (ht : 0 < t) (hκt : 1 < κ * t) :
    ∃! x : ℝ, 0 < x ∧ x < κ ∧ dirichlet α x t = κ + α := by
  have hProfileArgumentPositive : 0 < (α / 2) * t := by positivity
  have hCothUpperBound := cothProfile_lt_add_one hProfileArgumentPositive
  have hZeroDegreeFormula : dirichlet α 0 t = cothProfile ((α / 2) * t) / t + α / 2 := by
    rw [dirichlet_eq_shiftedCoth hα (le_refl 0) ht]
    dsimp [shiftedCoth, cothProfile]
    simp only [zero_add]
    field_simp [ht.ne', (Real.sinh_pos_iff.mpr hProfileArgumentPositive).ne']
    ring
  have hZeroDegreeUpperBound : dirichlet α 0 t < 1 / t + α := by
    rw [hZeroDegreeFormula]
    have hDividedProfileBound := (div_lt_div_of_pos_right hCothUpperBound ht)
    have hProfileBoundIdentity : ((α / 2) * t + 1) / t + α / 2 = 1 / t + α := by
      field_simp
      ring
    linarith only [hDividedProfileBound, hProfileBoundIdentity]
  have hReciprocalTimeBelowDegree : 1 / t < κ := (div_lt_iff₀ ht).mpr (by linarith)
  obtain ⟨x, hRootPositive, hRootBelowCenter, hRootValue⟩ :=
    (exists_dirichlet_continuous_degree_iff hα hκ ht).mpr (by linarith)
  refine ⟨x, ⟨hRootPositive, hRootBelowCenter, hRootValue⟩, ?_⟩
  intro z hOtherRoot
  exact (dirichlet_strictMono_degree hα ht).injOn hOtherRoot.1.le hRootPositive.le
    (hOtherRoot.2.2.trans hRootValue.symm)

/-- Any positive Dirichlet root has the exact centered formula
`x = (κ + α/2) rootB ((κ + α/2)t) - α/2`.
The root equation becomes a coth-profile equation for the normalized
degree. Its parameter is greater than one, so reference-root uniqueness applies. -/
theorem dirichlet_continuous_degree_exact {α κ t x : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (ht : 0 < t)
    (hx : 0 < x) (hroot : dirichlet α x t = κ + α) :
    x = (κ + α / 2) * rootB ((κ + α / 2) * t) - α / 2 := by
  let s := (κ + α / 2) * t
  have hProfileArgumentPositive : 0 < (x + α / 2) * t := mul_pos (by linarith) ht
  have hProfileEquation : cothProfile ((x + α / 2) * t) = s := by
    rw [dirichlet_eq_shiftedCoth hα hx.le ht] at hroot
    dsimp [shiftedCoth, cothProfile, s] at *
    linear_combination t * hroot
  have hParameterAboveOne : 1 < s := by
    rw [← hProfileEquation]
    exact one_lt_cothProfile hProfileArgumentPositive
  have hCenterPositive : 0 < κ + α / 2 := by positivity
  have hNormalizedDegreePositive : 0 < (x + α / 2) / (κ + α / 2) :=
    div_pos (by linarith) hCenterPositive
  have hNormalizedProfileEquation : cothProfile (s * ((x + α / 2) / (κ + α / 2))) = s := by
    convert hProfileEquation using 1
    congr 1
    dsimp [s]
    field_simp
  have hReferenceRootIdentity :=
    rootB_unique hParameterAboveOne hNormalizedDegreePositive hNormalizedProfileEquation
  apply (eq_sub_iff_add_eq).mpr
  rw [← hReferenceRootIdentity]
  field_simp

/-- Increasing time strictly decreases the Neumann continuous degree.
At the later root, the earlier-time branch value is below the level;
degree monotonicity forces that root below the earlier root.
This comparison later propagates an early-time count bound to smaller times. -/
theorem neumann_continuous_degree_time_order {α κ t u x y : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (ht : 0 < t) (htu : t < u)
    (hx : κ < x) (hy : κ < y)
    (hxt : neumann α x t = κ + α) (hyu : neumann α y u = κ + α) : y < x := by
  have hLaterRootPositive : 0 < y := hκ.trans hy
  have hTimeComparison := neumann_strictMono hα hLaterRootPositive ht (ht.trans htu) htu
  rw [hyu] at hTimeComparison
  by_contra hRootsNotOrdered
  have hDegreeComparison := (neumann_strictMono_degree hα ht).monotoneOn
    (hκ.trans hx).le hLaterRootPositive.le (le_of_not_gt hRootsNotOrdered)
  rw [hxt] at hDegreeComparison
  linarith only [hTimeComparison, hDegreeComparison]

/-- Increasing time strictly increases a positive Dirichlet continuous
degree whenever the two roots exist. Time decrease of the branch value,
together with degree increase, forces the later root above the earlier one. -/
theorem dirichlet_continuous_degree_time_order {α κ t u x y : ℝ}
    (hα : 0 < α) (ht : 0 < t) (htu : t < u) (hx : 0 < x) (hy : 0 < y)
    (hxt : dirichlet α x t = κ + α) (hyu : dirichlet α y u = κ + α) : x < y := by
  have hTimeComparison := dirichlet_strictAnti hα hx.le ht (ht.trans htu) htu
  rw [hxt] at hTimeComparison
  by_contra hRootsNotOrdered
  have hDegreeComparison := (dirichlet_strictMono_degree hα (ht.trans htu)).monotoneOn
    hy.le hx.le (le_of_not_gt hRootsNotOrdered)
  rw [hyu] at hDegreeComparison
  linarith only [hTimeComparison, hDegreeComparison]

end Steklov
