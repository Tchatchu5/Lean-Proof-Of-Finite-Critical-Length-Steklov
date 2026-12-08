module

public import Steklov.Annulus
public import Steklov.Hyperbolic

/-!
# Bounding the degrees whose annulus values lie below a level

This file proves the degree bounds in Lemma `localisation` of
`Steklov_critical_lengths_leo_style.tex`, using the explicit annulus expressions.
The bounds are later used to estimate how many values lie below a chosen level.

## Parameters and comparison roots

* `α = n - 2 > 0` is the dimension parameter.
* `Λ > α` is the level; the source takes `Λ = κ + α` for a positive degree `κ`.
* `s > 0` determines the test time `t = s / Λ` and length `L = 2 * (exp t - 1)`.
* `x` is a real degree: `x ≥ 0` for the Dirichlet bound and `x > 0` for Neumann.
* `v` and `u` are positive roots with `cothProfile v = s` and `tanhProfile u = s`.
  In the source's notation they are `v = s * b(s)` and `u = s * a(s)`.

The theorems accept roots together with their equations. Their existence is
proved in `Roots.lean` and packaged as named functions in `RootFunctions.lean`.

## Proof outline

Put `p = x + α / 2` and `z = p * t`. The auxiliary expression
`shiftedCoth α x t = p * coth z - α / 2` relates both branches to the same
positive denominator:

* `dirichlet α x t = shiftedCoth α x t + α`;
* `neumann α x t = x * (x + α) / shiftedCoth α x t`.

For Dirichlet, the assumption that the branch is at most `Λ` gives
`cothProfile z = t * (dirichlet α x t - α / 2) < s`.
Strict increase of the profile then yields `z < v`.

For Neumann, clear the positive denominator and use
`x * (x + α) = p² - (α / 2)²`. The positive dimension correction gives
`p² < Λ * p * coth z`. Cancel positive `p` and rearrange to obtain
`tanhProfile z < s`, hence `z < u`.

Finally undo the positive scaling `z = p * s / Λ` to get
`x + α / 2 < Λ * (v / s)` or `x + α / 2 < Λ * (u / s)`.
-/

@[expose] public section

namespace Steklov

/-! ## A common hyperbolic expression for the two branches -/

/-- The auxiliary expression `(x + α / 2) * coth ((x + α / 2) * t) - α / 2`.

On the intended domain `α > 0`, `x ≥ 0`, `t > 0`, the argument of coth and
the resulting expression are positive. The following lemmas give its
exponential form and relate it to both explicit annulus branches. -/
noncomputable def shiftedCoth (α x t : ℝ) : ℝ :=
  (x + α / 2) * (Real.cosh ((x + α / 2) * t) /
    Real.sinh ((x + α / 2) * t)) - α / 2

/-- Rewrite the shifted coth expression as a quotient of exponential expressions.
Expand `cosh / sinh`, identify `2 * ((x + α / 2) * t)` with `(2x + α)t`,
and clear the denominator, which is positive on the intended domain. -/
lemma shiftedCoth_eq {α x t : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (ht : 0 < t) :
    shiftedCoth α x t = (x * Real.exp ((2 * x + α) * t) + x + α) /
      (Real.exp ((2 * x + α) * t) - 1) := by
  have hArgumentPositive : 0 < (x + α / 2) * t :=
    mul_pos (by linarith only [hx, hα]) ht
  have hExponentIdentity : 2 * ((x + α / 2) * t) = (2 * x + α) * t := by ring
  have hExponentialAboveOne : 1 < Real.exp ((2 * x + α) * t) :=
    Real.one_lt_exp_iff.mpr (mul_pos (by linarith only [hx, hα]) ht)
  have hDenominatorNonzero : Real.exp ((2 * x + α) * t) - 1 ≠ 0 :=
    (sub_pos.mpr hExponentialAboveOne).ne'
  unfold shiftedCoth
  rw [cosh_div_sinh_eq_exp hArgumentPositive, hExponentIdentity]
  -- Name the exponential factor W so the remaining calculation is rational algebra.
  generalize Real.exp ((2 * x + α) * t) = W at *
  field_simp [hDenominatorNonzero]
  ring

/-- The shifted coth expression is positive when `α > 0`, `x ≥ 0`, and `t > 0`.
Its exponential form has a positive numerator and denominator. This fact
justifies clearing the Neumann denominator in the localization proof. -/
lemma shiftedCoth_pos {α x t : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (ht : 0 < t) :
    0 < shiftedCoth α x t := by
  rw [shiftedCoth_eq hα hx ht]
  have hExponentialAboveOne : 1 < Real.exp ((2 * x + α) * t) :=
    Real.one_lt_exp_iff.mpr (mul_pos (by linarith only [hx, hα]) ht)
  have hNumeratorPositive : 0 < x * Real.exp ((2 * x + α) * t) + x + α := by
    positivity
  exact div_pos hNumeratorPositive (sub_pos.mpr hExponentialAboveOne)

/-- The Dirichlet branch equals the shifted coth expression plus `α`.
Equivalently, it is `(x + α / 2) * coth ((x + α / 2) * t) + α / 2`.
The proof checks the rational identity after clearing the nonzero denominator. -/
lemma dirichlet_eq_shiftedCoth {α x t : ℝ} (hα : 0 < α) (hx : 0 ≤ x)
    (ht : 0 < t) : dirichlet α x t = shiftedCoth α x t + α := by
  rw [shiftedCoth_eq hα hx ht]
  have hExponentialAboveOne : 1 < Real.exp ((2 * x + α) * t) :=
    Real.one_lt_exp_iff.mpr (mul_pos (by linarith only [hx, hα]) ht)
  have hDenominatorNonzero : Real.exp ((2 * x + α) * t) - 1 ≠ 0 :=
    (sub_pos.mpr hExponentialAboveOne).ne'
  unfold dirichlet
  generalize Real.exp ((2 * x + α) * t) = W at *
  field_simp [hDenominatorNonzero]
  ring

/-- The Neumann branch is `x * (x + α)` divided by the shifted coth expression.
Substituting its exponential form reduces the identity to division by a quotient.
On the intended domain, the denominator is positive by `shiftedCoth_pos`. -/
lemma neumann_eq_div_shiftedCoth {α x t : ℝ} (hα : 0 < α) (hx : 0 ≤ x)
    (ht : 0 < t) : neumann α x t = x * (x + α) / shiftedCoth α x t := by
  rw [shiftedCoth_eq hα hx ht]
  unfold neumann
  rw [div_div_eq_mul_div]

/-! ## Localize the Dirichlet degrees using the coth root -/

/-- If a Dirichlet value at test time `s / Λ` is at most `Λ`, its shifted
degree lies strictly below `Λ * (v / s)`, where `cothProfile v = s`.

The positive dimension term gives a strict profile inequality even though the
assumed bound on the branch is weak. Monotonicity compares the profile argument
with `v`, and clearing the positive scaling gives the stated degree bound. -/
theorem dirichlet_localization {α Λ s x v : ℝ}
    (hα : 0 < α) (hΛ : α < Λ) (hs : 0 < s) (hx : 0 ≤ x) (hv : 0 < v)
    (hroot : cothProfile v = s)
    (hle : dirichlet α x (s / Λ) ≤ Λ) :
    x + α / 2 < Λ * (v / s) := by
  have hLevelPositive : 0 < Λ := hα.trans hΛ
  have hTimePositive : 0 < s / Λ := div_pos hs hLevelPositive
  let z : ℝ := (x + α / 2) * (s / Λ)
  have hShiftedDegreePositive : 0 < x + α / 2 := by linarith only [hx, hα]
  have hArgumentPositive : 0 < z := mul_pos hShiftedDegreePositive hTimePositive
  have hDirichletRepresentation := dirichlet_eq_shiftedCoth hα hx hTimePositive
  have hProfileIdentity :
      cothProfile z = (s / Λ) * (dirichlet α x (s / Λ) - α / 2) := by
    rw [hDirichletRepresentation]
    dsimp [cothProfile, shiftedCoth, z]
    ring
  -- Subtracting the positive dimension shift makes the profile bound strict.
  have hProfileBelowLevel : cothProfile z < s := by
    rw [hProfileIdentity]
    calc
      (s / Λ) * (dirichlet α x (s / Λ) - α / 2) <
          (s / Λ) * dirichlet α x (s / Λ) :=
        mul_lt_mul_of_pos_left (sub_lt_self _ (by positivity)) hTimePositive
      _ ≤ (s / Λ) * Λ := mul_le_mul_of_nonneg_left hle hTimePositive.le
      _ = s := div_mul_cancel₀ _ hLevelPositive.ne'
  -- If z were at least v, the increasing profile would have value at least s.
  have hArgumentBelowRoot : z < v := by
    by_contra hNotBelow
    have hProfileOrder := cothProfile_strictMono.monotoneOn hv hArgumentPositive
      (le_of_not_gt hNotBelow)
    rw [hroot] at hProfileOrder
    linarith only [hProfileOrder, hProfileBelowLevel]
  -- Undo z = (x + α/2) * s/Λ, preserving order since s and Λ are positive.
  dsimp [z] at hArgumentBelowRoot
  rw [← mul_div_assoc, lt_div_iff₀ hs]
  have hUnscaledBound := (div_lt_iff₀ hLevelPositive).mp
    (show (x + α / 2) * s / Λ < v by
      simpa only [mul_div_assoc] using hArgumentBelowRoot)
  nlinarith only [hUnscaledBound]

/-! ## Localize the positive Neumann degrees using the tanh root -/

/-- If a positive-degree Neumann value at test time `s / Λ` is at most `Λ`,
its shifted degree lies strictly below `Λ * (u / s)`, where `tanhProfile u = s`.

Clear the positive shifted coth denominator. The identity
`x * (x + α) = (x + α / 2)^2 - (α / 2)^2` and the positive correction
`(α / 2) * (Λ - α / 2)` give a strict comparison with the coth quotient.
Rearranging yields `tanhProfile z < s` for `z = (x + α / 2) * s / Λ`;
profile monotonicity then gives the degree bound. -/
theorem neumann_localization {α Λ s x u : ℝ}
    (hα : 0 < α) (hΛ : α < Λ) (hs : 0 < s) (hx : 0 < x) (hu : 0 < u)
    (hroot : tanhProfile u = s)
    (hle : neumann α x (s / Λ) ≤ Λ) :
    x + α / 2 < Λ * (u / s) := by
  have hLevelPositive : 0 < Λ := hα.trans hΛ
  have hTimePositive : 0 < s / Λ := div_pos hs hLevelPositive
  let z : ℝ := (x + α / 2) * (s / Λ)
  have hShiftedDegreePositive : 0 < x + α / 2 := by linarith only [hx, hα]
  have hArgumentPositive : 0 < z := mul_pos hShiftedDegreePositive hTimePositive
  -- Positivity permits clearing the denominator in the assumed Neumann bound.
  have hShiftedCothPositive := shiftedCoth_pos hα hx.le hTimePositive
  rw [neumann_eq_div_shiftedCoth hα hx.le hTimePositive,
    div_le_iff₀ hShiftedCothPositive] at hle
  have hDimensionCorrectionPositive : 0 < α * (Λ - α / 2) :=
    mul_pos hα (by linarith only [hα, hΛ])
  have hSquareComparison : (x + α / 2) ^ 2 <
      Λ * ((x + α / 2) * (Real.cosh z / Real.sinh z)) := by
    dsimp [shiftedCoth, z] at hle ⊢
    nlinarith only [hle, hDimensionCorrectionPositive]
  -- Cancel the positive shifted degree, then clear the positive sinh denominator.
  have hCothComparison : x + α / 2 < Λ * (Real.cosh z / Real.sinh z) := by
    apply (mul_lt_mul_iff_left₀ hShiftedDegreePositive).mp
    nlinarith only [hSquareComparison]
  have hSinhPositive : 0 < Real.sinh z := Real.sinh_pos_iff.mpr hArgumentPositive
  have hCoshPositive : 0 < Real.cosh z := Real.cosh_pos z
  have hSinhComparison := (lt_div_iff₀ hSinhPositive).mp
    (show x + α / 2 < Λ * Real.cosh z / Real.sinh z by
      simpa only [mul_div_assoc] using hCothComparison)
  -- Multiply by the positive test time to put the inequality in profile form.
  have hProfileBelowLevel : tanhProfile z < s := by
    unfold tanhProfile
    apply (div_lt_iff₀ hCoshPositive).mpr
    calc
      z * Real.sinh z = (s / Λ) * ((x + α / 2) * Real.sinh z) := by
        dsimp [z]
        ring
      _ < (s / Λ) * (Λ * Real.cosh z) :=
        mul_lt_mul_of_pos_left hSinhComparison hTimePositive
      _ = s * Real.cosh z := by
        rw [← mul_assoc, div_mul_cancel₀ _ hLevelPositive.ne']
  -- Compare positive arguments of the increasing tanh profile.
  have hArgumentBelowRoot : z < u := by
    by_contra hNotBelow
    have hProfileOrder := tanhProfile_strictMono.monotoneOn hu hArgumentPositive
      (le_of_not_gt hNotBelow)
    rw [hroot] at hProfileOrder
    linarith only [hProfileOrder, hProfileBelowLevel]
  -- Undo the scaling by the positive parameter s and level Λ.
  dsimp [z] at hArgumentBelowRoot
  rw [← mul_div_assoc, lt_div_iff₀ hs]
  have hUnscaledBound := (div_lt_iff₀ hLevelPositive).mp
    (show (x + α / 2) * s / Λ < u by
      simpa only [mul_div_assoc] using hArgumentBelowRoot)
  nlinarith only [hUnscaledBound]

end Steklov
