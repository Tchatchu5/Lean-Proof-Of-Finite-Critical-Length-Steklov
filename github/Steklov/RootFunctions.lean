module

public import Steklov.Roots
public import Steklov.Hyperbolic

/-!
# The comparison functions and their power deficit

This file defines the functions `a(s)` and `b(s)` from the source as `rootA s`
and `rootB s`. On their respective domains, they satisfy

* `a(s) * tanh (s * a(s)) = 1`, with `a(s) > 1`, for `s > 0`;
* `b(s) * coth (s * b(s)) = 1`, with `0 < b(s) < 1`, for `s > 1`.

Here `s` is the positive comparison parameter. The constructions in `Roots.lean`
give rescaled roots `u = s * a(s)` and `v = s * b(s)`. We choose one such root
and divide it by `s`. Strict increase of the profiles from `Hyperbolic.lean`
then proves uniqueness, so the choice does not affect the resulting value.
Outside the stated domains, the definitions return zero; no root equation is
asserted there.

## Proof outline

First transfer the interval bounds and equations of the chosen roots to the
normalized functions. Express the equations both in terms of profiles and in
the source's tanh/coth notation. Then use injectivity of the strictly increasing
profiles to prove uniqueness of positive solutions.

Finally prove Lemma `a b` of `Steklov_critical_lengths_leo_style.tex`: for an
integer `d ≥ 1`, the cutoff `cothProfile (d / 2) ≤ s` implies
`rootA s ^ d + rootB s ^ d < 2`. In the application, `d = n - 1`.
The cutoff first gives `s > 1`, so both positive roots are available. Since
`cothProfile (s * rootB s) = s`, strict increase of that profile also gives
`d / 2 ≤ s * rootB s`. This verifies the hypothesis of the power comparison
from `PowerGap.lean`.

The last theorem specializes to `s = (d + 2) / 2`, using
`cothProfile x < x + 1` for `x > 0` to check the cutoff.
-/

@[expose] public section

namespace Steklov

/-! ## Definitions and specifications of the chosen roots -/

/-- The source's comparison factor `a(s)`, extended by zero for `s ≤ 0`.

For `s > 0`, choose the root `u` in `(s, s + 1)` constructed in `Roots.lean`
and set `a(s) = u / s`. The definition is `noncomputable` because it selects
a root from an existence proof rather than specifying a numerical algorithm.
The theorems below establish its equation and uniqueness. -/
noncomputable def rootA (s : ℝ) : ℝ :=
  if hs : 0 < s then Classical.choose (exists_neumann_root hs) / s else 0

/-- The source's comparison factor `b(s)`, extended by zero for `s ≤ 1`.

For `s > 1`, choose the root `v` in `(s - 1, s)` constructed in `Roots.lean`
and set `b(s) = v / s`. The zero extension agrees with the source's convention
on `0 < s ≤ 1`. The positive-root equation is asserted only for `s > 1`. -/
noncomputable def rootB (s : ℝ) : ℝ :=
  if hs : 1 < s then Classical.choose (exists_dirichlet_root hs) / s else 0

/-- For `s > 0`, the factor `rootA s` is greater than one and its rescaled
argument solves `tanhProfile (s * rootA s) = s`.

The bound follows from `u > s`; multiplying `u / s` by positive `s` recovers
the chosen root and its exponential equation. -/
theorem rootA_spec {s : ℝ} (hs : 0 < s) :
    1 < rootA s ∧ tanhProfile (s * rootA s) = s := by
  -- Extract the lower bound and equation for the root selected by rootA.
  obtain ⟨hLowerBound, _, hRootEquation⟩ := Classical.choose_spec (exists_neumann_root hs)
  dsimp [rootA]
  rw [dite_eq_left hs]
  constructor
  · apply (lt_div_iff₀ hs).mpr
    simpa using hLowerBound
  -- Cancel the normalization, then translate the exponential formula to a profile.
  · rw [show s * (Classical.choose (exists_neumann_root hs) / s) =
        Classical.choose (exists_neumann_root hs) by
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hs.ne']]
    rw [tanhProfile_eq_exp]
    exact hRootEquation.symm

/-- For `s > 1`, the factor `rootB s` lies in `(0, 1)` and its rescaled
argument solves `cothProfile (s * rootB s) = s`.

The interval `s - 1 < v < s` gives positivity and the upper bound after
division by `s`. Positivity of `v` also justifies the coth profile identity. -/
theorem rootB_spec {s : ℝ} (hs : 1 < s) :
    0 < rootB s ∧ rootB s < 1 ∧ cothProfile (s * rootB s) = s := by
  have hsPositive : 0 < s := by linarith only [hs]
  obtain ⟨hLowerBound, hUpperBound, hRootEquation⟩ :=
    Classical.choose_spec (exists_dirichlet_root hs)
  have hChosenRootPositive : 0 < Classical.choose (exists_dirichlet_root hs) := by
    linarith only [hs, hLowerBound]
  dsimp [rootB]
  rw [dite_eq_left hs]
  refine ⟨div_pos hChosenRootPositive hsPositive, (div_lt_one hsPositive).mpr hUpperBound, ?_⟩
  -- Multiplying the normalized root by s recovers the original root v.
  rw [show s * (Classical.choose (exists_dirichlet_root hs) / s) =
      Classical.choose (exists_dirichlet_root hs) by
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hsPositive.ne']]
  rw [cothProfile_eq_exp hChosenRootPositive]
  exact hRootEquation.symm

/-- The extension of `rootB` is zero when `s ≤ 1`.
The `[simp]` attribute makes this convention available to simplification. -/
@[simp] theorem rootB_eq_zero {s : ℝ} (hs : s ≤ 1) : rootB s = 0 := by
  simp [rootB, not_lt.mpr hs]

/-! ## Equations in the notation of the source -/

/-- For `s > 0`, the chosen Neumann factor satisfies the source's equation
`a(s) * tanh (s * a(s)) = 1`.
Multiply by the nonzero parameter `s` to use the profile specification. -/
theorem rootA_equation {s : ℝ} (hs : 0 < s) :
    rootA s * Real.tanh (s * rootA s) = 1 := by
  apply mul_left_cancel₀ hs.ne'
  calc
    s * (rootA s * Real.tanh (s * rootA s)) = tanhProfile (s * rootA s) := by
      rw [Real.tanh_eq_sinh_div_cosh, tanhProfile]
      ring
    _ = s * 1 := by rw [(rootA_spec hs).2, mul_one]

/-- For `s > 1`, the chosen Dirichlet factor satisfies the source's equation
`b(s) * coth (s * b(s)) = 1`, with coth written as `cosh / sinh`.
As for `rootA`, multiplication by nonzero `s` reduces this to the profile equation. -/
theorem rootB_equation {s : ℝ} (hs : 1 < s) :
    rootB s * (Real.cosh (s * rootB s) / Real.sinh (s * rootB s)) = 1 := by
  have hsPositive : 0 < s := by linarith only [hs]
  apply mul_left_cancel₀ hsPositive.ne'
  calc
    s * (rootB s * (Real.cosh (s * rootB s) / Real.sinh (s * rootB s))) =
        cothProfile (s * rootB s) := by
      unfold cothProfile
      ring
    _ = s * 1 := by rw [(rootB_spec hs).2.2, mul_one]

/-! ## Uniqueness of the positive comparison factors -/

/-- Any positive factor whose rescaled argument solves the Neumann profile
equation equals `rootA s`.
Strict increase makes the profile injective on positive arguments. Thus the
rescaled arguments agree, and cancellation of `s` gives equality of the factors. -/
theorem rootA_unique {s a : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hroot : tanhProfile (s * a) = s) : a = rootA s := by
  obtain ⟨hChosenRootLower, hChosenRootEquation⟩ := rootA_spec hs
  have hChosenRootPositive : 0 < rootA s := by linarith only [hChosenRootLower]
  have hCandidateArgumentPositive : 0 < s * a := mul_pos hs ha
  have hChosenArgumentPositive : 0 < s * rootA s := mul_pos hs hChosenRootPositive
  -- Both positive arguments have the same profile value, namely s.
  have hProfileEquality : tanhProfile (s * a) = tanhProfile (s * rootA s) :=
    hroot.trans hChosenRootEquation.symm
  have hArgumentEquality : s * a = s * rootA s :=
    tanhProfile_strictMono.injOn hCandidateArgumentPositive hChosenArgumentPositive hProfileEquality
  exact mul_left_cancel₀ hs.ne' hArgumentEquality

/-- Any positive factor whose rescaled argument solves the Dirichlet profile
equation equals `rootB s`.
The proof uses injectivity of the coth profile on positive arguments and then
cancels the positive parameter `s`, just as for the Neumann factor. -/
theorem rootB_unique {s b : ℝ} (hs : 1 < s) (hb : 0 < b)
    (hroot : cothProfile (s * b) = s) : b = rootB s := by
  obtain ⟨hChosenRootPositive, _, hChosenRootEquation⟩ := rootB_spec hs
  have hsPositive : 0 < s := by linarith only [hs]
  have hCandidateArgumentPositive : 0 < s * b := mul_pos hsPositive hb
  have hChosenArgumentPositive : 0 < s * rootB s := mul_pos hsPositive hChosenRootPositive
  have hProfileEquality : cothProfile (s * b) = cothProfile (s * rootB s) :=
    hroot.trans hChosenRootEquation.symm
  have hArgumentEquality : s * b = s * rootB s :=
    cothProfile_strictMono.injOn hCandidateArgumentPositive hChosenArgumentPositive hProfileEquality
  exact mul_left_cancel₀ hsPositive.ne' hArgumentEquality

/-! ## The power deficit under the general cutoff and at the test parameter -/

/-- The source's Lemma `a b`: the two comparison factors have a strict power
deficit whenever `s ≥ (d / 2) * coth (d / 2)` and the integer `d` is positive.

Since `x * coth x > 1` for positive `x`, the cutoff implies `s > 1`.
The coth profile equation and strict increase then give `v = s * rootB s ≥ d / 2`.
Apply the exponential power comparison to `u = s * rootA s` and this `v`,
then cancel the normalization by `s`. -/
theorem root_power_sum_lt_two {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hcut : cothProfile ((d : ℝ) / 2) ≤ s) :
    rootA s ^ d + rootB s ^ d < 2 := by
  -- The cutoff places s in the domain where both comparison factors are positive.
  have hdPositive : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hHalfDegreePositive : 0 < (d : ℝ) / 2 := by positivity
  have hsAboveOne : 1 < s := (one_lt_cothProfile hHalfDegreePositive).trans_le hcut
  have hsPositive : 0 < s := by linarith only [hsAboveOne]
  obtain ⟨hRootALower, hRootAEquation⟩ := rootA_spec hsPositive
  obtain ⟨hRootBPositive, _, hRootBEquation⟩ := rootB_spec hsAboveOne
  have hNeumannArgumentPositive : 0 < s * rootA s :=
    mul_pos hsPositive (by linarith only [hRootALower])
  have hDirichletArgumentPositive : 0 < s * rootB s := mul_pos hsPositive hRootBPositive
  -- If v were below d/2, strict increase would contradict the assumed cutoff.
  have hDirichletCutoff : (d : ℝ) / 2 ≤ s * rootB s := by
    by_contra hBelowCutoff
    have hProfileOrder := cothProfile_strictMono hDirichletArgumentPositive
      hHalfDegreePositive (lt_of_not_ge hBelowCutoff)
    rw [hRootBEquation] at hProfileOrder
    linarith only [hProfileOrder, hcut]
  have hPowerCutoff : (d : ℝ) ≤ 2 * (s * rootB s) := by
    linarith only [hDirichletCutoff]
  -- Translate the two profile equations to the exponential equations in PowerGap.
  have hExponentialNeumann := hRootAEquation.symm.trans (tanhProfile_eq_exp _)
  have hExponentialDirichlet :=
    hRootBEquation.symm.trans (cothProfile_eq_exp hDirichletArgumentPositive)
  have hNormalizedDeficit := power_sum_lt_two_of_root_equations hd
    hNeumannArgumentPositive hDirichletArgumentPositive hsPositive hPowerCutoff
    hExponentialNeumann hExponentialDirichlet
  -- In that comparison, u/s and v/s simplify back to rootA s and rootB s.
  simpa only [mul_div_cancel_left₀ _ hsPositive.ne'] using hNormalizedDeficit

/-- The explicit test parameter `s = (d + 2) / 2` has a strict power deficit
for every integer `d ≥ 1`.
The bound `cothProfile (d / 2) < d / 2 + 1` verifies the general cutoff,
so the preceding theorem applies to the named comparison functions. -/
theorem root_power_sum_at_test {d : ℕ} (hd : 1 ≤ d) :
    rootA (((d : ℝ) + 2) / 2) ^ d + rootB (((d : ℝ) + 2) / 2) ^ d < 2 := by
  apply root_power_sum_lt_two hd
  have hdPositive : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hHalfDegreePositive : 0 < (d : ℝ) / 2 := by positivity
  have hProfileUpper := cothProfile_lt_add_one hHalfDegreePositive
  linarith only [hProfileUpper]

end Steklov
