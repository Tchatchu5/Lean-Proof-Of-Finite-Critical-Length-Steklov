module

public import Steklov.MultiplicityNormalization
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Uniform growth control for the multiplicity polynomial

For `d = n - 1 ≥ 2`, the polynomial `P` is a product of `d` affine
factors with nonnegative shifts, up to a positive constant. For
`0 < l ≤ u`, each shifted factor satisfies
`u + c ≤ (u/l)(l + c)` when `c ≥ 0`.

Multiplying the factor comparisons gives `P(u) ≤ (u/l)^d P(l)`.
The elementary estimate `1 + z ≤ exp z` then gives
`P(u) ≤ exp (d(u - l)/l) P(l)`.

In particular, if the explicit relative increment `d(u - l)/l` is
at most `log 2`, then `P(u) ≤ 2P(l)`. This finite condition is used
later to compare polynomial values on the short intervals in Taylor's
theorem. All three results hold for real positive endpoints; they do
not themselves assume any asymptotic growth regime.
-/

@[expose] public section

namespace Steklov

open Finset

/-- For `0 < l ≤ u`, the polynomial grows by at most the factor `(u/l)^d`.
Its `d - 1` consecutive factors and its leading affine coefficient each
grow by at most `u/l`, because their shifts are nonnegative. Compare
those factors separately and collect the `d` copies of the ratio. -/
theorem multiplicityPolynomial_growth {d : ℕ} (hd : 2 ≤ d) {l u : ℝ}
    (hl : 0 < l) (hlu : l ≤ u) :
    multiplicityPolynomial d u ≤ (u / l)^d * multiplicityPolynomial d l := by
  have hUpperPositive : 0 < u := hl.trans_le hlu
  have hDimensionReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hRatioAtLeastOne : 1 ≤ u / l := (le_div_iff₀ hl).2 (by simpa using hlu)
  have hRatioNonnegative : 0 ≤ u / l := by positivity
  have hFactorComparison (c : ℝ) (hc : 0 ≤ c) : u + c ≤ (u / l) * (l + c) := by
    have hFactorIdentity : (u / l) * (l + c) = u + (u / l) * c := by field_simp
    rw [hFactorIdentity]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hRatioAtLeastOne) hc]
  have hCoefficientComparison : (2 * u + d - 2) / (d.factorial : ℝ) ≤
      (u / l) * ((2 * l + d - 2) / (d.factorial : ℝ)) := by
    have hCoefficientIdentity : (u / l) * ((2 * l + d - 2) / (d.factorial : ℝ)) =
        (2 * u + (u / l) * ((d : ℝ) - 2)) / d.factorial := by
      field_simp
      ring
    rw [hCoefficientIdentity]
    apply (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < d.factorial)).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hRatioAtLeastOne) (show 0 ≤ (d : ℝ) - 2 by linarith)]
  have hProductComparison : (∏ r ∈ range (d - 1), (u + (r : ℝ))) ≤
      (u / l)^(d - 1) * ∏ r ∈ range (d - 1), (l + (r : ℝ)) := by
    calc
      _ ≤ ∏ r ∈ range (d - 1), ((u / l) * (l + (r : ℝ))) :=
        prod_le_prod₀ (by intros; positivity) (fun r hr => hFactorComparison _ (Nat.cast_nonneg r))
      _ = _ := by
        rw [prod_mul_distrib]
        simp only [prod_const, card_range]
  have hPowerIdentity : (u / l)^d = (u / l) * (u / l)^(d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  unfold multiplicityPolynomial
  -- Combine the coefficient ratio with the product's `d - 1` ratios.
  calc
    _ ≤ ((u / l) * ((2 * l + d - 2) / (d.factorial : ℝ))) *
        ((u / l)^(d - 1) * ∏ r ∈ range (d - 1), (l + (r : ℝ))) := by
      apply mul_le_mul hCoefficientComparison hProductComparison
      · apply prod_nonneg
        intros
        positivity
      · apply mul_nonneg hRatioNonnegative
        apply div_nonneg _ (by positivity)
        linarith
    _ = _ := by
      rw [hPowerIdentity]
      ring

/-- Replace the power growth factor by `exp (d(u - l)/l)`.
Write `u/l = 1 + (u - l)/l`, apply `1 + z ≤ exp z`, and raise
the nonnegative comparison to power `d` before using the preceding bound. -/
theorem multiplicityPolynomial_growth_exp {d : ℕ} (hd : 2 ≤ d) {l u : ℝ}
    (hl : 0 < l) (hlu : l ≤ u) :
    multiplicityPolynomial d u ≤
      Real.exp ((d : ℝ) * (u - l) / l) * multiplicityPolynomial d l := by
  have hUpperPositive : 0 < u := hl.trans_le hlu
  have hExponentialComparison : u / l ≤ Real.exp ((u - l) / l) := by
    have hLinearExpBound := Real.add_one_le_exp ((u - l) / l)
    have hRatioIdentity : (u - l) / l + 1 = u / l := by
      field_simp
      ring
    rwa [hRatioIdentity] at hLinearExpBound
  have hPowerComparison := pow_le_pow_left₀ (by positivity : 0 ≤ u / l) hExponentialComparison d
  rw [← Real.exp_nat_mul] at hPowerComparison
  have hExponentIdentity : (d : ℝ) * ((u - l) / l) = (d : ℝ) * (u - l) / l := by ring
  rw [hExponentIdentity] at hPowerComparison
  exact (multiplicityPolynomial_growth hd hl hlu).trans
    (mul_le_mul_of_nonneg_right hPowerComparison (multiplicityPolynomial_pos hd hl).le)

/-- If `d(u - l)/l ≤ log 2`, the polynomial grows by at most a factor
of two between `l` and `u`. Apply monotonicity of the exponential to
the preceding estimate; later range lemmas verify this smallness condition. -/
theorem multiplicityPolynomial_growth_two {d : ℕ} (hd : 2 ≤ d) {l u : ℝ}
    (hl : 0 < l) (hlu : l ≤ u)
    (hsmall : (d : ℝ) * (u - l) / l ≤ Real.log 2) :
    multiplicityPolynomial d u ≤ 2 * multiplicityPolynomial d l := by
  have hExponentialComparison := Real.exp_le_exp.mpr hsmall
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hExponentialComparison
  exact (multiplicityPolynomial_growth_exp hd hl hlu).trans
    (mul_le_mul_of_nonneg_right hExponentialComparison (multiplicityPolynomial_pos hd hl).le)

end Steklov
