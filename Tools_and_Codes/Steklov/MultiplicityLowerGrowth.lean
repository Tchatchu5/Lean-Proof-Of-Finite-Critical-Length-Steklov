module

public import Steklov.MultiplicityPolynomial

/-!
# Lower growth and the polynomial gain used in the early obstruction

Let `P` be the source's multiplicity polynomial with `d = n - 1 ≥ 2`.
All its affine shifts are nonnegative and at most `d`. If `κ > 0`,
`τ ≥ 1`, and `z ≥ τκ + (τ - 1)d`, then each factor at `z` is at
least `τ` times its value at `κ`. Multiplying the `d` comparisons gives
`P(z) ≥ τ^d P(κ)`.

Apply this with `τ = 1 + 2/d` and
`z = κ(1 + 4/d) - (d - 1)`. The finite condition `κ ≥ d²`
ensures the required margin. Bernoulli's inequality gives `τ^d ≥ 3`,
so strict positivity of `P(κ)` yields `P(z) > 2P(κ)`.

This gain supplies the polynomial count comparison for the source's
early-time obstruction. Exponentially large transition degrees eventually
satisfy `κ ≥ d²`, but the results here use only the stated finite bounds.
-/

@[expose] public section

namespace Steklov

open Finset

/-- A sufficient real-degree margin for polynomial dilation from below.
For `τ ≥ 1` and `z ≥ τκ + (τ - 1)d`, every shift `c ≤ d` satisfies
`τ(κ + c) ≤ z + c`. Apply this to the `d - 1` consecutive factors
and the leading shift `(d - 2)/2`, then multiply their comparisons. -/
lemma multiplicityPolynomial_lower_dilation {d : ℕ} (hd : 2 ≤ d) {κ z τ : ℝ}
    (hκ : 0 < κ) (hτ : 1 ≤ τ) (hmargin : τ * κ + (τ - 1) * d ≤ z) :
    τ^d * multiplicityPolynomial d κ ≤ multiplicityPolynomial d z := by
  have hDimensionReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hScaleNonnegative : 0 ≤ τ := by linarith
  have hShiftedDegreePositive : 0 < z := by
    have hScaledDegreeBound := mul_le_mul_of_nonneg_right hτ hκ.le
    have hShiftCorrectionNonnegative := mul_nonneg (sub_nonneg.mpr hτ) (Nat.cast_nonneg d)
    linarith only [hmargin, hScaledDegreeBound, hShiftCorrectionNonnegative, hκ]
  -- The margin covers every affine shift appearing in the polynomial.
  have hFactorComparison (c : ℝ) (hc : c ≤ d) : τ * (κ + c) ≤ z + c := by
    have hMarginProductNonnegative := mul_nonneg (sub_nonneg.mpr hτ) (sub_nonneg.mpr hc)
    nlinarith only [hMarginProductNonnegative, hmargin]
  have hCoefficientComparison : τ * ((2 * κ + d - 2) / (d.factorial : ℝ)) ≤
      (2 * z + d - 2) / d.factorial := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < d.factorial)).2
    have hLeadingFactorBound := hFactorComparison (((d : ℝ) - 2) / 2) (by linarith)
    linarith only [hLeadingFactorBound]
  have hProductComparison : τ^(d - 1) * (∏ r ∈ range (d - 1), (κ + (r : ℝ))) ≤
      ∏ r ∈ range (d - 1), (z + (r : ℝ)) := by
    calc
      _ = ∏ r ∈ range (d - 1), (τ * (κ + (r : ℝ))) := by
        rw [prod_mul_distrib]
        simp only [prod_const, card_range]
      _ ≤ _ := by
        apply prod_le_prod₀ (by intros; positivity)
        intro r hr
        apply hFactorComparison
        have hRangeBound := mem_range.mp hr
        exact_mod_cast (show r ≤ d by omega)
  have hPowerIdentity : τ^d = τ * τ^(d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  unfold multiplicityPolynomial
  rw [hPowerIdentity]
  -- One scale factor comes from the coefficient and `d - 1` from the product.
  calc
    _ = (τ * ((2 * κ + d - 2) / (d.factorial : ℝ))) *
        (τ^(d - 1) * ∏ r ∈ range (d - 1), (κ + (r : ℝ))) := by ring
    _ ≤ _ := by
      apply mul_le_mul hCoefficientComparison hProductComparison (by positivity)
      apply div_nonneg _ (by positivity)
      linarith only [hShiftedDegreePositive, hDimensionReal]

/-- For `κ ≥ d²`, the shifted value
`P(κ(1 + 4/d) - (d - 1))` is strictly greater than `2P(κ)`.
The preceding dilation lemma with `τ = 1 + 2/d` gives a factor at
least three by Bernoulli's inequality. Positivity of `P(κ)` makes the
comparison with twice its value strict. No exponential-degree hypothesis is needed. -/
theorem multiplicityPolynomial_early_gain {d : ℕ} (hd : 2 ≤ d) {κ : ℝ}
    (hκ : (d : ℝ) ^ 2 ≤ κ) :
    2 * multiplicityPolynomial d κ <
      multiplicityPolynomial d (κ * (1 + 4 / d) - ((d : ℝ) - 1)) := by
  have hDimensionPositive : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hDimensionReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hDegreePositive : 0 < κ := (sq_pos_of_pos hDimensionPositive).trans_le hκ
  -- The proposed shifted degree has enough margin for the scale `1 + 2/d`.
  have hmargin : (1 + 2 / d) * κ + ((1 + 2 / d) - 1) * d ≤
      κ * (1 + 4 / d) - ((d : ℝ) - 1) := by
    apply (mul_le_mul_iff_left₀ hDimensionPositive).mp
    field_simp
    nlinarith only [hκ, mul_nonneg (Nat.cast_nonneg d) (show 0 ≤ (d : ℝ) - 1 by linarith)]
  have hIncrementNonnegative : 0 ≤ 2 / (d : ℝ) := by positivity
  have hDilationBound := multiplicityPolynomial_lower_dilation hd hDegreePositive
    (show 1 ≤ 1 + 2 / (d : ℝ) by linarith only [hIncrementNonnegative]) hmargin
  have hBernoulliBound := one_add_mul_le_pow
    (show (-2 : ℝ) ≤ 2 / d by linarith only [hIncrementNonnegative]) d
  have hPowerAtLeastThree : (3 : ℝ) ≤ (1 + 2 / (d : ℝ))^d := by
    have hLinearIncrement : (d : ℝ) * (2 / d) = 2 := by field_simp
    simpa only [hLinearIncrement, show (1 : ℝ) + 2 = 3 by norm_num] using hBernoulliBound
  have hPolynomialPositive : 0 < multiplicityPolynomial d κ := by
    unfold multiplicityPolynomial
    apply mul_pos
    · exact div_pos (by linarith) (by positivity)
    · exact prod_pos (by intros; positivity)
  have hTripleComparison :=
    mul_le_mul_of_nonneg_right hPowerAtLeastThree hPolynomialPositive.le
  linarith only [hDilationBound, hTripleComparison, hPolynomialPositive]

end Steklov
