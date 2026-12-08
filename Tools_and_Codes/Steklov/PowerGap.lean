module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The central power comparison

This file proves the analytic inequality at the heart of Lemma `a b` in
`Steklov_critical_lengths_leo_style.tex`. In the source's notation,
`u = s * a(s)` and `v = s * b(s)`, with `0 < v < s < u`. The exponent `d`
is a natural number, later taken to be `n - 1`.

The aim is to show that the gain `u^d - s^d` is smaller than the loss
`s^d - v^d`, and hence that `u^d + v^d < 2 * s^d`.

## Proof outline

* `pow_sub_bounds` bounds a difference of powers between its two endpoint
  estimates. Induction proves the inequalities that the source obtains by
  integrating the derivative of `x^d`.
* `power_ratio_le_exp` uses `log r ≤ r - 1` and the cutoff `d ≤ 2v` to show
  `(u / v)^d ≤ exp (2 * (u - v))`.
* `power_gap` combines this comparison with the exact gap identities
  `u - s = 2u / (exp (2u) + 1)` and
  `s - v = 2v / (exp (2v) - 1)`. The `+1` and `-1` terms make the resulting
  weighted-gap comparison strict, even though the logarithmic estimate is weak.
  The endpoint bounds then compare the gain and loss of the powers.
* `power_sum_lt_two_of_root_equations` derives the gap identities and the
  ordering `v < s < u` directly from the exponential root equations, applies
  `power_gap`, and divides by the positive quantity `s^d`.

The statements here concern real numbers and explicit identities. Root
existence is supplied in `Roots.lean`; `RootFunctions.lean` uses the coth
profile to verify the cutoff from the source's condition on `s`.
-/

@[expose] public section

namespace Steklov

/-! ## Elementary bounds for differences and ratios of powers -/

/-- For `0 ≤ x ≤ y`, the change in the `d`th power lies between
`d * (y - x) * x^(d - 1)` and `d * (y - x) * y^(d - 1)`.

These are the source's two integral estimates, proved here by induction.
The cases `d = 0` and `d = 1` are handled separately; this also avoids using
natural-number subtraction `d - 1` as though it were negative at zero. -/
lemma pow_sub_bounds (d : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (d : ℝ) * (y - x) * x ^ (d - 1) ≤ y ^ d - x ^ d ∧
    y ^ d - x ^ d ≤ (d : ℝ) * (y - x) * y ^ (d - 1) := by
  cases d with
  | zero => simp
  | succ d =>
    induction d with
    | zero => simp
    | succ d hInduction =>
      have hyNonnegative : 0 ≤ y := hx.trans hxy
      have hIntervalLengthNonnegative : 0 ≤ y - x := sub_nonneg.mpr hxy
      have hPowerOrder := pow_le_pow_left₀ hx hxy (d + 1)
      -- Multiply the previous lower bound by x and the upper bound by y.
      have hScaledLowerBound := mul_le_mul_of_nonneg_right hInduction.1 hx
      have hScaledUpperBound := mul_le_mul_of_nonneg_right hInduction.2 hyNonnegative
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at *
      constructor
      -- For the lower bound, compare the endpoint powers after multiplying by y - x.
      · calc
          _ = ((d : ℝ) + 1) * (y - x) * x ^ d * x +
              (y - x) * x ^ (d + 1) := by ring
          _ ≤ (y ^ (d + 1) - x ^ (d + 1)) * x +
              (y - x) * y ^ (d + 1) :=
            add_le_add hScaledLowerBound
              (mul_le_mul_of_nonneg_left hPowerOrder hIntervalLengthNonnegative)
          _ = _ := by ring
      -- For the upper bound, use the same comparison in the power-difference identity.
      · calc
          _ = (y ^ (d + 1) - x ^ (d + 1)) * y +
              (y - x) * x ^ (d + 1) := by ring
          _ ≤ ((d : ℝ) + 1) * (y - x) * y ^ d * y +
              (y - x) * y ^ (d + 1) :=
            add_le_add hScaledUpperBound
              (mul_le_mul_of_nonneg_left hPowerOrder hIntervalLengthNonnegative)
          _ = _ := by ring

/-- If `0 < v ≤ u` and `d ≤ 2v`, the exponential controls the power ratio:
`(u / v)^d ≤ exp (2 * (u - v))`.

Apply `log r ≤ r - 1` to `r = u / v`, multiply by `d`, and use the cutoff
to bound `d * (r - 1)` by `2v * (r - 1) = 2 * (u - v)`. Exponentiation
preserves this inequality. This lemma also allows `d = 0` and `u = v`. -/
lemma power_ratio_le_exp (d : ℕ) {u v : ℝ} (hv : 0 < v) (hvu : v ≤ u)
    (hd : (d : ℝ) ≤ 2 * v) :
    (u / v) ^ d ≤ Real.exp (2 * (u - v)) := by
  have huPositive : 0 < u := hv.trans_le hvu
  have hRatioPositive : 0 < u / v := div_pos huPositive hv
  have hLogBound := Real.log_le_sub_one_of_pos hRatioPositive
  have hRatioExcessNonnegative : 0 ≤ u / v - 1 := by
    rw [sub_nonneg, le_div_iff₀ hv]
    simpa using hvu
  have hScaledLogBound :=
    mul_le_mul_of_nonneg_left hLogBound (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have hScaledCutoff := mul_le_mul_of_nonneg_right hd hRatioExcessNonnegative
  have hRatioIdentity : 2 * v * (u / v - 1) = 2 * (u - v) := by field_simp
  have hExponentBound : (d : ℝ) * Real.log (u / v) ≤ 2 * (u - v) := by
    calc
      (d : ℝ) * Real.log (u / v) ≤ (d : ℝ) * (u / v - 1) := hScaledLogBound
      _ ≤ 2 * v * (u / v - 1) := hScaledCutoff
      _ = 2 * (u - v) := hRatioIdentity
  calc
    (u / v) ^ d = Real.exp ((d : ℝ) * Real.log (u / v)) := by
      rw [Real.exp_nat_mul, Real.exp_log hRatioPositive]
    _ ≤ _ := Real.exp_le_exp.mpr hExponentBound

/-! ## Compare the gain above s with the loss below s -/

/-- The central step of Lemma `a b`: the exact gaps and the cutoff `d ≤ 2v`
imply `u^d + v^d < 2 * s^d` for a positive integer `d` and `0 < v < s < u`.

First compare `(u - s) * u^(d - 1)` and `(s - v) * v^(d - 1)` using
the exponential bound. After multiplication by `d`, these respectively bound
the gain `u^d - s^d` from above and the loss `s^d - v^d` from below. -/
theorem power_gap {d : ℕ} (hd : 1 ≤ d) {u s v : ℝ}
    (hv : 0 < v) (hvs : v < s) (hsu : s < u) (hdv : (d : ℝ) ≤ 2 * v)
    (hu : u - s = 2 * u / (Real.exp (2 * u) + 1))
    (hvGap : s - v = 2 * v / (Real.exp (2 * v) - 1)) :
    u ^ d + v ^ d < 2 * s ^ d := by
  have huPositive : 0 < u := hv.trans (hvs.trans hsu)
  have hExponentialAboveOne : 1 < Real.exp (2 * v) :=
    Real.one_lt_exp_iff.mpr (by linarith only [hv])
  -- Step 1: clear the positive denominators in the power-ratio bound.
  have hPowerRatio := power_ratio_le_exp d hv (hvs.trans hsu).le hdv
  have hExponentialRatio :
      Real.exp (2 * (u - v)) = Real.exp (2 * u) / Real.exp (2 * v) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hExponentialRatio, div_pow] at hPowerRatio
  have hPowerComparison : u ^ d * Real.exp (2 * v) ≤ Real.exp (2 * u) * v ^ d :=
    (div_le_div_iff₀ (pow_pos hv d) (Real.exp_pos _)).mp hPowerRatio
  -- Step 2: subtracting u^d on the left and adding v^d on the right makes it strict.
  have hStrictPowerComparison : u ^ d * (Real.exp (2 * v) - 1) <
      v ^ d * (Real.exp (2 * u) + 1) := by
    have hLowerPowerPositive := pow_pos hv d
    have hUpperPowerPositive := pow_pos huPositive d
    nlinarith only [hPowerComparison, hLowerPowerPositive, hUpperPowerPositive]
  -- Step 3: substitute the exact gaps to compare the weighted interval lengths.
  have hGapComparison : (u - s) * u ^ (d - 1) < (s - v) * v ^ (d - 1) := by
    rw [hu, hvGap]
    have hUpperDenominatorPositive : 0 < Real.exp (2 * u) + 1 := by positivity
    have hLowerDenominatorPositive : 0 < Real.exp (2 * v) - 1 :=
      sub_pos.mpr hExponentialAboveOne
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply (div_lt_div_iff₀ hUpperDenominatorPositive hLowerDenominatorPositive).mpr
    have hUpperPowerIdentity : u * u ^ (d - 1) = u ^ d := by
      rw [← pow_succ']
      congr 1
      omega
    have hLowerPowerIdentity : v * v ^ (d - 1) = v ^ d := by
      rw [← pow_succ']
      congr 1
      omega
    calc
      _ = 2 * u ^ d * (Real.exp (2 * v) - 1) := by
        rw [show 2 * u * u ^ (d - 1) = 2 * (u * u ^ (d - 1)) by ring,
          hUpperPowerIdentity]
      _ < 2 * v ^ d * (Real.exp (2 * u) + 1) := by
        nlinarith only [hStrictPowerComparison]
      _ = _ := by
        rw [show 2 * v * v ^ (d - 1) = 2 * (v * v ^ (d - 1)) by ring,
          hLowerPowerIdentity]
  -- Step 4: the gain is bounded above by something strictly smaller than the loss.
  have hGainBound := (pow_sub_bounds d (x := s) (y := u) (hv.trans hvs).le hsu.le).2
  have hLossBound := (pow_sub_bounds d hv.le hvs.le).1
  have hdPositive : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hScaledGapComparison :
      (d : ℝ) * (u - s) * u ^ (d - 1) < (d : ℝ) * (s - v) * v ^ (d - 1) := by
    simpa only [mul_assoc] using mul_lt_mul_of_pos_left hGapComparison hdPositive
  have hGainLessThanLoss : u ^ d - s ^ d < s ^ d - v ^ d :=
    hGainBound.trans_lt (hScaledGapComparison.trans_le hLossBound)
  linarith only [hGainLessThanLoss]

/-! ## Recover the gaps from root equations and normalize -/

/-- Positive solutions of the exponential root equations satisfy
`(u / s)^d + (v / s)^d < 2` whenever the positive integer `d` obeys `d ≤ 2v`.

Clear the root equations' nonzero denominators to derive the exact gaps.
The gaps are positive, so `v < s < u` and `power_gap` applies. Finally divide
its conclusion by `s^d > 0`. `Roots.lean` and `RootFunctions.lean` use this
form because their constructed roots are specified by these equations. -/
theorem power_sum_lt_two_of_root_equations {d : ℕ} (hd : 1 ≤ d) {u s v : ℝ}
    (hu0 : 0 < u) (hv0 : 0 < v) (hs0 : 0 < s) (hdv : (d : ℝ) ≤ 2 * v)
    (hU : s = u * (Real.exp (2 * u) - 1) / (Real.exp (2 * u) + 1))
    (hV : s = v * (Real.exp (2 * v) + 1) / (Real.exp (2 * v) - 1)) :
    (u / s) ^ d + (v / s) ^ d < 2 := by
  -- Both root equations have positive denominators.
  have hUpperDenominatorPositive : 0 < Real.exp (2 * u) + 1 := by positivity
  have hLowerDenominatorPositive : 0 < Real.exp (2 * v) - 1 := by
    have hExponentialAboveOne : 1 < Real.exp (2 * v) :=
      Real.one_lt_exp_iff.mpr (by linarith only [hv0])
    exact sub_pos.mpr hExponentialAboveOne
  have hUpperRootIdentity := (eq_div_iff hUpperDenominatorPositive.ne').mp hU
  have hLowerRootIdentity := (eq_div_iff hLowerDenominatorPositive.ne').mp hV
  -- Rearrange the equations into the two exact gap identities from the source.
  have hUpperGap : u - s = 2 * u / (Real.exp (2 * u) + 1) := by
    apply (eq_div_iff hUpperDenominatorPositive.ne').mpr
    nlinarith only [hUpperRootIdentity]
  have hLowerGap : s - v = 2 * v / (Real.exp (2 * v) - 1) := by
    apply (eq_div_iff hLowerDenominatorPositive.ne').mpr
    nlinarith only [hLowerRootIdentity]
  have hUpperGapPositive : 0 < u - s := by
    rw [hUpperGap]
    exact div_pos (by linarith only [hu0]) hUpperDenominatorPositive
  have hLowerGapPositive : 0 < s - v := by
    rw [hLowerGap]
    exact div_pos (by linarith only [hv0]) hLowerDenominatorPositive
  have hPowerComparison := power_gap hd hv0 (sub_pos.mp hLowerGapPositive)
    (sub_pos.mp hUpperGapPositive) hdv hUpperGap hLowerGap
  -- Divide the power comparison by s^d, preserving the strict inequality.
  rw [div_pow, div_pow, ← add_div, div_lt_iff₀ (pow_pos hs0 d)]
  exact hPowerComparison

end Steklov
