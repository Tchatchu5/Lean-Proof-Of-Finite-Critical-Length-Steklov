module

public import Steklov.MultiplicityDerivatives
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Reciprocal moments of the factors of the multiplicity polynomial

For `d = n - 1 ≥ 2`, the logarithmic slope of the interpolation polynomial
is a sum of `d` reciprocals. Their shifts are `(d - 2)/2` and
the integers `0, ..., d - 2`, counted separately even if shifts coincide.
The moment `M_k(x)` sums their `k`th powers.

For `x > 0` all shifts are nonnegative. Every summand is therefore between
zero and `1/x^k`, giving `0 ≤ M_k(x) ≤ d/x^k`, including `k = 0`.
The first moment is exactly the logarithmic slope from the previous file.

## Differentiate the sums instead of expanding the polynomial

The derivative rule for each shifted reciprocal power gives
`M_k'(x) = -k M_{k+1}(x)`. This identity also handles `k = 0`, when
the moment is the constant number of factors and the derivative vanishes.

Finally, nonnegative summands imply `M_2 ≤ M_1²`: expanding the square
adds only nonnegative cross terms. The next file combines this with
`P' = P M_1` to prove formulas and bounds for the second and third
derivatives, including convexity of `P` on the positive real axis.
-/

@[expose] public section

namespace Steklov

open Finset

/-- The source's reciprocal moment `M_k`: sum the `k`th powers of the
reciprocals of the `d` linear factors in `P_n`, with `d = n - 1`.
The leading coefficient supplies shift `(d - 2)/2`; the other shifts
are `0, ..., d - 2`. Repeated shifts are counted with their multiplicity. -/
noncomputable def multiplicityMoment (d k : ℕ) (x : ℝ) : ℝ :=
  (1 / (x + ((d : ℝ) - 2) / 2))^k +
    ∑ r ∈ range (d - 1), (1 / (x + (r : ℝ)))^k

/-- The first reciprocal moment is the logarithmic slope.
Only the leading term needs rewriting: its denominator `x + (d - 2)/2`
is half of `2x + d - 2`; the remaining finite sums are identical. -/
lemma multiplicityMoment_one {d : ℕ} (_hd : 2 ≤ d) {x : ℝ} (_hx : 0 < x) :
    multiplicityMoment d 1 x = multiplicityLogSlope d x := by
  unfold multiplicityMoment multiplicityLogSlope
  simp only [pow_one]
  congr 1
  have hLeadingFactorIdentity : 2 * x + d - 2 = 2 * (x + ((d : ℝ) - 2) / 2) := by ring
  rw [hLeadingFactorIdentity]
  field_simp

/-- For `d ≥ 2`, `x > 0`, and every natural `k`, the moment lies between
zero and `d/x^k`. A nonnegative shift decreases the positive reciprocal;
raise that comparison to power `k`, then add the `d` summands. -/
theorem multiplicityMoment_bounds {d : ℕ} (hd : 2 ≤ d) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    0 ≤ multiplicityMoment d k x ∧ multiplicityMoment d k x ≤ (d : ℝ) / x^k := by
  have hDimensionReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hShiftNonnegative : 0 ≤ ((d : ℝ) - 2) / 2 := by linarith
  have hShiftedPowerBounds (c : ℝ) (hc : 0 ≤ c) : 0 ≤ (1 / (x + c))^k ∧
      (1 / (x + c))^k ≤ (1 / x)^k := by
    constructor
    · positivity
    · apply pow_le_pow_left₀ (by positivity)
      apply (div_le_div_iff₀ (by positivity : 0 < x + c) hx).2
      linarith only [hc]
  -- The finite sum has `d - 1` terms, in addition to the leading shifted factor.
  unfold multiplicityMoment
  constructor
  · exact add_nonneg (hShiftedPowerBounds _ hShiftNonnegative).1
      (sum_nonneg (fun r hr => (hShiftedPowerBounds _ (Nat.cast_nonneg r)).1))
  · calc
      _ ≤ (1 / x)^k + ∑ _r ∈ range (d - 1), (1 / x)^k :=
        add_le_add (hShiftedPowerBounds _ hShiftNonnegative).2
          (sum_le_sum (fun r hr => (hShiftedPowerBounds _ (Nat.cast_nonneg r)).2))
      _ = _ := by
        simp only [sum_const, card_range, nsmul_eq_mul, one_div_pow,
          Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        ring

/-- Differentiate one shifted reciprocal power at a nonzero denominator.
Apply the inverse and power rules, then put the derivative in the form
`-k * (1/(x + c))^(k + 1)`. Treat `k = 0` separately to avoid natural
subtraction in the power rule at that endpoint. -/
private lemma shifted_reciprocal_power_hasDerivAt {x c : ℝ} (hne : x + c ≠ 0) (k : ℕ) :
    HasDerivAt (fun y : ℝ => (1 / (y + c))^k)
      (-(k : ℝ) * (1 / (x + c))^(k + 1)) x := by
  have hReciprocalDerivative : HasDerivAt (fun y : ℝ => 1 / (y + c)) (-1 / (x + c)^2) x := by
    simpa only [one_div, neg_div, one_mul] using ((hasDerivAt_id' x).add_const c).fun_inv hne
  convert hReciprocalDerivative.fun_pow k using 1
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_sub_one, pow_succ, Nat.cast_add, Nat.cast_one]
    field_simp

/-- The exact moment derivative is `M_k' = -k M_{k+1}` for `x > 0`.
Positivity makes every shifted denominator nonzero. Differentiate the
leading summand and the finite sum, then factor out the common `-k`. -/
theorem multiplicityMoment_hasDerivAt {d : ℕ} (hd : 2 ≤ d) (k : ℕ)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (multiplicityMoment d k) (-(k : ℝ) * multiplicityMoment d (k + 1) x) x := by
  have hDimensionReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hShiftNonnegative : 0 ≤ ((d : ℝ) - 2) / 2 := by linarith
  have hLeadingDerivative := shifted_reciprocal_power_hasDerivAt
    (show x + ((d : ℝ) - 2) / 2 ≠ 0 by positivity) k
  have hSumDerivative := HasDerivAt.fun_sum (u := range (d - 1)) (fun r hr =>
    shifted_reciprocal_power_hasDerivAt (show x + (r : ℝ) ≠ 0 by positivity) k)
  convert hLeadingDerivative.fun_add hSumDerivative using 1
  · rfl
  · unfold multiplicityMoment
    rw [mul_add, mul_sum]

/-- The second moment is at most the square of the first moment.
All reciprocals are nonnegative. Bound the sum of their squares by
the square of their sum, including the leading factor and its
nonnegative cross term with the remaining sum. This supplies the sign
of `M_1² - M_2` in the later convexity proof. -/
lemma multiplicityMoment_two_le_square {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 < x) :
    multiplicityMoment d 2 x ≤ (multiplicityMoment d 1 x)^2 := by
  have hDimensionReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hLeadingReciprocalNonnegative : 0 ≤ 1 / (x + ((d : ℝ) - 2) / 2) := by
    apply div_nonneg (by norm_num)
    linarith
  have hReciprocalSumNonnegative :
      0 ≤ ∑ r ∈ range (d - 1), (1 / (x + (r : ℝ))) := by
    apply sum_nonneg
    intros
    positivity
  have hSumSquaresBound := sum_sq_le_sq_sum_of_nonneg (s := range (d - 1))
    (f := fun r : ℕ => 1 / (x + (r : ℝ))) (by intros; positivity)
  unfold multiplicityMoment
  simp only [pow_one]
  nlinarith only [hSumSquaresBound,
    mul_nonneg hLeadingReciprocalNonnegative hReciprocalSumNonnegative]

end Steklov
