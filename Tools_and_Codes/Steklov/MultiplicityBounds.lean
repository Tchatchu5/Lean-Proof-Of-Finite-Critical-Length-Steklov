module

public import Steklov.Multiplicity
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Product formula and bounds for the cumulative multiplicities

This file completes the product formula and the two inequalities in Lemma
`partial sums` of `Steklov_critical_lengths_leo_style.tex`. Here `d = n - 1`
is the boundary dimension, `J` is the last included degree, and `cumulative d J`
is the sum of the numerical multiplicities from degree zero through `J`.

## From binomial coefficients to a product

The formula from `Multiplicity.lean` is first multiplied by `d!`, so its
binomial coefficients become ascending factorials. Factoring the common
consecutive product gives

`d! * cumulative d J = (2J + d) * (J + 1) * ... * (J + d - 1)`.

We then transfer this identity from natural numbers to real numbers and divide
by the positive factorial. The product formula holds for `d ≥ 1`; when `d = 1`,
the consecutive product is empty and equals one.

## Bounds from the factors

For `d ≥ 2`, the lower and upper bounds are

`(2 / d!) * (J + 1)^d ≤ cumulative d J ≤ (2 / d!) * (J + d/2)^d`.

For the lower bound, each of the `d - 1` consecutive factors is at least
`J + 1`, and `2J + d ≥ 2 * (J + 1)`.

For the upper bound, the arithmetic mean of those factors is `J + d/2`.
The arithmetic-geometric mean inequality bounds their product by that mean
raised to `d - 1`. The remaining factor `2J + d` is twice the same mean,
giving the final power `d`.

The auxiliary lemma `prod_progression_le` proves this mean inequality for a
general number `m` of factors `J + 1, ..., J + m` and real `J ≥ 0`.
The private sum formula supplies their arithmetic mean. The empty-product case
is handled separately before dividing by `m`.
-/

@[expose] public section

namespace Steklov

open Finset

/-! ## Product formulas over natural and real numbers -/

/-- The source's product formula before dividing by `d!`, as an identity in ℕ.

`(J + 1).ascFactorial (d - 1)` is the consecutive product from `J + 1`
through `J + d - 1`. Rewrite the two factorial-weighted binomial coefficients
as ascending factorials, extract their common product, and combine the last
factors into `2J + d`. -/
theorem factorial_mul_cumulative {d : ℕ} (hd : 1 ≤ d) (J : ℕ) :
    d.factorial * cumulative d J = (2 * J + d) * (J + 1).ascFactorial (d - 1) := by
  rw [cumulative_eq_choose hd, Nat.mul_add,
    ← Nat.ascFactorial_eq_factorial_mul_choose,
    ← Nat.ascFactorial_eq_factorial_mul_choose']
  -- Write d as a successor to simplify the length d - 1 of the common product.
  have hdNonzero : d ≠ 0 := by omega
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hdNonzero
  simp only [Nat.succ_sub_one, Nat.ascFactorial_succ]
  rw [← Nat.succ_ascFactorial J e]
  simp only [Nat.succ_eq_add_one]
  ring

/-- The real product formula for the cumulative multiplicity, with `d = n - 1`.

The product over `range (d - 1)` lists the factors `J + 1, ..., J + d - 1`.
Cast the preceding natural-number identity to ℝ, expand its ascending factorial
as this product, and divide by the nonzero factorial. -/
theorem cumulative_eq_product {d : ℕ} (hd : 1 ≤ d) (J : ℕ) :
    (cumulative d J : ℝ) = ((2 * (J : ℝ) + d) / d.factorial) *
      ∏ i ∈ range (d - 1), ((J : ℝ) + (i + 1 : ℕ)) := by
  have hRealProductIdentity :=
    congrArg (fun z : ℕ => (z : ℝ)) (factorial_mul_cumulative hd J)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hRealProductIdentity
  -- Casting the ascending factorial gives the product with the source's indexing.
  have hConsecutiveProduct : ((J + 1).ascFactorial (d - 1) : ℝ) =
      ∏ i ∈ range (d - 1), ((J : ℝ) + (i + 1 : ℕ)) := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
    apply prod_congr rfl
    intro i hi
    push_cast
    ring
  rw [hConsecutiveProduct] at hRealProductIdentity
  have hFactorialNonzero : (d.factorial : ℝ) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hFactorialNonzero).mpr
  nlinarith only [hRealProductIdentity]

/-! ## Arithmetic-geometric mean for consecutive factors -/

/-- The sum of the real numbers `0, ..., m - 1` is `m * (m - 1) / 2`.
Induction adds the new last term. This local helper computes the arithmetic
mean of the consecutive factors in `prod_progression_le`. -/
private lemma sum_range_cast (m : ℕ) :
    (∑ i ∈ range m, (i : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m hInduction =>
    rw [sum_range_succ, hInduction]
    push_cast
    ring

/-- For `J ≥ 0`, the product `∏ i = 1, ..., m, (J + i)` is at most
`(J + (m + 1) / 2)^m`, the `m`th power of its arithmetic mean.

For `m = 0`, both sides are one. Otherwise apply Mathlib's weighted
arithmetic-geometric mean inequality with every weight equal to one.
Its conclusion bounds the `m`th root of the product; raise both nonnegative
sides to the natural power `m` to recover the product bound. -/
lemma prod_progression_le (m : ℕ) {J : ℝ} (hJ : 0 ≤ J) :
    (∏ i ∈ range m, (J + (i + 1 : ℕ))) ≤ (J + ((m : ℝ) + 1) / 2) ^ m := by
  by_cases hmZero : m = 0
  · subst m
    simp
  have hmPositive : (0 : ℝ) < m := by exact_mod_cast (Nat.pos_of_ne_zero hmZero)
  let factors : ℕ → ℝ := fun i => J + (i + 1 : ℕ)
  have hFactorsNonnegative : ∀ i ∈ range m, 0 ≤ factors i := by
    intro i hi
    dsimp [factors]
    positivity
  -- The sum is m times the mean J + (m + 1)/2.
  have hFactorSum :
      (∑ i ∈ range m, factors i) = (m : ℝ) * (J + ((m : ℝ) + 1) / 2) := by
    dsimp [factors]
    simp only [Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, card_range,
      nsmul_eq_mul, mul_one, sum_range_cast]
    ring
  -- Unit weights give the usual unweighted arithmetic-geometric mean inequality.
  have hMeanComparison := Real.geom_mean_le_arith_mean (range m) (fun _ => 1) factors
    (by intros; positivity) (by simpa using hmPositive) hFactorsNonnegative
  simp only [Real.rpow_one, sum_const, card_range, nsmul_eq_mul, mul_one, one_mul]
    at hMeanComparison
  rw [hFactorSum, mul_div_cancel_left₀ _ hmPositive.ne'] at hMeanComparison
  -- Raising the geometric mean to m cancels its exponent 1/m.
  have hProductNonnegative := prod_nonneg hFactorsNonnegative
  have hPoweredMeanComparison :=
    pow_le_pow_left₀ (Real.rpow_nonneg hProductNonnegative _) hMeanComparison m
  rw [Real.rpow_inv_natCast_pow hProductNonnegative hmZero] at hPoweredMeanComparison
  exact hPoweredMeanComparison

/-! ## Lower and upper estimates for the cumulative multiplicity -/

/-- The lower bound of the source's Lemma `partial sums`, for `d = n - 1 ≥ 2`.

In the product formula, replace every consecutive factor by its lower bound
`J + 1`. Replace the leading coefficient `(2J + d) / d!` by
`2 * (J + 1) / d!`, using `d ≥ 2`. All factors are nonnegative, so multiplying
these bounds gives `(2 / d!) * (J + 1)^d`. -/
theorem cumulative_lower {d : ℕ} (hd : 2 ≤ d) (J : ℕ) :
    (2 / (d.factorial : ℝ)) * ((J : ℝ) + 1) ^ d ≤ cumulative d J := by
  rw [cumulative_eq_product (by omega : 1 ≤ d)]
  have hProductLower : ((J : ℝ) + 1) ^ (d - 1) ≤
      ∏ i ∈ range (d - 1), ((J : ℝ) + (i + 1 : ℕ)) := by
    calc
      _ = ∏ _i ∈ range (d - 1), ((J : ℝ) + 1) := by simp
      _ ≤ _ := prod_le_prod₀ (by intros; positivity) (by
        intro i hi
        have hOffsetLower : (1 : ℝ) ≤ (i + 1 : ℕ) := by
          exact_mod_cast (show 1 ≤ i + 1 by omega)
        linarith only [hOffsetLower])
  -- The coefficient has the corresponding lower bound when d ≥ 2.
  have hdReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hFactorialPositive : (0 : ℝ) < d.factorial := by positivity
  have hCoefficientLower : 2 * ((J : ℝ) + 1) / d.factorial ≤
      (2 * (J : ℝ) + d) / d.factorial := by
    apply (div_le_div_iff_of_pos_right hFactorialPositive).mpr
    linarith only [hdReal]
  have hPowerIdentity : ((J : ℝ) + 1) ^ d =
      ((J : ℝ) + 1) * ((J : ℝ) + 1) ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  calc
    _ = (2 * ((J : ℝ) + 1) / d.factorial) * ((J : ℝ) + 1) ^ (d - 1) := by
      rw [hPowerIdentity]
      ring
    _ ≤ _ := mul_le_mul hCoefficientLower hProductLower (by positivity) (by positivity)

/-- The upper bound of the source's Lemma `partial sums`, for `d = n - 1 ≥ 2`.

The mean of the `d - 1` consecutive factors is `J + d/2`. Apply
`prod_progression_le` to bound their product by that mean to the power `d - 1`.
The leading coefficient is twice the mean divided by `d!`, giving the power `d`. -/
theorem cumulative_upper {d : ℕ} (hd : 2 ≤ d) (J : ℕ) :
    (cumulative d J : ℝ) ≤ (2 / (d.factorial : ℝ)) * ((J : ℝ) + (d : ℝ) / 2) ^ d := by
  rw [cumulative_eq_product (by omega : 1 ≤ d)]
  have hProductUpper := prod_progression_le (d - 1) (J := (J : ℝ)) (by positivity)
  -- Convert the natural number d - 1 to ℝ to identify the mean as J + d/2.
  have hDegreeCast : ((d - 1 : ℕ) : ℝ) + 1 = d := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    ring
  rw [hDegreeCast] at hProductUpper
  have hCoefficientNonnegative : 0 ≤ (2 * (J : ℝ) + d) / (d.factorial : ℝ) := by
    positivity
  have hPowerIdentity : ((J : ℝ) + (d : ℝ) / 2) ^ d =
      ((J : ℝ) + (d : ℝ) / 2) * ((J : ℝ) + (d : ℝ) / 2) ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  calc
    _ ≤ ((2 * (J : ℝ) + d) / (d.factorial : ℝ)) *
        ((J : ℝ) + (d : ℝ) / 2) ^ (d - 1) :=
      mul_le_mul_of_nonneg_left hProductUpper hCoefficientNonnegative
    _ = _ := by
      rw [hPowerIdentity]
      ring

end Steklov
