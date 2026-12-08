module

public import Steklov.MultiplicityBounds
public import Steklov.ContinuousObstruction
public import Steklov.TwoCrossings

/-!
# The real polynomial interpolating cumulative multiplicities

Here `d = n - 1 ≥ 2` is the boundary dimension. The source's polynomial
`P_n` is defined for real arguments by

`P(x) = ((2x + d - 2)/d!) * ∏ r = 0, ..., d - 2, (x + r)`.

At `x = J + 1` this is the cumulative numerical multiplicity through
degree `J`. At zero it vanishes, matching the source's convention for
the cumulative sum through degree `-1`. On the nonnegative real axis
all factors are nonnegative and increasing. This gives monotonicity and
the bounds `(2/d!)x^d ≤ P(x) ≤ (2/d!)(x + d)^d`.

## Return from real estimates to integer counts

The largest integer strictly below a positive real degree `x` is
`ceil x - 1`. Since its successor is at least `x`, the cumulative count
through that integer is at least `P(x)`. This remains valid when `x`
is an integer, where strict counting must exclude the root degree itself.

The obstruction theorem applies this rounding to two continuous root
degrees. If their polynomial values sum to more than twice the central
value `P(κ)`, the first index of the degree-κ block lies strictly below
its limiting level at that time.

Finally, the multiplicity defect is exactly
`P(κ + a) + P(κ - a - 1) - 2P(κ)`. Its index hypotheses justify all
casts of natural subtraction. Later files estimate this expression by
Taylor expansion; no derivative estimate is assumed here.
-/

@[expose] public section

namespace Steklov

open Finset Set

/-- The source's polynomial `P_n`, with `d = n - 1`.
It interpolates cumulative numerical multiplicities at positive integer
arguments; the shifted indexing is `P(J + 1) = cumulative d J`.
The definition is a total real formula, while the following sign and
comparison lemmas use `d ≥ 2` and nonnegative arguments. -/
noncomputable def multiplicityPolynomial (d : ℕ) (x : ℝ) : ℝ :=
  ((2 * x + d - 2) / (d.factorial : ℝ)) *
    ∏ r ∈ range (d - 1), (x + (r : ℝ))

/-- At argument `J + 1`, the polynomial equals the cumulative multiplicity
through degree `J`. Substitute the existing product formula for that sum;
the coefficient and each consecutive factor agree after reindexing. -/
theorem multiplicityPolynomial_nat {d : ℕ} (hd : 2 ≤ d) (J : ℕ) :
    multiplicityPolynomial d ((J : ℝ) + 1) = cumulative d J := by
  rw [cumulative_eq_product (by omega : 1 ≤ d)]
  unfold multiplicityPolynomial
  congr 1
  · congr 1
    ring
  · apply prod_congr rfl
    intro r hr
    push_cast
    ring

/-- The polynomial vanishes at zero for `d ≥ 2` because its product
contains the factor with index zero. This matches the source's convention
`m_{≤ -1} = 0` without using a negative natural-number index. -/
lemma multiplicityPolynomial_zero {d : ℕ} (hd : 2 ≤ d) :
    multiplicityPolynomial d 0 = 0 := by
  unfold multiplicityPolynomial
  have hZeroFactorIndex : 0 ∈ range (d - 1) := mem_range.mpr (by omega)
  have hProductZero : (∏ r ∈ range (d - 1), ((0 : ℝ) + (r : ℝ))) = 0 :=
    prod_eq_zero hZeroFactorIndex (by simp)
  rw [hProductZero, mul_zero]

/-- The polynomial is nonnegative on `x ≥ 0` for `d ≥ 2`.
Both its leading coefficient and all factors `x + r` are nonnegative. -/
lemma multiplicityPolynomial_nonneg {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ multiplicityPolynomial d x := by
  have hDimensionReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold multiplicityPolynomial
  apply mul_nonneg
  · apply div_nonneg _ (by positivity)
    linarith
  · apply prod_nonneg
    intros
    positivity

/-- The polynomial is nondecreasing on the nonnegative real axis.
Compare its coefficient and each product factor separately; their signs
allow the inequalities to be multiplied, including at the endpoint zero. -/
theorem multiplicityPolynomial_monotoneOn {d : ℕ} (hd : 2 ≤ d) :
    MonotoneOn (multiplicityPolynomial d) (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have hDimensionReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold multiplicityPolynomial
  apply mul_le_mul
  · apply (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < d.factorial)).2
    linarith
  · apply prod_le_prod₀
    · intros
      positivity
    · intro r hr
      linarith only [hxy]
  · apply prod_nonneg
    intros
    positivity
  · apply div_nonneg _ (by positivity)
    linarith

/-- Bound the polynomial between `(2/d!)x^d` and `(2/d!)(x + d)^d`
for `x ≥ 0`. Bound each of the `d - 1` consecutive factors between
`x` and `x + d`, and compare the remaining coefficient with
`2x/d!` and `2(x + d)/d!`. The bounds are uniform in the dimension. -/
theorem multiplicityPolynomial_bounds {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    (2 / (d.factorial : ℝ)) * x^d ≤ multiplicityPolynomial d x ∧
    multiplicityPolynomial d x ≤ (2 / (d.factorial : ℝ)) * (x + d)^d := by
  have hDimensionReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hFactorialPositive : (0 : ℝ) < d.factorial := by positivity
  have hProductLower : x^(d - 1) ≤ ∏ r ∈ range (d - 1), (x + (r : ℝ)) := by
    calc
      _ = ∏ _r ∈ range (d - 1), x := by simp
      _ ≤ _ := prod_le_prod₀ (by intros; exact hx) (by
        intro r hr
        exact le_add_of_nonneg_right (Nat.cast_nonneg r))
  have hProductUpper : (∏ r ∈ range (d - 1), (x + (r : ℝ))) ≤ (x + d)^(d - 1) := by
    calc
      _ ≤ ∏ _r ∈ range (d - 1), (x + (d : ℝ)) := by
        apply prod_le_prod₀ (by intros; positivity)
        intro r hr
        have hIndexBound : r ≤ d := by
          have hRangeBound := mem_range.mp hr
          omega
        have hIndexBoundReal : (r : ℝ) ≤ d := by exact_mod_cast hIndexBound
        linarith
      _ = _ := by simp
  have hPowerIdentity (z : ℝ) : z^d = z * z^(d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hCoefficientLower : 2 * x / (d.factorial : ℝ) ≤
      (2 * x + d - 2) / d.factorial := by
    apply (div_le_div_iff_of_pos_right hFactorialPositive).2
    linarith only [hDimensionReal]
  have hCoefficientUpper : (2 * x + d - 2) / (d.factorial : ℝ) ≤
      2 * (x + d) / d.factorial := by
    apply (div_le_div_iff_of_pos_right hFactorialPositive).2
    linarith only [hDimensionReal]
  have hCoefficientNonnegative : 0 ≤ (2 * x + d - 2) / (d.factorial : ℝ) := by
    apply div_nonneg _ hFactorialPositive.le
    linarith only [hx, hDimensionReal]
  have hProductNonnegative : 0 ≤ ∏ r ∈ range (d - 1), (x + (r : ℝ)) :=
    prod_nonneg (fun r hr => add_nonneg hx (Nat.cast_nonneg r))
  -- Combine the factor bounds with the corresponding coefficient bounds.
  unfold multiplicityPolynomial
  constructor
  · calc
      _ = (2 * x / (d.factorial : ℝ)) * x^(d - 1) := by
        rw [hPowerIdentity]
        ring
      _ ≤ _ := mul_le_mul hCoefficientLower hProductLower (pow_nonneg hx _)
        hCoefficientNonnegative
  · calc
      _ ≤ (2 * (x + d) / (d.factorial : ℝ)) * (x + d)^(d - 1) :=
        mul_le_mul hCoefficientUpper hProductUpper hProductNonnegative (by positivity)
      _ = _ := by
        rw [hPowerIdentity]
        ring

/-- For positive `x`, the cumulative multiplicity through `ceil x - 1`
is at least `P(x)`. Its successor is at least `x`, so use polynomial
monotonicity followed by the exact integer interpolation formula.
The result includes integer root degrees without losing strict counting. -/
theorem multiplicityPolynomial_rounding_lower {d : ℕ} (hd : 2 ≤ d) {x : ℝ}
    (hx : 0 < x) :
    multiplicityPolynomial d x ≤ (cumulative d (⌈x⌉₊ - 1) : ℝ) := by
  rw [← multiplicityPolynomial_nat hd]
  have hRoundedSuccessorNonnegative : 0 ≤ ((⌈x⌉₊ - 1 : ℕ) : ℝ) + 1 := by positivity
  have hRoundingUpper := (strict_degree_rounding hx).2
  exact multiplicityPolynomial_monotoneOn hd hx.le hRoundedSuccessorNonnegative hRoundingUpper

/-- At a positive integer degree `κ`, the polynomial equals the cumulative
sum through `κ - 1`. The positivity hypothesis makes natural subtraction
agree with real subtraction before applying the interpolation formula. -/
theorem multiplicityPolynomial_nat_pos {d κ : ℕ} (hd : 2 ≤ d) (hκ : 1 ≤ κ) :
    multiplicityPolynomial d (κ : ℝ) = cumulative d (κ - 1) := by
  have hArgumentIdentity : ((κ - 1 : ℕ) : ℝ) + 1 = κ := by
    rw [Nat.cast_sub hκ, Nat.cast_one]
    ring
  rw [← hArgumentIdentity]
  exact multiplicityPolynomial_nat hd (κ - 1)

/-- The consecutive difference `P(J + 2) - P(J + 1)` is the numerical
multiplicity of degree `J + 1`. Rewrite both integer values as cumulative
sums and use the recurrence that adds the new last degree. -/
theorem multiplicityPolynomial_step {d : ℕ} (hd : 2 ≤ d) (J : ℕ) :
    multiplicityPolynomial d ((J : ℝ) + 2) -
      multiplicityPolynomial d ((J : ℝ) + 1) = multiplicity d (J + 1) := by
  have hArgumentIdentity : (J : ℝ) + 2 = ((J + 1 : ℕ) : ℝ) + 1 := by
    push_cast
    ring
  rw [hArgumentIdentity, multiplicityPolynomial_nat hd, multiplicityPolynomial_nat hd,
    cumulative_succ]
  push_cast
  ring

/-- Two positive continuous root degrees whose polynomial values sum to
more than `2P(κ)` force the first degree-κ block index below its limiting
level. Round each root strictly down, bound its cumulative count below
by its polynomial value, and apply the strict degree-count criterion.
This is the integer-count step used after the source's analytic estimates. -/
theorem polynomialDegrees_obstruction {d κ : ℕ} {t xN xD : ℝ}
    (hd : 2 ≤ d) (hκ : 1 ≤ κ) (ht : 0 < t)
    (hNpos : 0 < xN) (hDpos : 0 < xD)
    (hNroot : neumann ((d : ℝ) - 1) xN t = (κ : ℝ) + d - 1)
    (hDroot : dirichlet ((d : ℝ) - 1) xD t = (κ : ℝ) + d - 1)
    (hsum : 2 * multiplicityPolynomial d κ <
      multiplicityPolynomial d xN + multiplicityPolynomial d xD) :
    mixedEigenvalue d (2 * cumulative d (κ - 1)) t < (κ : ℝ) + d - 1 := by
  let p := ⌈xN⌉₊ - 1
  let q := ⌈xD⌉₊ - 1
  have hNeumannRoundingBound := multiplicityPolynomial_rounding_lower hd hNpos
  have hDirichletRoundingBound := multiplicityPolynomial_rounding_lower hd hDpos
  -- A strict polynomial excess gives a strict integer cumulative-count excess.
  rw [multiplicityPolynomial_nat_pos hd hκ] at hsum
  have hCountBoundReal : (2 : ℝ) * cumulative d (κ - 1) <
      (cumulative d p : ℝ) + cumulative d q := by linarith
  have hCountBoundNat : 2 * cumulative d (κ - 1) < cumulative d p + cumulative d q := by
    exact_mod_cast hCountBoundReal
  have hDimensionShiftPositive : (0 : ℝ) < (d : ℝ) - 1 := by
    have hDimensionReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  -- Both rounded degrees lie strictly below their roots, hence below the level.
  apply mixedEigenvalue_lt_of_degree_counts hd ht (Nat.succ_le_of_lt hCountBoundNat)
  · rw [← hNroot]
    exact neumann_strictMono_degree hDimensionShiftPositive ht (Nat.cast_nonneg p) hNpos.le
      (strict_degree_rounding hNpos).1
  · rw [← hDroot]
    exact dirichlet_strictMono_degree hDimensionShiftPositive ht (Nat.cast_nonneg q) hDpos.le
      (strict_degree_rounding hDpos).1

/-- Express the source's integer multiplicity defect `F_n` as
`P(κ + a) + P(κ - a - 1) - 2P(κ)` in ℝ.
The range `a ≤ κ - 2`, `κ ≥ 3` keeps all interpolation arguments positive
and justifies the casts of natural subtraction. This exact identity is
the starting point for the later Taylor estimates. -/
theorem crossingMultiplicityDefect_polynomial {d κ a : ℕ}
    (hd : 2 ≤ d) (hκ : 3 ≤ κ) (haκ : a ≤ κ - 2) :
    ((crossingMultiplicityDefect d κ a : ℤ) : ℝ) =
      multiplicityPolynomial d ((κ : ℝ) + a) +
      multiplicityPolynomial d ((κ : ℝ) - a - 1) -
      2 * multiplicityPolynomial d κ := by
  have hUpperInterpolation := multiplicityPolynomial_nat_pos (κ := κ + a) hd (by omega)
  have hLowerInterpolation := multiplicityPolynomial_nat_pos (κ := κ - a - 1) hd (by omega)
  have hCenterInterpolation := multiplicityPolynomial_nat_pos (κ := κ) hd (by omega)
  -- Check natural subtraction before replacing integer arguments by real shifts.
  have hArgumentIdentity : ((κ - a - 1 : ℕ) : ℝ) = (κ : ℝ) - a - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ κ - a), Nat.cast_one,
      Nat.cast_sub (by omega : a ≤ κ)]
  have hLowerIndexIdentity : κ - a - 1 - 1 = κ - a - 2 := by omega
  rw [hArgumentIdentity, hLowerIndexIdentity] at hLowerInterpolation
  push_cast at hUpperInterpolation
  rw [hUpperInterpolation, hLowerInterpolation, hCenterInterpolation]
  simp only [crossingMultiplicityDefect, Int.cast_sub, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, Int.cast_ofNat]

end Steklov
