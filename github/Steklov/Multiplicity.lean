module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Ring

/-!
# Spherical multiplicity arithmetic

This file defines the numerical weights for spherical degrees and proves the
binomial-coefficient formula for their partial sums. These weights are used
when counting the explicit mixed annulus values with multiplicity.

## Parameters and formulas

* `d = n - 1` is the dimension of the boundary sphere.
* `j` is a nonnegative integer degree; degree zero has multiplicity one.
* `J` is the last degree included in the cumulative sum, so `cumulative d J`
  includes every degree from zero through `J`.

For positive degree `j`, the definition uses
`choose (j + d - 1) (d - 1) + choose (j + d - 2) (d - 1)`.
Pascal's identity converts the source's difference of binomial coefficients
into this sum. We handle degree zero separately, which also avoids the
truncation of subtraction in natural-number indices at that endpoint.

These definitions provide numerical multiplicities. Their identification with
the dimensions of spherical harmonic eigenspaces belongs to the geometric
spectral identification, outside this file.

## Proof outline

The main result, `cumulative_eq_choose`, is the binomial equality in the source's
Lemma `partial sums` of `Steklov_critical_lengths_leo_style.tex`:

`cumulative d J = choose (J + d) d + choose (J + d - 1) d`, for `d ≥ 1`.

The source obtains it by telescoping the difference formula. Here induction
adds one degree at a time, and two applications of Pascal's identity combine
the previous partial sum with the new multiplicity. `MultiplicityBounds.lean`
then turns this equality into a product formula and estimates.

The final results specialize to boundary dimension `d = 2`, corresponding to
the source's ambient dimension `n = 3`: `m_j = 2j + 1`, the cumulative sum is
`(J + 1)^2`, and twice the cumulative sum through degree seven is `128`.
-/

@[expose] public section

namespace Steklov

/-! ## Numerical multiplicities and their cumulative sums -/

/-- The numerical multiplicity assigned to degree `j` on a sphere of dimension `d`.

Degree zero has weight one. For a successor degree `j + 1`, the sum of two
binomial coefficients is the positive-degree formula rewritten using Pascal's
identity. The intended dimensions have `d ≥ 1`; the definition itself accepts
all natural `d`. -/
def multiplicity (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => (j + d).choose (d - 1) + (j + d - 1).choose (d - 1)

/-- The total numerical multiplicity of degrees `0, ..., J`, including the
weight one assigned to the constant mode.
`Finset.range (J + 1)` lists precisely these degrees. -/
def cumulative (d J : ℕ) : ℕ := ∑ j ∈ Finset.range (J + 1), multiplicity d j

/-- The constant mode has multiplicity one, directly by definition.
The `[simp]` attribute makes the identity available to simplification. -/
@[simp] theorem multiplicity_zero (d : ℕ) : multiplicity d 0 = 1 := rfl

/-- The cumulative sum through degree zero is one, since it includes only
the constant mode. This identity is also a simplification rule. -/
@[simp] theorem cumulative_zero (d : ℕ) : cumulative d 0 = 1 := by
  simp [cumulative]

/-! ## The exact binomial formula for the cumulative sum -/

/-- For `d ≥ 1`, the cumulative multiplicity through degree `J` is the sum
`choose (J + d) d + choose (J + d - 1) d`.

This is the first equality of the source's Lemma `partial sums`, with `d = n - 1`.
Write the positive dimension as `e + 1`, induct on `J`, add the next degree,
and use Pascal's identity twice to recover the formula at the next index. -/
theorem cumulative_eq_choose {d : ℕ} (hd : 1 ≤ d) (J : ℕ) :
    cumulative d J = (J + d).choose d + (J + d - 1).choose d := by
  -- A successor dimension makes the natural-number subtraction d - 1 explicit.
  have hdNonzero : d ≠ 0 := by omega
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hdNonzero
  induction J with
  | zero => simp [cumulative, multiplicity]
  | succ J hInduction =>
    simp only [Nat.succ_eq_add_one] at hInduction ⊢
    -- Extend the finite sum by the multiplicity of its new last degree.
    have hSumRecurrence : cumulative (e + 1) (J + 1) =
        cumulative (e + 1) J + multiplicity (e + 1) (J + 1) := by
      exact Finset.sum_range_succ _ _
    rw [hSumRecurrence, hInduction]
    simp only [multiplicity, Nat.add_sub_cancel, ← Nat.add_assoc]
    -- The two adjacent Pascal identities combine the four remaining coefficients.
    have hPascalLower := Nat.choose_succ_succ (J + e) e
    have hPascalUpper := Nat.choose_succ_succ (J + e + 1) e
    simp only [Nat.succ_eq_add_one] at hPascalLower hPascalUpper
    have hIndexRearrangement : J + 1 + e = J + e + 1 := by omega
    rw [hIndexRearrangement]
    -- After matching the indices, only addition of natural numbers remains.
    omega

/-! ## Boundary dimension two: the source's three-dimensional example -/

/-- For boundary dimension `d = 2`, the multiplicity of degree `j` is `2j + 1`.
This is the source's case `n = 3`. Degree zero is immediate; for positive
degrees the binomial coefficients have lower index one and simplify directly. -/
theorem multiplicity_two (j : ℕ) : multiplicity 2 j = 2 * j + 1 := by
  cases j with
  | zero => rfl
  | succ j =>
    simp [multiplicity]
    omega

/-- For boundary dimension `d = 2`, the cumulative sum through degree `J`
is `(J + 1)^2`. Induction adds the next odd multiplicity to the previous square. -/
theorem cumulative_two (J : ℕ) : cumulative 2 J = (J + 1) ^ 2 := by
  induction J with
  | zero => simp
  | succ J hInduction =>
    calc
      cumulative 2 (J + 1) = cumulative 2 J + multiplicity 2 (J + 1) :=
        Finset.sum_range_succ _ _
      _ = (J + 1) ^ 2 + (2 * (J + 1) + 1) := by rw [hInduction, multiplicity_two]
      _ = (J + 1 + 1) ^ 2 := by ring

/-- Twice the cumulative multiplicity through degree seven is `128` when `d = 2`.
This is the arithmetic value used for the start of the degree-eight block in
the source's dimension-three example. Substitute the square formula and
evaluate the resulting natural-number equality. -/
theorem dimension_three_block_eight : 2 * cumulative 2 7 = 128 := by
  rw [cumulative_two]
  decide

end Steklov
