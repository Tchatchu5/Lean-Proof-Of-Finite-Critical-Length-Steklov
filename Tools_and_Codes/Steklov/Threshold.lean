module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Existence and persistence of a degree threshold

This file formalizes the first paragraph of the proof of Theorem `explicit` in
`Steklov_critical_lengths_leo_style.tex`. Once comparison factors satisfy
`a^d + b^d < 2`, the source chooses a positive integer degree `κ₀` such that

`((κ₀ + c) * a + 1/2)^d + ((κ₀ + c) * b + 1/2)^d < 2 * κ₀^d`.

Dividing by `κ₀^d` gives the normalized expression defined below. Each of its
two bases consists of a constant plus a correction proportional to `1 / κ₀`.

## Parameters and mathematical role

* `d` is a natural-number exponent, equal to `n - 1` in the application.
* `c = n - 2` is the dimension shift in that application.
* `a` and `b` are comparison factors, later supplied by `rootA` and `rootB`.
* `k` is the degree variable, corresponding to the source's `κ`. The definition
  accepts real `k`; monotonicity concerns `k > 0`, and the threshold is an integer.

The normalized expression is a real quantity used in estimates for multiplicity
counts. The connection to those counts is made in `SpectralCount.lean`.

## Proof outline

For nonnegative `c`, `a`, and `b`, increasing positive `k` shrinks both
corrections. The bases remain nonnegative, so raising them to the power `d`
preserves their order. This proves that the normalized expression is
nonincreasing and explains persistence of any inequality already obtained.

Independently of these sign assumptions, the expression tends to `a^d + b^d`
along the natural numbers. If this limit is strictly below `2`, convergence
provides a threshold beyond which every value is below `2`. Taking the maximum
of that threshold and `1` makes it a positive integer. The last theorem
translates the normalized inequality back to the source's form by multiplying
by positive `k^d`.
-/

@[expose] public section

namespace Steklov

open Filter Topology

/-! ## Normalize the degree inequality and compare different degrees -/

/-- The expression obtained by dividing the source's degree inequality by `k^d`.

For positive `k`, each base is a comparison factor plus a correction of order
`1 / k`. The definition accepts all real arguments; the lemmas state the domain
conditions needed for comparisons or for reversing the normalization. -/
noncomputable def normalizedCount (d : ℕ) (c a b k : ℝ) : ℝ :=
  (a + (c * a + 1 / 2) / k) ^ d + (b + (c * b + 1 / 2) / k) ^ d

/-- For nonnegative `c`, `a`, and `b`, the normalized expression is
nonincreasing on the positive real degrees.

If `0 < k ≤ l`, each nonnegative correction divided by `l` is at most the
same correction divided by `k`. Compare the nonnegative bases, raise them to
the natural-number power `d`, and add the resulting inequalities. -/
theorem normalizedCount_antitone (d : ℕ) {c a b : ℝ}
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    AntitoneOn (normalizedCount d c a b) (Set.Ioi 0) := by
  intro k hk l hl hkl
  have hkPositive : 0 < k := hk
  have hlPositive : 0 < l := hl
  have hFirstCorrectionNonnegative : 0 ≤ c * a + 1 / 2 := by positivity
  have hSecondCorrectionNonnegative : 0 ≤ c * b + 1 / 2 := by positivity
  -- A larger positive denominator makes each correction smaller.
  have hFirstCorrectionOrder := div_le_div_of_nonneg_left hFirstCorrectionNonnegative
    hkPositive hkl
  have hSecondCorrectionOrder := div_le_div_of_nonneg_left hSecondCorrectionNonnegative
    hkPositive hkl
  have hFirstBaseOrder :
      a + (c * a + 1 / 2) / l ≤ a + (c * a + 1 / 2) / k := by
    linarith only [hFirstCorrectionOrder]
  have hSecondBaseOrder :
      b + (c * b + 1 / 2) / l ≤ b + (c * b + 1 / 2) / k := by
    linarith only [hSecondCorrectionOrder]
  -- Natural powers preserve order on nonnegative bases; then add the two bounds.
  have hFirstPowerOrder := pow_le_pow_left₀ (by positivity) hFirstBaseOrder d
  have hSecondPowerOrder := pow_le_pow_left₀ (by positivity) hSecondBaseOrder d
  exact add_le_add hFirstPowerOrder hSecondPowerOrder

/-! ## Convergence gives a positive integer threshold -/

/-- Along the natural-number degrees, the normalized expression tends to
`a^d + b^d` for arbitrary real `c`, `a`, and `b`.

Both corrections tend to zero because `1 / k` does. The limit laws for sums
and natural powers then give the stated limit; no sign assumptions are needed. -/
theorem normalizedCount_limit (d : ℕ) (c a b : ℝ) :
    Tendsto (fun k : ℕ => normalizedCount d c a b k) atTop (𝓝 (a ^ d + b ^ d)) := by
  have hInverseLimit : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  -- Multiplying by the fixed correction coefficients still gives a zero limit.
  have hFirstCorrectionLimit := (tendsto_const_nhds (x := c * a + 1 / 2)).mul hInverseLimit
  have hSecondCorrectionLimit := (tendsto_const_nhds (x := c * b + 1 / 2)).mul hInverseLimit
  have hFirstPowerLimit := ((tendsto_const_nhds (x := a)).add hFirstCorrectionLimit).pow d
  have hSecondPowerLimit := ((tendsto_const_nhds (x := b)).add hSecondCorrectionLimit).pow d
  simpa [normalizedCount, div_eq_mul_inv] using hFirstPowerLimit.add hSecondPowerLimit

/-- A strict limiting deficit `a^d + b^d < 2` gives a positive integer `k₀`
such that the normalized inequality holds for every integer `k ≥ k₀`.

Convergence places all sufficiently late values below `2`. Enlarge the resulting
threshold to at least `1`. This existence statement needs no sign assumptions
on `c`, `a`, or `b`, and does not assert that the threshold is the least one. -/
theorem exists_degree_threshold (d : ℕ) (c a b : ℝ) (h : a ^ d + b ^ d < 2) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → normalizedCount d c a b k < 2 := by
  have hEventuallyBelow : ∀ᶠ k : ℕ in atTop, normalizedCount d c a b k < 2 :=
    (normalizedCount_limit d c a b).eventually (eventually_lt_nhds h)
  obtain ⟨K, hBeyondK⟩ := eventually_atTop.mp hEventuallyBelow
  -- max K 1 retains the eventual inequality and guarantees a positive degree.
  refine ⟨max K 1, le_max_right _ _, ?_⟩
  intro k hk
  have hkBeyondK : K ≤ k := (le_max_left K 1).trans hk
  exact hBeyondK k hkBeyondK

/-! ## Return to the original degree inequality -/

/-- For positive real `k`, the normalized bound is equivalent to the source's
degree inequality with right-hand side `2 * k^d`.

Write each base over the common denominator `k`, move the natural powers through
division, and combine the fractions. Multiplication by positive `k^d` preserves
the strict inequality. No sign assumptions on `c`, `a`, or `b` are required. -/
theorem normalizedCount_lt_iff (d : ℕ) (c a b : ℝ) {k : ℝ} (hk : 0 < k) :
    normalizedCount d c a b k < 2 ↔
      ((k + c) * a + 1 / 2) ^ d + ((k + c) * b + 1 / 2) ^ d < 2 * k ^ d := by
  have hFirstBaseIdentity :
      a + (c * a + 1 / 2) / k = ((k + c) * a + 1 / 2) / k := by
    field_simp [hk.ne']
    ring
  have hSecondBaseIdentity :
      b + (c * b + 1 / 2) / k = ((k + c) * b + 1 / 2) / k := by
    field_simp [hk.ne']
    ring
  rw [normalizedCount, hFirstBaseIdentity, hSecondBaseIdentity, div_pow, div_pow, ← add_div,
    div_lt_iff₀ (pow_pos hk d)]

end Steklov
