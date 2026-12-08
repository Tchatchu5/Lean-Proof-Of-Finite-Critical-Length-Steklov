module

public import Steklov.ComparisonRootBounds

/-!
# A signed Taylor estimate for both comparison roots

Let `δ = w - 1` be the gap of either reference root from one. With
`q = exp (-2s)`, their fixed-point identities have the common form

`δ = ε (2 + δ) q exp (-2sδ)`,

where `ε = 1` for the Neumann root and `ε = -1` for the Dirichlet root.
The theorem below applies to any real variables satisfying this equation;
it does not require `q` to be an exponential or select either root.

## Proof outline

Assume `s, q ≥ 0`, `B ≥ 1`, `|δ| ≤ Bq ≤ 1`, and `2sBq ≤ 1`.
The last condition allows mathlib's bound
`|exp z - 1 - z| ≤ z²` at `z = -2sδ`.

First isolate the linear term and bound
`|δ - 2εq| ≤ 13B(1 + s)q²`.
Next set `E = exp (-2sδ) - 1 + 2sδ`, bounded by `4s²B²q²`.
The exact identity for the remaining error is

`δ - 2εq - (2 - 8s)q² =
  ε(1 - 4s)q(δ - 2εq) + ε(2 + δ)qE - 2εsqδ²`.

Its three terms have total absolute value at most
`(52B + 14B²)(1 + s)²q³`. The sign disappears from the common
quadratic coefficient because `|ε| = 1` implies `ε² = 1`.
This gives the source's second-order expansion with an explicit finite bound.
-/

@[expose] public section

namespace Steklov

/-- A signed fixed-point solution with `|δ| ≤ Bq` has expansion
`δ = 2εq + (2 - 8s)q²` up to the stated cubic error.
The smallness hypotheses bound the exponential argument by one. First
estimate the error after the linear term, then insert it into an exact
identity for the quadratic error and bound the three remaining terms. -/
lemma signed_root_second_order {s q δ ε B : ℝ}
    (hs : 0 ≤ s) (hq : 0 ≤ q) (hB : 1 ≤ B) (hε : |ε| = 1)
    (hδ : |δ| ≤ B * q) (hsmall : B * q ≤ 1) (hsq : 2 * s * (B * q) ≤ 1)
    (hroot : δ = ε * (2 + δ) * q * Real.exp (-2 * s * δ)) :
    |δ - 2 * ε * q - (2 - 8 * s) * q^2| ≤
      (52 * B + 14 * B^2) * (1 + s)^2 * q^3 := by
  have hBoundNonnegative : 0 ≤ B := by linarith only [hB]
  have hGapAtMostOne : |δ| ≤ 1 := hδ.trans hsmall
  have hSignSquare : ε^2 = 1 := by nlinarith only [sq_abs ε, hε]
  -- The smallness assumptions put the exponent in mathlib's Taylor interval.
  have hExponentSmall : |-2 * s * δ| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg hs]
    exact (mul_le_mul_of_nonneg_left hδ (by positivity)).trans hsq
  have hExponentialTaylorBound := Real.abs_exp_sub_one_sub_id_le hExponentSmall
  have hExponentialDifference : |Real.exp (-2 * s * δ) - 1| ≤ 4 * s * |δ| := by
    calc
      |Real.exp (-2 * s * δ) - 1| =
          |(Real.exp (-2 * s * δ) - 1 - (-2 * s * δ)) + (-2 * s * δ)| := by ring_nf
      _ ≤ |Real.exp (-2 * s * δ) - 1 - (-2 * s * δ)| + |-2 * s * δ| := abs_add_le _ _
      _ ≤ (-2 * s * δ)^2 + |-2 * s * δ| := add_le_add hExponentialTaylorBound (le_refl _)
      _ ≤ 2 * |-2 * s * δ| := by
        rw [← sq_abs]
        nlinarith only [hExponentSmall, abs_nonneg (-2 * s * δ)]
      _ = _ := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hs]
        norm_num
        ring
  have hShiftedGapBound : |2 + δ| ≤ 3 := by
    calc
      |2 + δ| ≤ |(2 : ℝ)| + |δ| := abs_add_le _ _
      _ ≤ 3 := by
        norm_num
        linarith only [hGapAtMostOne]
  have hExponentialDifferenceBound : |Real.exp (-2 * s * δ) - 1| ≤ 4 * s * (B * q) :=
    hExponentialDifference.trans (mul_le_mul_of_nonneg_left hδ (by positivity))
  -- Isolate the linear term before estimating the quadratic remainder.
  have hFirstOrderIdentity : δ - 2 * ε * q = ε * q * δ +
      ε * q * (2 + δ) * (Real.exp (-2 * s * δ) - 1) := by
    linear_combination hroot
  have hFirstOrderError : |δ - 2 * ε * q| ≤ 13 * B * (1 + s) * q^2 := by
    calc
      |δ - 2 * ε * q| ≤ |ε * q * δ| +
          |ε * q * (2 + δ) * (Real.exp (-2 * s * δ) - 1)| := by
        rw [hFirstOrderIdentity]
        exact abs_add_le _ _
      _ = q * |δ| + q * |2 + δ| * |Real.exp (-2 * s * δ) - 1| := by
        simp only [abs_mul, hε, one_mul, abs_of_nonneg hq]
      _ ≤ q * (B * q) + q * 3 * (4 * s * (B * q)) := by gcongr
      _ ≤ 13 * B * (1 + s) * q^2 := by
        nlinarith only [mul_nonneg hBoundNonnegative (sq_nonneg q),
          mul_nonneg (mul_nonneg hBoundNonnegative hs) (sq_nonneg q)]
  have hGapSquareBound : δ^2 ≤ B^2 * q^2 := by
    have hAbsoluteGapSquareBound :=
      (sq_le_sq₀ (abs_nonneg δ) (mul_nonneg hBoundNonnegative hq)).mpr hδ
    simpa only [sq_abs, mul_pow] using hAbsoluteGapSquareBound
  -- Keep the exponential Taylor remainder explicit in the second-order identity.
  let E := Real.exp (-2 * s * δ) - 1 + 2 * s * δ
  have hExponentialRemainderBound : |E| ≤ 4 * s^2 * B^2 * q^2 := by
    have hRemainderInGap : |E| ≤ 4 * s^2 * δ^2 := by
      calc
        |E| = |Real.exp (-2 * s * δ) - 1 - (-2 * s * δ)| := by
          dsimp [E]
          congr 1
          ring
        _ ≤ (-2 * s * δ)^2 := hExponentialTaylorBound
        _ = _ := by ring
    calc
      |E| ≤ 4 * s^2 * δ^2 := hRemainderInGap
      _ ≤ 4 * s^2 * (B^2 * q^2) :=
        mul_le_mul_of_nonneg_left hGapSquareBound (by positivity)
      _ = _ := by ring
  have hSecondOrderIdentity : δ - 2 * ε * q - (2 - 8 * s) * q^2 =
      ε * (1 - 4 * s) * q * (δ - 2 * ε * q) +
        ε * (2 + δ) * q * E - 2 * ε * s * q * δ^2 := by
    dsimp [E]
    linear_combination hroot + (2 - 8 * s) * q^2 * hSignSquare
  have hCoefficientBound : |1 - 4 * s| ≤ 4 * (1 + s) := by
    rw [abs_le]
    constructor <;> linarith only [hs]
  have hParameterBound : s ≤ 1 + s := by linarith
  -- Bound the three exact remainder terms, then collect their numerical constants.
  calc
    |δ - 2 * ε * q - (2 - 8 * s) * q^2| ≤
        |ε * (1 - 4 * s) * q * (δ - 2 * ε * q)| +
          |ε * (2 + δ) * q * E| + |2 * ε * s * q * δ^2| := by
      rw [hSecondOrderIdentity]
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
    _ = |1 - 4 * s| * q * |δ - 2 * ε * q| +
        |2 + δ| * q * |E| + 2 * s * q * δ^2 := by
      simp only [abs_mul, hε, one_mul, mul_one, abs_of_nonneg hq,
        abs_of_nonneg hs, abs_of_nonneg (sq_nonneg δ),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ (4 * (1 + s)) * q * (13 * B * (1 + s) * q^2) +
        3 * q * (4 * (1 + s)^2 * B^2 * q^2) +
        2 * (1 + s)^2 * q * (B^2 * q^2) := by
      gcongr
      · exact hExponentialRemainderBound.trans (by gcongr)
      · nlinarith only [sq_nonneg s, hs]
    _ = _ := by ring

end Steklov
