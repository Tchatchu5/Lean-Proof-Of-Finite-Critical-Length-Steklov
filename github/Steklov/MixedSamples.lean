module

public import Steklov.OrderStatistic
public import Steklov.CountTheorem
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Finset.Prod

/-!
# Finite labelled samples of the mixed annulus expressions

This file realizes multiplicities by giving each copy of an explicit mixed
value its own label. It connects the order-statistic construction from
`OrderStatistic.lean` to the weighted counts from `SpectralCount.lean`.

Here `d = n - 1` is the boundary dimension. A label records a degree `j`,
a copy numbered below `multiplicity d j`, and a branch selector. The finite
sample includes every such label through degree `N - 1`. Different labels
may carry equal real values, so multiplicities are retained under ordering.

## Labels and counts

* `MixedLabel d` is the type of degree, copy, and branch labels.
* `mixedSample d N` is the finite prefix of those labels.
* `mixedValue d t` assigns the Dirichlet or Neumann expression at time `t`.
* `allMixedCount` is the multiplicity-weighted count at or below a level,
  allowing both branches at degree zero.

The Boolean selector is `true` for Dirichlet and `false` for Neumann.
Thus every degree contributes `2 * multiplicity d j` labels. When `d ≥ 1`,
positive multiplicities ensure the sample has at least `N` labels.

## Count conventions and the source

The number of filtered labels equals `allMixedCount`, by counting copies
within each degree and branch. When `N ≥ 1` and the level is nonnegative,
this count equals `annulusCount + 1`: the extra label is precisely the single
constant Neumann mode, whose value is zero.

This matches the source's convention in `Steklov_critical_lengths_leo_style.tex`:
the ordered family includes zero at index zero, while the count near Lemma
`counting` omits it. The statements here concern the explicit functions with
numerical multiplicities; geometric spectral identification is a separate step.
-/

@[expose] public section

namespace Steklov

open Finset

/-- A label consists of degree `j`, one of its `multiplicity d j` copies,
and a Boolean branch selector: `true` for Dirichlet and `false` for Neumann.
The dependent pair allows the number of copy labels to depend on the degree. -/
abbrev MixedLabel (d : ℕ) := Σ j : ℕ, Fin (multiplicity d j) × Bool

/-- All mixed labels of degrees `0, ..., N - 1`, including every multiplicity
copy and both branches. The sample is empty when `N = 0`. -/
noncomputable def mixedSample (d N : ℕ) : Finset (MixedLabel d) :=
  (range N).sigma (fun _ => univ)

/-- The explicit real value carried by a label at logarithmic time `t`.
Only the degree and branch affect the value; the copy coordinate records
multiplicity. The dimension parameter for the annulus formulas is `d - 1`. -/
noncomputable def mixedValue (d : ℕ) (t : ℝ) (i : MixedLabel d) : ℝ :=
  if i.2.2 then dirichlet ((d : ℝ) - 1) i.1 t else neumann ((d : ℝ) - 1) i.1 t

/-- Increasing the degree truncation only adds labels.
The degree ranges are nested, and every copy and branch is already included
at each degree present in the smaller range. -/
lemma mixedSample_mono (d : ℕ) {N M : ℕ} (hNM : N ≤ M) :
    mixedSample d N ⊆ mixedSample d M := by
  intro i hi
  exact mem_sigma.mpr ⟨(range_mono hNM) (mem_sigma.mp hi).1, mem_univ _⟩

/-- The number of labels is the sum of twice the multiplicity at each degree.
Count a dependent finite family by summing its fibre cardinalities; each
fibre is the product of the copy labels with the two Boolean branch labels. -/
lemma mixedSample_card (d N : ℕ) :
    (mixedSample d N).card = ∑ j ∈ range N, 2 * multiplicity d j := by
  simp [mixedSample, card_sigma, Fintype.card_prod, Nat.mul_comm]

/-- For `d ≥ 1`, the sample has at least as many labels as included degrees.
Every degree has positive multiplicity, so its two branches contribute at
least one label. This bound helps verify that later order-statistic ranks exist. -/
lemma mixedSample_card_ge {d N : ℕ} (hd : 1 ≤ d) : N ≤ (mixedSample d N).card := by
  rw [mixedSample_card]
  calc
    N = ∑ _j ∈ range N, 1 := by simp
    _ ≤ _ := sum_le_sum (fun j hj => by
      have hMultiplicityPositive := multiplicity_pos hd j
      omega)

/-- The weak weighted count through degree `N - 1`, permitting both branches
at degree zero. A branch contributes its entire multiplicity when its value
is at or below `level`. Thus the zero mode is counted when `N ≥ 1` and `level ≥ 0`. -/
noncomputable def allMixedCount (d N : ℕ) (t level : ℝ) : ℕ :=
  (∑ j ∈ range N, if dirichlet ((d : ℝ) - 1) j t ≤ level then multiplicity d j else 0) +
  ∑ j ∈ range N, if neumann ((d : ℝ) - 1) j t ≤ level then multiplicity d j else 0

/-- Filtering labels by `mixedValue ≤ level` gives exactly the weighted count
`allMixedCount`. Split by degree, then count the copies for each of the two
branches according to whether its value satisfies the comparison. -/
theorem mixedSample_filter_card (d N : ℕ) (t level : ℝ) :
    ((mixedSample d N).filter (fun i => mixedValue d t i ≤ level)).card =
      allMixedCount d N t level := by
  classical
  unfold mixedSample
  rw [filter_sigma, card_sigma]
  -- At each degree, either all copies of a branch are counted or none are.
  have hDegreeCount (j : ℕ) :
      ((univ : Finset (Fin (multiplicity d j) × Bool)).filter
        (fun p => mixedValue d t ⟨j, p⟩ ≤ level)).card =
      (if dirichlet ((d : ℝ) - 1) j t ≤ level then multiplicity d j else 0) +
      (if neumann ((d : ℝ) - 1) j t ≤ level then multiplicity d j else 0) := by
    rw [← univ_product_univ]
    change (((univ : Finset (Fin (multiplicity d j))) ×ˢ (univ : Finset Bool)).filter
      (fun p => (if p.2 then dirichlet ((d : ℝ) - 1) j t else
        neumann ((d : ℝ) - 1) j t) ≤ level)).card = _
    rw [filter_product_right (fun b : Bool =>
      (if b then dirichlet ((d : ℝ) - 1) j t else neumann ((d : ℝ) - 1) j t) ≤ level),
      card_product]
    by_cases hDirichlet : dirichlet ((d : ℝ) - 1) j t ≤ level <;>
      by_cases hNeumann : neumann ((d : ℝ) - 1) j t ≤ level <;>
      simp [Fintype.univ_bool, filter_insert, filter_singleton,
        hDirichlet, hNeumann, Nat.mul_two]
  simp_rw [hDegreeCount]
  rw [sum_add_distrib]
  rfl

/-- If the sample includes degree zero and the level is nonnegative,
`allMixedCount` equals `annulusCount` plus the single constant Neumann mode.

The Neumann summands agree at every positive degree. At degree zero the
value is zero and its multiplicity is one, giving the additional unit.
No restriction on time is needed for this algebraic comparison. -/
theorem allMixedCount_eq_annulusCount {d N : ℕ} (hN : 1 ≤ N) {t level : ℝ}
    (hlevel : 0 ≤ level) : allMixedCount d N t level = annulusCount d N t level + 1 := by
  classical
  have hNeumannTerm (j : ℕ) :
      (if neumann ((d : ℝ) - 1) j t ≤ level then multiplicity d j else 0) =
      (if 0 < j ∧ neumann ((d : ℝ) - 1) j t ≤ level then multiplicity d j else 0) +
      (if j = 0 then 1 else 0) := by
    cases j with
    | zero => simp [neumann_zero, hlevel]
    | succ j => simp
  unfold allMixedCount annulusCount
  simp only [sum_filter]
  simp_rw [hNeumannTerm]
  rw [sum_add_distrib]
  simp only [sum_ite_eq', mem_range, show 0 < N by omega, ite_true]
  omega

end Steklov
