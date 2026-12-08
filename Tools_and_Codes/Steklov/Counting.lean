module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.Linarith

/-!
# The counting principle for an ordered finite list

This file proves the order-theoretic content of Lemma `counting` in
`Steklov_critical_lengths_leo_style.tex`. The lemmas apply to any nondecreasing
sequence in a linearly ordered type and count entries in its first `N` positions.

## Indices and the spectral application

* `v : ℕ → α` is a nondecreasing sequence, expressed by `Monotone v`.
* `α` here denotes the ordered type of its values, such as ℝ; it is a type
  parameter, rather than the dimension parameter used in the annulus formulas.
* `N` is the length of the counted prefix, with indices `0, ..., N - 1`.
* `k ≥ 1` is a one-based rank, so its entry has the zero-based index `k - 1`.
* `level` is the value against which entries are compared.

In the intended application, the entries represent positive eigenvalues already
repeated according to multiplicity, with the zero mode omitted. The lemmas
themselves need only the order and monotonicity assumptions; they establish
the counting implications for an ordered family.

## The two counting arguments

If fewer than `k` entries of a prefix of length `N ≥ k` are at or below
`level`, then its `k`th entry is strictly above `level`. Otherwise the first
`k` entries would all be at or below the level, contradicting that count.

If at least `k` counted entries are strictly below `level`, then the `k`th
entry is strictly below it. Otherwise every such counted entry would have
index strictly smaller than `k - 1`, leaving at most `k - 1` possible positions.

Both proofs compare finite sets of indices and then their cardinalities.
The weak comparison in the first count and strict comparison in the second
are what give the strict conclusions, including when values are repeated.
-/

@[expose] public section

namespace Steklov

variable {α : Type*} [LinearOrder α]

/-! ## A small weak count puts the ranked entry above the level -/

/-- If a counted prefix contains the `k`th entry but fewer than `k` entries
are at or below `level`, then `level < v (k - 1)`.

Assume the ranked entry is at or below the level. Monotonicity then puts
every index in `range k` in the counted set. This gives at least `k` counted
entries, contradicting `hcount`. The assumption `k ≤ N` ensures that all
these first `k` indices belong to the prefix being counted. -/
theorem counting_above {v : ℕ → α} (hv : Monotone v) {N k : ℕ}
    (hk : 1 ≤ k) (hkN : k ≤ N) {level : α}
    (hcount : ((Finset.range N).filter (fun j => v j ≤ level)).card < k) :
    level < v (k - 1) := by
  by_contra hNotAbove
  have hRankAtOrBelow : v (k - 1) ≤ level := le_of_not_gt hNotAbove
  -- Every one of the first k indices would then satisfy the counted inequality.
  have hInitialSegmentIncluded :
      Finset.range k ⊆ (Finset.range N).filter (fun j => v j ≤ level) := by
    intro j hj
    have hjBeforeK : j < k := Finset.mem_range.mp hj
    have hjInPrefix : j < N := hjBeforeK.trans_le hkN
    have hjAtOrBeforeRank : j ≤ k - 1 := by omega
    have hValueAtOrBelow : v j ≤ level := (hv hjAtOrBeforeRank).trans hRankAtOrBelow
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjInPrefix, hValueAtOrBelow⟩
  -- Inclusion gives k ≤ count, in conflict with the assumed count < k.
  have hCountLower := Finset.card_le_card hInitialSegmentIncluded
  simp only [Finset.card_range] at hCountLower
  omega

/-! ## A large strict count puts the ranked entry below the level -/

/-- If at least `k` counted entries are strictly below `level`, then
`v (k - 1) < level`.

Assume instead that the ranked entry is at or above the level. Monotonicity
forces every entry strictly below the level to have index in `range (k - 1)`.
That set has only `k - 1` elements, contradicting the lower bound `k`.
The count hypothesis supplies the required number of entries, so no separate
assumption `k ≤ N` is needed here. -/
theorem counting_below {v : ℕ → α} (hv : Monotone v) {N k : ℕ}
    (hk : 1 ≤ k) {level : α}
    (hcount : k ≤ ((Finset.range N).filter (fun j => v j < level)).card) :
    v (k - 1) < level := by
  by_contra hNotBelow
  have hRankAtOrAbove : level ≤ v (k - 1) := le_of_not_gt hNotBelow
  -- Every counted index must occur strictly before the ranked entry.
  have hCountedIndicesBeforeRank :
      (Finset.range N).filter (fun j => v j < level) ⊆ Finset.range (k - 1) := by
    intro j hj
    have hValueStrictlyBelow : v j < level := (Finset.mem_filter.mp hj).2
    apply Finset.mem_range.mpr
    by_contra hNotBeforeRank
    have hRankBeforeIndex : k - 1 ≤ j := le_of_not_gt hNotBeforeRank
    have hRankValueBelowIndex : v (k - 1) ≤ v j := hv hRankBeforeIndex
    have hValueAtOrAbove : level ≤ v j := hRankAtOrAbove.trans hRankValueBelowIndex
    exact (not_lt_of_ge hValueAtOrAbove) hValueStrictlyBelow
  -- There can be at most k - 1 counted indices, contradicting count ≥ k.
  have hCountUpper := Finset.card_le_card hCountedIndicesBeforeRank
  simp only [Finset.card_range] at hCountUpper
  omega

end Steklov
