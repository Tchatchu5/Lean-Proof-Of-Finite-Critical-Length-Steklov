# Reading and readability-review guide

This guide organizes a file-by-file English readability pass over the existing
formalization. The 88 Lean modules already belong to the verified project.
The checkboxes below track the **readability pass**, not whether a theorem is
proved. An unchecked file has not yet received this new editorial review.

## Current stage

**Stages 1–88 are complete: `Annulus.lean`, `Hyperbolic.lean`,
`DegreeMonotonicity.lean`, `Roots.lean`, `RootFunctions.lean`, `PowerGap.lean`,
`Threshold.lean`, `Localization.lean`, `Multiplicity.lean`, `MultiplicityBounds.lean`,
`Blocks.lean`, `MultiplicityConvexity.lean`, `Counting.lean`, `SpectralCount.lean`,
`FullCount.lean`, `CountTheorem.lean`, `StrictCounting.lean`,
`ContinuousObstruction.lean`, `OrderStatistic.lean`, `MixedSamples.lean`,
`MixedSpectrum.lean`, `SpectrumContinuity.lean`, `SpectrumInfinity.lean`,
`SpectrumZero.lean`, `Attainment.lean`, `MixedMain.lean`, `Warping.lean`,
`WarpedEnergy.lean`, `Crossings.lean`, `TwoCrossings.lean`,
`CrossingEstimates.lean`, `CrossingRemainder.lean`, `CrossingLogSizes.lean`,
`UniformCrossing.lean`, `MultiplicityPolynomial.lean`,
`MultiplicityDerivatives.lean`, `MultiplicityMoments.lean`,
`MultiplicityHigherDerivatives.lean`, `MultiplicityDerivativeBounds.lean`,
`QuadraticTaylor.lean`, `MultiplicityTaylor.lean`,
`MultiplicityNormalization.lean`, `MultiplicityGrowth.lean`,
`NormalizedMultiplicity.lean`, `UniformMultiplicityDefect.lean`,
`MultiplicityLowerGrowth.lean`, `LowerTaylor.lean`,
`MultiplicityCurvature.lean`, `PolynomialPairTaylor.lean`,
`BlockLogBounds.lean`, `LogFactorial.lean`, `BlockAsymptotic.lean`,
`ExponentialDegrees.lean`, `TransitionRounding.lean`,
`TransitionOffsetLimits.lean`, `TransitionLogLimits.lean`,
`TransitionRanges.lean`, `TransitionRemainders.lean`, `TransitionSigns.lean`,
`FavourableTransition.lean`, `FastDegreeSequences.lean`,
`SequenceOffsetLimits.lean`, `SequenceRanges.lean`, `SequenceLogBounds.lean`,
`SequenceRemainders.lean`, `SequenceSigns.lean`,
`UniformFavourableTransition.lean`, `ContinuousDegrees.lean`,
`ContinuousDegreeComparison.lean`, `CenteredDegreeComparison.lean`,
`ComparisonRootBounds.lean`, `RootTaylor.lean`, `UniformRootExpansion.lean`,
`RootExpansionRange.lean`, `EarlyObstruction.lean`, `IntermediateRootRange.lean`,
`ComparisonRootMoments.lean`, `IntermediatePairGain.lean`, `IntermediateCoarse.lean`,
`TransitionPairCriterion.lean`, `NearTransitionRange.lean`,
`NearTransitionObstruction.lean`, `LateObstructionEstimate.lean`,
`LateObstructionLimits.lean`, `LateObstruction.lean`, `ObstructedTransition.lean`,
`MixedCriticalIndex.lean`, and `SharpCriticalIndex.lean`.**

The definitions, public theorem names, and existing theorem statements are
preserved. The proof steps have mathematical names, and English comments explain
the arguments. In `Annulus.lean`, a shared private lemma isolates positivity of
the Neumann denominator. In `Hyperbolic.lean`, all 12 existing declaration headers
are unchanged; the derivative and monotonicity proofs now expose the sign
arguments and the hyperbolic identities they use.

In `DegreeMonotonicity.lean`, all three existing declaration headers are
unchanged. The Dirichlet proof now separates the change of variable from the
profile comparison. The Neumann proof explains the quotient rule, the signs of
the derivative terms, and why the conclusion includes degree zero.

In `Roots.lean`, all three existing declaration headers are unchanged. The
proofs now separate continuity, the endpoint signs, root existence, strict
interval bounds, and normalization. The final theorem explains why the chosen
parameter supplies the cutoff required by the power comparison.

In `RootFunctions.lean`, both definition bodies and all existing declaration
headers are unchanged. English documentation explains the root selection,
zero extensions, specifications, equations, uniqueness, and power deficit.
The general-cutoff proof now names the positivity facts and the profile
comparison that verifies the hypothesis of `PowerGap.lean`.

In `PowerGap.lean`, all four existing declaration headers are unchanged.
The proof now separates the logarithmic estimate, the strict comparison of
weighted gaps, the bounds for changes in powers, and normalization. The
documentation explains how induction replaces the source's integral estimates.

In `Threshold.lean`, the definition body and all five declaration headers are
unchanged. The explanations distinguish monotonicity under nonnegative
parameters from convergence and eventual validity for arbitrary real
parameters. The threshold construction and reversal of normalization are
written as explicit steps.

In `Localization.lean`, the definition body and all seven declaration headers
are unchanged. The proofs now name the positive denominators, dimension
corrections, profile inequalities, and steps that undo the scaling. English
comments connect both degree bounds to the source's localization argument.

In `Multiplicity.lean`, both definition bodies and all eight declaration
headers are unchanged. The documentation explains the indexing, the
positive-degree binomial formula, the cumulative-sum induction, and the
dimension-three arithmetic. Named Pascal identities and a direct chain of
equalities make the proofs easier to follow.

In `MultiplicityBounds.lean`, all six declaration headers, including the
private helper, are unchanged. The explanations separate the natural-number
product identity, its conversion to real coefficients, the mean inequality,
and the two final bounds. Intermediate facts identify the factors, their
sum and signs, and the coefficient estimates.

In `Blocks.lean`, the definition body and all ten declaration headers are
unchanged. English comments explain positivity, cumulative growth, and the
least-degree construction. The lower-bound proof names its existence witness
and chosen degree, replacing the repeated expanded `Nat.find` expressions.

In `MultiplicityConvexity.lean`, all four theorem headers are unchanged.
The explanations expose the positive binomial increment, the single balancing
step, and the induction on the smaller degree's deficit. The final proof
separates the extra unit at the minimizing pair from the general pair bound.
Comments also explain the repair that avoids negative indices in the original
source's preliminary reduction; the LaTeX paragraph now uses this repaired argument.

In `Counting.lean`, both theorem headers and the ordered-type assumptions are
unchanged. English explanations cover the zero-based indices, the one-based
rank, the strict and weak counts, and the two set inclusions. Intermediate
facts now name the index comparisons and their consequences for entry values.

In `SpectralCount.lean`, both definition bodies and all ten declaration
headers are unchanged. English documentation connects localization to the
finite-set multiplicity estimate and explains the count deficit, existence
of certificates, and persistence of the least positive certificate. The
mathematical review found no new error in this argument.

In `FullCount.lean`, both definition bodies and all six declaration headers
are unchanged. The explanations separate the two branch bounds, natural-number
rounding, and equality of the filtered degree sets beyond the cutoff. The
review found no mathematical error in this step.

In `CountTheorem.lean`, all three definition bodies and all nine declaration
headers are unchanged. The documentation distinguishes ambient and boundary
dimensions, explains the sufficient index bound and the test length, and
traces the final strict count inequality through the block boundaries. The
review found no mathematical error in this step.

Stages 17–19 were reviewed as one batch. In `StrictCounting.lean`, all five
declaration headers are unchanged; the comments explain branch-labelled
counts, the single zero mode, and the initial degree ranges. In
`ContinuousObstruction.lean`, both declaration headers are unchanged and the
rounding proof explicitly preserves strict comparisons at integer roots. In
`OrderStatistic.lean`, all twelve declaration headers and both definition
bodies are unchanged; the documentation explains the min-max construction,
exact counting, stability, continuity, and limits with labelled multiplicities.
The review found no new mathematical error requiring a LaTeX correction.

Stages 20–22 were reviewed as one batch. In `MixedSamples.lean`, all nine
declaration headers and all data definitions are unchanged; the comments
explain the labels, weighted counts, and zero-mode conversion. In
`MixedSpectrum.lean`, all nine declaration headers and both definition bodies
are unchanged; the finite construction and its stability argument are now
explicit. In `SpectrumContinuity.lean`, all six declaration headers are
unchanged; the proof separates branch continuity from the fixed-sample
reduction on an interval of positive times. No new mathematical error
requiring a LaTeX correction was found in this batch.

Stages 23–25 were reviewed as one batch. In `SpectrumInfinity.lean`, all nine
declaration headers and the definition body are unchanged; the comments
explain the individual limits, exact block counts, and fixed-sample limit.
In `SpectrumZero.lean`, all six declaration headers are unchanged, with an
explicit finite Neumann sum supplying the squeeze bound. In `Attainment.lean`,
the theorem header is unchanged and the compact interval and global comparison
are presented separately. No mathematical error requiring a LaTeX correction
was found in this batch.

Stages 26–28 were reviewed as one batch. In `MixedMain.lean`, all five
declaration headers and both definition bodies are unchanged; the proof
explains the maximizing-time construction, transfer to length, and supremum
identification. In `Warping.lean`, all seventeen declaration headers and both
definition bodies are unchanged, with English explanations of the profile and
density estimates. In `WarpedEnergy.lean`, all eight declaration headers and
the definition body are unchanged; the continuous and integrable coefficient
arguments now separate integrability, pointwise comparison, and integration.
No new mathematical error requiring a LaTeX correction was found in this batch.

Stages 29–31 were reviewed as one batch. In `Crossings.lean`, all twelve
declaration headers and both definition bodies are unchanged; the proof
separates ratio positivity, exponentiation, substitution, and uniqueness.
In `TwoCrossings.lean`, all six declaration headers and both definition bodies
are unchanged; the comments explain the midpoint test, degree cutoffs, and
the single zero mode that makes the count deficit strict. In
`CrossingEstimates.lean`, all seven declaration headers and both definition
bodies are unchanged; the logarithmic remainder and exact decompositions
now expose their domain and sign conditions. No new mathematical error
requiring a LaTeX correction was found in this batch.

Stages 32–34 were reviewed as one batch. Each of `CrossingRemainder.lean`,
`CrossingLogSizes.lean`, and `UniformCrossing.lean` keeps both existing
declaration headers unchanged. The proofs now name the individual logarithmic
errors, relative perturbation bounds, reciprocal remainders, and the five
contributions to the full crossing error. English comments explain the exact
cancellations and the final normalization. The finite error estimate is
coarser than the source's displayed remainder, but its sufficiency for the
later asymptotic conclusion is already verified in `TransitionRemainders.lean`
and `SequenceRemainders.lean`. No new mathematical error requiring a LaTeX
correction was found in this batch.

Stages 35–37 were reviewed as one batch. In `MultiplicityPolynomial.lean`,
all eleven declaration headers and the definition body are unchanged; the
comments explain interpolation, factor comparisons, strict rounding, and
the polynomial expression for the defect. In `MultiplicityDerivatives.lean`,
all seven declaration headers and the definition body are unchanged; the
proof separates the logarithmic product rule from the sum of reciprocal
shift errors. In `MultiplicityMoments.lean`, all six declaration headers
(including the private helper) and the definition body are unchanged;
the comments explain the factor count, the moment derivative rule, and
the nonnegative cross terms used later for convexity. The previously
recorded missing divisor `n - 2` in a LaTeX multiplicity formula has now
been corrected in the source, with its initial display written using the
same normalized binomial formula. No Lean theorem statement was changed.

Stages 38–40 were reviewed as one batch. In
`MultiplicityHigherDerivatives.lean`, all eight declaration headers are
unchanged; the proofs explain differentiation through the moments, equality
near positive points, the second-derivative sign, and the uniform derivative
bounds. In `MultiplicityDerivativeBounds.lean`, all three declaration headers
(including the private helper) are unchanged; the argument separates the two
moment deficits before comparing `P''/P` with `d(d - 1)/x²`. In
`QuadraticTaylor.lean`, the theorem header is unchanged; the proof separates
the coincident-endpoint case, within-derivative conversion, and the Lagrange
remainder for either direction of increment. No new mathematical error
requiring a LaTeX correction was found in this batch.

Stages 41–43 were reviewed as one batch. In `MultiplicityTaylor.lean`,
all four declaration headers are unchanged; the proofs explain the common
positive interval, the two Taylor increments, and their exact coefficient
cancellations. In `MultiplicityNormalization.lean`, all four declaration
headers are unchanged; the argument exposes the weighted count bound,
mean-value point, derivative variation, and division by the positive discrete
multiplicity. In `MultiplicityGrowth.lean`, all three declaration headers
are unchanged; the comments explain the factor comparisons and the passage
from a power ratio to an exponential and then a factor of two. No new
mathematical error requiring a LaTeX correction was found in this batch.

Stages 44–46 were reviewed as one batch. In `NormalizedMultiplicity.lean`,
the theorem header is unchanged; the comments explain the exact normalization
identity and its two error contributions. In `UniformMultiplicityDefect.lean`,
all three declaration headers are unchanged; the proofs expose interval
control, the normalized cubic coefficient, the four terms in the defect
error, and the final integer sign test. In `MultiplicityLowerGrowth.lean`,
both declaration headers are unchanged; the explanations separate affine
factor comparisons, the dilation margin, and the strict gain from Bernoulli's
inequality. The early gain already holds for `κ ≥ d²`, without requiring an
exponential degree. No new mathematical error requiring a LaTeX correction
was found in this batch.

Stages 47–49 were reviewed as one batch. In `LowerTaylor.lean`, the
theorem header is unchanged; the proof separates equal endpoints, ordinary
and within derivatives, and the lower curvature bound at the Lagrange
remainder point. In `MultiplicityCurvature.lean`, all three declaration
headers are unchanged; the explanations distinguish the first-derivative
bound, a positive uniform second-derivative bound above the center, and
the tangent bound between any two positive points. In
`PolynomialPairTaylor.lean`, the lemma header is unchanged; the proof
explains the common positive interval, the single-point coefficient `16`,
and the final two-point loss `32`, while retaining both increment sums.
No new mathematical error requiring a LaTeX correction was found in this batch.

Stages 50–52 were reviewed as one batch. In `BlockLogBounds.lean`, the
theorem header is unchanged; the proof separates positivity, the logarithmic
product formulas, and the ratio bound giving the uniform finite error.
In `LogFactorial.lean`, the theorem header is unchanged; the comments
explain Mathlib's Stirling normalization, the vanishing correction terms,
and the exact logarithmic rearrangement for positive dimensions. In
`BlockAsymptotic.lean`, both theorem headers are unchanged; the proof
separates the squeezed error from the degree and factorial contributions,
explaining the coefficient `1 + c` and its quarter-scale specialization.
No new mathematical error requiring a LaTeX correction was found in this batch.

Stages 53–55 were reviewed as one batch. In `ExponentialDegrees.lean`,
all seven declaration headers and both definition bodies are unchanged;
the comments explain the floor squeeze, eventual positivity, and polynomial
decay relative to the degree and its square root. In
`TransitionRounding.lean`, all five declaration headers and the definition
body are unchanged; the argument traces the half-unit error through squaring
and division. In `TransitionOffsetLimits.lean`, all fourteen declaration
headers and all three definition bodies are unchanged; the explanations
separate the target ratio, the second-order rounding error, the normalized
ratio limits, and inverse-offset decay. No new mathematical error requiring
a LaTeX correction was found in this batch.

Stages 56–58 were reviewed as one batch. In `TransitionLogLimits.lean`,
all five declaration headers and the definition body are unchanged; the
proofs explain the exact logarithmic identity and its centered and normalized
limits. In `TransitionRanges.lean`, all five declaration headers are
unchanged; the comments trace the ratio decay to the eventual integer ranges
and justify the real form of the crossing gap. In `TransitionRemainders.lean`,
all eight declaration headers and both definition bodies are unchanged;
the proofs separate decay of the explicit bounds from decay of the actual
errors, with the dimension shift made explicit. A redundant local algebraic
calculation was removed. No new mathematical error requiring a LaTeX
correction was found in this batch.

Stages 59–61 were reviewed as one batch. In `TransitionSigns.lean`,
all three theorem headers are unchanged; the proofs explain the leading
expressions behind the two sign limits and remove the positive normalization
factors explicitly. In `FavourableTransition.lean`, all three theorem headers
are unchanged; the comments trace the parameter choice to favourable
crossings, a finite maximum in the selected block, and the change from time
to length. In `FastDegreeSequences.lean`, all six lemma headers and the
`FastDegrees` structure fields are unchanged; English comments explain the
growth condition, root-scale decay, and the fourth-root factorization that
absorbs logarithms without an upper bound on degrees. No new mathematical
error requiring a LaTeX correction was found in this batch.

Stages 62–64 were reviewed as one batch. In `SequenceOffsetLimits.lean`,
all ten declaration headers and both definition bodies are unchanged;
the explanations trace the finite rounding bound to second-order offset
limits using the abstract fast-degree hypotheses. In `SequenceRanges.lean`,
all four declaration headers are unchanged; the argument exposes the
ratio limits and their eventual integer consequences. In
`SequenceLogBounds.lean`, all six declaration headers and both definition
bodies are unchanged; the comments distinguish logarithmic size control
from the separate scale lower bound used for the sign. No new mathematical
error requiring a LaTeX correction was found in this batch.

Stages 65–67 were reviewed as one batch. In `SequenceRemainders.lean`,
all eight declaration headers and both definition bodies are unchanged;
the comments explain remainder decay through weighted logarithmic bounds
and the final squeeze of the actual errors. In `SequenceSigns.lean`, all
three theorem headers are unchanged; the proof exposes a convergent lower
expression for the scaled gap, avoiding a scale-limit assumption. In
`UniformFavourableTransition.lean`, all six declaration headers and the
definition body are unchanged; the explanations trace bad-degree selection,
the strict scale slack, uniform crossings, and transfer from blocks to all
later indices. The already-recorded floor-threshold gap in the LaTeX proof
has now been repaired using an intermediate constant `1/4 < C₀ < C`, matching
the existing Lean argument. The theorem statements are unchanged.

Stages 68–70 were reviewed as one batch. In `ContinuousDegrees.lean`, all
six theorem headers are unchanged; the explanations distinguish unconditional
Neumann root existence from the Dirichlet existence criterion, then derive
the exact Dirichlet formula and ordering in time. In
`ContinuousDegreeComparison.lean`, both declaration headers are unchanged;
the proof separates the rational comparison from testing a reference degree.
In `CenteredDegreeComparison.lean`, the theorem header is unchanged; named
identities retain the common center before comparing the tanh profiles.
No new mathematical error requiring a LaTeX correction was found in this batch.

Stages 71–73 were reviewed as one batch. In `ComparisonRootBounds.lean`,
all five declaration headers are unchanged; the comments explain the exact
fixed-point identities, exponential gap bounds, and a lower Neumann gap.
In `RootTaylor.lean`, the theorem header is unchanged; the proof now separates
exponential control, first-order error, the exact second-order identity,
and its three remainder bounds, sharing the squared-gap estimate. In
`UniformRootExpansion.lean`, all six declaration headers and the constant's
definition body are unchanged; the explanations identify the two signs and
the cancellation of the linear terms. No mathematical error requiring a
LaTeX correction was found in this batch.

Stages 74–76 were reviewed as one batch. In `RootExpansionRange.lean`, all
three declaration headers are unchanged; the comments distinguish decay at
the moving endpoint from uniform control over every larger parameter. In
`EarlyObstruction.lean`, all four declaration headers are unchanged; named
steps explain the strict integer count, the reference-time test degree,
time monotonicity, and the eventual degree bound. In
`IntermediateRootRange.lean`, all four declaration headers and the remainder
constant's definition body are unchanged; the explanations trace the weight
estimate through three explicit tolerances. No mathematical error requiring
a LaTeX correction was found in this batch.

Stages 77–79 were reviewed as one batch. In `ComparisonRootMoments.lean`,
both declaration headers are unchanged; the explanations distinguish the
signed sum of shifts from the sum of their squares and identify the error
directions needed for each. In `IntermediatePairGain.lean`, the theorem
header is unchanged; the proof isolates curvature on the upper interval,
the possible linear loss, and the strict dimensional margin. In
`IntermediateCoarse.lean`, all three declaration headers are unchanged;
the root hypotheses now have individual names, and the proof separates
comparison shifts, transfer to actual degrees, counting, and the eventual
time range. No mathematical error requiring a LaTeX correction was found
in this batch.

Stages 80–82 were reviewed as one batch. In `TransitionPairCriterion.lean`,
the theorem header is unchanged; the proof now derives margin positivity
early, separates the linear and quadratic contributions, and compares the
four normalized losses with the sharp leading coefficient. Two unused
square comparisons were removed. In `NearTransitionRange.lean`, all three
declaration headers and the error constant's definition body are unchanged;
the comments trace the common exponential envelope through the two
smallness bounds. In `NearTransitionObstruction.lean`, all three declaration
headers are unchanged; the root conditions have individual names, and the
steps distinguish the finite gain, transfer to actual roots, and uniform
application. No mathematical error requiring a LaTeX correction was found
in this batch.

Stages 83–85 were reviewed as one batch. In `LateObstructionEstimate.lean`,
all four declaration headers and the deficit bound's definition body are
unchanged; the proof explains the decreasing envelope and how the strict
Neumann comparison preserves strict counting even at an envelope bound
equal to one. In `LateObstructionLimits.lean`, all six declaration headers
and both definition bodies are unchanged; named factors separate the
limiting leading term from the vanishing cubic remainder. In
`LateObstruction.lean`, all three declaration headers are unchanged;
the explanations trace the endpoint range, uniform application, and explicit
positive margin below `1/4`. No mathematical error requiring a LaTeX
correction was found. A stale sentence in `FORMALIZATION.md` describing
the below-quarter proof as only partly complete was corrected to match
the already verified full result.

Stages 86–88 complete the readability pass. In `ObstructedTransition.lean`,
all three declaration headers are unchanged; the comments explain the
uniform case split and why half the late margin absorbs the centered-time
shift. In `MixedCriticalIndex.lean`, all nine declaration headers and both
definition bodies are unchanged; the explanations distinguish finite global
attainment from strict gain, describe the least tail threshold, and trace
its logarithmic upper bound. A local predecessor identity makes the natural
subtraction step explicit. In `SharpCriticalIndex.lean`, all eight declaration
headers are unchanged; the proofs separate nonattainment, equality of the
global bound with the limit, the lower index comparison, and the final
logarithmic sandwich. No mathematical error requiring a LaTeX correction
was found in this batch.

**All 88 mathematical Lean modules have now received the English readability
review.** The exact verified scope and the remaining geometric identification
are described in [FORMALIZATION.md](FORMALIZATION.md). Completing this editorial
pass does not change that scope.

## How to read the first file

Open [Annulus.lean](Steklov/Annulus.lean). Its order follows the mathematical proof:

| Declarations | Meaning and proof idea |
| --- | --- |
| `dirichlet`, `neumann` | Define the two explicit expressions in real degree and logarithmic radius. |
| `radius_gt_one` | A positive exponent gives an exponential factor greater than one. |
| `neumann_denominator_pos` | The denominator is a sum of nonnegative terms and a positive dimension term. |
| `dirichlet_gap`, `neumann_gap` | Rewrite each branch around the level `x + α`; clear denominators and check algebra. |
| `dirichlet_gt_limit`, `neumann_lt_limit` | The correction terms put the two branches above and below that level. |
| `neumann_zero`, `neumann_pos` | Distinguish the constant zero mode from the positive-degree branch. |
| `dirichlet_strictAnti`, `neumann_strictMono` | Increasing time enlarges the denominators and shrinks the corrections. |
| `dirichlet_tendsto`, `neumann_tendsto` | The correction fractions tend to zero as their denominators diverge. |

Here `α = n - 2`, `x` is a real degree, and `t = log(1 + L/2)`. Many later files
instead use `d = n - 1`, the dimension of the boundary sphere. Thus `α = d - 1`.

Some Lean notation in this file:

- `Set.Ioi 0` is the open interval of positive real numbers.
- `StrictMonoOn` means strictly increasing on the specified domain.
- `StrictAntiOn` means strictly decreasing on that domain.
- `Tendsto f atTop (𝓝 a)` means that f(t) tends to a as t tends to infinity.

In VS Code, place the cursor after each `have` to inspect the intermediate facts.
The documentation before a declaration explains its mathematical role; the
comments inside a proof explain the steps used to establish it.

## How to read the second file

Open [Hyperbolic.lean](Steklov/Hyperbolic.lean). It studies the two functions
`x * tanh x` and `x * coth x`. Here x is a profile argument, often a scaled,
shifted degree in later applications.

| Declarations | Meaning and proof idea |
| --- | --- |
| `tanhProfile`, `cothProfile` | Define the profiles as quotients of hyperbolic sine and cosine. |
| `cothProfile_hasDerivAt`, `tanhProfile_hasDerivAt` | Apply the quotient rule and simplify using `cosh² x - sinh² x = 1`. |
| `cothProfile_strictMono` | Use `sinh(2x) > 2x` to prove positivity of the derivative numerator. |
| `tanhProfile_strictMono` | The derivative numerator and denominator are positive when x is positive. |
| `cosh_div_sinh_eq_exp`, `sinh_div_cosh_eq_exp` | Expand sinh and cosh using exponentials, then clear the nonzero denominators. |
| `tanhProfile_eq_exp`, `cothProfile_eq_exp` | Multiply those quotient identities by the argument x. |
| `cothProfile_lt_add_one` | The exponential inequality `exp(2x) > 1 + 2x` gives `x coth x < x + 1`. |
| `one_lt_cothProfile` | The function `x cosh x - sinh x` starts at zero and has positive derivative for x > 0. |

The resulting strict increase makes positive comparison roots unique. The bounds
`1 < x coth x < x + 1` will help bracket the Dirichlet comparison root.

Some additional Lean notation used in this file:

- `HasDerivAt f a x` states that f is differentiable at x and its derivative is a.
- `strictMonoOn_of_deriv_pos` turns continuity and a positive derivative into
  strict increase on an interval.
- `congrArg g h` applies the same function g to both sides of an equality h.
- `convert` uses a known result while leaving the necessary expression
  identifications as new goals. Here they are algebraic simplifications of
  derivative formulas.

## How to read the third file

Open [DegreeMonotonicity.lean](Steklov/DegreeMonotonicity.lean). This file fixes
`α > 0` and `t > 0` and varies the real degree `x ≥ 0`. It proves the statement
of the source's Lemma `monotone degree` directly from the explicit formulas.
The source instead uses radial Rayleigh quotients.

| Declarations | Meaning and proof idea |
| --- | --- |
| `dirichlet_strictMono_degree` | Rewrite the branch as `cothProfile ((x + α/2) * t) / t + α/2`. The argument and profile both increase, and division by positive `t` preserves the comparison. |
| `neumann_hasDerivAt_degree` | Differentiate the exponential, numerator, and denominator in turn. Apply the quotient rule and rearrange the result into a form whose sign is easy to check. |
| `neumann_strictMono_degree` | Establish continuity on `[0, ∞)` and derivative positivity on `(0, ∞)`. The derivative criterion then gives strict increase, including comparisons with degree zero. |

These results let later files compare integer degrees with a real degree at
which a branch reaches a chosen level. Strict increase also guarantees that
such a real degree is unique when it exists.

Some additional Lean notation used in this file:

- `Set.Ici 0` is the closed interval `[0, ∞)`.
- `hArgumentX`, `hArgumentY`, and `hArgumentOrder` name the positivity and order
  facts needed to apply strict increase of the coth profile.
- If `h : HasDerivAt f a x`, then `h.deriv` identifies `deriv f x` with `a`,
  and `h.continuousAt` gives continuity at `x`.
- `convex_Ici 0` supplies the interval condition for the derivative criterion;
  positivity of the derivative is required only in the interval's interior.
- `positivity` checks the signs of the factors after the important positive
  quantities, such as `exp ((2x + α)t) - 1`, have been established.

## How to read the fourth file

Open [Roots.lean](Steklov/Roots.lean). The paper's comparison equations are
`a * tanh (s * a) = 1` and `b * coth (s * b) = 1`. This file constructs
solutions in the rescaled variables `u = s * a` and `v = s * b`.

| Declarations | Meaning and proof idea |
| --- | --- |
| `exists_neumann_root` | For `s > 0`, find `u` in `(s, s + 1)` satisfying `u * tanh u = s`, written using exponentials. The residual is negative at the left endpoint and positive at the right. |
| `exists_dirichlet_root` | For `s > 1`, find `v` in `(s - 1, s)` satisfying `v * coth v = s`, again using exponentials. The endpoint signs are reversed. |
| `exists_comparison_roots` | Set `s = (d + 2) / 2` and take `a = u / s`, `b = v / s`. The interval bounds give `a > 1`, `0 < b < 1`, and `d ≤ 2v`; apply the result from `PowerGap.lean` to get `a^d + b^d < 2`. |

Both existence proofs use a **residual**, a continuous function that is zero
exactly when the desired equation holds on the interval in question. Clearing
the denominators first makes continuity immediate. The intermediate value
theorem finds a zero in a closed interval; strict endpoint signs ensure that
the zero is actually in its interior. The proofs then verify that the original
denominators are nonzero before recovering the quotient equations.

The last theorem supplies the particular case of the source's Lemma `a b`
needed at the explicit test length. In this application, `d = n - 1`.
Uniqueness and the named functions are handled in the next file.

Some additional Lean notation used in this file:

- `let residual : ℝ → ℝ := ...` defines a function local to the proof.
- `fun_prop` verifies continuity from known facts about sums, products, and exp.
- `intermediate_value_Icc` applies the intermediate value theorem on a closed
  interval; the primed version handles the opposite ordering of endpoint values.
- `obtain ⟨u, huInInterval, hResidualZero⟩ := ...` extracts a root, its interval
  membership, and its equation from an existence result.
- `eq_or_lt_of_le` separates an endpoint equality from a strict inequality.
- `exact_mod_cast` transfers the natural-number assumption `1 ≤ d` to the
  corresponding inequality between real numbers.
- `eq_div_iff` clears a denominator once its nonzero condition has been proved.

## How to read the fifth file

Open [RootFunctions.lean](Steklov/RootFunctions.lean). It turns the roots from
the previous file into the named comparison functions `a(s)` and `b(s)`, called
`rootA s` and `rootB s` in Lean.

| Declarations | Meaning and proof idea |
| --- | --- |
| `rootA`, `rootB` | Choose the rescaled roots already proved to exist and divide by `s`. Return zero outside the positive-root domains. |
| `rootA_spec`, `rootB_spec` | Transfer the interval bounds and equations of the chosen roots to the normalized functions. In particular, `rootA s > 1` and `0 < rootB s < 1` on their respective domains. |
| `rootB_eq_zero` | Record the zero extension for `s ≤ 1` as a simplification rule. |
| `rootA_equation`, `rootB_equation` | Write the profile specifications as the source's equations `a * tanh (s * a) = 1` and `b * coth (s * b) = 1`. |
| `rootA_unique`, `rootB_unique` | Two positive arguments with the same profile value must agree, since the profiles are strictly increasing. Cancel `s` to identify the factors. |
| `root_power_sum_lt_two` | The general cutoff `cothProfile (d / 2) ≤ s` implies `s > 1` and `s * rootB s ≥ d / 2`. Apply the power comparison to get `rootA s ^ d + rootB s ^ d < 2`. |
| `root_power_sum_at_test` | The estimate `cothProfile x < x + 1` verifies the cutoff at `s = (d + 2) / 2`. |

The last two results establish the source's Lemma `a b` for these named
functions, including its particular case at the test parameter. The power
comparison itself is proved in `PowerGap.lean`, reviewed next in this guide.

Some additional Lean notation used in this file:

- `Classical.choose h` selects a witness from an existence proof `h`;
  `Classical.choose_spec h` gives the properties that witness satisfies.
- `noncomputable def` allows such a mathematical selection without providing a
  numerical algorithm for finding the root.
- `if hs : ... then ... else ...` names the branch condition `hs`, allowing
  the selected existence proof to use it. `dite_eq_left hs` selects that branch.
- `StrictMonoOn.injOn` expresses injectivity on the domain of strict increase.
- `mul_left_cancel₀` cancels a common nonzero factor from an equality.
- `by_contra` proves the root cutoff by showing that a smaller root would
  contradict the cutoff on its profile value.

## How to read the sixth file

Open [PowerGap.lean](Steklov/PowerGap.lean). Its main goal is to show that the
gain `u^d - s^d` is smaller than the loss `s^d - v^d` when `0 < v < s < u`,
the roots satisfy their exact gap identities, and `d ≤ 2v`.

| Declarations | Meaning and proof idea |
| --- | --- |
| `pow_sub_bounds` | Bound `y^d - x^d` between `d * (y - x) * x^(d - 1)` and `d * (y - x) * y^(d - 1)` for `0 ≤ x ≤ y`. Induction supplies the source's integral estimates. |
| `power_ratio_le_exp` | Apply `log r ≤ r - 1` to `r = u / v`, use `d ≤ 2v`, and exponentiate to obtain `(u / v)^d ≤ exp (2 * (u - v))`. |
| `power_gap` | Combine that bound with the exact gap identities to show `(u - s) * u^(d - 1) < (s - v) * v^(d - 1)`. Multiply by positive `d` and use the difference-of-powers bounds to obtain `u^d + v^d < 2 * s^d`. |
| `power_sum_lt_two_of_root_equations` | Derive the gap identities and `v < s < u` from the exponential root equations, apply `power_gap`, and divide by positive `s^d`. |

The logarithmic estimate is non-strict. Strictness enters when the root
denominators `exp (2u) + 1` and `exp (2v) - 1` are compared: after clearing
positive denominators, the power-ratio bound is strengthened by subtracting
positive `u^d` on one side and adding positive `v^d` on the other.

The final comparison has the transparent chain
`gain ≤ upper bound < lower bound ≤ loss`. Rearranging gives the desired
deficit. With `u = s * a(s)` and `v = s * b(s)`, dividing by `s^d` gives
`a(s)^d + b(s)^d < 2`.

Some additional Lean notation used in this file:

- `cases d` handles exponent zero separately; the following `induction` handles
  exponent one and then the step to every higher exponent.
- `d - 1` is natural-number subtraction, which returns zero when `d = 0`.
- `calc` displays a chain of equalities and inequalities with a justification
  for each step.
- `.1` and `.2` select the lower and upper estimates from `pow_sub_bounds`.
- `trans_lt` and `trans_le` combine weak and strict inequalities while keeping
  the conclusion strict.
- `div_le_div_iff₀` and `div_lt_div_iff₀` clear positive denominators in
  comparisons of fractions.

## How to read the seventh file

Open [Threshold.lean](Steklov/Threshold.lean). The source's Theorem `explicit`
requires a positive integer degree beyond which
`((k + c) * a + 1/2)^d + ((k + c) * b + 1/2)^d < 2 * k^d`.
Here `d = n - 1` and `c = n - 2` in the application.

| Declarations | Meaning and proof idea |
| --- | --- |
| `normalizedCount` | Define the expression obtained after dividing the degree inequality by `k^d`. Each base is a constant plus a correction proportional to `1 / k`. |
| `normalizedCount_antitone` | For nonnegative `c`, `a`, and `b`, a larger positive degree reduces the corrections. Natural powers preserve the order of the nonnegative bases. |
| `normalizedCount_limit` | Along natural-number degrees, both corrections tend to zero, so the expression tends to `a^d + b^d`. This holds for arbitrary real `c`, `a`, and `b`. |
| `exists_degree_threshold` | If that limit is below `2`, convergence gives an integer threshold beyond which every value is below `2`. Taking its maximum with `1` makes the threshold positive. |
| `normalizedCount_lt_iff` | For positive real `k`, multiply by positive `k^d` to recover the original degree inequality. |

The two relevant consequences are separate. Convergence gives **eventual
validity** without sign assumptions on `c`, `a`, or `b`. Under their
nonnegativity assumptions, monotonicity also gives **persistence from any
positive degree already satisfying the inequality**. The later counting
arguments use these results with the comparison factors from `RootFunctions.lean`.

Some additional Lean notation used in this file:

- `AntitoneOn f (Set.Ioi 0)` means that `f l ≤ f k` whenever `0 < k ≤ l`.
- `Tendsto (fun k : ℕ => ...) atTop (𝓝 A)` states convergence of a sequence
  indexed by natural numbers to `A`.
- `∀ᶠ k in atTop, ...` means that the property holds for every sufficiently
  large index. `eventually_atTop.mp` extracts an explicit threshold and its
  property from that statement.
- `eventually_lt_nhds` uses the strict gap between the limit and `2` to obtain
  the required eventual inequality from convergence.
- `max K 1` ensures both `K ≤ k₀` and `1 ≤ k₀` for the chosen threshold.
- `div_pow` rewrites `(x / k)^d` as `x^d / k^d`; the positivity of `k^d`
  then justifies clearing the denominator in the inequality.

## How to read the eighth file

Open [Localization.lean](Steklov/Localization.lean). Fix the dimension parameter
`α > 0`, a level `Λ > α`, and a test parameter `s > 0`. The test time is
`t = s / Λ`. The goal is to bound degrees whose branch values are at most `Λ`.

| Declarations | Meaning and proof idea |
| --- | --- |
| `shiftedCoth` | Define `(x + α/2) * coth ((x + α/2) * t) - α/2`, the common auxiliary expression for the two branches. |
| `shiftedCoth_eq` | Expand the hyperbolic quotient using exponentials, then clear the nonzero denominator and verify the rational identity. |
| `shiftedCoth_pos` | The exponential representation has a positive numerator and denominator on the intended domain. |
| `dirichlet_eq_shiftedCoth`, `neumann_eq_div_shiftedCoth` | Express Dirichlet as `shiftedCoth + α` and Neumann as `x * (x + α) / shiftedCoth`. |
| `dirichlet_localization` | A Dirichlet value at most `Λ` gives `cothProfile z < s`, where `z = (x + α/2) * s / Λ`. Compare with the positive root `v` to conclude `x + α/2 < Λ * (v / s)`. |
| `neumann_localization` | A Neumann value at most `Λ` gives a strict coth inequality after clearing the positive denominator. Rearrange to `tanhProfile z < s`, compare with the positive root `u`, and conclude `x + α/2 < Λ * (u / s)`. |

The strict bounds come from the positive dimension terms, although the input
branch bounds use `≤`. In the Dirichlet proof, subtracting `α/2` makes the
profile value strictly smaller than `s`. In the Neumann proof, the correction
`(α/2) * (Λ - α/2)` makes the square comparison strict.

The roots have the source's meanings `v = s * b(s)` and `u = s * a(s)`.
Thus the final bounds are exactly the shifted-degree bounds involving `Λb(s)`
and `Λa(s)`. The Dirichlet statement includes degree zero; the Neumann
statement is for positive degrees. These are the degree bounds used in the
source's Lemma `localisation` and the subsequent counting proof.

Some additional Lean notation used in this file:

- `generalize ... = W at *` replaces the exponential factor by a single real
  variable in the goal and hypotheses, allowing the remaining rational algebra
  to be checked without manipulating its internal expression.
- `field_simp` clears nonzero denominators, and `ring` checks the resulting
  polynomial identity.
- `mul_lt_mul_iff_left₀` cancels a known positive factor from a strict inequality.
- `StrictMonoOn.monotoneOn` gives the weak comparison implied by strict increase.
  Here it rules out a profile argument at or above the comparison root.
- `lt_div_iff₀` and `div_lt_iff₀` clear positive scaling factors when converting
  the profile-argument bound back into a degree bound.

## How to read the ninth file

Open [Multiplicity.lean](Steklov/Multiplicity.lean). It provides the numerical
weight `m_j` assigned to degree `j` and the total weight through degree `J`.
Here `d = n - 1` is the dimension of the boundary sphere, so the case `n = 3`
uses `d = 2` in Lean.

| Declarations | Meaning and proof idea |
| --- | --- |
| `multiplicity` | Assign weight one to degree zero. For positive degrees, use a sum of two binomial coefficients obtained from the source's formula by Pascal's identity. |
| `cumulative` | Sum the weights for every degree from zero through `J`, including the constant mode. |
| `multiplicity_zero`, `cumulative_zero` | Record the weight and cumulative sum at degree zero as simplification rules. |
| `cumulative_eq_choose` | Prove the exact cumulative formula `choose (J + d) d + choose (J + d - 1) d` for `d ≥ 1`. Add the next degree and apply two adjacent Pascal identities. |
| `multiplicity_two` | For `d = 2`, simplify the binomial coefficients to obtain `m_j = 2j + 1`. |
| `cumulative_two` | Adding the next odd multiplicity to `(J + 1)^2` gives the next square. |
| `dimension_three_block_eight` | Substitute the square formula to verify the numerical identity `2 * cumulative 2 7 = 128`, used for the start of the degree-eight block. |

The exact cumulative formula is the binomial equality in the source's Lemma
`partial sums`. The source derives it by telescoping a difference of binomial
coefficients; Lean uses the equivalent sum formula and induction. The product
formula and its estimates are in `MultiplicityBounds.lean`.

The final identity verifies the arithmetic value `128`. Its use in a critical
length bound requires the separate analytic and counting arguments. This file
supplies numerical weights; the spectral identification with eigenspace
dimensions is outside its scope.

Some additional Lean notation used in this file:

- `Nat.choose` is the natural-number binomial coefficient.
- The clauses `| 0 => ...` and `| j + 1 => ...` define the zero and positive
  degree cases separately.
- `Finset.range (J + 1)` contains the indices `0, ..., J`.
- `Finset.sum_range_succ` writes a finite sum as the previous sum plus its
  new last term.
- `Nat.choose_succ_succ` is Pascal's identity.
- `omega` checks the remaining natural-number arithmetic after the binomial
  identities have been supplied; `ring` checks polynomial identities.
- `decide` proves the final concrete natural-number equality by computation.

## How to read the tenth file

Open [MultiplicityBounds.lean](Steklov/MultiplicityBounds.lean). With
`d = n - 1`, it proves the product formula and the two inequalities in the
source's Lemma `partial sums`.

| Declarations | Meaning and proof idea |
| --- | --- |
| `factorial_mul_cumulative` | Multiply the binomial sum by `d!`, rewrite using ascending factorials, and factor out the common consecutive product. |
| `cumulative_eq_product` | Cast that identity to ℝ, expand the ascending factorial as a finite product, and divide by the positive factorial. |
| `sum_range_cast` | The private helper computes the sum of `0, ..., m - 1`, allowing the mean of the consecutive factors to be evaluated. |
| `prod_progression_le` | For real `J ≥ 0`, bound the product of `J + 1, ..., J + m` by `(J + (m + 1)/2)^m`, using the arithmetic-geometric mean inequality with unit weights. |
| `cumulative_lower` | Replace all `d - 1` consecutive factors by `J + 1` and the leading factor `2J + d` by `2(J + 1)`. This gives `(2 / d!) * (J + 1)^d`. |
| `cumulative_upper` | Bound the consecutive product by `(J + d/2)^(d - 1)`. The leading factor `2J + d = 2(J + d/2)` supplies the final factor, giving `(2 / d!) * (J + d/2)^d`. |

The product identities require `d ≥ 1`; the final bounds assume `d ≥ 2`,
which is the source's range `n ≥ 3`. In the general mean inequality, `m = 0`
is handled separately because the empty product is one. For positive `m`,
Mathlib first bounds the geometric mean, written as a real power with exponent
`1 / m`. Raising the inequality to the natural power `m` gives the desired
bound for the product itself.

Some additional Lean notation used in this file:

- `d.factorial` is `d!`; `(J + 1).ascFactorial (d - 1)` is the consecutive
  product from `J + 1` through `J + d - 1`.
- `(cumulative d J : ℝ)` views the natural-number sum as a real number.
  `push_cast` moves such conversions through arithmetic operations.
- `prod_congr` proves equality of finite products by matching their factors.
- `prod_le_prod₀` compares products of nonnegative factors term by term.
- `Real.geom_mean_le_arith_mean` supplies the weighted mean inequality;
  assigning weight one to every factor gives the ordinary arithmetic mean.
- `Real.rpow` denotes a real power. `Real.rpow_inv_natCast_pow` cancels the
  exponent `1 / m` after raising a nonnegative quantity to positive natural `m`.
- `mul_le_mul` combines the lower bounds for the coefficient and the product
  after their nonnegativity conditions have been checked.

## How to read the eleventh file

Open [Blocks.lean](Steklov/Blocks.lean). For `d ≥ 1` and an index `k ≥ 2`,
its block degree `κ` is characterized by
`2 * cumulative d (κ - 1) ≤ k < 2 * cumulative d κ`.
The source includes the zero mode at index zero; the positive-degree blocks
start at index two. The factor two accounts for the two mixed branches.

| Declarations | Meaning and proof idea |
| --- | --- |
| `multiplicity_pos` | For `d ≥ 1`, every degree has positive weight; in positive degrees, the first binomial coefficient is already positive. |
| `cumulative_succ` | Extending the finite sum adds the new last multiplicity. |
| `cumulative_monotone`, `cumulative_strictMono` | Nonnegative weights give monotonicity for every `d`; positive weights give strict increase for `d ≥ 1`. |
| `cumulative_ge_degree` | At least one unit per degree gives `J + 1 ≤ cumulative d J`. |
| `blockDegree` | Choose the least `J` with `k < 2 * cumulative d J`. The growth bound guarantees existence, using `J = k` as a witness. |
| `blockDegree_top` | The chosen least degree satisfies its defining upper boundary. |
| `blockDegree_pos` | If `k ≥ 2`, degree zero cannot cover the index, since its doubled cumulative count is two. |
| `blockDegree_bottom` | The preceding degree cannot cover the index, by minimality. Negating its strict covering inequality gives the weak lower boundary. |
| `blockDegree_ge` | An index at or beyond a block's first index cannot belong to an earlier block, by cumulative monotonicity and the upper boundary. |

The construction explains why every index `k ≥ 2` can be assigned a positive
block degree. The two boundary inequalities recover the source's block
intervals, written there with inclusive upper endpoint `2 * cumulative d κ - 1`.
The interpretation of these blocks as groups of limiting ordered values is
established in the later limit arguments.

Some additional Lean notation used in this file:

- `Nat.find h` selects the least natural-number witness of an existence proof `h`.
- `Nat.find_spec h` gives the defining property of that least witness.
- `Nat.find_min h` says that every smaller natural number fails that property.
- `dite_eq_left hd` selects the positive-dimension branch of `blockDegree`.
- `strictMono_nat_of_lt_succ` proves strict increase on ℕ by comparing each
  value with the next one.
- `Nat.le_of_not_gt` turns failure of a strict inequality into the opposite
  weak inequality, as needed for the lower boundary.
- `omega` handles the remaining natural-number arithmetic, including the
  predecessor of a positive degree.

## How to read the twelfth file

Open [MultiplicityConvexity.lean](Steklov/MultiplicityConvexity.lean). Write
`M(j) = cumulative d j`, with `d = n - 1 ≥ 2`. For `κ ≥ 2`, `p ≥ κ`, and
`p + q ≥ 2κ - 2`, it proves
`M(p) + M(q) ≥ M(κ) + M(κ - 2) ≥ 2 * M(κ - 1) + 1`.

| Declarations | Meaning and proof idea |
| --- | --- |
| `multiplicity_strictMono` | Multiplicities strictly increase for `d ≥ 2`: Pascal's identity adds a positive coefficient, and the other coefficient does not decrease. |
| `cumulative_balance` | Moving from `(p, q)` to `(p - 1, q + 1)` removes weight `m_p` and adds weight `m_(q + 1)`. When `q + 1 ≤ p`, the cumulative pair sum cannot increase. |
| `cumulative_pair_minimum` | If `q ≥ κ - 2`, monotonicity suffices. Otherwise balance one step and induct on the decreasing deficit `κ - 2 - q`, while preserving `p ≥ κ` and the lower bound on the sum of degrees. |
| `cumulative_pair_obstruction` | The two cumulative recurrences and `m_κ > m_(κ - 1)` give at least one extra unit at `(κ, κ - 2)`. Combine that bound with the pair minimum. |

The extra unit has a direct counting role: removing the zero mode still leaves
at least `2 * M(κ - 1)` values, the first index of the degree-κ block.
This is the integer inequality labeled `convexity` in the source's obstructed
regime argument.

The deficit induction also explains a repair to the original source's proof.
Lowering `q` until `p + q = 2κ - 2` cannot be done with natural indices when
`p > 2κ - 2`. The formal proof keeps the weaker sum constraint throughout and
balances only until the smaller degree reaches its target. The inequality
holds over the full stated range; no extra restriction on `p` is needed.
The LaTeX proof now uses this same argument.

Some additional Lean notation used in this file:

- `Nat.strong_induction_on` allows the induction hypothesis at every strictly
  smaller value of the deficit.
- `generalizing p q` lets that hypothesis apply to the changed pair
  `(p - 1, q + 1)`.
- `generalize hDeficit : ... = r` names the induction measure and retains its
  relation to the current degrees.
- `.monotone` obtains weak increase from strict increase, allowing equal weights
  in the balancing comparison.
- `.trans` chains the lower bound for the balanced pair with the comparison
  between the balanced pair and the original pair.
- `omega` combines the degree constraints and natural-number recurrences;
  strict inequalities between natural numbers supply the final extra unit.

## How to read the thirteenth file

Open [Counting.lean](Steklov/Counting.lean). It proves two facts about a
nondecreasing sequence `v` in any linearly ordered type. Count entries in the
first `N` positions, indexed `0, ..., N - 1`. The rank `k ≥ 1` is one-based,
so the `k`th entry is `v (k - 1)`.

| Declarations | Meaning and proof idea |
| --- | --- |
| `counting_above` | If fewer than `k` entries are at or below the level, and `k ≤ N`, then the `k`th entry is above it. Otherwise all first `k` indices would be counted. |
| `counting_below` | If at least `k` entries are strictly below the level, then the `k`th entry is below it. Otherwise every counted index would lie in `range (k - 1)`, which has only `k - 1` elements. |

Both proofs assume the desired strict conclusion fails, use monotonicity to
obtain a finite-set inclusion, and compare cardinalities. The first proof
produces `k ≤ count`, contradicting `count < k`. The second produces
`count ≤ k - 1`, contradicting `k ≤ count` and `k ≥ 1`.

The comparisons with the level matter: counting `≤ level` gives a conclusion
strictly above the level; counting `< level` gives one strictly below. This
works with repeated values, so it applies to eigenvalue lists in which values
are repeated according to multiplicity. In that application the zero mode is
omitted. The formal statements themselves use only ordering assumptions.

Some additional Lean notation used in this file:

- `α` denotes the type of values here, such as ℝ, rather than a dimension
  parameter. `[LinearOrder α]` supplies its comparison rules.
- `Monotone v` means that `i ≤ j` implies `v i ≤ v j`.
- `Finset.filter` selects indices satisfying the indicated comparison;
  `.card` counts the selected indices.
- `Finset.mem_filter.mpr` constructs membership from a prefix index and its
  comparison with the level; `.mp` extracts those facts from membership.
- `Finset.card_le_card` turns finite-set inclusion into a cardinality bound.
- `Finset.card_range` identifies the number of elements of `range k` with `k`.
- `le_of_not_gt` converts the failure of a strict conclusion into the weak
  inequality used in each contradiction proof.

## How to read the fourteenth file

Open [SpectralCount.lean](Steklov/SpectralCount.lean). This file combines the
earlier analytic and arithmetic estimates at the fixed test parameter
`s = (d + 2) / 2`, where `d = n - 1 ≥ 2`. The block level is
`Λ = κ + d - 1` and the test time is `s / Λ`.

| Declarations | Meaning and proof idea |
| --- | --- |
| `sum_multiplicity_lt` | A finite set of degrees with `j + d/2 < X` has total weight below `(2 / d!) * X^d`. Compare with the cumulative sum at its maximum, or handle the empty set directly. |
| `annulusCount` | Count values at or below the level through degree `N - 1`, weighting by multiplicity and omitting the Neumann zero mode. |
| `annulusCount_test_bound` | Localize Dirichlet and Neumann degrees using `rootB` and `rootA`, add `1/2` to match the shift in the multiplicity estimate, and add the two strict count bounds. |
| `annulusCount_lt_block` | A degree certificate bounds the sum of powers by `2 * κ^d`. Scale by `2 / d!` and use the cumulative lower bound to place the count below `2 * cumulative d (κ - 1)`. |
| `exists_test_count_threshold` | The root power deficit and convergence give a positive degree threshold whose count bound holds for every larger degree and every truncation. |
| `exists_test_degree_certificate` | Extract one positive degree satisfying the normalized inequality. |
| `testCountThreshold` | Select the least positive degree satisfying that certificate, using `Nat.find`. |
| `testCountThreshold_certificate`, `testCountThreshold_minimal` | Prove that the selected threshold satisfies its certificate and is no larger than any other positive degree satisfying it. |
| `testCountThreshold_spec` | Nonincrease of the normalized expression preserves the certificate at larger degrees; apply the count bound at each such degree. |

The key chain is: localized degrees give a multiplicity bound; the degree
certificate makes that bound smaller than `4 * κ^d / d!`; and the cumulative
lower bound makes this last quantity at most the block's first index. The
combined chain gives the strict inequality needed for the counting principle.

All statements about `annulusCount` in this file allow any finite truncation
`N`. The next file proves that a sufficiently large truncation includes every
contributing degree. Also, minimality of `testCountThreshold` concerns this
specific sufficient certificate at the fixed test parameter; the actual
minimum critical index is studied in the later minimum-index files.

Some additional Lean notation used in this file:

- `S.max' hNonempty` is the largest element of a nonempty finite set.
- `sum_le_sum_of_subset_of_nonneg` bounds a sum over a subset using
  nonnegativity of the additional weights.
- `push_cast` moves conversions from ℕ to ℝ through sums and addition;
  `exact_mod_cast` transfers the final inequality back to natural numbers.
- `normalizedCount_lt_iff` translates a normalized certificate into the
  original degree inequality by multiplying by a positive power of the degree.
- `Nat.find_spec` and `Nat.find_min'` give the selected certificate and its
  minimality among positive certificates.
- `normalizedCount_antitone` compares the normalized expression at a larger
  degree with its value at the chosen threshold.

## How to read the fifteenth file

Open [FullCount.lean](Steklov/FullCount.lean). At a block level
`Λ = κ + d - 1`, with `d ≥ 2`, `κ ≥ 1`, and `t > 0`, it proves that only
finitely many degrees contribute to the count. Unlike the preceding file's
test-time bounds, this cutoff works at every positive time.

| Declarations | Meaning and proof idea |
| --- | --- |
| `degreeCutoff` | Round `Λ * rootA (Λ * t)` up to its natural-number ceiling and add one to obtain a finite degree cutoff. |
| `contributing_degree_lt_cutoff` | A Dirichlet contributor has degree below `Λ`, while a positive-degree Neumann contributor is bounded by localization. Both lie below `Λ * rootA (Λ * t)` and hence below the cutoff. |
| `filter_range_stable` | If every index satisfying a predicate lies below `C`, filtering `range N` for `N ≥ C` gives the same set as filtering `range C`. |
| `fullAnnulusCount` | Define the full count by evaluating `annulusCount` at the chosen degree cutoff. |
| `annulusCount_stabilizes` | Apply the stable-filter lemma separately to each branch, so the weighted sums agree for every truncation at or beyond the cutoff. |
| `fullAnnulusCount_test_deficit` | Evaluate the preceding file's uniform deficit at this cutoff to obtain the full count deficit at the test time. |

Only the Neumann comparison factor `rootA` is needed for the cutoff. It exists
for every positive parameter `Λ * t`. The Dirichlet gap inequality already
puts its contributing degrees below `Λ`, and `rootA (Λ * t) > 1` makes the
same upper bound large enough for that branch. Thus no positive Dirichlet
comparison root is needed for the cutoff at small times.

This gives finiteness and an interpretation of the finite sum as the full
count for the explicit mixed family at the block level. No infinite sum or
limiting operation on the truncation is needed: the count becomes exactly
constant once every contributing degree is included.

Some additional Lean notation used in this file:

- `⌈x⌉₊` is the natural-number ceiling of a real number; `Nat.le_ceil` gives
  `x ≤ (⌈x⌉₊ : ℝ)`.
- `exact_mod_cast` transfers the real inequality between natural-number values
  to the corresponding inequality in ℕ.
- `Or.inl` and `Or.inr` supply the Dirichlet or Neumann case to the common
  contributing-degree bound.
- `ext j` proves equality of finite sets by comparing membership of each index.
- `simp only [mem_filter, mem_range]` expresses membership as the conjunction
  of an index bound and the branch predicate.
- Rewriting equal filtered sets leaves identical multiplicity-weighted sums,
  which proves stabilization.

## How to read the sixteenth file

Open [CountTheorem.lean](Steklov/CountTheorem.lean). This file assembles the
counting conclusion at the source's choice `s = (n + 1) / 2`. The ambient
dimension is `n ≥ 3`, and the boundary dimension is `d = n - 1`.

| Declarations | Meaning and proof idea |
| --- | --- |
| `criticalIndexBound` | Define the sufficient bound `K(n) = 2 * cumulative (n - 1) (κ₀ - 1)`, where `κ₀ = testCountThreshold (n - 1)`. It is the first index of the threshold block. |
| `testTime`, `testLength` | Define the block's common time `s / (κ + d - 1)` and the corresponding meridian length `2 * (exp t - 1)`. |
| `testTime_pos`, `testLength_pos` | Positive numerator and denominator give positive time; `exp t > 1` then gives positive length. |
| `log_testLength` | Algebra recovers the radius `exp t`, and `log (exp t) = t` recovers the test time. |
| `criticalIndexBound_ge_two` | The cumulative sum contains at least weight one, so doubling it gives an index bound of at least two. |
| `criticalIndexBound_eq_choose` | Apply the cumulative binomial identity at `κ₀ - 1` and simplify the natural-number indices to obtain the source's displayed formula for `K(n)`. |
| `count_deficit_above_explicit_bound` | Find the block of `k ≥ K(n)`. Its degree is at least `κ₀`, so the full count deficit applies. Combine it with the lower block boundary and rewrite the time in terms of the positive test length. |

The final theorem returns the block degree, its position beyond the degree
threshold, both block boundaries, positivity of the test length, and the
strict inequality for the full count. Its decisive chain is
`full count < 2 * cumulative d (κ - 1) ≤ k`.

This completes the numerical counting conclusion at the fixed test parameter.
Later results about the ordered explicit family use such a deficit to locate
the indexed value above the block level. The geometric spectral identification
remains a separate part of the overall mathematical problem.

Some additional Lean notation used in this file:

- `n - 1` is natural-number subtraction. The assumption `n ≥ 3` supplies all
  dimension bounds needed to simplify it and the predecessor `κ₀ - 1`.
- `blockDegree` assigns the index to a block; `blockDegree_ge` places that
  block at or beyond the certificate threshold.
- `blockDegree_bottom` and `blockDegree_top` give the weak lower and strict
  upper boundaries of the block interval.
- `refine ⟨...⟩` supplies the witness and the properties returned by the
  existence theorem, leaving only the final count comparison to prove.
- `.trans_le` combines the strict count deficit with a weak block boundary,
  preserving the strict conclusion.
- Rewriting with `log_testLength` identifies the logarithmic radius in the
  theorem's statement with the time used in the full-count deficit.

## How to read the seventeenth file

Open [StrictCounting.lean](Steklov/StrictCounting.lean). The ordered mixed
family includes the zero mode at index zero. Accordingly, its zero-based
value at index `k` is strictly below a level when at least `k + 1` labels
lie strictly below that level.

| Declarations | Meaning and proof idea |
| --- | --- |
| `mixedSample_strict_filter_card` | Count strictly contributing labels degree by degree. Each branch supplies all its multiplicity labels when its value is below the level. |
| `sum_range_ite_lower` | The private helper bounds a conditional weighted sum below by a cumulative sum when every degree through its endpoint satisfies the condition. |
| `mixedEigenvalue_lt_of_degree_counts` | Degree monotonicity turns two strictly contributing endpoint values into two initial ranges. If their cumulative weights total at least `k + 1`, the ordered value at index `k` is below the level. |
| `mixedEigenvalue_lt_of_neumann_count` | Use the Neumann range alone when it supplies enough labels; the unused Dirichlet count is nonnegative. |
| `twoDegrees_obstruction` | Combine the two-range criterion with the cumulative pair obstruction to place the first block index below its limiting level. |

The endpoints need only satisfy the stated strict comparisons; they need not
be the largest contributing degrees. The sample is chosen to include both
the required degree ranges and the cutoff needed for a stable finite
representation of the ordered value. The extra unit in the pair obstruction
matches the count of the zero mode exactly.

Useful Lean notation in this file includes `filter_sigma` and `card_sigma`
for counting a sample organized by degree, `sum_add_distrib` for adding the
two branch counts, and `finiteEigenvalue_lt_iff` for turning a strict count
into the ordered-value comparison. The facts named `hRankInSample` verify
that the chosen rank is valid before this equivalence is applied.

## How to read the eighteenth file

Open [ContinuousObstruction.lean](Steklov/ContinuousObstruction.lean). It
converts a bound on two real root degrees into the integer obstruction.

| Declarations | Meaning and proof idea |
| --- | --- |
| `strict_degree_rounding` | For positive `x`, the degree `ceil x - 1` satisfies `ceil x - 1 < x ≤ (ceil x - 1) + 1`, including when `x` is an integer. |
| `continuousDegrees_obstruction` | Set `p = ceil xN - 1` and `q = ceil xD - 1`. The assumptions give `p ≥ κ` and `p + q ≥ 2κ - 2`. The rounded branch values are strictly below the root level, so apply `twoDegrees_obstruction`. |

If a root is an integer, its branch value equals the level and must be
excluded from a strict count. This is why the rounding is `ceil - 1`.
The real estimate `xN + xD > 2κ - 1` and the two upper rounding bounds give
`p + q > 2κ - 3`. Integrality turns this into `p + q ≥ 2κ - 2`.

`Nat.one_le_ceil_iff` justifies subtracting one from the natural ceiling.
`Nat.cast_sub` then identifies that natural subtraction with real subtraction.
`exact_mod_cast` transfers comparisons of natural degrees between ℕ and ℝ;
degree monotonicity supplies the final strict endpoint comparisons.

The root equations and the real sum bound are the analytic inputs of this
criterion. Their estimates are proved in the later obstruction files.

## How to read the nineteenth file

Open [OrderStatistic.lean](Steklov/OrderStatistic.lean). The value of a finite
labelled sample at zero-based rank `k` is the minimum, over subsets of `k + 1`
labels, of the largest value in that subset. Distinct labels retain repeated
values, so no ordering of ties is required.

| Declarations | Meaning and proof idea |
| --- | --- |
| `sampleMaximum`, `finiteEigenvalue` | Define the finite maximum and the ranked value, with zero defaults for empty sets or invalid ranks. |
| `subset_nonempty_of_card` | A subset of size `k + 1` is nonempty, so its finite maximum is available. |
| `finiteEigenvalue_le_iff`, `finiteEigenvalue_lt_iff` | The weak or strict value comparison holds exactly when at least `k + 1` labels satisfy that same comparison. |
| `finiteEigenvalue_mem`, `le_finiteEigenvalue` | Finite minimum and maximum attainment identify the statistic with a sample value, so a common lower bound applies to it. |
| `finiteEigenvalue_mono_index` | The statistics increase weakly with rank, by the weak counting equivalence. |
| `finiteEigenvalue_stable` | Adding labels above the old statistic leaves it unchanged: none of the new labels can enter the relevant weak count. |
| `finiteEigenvalue_continuous`, `finiteEigenvalue_continuousOn` | Finite minima of finite maxima preserve continuity, also on a specified domain. |
| `finiteEigenvalue_tendsto` | The same finite extrema commute with limits, keeping repeated limits according to their labels. |

`S.powersetCard (k + 1)` is the family of subsets with the required number
of labels. `sup'` and `inf'` are finite extrema with proofs of nonemptiness.
The count proofs use `exists_subset_card_eq` to select the required number
of labels and `card_le_card` to compare counts by inclusion.

The valid-rank theorems assume `k < S.card`. The continuity and limit theorems
also handle invalid ranks because the fixed zero default is constant. These
results supply the finite rearrangement arguments used in the source's
continuity and limiting-value proofs.

## How to read the twentieth file

Open [MixedSamples.lean](Steklov/MixedSamples.lean). It turns the numerical
multiplicities into separate labels, so equal real values keep the correct
number of positions when ordered.

| Declarations | Meaning and proof idea |
| --- | --- |
| `MixedLabel` | Record the degree, a copy within its multiplicity, and a branch selector. The selector is `true` for Dirichlet and `false` for Neumann. |
| `mixedSample`, `mixedValue` | Include all labels through degree `N - 1` and assign each its branch value at time `t`. The copy coordinate affects multiplicity, not the real value. |
| `mixedSample_mono` | Increasing the degree range only adds labels. |
| `mixedSample_card`, `mixedSample_card_ge` | Each degree has twice its multiplicity in labels. For `d ≥ 1`, the sample therefore has at least `N` labels. |
| `allMixedCount` | Sum the multiplicities of both branches whose values are at or below the level, permitting Neumann degree zero. |
| `mixedSample_filter_card` | Filtering the labels is the same as this weighted count: each branch supplies all its copies or none. |
| `allMixedCount_eq_annulusCount` | When `N ≥ 1` and the level is nonnegative, the labelled count is the nonzero count plus the single constant Neumann mode. |

The conditions on the last theorem matter. The truncation must include degree
zero, and zero must be at or below the level. The identity itself holds at
every time because the Neumann zero branch is identically zero.

`Σ j : ℕ, ...` is a dependent label type: the number of copy labels depends
on the degree. `Fin (multiplicity d j)` supplies those copies, and `Bool`
supplies the two branches. `card_sigma`, `card_product`, and the filter lemmas
reduce label counting to the corresponding sums of numerical multiplicities.

## How to read the twenty-first file

Open [MixedSpectrum.lean](Steklov/MixedSpectrum.lean). It constructs each
zero-based ordered value from a sample large enough to make it independent
of any further truncation, for `d ≥ 2` and `t > 0`.

| Declarations | Meaning and proof idea |
| --- | --- |
| `sampleEigenvalue` | Take the finite labelled statistic at rank `k` through degree `N - 1`. |
| `sampleEigenvalue_upper` | One Neumann copy at each degree through `k` gives `k + 1` distinct labels below the common bound `k + d`. |
| `index_lt_degreeCutoff` | The cutoff at level `k + d` includes degree `k`, ensuring that the rank is valid. |
| `mixedValue_gt_cutoff` | Any label beyond a cutoff has value above its block level; otherwise its degree would be a contributor below the cutoff. |
| `mixedEigenvalue` | Define the full ordered value using the cutoff at level `k + d`. |
| `mixedEigenvalue_eq_sample` | Every newly added label lies above `k + d`, while the original statistic is at most that level. Finite stability proves equality for every larger sample. |
| `mixedEigenvalue_monotone` | Put two ranks in one sufficiently large sample and apply finite-statistic monotonicity. |
| `mixedEigenvalue_gt_of_count` | A value at or below the block level would give at least `k + 1` labels there. Convert this to the full nonzero count plus one and contradict the deficit. |
| `mixedEigenvalue_test_gain` | Apply the full count deficit at the prescribed positive test length for every index at or beyond `K(n)`. |

The construction uses explicit formulas and numerical multiplicities. It
does not require an infinite sorting operation. The count convention is
consistent throughout: the ordered family includes zero at index zero,
whereas the full nonzero count omits it. The strict gain is stated relative
to the block level, whose identification with the limit at infinity is in
the next batch.

The upper-bound proof uses an injective map from `Fin (k + 1)` to the
Neumann labels. `card_image_of_injective` counts its image, and the exact
finite counting equivalence turns those labels into a bound for the statistic.
The stability proof then uses `finiteEigenvalue_stable` for nested samples.

## How to read the twenty-second file

Open [SpectrumContinuity.lean](Steklov/SpectrumContinuity.lean). The goal is
continuity of the ordered explicit family on positive logarithmic times.

| Declarations | Meaning and proof idea |
| --- | --- |
| `mixedValue_continuousOn` | The two branch denominators are nonzero at positive times, so each fixed labelled value is continuous. |
| `sampleEigenvalue_continuousOn` | A fixed sample's order statistic is continuous by the finite-statistic theorem. |
| `mixedEigenvalue_eq_sample_of_tail` | If `N > k` and every omitted label lies above `k + d`, stability identifies the sample with the full ordered value. |
| `cutoff_gt_level` | The positive level multiplied by `rootA > 1` is already larger than that level. The ceiling and extra one give a cutoff above it as well. |
| `mixedEigenvalue_fixed_sample` | The cutoff sample at `t₀ > 0` works for every `t ≥ t₀`. Dirichlet uses its limiting level, while Neumann uses increase in time. |
| `mixedEigenvalue_continuousOn` | Near a positive time `t`, use the single sample chosen at `t / 2`. Local equality with its continuous statistic proves continuity. |

The sample reduction is uniform over the whole interval `[t₀, ∞)`. This
avoids needing continuity of the time-dependent cutoff itself. It also
allows branch crossings and tied values, since finite labelled order
statistics remain continuous there.

`=ᶠ[𝓝 t]` denotes equality throughout some neighborhood of `t`.
`eventually_gt_nhds` supplies the neighborhood where times exceed `t / 2`,
and `filter_upwards` applies the fixed-sample theorem there. The final
continuity proof transfers the finite sample's limit using this local equality.

## How to read the twenty-third file

Open [SpectrumInfinity.lean](Steklov/SpectrumInfinity.lean). For `d ≥ 2`,
the labelled limits are zero once, `d - 1` once, then `j + d - 1` with
multiplicity `2 * multiplicity d j` at each positive degree `j`.

| Declarations | Meaning and proof idea |
| --- | --- |
| `mixedLimitValue`, `mixedValue_tendsto` | Define the limit of each label and apply the branch limits, keeping the Neumann zero mode separate. |
| `mixedLimitValue_le_iff`, `mixedLimitValue_lt_iff` | At a positive-degree block level, the weak and strict comparisons correspond exactly to degree `≤ κ` and degree `< κ`. |
| `mixedSample_card_succ` | All labels through degree `κ` number `2 * cumulative d κ`. |
| `mixedLimit_filter_le`, `mixedLimit_filter_lt` | Identify the filtered limiting labels with the appropriate degree-prefix samples. |
| `finite_limit_statistic_eq` | The weak count puts a block statistic at or below the level; the strict count rules out a smaller value. |
| `mixedEigenvalue_tendsto_block` | The sample chosen at time one computes the ordered value at every later time. Pass its labelled limits through the finite statistic and identify the limiting level by the block counts. |

The final theorem is for positive-degree blocks: if
`2 * cumulative d (κ - 1) ≤ k < 2 * cumulative d κ`, with `κ ≥ 1`, the
limit is `κ + d - 1`. These are the block limits used by the finite-critical-length
argument. Labels keep all coincident limits with their multiplicities.

`finiteEigenvalue_tendsto` passes limits through a fixed finite statistic.
The equality `=ᶠ[atTop]` identifies that statistic with the ordered family
for all sufficiently large times; `eventually_ge_atTop 1` supplies the range
where the sample chosen at time one applies.

## How to read the twenty-fourth file

Open [SpectrumZero.lean](Steklov/SpectrumZero.lean). Its goal is the limit
zero for every fixed ordered index as positive time tends to zero.

| Declarations | Meaning and proof idea |
| --- | --- |
| `neumann_nonneg`, `mixedValue_nonneg` | Separate the Neumann zero mode from positive degrees; the Dirichlet gap inequality gives positivity of its branch. |
| `mixedEigenvalue_nonneg` | A valid finite statistic of nonnegative labels is nonnegative. |
| `sampleEigenvalue_le_of_neumann` | One Neumann copy at each degree through `k` supplies `k + 1` labels. Any common upper bound for their values bounds the `k`th statistic. |
| `neumann_tendsto_zero` | The quotient is continuous at zero because its denominator there is positive; its value at zero is zero. Restrict the resulting limit to positive times. |
| `mixedEigenvalue_tendsto_zero` | Bound the ordered value between zero and the sum of the Neumann branches through degree `k`. Each term of that fixed finite sum tends to zero, so apply squeezing. |

The finite collection is independent of time. Its sum dominates each of its
nonnegative terms, hence supplies the upper bound needed by the sampling lemma.
The full sample representing the ordered value may still change with time;
the common upper sum is enough for the limit argument.

`𝓝[>] 0` denotes the right-hand neighborhood filter at zero.
`self_mem_nhdsWithin` ensures its times are positive, and `single_le_sum`
bounds each selected Neumann value by the whole nonnegative sum. The squeeze
theorem uses these inequalities only eventually in that right-hand filter.

## How to read the twenty-fifth file

Open [Attainment.lean](Steklov/Attainment.lean). Its single theorem is a
general compactness result for a real-valued function on positive arguments.

| Declaration | Meaning and proof idea |
| --- | --- |
| `exists_positive_maximum` | If the function is continuous on `(0, ∞)`, tends to zero at zero and to `A` at infinity, and a positive argument `p` has value above both limits, then a positive finite argument attains its global maximum. |

The endpoint limits make every sufficiently small or sufficiently large
argument have value below `f p`. Choose
`a = min p (δ / 2)` and `b = max p T`, where `(0, δ)` is the small-argument
range and `T` is the large-argument threshold. The compact interval `[a, b]`
contains `p` and has positive left endpoint.

A compact maximum `q` has `f p ≤ f q`. For any positive `x`, either it lies
in the compact interval and maximality applies directly, or it lies in one
of the endpoint ranges and `f x < f p ≤ f q`. This proves global maximality.
The two strict hypotheses `0 < f p` and `A < f p` ensure dominance over
both endpoint limits.

`mem_nhdsGT_iff_exists_Ioo_subset` extracts the small positive interval from
the right-hand limit. `eventually_atTop.mp` extracts the large threshold.
`isCompact_Icc.exists_isMaxOn` supplies the compact maximizer, and the last
three cases extend its comparison to every positive argument. The next file
applies this theorem after verifying its hypotheses for the explicit family.

## How to read the twenty-sixth file

Open [MixedMain.lean](Steklov/MixedMain.lean). This file assembles the
finite-critical-length conclusion for the constructed explicit mixed family,
for ambient dimension `n ≥ 3` and index `k ≥ criticalIndexBound n`.

| Declarations | Meaning and proof idea |
| --- | --- |
| `mixedLengthValue`, `mixedGlobalBound` | Express the ordered value at logarithmic time `log (1 + L/2)` and define its supremum over positive lengths. |
| `log_radius_tendsto` | The affine radius `1 + L/2` tends to infinity, and so does its logarithm. |
| `mixedLengthValue_has_finite_maximum` | Combine the positive test gain, continuity, and endpoint limits in time. Apply `exists_positive_maximum`, convert its maximizing time `q` to `L = 2(exp q - 1)`, and transfer the comparison to every positive length. |
| `mixedSpectrum_main` | The maximum belongs to the positive-length image and bounds every image value. The image is therefore nonempty and bounded above, and its supremum equals that maximum. |

The exact limiting level is `κ + n - 2`, where `κ` is the degree block of
the index. It is positive, so the strict test gain also supplies the
positivity needed to dominate the zero-time limit. The maximizer is first
obtained in logarithmic time; positive competing lengths give positive
logarithmic times, which transfers global maximality to length.

`csSup_le` and `le_csSup` give the two comparisons identifying the attained
value with the real supremum. Their nonempty and boundedness requirements
are proved from the maximizer itself. The result is for the explicitly defined
family; the geometric spectral identification remains a separate obligation.

## How to read the twenty-seventh file

Open [Warping.lean](Steklov/Warping.lean). It proves the scalar profile and
energy-density estimates used in the source's Proposition `degenerated`.

| Declarations | Meaning and proof idea |
| --- | --- |
| `tent`, `warping_le_tent` | Define `1 + min r (L - r)` and bound every profile with endpoint values one and absolute derivative at most one by it. Use the mean-value bound from each endpoint. |
| `tent_eq_abs`, `smoothTent` | Express the tent using distance to the midpoint, then replace the absolute value by a square root and normalize at both endpoints. |
| `sqrt_sq_add_gap` | The smoothing correction `sqrt (x² + ε²) - |x|` lies between zero and `ε` for `ε ≥ 0`. |
| `smoothTent_zero`, `smoothTent_end` | The endpoint square roots cancel, giving value one at both ends. |
| `one_le_smoothTent` | Inside the meridian interval, squared distance to the midpoint is at most `(L/2)²`, so the normalized profile stays at least one. |
| `smoothTent_error` | The difference of two corrections in `[0, ε]` gives a uniform error at most `ε`. |
| `smoothTent_contDiff`, `smoothTent_hasDerivAt`, `smoothTent_abs_deriv_lt_one` | A positive radicand gives smoothness. The derivative is the negative centered coordinate divided by its smoothed absolute value, hence has absolute value below one. |
| `smoothTent_le_tent`, `one_le_tent` | The general profile bound places the smoothing below the tent, while both endpoint distances show the tent is at least one. |
| `smoothTent_relative_lower` | Combine the additive error with `tent ≥ 1` to obtain `(1 - ε) * tent ≤ smoothTent`. |
| `energy_density_mono` | Nonnegative coefficients and monotonicity of natural powers give monotonicity of `A * h^d + B * h^(d - 2)` in the profile. |
| `energy_density_relative_lower` | From `q * H ≤ h` and `0 ≤ q ≤ 1`, obtain the common lower factor `q^d` for both density terms. The angular term uses `q^d ≤ q^(d - 2)`. |

The existing Lean error estimate `ε` is stronger than the sufficient `2ε`
estimate in the source. The geometric density uses `d = n - 1 ≥ 2`, so the
exponents `d` and `d - 2` are nonnegative. The abstract monotonicity lemma is
also true for every natural `d`, using natural-number subtraction; this wider
algebraic statement is not a change to the geometric dimension range.

`HasDerivWithinAt` allows the first comparison to use derivatives within
the closed meridian interval. `ContDiff ℝ ∞` means infinite differentiability.
The strict slope and positivity results are analytic profile properties used
for the smooth approximation. The formal construction of a hypersurface and
the spectral min-max identification are separate from these scalar results.

## How to read the twenty-eighth file

Open [WarpedEnergy.lean](Steklov/WarpedEnergy.lean). The coefficients `A` and
`B` represent squared radial and angular derivative contributions after
integration over the sphere. The proofs treat them as abstract real functions.

| Declarations | Meaning and proof idea |
| --- | --- |
| `warpedEnergy` | Integrate `A r * h r ^ d + B r * h r ^ (d - 2)` over the meridian interval. |
| `energyDensity_continuousOn` | Continuous profiles and coefficients give a continuous polynomial density. |
| `warpedEnergy_mono` | Integrate the pointwise monotonicity inequality; continuity supplies interval integrability. |
| `continuous_tent` | The minimum of the two affine pieces is continuous. |
| `smoothTent_energy_comparison` | Integrate the relative lower density bound with `q = 1 - ε` and the upper bound from `smoothTent ≤ tent`, for `d ≥ 2`, `L > 0`, and `0 < ε ≤ 1`. |
| `smoothTent_energy_tendsto` | For fixed continuous nonnegative coefficients, squeeze the smoothing energy between `(1 - ε)^d * E(tent)` and `E(tent)` as positive `ε` tends to zero. |
| `energyDensity_intervalIntegrable` | Continuous powers on the compact interval are bounded multipliers of interval-integrable coefficients, so both density terms remain integrable. |
| `smoothTent_energy_comparison_integrable` | Use the same scalar bounds almost everywhere for interval-integrable coefficients that are nonnegative almost everywhere, then apply integral monotonicity. |

The comparison factor `(1 - ε)^d` is independent of `A` and `B`, which is
the uniformity needed in the source's variational comparison. The convergence
theorem is proved for fixed continuous coefficients; the last theorem gives
the two-sided comparison under the weaker integrability assumptions.

`∀ᵐ r ∂volume.restrict (Icc 0 L), ...` means that a property holds almost
everywhere on the meridian interval. `filter_upwards` combines interval
membership and the two coefficient sign conditions. The interval-integral
monotonicity lemmas then integrate the resulting density inequalities.
These energy estimates do not by themselves identify Sobolev traces or
prove a spectral min-max theorem.

## How to read the twenty-ninth file

Open [Crossings.lean](Steklov/Crossings.lean). It solves for the positive
times when the two explicit branches reach `κ + α`, with `α = n - 2 > 0`.
Here the degree `j` and level parameter `κ` are real numbers.

| Declarations | Meaning and proof idea |
| --- | --- |
| `dirichletCrossing`, `neumannCrossing` | Define the logarithmic crossing formulas obtained by solving for `exp ((2j + α)t)`. |
| `dirichletCrossing_ratio_gt_one`, `neumannCrossing_ratio_gt_one` | Compare the numerator and denominator of each solved ratio. Use `0 ≤ j < κ` for Dirichlet and `0 < κ < j` for Neumann. |
| `dirichletCrossing_pos`, `neumannCrossing_pos` | Both logarithms and rates are positive, so the crossing times are positive. |
| `dirichletCrossing_exp`, `neumannCrossing_exp` | Cancel the nonzero rate and use `exp (log R) = R` for the positive ratio. |
| `dirichletCrossing_spec`, `neumannCrossing_spec` | Substitute the exponential identity into the branch formula and clear nonzero denominators to obtain the level exactly. |
| `dirichletCrossing_unique`, `neumannCrossing_unique` | Strict time monotonicity gives injectivity on positive times, hence uniqueness of each positive crossing. |

The definitions themselves are total real expressions. Their intended
crossing interpretation comes from the stated positivity and degree hypotheses.
`div_eq_iff` turns an equality involving a quotient into multiplication once
the denominator is known to be nonzero. `field_simp` and `ring` then check
the remaining rational and polynomial identities.

## How to read the thirtieth file

Open [TwoCrossings.lean](Steklov/TwoCrossings.lean). It gives a sufficient
condition for a finite maximum in the degree-κ block. Its geometric parameters
satisfy `d = n - 1 ≥ 2`, `κ ≥ 3`, and `1 ≤ a ≤ κ - 2`.

| Declarations | Meaning and proof idea |
| --- | --- |
| `crossingGap` | Subtract the Neumann crossing at degree `κ + a` from the Dirichlet crossing at degree `κ - a - 1`. Positivity leaves an interval between the crossings. |
| `crossingMultiplicityDefect` | Compare the two cumulative degree bounds with the block's first index. Compute in integers so negative differences are retained. |
| `sum_multiplicity_le_cumulative` | Bound the weight of any finite set of degrees through `J` by the cumulative weight through `J`; the set need not be an initial interval. |
| `twoCrossings_count_deficit` | Choose the midpoint time. Both selected endpoint branches are above the level, so degree monotonicity bounds contributing degrees. A nonpositive defect bounds the count including zero; removing its single mode makes the nonzero bound strict. |
| `twoCrossings_test_gain` | Convert the strict count deficit into a value above the fixed level `κ + d - 1` for every index at or beyond the block's first index, at one common time. |
| `twoCrossings_finite_maximum` | For an index inside the degree-κ block, the fixed level is its limit at infinity. Combine the test gain, continuity, and endpoint limits to obtain a positive finite maximizing time. |

The gain theorem applies to later indices above the same fixed level. The
finite-maximum theorem additionally restricts the index to the degree-κ block,
so that this level is its own limiting value. Its conclusion returns time;
the change of variables `L = 2 * (exp t - 1)` gives a finite positive length.

`exact_mod_cast` transfers ordered natural-number facts to real degree
comparisons. `omega` handles integer and natural-number index arithmetic.
In particular, it uses the integer defect inequality without truncating its
subtraction. The zero-mode identity supplies the extra unit responsible for
the strict nonzero count deficit.

## How to read the thirty-first file

Open [CrossingEstimates.lean](Steklov/CrossingEstimates.lean). It prepares
the exact formulas and error bounds for the source's crossing-time expansion.
The real scalar `h` represents `n - 2`; it is not a warping profile here.

| Declarations | Meaning and proof idea |
| --- | --- |
| `log_one_add_error` | For `|z| ≤ 1/2`, bound the first-order logarithmic error by `2z²`. Apply Mathlib's remainder formula at `-z` and bound its denominator below by `1/2`. |
| `abs_log_one_add_le` | Use the triangle inequality and `2z² ≤ |z|` on that range to obtain `|log (1 + z)| ≤ 2|z|`. |
| `crossingU`, `crossingV` | Define the logarithmic numerators of the Neumann and Dirichlet crossing times. Their rates are respectively `2κ + 2a + h` and `2κ - 2a - 2 + h`. |
| `crossingU_decomposition` | For `h ≥ 0`, `κ > 0`, and `a > 0`, separate `log (2κ/a)` and two relative perturbation logarithms by factoring the positive ratio. |
| `crossingV_decomposition` | Under the additional condition `a + 1 < κ`, separate the same common logarithm, the offset correction, and the possibly negative relative numerator perturbation. Its logarithm still has positive argument. |
| `crossing_difference_formula` | Express the crossing-time difference as `V` and `U` divided by their rates. This is an algebraic identity for all real parameters, with crossing interpretations supplied by separate domain results. |

The decompositions are exact; small perturbations are needed only when
applying the error estimates. `Real.log_mul` and `Real.log_div` split
logarithms after nonzero factor conditions have been established using
positivity. `linarith only [...]` and `nlinarith` verify the resulting linear
and polynomial inequalities from the named range bounds.

## How to read the thirty-second file

Open [CrossingRemainder.lean](Steklov/CrossingRemainder.lean). In the source,
`h = n - 2`; the quantities `U` and `V` are the Neumann and Dirichlet
logarithmic numerators. This file quantifies the expansion
`V - U = -1/a - a/κ + error`.

| Declarations | Meaning and proof idea |
| --- | --- |
| `crossing_log_difference_error` | Use the four individual hypotheses `|z| ≤ 1/2` to bound four logarithmic remainders by `2z²`. An exact decomposition leaves the linear correction `-(1/(2κ) + h/(κ + a))`, whose absolute value is at most `(h + 1)/κ`. |
| `crossing_log_difference_error_uniform` | Under `h ≥ 0`, `a ≥ 2`, and `2(a + h + 1) ≤ κ`, the relative size `r = (a + h + 1)/κ ≤ 1/2` bounds the three degree-dependent perturbations. Their quadratic errors total at most `6r²`, while the offset error contributes `2/a²`. |

Subtracting the exact decompositions cancels the common logarithm
`H = log (2κ/a)`. Keeping `-a/κ` in the leading part is essential for
the later transition constant. The error decomposition makes its origin
visible before any inequalities are applied.

`abs_le.mp` converts an absolute bound into lower and upper bounds;
`abs_le.mpr` combines the resulting inequalities into the final absolute
bound. The divisions are compared only after positivity of their
denominators is established. The uniform theorem then squares the relative
bounds and collects the three quadratic contributions.

## How to read the thirty-third file

Open [CrossingLogSizes.lean](Steklov/CrossingLogSizes.lean). It bounds
both logarithms near their common leading term and prepares the denominator
expansion used in the next file.

| Declarations | Meaning and proof idea |
| --- | --- |
| `crossing_log_size_bounds` | With `H = log (2κ/a)` and `r = (a + h + 1)/κ`, prove `|U - H| ≤ 4r` and `|V - H| ≤ 2/a + 2r`. Check the same small-perturbation range, apply `|log (1 + z)| ≤ 2|z|`, cancel `H`, and use the triangle inequality. |
| `inv_one_add_error` | For `|z| ≤ 1/2`, prove that `1/(1 + z)` differs from `1 - z` by at most `2z²`. The exact difference is `z²/(1 + z)`, and `1 + z ≥ 1/2`. |

The first lemma assumes `h ≥ 0`, `a ≥ 2`, and
`2(a + h + 1) ≤ κ`. The reciprocal lemma is independent of those
parameters and applies to either normalized crossing denominator.
Its remainder is nonnegative, so removing the absolute value requires
only the signs of the square and the denominator.

`abs_add_le` is the triangle inequality, and `abs_div` separates an
absolute value of a quotient. Naming the numerator bounds and positive
denominators keeps these analytic reductions distinct from the polynomial
inequalities checked by `nlinarith`.

## How to read the thirty-fourth file

Open [UniformCrossing.lean](Steklov/UniformCrossing.lean). It assembles
the preceding estimates into a finite error bound for the crossing gap.
Write `T = tD(κ - a - 1; κ) - tN(κ + a; κ)` and `H = log (2κ/a)`.

| Declarations | Meaning and proof idea |
| --- | --- |
| `crossing_time_error` | Under `h ≥ 0`, `a ≥ 2`, and `4(a + h + 1) ≤ κ`, bound the absolute error in `2κT = -1/a + (a/κ)(2H - 1)` by `2/a² + 4(h + 1)(H + 2)/κ + 20(H + 2)((a + h + 1)/κ)²`. |
| `crossing_time_scaled_error` | Multiply that inequality by the positive offset `a` to bound `2κaT` around `-1 + (a²/κ)(2H - 1)`, the expression whose sign is later studied. |

The proof uses the relative size `r = (a + h + 1)/κ ≤ 1/4`.
The two normalized rates are `1 + zD` and `1 + zN`; their reciprocals
are called `A` and `B`, so `2κT = A V - B U` exactly.
The main algebraic identity separates five contributions:

1. The error in `V - U + 1/a + a/κ`.
2. The error from replacing `U + V` by `2H`, multiplied by `a/κ`.
3. The remaining shift term `((2 - h)V + hU)/(2κ)`.
4. The Dirichlet reciprocal remainder multiplied by `V`.
5. The Neumann reciprocal remainder multiplied by `U`.

The logarithm bounds give `|U|, |V| ≤ H + 2`; the reciprocal bounds
give quadratic errors at most `2r²`. The proof adds all five bounds
and collects their coefficients into the constants `4` and `20`.
These constants are uniform over the stated finite parameter range.

This bound deliberately allows a larger middle term than the source's
displayed big-O remainder. It preserves the exact leading terms and is
sufficient for the later small-o conclusion: `TransitionRemainders.lean`
and `SequenceRemainders.lean` prove that the scaled error tends to zero
even after multiplication by the dimension parameter. No limit assertion
is assumed in this file. `abs_mul` and positivity of `a` justify the final
change of normalization.

## How to read the thirty-fifth file

Open [MultiplicityPolynomial.lean](Steklov/MultiplicityPolynomial.lean).
It defines the source's `P_n` as a real function, with `d = n - 1 ≥ 2`,
and connects its values to the discrete numerical multiplicities.

| Declarations | Meaning and proof idea |
| --- | --- |
| `multiplicityPolynomial` | Define `P(x) = ((2x + d - 2)/d!) * ∏ r = 0, ..., d - 2, (x + r)`. |
| `multiplicityPolynomial_nat`, `multiplicityPolynomial_zero` | At `J + 1` recover the cumulative multiplicity through `J`; at zero use the zero factor to recover the convention for cumulative degree `-1`. |
| `multiplicityPolynomial_nonneg`, `multiplicityPolynomial_monotoneOn` | Nonnegative, increasing factors give nonnegativity and monotonicity for `x ≥ 0`. |
| `multiplicityPolynomial_bounds` | Compare each consecutive factor with `x` and `x + d`, then compare the coefficient, to bound `P(x)` between `(2/d!)x^d` and `(2/d!)(x + d)^d`. |
| `multiplicityPolynomial_rounding_lower` | The successor of `ceil x - 1` is at least positive `x`. Polynomial monotonicity and interpolation give a lower bound for the cumulative count through the strictly rounded degree. |
| `multiplicityPolynomial_nat_pos`, `multiplicityPolynomial_step` | At positive integer `κ`, obtain the cumulative count through `κ - 1`; consecutive differences recover individual positive-degree multiplicities. |
| `polynomialDegrees_obstruction` | If two positive continuous root degrees have polynomial sum greater than `2P(κ)`, strict rounding gives enough degrees below the level to put the first block index strictly below its limiting value. |
| `crossingMultiplicityDefect_polynomial` | Express the integer defect as `P(κ + a) + P(κ - a - 1) - 2P(κ)`, checking the natural-number subtractions using `κ ≥ 3` and `a ≤ κ - 2`. |

The obstruction criterion supplies a count comparison at a given positive
time; the root equations and strict polynomial excess are its hypotheses.
Later analytic estimates prove those hypotheses in the required ranges.
The real polynomial avoids negative natural indices, and the integer
interpolation lemmas restore the exact cumulative counts when needed.

`prod_congr` proves equality factor by factor; `prod_le_prod₀` compares
nonnegative products. `Nat.cast_sub` needs an explicit index bound because
natural subtraction truncates at zero. `exact_mod_cast` converts the final
strict real count inequality back to a strict natural-number inequality.

## How to read the thirty-sixth file

Open [MultiplicityDerivatives.lean](Steklov/MultiplicityDerivatives.lean).
It computes and estimates the first logarithmic derivative on `x > 0`.

| Declarations | Meaning and proof idea |
| --- | --- |
| `multiplicityLogSlope` | Define the reciprocal sum `2/(2x + d - 2) + ∑ r = 0, ..., d - 2, 1/(x + r)`. |
| `multiplicityPolynomial_differentiable` | The finite product of affine factors is differentiable on all real arguments, for every natural `d`. |
| `multiplicityPolynomial_pos` | For `d ≥ 2` and `x > 0`, the leading-monomial lower bound makes `P(x)` strictly positive. |
| `multiplicityPolynomial_logDeriv` | Use the logarithmic derivative of a product, with all factors nonzero, to prove `P'(x)/P(x) = multiplicityLogSlope d x`. |
| `multiplicityPolynomial_deriv` | Multiply by the nonzero polynomial value to obtain the product form `P' = P * multiplicityLogSlope`. |
| `reciprocal_shift_error` | For `x > 0`, `c ≥ 0`, the difference `1/x - 1/(x + c)` equals `c/(x(x + c))` and lies between zero and `c/x²`. |
| `multiplicityLogSlope_error` | Rewrite the leading term with shift `(d - 2)/2`. There are `d` nonnegative shifts, all at most `d`, so adding their errors gives `0 ≤ d/x - multiplicityLogSlope d x ≤ d²/x²`. |

`logDeriv` denotes the derivative divided by the function value.
`HasDerivAt` records both differentiability at a point and the derivative's
exact value. `logDeriv_fun_mul` and `logDeriv_fun_prod` turn products into
sums after differentiability and nonzero factors have been checked.
The factorial is constant in `x`, so it cancels from the logarithmic slope.

## How to read the thirty-seventh file

Open [MultiplicityMoments.lean](Steklov/MultiplicityMoments.lean).
It organizes higher derivatives through the powers of the same reciprocals.

| Declarations | Meaning and proof idea |
| --- | --- |
| `multiplicityMoment` | Define `M_k(x)` as the sum of the `k`th powers of the `d` reciprocals. Count repeated shifts separately, since each comes from a factor of the polynomial. |
| `multiplicityMoment_one` | The first moment is the logarithmic slope; normalize the leading reciprocal denominator and compare the identical sums. |
| `multiplicityMoment_bounds` | For `d ≥ 2` and `x > 0`, each summand lies between zero and `1/x^k`, giving `0 ≤ M_k(x) ≤ d/x^k`, including `k = 0`. |
| `shifted_reciprocal_power_hasDerivAt` (private) | Apply the inverse and power rules to one factor, obtaining derivative `-k * (1/(x + c))^(k + 1)`. Treat power zero separately. |
| `multiplicityMoment_hasDerivAt` | Differentiate the leading factor and finite sum, then factor out `-k` to prove `M_k' = -k M_{k+1}`. |
| `multiplicityMoment_two_le_square` | Nonnegative cross terms imply `M_2 ≤ M_1²`; compare the sum of squares with the square of the sum and include the leading reciprocal. |

The moment definitions are algebraic tools, with no probabilistic
normalization. Their shifts are `(d - 2)/2` and `0, ..., d - 2`.
When `k = 0`, every summand is one, so the moment is the constant `d`
and the derivative formula still gives zero.

`HasDerivAt.fun_sum` differentiates a finite sum term by term.
`convert` matches the derivative produced by the chain rule with the desired
algebraic expression. The last inequality supplies the sign in the later
identity `P'' = P(M_1² - M_2)`, hence the polynomial's convexity.

## How to read the thirty-eighth file

Open [MultiplicityHigherDerivatives.lean](Steklov/MultiplicityHigherDerivatives.lean).
Here `P` is the interpolation polynomial, `d = n - 1 ≥ 2`, and `M_k`
is the reciprocal moment. All derivative identities below use `x > 0`.

| Declarations | Meaning and proof idea |
| --- | --- |
| `multiplicityPolynomial_hasDerivAt` | Record `P' = P M_1` as an exact derivative assertion, using the known first derivative and the first-moment identity. |
| `multiplicityPolynomial_second_hasDerivAt`, `multiplicityPolynomial_second_deriv` | Differentiate `P M_1` using `M_1' = -M_2` to get `P'' = P(M_1² - M_2)`. Transfer the derivative through equality on nearby positive points and extract its value. |
| `multiplicityPolynomial_third_hasDerivAt`, `multiplicityPolynomial_third_deriv` | Differentiate once more using `M_2' = -2M_3`, giving `P''' = P(M_1³ - 3M_1 M_2 + 2M_3)`. |
| `multiplicityPolynomial_second_nonneg` | The exact second-derivative formula has nonnegative factors: `P > 0` and `M_1² - M_2 ≥ 0`. This supplies the derivative sign used for convexity. |
| `multiplicityPolynomial_third_bound` | Bound the three absolute moment terms using `M_k ≤ d/x^k`, then collect `d³ + 3d² + 2d ≤ 6d³` to obtain `|P'''| ≤ 6P d³/x³`. |
| `multiplicityPolynomial_second_bound` | Remove the absolute value using the second-derivative sign, discard the nonnegative subtracted moment, and obtain `|P''| ≤ P d²/x²`. |

These bounds are relative to `P(x)`, rather than the discrete multiplicity
`m_κ` used to normalize the source's final Taylor expansion. Later files
establish that additional comparison. Keeping the moment cancellations
explicit also allows the sharper normalized second-derivative estimate in
the next file.

`HasDerivAt.congr_of_eventuallyEq` transfers a derivative between functions
that agree in a neighborhood of the point. The identity for the derivative
of `P` is available for positive arguments, and positivity is preserved on
a sufficiently small neighborhood of positive `x`.
`eventually_gt_nhds` and `filter_upwards` express precisely that local step.

## How to read the thirty-ninth file

Open [MultiplicityDerivativeBounds.lean](Steklov/MultiplicityDerivativeBounds.lean).
It compares `P''/P` with the normalized second derivative of the leading
monomial `(2/d!)x^d`, namely `d(d - 1)/x²`.

| Declarations | Meaning and proof idea |
| --- | --- |
| `reciprocal_square_shift_error` (private) | For `x > 0`, `c ≥ 0`, factor `1/x² - 1/(x + c)²` as a reciprocal difference times a reciprocal sum. Bound those factors by `c/x²` and `2/x` to obtain a nonnegative error at most `2c/x³`. |
| `multiplicityMoment_two_error` | Sum the squared reciprocal deficits over all `d` shifts, each at most `d`, proving `0 ≤ d/x² - M_2 ≤ 2d²/x³`. |
| `multiplicityPolynomial_second_error` | Bound `(d/x)² - M_1²` by factoring it as `(d/x - M_1)(d/x + M_1)`. Combine that bound with the second-moment deficit to prove `|P''/P - d(d - 1)/x²| ≤ 4d³/x³`. |

The two deficits are nonnegative. The error in `M_1² - M_2` is their
difference, so its absolute value is bounded by their sum. Both estimates
hold for every `d ≥ 2` and positive `x`; no large-degree hypothesis is
needed. Canceling `P(x)` is justified by its established strict positivity.
The discrete normalization by `m_κ` is still a subsequent step.

`one_div_pow` matches squares of reciprocals with reciprocals of squares.
`sum_sub_distrib` expresses the total moment deficit as the sum of the
individual deficits. `abs_le.mpr` then assembles the two final inequalities
into an absolute-error bound.

## How to read the fortieth file

Open [QuadraticTaylor.lean](Steklov/QuadraticTaylor.lean). It is a general
calculus lemma, independent of the multiplicity polynomial.

| Declaration | Meaning and proof idea |
| --- | --- |
| `quadratic_taylor_error` | If `f` is `C³` and `|f'''| ≤ B` on the closed interval joining `x₀` and `x`, then the error after its quadratic Taylor polynomial at `x₀` is at most `B|x - x₀|³/6`. Handle equal endpoints directly; otherwise apply Mathlib's Lagrange remainder theorem. |

The hypothesis is `ContDiff ℝ 3 f`, expressing three continuous derivatives
on all real arguments. The bound on the third derivative is required only
on the joining interval. It already implies `B ≥ 0`, because that interval
contains an endpoint; no separate sign assumption is added.

`uIcc x₀ x` is the closed interval from the smaller endpoint to the larger,
and `uIoo x₀ x` is its open counterpart. This makes the theorem valid for
both positive and negative increments, as needed when the source later
uses `a` and `-a - 1`.

Mathlib writes the Taylor polynomial using derivatives within the interval.
For distinct endpoints, `uniqueDiffOn_uIcc` permits conversion to ordinary
derivatives at the base point. The Lagrange theorem supplies an interior
point for the exact cubic remainder; its third derivative is bounded by
`B`, and the factorial is `3! = 6`.

## How to read the forty-first file

Open [MultiplicityTaylor.lean](Steklov/MultiplicityTaylor.lean). It applies
the general Taylor estimate to the source's polynomial `P_n`, with
`d = n - 1 ≥ 2`, and then to the multiplicity defect `F_n`.

| Declarations | Meaning and proof idea |
| --- | --- |
| `multiplicityPolynomial_contDiff` | The interpolation formula is smooth on all of ℝ for every natural dimension parameter, since it is a finite product of affine factors with a constant denominator. |
| `multiplicityPolynomial_third_interval` | For `y ∈ [l, u]` and `l > 0`, replace `P(y)` by `P(u)` and `1/y³` by `1/l³` in the third-derivative bound, obtaining `|P'''(y)| ≤ 6P(u)d³/l³`. |
| `multiplicityPolynomial_taylor_error` | For base point `κ` and evaluation point `x` in that interval, the quadratic Taylor error is at most `P(u)d³/l³ * |x - κ|³`. The joining interval is contained in `[l, u]` in either endpoint order, and Taylor's `1/6` cancels the derivative bound's `6`. |
| `crossingMultiplicityDefect_taylor_error` | Expand `P(κ + a)` and `P(κ - a - 1)` at `κ` on their common positive interval. The leading terms of `F_n` are `-P'(κ) + (a² + a + 1/2)P''(κ)`; bound the remaining error by the sum of two cubic remainders. |

The natural range `κ ≥ 3`, `a ≤ κ - 2` makes the lower endpoint
`κ - a - 1` positive. The upper endpoint is `κ + a`, so the explicit
remainder is bounded by
`P(κ + a)d³/(κ - a - 1)³ * (a³ + (a + 1)³)`.
This is a finite bound before division by the discrete multiplicity `m_κ`.

The coefficient identities come from adding the increments: `a + (-a - 1) = -1`
and `(a² + (-a - 1)²)/2 = a² + a + 1/2`. The exact polynomial expression
for the defect makes the constant terms cancel. `abs_add_le` then combines
the two absolute-error bounds; the remaining algebra is checked by `ring`.

## How to read the forty-second file

Open [MultiplicityNormalization.lean](Steklov/MultiplicityNormalization.lean).
It compares the continuous derivative at an integer degree with the discrete
multiplicity `m_κ = multiplicity d κ`.

| Declarations | Meaning and proof idea |
| --- | --- |
| `dimension_mul_cumulative_le` | For `d ≥ 1`, `κ ≥ 1`, prove `d * cumulative d κ ≤ (κ + d) * m_κ`. Expand the binomial formulas and apply weighted binomial identities. |
| `cumulative_div_multiplicity_le` | Cast that bound to ℝ and divide by positive quantities to obtain `cumulative d κ / m_κ ≤ (κ + d)/d` for `d ≥ 2`. |
| `multiplicityPolynomial_unit_difference` | Reindex the known polynomial-step identity to give `P(κ + 1) - P(κ) = m_κ` at positive integer `κ`. |
| `multiplicityPolynomial_first_normalized_error` | The mean value theorem gives `c ∈ (κ, κ + 1)` with `P'(c) = m_κ`. Bound the variation of `P'` by a common second-derivative bound, divide by `m_κ`, and use the cumulative ratio estimate to get `|P'(κ)/m_κ - 1| ≤ d(κ + d)/κ²`. |

The interval bound is `B = P(κ + 1)d²/κ²`, and `|c - κ| ≤ 1`, so
`|P'(c) - P'(κ)| ≤ B`. The identity `P(κ + 1) = cumulative d κ`
then supplies the ratio needed for normalization. This distinction in
indexing matters: `P(κ)` instead equals the cumulative count through `κ - 1`.
For `κ ≥ d`, the final bound is at most `2d/κ`, giving the source's
first normalized derivative estimate in an explicit finite form.

`exists_deriv_eq_slope` is the mean value theorem. The convex-interval
estimate `Convex.norm_image_sub_le_of_norm_deriv_le`, applied to `P'`,
turns the second-derivative bound into a bound on its variation.
`Real.norm_eq_abs` expresses that general norm estimate using real absolute
values. All divisions are justified by the proved positive multiplicity.

## How to read the forty-third file

Open [MultiplicityGrowth.lean](Steklov/MultiplicityGrowth.lean). It bounds
the increase of the interpolation polynomial between real endpoints
`0 < l ≤ u`, for `d = n - 1 ≥ 2`.

| Declarations | Meaning and proof idea |
| --- | --- |
| `multiplicityPolynomial_growth` | Each nonnegatively shifted factor satisfies `u + c ≤ (u/l)(l + c)`. Multiply the `d` comparisons to prove `P(u) ≤ (u/l)^d P(l)`. |
| `multiplicityPolynomial_growth_exp` | Use `u/l = 1 + (u - l)/l ≤ exp ((u - l)/l)` and raise to power `d`, obtaining `P(u) ≤ exp (d(u - l)/l)P(l)`. |
| `multiplicityPolynomial_growth_two` | If `d(u - l)/l ≤ log 2`, exponential monotonicity bounds the growth factor by two, giving `P(u) ≤ 2P(l)`. |

There are `d - 1` consecutive factors and one leading affine coefficient.
That coefficient has a nonnegative shift because `d ≥ 2`. Their separate
comparisons therefore produce exactly the exponent `d` in the power bound.
These are finite statements without an asymptotic hypothesis; later range
lemmas verify the smallness condition on intervals used for Taylor estimates.

`prod_le_prod₀` multiplies comparisons between nonnegative factors.
`prod_mul_distrib` extracts the repeated ratio from the product, and
`Real.exp_nat_mul` identifies a power of an exponential with the exponential
of the multiplied exponent. The lower endpoint is positive throughout, so
the ratio `u/l` and every denominator have the intended meaning.

## How to read the forty-fourth file

Open [NormalizedMultiplicity.lean](Steklov/NormalizedMultiplicity.lean).
It changes the normalization of the second derivative from `P(κ)` to the
discrete multiplicity `m_κ`, where `P = P_n` and `d = n - 1`.

| Declaration | Meaning and proof idea |
| --- | --- |
| `multiplicityPolynomial_second_normalized_error` | For `κ ≥ d ≥ 2`, prove `|P''(κ)/m_κ - (d - 1)/κ| ≤ 12d²/κ²`. Use the polynomial-to-multiplicity ratio, the first normalized derivative, and the logarithmic-slope estimate in an exact two-term error identity. |

The local ratios are `R = P/m_κ`, `S = P'/m_κ`, `N = P''/P`,
`L = P'/P`, and `I = (d - 1)/κ`, all at degree `κ`. Since `S = R L`,
the error is exactly `R(N - I L) + I(S - 1)`.
The bounds `R ≤ 2κ/d`, `|N - I L| ≤ 5d³/κ³`, and
`|S - 1| ≤ 2d/κ` give contributions at most `10d²/κ²` and `2d²/κ²`.

The residual `N - I L` combines the existing approximation to `P''/P`
with the error in replacing `L` by `d/κ`. This explains why both kinds
of estimates from earlier files are needed. The resulting `12d²/κ²`
bound is sharper in dimension than the source's stated `O(d³/κ²)`.
All denominator cancellations use proved positivity of the polynomial,
dimension, degree, and numerical multiplicity.

## How to read the forty-fifth file

Open [UniformMultiplicityDefect.lean](Steklov/UniformMultiplicityDefect.lean).
It turns the Taylor expansion into a fully explicit finite bound for
`F_n/m_κ`, then provides a criterion certifying the integer defect's sign.

| Declarations | Meaning and proof idea |
| --- | --- |
| `crossingMultiplicityDefect_normalized_taylor` | Divide the two-shift Taylor bound by `m_κ`. The lower endpoint `l = κ - a - 1` is at least `κ/2`, while `P(κ + a)/m_κ ≤ 4κ/d`, giving a normalized remainder coefficient at most `32d²/κ²`. |
| `crossingMultiplicityDefect_uniform_error` | Replace `P'/m_κ` by `1` and `P''/m_κ` by `(d - 1)/κ` in the normalized Taylor expression. Bound the total error in `F_n/m_κ = -1 + (d - 1)a²/κ + error` by `4d(a + 1)/κ + 80d²(a + 1)³/κ²`. |
| `crossingMultiplicityDefect_neg_of_error` | If that explicit error is strictly smaller than `1 - (d - 1)a²/κ`, the normalized defect is negative. Positivity of `m_κ` and the order-preserving integer cast give `F_n < 0`. |

All three results assume `d ≥ 2`, `κ ≥ d`, `a ≥ 1`,
`2(a + 1) ≤ κ`, and `d(a - 1)/(κ + 1) ≤ log 2`.
The first interval condition bounds reciprocal powers at the lower endpoint.
The logarithmic condition gives `P(κ + a) ≤ 2P(κ + 1)` through the
previous growth lemma. Combining this with the cumulative ratio bound
supplies the normalized upper-endpoint comparison.

The main proof uses `S = P'/m_κ`, `D = P''/m_κ`, `I = (d - 1)/κ`,
`q = a² + a + 1/2`, and Taylor error `T = F_n/m_κ + S - qD`.
The total error is exactly
`T + (1 - S) + q(D - I) + (a + 1/2)I`.
The scales `b = d/κ` and `e = d²/κ²` help collect these four terms
into the constants `4` and `80`.

This file proves finite inequalities and a conditional sign test.
Later limit arguments establish decay of the explicit error and verify
the sign margin in the transition range. In particular, the little-o
expansion is a later conclusion, rather than an assumption here.
`abs_div` uses positivity of `m_κ`, and `exact_mod_cast` transfers the
last strict real inequality back to the integer defect.

## How to read the forty-sixth file

Open [MultiplicityLowerGrowth.lean](Steklov/MultiplicityLowerGrowth.lean).
It proves a lower polynomial comparison used when the Neumann branch alone
must supply enough values in the early-time obstruction.

| Declarations | Meaning and proof idea |
| --- | --- |
| `multiplicityPolynomial_lower_dilation` | For `d ≥ 2`, `κ > 0`, `τ ≥ 1`, and `z ≥ τκ + (τ - 1)d`, each affine factor at `z` is at least `τ` times its value at `κ`. Multiply the `d` comparisons to get `P(z) ≥ τ^d P(κ)`. |
| `multiplicityPolynomial_early_gain` | Under `κ ≥ d²`, use `τ = 1 + 2/d` and `z = κ(1 + 4/d) - (d - 1)`. The degree bound gives the required margin, and Bernoulli's inequality yields `τ^d ≥ 3`, hence `P(z) > 2P(κ)`. |

The margin handles every affine shift `c ≤ d`, since
`(τ - 1)(d - c) ≥ 0` implies `τ(κ + c) ≤ z + c`.
The consecutive factors have shifts `0, ..., d - 2`, and the leading
coefficient has shift `(d - 2)/2`, so all are covered.
Their nonnegative signs permit multiplying the inequalities.

The early-gain theorem is finite and already valid at the polynomial
scale `κ ≥ d²`. Exponentially large transition degrees eventually meet
this bound. Strict positivity of `P(κ)` turns the factor-at-least-three
comparison into a strict factor-greater-than-two comparison.
`one_add_mul_le_pow` supplies Bernoulli's inequality; `prod_mul_distrib`
collects the `d` scale factors in the polynomial formula.

## How to read the forty-seventh file

Open [LowerTaylor.lean](Steklov/LowerTaylor.lean). It is a general real
calculus result used to obtain lower bounds from the second derivative.

| Declaration | Meaning and proof idea |
| --- | --- |
| `linear_taylor_lower` | If `f` is `C²` and `f'' ≥ B` on the joining interval, prove `f(x) ≥ f(a) + (x - a)f'(a) + (x - a)²B/2`. The first-order Lagrange remainder evaluates `f''` at an interior point; multiply its lower bound by the nonnegative squared increment. |

The hypothesis is `ContDiff ℝ 2 f`, and `B` may be any real lower bound.
The unordered interval `uIcc a x` handles either direction of increment.
When `a = x`, the statement is equality. Otherwise, the interval is
nondegenerate, so its within derivative at the base point agrees with the
ordinary derivative. The exact remainder has denominator `2! = 2`.

The later multiplicity argument uses a positive `B` for a quadratic gain
above the central degree and uses `B = 0` for a tangent-line bound.
`iteratedDerivWithin_eq_iteratedDeriv` converts the Taylor polynomial's
within derivative, while `mul_le_mul_of_nonneg_left` justifies preserving
the derivative inequality when multiplying by `(x - a)²`.

## How to read the forty-eighth file

Open [MultiplicityCurvature.lean](Steklov/MultiplicityCurvature.lean).
Here `P = P_n` and `d = n - 1`; curvature refers to the scalar second
derivative of this interpolation polynomial.

| Declarations | Meaning and proof idea |
| --- | --- |
| `multiplicityPolynomial_first_bounds` | For `d ≥ 2`, `κ > 0`, the first-moment bounds and `P' = P M_1` give `0 ≤ P'(κ) ≤ P(κ)d/κ`. |
| `multiplicityPolynomial_upper_interval_curvature` | For `d ≥ 4`, `κ ≥ 16d`, and `x ∈ [κ, 2κ]`, prove `P''(x) ≥ P(κ)d²/(16κ²)`. The normalized second derivative has a leading term that dominates its explicit error; monotonicity and the endpoint bounds make the resulting lower bound uniform. |
| `multiplicityPolynomial_tangent_lower` | For `d ≥ 2` and positive `κ`, `x`, use nonnegative second derivative on the joining interval in `linear_taylor_lower` with `B = 0`. This gives `P(x) ≥ P(κ) + (x - κ)P'(κ)`. |

For the positive curvature bound, `d ≥ 4` gives
`d(d - 1) ≥ 3d²/4`. Since `x ≥ κ ≥ 16d`, the normalized error
`4d³/x³` is at most `d²/(4x²)`. Retain the coarse lower bound
`P''(x)/P(x) ≥ d²/(4x²)`, then use `P(x) ≥ P(κ)` and `x ≤ 2κ`.
The resulting positive constant is shared over the whole interval
`[κ, 2κ]`; the tangent bound applies on either side of the base point.

These estimates are finite. Later range lemmas show that exponentially
large transition degrees satisfy `κ ≥ 16d`. The source's obstruction
argument uses such bounds to turn a positive displacement's curvature gain
into a strict polynomial-pair excess despite the linear contribution.

## How to read the forty-ninth file

Open [PolynomialPairTaylor.lean](Steklov/PolynomialPairTaylor.lean).
It keeps both increment sums in a two-point expansion at positive `κ`.

| Declaration | Meaning and proof idea |
| --- | --- |
| `multiplicityPolynomial_pair_taylor_lower` | For `d ≥ 2`, `0 ≤ H ≤ κ/2`, `|u|, |v| ≤ H`, and `dH/κ ≤ log 2`, bound `P(κ + u) + P(κ + v)` below by `2P(κ) + (u + v)P'(κ) + (u² + v²)P''(κ)/2 - 32P(κ)d³H³/κ³`. |

The common interval is `[κ - H, κ + H]`. Its lower endpoint is
positive and at least `κ/2`; the smallness condition gives
`P(κ + H) ≤ 2P(κ)`. Therefore the single-point Taylor coefficient
`P(κ + H)d³/(κ - H)³` is at most `16P(κ)d³/κ³`.
Each remainder has absolute value at most that coefficient times `H³`.
Taking the lower sides of both bounds and adding gives the loss `32`.

The increments are arbitrary bounded real numbers. Later root estimates
choose them as continuous degrees minus `κ`. Keeping `u + v` intact
preserves the cancellation of their opposite leading terms, while
`u² + v²` supplies the quadratic gain. The theorem does not need those
later root equations or any limit hypothesis.

`abs_le.mp` extracts the lower inequality from an absolute-error bound.
`linear_combination` then adds the two inequalities and collects their
linear and quadratic terms into the displayed form.

## How to read the fiftieth file

Open [BlockLogBounds.lean](Steklov/BlockLogBounds.lean). Here `d = n - 1 ≥ 2`,
`J` is the last degree in a cumulative sum, and `2 * cumulative d J`
is the first index of the degree-`J + 1` block.

| Declaration | Meaning and proof idea |
| --- | --- |
| `block_log_error_bounds` | The error in approximating the log block index by `log 4 - log (d!) + d log (J + 1)` lies between zero and `d²/(J + 1)`. Take logarithms of the positive cumulative bounds and use `log z ≤ z - 1` on the ratio of their arguments. |

With `x = J + 1`, the lower and coarse upper cumulative bounds are
`(2/d!)x^d` and `(2/d!)(x + d)^d`. The two logarithmic leading expressions
therefore differ by `d(log (x + d) - log x)`. The ratio `(x + d)/x`
is positive, and its logarithm is at most `d/x`. This gives the explicit
error bound uniform in both dimension and degree.

The constant `log 4` comes from doubling the cumulative sum, whose own
leading coefficient is `2/d!`. `Real.log_le_log` requires positivity
before transferring inequalities through the logarithm. `Real.log_mul`,
`Real.log_div`, and `Real.log_pow` expand the leading expressions.

## How to read the fifty-first file

Open [LogFactorial.lean](Steklov/LogFactorial.lean). It extracts the precise
normalized factorial limit needed for the index asymptotic.

| Declaration | Meaning and proof idea |
| --- | --- |
| `log_factorial_normalized_tendsto` | Prove `log (d!)/d - log d → -1` using Mathlib's Stirling theorem, continuity of logarithm at the positive limit, and decay of the remaining terms after division by `d`. |

Mathlib defines `stirlingSeq d = d! / (sqrt (2d) * (d/exp 1)^d)`
and proves convergence to `sqrt π`. Its logarithm thus has a finite limit,
so `log (stirlingSeq d)/d → 0`. The terms `log 2/d` and `log d/d`
also tend to zero. For positive dimension, the logarithmic identity is
`log (d!)/d - log d = log (stirlingSeq d)/d + (log 2/d + log d/d)/2 - 1`.
Its only surviving term in the limit is `-1`.

`Tendsto` states convergence, `atTop` means the natural parameter tends
to infinity, and `𝓝 (-1)` specifies the limiting value. A cast transfers
the real-variable decay of `log d/d` to natural dimensions.
`filter_upwards` restricts the final algebra to the eventual range `d ≥ 1`,
where division and logarithmic identities have their required nonzero arguments.

## How to read the fifty-second file

Open [BlockAsymptotic.lean](Steklov/BlockAsymptotic.lean). It converts a
specified degree scale into the logarithmic scale of its first block index.

| Declarations | Meaning and proof idea |
| --- | --- |
| `block_index_log_asymptotic` | Given `log (J(d) + 1) - d + log d → c` and `d²/(J(d) + 1) → 0`, prove that `(log (2 * cumulative d (J d)) - d² + 2d log d)/d → 1 + c`. |
| `quarter_scale_block_index` | Substitute `c = -log 4` to obtain the coefficient `1 - log 4`, corresponding to degree scale `exp d/(4d)`. |

The proof first defines the error in the finite logarithmic approximation.
For all sufficiently large dimensions it lies between zero and
`d²/(J(d) + 1)`, so it tends to zero by squeezing. Dividing this error
by `d` still gives a vanishing term.

The normalized expression then splits exactly into
`log 4/d - (log (d!)/d - log d) + (log (J(d) + 1) - d + log d) + error/d`.
The four limits are respectively `0`, `1`, `c`, and `0`.
Thus Stirling's formula supplies the `1` and the degree scale supplies `c`.
In unnormalized notation, the conclusion is
`log index = d² - 2d log d + (1 + c)d + o(d)`.

The hypotheses concern a generic degree sequence. Later,
`transition_block_index_asymptotic` in `MixedCriticalIndex.lean` verifies them
for the rounded exponential degrees, and the minimum-index argument uses
those block bounds in its sandwich. `Tendsto.congr'` identifies limit
expressions that agree eventually, so the algebra may be checked only after
the dimension is positive.

## How to read the fifty-third file

Open [ExponentialDegrees.lean](Steklov/ExponentialDegrees.lean). For boundary
dimension `d = n - 1` and fixed `C > 0`, it defines the rounded degree
`κ(d) = floor (C exp d / d)` and proves its growth properties.

| Declarations | Meaning and proof idea |
| --- | --- |
| `transitionDegree`, `transitionScale` | Define the natural floor and its normalized scale `κ(d)d/exp d`. |
| `nat_polynomial_exp_decay` | Every fixed natural power satisfies `d^m/exp d → 0`; transfer the real-variable exponential decay along the natural-to-real cast. |
| `transitionDegree_scale_tendsto` | The normalized floor lies between `C - d/exp d` and `C` for positive dimensions. Squeezing gives its limit `C`. |
| `transitionDegree_eventually_pos` | The scale is eventually positive because its limit is positive; a zero degree would contradict this. |
| `transitionDegree_polynomial_decay` | Divide the decay of `d^(m + 1)/exp d` by the normalized scale to obtain `d^m/κ(d) → 0`. |
| `transitionDegree_sqrt_polynomial_decay` | Apply that estimate with exponent `2m` and take square roots to get `d^m/sqrt κ(d) → 0`. |

The rounding error in the degree is less than one, so normalization reduces
it to at most `d/exp d`. The subsequent decay lemmas make precise how
exponential degree growth absorbs all fixed polynomial factors in the later
remainder estimates. They use eventual positive dimensions and degrees when
canceling denominators; no assumption about positivity at every dimension
is added.

`⌊x⌋₊` denotes the natural floor. `Nat.floor_le` applies to a nonnegative
real argument, and `Nat.lt_floor_add_one` supplies the other floor bound.
`Tendsto.congr'` permits replacing limit expressions by algebraically equal
ones in the eventual range where the denominators are nonzero.

## How to read the fifty-fourth file

Open [TransitionRounding.lean](Steklov/TransitionRounding.lean). It proves
finite rounding estimates before the transition limits are taken.

| Declarations | Meaning and proof idea |
| --- | --- |
| `nearestNat` | Define nearest-natural rounding by `floor (x + 1/2)`, with half-integer ties going to the larger integer. |
| `nearestNat_error` | For `x ≥ 0`, the absolute rounding error is at most `1/2`, by the two floor inequalities. |
| `nearestNat_square_error` | For rounded value `a`, factor `a² - x² = (a - x)(a + x)` and bound its absolute value by `x + 1/4`. |
| `rounded_ratio_error` | For `κ > 0`, `r ≥ 0`, round `sqrt (κr)` and divide the squared error by `κ`, obtaining `|a²/κ - r| ≤ (sqrt (κr) + 1/4)/κ`. |
| `transition_rounding_error` | Substitute the target `r = 1/d + u/d²` for real `d > 0`, `u ≥ 0`, and rewrite the radicand as `κ/d * (1 + u/d)`. |

The target correction `u/d²` is small enough that a first-order rounding
statement alone would not settle its effect. The explicit bound here is
what later proves the rounding error is `o(1/d²)` at exponential degrees.
`Real.sq_sqrt` identifies the unrounded square using the nonnegative
radicand, and positivity of `κ` preserves the inequality on division.

## How to read the fifty-fifth file

Open [TransitionOffsetLimits.lean](Steklov/TransitionOffsetLimits.lean).
Fix `C > 0`, `u ≥ 0`, and write `κ = transitionDegree C d`.
The source's favourable choice `u = 1 - δ` is covered by this range.

| Declarations | Meaning and proof idea |
| --- | --- |
| `transitionOffset`, `transitionOffsetRatio`, `transitionTarget` | Define the rounded offset `a`, normalized squared ratio `R = d a²/κ`, and target `r = 1/d + u/d²`. |
| `nat_inverse_tendsto_zero` | The reciprocal natural dimension tends to zero. |
| `transitionTarget_nonneg`, `transitionTarget_tendsto` | The target is nonnegative for `u ≥ 0`; for every fixed real `u`, it tends to zero. |
| `transitionOffset_radicand`, `transitionOffset_sqrt_factor` | Factor the unrounded radicand as `κr` and its square root as `sqrt κ * sqrt r`. |
| `transitionOffset_over_sqrt_tendsto` | After division by `sqrt κ`, the half-unit rounding error vanishes. The remaining `sqrt r` also tends to zero, so `a/sqrt κ → 0`. |
| `transitionOffset_second_order_error` | Prove `d²(a²/κ - r) → 0` by bounding its absolute value by `(d²/sqrt κ)sqrt r + d²/(4κ)`, using exponential degree decay. |
| `transitionOffsetRatio_second_order` | The exact target identity turns that error limit into `d(R - 1) → u`, preserving the chosen correction through rounding. |
| `transitionOffsetRatio_tendsto` | Multiply the second-order ratio expression by `1/d → 0`, then add one, to obtain `R → 1`. |
| `transitionOffset_eventually_pos` | A positive limiting squared ratio makes the integer offsets eventually positive. |
| `transitionOffset_inverse_decay` | Use `(d/a)² = (d³/κ)/R` in the eventual nonzero range, then take square roots to obtain `d/a → 0`. |

The main estimate is stronger than first-order convergence: it preserves
the `u/d²` correction in `a²/κ`. This precision is needed when the later
multiplicity and crossing signs are determined at order `1/d`.
The inverse-offset decay also controls the scaled `1/a` term in the
crossing-time remainder.

`squeeze_zero'` proves convergence of a nonnegative absolute error from
an eventually valid upper bound. `tendsto_zero_iff_abs_tendsto_zero` allows
that bound to establish the signed error limit. Eventual positivity is
proved before the later divisions are simplified, and square-root identities
recover the nonnegative ratios from their squares.

## How to read the fifty-sixth file

Open [TransitionLogLimits.lean](Steklov/TransitionLogLimits.lean). Fix
`C > 0`, `u ≥ 0`, and write `κ`, `a` for the rounded degree and offset.

| Declarations | Meaning and proof idea |
| --- | --- |
| `transitionLog` | Define the crossing logarithm `H = log (2κ/a)`. |
| `transitionLog_identity` | For positive dimension, degree, and offset, prove `2H - d = log (4S) - log R`, with degree scale `S = κd/exp d` and offset ratio `R = d a²/κ`. Verify the rational identity first, then use logarithm identities. |
| `transitionLog_centered_tendsto` | Since `S → C` and `R → 1`, continuity of logarithm at the positive limits gives `2H - d → log (4C)`. The exact identity applies eventually by degree and offset positivity. |
| `transitionLog_div_dimension` | Multiply the centered expression by `1/d → 0` and rearrange to obtain `H/d → 1/2`. |
| `transitionLog_shift_div_dimension` | Add the vanishing term `2/d` to get `(H + 2)/d → 1/2`, the form used in the crossing error estimate. |

The factor `4` comes from squaring `2κ/a`. The centered limit is thus
zero at `C = 1/4`; the later sign proof combines this logarithmic contribution
with the chosen offset correction. These lemmas identify the logarithmic
term, while the favourable-crossing conclusion comes in subsequent files.
Positivity is checked before splitting logarithms or canceling denominators.

## How to read the fifty-seventh file

Open [TransitionRanges.lean](Steklov/TransitionRanges.lean). It verifies
that the rounded choices eventually satisfy a common sufficient range for
the finite multiplicity and crossing error bounds.

| Declarations | Meaning and proof idea |
| --- | --- |
| `transitionOffset_over_degree_tendsto` | Factor `a/κ` as `(a/sqrt κ)(1/sqrt κ)` to prove it tends to zero. |
| `transitionOffset_dimension_over_degree_tendsto` | Factor `da/κ` as `(d/sqrt κ)(a/sqrt κ)` to prove its decay. |
| `transitionOffset_plus_dimension_over_degree` | Add `a/κ → 0` and `d/κ → 0` to obtain `(a + d)/κ → 0`. |
| `transition_ranges` | Combine ratio decay and eventual positivity to prove `d ≥ 3`, `κ ≥ d`, `a ≥ 2`, `4(a + d) ≤ κ`, and `d(a - 1)/(κ + 1) ≤ log 2` in all sufficiently large dimensions. |
| `crossingGap_real_expression` | Under `a ≤ κ - 2`, `κ ≥ 2`, rewrite the integer-index gap using real shifted degrees `κ - a - 1` and `κ + a`, justifying the casts of natural subtraction. |

The size comparisons follow from eventual bounds `d/κ < 1`, `d/a < 1`,
and `(a + d)/κ < 1/4`. The logarithmic smallness argument is at most
`da/κ`, which tends to zero and is eventually smaller than positive `log 2`.
The common range is stronger than the separate side conditions, so the
later proofs can apply both finite error estimates from one bundled result.

`filter_upwards` combines finitely many eventual facts at the same dimension.
Positive denominators allow `div_lt_one` and `div_lt_iff₀` to turn ratio bounds
into size inequalities. `exact_mod_cast` transfers the real comparisons back
to natural dimensions and indices, and `Nat.cast_sub` checks that subtraction
has the intended real meaning.

## How to read the fifty-eighth file

Open [TransitionRemainders.lean](Steklov/TransitionRemainders.lean). It
proves the little-o errors along the fixed rounded degree and offset choices.

| Declarations | Meaning and proof idea |
| --- | --- |
| `transitionFError`, `transitionTError` | Define the explicit multiplicity and scaled-crossing error bounds at the transition parameters. The crossing bound uses shift `h = d - 1`, hence `h + 1 = d`. |
| `transitionOffset_plus_one_over_sqrt`, `transitionOffset_plus_dimension_over_sqrt` | Adding reciprocal square-root decay to the known offset ratio gives `(a + 1)/sqrt κ → 0` and `(a + d)/sqrt κ → 0`. |
| `transitionFError_scaled_tendsto` | Factor the two terms in `dE_F` through `sqrt κ` and polynomial decay, proving `dE_F → 0`. |
| `transitionTError_scaled_tendsto` | Keep three terms separate: `2d/a → 0`, plus two products controlled by polynomial-to-square-root decay, offset ratios, and `(H + 2)/d → 1/2`. This proves `dE_T → 0`. |
| `transition_F_scaled_error` | Apply the finite multiplicity estimate on `transition_ranges` and squeeze the actual absolute error by `dE_F`, proving `d(F/m_κ + 1 - (d - 1)a²/κ) → 0`. |
| `transition_T_scaled_error` | Specialize the finite crossing estimate with `h = d - 1`, rewrite the gap in integer-index notation, and squeeze by `dE_T` to prove `d(2κaT + 1 - (a²/κ)(2H - 1)) → 0`. |

The recorded bounds are
`E_F = 4d(a + 1)/κ + 80d²(a + 1)³/κ²` and
`E_T = 2/a + 4ad(H + 2)/κ + 20a(H + 2)((a + d)/κ)²`.
With `v = sqrt κ`, the scaled multiplicity terms become
`4(d²/v)((a + 1)/v)` and `80(d³/v)((a + 1)/v)³`, both tending to zero.
The crossing terms have analogous factorizations using the bounded
logarithmic ratio. This explains why even the coarse finite crossing bound
is sufficient at the exponential scale.

The final theorems concern the actual defect and crossing gap. They prove
their error decay from the finite estimates, rather than assuming asymptotic
expansions. `tendsto_zero_iff_abs_tendsto_zero` and `squeeze_zero'` turn the
absolute bounds into signed error limits. The next sign lemmas add these
vanishing errors to the leading expressions.

## How to read the fifty-ninth file

Open [TransitionSigns.lean](Steklov/TransitionSigns.lean). Fix `C > 0`,
`u ≥ 0`, and write `κ`, `a`, `H` for the rounded transition parameters.

| Declarations | Meaning and proof idea |
| --- | --- |
| `transition_F_sign_limit` | Prove `d F/m_κ → u - 1`. The leading term is `d(R - 1) - R`, with `R = d a²/κ`; add the already proved vanishing scaled multiplicity error. |
| `transition_T_sign_limit` | Prove `d(2κaT) → u + log (4C) - 1`. The leading term is `d(R - 1) + R(2H - d - 1)`; combine the ratio and centered-log limits, then add the vanishing scaled crossing error. |
| `transition_eventual_favourable_signs` | If `u < 1` and `u + log (4C) - 1 > 0`, obtain the required integer ranges, `T > 0`, and `F ≤ 0` in all sufficiently large dimensions. |

A strictly negative limit makes the normalized defect eventually negative,
and a strictly positive limit makes the scaled gap eventually positive.
All dimension, degree, offset, and multiplicity factors are positive on
the common range. Removing them therefore preserves the relevant signs.
The argument actually proves `F < 0`, then records the weaker `F ≤ 0`
required by the two-crossing criterion. The integer sign is recovered from
the real inequality using `exact_mod_cast`.

## How to read the sixtieth file

Open [FavourableTransition.lean](Steklov/FavourableTransition.lean). It
proves the above-quarter result for the block at the fixed degree scale
`κ(d) = floor (C exp d / d)`, with `C > 1/4`.

| Declarations | Meaning and proof idea |
| --- | --- |
| `above_quarter_eventual_crossings` | Set `δ = min (1, log (4C))/2` and `u = 1 - δ`. Check `0 ≤ u < 1` and `log (4C) - δ > 0`, then apply the sign theorem with the rounded offset. |
| `mixed_transition_above_quarter` | For every index in the selected block, prove the limit at infinity and the existence of a global maximizing positive finite length whose value exceeds that limit. Apply the two-crossing theorem in time and change variables to length. |
| `mixed_transition_above_quarter_first` | Extract a positive finite length with strict gain for the first block index, checking that cumulative strict growth places it inside the block. |

The choice of `δ` leaves both strict sign margins: the defect limit is
`-δ < 0`, and the gap limit is `log (4C) - δ > 0`.
The finite-maximum theorem returns time `t > 0`. Define
`L = 2(exp t - 1) > 0` and prove `log (1 + L/2) = t`.
Every competing positive length likewise gives a positive time, so the
maximizing comparison transfers to all positive lengths.

These statements concern the explicitly ordered mixed family and the
selected degree block. Uniformity over every larger block is established
later in `UniformFavourableTransition.lean`. No geometric spectral
identification is supplied by this file.

## How to read the sixty-first file

Open [FastDegreeSequences.lean](Steklov/FastDegreeSequences.lean). It begins
the extension from a fixed exponential scale to arbitrary large degrees.

| Declarations | Meaning and proof idea |
| --- | --- |
| `FastDegrees` | A proposition recording eventual positivity of `K(d)` and `d^m/K(d) → 0` for every natural power `m`. Its fields are `pos` and `decay`. |
| `FastDegrees.of_transition_lower` | A sequence eventually above the rounded exponential threshold for fixed `C > 0` is fast, by positivity and comparison of reciprocal degrees. |
| `FastDegrees.sqrt_decay`, `FastDegrees.quarter_decay` | Repeatedly apply continuity of square root at power `2m` to obtain decay relative to `sqrt K` and to `sqrt (sqrt K)`. |
| `FastDegrees.eventually_dimension_le` | The ratio `d/K(d)` is eventually below one, giving the eventual integer bound `d ≤ K(d)`. |
| `FastDegrees.tendsto_atTop` | The degree tends to infinity because it eventually bounds the natural dimension below. |
| `FastDegrees.weighted_log_decay` | Factor `d^m log K/sqrt K` as `(d^m/K^(1/4))(log K/K^(1/4))`. The first factor tends to zero by fourth-root decay; the second follows from the real logarithm-versus-power limit along `K → ∞`. |

The structure requires no monotonicity or upper growth bound. Its abstract
condition applies to any eventually positive sequence dominating every fixed
polynomial, and the exponential lower-bound lemma proves those properties
for the later application. In particular, `log K` need not be of order `d`.
The weighted logarithm lemma controls it even for degrees far above the
transition scale.

`FastDegrees` is a proposition containing growth proofs, and the lemmas
inside its namespace derive further consequences from them. `isLittleO_log_rpow_atTop`
provides `log x/x^(1/4) → 0`; square-root identities rewrite the real power
as the fourth-root expressions used elsewhere in the code.

## How to read the sixty-second file

Open [SequenceOffsetLimits.lean](Steklov/SequenceOffsetLimits.lean). Let
`K` satisfy `FastDegrees`, fix `u ≥ 0`, and write `r = 1/d + u/d²`.
The same finite rounding estimates now apply at degree `K(d)`.

| Declarations | Meaning and proof idea |
| --- | --- |
| `sequenceOffset`, `sequenceOffsetRatio` | Define the nearest-integer offset `a` from `sqrt (K(d)/d * (1 + u/d))` and its normalized squared ratio `R = d a²/K(d)`. |
| `sequenceOffset_radicand`, `sequenceOffset_sqrt_factor` | Factor the unrounded radicand as `K(d)r` and its square root as `sqrt K(d) * sqrt r`. |
| `sequenceOffset_over_sqrt_tendsto` | Divide the half-unit rounding error by `sqrt K`. It vanishes, as does `sqrt r`, giving `a/sqrt K → 0`. |
| `sequenceOffset_second_order_error` | Squeeze `d²(a²/K - r)` by the finite bound `(d²/sqrt K)sqrt r + d²/(4K)`, which tends to zero by fast-sequence decay. |
| `sequenceOffsetRatio_second_order` | Add `u` to that scaled error and rearrange to obtain `d(R - 1) → u`. |
| `sequenceOffsetRatio_tendsto` | Multiply the corrected ratio by `1/d → 0` and add one to get `R → 1`. |
| `sequenceOffset_eventually_pos` | Convergence of `R` to one makes it eventually positive, ruling out zero offsets there. |
| `sequenceOffset_inverse_decay` | The identity `(d/a)² = (d³/K)/R` and the positive ratio limit imply `d/a → 0` after taking square roots. |

These limits require the growth properties in `FastDegrees`, rather than
an explicit exponential formula for `K`. The second-order precision preserves
the target correction `u/d²` in `a²/K`, which the sign argument later needs.
The eventual positivity facts justify divisions in the algebraic identifications.
The finite error bound comes from the same `transition_rounding_error`
used for the fixed-scale construction.

## How to read the sixty-third file

Open [SequenceRanges.lean](Steklov/SequenceRanges.lean). It packages the
finite-estimate ranges along an arbitrary fast sequence and its rounded offset.

| Declarations | Meaning and proof idea |
| --- | --- |
| `sequenceOffset_over_degree_tendsto` | Factor `a/K` as `(a/sqrt K)(1/sqrt K)` to prove decay to zero. |
| `sequenceOffset_dimension_over_degree_tendsto` | Factor `da/K` as `(d/sqrt K)(a/sqrt K)` and multiply the known limits. |
| `sequenceOffset_plus_dimension_over_degree` | Add the limits for `a/K` and `d/K` to obtain `(a + d)/K → 0`. |
| `sequence_ranges` | Combine these limits with inverse-offset decay and positivity to prove, eventually, `d ≥ 3`, `K(d) ≥ d`, `a ≥ 2`, `4(a + d) ≤ K(d)`, and `d(a - 1)/(K(d) + 1) ≤ log 2`. |

The ratios `d/K` and `d/a` become smaller than one, giving integer
size comparisons. The combined ratio becomes smaller than `1/4`, giving
the interval bound. The logarithmic growth-condition argument is at most
`da/K`, so its decay supplies the remaining condition.
As before, `filter_upwards` combines the eventual facts at a single dimension,
and positive denominators allow ratio inequalities to be cleared and cast
back to natural-number inequalities.

## How to read the sixty-fourth file

Open [SequenceLogBounds.lean](Steklov/SequenceLogBounds.lean). It controls
the logarithm at degrees with no upper growth bound.

| Declarations | Meaning and proof idea |
| --- | --- |
| `sequenceLog`, `degreeSequenceScale` | Define `H = log (2K(d)/a)` and the degree scale `S = K(d)d/exp d`. |
| `sequenceLog_identity` | For positive dimension, degree, and offset, prove the exact identity `2H - d = log (4S) - log R`, with `R = d a²/K(d)`. |
| `sequenceLog_bounds` | The eventual offset bounds `a ≥ 1`, `a ≤ 2K` give `0 ≤ H ≤ log 2 + log K(d)`. |
| `sequenceLog_weighted_decay` | Squeeze `d^m(H + 2)/sqrt K` between zero and the upper bound from `log 2 + log K`. Both the weighted-log term and the constant term tend to zero by the fast-sequence lemmas. |
| `sequenceLog_centered_lower` | Under the additional eventual scale lower bound `C ≤ S`, with fixed `C > 0`, use logarithm monotonicity in the exact identity to obtain `log (4C) - log R ≤ 2H - d`. |

An arbitrary fast sequence need not have `H/d → 1/2`, because its scale
can vary or grow without bound. The upper logarithmic estimate is enough
for remainder decay, and the lower centered estimate is enough for the
later gap sign. Keeping these roles separate avoids requiring convergence
or an upper bound for the normalized degree scale.

The scale lower bound is an explicit hypothesis only of the last lemma.
The exact identity and logarithmic error control use the stated positivity
or fast-sequence properties. `Real.log_le_log` is applied only to positive
arguments; the weighted decay theorem then uses `squeeze_zero'` to transfer
the upper-bound decay to the crossing logarithm itself.

## How to read the sixty-fifth file

Open [SequenceRemainders.lean](Steklov/SequenceRemainders.lean). Let `K`
be fast, fix `u ≥ 0`, and use its rounded offset `a` and logarithm `H`.

| Declarations | Meaning and proof idea |
| --- | --- |
| `sequenceFError`, `sequenceTError` | Define the finite multiplicity and scaled-crossing error bounds evaluated at degree `K(d)`. |
| `sequenceOffset_plus_one_over_sqrt`, `sequenceOffset_plus_dimension_over_sqrt` | Add the known ratio limits to obtain `(a + 1)/sqrt K → 0` and `(a + d)/sqrt K → 0`. |
| `sequenceFError_scaled_tendsto` | Factor the two terms in `dE_F` through square-root degree ratios and polynomial decay, proving `dE_F → 0`. |
| `sequenceTError_scaled_tendsto` | Use inverse-offset decay for the first term and weighted logarithmic decay for the other two, obtaining `dE_T → 0`. |
| `sequence_F_scaled_error` | On the eventual range, apply the finite multiplicity estimate and squeeze the actual scaled error by `dE_F`. |
| `sequence_T_scaled_error` | Apply the finite crossing estimate with shift `d - 1`, identify the integer-index gap, and squeeze its scaled error by `dE_T`. |

The actual conclusions are
`d(F/m_K + 1 - (d - 1)a²/K) → 0` and
`d(2KaT + 1 - (a²/K)(2H - 1)) → 0`.
The logarithmic factors are controlled by `d^m(H + 2)/sqrt K → 0`,
so the argument works without an upper degree bound. No convergence
assumption on `H/d` is needed. The final statements concern actual errors,
proved from the finite bounds and their decay.

## How to read the sixty-sixth file

Open [SequenceSigns.lean](Steklov/SequenceSigns.lean). It obtains favourable
signs along fast sequences using only a lower bound on the normalized degree scale.

| Declarations | Meaning and proof idea |
| --- | --- |
| `sequence_F_sign_limit` | The leading multiplicity expression is `d(R - 1) - R`, with `R = d a²/K`. Add the actual error limit to obtain `dF/m_K → u - 1`. |
| `sequence_T_eventually_positive` | If the scale `S = Kd/exp d` is eventually at least `C > 0` and `u + log (4C) - 1 > 0`, compare the scaled gap with a lower expression having that positive limit. Remove its positive normalizing factors to obtain `T > 0` eventually. |
| `sequence_eventual_favourable_signs` | Add `u < 1`, giving an eventually negative defect, and combine the two signs with the integer ranges required by the exact two-crossing criterion. |

The crossing identity is
`d(2KaT) = E + d(R - 1) + R(2H - d - 1)`, where `E → 0`.
The centered-log lower bound gives
`2H - d ≥ log (4C) - log R`. Replacing that term by its lower bound
produces an expression tending to `u + log (4C) - 1`, since `R → 1`
and `d(R - 1) → u`. This proves a positive gap without requiring the
actual centered logarithm or scale to converge.

For the defect, positive dimension and multiplicity transfer the normalized
strict negative sign to the integer-valued defect. As in the fixed-scale
proof, strict negativity is then weakened to the `F ≤ 0` condition needed
by the two-crossing theorem.

## How to read the sixty-seventh file

Open [UniformFavourableTransition.lean](Steklov/UniformFavourableTransition.lean).
It proves the upper side of the transition uniformly over every degree
above the rounded threshold, for each fixed `C > 1/4`.

| Declarations | Meaning and proof idea |
| --- | --- |
| `FavourableCrossings` | Package degree `κ ≥ 3` and an admissible offset with `T > 0`, `F ≤ 0`, exactly as needed by the two-crossing criterion. |
| `fast_above_quarter_crossings` | A fast sequence with scale eventually at least `C > 1/4` has favourable crossings. Choose `u = 1 - min (1, log (4C))/2` and use the sequence sign theorem. |
| `degreeSequenceScale_lower_of_transition` | If `K(d)` eventually bounds the rounded degree at scale `C > 0`, its scale is eventually at least any fixed `C₀ < C`, by convergence of the threshold scale. |
| `above_quarter_uniform_crossings` | Choose a bad degree above the threshold whenever one exists, with the threshold as fallback. That sequence is fast and eventually favourable at an intermediate scale `C₀`, contradicting any bad selection in large dimensions. |
| `mixed_transition_above_quarter_uniform` | Apply the uniform crossing pairs to every index in every eligible block, obtain a global maximum in positive time, and transfer it to a finite positive length with strict gain above the block limit. |
| `mixed_transition_above_quarter_all_indices` | Locate each index at or beyond the threshold block's first index in its degree block, prove that block is eligible, and apply the uniform result. |

The choice `C₀ = (C + 1/4)/2` satisfies `1/4 < C₀ < C`.
This slack handles the floor: its normalized degree scale tends to `C`
but may lie below `C` at individual dimensions. It is nevertheless
eventually above `C₀`, which suffices for the sequence theorem.
`Classical.choose` selects a bad degree where one exists; the fallback
ensures the selected sequence always meets the threshold lower bound.
Once the sequence is eventually favourable, no such bad degree can remain.

The same rounding issue was still present in the LaTeX transition proof.
That paragraph now applies the favourable result with `C₀` and uses
`floor (CX_n) ≥ CX_n - 1 ≥ C₀X_n` eventually, where `X_n = exp(d)/d`.
This includes the floored threshold block and preserves the stated theorem.
The Lean proof already contained this strict-scale repair.

The conclusions here concern the explicit ordered mixed family. Each
maximizing time converts to length `L = 2(exp t - 1)`; every competing
positive length gives a positive logarithmic time. The final index theorem
uses the already proved block partition to cover all indices beyond the
threshold, without assuming the favourable indices form a special pattern.

## How to read the sixty-eighth file

Open [ContinuousDegrees.lean](Steklov/ContinuousDegrees.lean).
The target value is `κ + α`, with `α, κ, t > 0`; the unknown is a real degree.
These are roots of the explicit branch expressions, rather than the auxiliary
hyperbolic reference roots `rootA` and `rootB`.

| Declaration | Meaning and proof idea |
| --- | --- |
| `exists_neumann_continuous_degree` | There is exactly one root above `κ`. Localization produces an upper endpoint; continuity gives existence and degree increase gives uniqueness. |
| `exists_dirichlet_continuous_degree_iff` | A root in `(0, κ)` exists exactly when the degree-zero value is below the target. The endpoints bracket the root strictly. |
| `exists_dirichlet_continuous_degree` | The sufficient condition `κt > 1` gives the unique Dirichlet root, using `D(0,t) < 1/t + α`. |
| `dirichlet_continuous_degree_exact` | Every positive Dirichlet root equals `(κ + α/2) rootB ((κ + α/2)t) - α/2`. Normalize its coth equation and use reference-root uniqueness. |
| `neumann_continuous_degree_time_order` | Increasing time strictly decreases the Neumann root. Compare branch values and use degree increase. |
| `dirichlet_continuous_degree_time_order` | Increasing time strictly increases the Dirichlet root whenever the two positive roots exist. |

The exact formula does not assume its reference parameter exceeds one:
the positive root equation implies this condition. The time-order results
compare any roots satisfying the stated equations, without introducing new
root-selection definitions.

## How to read the sixty-ninth file

Open [ContinuousDegreeComparison.lean](Steklov/ContinuousDegreeComparison.lean).
It gives a coarse lower bound useful when the Neumann branch alone suffices
for the early-time count obstruction.

| Declaration | Meaning and proof idea |
| --- | --- |
| `neumann_le_shifted_tanh` | Bound the Neumann value by `(x + α) tanh ((x + α)t)` for `x ≥ 0`. First compare positive rational denominators, then increase the exponential argument. |
| `neumann_continuous_degree_lower` | The actual root is above `κ rootA (κt) - α`. At a positive test degree of this value, the preceding bound equals `κ`, below the target `κ + α`. |

If the test degree is nonpositive, the lower bound follows immediately from
the actual root being above `κ > 0`. This case split avoids evaluating the
degree comparison outside its nonnegative domain.

## How to read the seventieth file

Open [CenteredDegreeComparison.lean](Steklov/CenteredDegreeComparison.lean).
Its single theorem, `neumann_continuous_degree_centered_lower`, sharpens the
preceding comparison by using the same center as the exact Dirichlet formula:
`x_N > (κ + α/2) rootA ((κ + α/2)t) - α/2`.

Set `c = α/2`, `K = κ + c`, `z = x_N + c`, and `R = z coth (zt)`.
The exact root equation gives `z² + cK = (K + c)R`, hence
`(K + c)(z² - KR) = c(z² - K²) > 0` because `z > K > 0`.
Clearing positive hyperbolic denominators yields `Kt < tanhProfile (zt)`.
Strict profile monotonicity compares this argument with `(Kt) rootA (Kt)`;
canceling positive time gives the stated bound.

Keeping the same center in both branch comparisons preserves the cancellation
needed for the combined obstruction estimate near the transition. The bound
is strict and finite, with no asymptotic error term.

## How to read the seventy-first file

Open [ComparisonRootBounds.lean](Steklov/ComparisonRootBounds.lean).
Write `a = rootA s`, `b = rootB s`, and `q = exp(-2s)`.
The roots are already constructed and unique; this file quantifies their
distance from one directly from their equations.

| Declaration | Meaning and proof idea |
| --- | --- |
| `rootA_fixed_point` | The exact equation is `a - 1 = (a + 1) exp(-2sa)` for `s > 0`. Clear the tanh-profile denominator and cancel `s`. |
| `rootB_fixed_point` | The exact equation is `1 - b = (b + 1) exp(-2sb)` for `s > 1`. Positivity justifies clearing the coth denominator. |
| `rootB_first_bound` | For every `s > 1`, `|b - 1| ≤ 2 exp(2) q`. The coth estimate gives `sb > s - 1`, controlling the exponential. |
| `rootA_first_bound` | If `q ≤ 1/2`, then `|a - 1| ≤ 4q`. The fixed-point equation first bounds `a` by three. |
| `rootA_first_lower` | If also `8sq ≤ 1/2`, then `q ≤ a - 1`. The preceding upper bound controls `exp(-2s(a - 1))` from below by `1/2`. |

The source obtains an initial gap bound through contraction. The Lean
argument instead uses the roots already available and their exact identities.
The bounds here provide the initial estimate for the subsequent Taylor proof,
with constants independent of dimension.

## How to read the seventy-second file

Open [RootTaylor.lean](Steklov/RootTaylor.lean).
Its single lemma, `signed_root_second_order`, treats any real solution of
`δ = ε(2 + δ)q exp(-2sδ)`, assuming `s, q ≥ 0`, `B ≥ 1`, `|ε| = 1`,
`|δ| ≤ Bq ≤ 1`, and `2sBq ≤ 1`. The two root gaps later supply
`δ = a - 1`, `ε = 1` and `δ = b - 1`, `ε = -1`.

The proof proceeds through four explicit steps:

1. Bound the exponent in absolute value by one and apply mathlib's estimate
   `|exp z - 1 - z| ≤ z²`.
2. Isolate the linear term, obtaining
   `|δ - 2εq| ≤ 13B(1 + s)q²`.
3. Introduce `E = exp(-2sδ) - 1 + 2sδ`, with
   `|E| ≤ 4s²B²q²`, and express the quadratic error exactly as
   `ε(1 - 4s)q(δ - 2εq) + ε(2 + δ)qE - 2εsqδ²`.
4. Bound these three terms and collect them into
   `(52B + 14B²)(1 + s)²q³`.

The quadratic coefficient is `2 - 8s` for both signs because `ε² = 1`.
This general estimate does not assume that `q` is an exponential; only its
application to the comparison roots makes that choice.

## How to read the seventy-third file

Open [UniformRootExpansion.lean](Steklov/UniformRootExpansion.lean).
The common gap constant is `B = 2 exp(2) + 4`, and the remainder constant
is `M = 52B + 14B²`. Both are absolute numerical constants.

| Declaration | Meaning and proof idea |
| --- | --- |
| `rootErrorConstant` | Define the common constant `B`, which dominates both first gap bounds. |
| `rootErrorConstant_ge_four` | Positivity of the exponential implies `B ≥ 4`. |
| `comparison_root_smallness` | The condition `Bq ≤ 1` implies `q ≤ 1/2`, allowing the Neumann first bound. |
| `rootA_uniform_expansion` | Apply the signed estimate with `δ = a - 1` and `ε = 1`. The error after `1 + 2q + (2 - 8s)q²` is at most `M(1 + s)²q³`. |
| `rootB_uniform_expansion` | Apply it with `δ = b - 1` and `ε = -1`. The error after `1 - 2q + (2 - 8s)q²` has the same bound. |
| `comparison_roots_sum_expansion` | Add the errors and use the triangle inequality: `a + b - 2` differs from `(4 - 16s)q²` by at most `2M(1 + s)²q³`. |

The three expansion theorems assume `s > 1`, `Bq ≤ 1`, and `2sBq ≤ 1`,
with `q = exp(-2s)`. They give finite bounds under explicit conditions.
`RootExpansionRange.lean` separately proves that these conditions eventually
hold throughout `s ≥ (log d)/2 - A`, yielding the source's uniform statement.
Canceling the opposite linear terms before estimating the sum retains the
quadratic contribution needed later in the obstruction proof.

## How to read the seventy-fourth file

Open [RootExpansionRange.lean](Steklov/RootExpansionRange.lean).
Fix any real `A`, write `r_d = (log d)/2 - A`, and let
`B = rootErrorConstant`. This file turns the preceding finite root
expansions into uniform statements on an unbounded interval.

| Declaration | Meaning and proof idea |
| --- | --- |
| `mul_exp_neg_two_le` | The weight `s exp(-2s)` decreases above `1/2`. Apply `1 + x ≤ exp x` and the nonnegative correction `(2r - 1)(s - r)`. |
| `root_expansion_eventual_range` | Eventually, every `s ≥ r_d` satisfies `s > 1`, `B exp(-2s) ≤ 1`, and `2sB exp(-2s) ≤ 1`. Prove endpoint decay, then compare weights. |
| `comparison_roots_eventual_expansion` | Apply those conditions to both finite root expansions with the same absolute error constant. |

At the endpoint, `exp(-2r_d) = exp(2A)/d`. Both this quantity and its
product with `r_d` tend to zero because `1/d → 0` and `(log d)/d → 0`.
The endpoint tends to infinity as well. One dimension threshold therefore
works for every parameter above it. This is the comparison-root portion
of the source's Lemma `roots`, with `d = n - 1`.

## How to read the seventy-fifth file

Open [EarlyObstruction.lean](Steklov/EarlyObstruction.lean).
The level is `κ + d - 1`, and the first block index is
`2 cumulative d (κ - 1)`. The aim is to place that mixed value strictly
below the level throughout the early-time range, using Neumann values alone.

| Declaration | Meaning and proof idea |
| --- | --- |
| `mixedEigenvalue_lt_of_neumann_polynomial` | A positive test degree below the level with `P(y) > 2P(κ)` supplies enough strictly smaller Neumann labels. Round to `ceil y - 1` and use integer strictness. |
| `early_time_obstruction` | If `κ ≥ d²` and `rootA s₀ > 1 + 4/d`, use `z = κ(1 + 4/d) - (d - 1)` at time `s₀/κ`. Its polynomial value exceeds `2P(κ)`, and its Neumann value stays below the level for every earlier positive time. |
| `rootA_early_parameter_gt` | At `s₀ = (log d)/2 - 1`, the needed root inequality eventually follows from `rootA s₀ - 1 ≥ exp(2)/d > 4/d`. |
| `mixed_transition_early_obstruction` | For every fixed `C > 0`, the transition degree `floor (C exp(d)/d)` eventually exceeds `d²`, so the finite criterion covers all `0 < κt ≤ (log d)/2 - 1`. |

The count includes the zero mode. The strict polynomial inequality,
converted to an integer inequality, provides the extra unit required by
the ordered-value theorem. The proof never needs a Dirichlet root to
exist, and this early-time result holds for every `C > 0`; the restriction
`C < 1/4` belongs to the later combination of time regimes.

## How to read the seventy-sixth file

Open [IntermediateRootRange.lean](Steklov/IntermediateRootRange.lean).
Write `B = rootErrorConstant`, `M = 52B + 14B²`, and `q = exp(-2s)`.
This file collects stronger smallness conditions for subsequent estimates
of the mean and squared root shifts.

| Declaration | Meaning and proof idea |
| --- | --- |
| `rootRemainderConstant` | Name the absolute cubic-error coefficient `M` already present in the root expansions. |
| `rootRemainderConstant_pos` | Positivity follows from `B ≥ 4`. |
| `root_weight_eventually_small` | For any fixed real `A` and tolerance `ε > 0`, eventually `(1 + s)q ≤ ε` for every `s ≥ (log d)/2 - A`. Prove endpoint decay and extend by the affine exponential comparison. |
| `intermediate_root_eventual_range` | Above `(log d)/2 - 1`, eventually obtain `s > 1`, `Bq ≤ 1/4`, `2sBq ≤ 1`, `8sq ≤ 1/2`, and `2M(1 + s)²q ≤ s`, all simultaneously. |

Use tolerances `1/(8B)`, `1/16`, and `1/(4M)` in the weight lemma.
The first gives the stronger bound `Bq ≤ 1/8`; the second controls `sq`;
the third gives `2M(1 + s)²q ≤ (1 + s)/2 ≤ s` because `s > 1`.
These estimates are uniform over the entire interval above the endpoint,
without assumptions on a block degree or an upper bound on time.

## How to read the seventy-seventh file

Open [ComparisonRootMoments.lean](Steklov/ComparisonRootMoments.lean).
Write `q = exp(-2s)`, `A = rootA s - 1`, `D = rootB s - 1`, and
`M = rootRemainderConstant`. These results preserve the first two terms
needed for the later polynomial Taylor comparison near the transition.

| Declaration | Meaning and proof idea |
| --- | --- |
| `comparison_roots_first_order_errors` | Bound both `|A - 2q|` and `|D + 2q|` by `10(1 + s)q²`. Absorb the common quadratic term and cubic remainder under the stated smallness conditions. |
| `comparison_roots_shift_moments` | If `1 + s ≤ d`, obtain `A + D ≥ (4 - 16s - 2Md²q)q²` and `A² + D² ≥ (8 - 80dq)q²`. Keep the sum expansion for the first bound and use nonnegative squares of the first-order errors for the second. |

The Neumann error is bounded from below and the Dirichlet error from above
when expanding the squared shifts, because their linear approximations
have opposite signs. The quantities here are sums, without division by
two or subtraction of a statistical mean. The signed sum retains the
coefficient `4 - 16s` that absolute gap estimates would discard.

## How to read the seventy-eighth file

Open [IntermediatePairGain.lean](Steklov/IntermediatePairGain.lean).
Its theorem, `multiplicityPolynomial_pair_gain`, is a finite criterion
for `P(κ + u) + P(κ + v) > 2P(κ)`.
Assume `d ≥ 4`, `κ ≥ 16d`, `κ > 0`, `q, s > 0`, `κq ≤ u ≤ κ`,
`κ + v > 0`, `u + v ≥ -34κsq²`, and `4096s ≤ d`.

The proof separates three contributions:

1. On `[κ, κ + u]`, the curvature bound gives a quadratic gain of
   at least `P(κ)d²q²/32`.
2. The tangent bound at the other positive evaluation point controls
   `P(κ + v)`, for either sign of `v`. Together, the linear terms
   lose at most `34sP(κ)dq²`.
3. Their difference is `P(κ)dq²(d - 1088s)/32`, which is strictly
   positive under `4096s ≤ d` and `s > 0`.

Only the positive shift needs a quantitative lower curvature bound.
The other shift uses convexity alone, avoiding a curvature estimate on
an interval extending below the base degree.

## How to read the seventy-ninth file

Open [IntermediateCoarse.lean](Steklov/IntermediateCoarse.lean).
The actual centered parameter is `S = Kt`, with `K = κ + (d - 1)/2`.
This file applies the preceding finite gain to the centered reference
degrees and then to the actual mixed value.

| Declaration | Meaning and proof idea |
| --- | --- |
| `comparison_polynomial_coarse_gain` | For `κ ≤ K ≤ 2κ`, use the root bounds to verify the pair-gain hypotheses for `u = K(rootA s - 1)` and `v = K(rootB s - 1)`. The root sum is at least `-17sq²`, so the scaled sum is at least `-34κsq²`. |
| `coarse_intermediate_obstruction` | The actual Neumann root lies above the first reference degree, and the actual Dirichlet root equals the second. Polynomial monotonicity transfers the strict gain; the root counting criterion puts the first mixed block value below its limit. |
| `mixed_transition_middle_initial_obstruction` | For every fixed `C > 0`, eventually the obstruction holds at degree `κ = floor(C exp(d)/d)` whenever `t > 0` and `(log d)/2 - 1 ≤ κt ≤ d/8192`. |

The five root conditions are unpacked into named facts in the finite
comparison. Their size bounds keep both reference degrees positive,
and their sum expansion controls the possible loss before curvature
is applied. For transition degrees, exponential growth gives `κ ≥ 16d`.
The centered parameter is above the lower endpoint and at most `2κt`,
so the upper condition implies `4096S ≤ d`.

This finite curvature argument extends the early obstruction to a fixed
positive fraction of the dimension. It replaces the source's logarithmic
comparison on the initial intermediate interval; the later files supply
the finer estimates needed toward the sharp transition.

## How to read the eightieth file

Open [TransitionPairCriterion.lean](Steklov/TransitionPairCriterion.lean).
Its theorem, `multiplicityPolynomial_transition_pair_gain`, is a finite
positivity criterion for the sum of two polynomial values. It uses a
positive base degree `κ`, a center scale `κ ≤ K ≤ 2κ`, and shifts
bounded in absolute value by `H = 2Bκq`.

Keep the two Taylor terms together. Assume
`u + v ≥ (4 - 16s - E₁)Kq²` and
`u² + v² ≥ (8 - E₂)K²q²`, with `E₁, E₂ ≥ 0`.
The radius conditions `H ≤ κ/2` and `dH/κ ≤ log 2` allow the
two-point Taylor lower bound. The proof then compares four losses:

| Contribution | Bound after normalization by `P(κ)dq²` |
| --- | --- |
| Error in the sum of shifts | `2E₁` |
| Error in the squared shifts | `2dE₂` |
| Curvature approximation error | `16B²d²/κ` |
| Cubic Taylor remainder | `256B³d²q` |

Write `r = K/κ`, so `1 ≤ r ≤ 2`. The error-free coefficient is
`r(4 - 16s + 4(d - 1)r)`, at least `16η` when `s ≤ d/4 - η`.
The theorem assumes the four losses sum to strictly less than `16η`.
Since those losses are nonnegative, it derives `η > 0` without an
extra hypothesis. Multiplying back by the positive normalization gives
`P(κ + u) + P(κ + v) > 2P(κ)`.

The linear coefficient is nonpositive because `s ≥ 1` and `E₁ ≥ 0`.
This explains why the proof uses the upper derivative bound there,
while keeping a lower bound for the leading quadratic contribution.

## How to read the eighty-first file

Open [NearTransitionRange.lean](Steklov/NearTransitionRange.lean).
Let `κ = floor(C exp(d)/d)`, `B = rootErrorConstant`, and
`M = rootRemainderConstant`, with fixed `C > 0`.

| Declaration | Meaning and proof idea |
| --- | --- |
| `transitionPairErrorConstant` | Define `A = 4M + 160 + 256B³`, collecting the three coefficients multiplying `d²q` in the later application. |
| `nat_polynomial_scaled_exp_decay` | For every natural `m` and fixed `b > 0`, `d^m exp(-bd) → 0`. Specialize mathlib's real-power decay theorem to natural dimensions. |
| `near_transition_eventual_range` | For fixed `η > 0`, eventually every `s ≥ d/8192` lies above `(log d)/2 - 1`, satisfies `d(2Bκq)/κ ≤ log 2`, and has `Ad²q + 16B²d²/κ < 16η`. |

Here `q = exp(-2s) ≤ exp(-d/4096)` throughout the interval.
The first and second powers of `d` times this envelope tend to zero,
and exponential degree growth gives `d²/κ → 0`. The logarithmic
ratio tends to zero as well, placing the whole interval above the
endpoint required by the root estimates. One dimension threshold
therefore works for all admissible times, without an upper cutoff.

## How to read the eighty-second file

Open [NearTransitionObstruction.lean](Steklov/NearTransitionObstruction.lean).
Use the common center `K = κ + (d - 1)/2` and centered time `S = Kt`.

| Declaration | Meaning and proof idea |
| --- | --- |
| `comparison_polynomial_transition_gain` | Scale the root-shift moment bounds by `K` and `K²`. Apply the finite pair criterion with `E₁ = 2Md²q`, `E₂ = 80dq`; its total error is exactly the combined bound from the preceding file. |
| `centered_polynomial_count_obstruction` | Transfer a strict polynomial gain from the reference degrees to the actual roots, using the Neumann centered inequality and the exact Dirichlet formula. Strict root-degree counting then puts the first mixed block value below its limit. |
| `mixed_transition_centered_obstruction` | For every fixed `C, η > 0`, eventually this obstruction holds at all positive times with `κt > 1` and `d/8192 ≤ Kt ≤ d/4 - η`. |

The root conditions and degree-growth estimates supply the finite
criterion's hypotheses. In particular, `κ ≤ K ≤ 2κ` bounds the
center ratio, and the uniform range theorem provides both Taylor
smallness and the strict error budget. The final result concerns the
first index of the degree-`κ` block in the explicit mixed family.
The later combination with the early, coarse, and late arguments
covers every positive time in the below-quarter regime.

## How to read the eighty-third file

Open [LateObstructionEstimate.lean](Steklov/LateObstructionEstimate.lean).
Put `α = d - 1`, `K = κ + α/2`, `S = Kt`, and
`M = 52B + 14B²`, where `B = rootErrorConstant`.
The common center gives the strict comparison
`2κ - x_N - x_D < K(2 - rootA S - rootB S)`.

| Declaration | Meaning and proof idea |
| --- | --- |
| `lateRootDeficitBound` | Define `D(r) = 16r exp(-4r) + 2M(1 + r)² exp(-6r)`, an upper envelope for the reference-root deficit on the expansion's domain. |
| `affine_mul_exp_neg_le` | Compare `(s + b) exp(-as)` with its endpoint value under the stated nonnegative endpoint and slope conditions. Use the exponential linear lower bound. |
| `lateRootDeficitBound_decreasing` | The envelope decreases for `s ≥ r ≥ 1`. Compare its leading weight directly and square the nonnegative weight `(1 + s) exp(-3s)` for the remainder. |
| `late_time_obstruction_of_bound` | If `S ≥ r ≥ 1` and `K D(r) ≤ 1`, with the stated root conditions, then `x_N + x_D > 2κ - 1`. Apply the continuous-degree counting criterion to put the first block value strictly below its limit. |

The root-sum expansion first bounds the deficit by
`(16S - 4)exp(-4S) + 2M(1 + S)²exp(-6S)`.
Discarding the negative correction gives the simpler decreasing envelope.
The final degree-sum comparison remains strict even if `K D(r) = 1`,
because the centered Neumann root inequality is strict.
This avoids separate approximation errors for the actual degrees.

## How to read the eighty-fourth file

Open [LateObstructionLimits.lean](Steklov/LateObstructionLimits.lean).
Let `κ_d = floor(C exp(d)/d)`, `K_d = κ_d + (d - 1)/2`, and
`r_d = d/4 - η`. Here `C > 0`, while `η` can be any fixed real number.

| Declaration | Meaning and proof idea |
| --- | --- |
| `centeredTransitionDegree` | Define `K_d`, the degree with the common dimension shift. |
| `lateTransitionStart` | Define the endpoint `r_d`. |
| `centeredTransitionDegree_scale` | The normalized centered degree satisfies `K_d d/exp(d) → C`; the added shift contributes only `(d² - d)/(2 exp(d)) → 0`. |
| `nat_polynomial_half_exp_decay` | Every fixed power `d^m exp(-d/2)` tends to zero, by mathlib's real-power decay theorem. |
| `centeredTransitionDegree_exp_decay` | Multiply the centered scale by `1/d` to obtain `K_d/exp(d) → 0`, canceling only on the eventual range `d ≥ 1`. |
| `lateRootDeficitBound_tendsto` | The entire bound `K_d D(r_d)` tends to `4C exp(4η)`. Factor the leading term and show the cubic remainder vanishes. |

For positive dimensions the leading term is exactly
`(K_d d/exp(d))(4 - 16η/d)exp(4η)`.
The remainder is a constant times `K_d/exp(d)` times
`(1 + r_d)²exp(-d/2)`. Expanding that quadratic into its three
polynomial terms proves its decay. The explicit limit, together with
the preceding decreasing envelope, supplies uniform control at every
later time.

## How to read the eighty-fifth file

Open [LateObstruction.lean](Steklov/LateObstruction.lean).
It converts the deficit limit into the late-time portion of the
below-quarter obstruction, with no assumed root or counting certificate.

| Declaration | Meaning and proof idea |
| --- | --- |
| `lateTransitionStart_eventual_range` | For any fixed real `η`, eventually `r_d > 1` and `r_d ≥ (log d)/2 - 1`. Use logarithmic decay relative to the dimension. |
| `mixed_transition_late_obstruction_with_margin` | If `C > 0` and `4C exp(4η) < 1`, eventually every positive time with `κ_d t ≥ r_d` is obstructed. The deficit limit is below one, and the root estimates apply at the larger centered time. |
| `mixed_transition_late_obstruction` | If `0 < C < 1/4`, choose `η = -log(4C)/8 > 0` and apply the preceding theorem. |

This choice gives `log(4C) + 4η = log(4C)/2 < 0`, hence
`4C exp(4η) < 1`. This is where the quarter threshold enters the
late-time estimate. The conclusion is uniform over every positive
time satisfying `κ_d t ≥ d/4 - η`, once the dimension is sufficiently
large. The final batch combines this range with the early and
intermediate arguments.

## How to read the eighty-sixth file

Open [ObstructedTransition.lean](Steklov/ObstructedTransition.lean).
Fix `0 < C < 1/4`, put `κ_d = floor(C exp(d)/d)`, and let
`K_d = κ_d + (d - 1)/2`. This file closes the below-quarter
argument by covering every positive time with one eventual threshold
on the dimension.

| Declaration | Meaning and proof idea |
| --- | --- |
| `centered_time_eventual_shift` | When `κ_d t ≤ d/4`, eventually `K_d t ≤ κ_d t + η/2`. The added shift is bounded by `d²/(8κ_d)`, which tends to zero. |
| `mixed_transition_below_quarter_time` | Every positive time is obstructed eventually. Split into early, coarse, late, and remaining near-transition cases, using the latter with margin `η/2`. |
| `mixed_transition_below_quarter` | Substitute the positive time `log(1 + L/2)` to obtain strict obstruction at every positive finite length. |

The near-transition criterion uses centered time, while the early,
coarse, and late cases are stated in original time. Reserving half
the late margin ensures these criteria leave no uncovered interval.
The conclusion places the first block value strictly below its
limiting level; the actual limit and nonattainment are used below.

## How to read the eighty-seventh file

Open [MixedCriticalIndex.lean](Steklov/MixedCriticalIndex.lean).
This file defines the actual least positive index after which every
index has a finite critical length, for the explicit mixed family.
It does not replace that minimum by a chosen block threshold.

| Declaration | Meaning and proof idea |
| --- | --- |
| `MixedFiniteCriticalLength` | Some positive finite length maximizes the value over all positive lengths. Neither uniqueness nor strict gain over the infinite-length limit is required. |
| `mixed_eventual_finite_exists` | The existing explicit large-index theorem gives a positive threshold with finite attainment throughout its tail. |
| `mixedCriticalIndex` | For `d ≥ 2`, choose the least such positive threshold with `Nat.find`; return one for smaller dimensions to make the definition total. |
| `mixedCriticalIndex_spec` | The minimum is positive, and every index at or above it has finite attainment. |
| `mixedCriticalIndex_le` | Any other positive threshold with finite attainment throughout its tail is at least the minimum. |
| `mixedCriticalIndex_upper` | For fixed `C > 1/4`, eventually the first transition-block index bounds the minimum from above, because all subsequent indices have finite attainment. |
| `transition_block_index_asymptotic` | For each fixed `C > 0`, the first transition-block index has centered normalized logarithmic limit `1 + log C`. Verify the rounded degree scale and apply the block-index conversion. |
| `mixedCriticalIndex_log_upper` | Transfer that block limit through the upper index comparison by monotonicity of the logarithm and division by the positive dimension. |
| `mixedCriticalIndex_sharp_log_upper` | Choose `C = exp(ε/2)/4` to obtain the eventual upper coefficient `1 - log 4 + ε`. |

At integer degree `κ`, the first block index is
`I_C(d) = 2 cumulative d (κ - 1)`. The proof converts natural
subtraction to real subtraction only once `κ ≥ 1`, using an explicit
local successor identity. The resulting logarithmic estimate is for
the true minimum, even if finite attainment has no simple pattern
at earlier indices.

## How to read the eighty-eighth file

Open [SharpCriticalIndex.lean](Steklov/SharpCriticalIndex.lean).
The final comparison uses the actual minimum `K_min = mixedCriticalIndex d`
and the first transition-block indices `I_C(d)`.

| Declaration | Meaning and proof idea |
| --- | --- |
| `not_mixedFiniteCriticalLength_of_strict_limit` | Strict inequality below a limiting level at every positive finite length rules out a finite global maximum. Pass a hypothetical maximum's upper bound to the limit. |
| `mixed_transition_below_quarter_no_finite` | For fixed `0 < C < 1/4`, the first transition-block value tends to its block level and has no finite critical length. |
| `mixed_transition_below_quarter_at_infinity` | Its global bound equals that limiting level, with every positive finite value strictly below it. Prove both supremum inequalities using boundedness and the limit. |
| `mixedCriticalIndex_lower` | Eventually `I_C(d) < K_min` for every fixed `0 < C < 1/4`. Otherwise the minimum's tail specification would contradict nonattainment at this one index. |
| `mixedCriticalIndex_log_lower` | Take logarithms of this lower comparison and use the block-index limit to obtain the lower coefficient `1 + log C - ε`. |
| `mixedCriticalIndex_sharp_log_lower` | Choose `C = exp(-ε/2)/4` to obtain the eventual lower coefficient `1 - log 4 - ε`. |
| `mixedCriticalIndex_log_asymptotic` | Combine the sharp lower and upper bounds for each positive tolerance, proving convergence of the centered normalized logarithm to `1 - log 4`. |
| `mixedCriticalIndex_log_quadratic` | Divide by another factor of `d` and use `(log d)/d → 0` to obtain `log K_min/d² → 1`. |

No assertion that every earlier index is obstructed is needed: one
obstructed index below each fixed quarter scale already forces the
minimum above it. Together with the upper comparison for every
`C > 1/4`, this proves the exact normalized limit

```text
(log(mixedCriticalIndex d) - d² + 2d log d)/d → 1 - log 4.
```

Equivalently, with `d = n - 1`, the explicit mixed family's minimum
satisfies `log K_min = d² - 2d log d + (1 - log 4)d + o(d)`.
The final asymptotic theorem has no assumed transition, counting,
or asymptotic estimate. Transferring it to the original geometric
Steklov problem still requires the spectral identification recorded
in [FORMALIZATION.md](FORMALIZATION.md).

## Conventions for the readability pass

- State the role of each parameter and the intended mathematical domain.
- Explain what each definition and lemma means, including its role in the argument.
- Give the proof idea before the technical steps where that helps the reader.
- Use meaningful names such as `hDenominator` and `hCorrection` for intermediate facts.
- Keep hypotheses and public theorem names compatible with the existing project.
- Use automation for the algebra after the mathematical reductions are explicit.
- Compile the edited file and check the dependent project before completing a stage.

The explicit-expression results and the geometric Steklov problem are distinct:
see [FORMALIZATION.md](FORMALIZATION.md) for the precise verified scope. In
particular, this readability pass does not supply the geometric identification.

## Module checklist

The groups below describe mathematical topics, rather than a strict import order.
Within each stage, imports determine which background files need to be read first.

### 1. Explicit branches and comparison functions

- [x] [Annulus.lean](Steklov/Annulus.lean)
- [x] [Hyperbolic.lean](Steklov/Hyperbolic.lean)
- [x] [DegreeMonotonicity.lean](Steklov/DegreeMonotonicity.lean)
- [x] [Roots.lean](Steklov/Roots.lean)
- [x] [RootFunctions.lean](Steklov/RootFunctions.lean)
- [x] [PowerGap.lean](Steklov/PowerGap.lean)
- [x] [Threshold.lean](Steklov/Threshold.lean)
- [x] [Localization.lean](Steklov/Localization.lean)

### 2. Multiplicities and block indices

- [x] [Multiplicity.lean](Steklov/Multiplicity.lean)
- [x] [MultiplicityBounds.lean](Steklov/MultiplicityBounds.lean)
- [x] [Blocks.lean](Steklov/Blocks.lean)
- [x] [MultiplicityConvexity.lean](Steklov/MultiplicityConvexity.lean)

### 3. Counting values below a level

- [x] [Counting.lean](Steklov/Counting.lean)
- [x] [SpectralCount.lean](Steklov/SpectralCount.lean)
- [x] [FullCount.lean](Steklov/FullCount.lean)
- [x] [CountTheorem.lean](Steklov/CountTheorem.lean)
- [x] [StrictCounting.lean](Steklov/StrictCounting.lean)
- [x] [ContinuousObstruction.lean](Steklov/ContinuousObstruction.lean)

### 4. Ordered values, limits, and finite maxima

- [x] [OrderStatistic.lean](Steklov/OrderStatistic.lean)
- [x] [MixedSamples.lean](Steklov/MixedSamples.lean)
- [x] [MixedSpectrum.lean](Steklov/MixedSpectrum.lean)
- [x] [SpectrumContinuity.lean](Steklov/SpectrumContinuity.lean)
- [x] [SpectrumInfinity.lean](Steklov/SpectrumInfinity.lean)
- [x] [SpectrumZero.lean](Steklov/SpectrumZero.lean)
- [x] [Attainment.lean](Steklov/Attainment.lean)
- [x] [MixedMain.lean](Steklov/MixedMain.lean)

### 5. Geometric and energy ingredients

- [x] [Warping.lean](Steklov/Warping.lean)
- [x] [WarpedEnergy.lean](Steklov/WarpedEnergy.lean)

### 6. Exact crossings and their estimates

- [x] [Crossings.lean](Steklov/Crossings.lean)
- [x] [TwoCrossings.lean](Steklov/TwoCrossings.lean)
- [x] [CrossingEstimates.lean](Steklov/CrossingEstimates.lean)
- [x] [CrossingRemainder.lean](Steklov/CrossingRemainder.lean)
- [x] [CrossingLogSizes.lean](Steklov/CrossingLogSizes.lean)
- [x] [UniformCrossing.lean](Steklov/UniformCrossing.lean)

### 7. The multiplicity polynomial and Taylor estimates

- [x] [MultiplicityPolynomial.lean](Steklov/MultiplicityPolynomial.lean)
- [x] [MultiplicityDerivatives.lean](Steklov/MultiplicityDerivatives.lean)
- [x] [MultiplicityMoments.lean](Steklov/MultiplicityMoments.lean)
- [x] [MultiplicityHigherDerivatives.lean](Steklov/MultiplicityHigherDerivatives.lean)
- [x] [MultiplicityDerivativeBounds.lean](Steklov/MultiplicityDerivativeBounds.lean)
- [x] [QuadraticTaylor.lean](Steklov/QuadraticTaylor.lean)
- [x] [MultiplicityTaylor.lean](Steklov/MultiplicityTaylor.lean)
- [x] [MultiplicityNormalization.lean](Steklov/MultiplicityNormalization.lean)
- [x] [MultiplicityGrowth.lean](Steklov/MultiplicityGrowth.lean)
- [x] [NormalizedMultiplicity.lean](Steklov/NormalizedMultiplicity.lean)
- [x] [UniformMultiplicityDefect.lean](Steklov/UniformMultiplicityDefect.lean)
- [x] [MultiplicityLowerGrowth.lean](Steklov/MultiplicityLowerGrowth.lean)
- [x] [LowerTaylor.lean](Steklov/LowerTaylor.lean)
- [x] [MultiplicityCurvature.lean](Steklov/MultiplicityCurvature.lean)
- [x] [PolynomialPairTaylor.lean](Steklov/PolynomialPairTaylor.lean)

### 8. From degree growth to index growth

- [x] [BlockLogBounds.lean](Steklov/BlockLogBounds.lean)
- [x] [LogFactorial.lean](Steklov/LogFactorial.lean)
- [x] [BlockAsymptotic.lean](Steklov/BlockAsymptotic.lean)

### 9. The favourable regime at a fixed scale

- [x] [ExponentialDegrees.lean](Steklov/ExponentialDegrees.lean)
- [x] [TransitionRounding.lean](Steklov/TransitionRounding.lean)
- [x] [TransitionOffsetLimits.lean](Steklov/TransitionOffsetLimits.lean)
- [x] [TransitionLogLimits.lean](Steklov/TransitionLogLimits.lean)
- [x] [TransitionRanges.lean](Steklov/TransitionRanges.lean)
- [x] [TransitionRemainders.lean](Steklov/TransitionRemainders.lean)
- [x] [TransitionSigns.lean](Steklov/TransitionSigns.lean)
- [x] [FavourableTransition.lean](Steklov/FavourableTransition.lean)

### 10. Uniformity over every larger degree

- [x] [FastDegreeSequences.lean](Steklov/FastDegreeSequences.lean)
- [x] [SequenceOffsetLimits.lean](Steklov/SequenceOffsetLimits.lean)
- [x] [SequenceRanges.lean](Steklov/SequenceRanges.lean)
- [x] [SequenceLogBounds.lean](Steklov/SequenceLogBounds.lean)
- [x] [SequenceRemainders.lean](Steklov/SequenceRemainders.lean)
- [x] [SequenceSigns.lean](Steklov/SequenceSigns.lean)
- [x] [UniformFavourableTransition.lean](Steklov/UniformFavourableTransition.lean)

### 11. Continuous degrees and uniform root estimates

- [x] [ContinuousDegrees.lean](Steklov/ContinuousDegrees.lean)
- [x] [ContinuousDegreeComparison.lean](Steklov/ContinuousDegreeComparison.lean)
- [x] [CenteredDegreeComparison.lean](Steklov/CenteredDegreeComparison.lean)
- [x] [ComparisonRootBounds.lean](Steklov/ComparisonRootBounds.lean)
- [x] [RootTaylor.lean](Steklov/RootTaylor.lean)
- [x] [UniformRootExpansion.lean](Steklov/UniformRootExpansion.lean)
- [x] [RootExpansionRange.lean](Steklov/RootExpansionRange.lean)
- [x] [ComparisonRootMoments.lean](Steklov/ComparisonRootMoments.lean)

### 12. The obstructed regime

- [x] [EarlyObstruction.lean](Steklov/EarlyObstruction.lean)
- [x] [IntermediateRootRange.lean](Steklov/IntermediateRootRange.lean)
- [x] [IntermediatePairGain.lean](Steklov/IntermediatePairGain.lean)
- [x] [IntermediateCoarse.lean](Steklov/IntermediateCoarse.lean)
- [x] [TransitionPairCriterion.lean](Steklov/TransitionPairCriterion.lean)
- [x] [NearTransitionRange.lean](Steklov/NearTransitionRange.lean)
- [x] [NearTransitionObstruction.lean](Steklov/NearTransitionObstruction.lean)
- [x] [LateObstructionEstimate.lean](Steklov/LateObstructionEstimate.lean)
- [x] [LateObstructionLimits.lean](Steklov/LateObstructionLimits.lean)
- [x] [LateObstruction.lean](Steklov/LateObstruction.lean)
- [x] [ObstructedTransition.lean](Steklov/ObstructedTransition.lean)

### 13. The actual minimum and its sharp asymptotic

- [x] [MixedCriticalIndex.lean](Steklov/MixedCriticalIndex.lean)
- [x] [SharpCriticalIndex.lean](Steklov/SharpCriticalIndex.lean)

