# Formalization status: mixed-family transition and asymptotics proved

For the ongoing English readability pass and suggested reading order, see
[READING_GUIDE.md](READING_GUIDE.md).

For the explicit ordered mixed-expression family, Lean now proves the finite
critical-length main theorem, **both sides of the sharp 1/4 transition**, and
**the asymptotic formula for the actual least eventual finite-attainment
index**. No crossing sign, root estimate, or threshold identification is an
assumption of those final theorems.

The original geometric Steklov formulation remains incomplete: there is no
Lean definition of the geometric bound B, and the identification of that
bound with the explicit mixed family is not yet formalized. The results below
must therefore be read as theorems about the explicit family.

## Intended theorem and assumptions

For each integer `n ≥ 3`, consider all smooth positive functions `h` on `[0,L]`
with `h(0) = h(L) = 1` and `|h'| ≤ 1`. They induce the metrics
`dr² + h(r)² g₀` on `[0,L] × S^(n-1)`, where `g₀` is the unit round metric.
For integer `k ≥ 1`, let `B_n^k(L)` be the sharp upper bound (the supremum over
these metrics) of their kth Steklov eigenvalue, counting multiplicities and
indexing the zero eigenvalue by zero. Write `B_n^k = sup_{L>0} B_n^k(L)`.

Theorem `main` asserts that for each such `n` there is an explicit natural
number `K(n)` such that every `k ≥ K(n)` satisfies

```
B_n^k > lim_{L → ∞} B_n^k(L),
∃ L_k > 0, B_n^k(L_k) = B_n^k.
```

The construction takes `d=n-1`, `s=(n+1)/2`, and the positive solutions
`a tanh(sa)=1`, `b coth(sb)=1`. Let `κ₀` be the least positive integer satisfying

```
(((κ₀+n-2) a + 1/2)^(n-1) + ((κ₀+n-2) b + 1/2)^(n-1)) < 2 κ₀^(n-1).
```

Then `K(n)=2 m_{≤κ₀-1}`. This numerical construction is now defined in Lean as
`criticalIndexBound n`; the root construction, minimal degree certificate, and
resulting count deficit are proved. Its admissibility for the **geometric**
sharp bound remains unproved. The dimension-dependent transition and the asymptotic formula for
`log K_min(n)` are now both proved for the explicit mixed family, as detailed
below. Transferring them to the original geometric bound requires the same
spectral identification.

## Verified files and correspondence with the source

All declarations are in namespace `Steklov`.

| File | Verified result | Source correspondence |
| --- | --- | --- |
| `Steklov/Annulus.lean` | Definitions of the explicit real expressions `dirichlet α x t`, `neumann α x t`; exact gap identities; positivity; strict time monotonicity; limits at infinity | Formulas in `SD SN` and calculations in `monotone`, with `α=n-2>0` |
| `Steklov/Multiplicity.lean` | Numerical multiplicities and the identity `cumulative d J = choose (J+d) d + choose (J+d-1) d` for `d≥1`; dimension-three specializations | Binomial identity in `partial sums`, with `d=n-1` |
| `Steklov/PowerGap.lean` | Two-sided power difference estimates, exponential domination of a power ratio, and the central strict power comparison | Middle of the proof of `a b` |
| `Steklov/Threshold.lean` | Existence and persistence of a natural degree threshold from a strict normalized power deficit | First paragraph of `explicit` |
| `Steklov/Counting.lean` | Both counting implications for an ordered finite sequence, in any linearly ordered type | Order-theoretic part of `counting` |
| `Steklov/Attainment.lean` | A continuous function on positive lengths with a value strictly above both endpoint limits has a positive global maximizer | Final compactness argument of `continuity` |

`Steklov.lean` imports the mathematical modules. The original `Basic.lean`
scaffold was removed, together with its root import.

## New verified modules

| File | Verified content | Source correspondence |
| --- | --- | --- |
| `Steklov/Roots.lean` | Construction of positive comparison roots by the intermediate value theorem; unconditional deficit at the explicit test parameter | Root existence and the choice of `s` in `a b` |
| `Steklov/Hyperbolic.lean` | Strict monotonicity of `x tanh(x)` and `x coth(x)` on positive reals; exponential identities; `1 < x coth(x) < x+1` | Comparison profiles in `a b` and `localisation` |
| `Steklov/RootFunctions.lean` | Definitions of `a(s)` and `b(s)`, their equations and uniqueness, and the **full power-deficit lemma** under the source's cutoff on `s` | Full `a b` lemma |
| `Steklov/MultiplicityBounds.lean` | Exact factorial/product formula, AM-GM estimate, and **both** cumulative multiplicity bounds | Full inequalities in `partial sums` |
| `Steklov/Localization.lean` | Hyperbolic formulas for the mixed expressions and **both** degree localization bounds | `hyperbolic` and `localisation` at `s>1`, which includes the main theorem's choice |
| `Steklov/SpectralCount.lean` | Weighted counts with multiplicity, strict count bounds at the test time, the least positive degree certificate and its persistence | Counting calculation and degree cutoff of `explicit` |
| `Steklov/FullCount.lean` | A degree cutoff containing **every** contributing degree; stabilization under all larger truncations; untruncated count deficit | Finiteness of the counts and the whole-block deficit |
| `Steklov/Blocks.lean` | Positive multiplicities, cumulative growth, and the block containing each index `k≥2` | Block partition in `limit` (the partition only, not the spectral limit) |
| `Steklov/CountTheorem.lean` | `K(n)`, the exact binomial expression, prescribed positive test length, and count deficit for **every index `k≥K(n)`** | Complete numerical conclusion used in `explicit` and `main` |
| `Steklov/Warping.lean` | Warping functions lie below the tent; smooth approximants have the correct endpoints, stay positive, satisfy the strict derivative bound, lie below the tent and converge uniformly; pointwise energy comparisons | Geometric and approximation calculations in `degenerated` |
| `Steklov/WarpedEnergy.lean` | Integrated upper and uniform multiplicative lower energy comparisons (also for integrable, almost everywhere nonnegative coefficients); convergence of the smooth energies to the tent energy | Energy squeezing in `degenerated` |

The root functions use the actual defining tanh/coth equations; their existence
and the bound needed for the deficit are no longer hypotheses. Here coth is
written as `Real.cosh x / Real.sinh x`.

The numerical definition of multiplicity is still not a construction of the
spherical harmonic eigenspaces. Similarly, the mixed expressions are not yet
identified with PDE eigenvalues. No conditional geometric main theorem is
presented as a completed formalization.

## Exact strongest count theorem

`Steklov.count_deficit_above_explicit_bound` proves, without assuming any
analytic certificate, that for all natural `n≥3` and `k≥criticalIndexBound n`,
there is a natural `κ≥1` with

```
testCountThreshold (n-1) ≤ κ,
2*cumulative (n-1) (κ-1) ≤ k < 2*cumulative (n-1) κ,
0 < testLength (n-1) κ,
fullAnnulusCount (n-1) κ (log (1 + testLength (n-1) κ / 2)) < k.
```

Here the level used by `fullAnnulusCount` is `κ+n-2`,

```
testLength (n-1) κ = 2*(exp(((n+1)/2)/(κ+n-2))-1),
criticalIndexBound n = 2*cumulative (n-1) (testCountThreshold (n-1)-1).
```

The degree threshold is **the least positive integer satisfying the source's
explicit power inequality**, not an assumed cutoff. The theorem
`criticalIndexBound_eq_choose` gives the source's exact binomial expression.
`contributing_degree_lt_cutoff` and `annulusCount_stabilizes` verify that the
count includes all contributing mixed expressions, not just a chosen finite
sample.

`root_power_sum_lt_two` proves the full source inequality
`a(s)^d+b(s)^d<2` for `d≥1` whenever `s≥(d/2)coth(d/2)`.
`smoothTent_energy_comparison` proves

```
(1-ε)^d * E_tent(A,B) ≤ E_smoothTent(A,B) ≤ E_tent(A,B)
```

for `d≥2`, `L>0`, `0<ε≤1`, and continuous nonnegative coefficients `A,B` on
`[0,L]`. These coefficients represent the squared radial/angular derivatives.
The estimate is uniform in `A,B`.
`smoothTent_energy_comparison_integrable` proves the same estimate assuming only
interval integrability and almost everywhere nonnegativity, so smoothness of
the squared derivative densities is not required.
`smoothTent_energy_tendsto` proves the
corresponding limit as `ε` decreases to zero.

## Ordered spectrum and its main theorem (new)

| File | Verified content |
| --- | --- |
| `Steklov/OrderStatistic.lean` | Labelled finite order statistics; exact weak and strict counting criteria; attainment by a label; monotonicity; invariance under adding high values; continuity and passage of limits |
| `Steklov/MixedSamples.lean` | Labels for degree, multiplicity and branch; finite samples; exact cardinality/count identities, including the single zero mode |
| `Steklov/MixedSpectrum.lean` | Construction of the infinite ordered mixed family using proved finite cutoffs; invariance under larger cutoffs; monotonicity; strict test-length gain for every index above K(n) |
| `Steklov/SpectrumContinuity.lean` | A fixed finite sample suffices uniformly for every time above a positive lower bound; local finite reduction and continuity on positive times |
| `Steklov/SpectrumInfinity.lean` | Convergence of the ordered values in every positive-degree block to `κ+n-2`, including the exact limit multiplicities |
| `Steklov/SpectrumZero.lean` | Nonnegativity and convergence of every ordered value to zero as time decreases to zero |
| `Steklov/MixedMain.lean` | Positive finite maximizing meridian length; supremum strictly above the infinity limit, using the source's exact K(n) |

The strongest verified theorem is now `Steklov.mixedSpectrum_main`:

```
∀ n k : ℕ, 3 ≤ n → criticalIndexBound n ≤ k →
  ∃ κ : ℕ, 1 ≤ κ ∧
    Tendsto (mixedLengthValue (n-1) k) atTop (𝓝 (κ+n-2)) ∧
    κ+n-2 < mixedGlobalBound (n-1) k ∧
    ∃ L : ℝ, 0 < L ∧
      mixedLengthValue (n-1) k L = mixedGlobalBound (n-1) k.
```

Here real casts are suppressed for readability.
`mixedLengthValue d k L` is the **constructed kth ordered mixed expression** at
`t=log(1+L/2)` and `mixedGlobalBound` is its supremum over positive L. This is
an unconditional theorem about the explicit family; it has no assumed root,
count, localization, degree certificate, continuity, limit, or maximizer.
`mixedLengthValue_has_finite_maximum` additionally records the block containing
k and the global maximizing inequality.

**This does not redefine the geometric B in the problem.** There is still no
proved identification between `mixedLengthValue` and the geometric sharp bound.
The model theorem must not be described as completing the geometric theorem.

## Progress on the sharp transition

The following additional modules compile without proof placeholders:

* `DegreeMonotonicity.lean`: both mixed expressions are strictly increasing
  in the nonnegative real harmonic-degree parameter.
* `Crossings.lean`: the logarithmic Dirichlet and Neumann crossing formulas
  are positive, satisfy the exact level equation, and are unique in their
  respective degree ranges.
* `TwoCrossings.lean`: defines the source's `T_n` and integer-valued `F_n`.
  For `d≥2`, `κ≥3`, `1≤a≤κ-2`, `T>0`, and `F≤0`, proves a strict full-count
  deficit, a common test time above the limiting level for every index at
  least the first block index, and a finite attained maximum for every index
  in the degree block. These are the hypotheses of the source's exact
  two-crossing lemma, not an assumed asymptotic transition.
* `BlockLogBounds.lean`: for every `d≥2` and `J≥0`, the difference between
  `log(2 cumulative d J)` and `log 4-log(d!)+d log(J+1)` lies between zero
  and `d²/(J+1)`. This is uniform in dimension and degree.
* `LogFactorial.lean`: derives `log(d!)/d-log d → -1` from mathlib's
  Stirling theorem.
* `BlockAsymptotic.lean`: if `log(J(d)+1)-d+log d → c` and
  `d²/(J(d)+1) → 0`, proves
  `(log(2 cumulative d (J(d)))-d²+2d log d)/d → 1+c`.
  The corollary with `c=-log 4` gives coefficient `1-log 4`.
  This is a degree-to-index conversion theorem; its hypotheses are not
  asserted for the actual last obstructed block or for `K_min`.

Further verified transition ingredients:

* `MultiplicityConvexity.lean`: strict growth of multiplicities, discrete
  balancing, and the strict inequality
  `2 cumulative d (κ-1)+1 ≤ cumulative d p+cumulative d q` whenever
  `d≥2`, `κ≥2`, `p≥κ`, and `p+q≥2κ-2`.
* `StrictCounting.lean`: exact strict counting for mixed samples and a
  general criterion using two initial degree ranges. Applying the convexity
  inequality gives the late-time integer obstruction.
* `ContinuousObstruction.lean`: rounding `x` to `ceil(x)-1` preserves strict
  contribution even at integer `x`. Continuous roots with `x_N>κ`, `x_D>0`,
  and `x_N+x_D>2κ-1` imply that the first block eigenvalue is strictly below
  its limiting level.
* `CrossingEstimates.lean`, `CrossingRemainder.lean`, `CrossingLogSizes.lean`,
  and `UniformCrossing.lean`: exact decompositions of both crossing
  logarithms, finite quadratic logarithm/reciprocal bounds, and a quantified
  crossing-time expansion. Write `h=n-2`, `H=log(2κ/a)`,
  `r=(a+h+1)/κ`, and `T=t_D(κ-a-1;κ)-t_N(κ+a;κ)`. Under `h≥0`, `a≥2`,
  and `4(a+h+1)≤κ`, the proved bound is
  `|2κa T+1-(a²/κ)(2H-1)| ≤ 2/a+4a(h+1)(H+2)/κ+20a(H+2)r²`.
  All constants are explicit and independent of dimension. The extra
  polynomial factors in this coarse bound are harmless in the intended
  exponential range; their uniform limits are proved in the transition and
  sequence remainder modules.
* `TransitionRounding.lean`: nearest-integer error at most `1/2`, squared
  error at most `x+1/4`, and the resulting explicit error in `a²/κ` for the
  paper's choice of `a`.
* `MultiplicityPolynomial.lean`: the continuous interpolation `P_n`, its
  integer values, positivity/monotonicity, leading-monomial bounds, the exact
  polynomial expression for `F_n`, and the middle-time obstruction criterion
  from strict positivity of the sum of two polynomial values.
* `MultiplicityDerivatives.lean`: the exact logarithmic derivative and
  `0 ≤ d/x-P_n'(x)/P_n(x) ≤ d²/x²` for positive `x` and `d≥2`.

The multiplicity expansion now has an explicit finite error bound as well:

* `MultiplicityMoments.lean` defines the sums of powers of the d reciprocal
  factors, proves their positivity and dimension-uniform upper bounds, and
  differentiates them exactly.
* `MultiplicityHigherDerivatives.lean` proves the second and third derivative
  formulas, continuous convexity, `|P''(x)|≤P(x)d²/x²`, and
  `|P'''(x)|≤6P(x)d³/x³` on the positive real axis.
* `MultiplicityDerivativeBounds.lean` proves
  `|P''(x)/P(x)-d(d-1)/x²|≤4d³/x³`.
* `QuadraticTaylor.lean` specializes mathlib's Taylor theorem to an ordinary
  scalar quadratic approximation, with cubic remainder for either sign of
  the increment. `MultiplicityTaylor.lean` applies this at the two shifted
  degrees and proves the exact finite Taylor error for `F_n`.
* `MultiplicityNormalization.lean` proves the exact arithmetic inequality
  `d cumulative d κ≤(κ+d) multiplicity d κ` and derives
  `|P'(κ)/m_κ-1|≤d(κ+d)/κ²` by the mean value theorem.
* `MultiplicityGrowth.lean` proves the polynomial grows no faster than its
  leading monomial under dilation, hence
  `P(u)≤exp(d(u-l)/l) P(l)` for `0<l≤u`.
* `NormalizedMultiplicity.lean` proves
  `|P''(κ)/m_κ-(d-1)/κ|≤12d²/κ²` for `κ≥d≥2`.
* `UniformMultiplicityDefect.lean` combines these results into
  `|F_n/m_κ+1-(d-1)a²/κ|≤4d(a+1)/κ+80d²(a+1)³/κ²`.
  Its finite range conditions are `κ≥d≥2`, `a≥1`, `2(a+1)≤κ`, and
  `d(a-1)/(κ+1)≤log 2`. They keep the Taylor interval positive and its
  polynomial growth at most two. It also proves strict negativity of `F_n`
  when this explicit error is below the leading negative margin.

These are unconditional proofs of the stated finite inequalities. Their
range conditions, error limits, rounding and signs are now also verified
along each fixed-C transition sequence, as follows.

### Proved favourable transition for every fixed C>1/4

`FavourableTransition.lean` proves `mixed_transition_above_quarter`:
for every real `C>1/4`, for all sufficiently large natural `d`, write
`κ=floor(C exp(d)/d)`. For every `k` with
`2 cumulative d (κ-1) ≤ k < 2 cumulative d κ`,

* `mixedLengthValue d k L` tends to `κ+d-1` as `L→∞`;
* some positive finite `L` has value strictly larger than `κ+d-1`;
* that `L` is a global maximum over all positive lengths.

In particular `mixed_transition_above_quarter_first` proves strict gain for
the diagnosis index `k=2 cumulative d (κ-1)` in the transition statement.
There are no assumed signs, remainders, integer certificates, continuity or
spectral limits in these theorem hypotheses: the only hypothesis is `C>1/4`.
As before, this is the explicit mixed family, not a new geometric identification.

The supporting files are:

* `ExponentialDegrees.lean`: defines `κ` and proves `κ d/exp(d)→C`, eventual
  positivity, and that `κ` and `sqrt κ` dominate every fixed polynomial in d.
* `TransitionOffsetLimits.lean`: defines the actual nearest integer `a`, proves
  its rounding error is `o(1/d²)` in `a²/κ`, and obtains
  `R=d a²/κ→1`, `d(R-1)→u`, and `d/a→0`.
* `TransitionLogLimits.lean`: proves the exact logarithmic identity and
  `2H-d→log(4C)` with `H=log(2κ/a)`.
* `TransitionRanges.lean`: proves every finite-estimate range condition
  eventually holds for these choices.
* `TransitionRemainders.lean`: proves both explicit error bounds become zero
  after multiplication by d, and transfers these to the actual F and T.
* `TransitionSigns.lean`: proves the actual limits
  `d F/m_κ→u-1` and `d(2κaT)→u+log(4C)-1`. Choosing
  `u=1-min(1,log(4C))/2` gives both required strict signs.

### Uniform upper transition and the actual minimum

`UniformFavourableTransition.lean` strengthens the preceding result:
`mixed_transition_above_quarter_uniform` covers **every** integer degree
`κ ≥ floor(C exp(d)/d)` simultaneously, for each fixed `C>1/4` and all
sufficiently large d. Every index in every such block has strict gain above
its limit and attains its global maximum at a positive finite length.
`mixed_transition_above_quarter_all_indices` expresses this directly for
all indices at or beyond the first index of the threshold block.

The proof generalizes the estimates to an arbitrary degree sequence which
dominates every polynomial (`FastDegreeSequences.lean`). The five
`SequenceOffsetLimits`, `SequenceRanges`, `SequenceLogBounds`,
`SequenceRemainders`, and `SequenceSigns` modules prove the required rounding,
range, logarithmic, error, and sign results without an upper bound on degree.
In particular polynomial factors times log κ / sqrt κ still tend to zero.
An arbitrary sequence of counterexamples would satisfy those estimates,
which rules out counterexamples uniformly. This replaces the source's
separate large-degree cutoff argument while preserving its conclusion.

`MixedCriticalIndex.lean` defines `mixedCriticalIndex d` as the **least positive
index** beyond which every value of the explicit mixed family has a finite
critical length. Existence follows from the earlier explicit index bound.
`mixedCriticalIndex_upper` proves that this minimum is at most
`2 cumulative d (floor(C exp(d)/d)-1)` for every fixed C>1/4, eventually in d.
`mixedCriticalIndex_sharp_log_upper` proves, for every ε>0, eventually

```
(log(mixedCriticalIndex d) - d² + 2 d log d) / d < 1 - log 4 + ε.
```

This is the sharp **upper half** of the asymptotic formula for the actual
minimum, rather than a conditional statement about a proxy block index.
That upper-bound theorem is completed by the matching lower bound and
convergence in `SharpCriticalIndex.lean`, described below.

### Verified early and late obstruction, and uniform root expansions

The early- and late-time components of the below-quarter direction are described
first; the intermediate-time estimates and the full result appear below.
Write `κ=floor(C exp(d)/d)`, `s=κt`, and `λ=κ+d-1`.

* `EarlyObstruction.mixed_transition_early_obstruction`: for every fixed C>0,
  eventually in d the first block value is strictly below λ at **every**
  positive time satisfying `s ≤ (log d)/2-1`. Neumann values alone give the
  strict count; no Dirichlet root is assumed to exist in this range.
* `LateObstruction.mixed_transition_late_obstruction`: for every fixed
  `0<C<1/4`, there exists η>0 such that, eventually in d, the same value is
  strictly below λ at **every** positive time satisfying `s ≥ d/4-η`.
  The proof constructs η from C; neither a root estimate nor a counting
  certificate is assumed in the theorem.

`ContinuousDegrees.lean` proves existence and uniqueness of the actual
Neumann continuous degree, and the exact criterion for Dirichlet existence.
It proves Dirichlet existence when κt>1, the exact formula
`x_D=(κ+α/2)b((κ+α/2)t)-α/2`, and the time-ordering of both roots.

`ComparisonRootBounds`, `RootTaylor`, `UniformRootExpansion`, and
`RootExpansionRange` prove the comparison-root part of Lemma `roots`, with
explicit constants. For B=2 exp(2)+4 and M=52B+14B², whenever q=exp(-2s),
Bq≤1 and 2sBq≤1, both quadratic expansions have absolute error at most
`M(1+s)²q³`. For each fixed A these conditions hold eventually in d,
**uniformly for every s≥(log d)/2-A**. The common quadratic coefficient
`2-8s` and cancellation of the linear terms are both formally verified.

The late-time proof uses a stronger one-sided comparison instead of the
source's separate actual-degree approximation errors:
`CenteredDegreeComparison.neumann_continuous_degree_centered_lower` proves

```
c=α/2, K=κ+c  =>  x_N > K a(Kt)-c,  x_D = K b(Kt)-c.
```

Consequently, `2κ-x_N-x_D < K(2-a(Kt)-b(Kt))`. The quadratic expansion and
monotonicity bound this by the explicit decreasing function
`K[16r exp(-4r)+2M(1+r)² exp(-6r)]` for Kt≥r≥1.
`LateObstructionLimits` proves that this bound, at r=d/4-η, tends to
`4C exp(4η)`. Choosing η>0 with that limit below one gives the strict
continuous-degree sum needed by the already verified integer counting lemma.
This replacement preserves the intended late-time conclusion.

`MultiplicityLowerGrowth.lean` proves the factorwise polynomial lower bound
used in the early range: if κ≥d², then
`P(κ(1+4/d)-(d-1)) > 2P(κ)`. `ContinuousDegreeComparison` supplies the
required coarse bound on the Neumann degree. `StrictCounting.lean` now also
contains the Neumann-only strict-count criterion.

### Completed intermediate obstruction and sharp minimum asymptotic

The intermediate interval is now covered unconditionally. The proof uses a
different harmless subdivision from the source:

* `LowerTaylor` and `MultiplicityCurvature` prove one-sided Taylor bounds and
  a positive curvature estimate. `IntermediatePairGain` uses quantitative
  curvature only for the positive shift, and convexity for the negative shift.
  `IntermediateCoarse.mixed_transition_middle_initial_obstruction` proves the
  strict obstruction through original time `κt ≤ d/8192`, starting at
  `(log d)/2-1`. The number 8192 only partitions the proof; it does not change
  the transition constant or theorem.
* `PolynomialPairTaylor` retains the exact mean and squared shifts and bounds
  the cubic remainder. `ComparisonRootMoments` proves their bounds with errors
  `E₁=2M d²q` and `E₂=80dq`, retaining the common coefficient `4-16s`.
  `TransitionPairCriterion` shows the polynomial sum is strictly positive if
  `2E₁+2dE₂+16B²d²/κ+256B³d²q < 16η` and centered time is at most `d/4-η`.
* In the remaining interval, centered time is at least `d/8192`, so
  `q ≤ exp(-d/4096)`. `NearTransitionRange` proves every error condition
  uniformly using polynomial-exponential decay and `d²/κ→0`.
  `NearTransitionObstruction.mixed_transition_centered_obstruction` proves the
  required strict obstruction all the way to a fixed margin below d/4.
* `ObstructedTransition` bounds the change from original to centered time,
  and assembles early, coarse, near-transition, and late ranges.

`ObstructedTransition.mixed_transition_below_quarter` proves exactly: for every
fixed real `0<C<1/4`, eventually in d, **every finite L>0** satisfies

```
mixedLengthValue d (2 cumulative d (floor(C exp(d)/d)-1)) L
  < floor(C exp(d)/d) + d - 1.
```

`SharpCriticalIndex.mixed_transition_below_quarter_at_infinity` proves that the
global bound equals this limiting level and is not attained at any positive
finite length. `mixedCriticalIndex_lower` then places the actual least index
strictly above every fixed below-quarter block. Together with the previously
proved upper bound, the logarithmic block-index conversion gives

```
Steklov.mixedCriticalIndex_log_asymptotic :
  Tendsto (fun d =>
    (log(mixedCriticalIndex d) - d² + 2d log d) / d)
    atTop (nhds (1-log 4)).
```

Thus, with d=n-1, the complete claimed sharp expansion is now proved for the
explicit mixed family:
`log K_min = d² - 2d log d + (1-log 4)d + o(d)`.
`mixedCriticalIndex_log_quadratic` also proves `log K_min / d² → 1`.
All these final theorems have no assumed counting certificates, root estimates,
or asymptotic bounds. The **remaining task** is identification with the original
geometric Steklov spectrum; it has not been replaced by an axiom.

## Remaining proof obligations

1. Define the geometric Steklov variational spectrum on the original admissible
   warped products. This needs boundary traces, the energy and boundary
   quadratic forms, and a suitable function space. The installed mathlib has
   harmonic functions and abstract Rayleigh quotients, but a search found no
   existing Steklov framework or the required sphere/annulus spectral results.
2. Prove the spherical spectrum and its multiplicities, and identify the mixed
   annulus spectra with the explicit expressions, including completeness.
3. Finish `degenerated` and `union`: use the **verified** tent, admissible
   smooth approximation and uniform energy comparison in the variational
   problem, and prove the even/odd spectral decomposition. This must establish
   `B_n^k(L) = mixedLengthValue (n-1) k L` for the original geometric B.
4. Transfer `mixedSpectrum_main` across this identification to obtain the
   geometric main theorem. There are no remaining analytic order-statistic,
   counting, continuity, or endpoint-limit obligations for its large indices.
5. Transfer the now verified sharp mixed-family transition and K_min asymptotic
   across the geometric identification. The special limit formula for index
   k=1 is not separately proved (it is not needed above K(n)).

These are missing formal proofs, not an identified counterexample. The main
remaining obstacle is the absent formal Steklov variational/spectral foundation;
none of these obligations has been replaced by an axiom or a substantive
assumption. In particular, the new mixed-family theorem is kept explicitly
separate from the requested geometric theorem.

## Source issues and repairs

* In the paragraph introducing `P_n`, the formula
  `m_j = choose (n+j-3) j * (n+2j-2)` is missing a divisor `n-2`. The correct
  expression for `n≥3`, `j≥0` is
  `choose (n+j-3) j * (n+2j-2)/(n-2)`.
  For example, at `n=4,j=1`, the printed expression gives 8 instead of 4.
  The source's binomial difference and partial-sum identity are correct (with
  degree zero treated separately before interpreting negative binomial tops).
  The Lean definition uses a sum of binomial coefficients with no negative
  indices and no truncated subtraction. The LaTeX paragraph now includes
  the missing divisor. The initial multiplicity display also uses this
  normalized binomial formula, explicitly for `j≥1`, to avoid ambiguous
  short products; degree zero remains stated separately. The cumulative
  formulas and theorem statements are unchanged.
* In the proof of `transition` for `C>1/4`, `floor(C exp(n-1)/(n-1))` need not
  meet the lower bound `κ≥C exp(n-1)/(n-1)` required by `favourable`.
  Fix `1/4<C'<C` and apply `favourable` with `C'`; the floored degree eventually
  exceeds `C' exp(n-1)/(n-1)`. This repairs the proof without changing the theorem.
  The LaTeX proof now includes this intermediate constant and the explicit
  floor bound. The Lean uniform proof already uses the same strict slack
  through `C₀=(C+1/4)/2`.
* In the scaling section, the displayed equality
  `ln R_J = J ln(1+t/J)` has an extra `J` on the right. The correct limit is
  `J ln R_J = J ln(1+t/J) → t`, as used in the subsequent calculations.
* Statements that **each** eigenfunction is one separated product are stronger
  than needed and generally fail for arbitrary linear combinations in a
  degenerate eigenspace. The needed claim is the existence of a separated
  eigenbasis, together with the eigenspace decomposition.

The LaTeX source now includes the multiplicity normalization correction,
the floor-threshold repair, and the nonnegative-index balancing repair
described below. The scaling and separated-eigenbasis issues listed above
describe adjustments in the formal argument; they have not been edited in
the LaTeX during this readability pass.

## Validation

Toolchain: Lean `4.36.0-rc1`, pinned mathlib `v4.36.0-rc1`.

Run `lake build` from the repository root. All mathematical modules are
included in the default target. Compilation verifies the mixed-family main
theorem, both directions of the sharp transition, the asymptotic equality for
the actual minimum, and the additional geometric/variational ingredients.
It does not verify the geometric spectral identification or geometric main
theorem. The full build completed successfully (5884 jobs), with no warnings,
using Lean 4.36.0-rc1 and the pinned mathlib toolchain. No `sorry`, `admit`, or
additional axiom declarations occur in the mathematical modules. The final
transition, nonattainment, minimum-index, and asymptotic theorems were audited
with `#print axioms`; they use only `propext`, `Classical.choice`, and `Quot.sound`.

### Additional source repair

In the earlier LaTeX late-time convexity argument, the instruction to lower
`p'` until `p+p'=2κ-2` could require negative indices when `p>2κ-2`.
The convention `m_{≤-1}=0` does not cover arbitrarily negative cutoffs.
The proved `cumulative_pair_minimum` handles this case as well: if `q≥κ-2`,
monotonicity suffices; otherwise balancing proceeds only while the smaller
index remains below `κ-2`. This preserves the stated inequality and theorem.
The LaTeX proof paragraph has now been replaced by this nonnegative-index
balancing argument, with the theorem statement unchanged.
