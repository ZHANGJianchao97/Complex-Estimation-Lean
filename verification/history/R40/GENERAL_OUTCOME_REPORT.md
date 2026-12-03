# R40 · General-outcome approximation

[REDACTED: manuscript-specific discussion or reference; retained in private raw evidence.]

## Model and value sets

The local model is a map from two real parameters to finite complex matrices. It has a Fréchet derivative at zero, is positive semidefinite near zero and has trace one near zero. A model initially given on an open neighborhood suffices, as the import test checks. The reference state is its value at the origin. Tangent b is the derivative applied to the b-th coordinate vector. [Consumer](R40Checks.lean)

The quantifiers in `weightedGeneralValues.{u}` range over every outcome type in the chosen universe, its measurable space, a normalized weakly countably additive POVM, and a coordinatewise measurable real two-vector estimator. The equality is universe-polymorphic. `GeneralLU` requires integrability of the weighted risk integrand, zero means and identity tangent responses. The risk integrand is the nonnegative quadratic form for the given positive-definite weight. Requiring integrability excludes infinite risk despite Lean's convention for the Bochner integral of a nonintegrable function. [Strategy class](GeneralOutcomeApproximation.lean) · [Value set](OutcomeInfimum.lean)

[REDACTED: manuscript-specific discussion or reference; retained in private raw evidence.]

## Construction

| Step | Checked result |
|---|---|
| Partition and finite effects | `pair_cells` uses the range of the pair of simple functions. Its code recovers both labels pointwise. `Cells.positive` and `Cells.normalized` show that the effects of its measurable fibers form an R28 finite POVM. |
| Finite sums | `Cells.mean_eq`, `Cells.response_eq` and `Cells.risk_eq` identify the original finite matrix moments and weighted risk with the integrals of the labels on the cells. `Cells.null_tangent` shows zero reference mass forces zero signed tangent mass. |
| L² approximants | `memLp_of_weighted_risk` uses R28's Gram factorization and pointwise risk identity, then recovers both original coordinates by applying the inverse factor. `approximate` uses Mathlib real-valued simple approximants and checks equality of their pointwise labels before taking L² classes. |
| Raw moment convergence | `finite_limits` proves convergence of the actual finite mean vector to zero and of the response matrix to the identity. It applies R34's continuous response functional to the two coordinate scores supplied by the differentiable model. |
| Exact correction | Row b of R indexes the signed tangent and column a the estimator component. `inverse_limits` gives eventual invertibility and convergence of the inverse to the identity. `corrected_affine` establishes R28's six affine equations for g = R⁻ᵀ(f − m). `trace_derivative` and `total_masses` prove the required trace-zero and unit-mass facts from the model and POVM. |
| Corrected risk | `Approximation.correct` proves coordinate L² convergence after correction. `quadratic_toLp` expresses weighted risk as a finite sum of real Hilbert inner products. `Approximation.risk` gives convergence for the original weight. `finite_strategy_sequence` shifts to the invertible tail, yielding exact finite local unbiasedness at every index. |
| Optimization | `finite_subset_general` embeds finite strategies as discrete POVMs induced by the counting measure, checking their singleton effects. `general_subset_closure_finite` places each general risk in the closure of R28's finite risk set. Equality of the lower bounds gives `general_finite_infimum`. |

[Partitions and sums](CoarseGraining.lean) · [Simple approximants and risk](SimpleApproximation.lean) · [Exact correction](FiniteCorrection.lean) · [Strategy-level construction](GeneralOutcomeApproximation.lean) · [Infima](OutcomeInfimum.lean)

[REDACTED: manuscript-specific discussion or reference; retained in private raw evidence.]

[REDACTED: manuscript-specific discussion or reference; retained in private raw evidence.]
