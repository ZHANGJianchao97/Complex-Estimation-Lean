# Projection and feasibility · R44

Both interfaces required for conditional Theorem 4.1 are verified. The projection family is converted inside the final theorem. A general feasible strategy supplies the finite feasibility used by R22. [Integrated theorem](Theorem41.lean)

## A single projection

`CEProjection.range_isometry` proves

```lean
∃ J : Matrix n (Fin P.rank) ℂ, Jᴴ * J = 1 ∧ J * Jᴴ = P
```

Let T represent a Hermitian idempotent P on complex Euclidean space and S be its range. Mathlib's rank formula identifies rank P with the complex dimension of S. Reindex a standard orthonormal basis of S by that rank. The matrix J of the inclusion of S has these basis vectors as columns, so J†J = I. The matrix K of the range restriction of T satisfies JK = P. Idempotence gives PJ = J and taking adjoints gives J†P = J†. Consequently JJ† = JJ†P = J(J†J)K = P. This proof also applies when S has dimension zero. [Single projection proof](ProjectionPartition.lean)

## The partition

The identities above imply Jₛ†Jₜ = Jₛ†PₛPₜJₜ = 0 for distinct blocks. Summing JₛJₛ† = Pₛ gives the identity. Substitution transfers the commutation hypotheses at the reference point. A finite equivalence numbers the blocks for the R22/R40 interface, retaining the original ranks. [Family construction](ProjectionPartition.lean) · [Application](Theorem41.lean)

The consumer checks a zero projection with exactly zero columns, a one-dimensional identity with exactly one column, the entire one-dimensional partition consisting of identity and zero, and an invocation of the general theorem with one identity block on a two-dimensional space. It also proves why a one-dimensional trace-one model cannot supply the two independent LU responses. [Tests](R44Checks.lean)

## Feasibility

R40 proves equivalence of finite and general feasibility at the same weight. R44 keeps the effects and labels of a finite witness while changing the weight and re-evaluating its cost. General-to-finite conversion and discrete embedding then give `general_feasible_change_weight`, including between two different outcome universes. This yields a single feasibility assumption before quantifying over all positive-definite weights. [Weight transfer](Theorem41.lean) · [Finite and general feasibility](../R40/OutcomeInfimum.lean)

The explicit four-outcome strategy from independent traceless Hermitian tangents is a separate proposition in v2. Its constructive cardinality claim remains unverified. [Four-outcome obligations](../PROJECTION_FEASIBILITY_REPORT.md)
