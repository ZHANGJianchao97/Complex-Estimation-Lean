# Integration with Complex Estimation

`CEPPT.low_dim_ppt_to_sep` is a closed proof of `ComplexEstimation.LowDimPPTToSEP`. The independent adapter passes that proof to CE's original consumers. All 21 copied CE sources agree with the original package's recorded SHA-256 values. The original CE project remains the reference input. [Main proof](TwoByThreePPT.lean) · [Adapter](CEIntegration.lean) · [Source hashes](evidence/r22/ce-originals.json)

## Interface

```lean
import CEIntegration

example : ComplexEstimation.LowDimPPTToSEP := CEPPT.low_dim_ppt_to_sep

example (Y : CEPPT.Bip 3) :
    ComplexEstimation.IsPPT Y ↔ ComplexEstimation.IsSEP Y :=
  CEPPT.ppt_iff_sep_two_by_three Y
```

`Bip d` abbreviates `Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ`. CE's first-factor partial transpose swaps the off-diagonal blocks without transposing their entries. `IsPPT` requires positivity of both matrices. `IsSEP` returns a natural number r, two families A and Q indexed by Fin r, positivity for every factor, and Y=∑ₖ tensorBlock (A k) (Q k). These are CE's original types and predicates. The source proof works in them directly and yields finite factors also for zero, singular and unnormalized operators. [CE PPT](ce/PPTCone.lean) · [Finite SEP](ce/SEPCone.lean) · [Exact consumer proposition](ce/BlockReassembly.lean)

| Independent export in namespace CEPPT | Original result receiving the proved criterion |
|---|---|
| `blockwise_sep_reassembly` | `ComplexEstimation.blockwise_sep_reassembly_conditional` |
| `ppt_value_is_sep` | `ComplexEstimation.conditional_ppt_value_is_sep` |
| `common_block_cone_value_sets` | `ComplexEstimation.conditional_common_block_cone_value_sets` |
| `finite_common_block_exactness` | `ComplexEstimation.finite_common_block_exactness_conditional` |

`CommonBlockExactness.lean` proves the pinching and data-preservation statements. The reassembly criterion is declared in `BlockReassembly.lean`. `ConditionalBlockPrograms.lean` connects pinching, quantum compression, finite SEP and the two optimization programs. Importing the independent adapter brings in the same module names and constants through the byte-identical CE source copies. An existing CE installation using these pins can add the independent proof modules to its Lake source path and supply `CEPPT.low_dim_ppt_to_sep` at the original criterion argument. The adapter gives a tested instance of that application. [Pinching](ce/CommonBlockExactness.lean) · [Value and infimum chain](ce/ConditionalBlockPrograms.lean)

## Scope of the optimization result

The checked infimum equality is between `sInf (finitePhysicalValues ρ (wirtingerMinus E₁ E₂) (wirtingerPlus E₁ E₂))` and `sInf (nagaokaProgramValues ρ E₁ E₂)` in CE's finite-outcome, identity-weight formulation. Its hypotheses specify block widths ≤3, isometries for an orthogonal partition of the identity, PSD ρ, Hermitian E₁ and E₂, commutation of all three with the block projections, and nonempty finite physical feasibility. CE's cone-value-set equality holds separately under its supplied partition and commutation assumptions. The exact signatures and transitive axiom output are recorded. [Checked statements](evidence/r22/signatures.log)

[REDACTED: manuscript-specific discussion or reference; retained in private raw evidence.]
