# Final checkpoint, round 22

**GO.** The independent Lean 4.24 package proves Peres–Horodecki for arbitrary complex operators on ℂ²⊗ℂ³ and ℂ²⊗ℂ². Its universal sufficiency theorem inhabits CE's own `LowDimPPTToSEP`. The finite-outcome, identity-weight CE common-block theorem now has a checked application with the low-dimensional criterion discharged. Four substantive rounds completed this batch. The project stopped at 22 of 30. [Proof](TwoByThreePPT.lean) · [CE application](CEIntegration.lean)

```lean
theorem CEPPT.ppt_iff_sep_two_by_three (Y : CEPPT.Bip 3) :
    ComplexEstimation.IsPPT Y ↔ ComplexEstimation.IsSEP Y

theorem CEPPT.ppt_iff_sep_two_by_two (Y : CEPPT.Bip 2) :
    ComplexEstimation.IsPPT Y ↔ ComplexEstimation.IsSEP Y

theorem CEPPT.low_dim_ppt_to_sep : ComplexEstimation.LowDimPPTToSEP
```

Here Γ transposes the two-dimensional factor. The SEP witnesses give an exact finite sum of tensor products of two positive semidefinite factors. The checker accepts Y=0, arbitrary scale, and any rank. `low_dim_ppt_to_sep` applies to d=0,1,2,3 and takes no supplied classification, pivot, rank or invertibility hypothesis. [Expanded interface and explicit witness](evidence/r22/BoundaryChecks.lean)

## Four new rounds

| Round | Result |
|---|---|
| 19 | `ScalarPivot.lean` proves that a PSD zero diagonal entry kills its column, and that scalar Schur subtraction leaves a PSD residual with vanishing pivot column. Its congruence also covers a zero pivot. |
| 20 | `CoordinateReduction.lean` identifies the common bottom-only product in Y and ΓY, proves positivity of the two residuals and gives an exact deletion/reconstruction with `Fin.succAbove`. A lower-dimensional finite SEP decomposition lifts and the removed product is reinserted. |
| 21 | `TwoByThreePPT.lean` rotates a singular PSD leading block into an eigenbasis with a zero coordinate. This finishes both singular terminal branches and gives unrestricted d=2, d=3 and CE's universal d≤3 theorem. |
| 22 | `CEIntegration.lean` applies the result to CE reassembly, value membership, equality of cone-value sets and its finite common-block infimum. A default Lake build, clean source reconstruction, axiom audit and compiled-term kernel replay check the resulting dependency chain. |

## Verification and scope

The default Lake build passed. Lean re-elaborated 40 modules into a new object directory, comprising 19 independent sources and 21 byte-identical CE inputs. Both elaborations agree on 293 signature and boundary axiom reports. The kernel accepted 360 mathematical declarations over an environment containing only the pinned external imports. For the 2×3 equivalence, the compiled local proof-term closure includes 190 declarations in 23 modules. The finite common-block equality reaches 327 in 39 modules. Each final theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. [Build](evidence/r22/build.log) · [Independent reconstruction](evidence/r22/clean-rebuild.json) · [Signatures](evidence/r22/signatures.log) · [Proof-term graph](evidence/r22/proof-edges.json)

[REDACTED: manuscript-specific discussion or reference; retained in private raw evidence.]
