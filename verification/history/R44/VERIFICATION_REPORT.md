# Final verification · R44

**The pinned Lake build and independent downstream import passed.** The theorem is `CETheorem.theorem_4_1`. The kernel reports only `propext`, `Classical.choice` and `Quot.sound` for its proof. [Exact theorem and axiom reports](R44Checks.log) · [Lake build](lake-build.log) · [Independent consumer](lake-import.log)

## Reproduce on the selected computer

```powershell
Set-Location '[LOCAL_ROOT]\CE_Weighted_GeneralOutcome\R44'
python -B verify_r44.py
```

The driver runs the pinned Lake target, compiles both proof modules and the tests, replays the continuation proofs, and launches an independent consumer under `lake env`. It compares the direct and downstream signatures and axiom logs byte for byte. The input directories are the existing R22 tree, R28 project and its R34/R40 checkpoints. The driver writes all its outputs under R44. [Build driver](verify_r44.py) · [Lake target](lakefile.lean)

| Check | Result |
|---|---|
| Toolchain | Lean 4.24.0, Windows x86-64, commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`. Mathlib revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The R28 manifest pins the transitive packages. |
| Preservation | Validates the prior R40 manifest and listed source, object and audit files. Its inherited checks cover the R34 manifest and 20 pinned supplemental Mathlib objects, the R28/R22 inputs and dependency pins. R22's original archive is reused. |
| Axioms | Thirteen declaration-level audits cover all five new public theorems and the imported results for the measure, whitening, finite and common-block stages. The build rejects proof placeholders and new axiom declarations in the three compiled R44 modules. |
[REDACTED: manuscript-specific discussion or reference; retained in private raw evidence.]
| Consumer | Checks the actual `Fin 0` and `Fin 1` column types, a full partition with an empty block, a one-block downstream theorem call, and absence of two-parameter feasibility in dimension one. |

[Proof dependency graph](proof-dependencies.json) · [Kernel replay output](kernel-replay.log) · [Consumer source](R44Checks.lean) · [All hashes and required dependency edges](verified-r44.json)

## Both infimum directions

The final proof calls R40's general-to-finite infimum theorem and R28's finite common-block equality. R40 checks two complementary set inclusions. The discrete POVM construction embeds every finite value in the general value set, giving the general infimum ≤ the finite infimum. Corrected finite strategies converge in risk for each general strategy, putting the general values in the closure of the finite set. This gives the finite infimum ≤ the general infimum. The driver verifies that both proof paths occur under the actual infimum theorem. It also checks that R28's finite common-block theorem depends on both weighted value-set transformations and R22's original equality. [Infimum proof](../R40/OutcomeInfimum.lean) · [Weighted proof](../WeightedWhitening.lean)

## Source identity

| Input or source | SHA-256 |
|---|---|
[REDACTED: manuscript-specific discussion or reference; retained in private raw evidence.]
[REDACTED: manuscript-specific discussion or reference; retained in private raw evidence.]
| CHECKPOINT_R22.zip | `31172701f2fe9d3dec4fd116965d9e9e8f8ab549d8e480a6057b5f5671a13fe1` |
| INTEGRATION_REPORT.md from R22 | `052668ad94860ee4133886fa6bd78c6ce87ea4bc3a7b3fe3a7d5bbc192ebc8f0` |
| ProjectionPartition.lean | `e05228e2898499e8a5cc1b8adc1e8f9c58557fe1a54678d949f0aba254c81c39` |
| Theorem41.lean | `f32cdf7a59e47a56f6e17bc4057055c2c82c5f718800524f6d0dd1b2178269d3` |
| R44Checks.lean | `735093823d7327bdbe76000b86ad1d68392c7d0c8bd222d0e58dd9d687c5d66a` |
| KernelAudit.lean | `9e06c48c574af7fdc0695859364b25528b89b08ddc73e685b8555d9a0e4822c3` |
| R44 verification manifest | `431bab2f0b527bc04ae38a7f21eec6ebe028bbceed50014092b154e730e287c0` |

[REDACTED: manuscript-specific discussion or reference; retained in private raw evidence.]

The remaining unverified four-outcome construction concerns a separate proposition. The final theorem is conditional on feasibility, uses arbitrary positive-definite weights and general measurable outcomes, and concludes equality of infima. [Final status](FINAL_THEOREM_4_1_STATUS.md)
