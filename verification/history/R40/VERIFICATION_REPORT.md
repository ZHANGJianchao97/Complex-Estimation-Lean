# R40 · Verification

**The pinned Lake build and downstream consumer both passed.** Lean compiled the five proof modules and `R40Checks.lean`. The downstream consumer imported the result through Lake and produced an axiom and signature log byte-for-byte identical to the direct compilation. The consumer instantiates the general finite-infimum equality at identity weight from an open parameter domain. Its numerical regression uses a nonsymmetric triangular response matrix to distinguish inverse transpose from inverse. [Build](lake-build.log) · [Downstream log](lake-import.log) · [Consumer source](R40Checks.lean)

| Audit | Result |
|---|---|
| Lean | 4.24.0, Windows x86_64, commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b` |
| Mathlib | `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` with the dependency revisions recorded at R28 |
| Reference inputs | Revalidated 93 hashed R28/R22 files, 14 R34 files and the source/object pairs for 20 pinned Mathlib modules in R34's build cache. R22, R28 and R34 supply read-only inputs. |
| Axioms | 49 theorem-level or definition-level reports. Both the general infimum equality and the integrated common-block equality use only `propext`, `Classical.choice` and `Quot.sound`. The build scans all six compiled sources for proof placeholders and new axiom declarations. |
| Kernel replay | Replayed 78 new declarations against the prior certified modules and Mathlib. Inspected 495 project declarations across the public roots. The integrated theorem reaches 493, including R34's coordinate score, the rank-deficient SLD construction and scalar cell bound, R28's weighted finite theorem, and R22's finite common-block theorem. |
| Scope | The final integrated type uses isometric block witnesses. The direct projection conversion and v2's separate four-outcome construction from independent tangents remain open. |

[Signatures and axiom output](R40Checks.log) · [Full project dependency graph](proof-dependencies.json) · [Kernel log](kernel-replay.log) · [Machine-readable hash manifest](verified-r40.json)

## Reproduce

From PowerShell on the same computer run

```powershell
Set-Location '[LOCAL_ROOT]\CE_Weighted_GeneralOutcome\R40'
python -B verify_r40.py
```

The driver invokes the pinned `lake.exe build`, recompiles the proof modules, checks the inputs and kernel dependencies, and runs the independent `lake env` Lean consumer. It uses the archived R22 project, the R28 directory and its R34 subdirectory at their existing paths. New build files and logs are written under R40. [Driver](verify_r40.py) · [Lake target](lakefile.lean)

## SHA-256 of proof sources

| File | SHA-256 |
|---|---|
| CoarseGraining.lean | `189097281f875789a87cd626b1fb23626792eeb59fb2ab6cc32881b2841b6d4c` |
| SimpleApproximation.lean | `f18100e6029f91296aa48358f7f2d0e9d3903460ee6b1176e24490ad95dc8af6` |
| FiniteCorrection.lean | `3f89b1969e78d0d5e3fd0d46144601d7bd19e499f1fe4403ffb308fa897e1e5d` |
| GeneralOutcomeApproximation.lean | `034bf63a948a7ecb2d96ff2cdc26e5a8c9cc457266e6d5417a10c7168e824e68` |
| OutcomeInfimum.lean | `8691749cd1ae2225c33f882b7cafd35a4840c3dcbfbc2a2fedca077a79b5f5d5` |

[REDACTED: manuscript-specific discussion or reference; retained in private raw evidence.]
