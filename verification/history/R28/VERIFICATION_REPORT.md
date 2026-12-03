# Verification at R28

[REDACTED: manuscript-specific discussion or reference; retained in private raw evidence.]

## Reproduce on the selected Windows machine

From PowerShell with Python and Git on PATH, run

```powershell
Set-Location '[LOCAL_ROOT]\CE_Weighted_GeneralOutcome'
python -B verify.py
```

The driver finds the Lean binary and the exact imports in R22's clean-rebuild receipt. It runs the pinned `lake.exe build`, then `lake.exe env lean.exe Checkpoint.lean` with the verified read-only import paths. The default Lake target reruns the compiler and audits on every invocation and produces `WeightedWhitening.olean` in the project root. It can also be called directly with `[LOCAL_ROOT]\Tools\Lean\lean-4.24.0-windows\bin\lake.exe build` from this directory. The compiler checks the package from its local sources while reading the approved R22 objects. The R22 folder and the recorded dependency locations must be available. The source and build configuration are [WeightedWhitening.lean](WeightedWhitening.lean), [lakefile.lean](lakefile.lean) and [verify.py](verify.py).

## Checks performed

| Check | Recorded result |
|---|---|
| Compiler and dependencies | Lean 4.24.0, compiler commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`. Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The driver checks the git revisions of all nine dependent packages against R22. |
| Existing source and objects | Matched all 40 R22 project/CE source files and their 40 independently rebuilt objects to the archived reconstruction receipt. Matched the immutable ZIP hash to its recorded checksum. |
| Compilation | New theorem module compiled successfully. The direct compiler's empty diagnostic file indicates a clean elaboration. The downstream file typechecked separately through the Lake environment. |
| Axioms | 33 public theorem, equivalence and reference checks in the downstream file. The driver rejects an unexpected axiom, a missing axiom result, or an occurrence of a proof placeholder or axiom declaration in the mathematical sources. |
| Dependency chain | `ProofAudit.lean` starts from the compiled weighted theorem, traverses every project constant referenced in a type or proof term, records edges including external references, and rejects local axioms, unsafe or partial constants. It kernel-replays the 48 new reachable constants into a fresh environment containing the pinned R22 and Mathlib imports. The traversal reached 377 project constants in total. |
| Proof boundary | The graph includes R22's `CEPPT.finite_common_block_exactness`, `CEPPT.low_dim_ppt_to_sep`, and the two one-way results `CEPPT.two_by_two_ppt_to_sep` and `CEPPT.two_by_three_ppt_to_sep`. R22's equivalence statements wrap those one-way results. The audit checks the actual dependencies. |

[Elaboration](elaboration.log) · [Downstream tests](Checkpoint.lean) · [Kernel replay implementation](ProofAudit.lean) · [Replay log](proof-audit.log) · [Dependency graph](proof-dependencies.json)

## Provenance

| Input or source | SHA-256 |
|---|---|
| CHECKPOINT_R22.zip | `31172701f2fe9d3dec4fd116965d9e9e8f8ab549d8e480a6057b5f5671a13fe1` |
| Original INTEGRATION_REPORT.md | `052668ad94860ee4133886fa6bd78c6ce87ea4bc3a7b3fe3a7d5bbc192ebc8f0` |
| WeightedWhitening.lean | `eef2d8d58f50b8d53d856bb7b6eafaceac0a3c49874e26b12ae9ee52a5f1ab74` |
| Checkpoint.lean | `d0efb0edeea77dbed97a20a7ed843749ee7e6dd49e56e0c2e3f4b3b81be41e65` |
| ProofAudit.lean | `f386b5604cb81209401e45b137d5377b9041d594ed1ab057bddb631f72842c65` |
[REDACTED: manuscript-specific discussion or reference; retained in private raw evidence.]

[REDACTED: manuscript-specific discussion or reference; retained in private raw evidence.]

[REDACTED: manuscript-specific discussion or reference; retained in private raw evidence.]
