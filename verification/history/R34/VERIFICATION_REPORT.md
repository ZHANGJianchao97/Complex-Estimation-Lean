# R34 verification

**Build entry point.** In PowerShell on the selected machine run

```powershell
Set-Location '[LOCAL_ROOT]\CE_Weighted_GeneralOutcome\R34'
python -B verify_r34.py
```

The driver invokes the pinned Lake build, compiles the modules, runs the kernel audit, and performs an independent downstream import through `lake env lean R34Checks.lean`. It checks that the direct consumer log and Lake consumer log have identical bytes. The Lake target can also be invoked from this directory as `[LOCAL_ROOT]\Tools\Lean\lean-4.24.0-windows\bin\lake.exe build`. The sibling R28 files, R22 reference tree, Python, Git and the original Lean binary are dependencies of this machine-local reproduction. [Build driver](verify_r34.py) · [Lake configuration](lakefile.lean)

## Checks and provenance

| Check | Result |
|---|---|
| Pinned inputs | Verified the original R28 manifest SHA-256, every listed R28/R22 source and object, Lean 4.24.0 commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b, Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7 and all nine package pins. |
| Additional imports | R22's installed Mathlib cache lacked 20 modules required by the measure-theoretic proof. The driver verifies their source files against the pinned checkout, compiles missing modules into R34, and records each source and object digest. Untouched module directories are exposed through local NTFS directory junctions to the pinned cache; the driver checks that every generated object has a local destination. |
| Kernel replay | Replayed **52** new declarations in a fresh kernel environment containing the original R28 and pinned Mathlib imports. Traversed **67** project constants from the audit roots. Of these, **44** are reachable from `POVM.coordinate_score` alone. The driver requires that the main proof actually reaches the coordinate SLD, the kernel compression, the scalar RN lemma, the R28 cell inequality and the positive law's set evaluation. |
| Consumer and axioms | Checked **19** theorem/definition signatures and theorem-level axiom reports. The main result depends only on `propext`, `Classical.choice` and `Quot.sound`. The consumer includes a neighborhood-domain model and a singular qubit state with nonzero mixed tangent entry. |
| Preservation | R34 reads the hashed R28 source, proof object and evidence. Its copy of Checkpoint.olean and all new logs, compiled modules and mathematical sources reside inside the R34 subdirectory. |

[Lake build](lake-build.log) · [Independent downstream import](lake-import.log) · [Theorem signatures and axioms](R34Checks.log) · [Kernel replay](kernel-replay.log) · [Proof-dependency graph](proof-dependencies.json)

| File | SHA-256 |
|---|---|
| TangentSLD.lean | `194bd4afd6c2bd1283abf9b8ad019bbda65de70526e42dfd611b154a3610a6a5` |
| ScalarPOVM.lean | `43256705d3e4a55b2285b2b3eb16fe9ca1ef68b203824b10959e5c3ff9106587` |
| ScalarResponse.lean | `98a180d4956cabde33c8af91e25cd8eea5d07794cf78c272998e433f8a66e760` |
| R34Checks.lean | `c07997d9531c472f0f0a930f608e58e9d43a38ef2b9d4a1783da093475a14b5f` |
| R28 verified-hashes.json | `933289a20de8c0459c2bce97237a8426718fa0a33880f81a2b5289f32d461878` |

[REDACTED: manuscript-specific discussion or reference; retained in private raw evidence.]
