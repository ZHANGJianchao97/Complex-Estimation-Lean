# Complex-Estimation-Lean v1.0.0

Local publication candidate only. The author has confirmed that the Lean formalization of Theorem 4.1 is consistent with the corresponding theorem in the manuscript. Publication has not been authorized or performed.

## Formalized scope

The public module is `ComplexEstimation.Theorem41`, exporting `CETheorem.theorem_4_1`. It proves equality of the general-measurement risk infimum and the weighted Nagaoka infimum for every real symmetric positive-definite weight, under local feasibility and a finite common family of orthogonal blocks of rank at most three, commuting with the reference state and both tangents. The setting is finite dimensional with two real parameters. The reference state may be singular.

The conclusion concerns infima: it does not assert attainment, a uniform outcome bound, or the separate four-outcome feasibility construction. Corollaries 4.2–4.5 and Theorem 4.4 are outside this formalization claim.

## Build from an extracted source package

Install Elan and Git; use an empty extraction directory, then open a shell in the package root. The unchanged `lean-toolchain` selects `leanprover/lean4:v4.24.0` (compiler commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`). Keep `lake-manifest.json` unchanged.

```text
lean --version
lake exe cache get
lake build
cd downstream
lake exe cache get
lake build
```

`lake exe cache get` is the official Mathlib cache workflow: https://leanprover-community.github.io/install/project.html . Lake materializes pinned dependency sources and obtains the upstream dependency artifacts; this is not a complete upstream source-only rebuild. No dependency-update command is needed. The downstream Lake project uses the relative parent package `..`; its generated lock and cache directories are not shipped. The unchanged consumer checks the public theorem, prints axioms and exercises projection/feasibility edge cases.

The Windows clean-checkout run used a targeted official cache request for the 27 direct Mathlib imports (exact command in `verification/clean-checkout/CLEAN_CHECKOUT_REPORT.md`). Transient Schannel transfer errors required retries in both environments; the later cache and build commands exited 0. Source-only attempts were intentionally interrupted. The initially incorrect temporary signature harness was corrected without changing packaged sources; the corrected audit exited 0. The selected harness is retained as text in the evidence folder. Other platforms were not tested.

### Locked dependency revisions

| Package | Revision |
| --- | --- |
| mathlib | `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` |
| plausible | `dfd06ebfe8d0e8fa7faba9cb5e5a2e74e7bd2805` |
| LeanSearchClient | `99657ad92e23804e279f77ea6dbdeebaa1317b98` |
| importGraph | `d768126816be17600904726ca7976b185786e6b9` |
| proofwidgets | `556caed0eadb7901e068131d1be208dd907d07a2` |
| aesop | `725ac8cd67acd70a7beaf47c3725e23484c1ef50` |
| Qq | `dea6a3361fa36d5a13f87333dc506ada582e025c` |
| batteries | `8da40b72fece29b7d3fe3d768bac4c8910ce9bee` |
| Cli | `91c18fa62838ad0ab7384c03c9684d99d306e1da` |

## Verification evidence and trust boundary

The validation input was the frozen PreRelease-v1 ZIP with SHA-256 `e9ea965e3ac8f5d8416072e706b62c499cab68b70b6a864bea1e1a26de3a8a4b`. This candidate has a different archive hash recorded in its external `.sha256` file. All 52 project modules, the downstream consumer and all shipped build configuration files are byte-identical to that input; see `verification/BUILD_IDENTITY.tsv`. No full rebuild was repeated for this documentation/licensing packaging step.

Historical R22/R28/R34/R40/R44 records describe earlier layouts and selected project-source rebuilds/kernel replay over pinned external artifacts. The new Windows fresh-checkout records validate the reorganized frozen package with the official upstream cache and compilation of project and consumer sources. A separate consumer process is not a separate human verifier.

The final theorem's observed axiom set is exactly `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx` or additional axiom was reported. See `verification/AXIOM_AUDIT.md`, the five records under `verification/clean-checkout/`, `verification/VERIFICATION_REPORT.md`, and `verification/REDACTION_REPORT.md`. Sanitized historical hashes still identify their original raw files, not rewritten public copies. Some historical links refer to omitted original archives/drivers and are not runnable from this package.

## Citation, attribution and license

Software author and maintainer: Jianchao Zhang. Preferred academic citation: Jianchao Zhang and Masahito Hayashi, *Complex Estimation and Low-Dimensional Exactness of the Nagaoka Bound*. `CITATION.cff` separates software and paper authors. No DOI, ORCID, publication status or release date is asserted. The proposed canonical repository URL is `https://github.com/ZHANGJianchao97/Complex-Estimation-Lean`, using the GitHub username confirmed by the author. Repository existence and publication are not asserted.

The author approved Apache-2.0 for the software. `LICENSE` is the verbatim official Apache License 2.0. Existing third-party ownership and attribution remain intact, including Physical Superintelligence PBC's notice in `NormalSpectrum.lean`; see `NOTICE`, `third-party/oqp/` and `verification/LICENSE_PROVENANCE.md`. Dependencies and papers retain their own rights. No license is granted here to the private manuscript, original research archives, or material outside the software author's authority. No blanket sole-ownership claim is made.

The package contains source, build configuration, documentation and selected sanitized evidence; no original research archives, raw manuscript, dependency caches, compiled objects, `.git` or unrelated work. Before publication, resolve any outstanding attribution/rights questions identified in the license audit and obtain explicit publication authorization.
