# Dependency audit

Lean toolchain: leanprover/lean4:v4.24.0. The table gives the locked revisions.

| Package | Exact revision |
|---|---|
| mathlib | f897ebcf72cd16f89ab4577d0c826cd14afaafc7 |
| aesop | 725ac8cd67acd70a7beaf47c3725e23484c1ef50 |
| batteries | 8da40b72fece29b7d3fe3d768bac4c8910ce9bee |
| Cli | 91c18fa62838ad0ab7384c03c9684d99d306e1da |
| importGraph | d768126816be17600904726ca7976b185786e6b9 |
| LeanSearchClient | 99657ad92e23804e279f77ea6dbdeebaa1317b98 |
| plausible | dfd06ebfe8d0e8fa7faba9cb5e5a2e74e7bd2805 |
| proofwidgets | 556caed0eadb7901e068131d1be208dd907d07a2 |
| Qq | dea6a3361fa36d5a13f87333dc506ada582e025c |

The revision set agrees with the R22 pin file, the R28 verification record, and the local R22 dependency status. The eight package revisions also agree with the R22 Lake manifest and Mathlib’s own manifest. Mathlib’s local HEAD agrees with the recorded revision. The original R28 and R44 Lake files delegated to local verification drivers and their Lake manifests had empty package lists. The active manifest retains the inherited R22 package records and replaces its local Mathlib path with the same exact Git revision.

Theorem41 reaches 52 project modules through 65 project import edges. It directly or transitively references 27 distinct explicit Mathlib imports across those project modules. Each named Mathlib file exists in the local pinned source tree. The implicit Lean prelude comes from the pinned toolchain. The graph excludes Mathlib’s internal import graph, the Lake files, and the downstream consumer.

All 52 source hashes agree with the respective archival source inventories and the matching live files. The R22 archive hash agrees with the historical R44 report. The verification manifests for R28, R34 and R40 match the hashes referenced downstream. The original and renamed graphs have identical edges after translating module names. Reversing the import renames restores every original source byte.

No build or dependency fetch was run for this audit.

## Packaging status update

The preceding describes the historical static audit only. The later Windows fresh-checkout records under `clean-checkout/` record matching root/downstream dependency revisions and successful builds using official upstream cache artifacts. See README for current build instructions.
