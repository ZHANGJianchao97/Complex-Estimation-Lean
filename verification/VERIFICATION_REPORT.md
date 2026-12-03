# Verification evidence for public v1.0.1

v1.0.0 is the initial public release. v1.0.1 changes documentation and publication metadata only. All 58 build-relevant files are byte-identical to the previously tested v1.0.0 release; no new Lean build was performed.

The frozen validation input SHA-256 is `e9ea965e3ac8f5d8416072e706b62c499cab68b70b6a864bea1e1a26de3a8a4b`. It was checked before extraction and again after packaging. The v1.0.1 source archive identity is reported separately in its external checksum file.

## Historical verification

The selected R22/R28/R34/R40/R44 reports, logs and machine-readable receipts describe the original source layouts. R44 records 498 reachable project declarations, 168 continuation declarations replayed over its certified base and 13 audited declarations. Earlier project reconstructions used pinned external artifacts. They do not establish a complete upstream source-only rebuild. Historical references to independent consumers mean separate compilation/import contexts, not separate human verification. Some historical links point to deliberately omitted original archives or drivers.

## Windows fresh checkout of the frozen reorganized package

The five actual evidence records under `clean-checkout/` record successful final root and downstream builds, matching all nine pinned Git revisions, unchanged root manifest, all 52 compiled project modules, successful consumer compilation and a corrected signature/axiom harness exiting 0. The theorem axiom set is `propext`, `Classical.choice`, `Quot.sound`. Failed/interrupted attempts and Schannel cache retries remain visible. The project and consumer were compiled from packaged sources using official upstream Mathlib cache artifacts. This is not a complete upstream source-only rebuild and does not add a separate human verifier.

## Final packaging checks

`BUILD_IDENTITY.tsv` compares every shipped build-relevant file against the frozen input. All are byte-identical, so no full rebuild was repeated. `SOURCE_HASHES.sha256` lists current public files except itself, using package-root relative paths. `PROVENANCE_LICENSE_CHECK.json` verifies every source provenance row against the actual original local archive member. `REDACTION_REPORT.md`, `REDACTIONS.json`, and `PUBLIC_EVIDENCE_AUDIT.json` document public-copy changes and content review. Raw evidence is preserved separately in a private local archive, excluded from the public releases.

The author has confirmed that the Lean formalization of Theorem 4.1 is consistent with the corresponding theorem in the manuscript.

The public canonical repository is https://github.com/ZHANGJianchao97/Complex-Estimation-Lean. The successful v1.0.0 clean-checkout and downstream verification results remain applicable to the unchanged build-relevant files in v1.0.1.
