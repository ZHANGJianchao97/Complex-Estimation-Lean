# Dependency reproduction

The table compares the frozen revisions with locally observed Git HEADs. A Git check uses the local command git -C <checkout> rev-parse --verify HEAD. It does not invoke a remote.

| Package | Frozen revision | Root checkout HEAD | Downstream checkout HEAD |
| --- | --- | --- | --- |
| mathlib | `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` | `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` | `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` |
| aesop | `725ac8cd67acd70a7beaf47c3725e23484c1ef50` | `725ac8cd67acd70a7beaf47c3725e23484c1ef50` | `725ac8cd67acd70a7beaf47c3725e23484c1ef50` |
| batteries | `8da40b72fece29b7d3fe3d768bac4c8910ce9bee` | `8da40b72fece29b7d3fe3d768bac4c8910ce9bee` | `8da40b72fece29b7d3fe3d768bac4c8910ce9bee` |
| Cli | `91c18fa62838ad0ab7384c03c9684d99d306e1da` | `91c18fa62838ad0ab7384c03c9684d99d306e1da` | `91c18fa62838ad0ab7384c03c9684d99d306e1da` |
| importGraph | `d768126816be17600904726ca7976b185786e6b9` | `d768126816be17600904726ca7976b185786e6b9` | `d768126816be17600904726ca7976b185786e6b9` |
| LeanSearchClient | `99657ad92e23804e279f77ea6dbdeebaa1317b98` | `99657ad92e23804e279f77ea6dbdeebaa1317b98` | `99657ad92e23804e279f77ea6dbdeebaa1317b98` |
| plausible | `dfd06ebfe8d0e8fa7faba9cb5e5a2e74e7bd2805` | `dfd06ebfe8d0e8fa7faba9cb5e5a2e74e7bd2805` | `dfd06ebfe8d0e8fa7faba9cb5e5a2e74e7bd2805` |
| proofwidgets | `556caed0eadb7901e068131d1be208dd907d07a2` | `556caed0eadb7901e068131d1be208dd907d07a2` | `556caed0eadb7901e068131d1be208dd907d07a2` |
| Qq | `dea6a3361fa36d5a13f87333dc506ada582e025c` | `dea6a3361fa36d5a13f87333dc506ada582e025c` | `dea6a3361fa36d5a13f87333dc506ada582e025c` |

Root manifest byte-for-byte unchanged and all nine configured revisions match the frozen audit: True.
All nine root Git HEADs match: True.
Downstream generated manifest has the same nine Git revisions: True.
All nine downstream Git HEADs match: True.

Downstream manifest parent record: [{"type": "path", "scope": "", "name": "complexEstimation", "manifestFile": "lake-manifest.json", "inherited": false, "dir": "..", "configFile": "lakefile.lean"}]

Frozen manifest SHA-256: 13f908c6dc4a8f55b80fd2f7e604c6f739a8d443fac529cac98a05f25875eae2.
Root manifest after testing SHA-256: 13f908c6dc4a8f55b80fd2f7e604c6f739a8d443fac529cac98a05f25875eae2.
Downstream generated manifest SHA-256: f544e481211b3e3ce5b20beac6ca29f1194a94b2c5f4723e6d2a62dab1558383.

## Tool versions

Lean (version 4.24.0, x86_64-w64-windows-gnu, commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b, Release)
Lake version 5.0.0-src+797c613 (Lean version 4.24.0)
git version 2.53.0.windows.1

Compiler distribution: lean-4.24.0-windows.zip, SHA-256 c2fcf1cba1089e526e184de2a6f6763a6e15596a2991f096dfacd4a6e3ce2cdd. It matched the stored release digest and unpacked into the new test directory.

The original release working directory, historical package checkouts and historical build artefacts were not used. The test used a newly unpacked compiler distribution and fresh Lake directories. Lake materialized the pinned Git sources. The Mathlib cache commands used the official upstream cache, in a fresh cache directory, to accelerate the dependencies. The project and consumer were built from the packaged Lean sources. Both source-only attempts were intentionally stopped while preparing the official cache. The first cache attempt retrieved 2,784 of 2,785 archives and exited after a transient Windows Schannel transfer error. The original output, exits and cache retry are preserved.
