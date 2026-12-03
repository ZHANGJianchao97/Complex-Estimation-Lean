# Public evidence sanitization

Public copies only were sanitized. All frozen verification files and the five actual clean-checkout records were copied byte-for-byte into a separate private local evidence archive before editing. The frozen ZIP and original evidence directory remain unchanged.

Local absolute workspace prefixes were replaced by `[LOCAL_ROOT]`, preserving relative source/tool/cache roles. Machine-generated reconstruction suffixes in JSON were normalized. Private Library file identifiers became `[PRIVATE-LIBRARY-ID]`. Historical Markdown lines containing manuscript-specific discussion, version/line references or Library provenance were replaced by explicit redaction markers. The manuscript metadata object in the R44 JSON was replaced by a marker. `MANUSCRIPT_ALIGNMENT.md` was replaced by a public scope/review checklist; 

The five new records keep failures, interrupted source-only attempts, Schannel retry information, final successful commands, theorem signatures/axioms, pinned revisions and exit codes. Paths are symbolic in public copies and cannot be run literally. Historical proof graphs, source/object hash values and axiom results remain evidence of the original runs; any hash of a redacted historical file continues to refer to its raw bytes, not the rewritten public copy.

`REDACTIONS.json` records per-file transformations and raw/public hashes at the sanitization stage. `CHANGES.tsv` records final pre-release/current hashes for all changes, including later documentation replacements. `SOURCE_HASHES.sha256` is the final public inventory. Original raw evidence is excluded from the publication candidate.

The content review covers all bundled files, all historical reports/logs/JSON and all five new records. No credential, email address, user-home path or private service URL was detected. Known public dependency/source attribution URLs are retained. The formalized mathematics and Lean theorem signatures necessarily remain in source and build logs; these are software content intentionally retained, rather than raw manuscript text. No manuscript TeX/PDF is included. Historical references to Library describe prior provenance only; this task accessed no ChatGPT Library.

Privacy assessment is bounded by the available local records and pattern/content review, not a guarantee about unknown encoded data. Names in author/third-party attribution are intentionally public. The public canonical repository is https://github.com/ZHANGJianchao97/Complex-Estimation-Lean. No specific remaining secret or private URL was identified.
