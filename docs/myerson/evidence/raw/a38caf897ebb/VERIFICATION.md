## Normalized proof — 11 December 2026

Version 4 (12 December 2026). Concept DOI: [10.5281/zenodo.24794301](https://doi.org/10.5281/zenodo.24794301); previous published version: [10.5281/zenodo.24794302](https://doi.org/10.5281/zenodo.24794302). DOI: [10.5281/zenodo.25085193](https://doi.org/10.5281/zenodo.25085193). No mathematical statement changed.

FULL_VERIFICATION_PASS: 142/142 locked Lean sources; 1 configured formal target(s); three Comparator outcomes (positive accepted, wrong statement and admitted proof rejected). The existing stock and NanoDa acceptance is reused without a new replay. The challenge/control holes are intentional and are not dependencies of the proved entry point.

- Proof: [ExactSupportSolution.lean](ExactSupportSolution.lean)
- Independent specification: [ExactSupportChallenge.lean](ExactSupportChallenge.lean)
- Configuration: [verification/comparator-exact-support.json](verification/comparator-exact-support.json)
- [Exact source lock](source-lock.json)
- [Verification receipt and export manifest](verification-summary.json)
- Companion archive: Myerson-Proof-Exports-v4.zip (SHA-256 28b0abfea03b50750add970210881908cfbf987be219fbca647b974adef196b5).

Publication metadata updated for version 4; the exact accepted Lean source lock and Comparator configurations remain unchanged. Historical independent-kernel and dependency-graph results are not newly claimed for this packet.

## Reproduction

Use the pinned Lean and Mathlib environment and the positive Comparator configuration above. The separate export archive contains the exact accepted exports, both negative controls and their index. No new replay is asserted here. For the historical proof snapshot see https://github.com/TimurAutomation/myerson-permutation-matrix-support/tree/b1d1a4f1acd0dc540c913b27926575a30f75965c.
