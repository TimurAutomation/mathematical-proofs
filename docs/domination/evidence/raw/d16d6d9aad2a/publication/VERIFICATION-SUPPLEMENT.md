# Verification supplement — 2 December 2026

This supplement describes a distinct, unified module port of the main formal statements. It is not a replay of the exact v1.0.0 release export; the published source and older verification receipts remain preserved. The original carpet result is a known baseline. The independently formalized principal statements, analytic corollaries and finite censuses remain distinct. No human peer review or Palomar registration is claimed.

- Lean 4.36.0; mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
- Original project clean source reproduction: 386/386. Unified frozen source closure: 369 modules.
- Challenge SHA-256: a5045d88b4b0be2b0585de41659318d037665004b5aa9c25631df4ef80f4d97a
- Solution SHA-256: 7e50cda2c3ffe5d5c95749d2f1c1779290bbeecc34eea06d85e1f77c0ae2654f
- Configuration SHA-256: ffc3db7f841d5dc3c5e046208652be1ff48c4f947457ec5b0a521a53da816014
- Permitted axioms: propext, Quot.sound, Classical.choice

| Method | Result on the frozen port |
|---|---|
| Comparator (NanoDa and stock Lean) | Accepted all 17 configured targets; inner exit zero; later outer receipt-read error |
| Con-Leche | Verified, 150582 accepted declarations |
| Con-Ron | Verified, 150586 accepted declarations; native engine commit 88739d4e24951e72d7447b83ac4d79c6cd643dd8 |
| Lean4Lean | 150583 checked declarations; exit zero |

Declaration counters differ by engine conventions; they do not count distinct research theorems. Exact internal execution records retained by the maintainer.

## Exact target names

- M11ConnectedFrame.main
- M11CountSpec.main
- M11FrameSpec.main
- M11FSpec.main
- M11GSpec.main
- M11KingSpec.main
- M11FamilySpec.main
- M11GapCountSpec.main
- M11GapSpec.main
- M11TransferSpec.main
- M11MaskSpec.main
- M11RectSpec.main
- M11ResidualSpec.main
- M11StripSpecE.main
- M11StripSpecG.main
- M11StripSpecG4.main
- OMA.S_oeis_a291775.main

Original public release: https://github.com/TimurAutomation/domination-in-perforated-grids/releases/tag/v1.0.0
