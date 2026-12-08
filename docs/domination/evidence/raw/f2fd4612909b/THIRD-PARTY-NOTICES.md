# Third-party sources and attribution

The original finite carpet problem is attributed to Allan Bickle, OEIS A291775 (2024). The formal target in Challenge.lean and related definitions in Solution.lean and Geometry.lean follow the upstream statement in lefttosolve2/open-math-agents, statements/oeis-a291775.lean. Upstream code and Lean files are Apache-2.0; the retrieved licence text is in licenses/left-to-solve-Apache-2.0.txt. Upstream problem prose from OEIS and other sources is separately licensed; the manuscript paraphrases the mathematical statement and cites it, rather than copying the upstream problem text.

Upstream repository: https://github.com/lefttosolve2/open-math-agents . Original-case public proof: https://github.com/lefttosolve2/open-math-agents/pull/77207 . The original theorem is known; this source snapshot presents the research's separate extension proofs.

Lean and mathlib are external dependencies, not vendored source. Their upstream license texts are in licenses/. mathlib is pinned at fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Proof exports include referenced Lean/mathlib declarations and must retain applicable upstream attribution and license notices.

The original software and Lean sources are licensed under Apache-2.0 to the extent the author holds rights. The author approved Apache-2.0 for original code and Lean sources; third-party obligations remain separate; original article text is covered by the distinct CC BY 4.0 license in LICENSING.md.
