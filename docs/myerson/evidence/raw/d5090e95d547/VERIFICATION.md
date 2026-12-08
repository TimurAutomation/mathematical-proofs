# Reproducing the accepted formal theorem

The target is `Myerson.exact_support` in [ExactSupportSolutionDev.lean](ExactSupportSolutionDev.lean). It gives both the universal upper bound and the existential attaining lower bound over `ZMod 3`, with distinct permutations and nonzero coefficients. The independently stated [challenge](ExactSupportChallengeDev.lean) and [negative control](ExactSupportNegativeDev.lean) contain deliberate statement placeholders, not proof dependencies. Do not build these as the solution.

Lean 4.36.0; mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. With elan and Lake installed, run in this directory:

```sh
lake exe cache get
lake build ExactSupportSolutionDev
```

The solution includes `#print axioms Myerson.exact_support`. The accepted axiom set is `propext`, `Classical.choice`, `Quot.sound`.

For the existing checkpointed source-only replay, use Linux/WSL with Python 3.11 or newer, the exact mathlib checkout, Lean and the Comparator/leanexport toolchain installed. The immutable verification record linked below gives the accepted toolchain evidence. A new-machine setup of the additional kernels has not been tested for this revision. The replay verifies the lock, imports, mathlib revision and Lean version before compilation. In a separate build directory:

```sh
python3 replay.py /path/to/mathlib exact-support --out /path/to/new-build --verify
```

Resume only that same checkpoint by appending `--resume`. The Comparator configurations are in [verification/](verification/). Reproduction results: on 1 December 2026 the stock Lean kernel, Comparator and NanoDa accepted the exact theorem; the stronger false statement was rejected. On 2 December the source-only replay completed all 141 modules, and both accepted exports were byte-identical to their originals. Con-Leche, Con-Ron and Lean4Lean each returned exit code zero on that solution export. The 139-module solution closure is unchanged. The two other modules are statement controls. No new kernel run is claimed for this manuscript revision.

The separate companion attachment (not nested inside this source ZIP) `Myerson-Proof-Exports.zip` contains the exact challenge and solution exports; its SHA-256 and the member hashes are in [verification-summary.json](verification-summary.json). Verify those hashes before using the exported proof. The full accepted evidence is also described in the [immutable published verification record](https://github.com/TimurAutomation/myerson-permutation-matrix-support/blob/b1d1a4f1acd0dc540c913b27926575a30f75965c/VERIFICATION.md).

The selected [article](Article.en.pdf) and [supplement](Supplement.en.pdf) are distinct from the accepted Lean theorem. Their exact identities are in verification-summary.json. The classical exposition has been reviewed on the author side and built locally; this is not an independent referee report. The finite arithmetic table in the supplement is checked separately by `python3 verify-small-cuts.py supplement.tex`.

No native reader, graph renderer or precompiled proof object is needed for either the manuscript or the source replay.
