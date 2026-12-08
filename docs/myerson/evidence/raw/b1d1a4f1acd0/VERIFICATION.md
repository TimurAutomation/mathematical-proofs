# Verification of the exact theorem

The formal result `Myerson.exact_support` was accepted on 1 December 2026 by the default Lean kernel, Comparator and NanoDa. The altered, stronger negative statement was rejected. The complete solution closure uses only propext, Classical.choice and Quot.sound; independent challenge and negative-control statement files are not proof dependencies.

On 2 December 2026 a fresh source-only replay completed all 141 modules, and both regenerated theorem exports matched the accepted exports byte for byte. Con-Leche, Con-Ron and Lean4Lean each returned exit code 0 on the same solution export. These are formal verification results, not journal acceptance or evidence of priority.

| Item | SHA-256 |
| --- | --- |
| Challenge export | 314da8a3a79f74172b432d80f03578334e779a3c530eacd9c0ec4b7c174ffd4f |
| Solution export | f75b9bba04e92f6df9b88ec3d2b446da0173dbc39e7f185ffda127ee2ba3b165 |
| Negative control export | ecaa7d1b482e97b0a14ae891703d94d7319caa85b19827cb3055c65ee0981591 |
| Source lock | 0cfff654856aa477dcfd7226689d25697e44e3d63e2cecc1ccccf66ef2ae7974 |
| Lake manifest | a5591753c96f647d4ba81cd644e0121459dad002265783c0cf8016e3686bd320 |

Lean 4.36.0; mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. On 3 December the release candidate copied and rehashed all 141 locked source files without changes. This reused accepted evidence and did not execute a second fresh kernel replay. The 139-module solution closure is unchanged. The article has been independently rebuilt from the TeX source with matching text, all page renders and URI annotations. Its new mathematical exposition is separate from the frozen formal proof.
