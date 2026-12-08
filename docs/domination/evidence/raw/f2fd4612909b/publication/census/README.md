# Finite strict-gap census — exact retained inputs

Scope: all free connected coarse polyominoes of sizes 1 through 8, up to D4. The retained exact row-DP run on 30 November 2026 enumerated 533 shapes, found no strict gap below 8 and exactly three gap classes at 8. This does not claim a classification at larger sizes.

From this directory run with Python 3.11+:

    python -B verification/LeafPortProof.py --exact-gap-census 8

The original recorded run used Python 3.14.10. The retained branch uses exact row DP, no SAT dependency in that branch. Other branches in the frozen scripts are outside this receipt and can require optional libraries. See [retained output](accepted-output.log) and [input hashes and scope](../verification-summary.json). Original sources preserved byte-for-byte, Apache-2.0 under the repository license. No new replay or independent reproduction is claimed.
