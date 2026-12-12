# Exact formal statements and verification scope

Write B for the coarse-mask size, gamma and i for minimum dominating and independent dominating cardinality, and c_o and c_i for their separate optimum multiplicities. The table maps exact formal declarations to mathematical results and supporting lemmas.

| Exact declaration in ChallengeAll | Plain-language mathematical content |
|---|---|
| [OMA.S_oeis_a291775.main](../Solution.lean#L53-L61) | Known carpet baseline: both minima are 2*8^(n-1)+2 for n>=2. |
| [PerforatedGridProofGSpec.main](../SolutionGeneral.lean#L21-L34) | Complete framed mask, w,h>=3, a blocked inward diagonal cell in each opposite-corner pair, and exactly two monotone extrema in one diagonal orientation: both minima are 2B+2. |
| [PerforatedGridProofFSpec.main](../SolutionFrontier.lean#L17-L32) | Elongated complete frame (w+1<h or h+1<w): ordinary minimum at least 2B+2; exactly that with an independent witness when the stated source-plus-sink count is two. |
| [PerforatedGridProofRectSpec.main](../SolutionRect.lean#L11-L19) | Full rectangle w,h>=3: both minima 2wh+1 if abs(w-h)<=1, else 2wh+2. |
| [PerforatedGridProofMaskSpec.main](../SolutionMask.lean#L37-L52) | Complete frame with unique source and sink in both diagonal orientations: both minima 2B+1 iff one of the four normalized staircase thresholds succeeds, else 2B+2. |
| [PerforatedGridProofCountSpec.main](../SolutionCount.lean#L14-L21) | Number of independent dominating subsets of size 2wh+1: 4(w+h-3) on squares, 2(w+h-3) on adjacent dimensions, zero otherwise, for full rectangles w,h>=3. The zero case is not the true optimum multiplicity of elongated rectangles. |
| [PerforatedGridProofResidualSpec.main](../SolutionResidual.lean#L48-L66) | With complete frame w,h>=3: a feasible good orientation gives exact 2B+1; no raw feasible orientation and at least one good orientation give exact 2B+2; an interior block without north/west/east neighbors forces the lower bound 2B+2. |
| [PerforatedGridProofTransferSpec.main](../SolutionMaskTransfer.lean#L27-L52) | For any finite mask inside the stated nonnegative box with h>0, the exact executable row algorithm returns the minimum and number of minimizing vertex subsets in either domination mode. No polynomial-time claim for varying width. |
| [PerforatedGridProofGapSpec.main](../SolutionMaskGap.lean#L12-L20) | Specified eight-block example: ordinary witness of size at most 19 and every independent dominating subset has size at least 20. |
| [PerforatedGridProofGapCountSpec.main](../SolutionMaskGapCount.lean#L17-L35) | Same eight-block example: (gamma,c_o)=(19,147), (i,c_i)=(20,3834). |
| [PerforatedGridProofFamilySpec.main](../SolutionMaskFamily.lean#L28-L33) | Separated translated copies of that example have exact minima 19n and 20n. |
| [PerforatedGridProofFrameSpec.main](../SolutionFrameGap.lean#L12-L18) | Specified complete framed 7-by-8 mask of 35 blocks: gamma=74, i=75. |
| [PerforatedGridProofConnectedFrame.main](../SolutionConnectedFrame.lean#L9-L16) | For n>=1, a connected complete framed mask of coarse width 11, height 10n+2 and 56n+22 blocks has gamma<=116n+46 and i>=117n+44-floor(n/2). The gap is at least ceil(n/2)-2; these bounds are not claims of exact minima. |
| [PerforatedGridProofStripSpecE.main](../SolutionStripE.lean#L24-L28) | Full coarse width 3: ordinary minimum 6h+2 and count 7098 for h>=9; independent minimum 6h+2 and count 1152 for h>=6. |
| [PerforatedGridProofStripSpecG.main](../SolutionStripG.lean#L25-L48) | Width 1: minimum 2h+2, ordinary count 98 and independent count 18 for h>=4. Width 2: minimum 4h+2, ordinary count 992 for h>=7, independent count 128 for h>=5. Width 4: at least 2^floor((h-8)/3) ordinary dominating sets of size 8h+2 for h>=8; the rectangle theorem supplies optimality. |
| [PerforatedGridProofStripSpecG4.main](../SolutionStripG4.lean#L23-L26) | Full coarse width 4: independent minimum 8h+2, count 4608 for h>=7. |
| [PerforatedGridProofKingSpec.main](../SolutionKing.lean#L18-L29) | Three-column periodic king graph of height 3h with central vertex deleted from each triple, h>=1: both minima h+1, exactly max(2,h) minima, every ordinary minimum independent. |

The general port identity and constructive bounds support these theorems; auxiliary finite censuses and stronger analytic corollaries are not additional independently compared declarations. The arbitrary-mask algorithm is an exact recurrence, not a closed-form classification.

## Paper theorem to formal evidence

The original carpet formula is a known baseline, not a new paper theorem. The following table distinguishes whole theorem statements, scoped formal targets, and supporting evidence. A link denotes correspondence to a checked declaration, not a complete kernel dependency graph.

| Paper theorem | Corresponding targets | Scope |
|---|---|---|
| [Theorem 1 (p. 6)](unified/article.pdf#page=6) | Analytic proof in article | Analytic port-incidence and constructive bounds; supporting Lean lemmas exist, no separate configured target for the entire theorem. |
| [Theorem 2 (p. 6)](unified/article.pdf#page=6) | [PerforatedGridProofGSpec.main](../SolutionGeneral.lean#L21-L34); [PerforatedGridProofFSpec.main](../SolutionFrontier.lean#L17-L32); [PerforatedGridProofResidualSpec.main](../SolutionResidual.lean#L48-L66) | Formal targets cover specified frame hypotheses, elongation and residual cases; not an assertion that the whole combined paper theorem is a single compared declaration. |
| [Theorem 3 (p. 7)](unified/article.pdf#page=7) | [PerforatedGridProofMaskSpec.main](../SolutionMask.lean#L37-L52) | Exact under unique diagonal extrema. |
| [Theorem 4 (p. 9)](unified/article.pdf#page=9) | [PerforatedGridProofRectSpec.main](../SolutionRect.lean#L11-L19) | Exact full rectangles; formal k uses H.card under full-box hypotheses. |
| [Theorem 5 (p. 10)](unified/article.pdf#page=10) | [PerforatedGridProofTransferSpec.main](../SolutionMaskTransfer.lean#L27-L52) | Exact arbitrary finite mask recurrence. |
| [Theorem 6 (p. 12)](unified/article.pdf#page=12) | [PerforatedGridProofConnectedFrame.main](../SolutionConnectedFrame.lean#L9-L16) | Connected family is the main target; other targets are related distinct finite/separated/frame results, not asserted proof dependencies. |
| [Theorem 7 (p. 14)](unified/article.pdf#page=14) | [PerforatedGridProofCountSpec.main](../SolutionCount.lean#L14-L21); [PerforatedGridProofRectSpec.main](../SolutionRect.lean#L11-L19) | Count target counts sets of size 2B+1; rectangle target supplies optimality in near-square cases. |
| [Theorem 8 (p. 16)](unified/article.pdf#page=16) | [PerforatedGridProofStripSpecE.main](../SolutionStripE.lean#L24-L28) | Exact counts on the stated domains. |
| [Theorem 9 (p. 16)](unified/article.pdf#page=16) | [PerforatedGridProofStripSpecG.main](../SolutionStripG.lean#L25-L48); [PerforatedGridProofStripSpecG4.main](../SolutionStripG4.lean#L23-L26) | Widths one, two, four with stated modes. |
| [Theorem 10 (p. 16)](unified/article.pdf#page=16) | [PerforatedGridProofStripSpecG.main](../SolutionStripG.lean#L25-L48); [PerforatedGridProofRectSpec.main](../SolutionRect.lean#L11-L19) | Growth target counts sets of specified size; rectangle target supplies optimality. |
| [Theorem 11 (p. 17)](unified/article.pdf#page=17) | [PerforatedGridProofKingSpec.main](../SolutionKing.lean#L18-L29) | Separate periodic Chebyshev adjacency model. |

Related auxiliary examples/families (not additional independently claimed paper theorems): [PerforatedGridProofFamilySpec.main](../SolutionMaskFamily.lean#L28-L33), [PerforatedGridProofFrameSpec.main](../SolutionFrameGap.lean#L12-L18), [PerforatedGridProofGapCountSpec.main](../SolutionMaskGapCount.lean#L17-L35), [PerforatedGridProofGapSpec.main](../SolutionMaskGap.lean#L12-L20).
