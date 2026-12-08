# Formal target dependency index

Exact accepted export projection for the 17 configured targets of v3. This is not a new verification run, a statement of independent review, or a full native Lean/Verso binding. The known Sierpinski-carpet result is included as a baseline. Each target has its own hypotheses; the original paper has 11 theorems, not 17.

[Machine-readable dependency index](formal-dependency-index.json) · [Formal statement index](FORMAL-STATEMENT-INDEX.md) · [Canonical paper](unified/article.pdf)

| Exact declaration | Statement references | Body references | Transitive axiom declarations |
|---|---:|---:|---|
| [M11ConnectedFrame.main](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionConnectedFrame.lean#L9-L16) | 39 | 6 | Classical.choice, Quot.sound, propext |
| [M11CountSpec.main](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionCount.lean#L14-L21) | 36 | 27 | Classical.choice, Quot.sound, propext |
| [M11FrameSpec.main](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionFrameGap.lean#L12-L18) | 17 | 1 | Classical.choice, Quot.sound, propext |
| [M11FSpec.main](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionFrontier.lean#L17-L32) | 42 | 49 | Classical.choice, Quot.sound, propext |
| [M11GSpec.main](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionGeneral.lean#L21-L34) | 43 | 35 | Classical.choice, Quot.sound, propext |
| [M11KingSpec.main](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionKing.lean#L18-L29) | 43 | 55 | Classical.choice, Quot.sound, propext |
| [M11FamilySpec.main](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionMaskFamily.lean#L28-L33) | 12 | 21 | Classical.choice, Quot.sound, propext |
| [M11GapCountSpec.main](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionMaskGapCount.lean#L17-L35) | 22 | 66 | Classical.choice, Quot.sound, propext |
| [M11GapSpec.main](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionMaskGap.lean#L12-L20) | 16 | 26 | Classical.choice, Quot.sound, propext |
| [M11TransferSpec.main](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionMaskTransfer.lean#L27-L52) | 35 | 98 | Classical.choice, Quot.sound, propext |
| [M11MaskSpec.main](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionMask.lean#L37-L52) | 47 | 36 | Classical.choice, Quot.sound, propext |
| [M11RectSpec.main](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionRect.lean#L11-L19) | 38 | 27 | Classical.choice, Quot.sound, propext |
| [M11ResidualSpec.main](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionResidual.lean#L48-L66) | 45 | 51 | Classical.choice, Quot.sound, propext |
| [M11StripSpecE.main](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionStripE.lean#L24-L28) | 18 | 20 | Classical.choice, Quot.sound, propext |
| [M11StripSpecG.main](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionStripG.lean#L25-L48) | 31 | 80 | Classical.choice, Quot.sound, propext |
| [M11StripSpecG4.main](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/SolutionStripG4.lean#L23-L26) | 16 | 9 | Classical.choice, Quot.sound, propext |
| [OMA.S_oeis_a291775.main](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/d16d6d9aad2aff3b7ff8428931f9342cad479f81/Solution.lean#L53-L61) | 20 | 24 | Classical.choice, Quot.sound, propext |

Counts describe references recorded in the accepted export; they are not a complexity metric. The complete lists of references and their exact source/export identities are in the JSON file.
