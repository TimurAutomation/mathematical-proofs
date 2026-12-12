# Domination — theorem and proof index

Article: [full PDF](unified/article.pdf) · [TeX](unified/article.tex) · [full Russian translation](ru/article.ru.pdf).
English TeX SHA-256: 37f287301330e8122471360bebec7b521418b84e9ab1c45847f60332dbff1bd6. English PDF SHA-256: b41e459a2d24d1d91e84c118f6ab506cb84597e30b7d02e2872ed26f5061d5e8.
For the previous publication see [v3](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/tag/v3-manuscript-20261208). Version 4, 12 December 2026; [concept DOI](https://doi.org/10.5281/zenodo.24699662). DOI: [10.5281/zenodo.25085095](https://doi.org/10.5281/zenodo.25085095). The current proof is the normalized verified source accompanying version 4.

| Theorem | Current local text | Required proof bridge and local reproducibility evidence | Exact formal correspondence |
|---|---|---|---|
| 1. General bounds | [EN p.6](unified/article.pdf#page=6) · [RU p.7](ru/article.ru.pdf#page=7); TeX L217–222 | Section 3: incidence and diagonal upper bound. | Analytic; no whole-theorem configured target. |
| 2. Complete frames | [EN p.6](unified/article.pdf#page=6) · [RU p.7](ru/article.ru.pdf#page=7); TeX L230–230 | Section 3: boundary budget and rigidity. | [General domination bounds](../SolutionGeneral.lean) L21–34 ([proof](../SolutionGeneral.lean#L21-L34)); [Frontier bounds](../SolutionFrontier.lean) L17–32 ([proof](../SolutionFrontier.lean#L17-L32)); [Residual rigidity](../SolutionResidual.lean) L48–66 ([proof](../SolutionResidual.lean#L48-L66)) |
| 3. Staircase recognition | [EN p.7](unified/article.pdf#page=7) · [RU p.9](ru/article.ru.pdf#page=9); TeX L259–261 | Section 3; §4.3 support conditions; §5.1 counterexample. | [Staircase recognition](../SolutionMask.lean) L37–52 ([proof](../SolutionMask.lean#L37-L52)) |
| 4. Exact rectangles | [EN p.9](unified/article.pdf#page=9) · [RU p.10](ru/article.ru.pdf#page=10); TeX L480–485 | Theorem 3 and §4.3; support interval [1,L−2]. | [Rectangle formula](../SolutionRect.lean) L11–19 ([proof](../SolutionRect.lean#L11-L19)); [Staircase recognition](../SolutionMask.lean) L37–52 ([proof](../SolutionMask.lean#L37-L52)) |
| 5. Exact row transfer | [EN p.10](unified/article.pdf#page=10) · [RU p.12](ru/article.ru.pdf#page=12); TeX L505–507 | Section 3: row sequence bijection, terminal filter. [Executable recurrence](reader-replay.py) L51–68. | [Exact row transfer](../SolutionMaskTransfer.lean) L27–52 ([proof](../SolutionMaskTransfer.lean#L27-L52)) |
| 6. Connected fixed-width separation | [EN p.12](unified/article.pdf#page=12) · [RU p.15](ru/article.ru.pdf#page=15); TeX L555–562 | §5.4: finite premise; appendix A: witnesses; relaxed case 2, not case 1. [RUP checker](reader-rup.py), [three cases](reader-rup-certificates.json). | [Connected fixed-width separation](../SolutionConnectedFrame.lean) L9–16 ([proof](../SolutionConnectedFrame.lean#L9-L16)) |
| 7. Near-square counts | [EN p.14](unified/article.pdf#page=14) · [RU p.17](ru/article.ru.pdf#page=17); TeX L732–734 | Theorems 3–4; parity and switch uniqueness §6. | [Near-square enumeration](../SolutionCount.lean) L14–21 ([proof](../SolutionCount.lean#L14-L21)); [Rectangle formula](../SolutionRect.lean) L11–19 ([proof](../SolutionRect.lean#L11-L19)) |
| 8. Width-three stabilization | [EN p.16](unified/article.pdf#page=16) · [RU p.19](ru/article.ru.pdf#page=19); TeX L768–779 | Section 3: full continuation vector; independent h=6 separately. [Normalized transfer](reader-replay.py) L58–68. [Exact vector/base checks](reader-replay.py) L116–124. | [Width-three stabilization](../SolutionStripE.lean) L24–28 ([proof](../SolutionStripE.lean#L24-L28)) |
| 9. Other narrow-strip counts | [EN p.16](unified/article.pdf#page=16) · [RU p.19](ru/article.ru.pdf#page=19); TeX L788–802 | Section 3: full continuation vector; width 4 independent h=7 separately. [Normalized transfer](reader-replay.py) L58–68. [Exact vector/base checks](reader-replay.py) L116–124. | [Narrow-strip counts](../SolutionStripG.lean) L25–48 ([proof](../SolutionStripG.lean#L25-L48)); [Width-four counts](../SolutionStripG4.lean) L23–26 ([proof](../SolutionStripG4.lean#L23-L26)) |
| 10. Width-four growth | [EN p.16](unified/article.pdf#page=16) · [RU p.19](ru/article.ru.pdf#page=19); TeX L810–810 | Theorem 4; appendix B: row words, binary distinction. [Row-word checks](reader-replay.py) L81–106. | [Narrow-strip counts](../SolutionStripG.lean) L25–48 ([proof](../SolutionStripG.lean#L25-L48)); [Rectangle formula](../SolutionRect.lean) L11–19 ([proof](../SolutionRect.lean#L11-L19)) |
| 11. Periodic king graph | [EN p.17](unified/article.pdf#page=17) · [RU p.21](ru/article.ru.pdf#page=21); TeX L865–872 | Separate king graph definition and proof §8. | [Periodic king graph](../SolutionKing.lean) L18–29 ([proof](../SolutionKing.lean#L18-L29)) |

Auxiliary exact correspondences (not additional paper theorems):

- Known carpet baseline, not a new paper theorem: [OMA.S_oeis_a291775.main](../Solution.lean) L53–61 ([proof](../Solution.lean#L53-L61)).
- Eight-block ordinary upper / independent lower: [Eight-block bounds](../SolutionMaskGap.lean) L12–20 ([proof](../SolutionMaskGap.lean#L12-L20)).
- Eight-block exact minima and counts: [Eight-block minima and counts](../SolutionMaskGapCount.lean) L17–35 ([proof](../SolutionMaskGapCount.lean#L17-L35)).
- Disjoint translated copies, distinct from connected family: [Disjoint-copy family](../SolutionMaskFamily.lean) L28–33 ([proof](../SolutionMaskFamily.lean#L28-L33)).
- Exact 35-block full-frame minima; relaxed-interface proof remains the separate case 2: [Full-frame minima](../SolutionFrameGap.lean) L12–18 ([proof](../SolutionFrameGap.lean#L12-L18)).

Other evidence: [known carpet baseline, exact formal statement](../Solution.lean) L53–61 (not a new paper theorem); [eight-block and framed finite examples](reader-replay.py), [census](census/README.md) (533 finite shapes, not unbounded classification), [verification scope](VERIFICATION-SUPPLEMENT.md). Exact target names and full supporting closure remain in [accepted formal scope](FORMAL-STATEMENT-INDEX.md), whose exact statement scopes are retained; its current page projection is updated.
 
Language summaries (not separate articles): [en](readers/README.en.md) · [ru](readers/README.ru.md) · [es](readers/README.es.md) · [ja](readers/README.ja.md) · [zh-Hans](readers/README.zh-Hans.md) · [zh-Hant](readers/README.zh-Hant.md).

## Version history

This is one consolidated mathematical article. The existing Zenodo record [version 1.1](https://doi.org/10.5281/zenodo.24774415) is its earlier, narrower counting version. Version v3 belongs to the same Zenodo concept. The [GitHub v3 release](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/tag/v3) preserves the immutable formal source snapshot. The current revised manuscript has reserved DOI [10.5281/zenodo.24794960](https://doi.org/10.5281/zenodo.24794960); it is not yet a registered publication.

The original carpet problem is [OEIS A291775](https://oeis.org/A291775). The original formula is a known result.
