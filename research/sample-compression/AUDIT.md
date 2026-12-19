# Source and proof audit

**14 December 2026.** Written proof checked by its author, without independent review, refereeing or formal verification. The [argument](PROOF.md) has no computational dependency.

## Scope and attribution

[ProofAtlas 218](https://www.proofatlas.ai/open-problems/#problem-sample-compression-conjecture-linear-size-in-vc-dimension), edition 36, status correction 5, asks about the total size of the message for every finite realizable sample of every finite-dimensional binary class. See [Floyd and Warmuth, Section 9.1](https://mwarmuth.bitbucket.io/pubs/J30.pdf) and the [modern statement](https://arxiv.org/html/2410.13012v1). Here a probe is a retained input. We allow auxiliary bits but count them toward message size.

The reduction from pointwise error to voting follows [Moran and Yehudayoff](https://arxiv.org/abs/1503.06960). The ordered pool is from [Cai et al., Sections 1.1 and 2](https://arxiv.org/html/2611.25011v1). Their near-quadratic scheme and the quadratic schemes reported by [Wentao Huang and Guantong Lu](https://doi.org/10.5281/zenodo.25174014) and [Yichen Huang](https://github.com/yichenhuang/VC) can specify a vote without transmitting the individual voters. [Chernikov](https://arxiv.org/abs/2611.40502) considers proper compression. We determine how small the support can be if one allows any bounded probe budget and requires first representatives. Our lower bound permits arbitrary real weights. It does not force a long message.

[Matoušek, Theorem 2](https://doi.org/10.1007/s00454-003-2859-z) obtains fractional Helly order $k$ from dual shatter growth $o(n^k)$. The dual VC bound alone gives order $2^{d+1}$ for primal dimension $d$. More precise dual growth results include [Keevash, Leader, Long and Wagner](https://arxiv.org/abs/1911.00487) and [Džavoronok, Reizin and Šošovička](https://arxiv.org/abs/2607.17355). In particular the order four for dimension two already follows from the cubic bound. The weighted intersection proof works in every dimension. It only has to force the complementary pairs of membership patterns on the selected witnesses, with no claim about the full dual shatter growth exponent.

## Points checked

- All draws use the same law with replacement. The repeated squaring conditions on the other positions, including both copies of any position already doubled. For the union bound each witness uses only the selected transversal. Conditioning it on global success could destroy the required independence.
- Repetitions in the random list are allowed. If a repeated set prevented all patterns from appearing, simultaneous success with no extra incidences would be impossible. The counting argument converting to distinct indices works also at family size $r$.
- The two row bounds in the membership example are different. To shatter $d$ points one needs $2^{d-1}$ ones per row. A row bound of $2^d-1$ still forbids shattering $d+1$ points. At that larger bound the example simultaneously gives the sharp lower bounds for intersection order and voting.
- The class and its order may be infinite. Minimax uses only a finite sample and the finite list of its small subsets. A first representative on a subset remains first for its own trace after adding probes. In the lower bound the class size is chosen after the proposed uniform probe budget, and the target after the order.
- For $d=1$ the example has singleton probes. Two distinct wrong voters can tie at a singleton, while three suffice universally. Strictness in the majority statement is necessary.
- In the proper one-point scheme the predecessor has to lie in some negative example by minimality of the missed index. The empty message covers the first missed index being one. This check prevents reading the voting lower bound as a counterexample to linear compression.

## Bounded prior-work screen

I compared the main and research catalogues, issues and pull requests for sample compression, Littlestone–Warmuth, fractional Helly, Venn diagrams and the paper identifiers. The closest catalogue entry on agnostic VC information bounds concerns a different quantity. I checked the sources above and searched arXiv, DataCite, OpenAlex forward citations including the Matoušek paper, and Semantic Scholar citations of the compression papers. I also screened the repository's [prior-art venues](../../docs/prior-art-venues.md) through public search, repository queries and direct indexes where available. These included the Omega tracker, Principia Math, formal-conjectures, Mathlib, personal proof repositories, OpenAI's index, Conjectures.io, Hexagon, Palomar and general web searches. The related MathOverflow question 122647 concerns the dependence of the common fraction on the intersecting fraction.

I found no earlier general linear compression resolution or exact first-representative vote formula in this bounded search. The screening was by indexed keywords and accessible records. It did not cover unindexed submissions, every social post or the full text of every citing paper and does not establish priority.
