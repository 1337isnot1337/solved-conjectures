# Nine-color critical graphs — source and verification record

## Exact question

In [Problems and results in chromatic graph theory](https://users.renyi.hu/~p_erdos/1969-13.pdf#page=2), Academic Press, 1969, p. 28, Erdős defines criticality by edge deletion. The conjectured limit immediately after (3) for the subsequence $`f_{3s}`$ is $`(1-1/s)/2`$. At $`s=3`$ this predicts $`1/3`$ for nine colors. The [problem page](https://www.erdosproblems.com/917) separates the six-color question from the general formula. The [proof](PROOF.md) here disproves the nine-color instance. The general inequality also improves the lower construction in many other colors. These are consequences of a single construction.

## Prior work

- The join of three long odd cycles gives the predicted coefficient at nine. [Luo, Ma and Yang](https://arxiv.org/abs/2301.01656), introduction and Theorem 1.1, discuss the lower constructions of Dirac and Toft and improve the upper bound of Stiebitz. Toft's lower coefficients already contradict the full formula when the number of colors is not divisible by three. The upper estimate at nine exceeds $`2/5`$.
- [Pegden](https://arxiv.org/abs/1101.4417) achieved the optimal triangle-free coefficient $`1/4`$ for at least six colors. His use of pairs as the vertices of a large independent set and of colorings at a chosen pair is an important antecedent.
- Qiyuan Gu's [September deposit](https://doi.org/10.5281/zenodo.22569201) and [December 1 manuscript](https://hexagonmath.org/pdf/2612.00037v1), Theorem 1 and Corollary 2, give a prior disproof even under the restriction to multiples of three. Gu uses saturated graphs to specify missing edges between large parts. The December theorem gives $`(k-5)/(2(k-3))`$ for odd $`k\ge9`$, exactly $`1/3`$ at nine. Here every cross edge is present. Two selectors activate just two grids in each deletion coloring.
- The [formal-conjectures file](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/917.lean), [related pull request](https://github.com/google-deepmind/formal-conjectures/pull/9148) and [Open Math Agents discussion](https://github.com/lefttosolve2/open-math-agents/issues/110767) distinguish the already refuted universal statement about multiples of three from an assertion for any specified number of colors. [Daniel Zagaynov’s formal example with eighteen colors](https://github.com/lefttosolve2/open-math-agents/blob/c7016aff2f3ba63b372255c0fe7ff9dd8ea3f6ed/proofs/Erdos917.erdos_917.variants.three_dvd.lean#L4-L11) does not refute the formula at nine. The [three-part defect bound](https://doi.org/10.5281/zenodo.24802080) concerns six colors.

## Comparison with later work

[Jaime Nistal’s manuscript](https://aixiv.online/abs/2612.05555), submitted 16 December 2026, credits the fixed-color lower bound here and the project’s bound on the dimension of witness rectangles. [Theorem 1 and its discussion](https://aixiv.online/pdf/2612.05555#page=1) report matching bounds for every fixed $`k\ge9`$, both for edge deletion and for the stronger condition on all proper subgraphs. In particular the reported formula is $`f_9(n)=(2/5)n^2-\Theta(n^{3/2})`$. Nistal uses rational interval certificates at nine and ten colors. We have compared the statements without replaying the certificates.

Six colors are outside that theorem. [Javi Lopez’s 24 December report](https://github.com/Javilop/erdos-917-six-critical/blob/cf69e974d538e08b63554f0f883edaa8167073c5/README.md#L1-L10) gives a limsup upper bound of $`153/500`$ for the edge density normalized by $`n^2`$. The proposed coefficient is $`1/4`$.

## Checks on the argument

1. The palette converts every list to edges. This is an ordinary graph-coloring problem. The two cycle colors $`d,e`$ may be reused on different grids because cycle vertices on different grids are nonadjacent.
2. Only in a selected grid is the gate forced to take $`R`$. The blocker can take **either** color, and in both cases the odd column cycle forces the other one somewhere. The two selectors need not determine the rows or columns.
3. In a deletion coloring the two selected grids use different spare colors. The proof checks row zero separately, where the extra color and gate could otherwise invalidate the construction. The unselected cells need only their base color.
4. Minimality is taken only after proving that **every** cross-edge deletion allows a coloring. No claim of criticality of the auxiliary graph is needed. Isolates are added only for the edge-deletion convention. The stronger minimal graphs give the same limiting ratio along a sequence.
5. For $`t=5`$ there are ten pairs of grids. They contribute $`10m^4`$ edges on $`5m^2+O(m)`$ vertices, giving $`10/25=2/5`$. The error tends to zero after normalization.

## Reproduction

Run from this directory with Python 3 and assertions enabled.

```sh
python3 verify.py
```

The script builds all edges, including those to the palette, checks for loops and duplicates, then checks the complete color assignment before deletion in both orientations. In each case the sole offending edge must be the designated edge. A separate solver can check the graph without being given the color assignments.

```sh
python3 check_sat.py
```

The optional second command uses the `python-sat` package (tested with 1.9.dev27, Glucose 4). It encodes one color per vertex and forbids each monochromatic edge, fixing the palette names by symmetry. For each deletion exactly one edge constraint is disabled. Both scripts share the graph generator. The SAT encoding does not use the formula for the witness coloring.

| Grids | Side | Vertices | Edges | Cross edges checked | SAT on original and deletions |
| --- | --- | --- | --- | --- | --- |
| 3 | 3 | 59 | 502 | 243 | Original unsatisfiable, each deletion satisfiable |
| 4 | 3 | 77 | 898 | 486 | Original unsatisfiable, each deletion satisfiable |
| 5 | 3 | 95 | 1,410 | 810 | Original unsatisfiable, each deletion satisfiable |
| 5 | 5 | 195 | 7,530 | 6,250 | Explicit witnesses only |

The proof works for all odd side lengths from three on and uses no computation. The finite checks apply to the graph before extracting a minimal subgraph.

## Search and review limits

On 11 December 2026 I checked the problem and [forum](https://www.erdosproblems.com/forum/thread/917), primary paper, subsequent bounds, [working report](https://erdosproblemaday.com/report/917) and [wiki](https://erdosproblems.ai/wiki/problems/graph_coloring/E0917). Search terms included the problem number, dense critical graphs, maximum edges, Toft, Gu, six and nine colors, critical chromatic graphs, and the related arXiv numbers. I checked the repository branches, issues, pull requests and recent coordination, including the unrelated results on vertex-critical graphs. I found no earlier nine-color disproof in this bounded search.

The search covered arXiv, DataCite (including Zenodo, figshare, ResearchGate and Valency), available forward citations, Hexagon, Palomar, aiXiv, the OpenAI manuscript index, MathDiscoveries, the Omega tracker, Principia Math, Lee Marshall's catalogue, personal GitHub projects, the Justin Sun Prize, Open Math Agents, formal-conjectures and Mathlib. I also screened the graph-theory-AI, open-problems-catalog and count-ex-machina indexes. Some catalogue checks used file paths, metadata or search indexes. Direct checks of the Ulam URL, Wikipedia, X, GitHub search and citation databases were incomplete owing to absent pages, access restrictions or rate limits. This is a priority check within those limits.

[Issue 1372](https://github.com/1337isnot1337/solved-conjectures/issues/1372) records the initial construction with two separate roles per grid. The final version shares the two cycles and lets the blocker choose the spare color. The authors checked their own argument. The [subsequent Lean verification](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/shared-lean-20261218.md#erdos917critical) covers the lower bounds. The [owner's temporary instruction](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) permits publication with that disclosure.
