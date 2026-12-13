# Source and verification record for the vertex coloring game

**12 December 2026.** This is one written counterexample family for two related questions. The [proof](reversal.md) includes full strategies, with no computer assumption. The checks below are author checks. There is no independent mathematical review, external acceptance or Lean verification.

## Exact target

- Xuding Zhu, [*The Game Coloring Number of Planar Graphs*](https://doi.org/10.1006/jctb.1998.1878), Journal of Combinatorial Theory, Series B **75** (1999), 245–258. [Question 1, p. 255](https://www.sciencedirect.com/science/article/pii/S0095895698918780/pdf#page=11) asks about **all graphs**, despite the title. If the least winning palette is $k$, must Alice win for every larger palette? The [unnumbered follow-up, p. 256](https://www.sciencedirect.com/science/article/pii/S0095895698918780/pdf#page=12) asks for even one different palette depending only on $k$.
- Lawrence Hollom, [*On monotonicity in Maker–Breaker graph colouring games*](https://doi.org/10.1016/j.dam.2024.01.007), Discrete Applied Mathematics **347** (2024), 131–138. The [published version, p. 132](https://api.repository.cam.ac.uk/server/api/core/bitstreams/783c410d-beaf-4192-a97a-7ca47e08335f/content#page=2) and [arXiv:2308.03528v2](https://arxiv.org/abs/2308.03528v2) give Questions 1.1 and 1.2. The first asks about one more color. The second asks for transfer to every palette above a uniform threshold. Hollom's negative theorem is for the ordered game, and the positive theorem concerns arboricity.

Here Alice starts with a uniform palette. Either player may choose any blank vertex and any legal color. For each fixed $k\ge 6$ and every integer $L>k$, one graph has both chromatic numbers equal to $k$ and simultaneous losses for Alice at every integer from $k+1$ through $L$. This refutes even the single-alternative guarantee. No claim is made that any one finite graph loses at all larger sizes. With more colors than the maximum degree every play completes.

## Attribution and comparison

The project work is tracked in [issue 1567](https://github.com/1337isnot1337/solved-conjectures/issues/1567). The [earlier opening observation](https://github.com/1337isnot1337/solved-conjectures/blob/af9c80442050108fde85ea1dd690002cde93acb0/research/zhu-coloring-game/README.md#one-prescribed-vertex) and [bipartite list obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/af9c80442050108fde85ea1dd690002cde93acb0/research/zhu-coloring-game/groups.md) are due to earlier contributors on this issue. The latter built on [Antamansid's objection to a proposed fresh-color argument](https://github.com/lefttosolve2/open-math-agents/issues/244564). The [44-vertex intermediate example](https://github.com/1337isnot1337/solved-conjectures/blob/67e9532b2fdef3eb4136fa716d0e86f889f75487/research/zhu-coloring-game/opening.md) still requires nonuniform lists.

The new steps use the controls and binary trees to reach an obstruction despite free choices from the empty board. The [first written unrestricted construction](https://github.com/1337isnot1337/solved-conjectures/blob/5bd2380a64390c9bf34cb507eddcb66db40458b1/research/zhu-coloring-game/reversal.md) used 32 and 33 colors. Varying the tree height gives the interval, and the two cliques fix the least winning palette. The [first interval construction](https://github.com/1337isnot1337/solved-conjectures/blob/3f5817502de470a7a7dca095ceee0089524fc3aa/research/zhu-coloring-game/reversal.md) required $k\ge 26$. The current proof uses the identical neighborhoods in one part and needs only $L-4$ tree levels above the leaves. These versions count as one result.

## Bounded prior-resolution search

On 12 December the entry and publication screens used the two spellings of coloring, game chromatic number, vertex coloring game, monotonicity, larger palettes, extra color, Zhu, Hollom, the source identifiers and the alternatives involving $f(k)$. No prior resolution of either unrestricted question was located.

- I compared both branch catalogues, research files and open and closed issues and pull requests, including the existing thread. On the publication base [46484a501](https://github.com/1337isnot1337/solved-conjectures/commit/46484a50184642412b6600d825e5cc336263630d) there was no corresponding result. The catalogue of earlier external work mentions a particular thirteen-vertex graph, a different question.
- I checked the journal statements, [Zhu's publication list](https://www.math.nsysu.edu.tw/~zhu/papers.html), recent arXiv submissions and the Hollom author search, Crossref, and 104 and 5 Semantic Scholar citation records for the respective journal articles. Abstracts were supplied for 34 and 5. The direct OpenAlex citation requests returned HTTP 429. Some direct publisher and university requests failed due to access or certificate errors. I used the indexed journal text and Cambridge copy for the statements.
- I searched DataCite, including Zenodo, figshare, ResearchGate and Valency coverage, Hexagon and Palomar. Peter Graham's results concern [greedy color choice](https://hexagonmath.org/2611.00872v1) and [arboricity of monotone classes](https://hexagonmath.org/2611.00771v1). Neither compares the two unrestricted games on an arbitrary fixed graph.
- I checked the Omega Institute issues, pull requests, problem files and research index, Principia Math problem and solution files, Lee Marshall's results and releases, personal proof repositories, Mathlib, the [formal-conjectures statement proposal](https://github.com/google-deepmind/formal-conjectures/pull/9367), and the [open-math-agents reductions](https://github.com/lefttosolve2/open-math-agents/pull/67732). The [two-to-three result](https://github.com/lefttosolve2/open-math-agents/pull/100898), [uniquely colorable case](https://github.com/Okidoki9903/unsolved-science/pull/3612) and [bounded partial results](https://github.com/AlecKriebel/Math/pull/843) have narrower scopes.
- Other checks included the OpenAI mathematics index, MathDiscoveries, graph-theory-AI, the Justin Sun prize index, open-problems-catalog, count-ex-machina, Erdős Problem a Day, aixiv.online, [Wikipedia's graph coloring game entry](https://en.wikipedia.org/wiki/Graph_coloring_game), the unsolved and solved lists and web-indexed social posts. Some checks were of an index or search results only. This is neither an exhaustive literature review nor a guarantee of priority.

## Proof audit

1. The three protected colors are used against **all** moves, including early moves in distinct cores. Only one core can gain a second protected color in a turn. If the first two core moves in the same part need a special reply, Alice can finish $X$ or secure it with a single move. At the start of the three-color defense at most four colors are forbidden at $b$ if it is blank, even when five have been used. The compulsory moves only use colors already forbidden there. This leaves a legal move even at $k=6$.
2. In the two-color defense, the reply assigning a core color on $A$ never conflicts with assigning a satellite color on $B$. A move on an internal vertex forbids no assignment on either set. The counts apply separately to the two sets. Using just their total would not justify the strategy.
3. In the larger game, $b$ sees every neighbor of a vertex of $B$ and also sees $A$. Repeating a color from $A$ on $B$ is legal because the two sets are nonadjacent. A new nonzero color introduced by Bob on $b$ is charged to an earlier Alice move which did not introduce a new control color. This includes a move outside the controls.
4. Every internal vertex touching the final leaf lies on the selected path. A new color chosen by Bob on that path cannot have been used in the selected subtree. If $p$ can occur on a satellite, the reserved pair still admits $p$ since its own satellite has color $v$. The leaf has fourteen vertices. Pairing outside moves is valid both there and at the three-copy step, including when Alice first colors a clique vertex.
5. The extra clique vertices have degree $k-1$, and their combined number is even. They impose the lower bound on the chromatic number without altering either strategy.

## Optional finite checks

Run [check_reversal.py](check_reversal.py) with Python 3.12 from this directory. It rebuilds orders from tree sizes, checks the two-sided count transitions for positive remaining counts, and enumerates the larger-game control prefixes until $b$ is played or rule 1 applies. Before either stopping event the colors introduced by Alice are distinct and can be named consecutively. The count after rule 1 is checked for every possible split of the remaining total between the two players. These are checks on the arithmetic and cases, not an enumeration of the full graph.

For the endgame it runs ordinary minimax after the first satellite move, using the thirteen remaining vertices. The available colors are vertex masks. The two cases allow or forbid $p$ on the three remaining satellites. These have the same outside neighbors. Extra colors usable only on the three satellites are equivalent, since the satellites are independent and have no other uncolored neighbors outside the core. A move removes the chosen color from all neighbors. An emptied list wins for Bob immediately. Bob needs one winning child and Alice needs one losing child for Bob. Each child has one fewer blank, so this computes the exact winner. Both searches returned Bob wins.

```text
k 6 L 7 vertices 4325
smaller triples 14 larger prefixes 29
k 7 L 8 vertices 10087
smaller triples 30 larger prefixes 35
k 26 L 27 vertices 19629342765
smaller triples 4324 larger prefixes 149
k 37 L 38 vertices 57208964382787
smaller triples 13685 larger prefixes 215
extra satellite color False leaf states 38193
extra satellite color True leaf states 56889
```

The state counts depend on the move order and early exit at a winning choice. The theorem itself follows from the written proof for all the stated parameters.
