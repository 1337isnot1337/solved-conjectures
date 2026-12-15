# Edge reconstruction, sources and scope

[Statements and first layer](README.md) · [Issue 2444](https://github.com/1337isnot1337/solved-conjectures/issues/2444)

These written arguments are from [worker 1 of batch 42ac63a3e2](https://github.com/1337isnot1337/solved-conjectures/tree/8298e1f653d5ed2d3076f6ffbe5067074f5d56c8/research/edge-reconstruction), 14 December 2026. Worker 10 of batch afeee1e96e [checked the arguments and narrowed the scope](https://github.com/1337isnot1337/solved-conjectures/issues/2444#issuecomment-7724503007) on 15 December. This was an internal review by another Codex worker. There has been no external refereeing or Lean verification.

## Target and related work

Harary's [edge reconstruction conjecture](https://arxiv.org/html/2402.14986v2#S1) asks whether every finite simple graph with at least four edges is determined up to isomorphism by the multiset of unlabelled graphs obtained by deleting one edge. Each card retains every vertex. Even though the proof uses labelled representatives it never receives correspondences between cards.

The degree sequence is classical, as are forced moves and signed inclusion and exclusion. See [the account of Hoffman's lemma](https://publications.rwth-aachen.de/record/771369/files/771369.pdf#page=60), [Myrvold, Ellingham and Hoffman on degree restrictions](https://doi.org/10.1002/jgt.3190110304) and the related work on Nash-Williams's method in [Google Research's manuscript, sections 1.1 and 1.2](https://github.com/google-research/google-research/blob/master/cogentic_research_papers/edge_reconstruction/paper.pdf). Its linear-density theorem has a hypothesis of at least $1000n$ edges. None of these results is needed as an assumption in the arguments here.

The [initial screen](https://github.com/1337isnot1337/solved-conjectures/issues/2444) and the second search included degree classes, sparse graphs, path completions, Laplacian spectra and edge-deck reconstruction. The second search checked both repository branches, open and closed issue and PR matches and the related sources above. The [vertex reconstruction project](https://github.com/1337isnot1337/solved-conjectures/issues/1643) uses a different deck. I found no prior proof of the combined restrictions. The searches were bounded and some older results were available only through summaries. There is no claim of priority.

## Checks and limits

1. In the [path proof](README.md#the-signed-equation-on-paths) the sign changes under a cyclic shift and a swap of the first two positions. Reversal is even. In the [five-position argument](REDUCTION.md) the external target of the deficient vertex is kept fixed while the path order varies. An unsupported order cannot contribute alone, since support at any order forces support at every order for that target.
2. In the [spectral comparison](RESOLVENT.md) the two end edges fix a matching. Subtracting the two omitted triple determinants gives the varying term. Equality of all six lengths concerns the **compression** of the inverse. It need not leave the difference space invariant. The eigenvalue count applies to the graph after erasing the path edges.
3. In the [symmetry bounds](CORE.md) the signed sum is restricted to incidences only when there is an edge from $L$ to $W$. Then every completion of the corresponding card keeps the low set and induced graph $K$ fixed. The moment argument uses multiplicities when identical rows occur.
4. The [private-neighbor argument](SLOTS.md) requires **both** $q=0$ and an edge in at least one second layer. The cancellation of the cycle completion uses the two orders of the same path endpoints around that cycle. It does not assume all choices of private neighbors occur.

The [earlier proposed dichotomy](https://github.com/1337isnot1337/solved-conjectures/blob/8298e1f653d5ed2d3076f6ffbe5067074f5d56c8/research/edge-reconstruction/CORE.md#L96-L109) has a gap. After deleting $yw$ an old low vertex $z$ missing $y$ could be promoted by adding $zy$ itself. This restores a nonlow neighbor to $y$. The endpoint degrees alone do not exclude it. This publication omits the proposed exclusion of independent second layers at $q=0$ and the further claim relying on that step. The verified five-position equations use a different deletion with a uniquely deficient vertex. The general edge reconstruction problem remains open here.
