# A confined Pfaffian obstruction for odd three-mark signs

**Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)).** Written partial and research checkpoint. Direct audit only; no independent review, priority claim, or resolution.

Let $H$ be finite simple 3-edge-connected cubic bipartite, with three disjoint marked edges. Let $J$ be connected after deleting the marks. Assume $J$ has no ordinary 4- or 8-cycle and $H$ has no conformal cycle of length divisible by four avoiding all marks. Assume all eight exact marked-edge subsets occur in perfect matchings of $H$. Marked-stratum determinant signs are then constant by the symmetric-difference argument. In the odd-interaction branch the sign table can be normalized to have exactly one negative stratum $T$ as shown in [the Hall and sign checkpoint](https://github.com/1337isnot1337/solved-conjectures/blob/81b0357ec752c423c6b9ac9033dc023c327b3fa5/research/erdos-gyarfas-conjecture/THREE-MARK-HALL-CUTS.md).

## 1. In a single matching component, an odd sign table forces non-Pfaffianness

Assume now that $J$ itself is matching-covered (a single allowed component), and the saturated sign table is nonaffine. Suppose $H$ has a Pfaffian signing. First switch the vertex signs so all edges of the fixed matching of $J$ are positive. Contract those matching edges as above. Along every directed cycle of the unmarked digraph the sum of the remaining reversal bits is zero: that cycle flips the fixed matching inside $J$, and both the original unsigned determinant signs there and the Pfaffian-signed determinant signs are unchanged. The unmarked digraph is strongly connected. Choose a reference vertex; the reversal sum along a directed path from it to any vertex gives a well-defined potential, since two paths can be closed by the same directed return path and directed closed walks split into directed cycles. Switching both ends of each matched block by its potential leaves the matching positive and makes every unmarked edge positive. Therefore the Pfaffian signing of $H$ is supported only on the three marks. Such a signing changes the determinant sign of each exact stratum by a linear function of its membership bits, which would make the original sign table affine. This contradicts nonaffineness.

By [Little's characterization as stated by Robertson, Seymour and Thomas](https://web.math.princeton.edu/~pds/papers/even/paper.pdf), the resulting non-Pfaffian bipartite graph has a conformal subdivision of $K_{3,3}$ in which each bundle replacing an edge is an odd-length path. This conclusion uses only nonaffineness, not the oddness of the cubic term.

## 2. The exceptional stratum confines every such witness

Assume the interaction is odd and normalize by mark signs so $T$ is the only negative stratum. Fix any conformal odd subdivision of $K_{3,3}$ and a complementary perfect matching. Lift each of the six base perfect matchings: along a bundle use the internal-pair matching when the base edge is unused, and use the complementary alternating matching covering its ends when it is used. Each mark is either fixed by these six lifts or is a literal edge of a bundle, so its indicator is bundle selection or its complement.

The product of the six lifted determinant signs is negative, **even after arbitrary edge sign switches**. To see this, for a bundle of length $2d+1$ one may give one of its literal edges sign $(-1)^d$; the relative signed determinant sign for flipping a base cycle then agrees with the relative sign before subdivision. Indeed expansion adds twice the sum of the $d$ values to cycle length, changing the raw exchange sign by that factor; the chosen edge on each bundle is toggled and cancels it. The base matchings have three positive and three negative terms. Returning to any other signing does not change the product, because every literal bundle edge appears in either two or four lifts, and each fixed outside matching edge appears in all six.

It follows that an *odd* number of the six lifts realize $T$. In particular any mark fixed across all six lifts is fixed to its status in $T$. The used bundles of the nonfixed marks are called live positions; multiple marks on one bundle simply re-use its selection bit, with possible complements. The placement restriction is exactly the following necessary one, after translating $T$ to bundle-selection bits:

| Distinct live positions | Restriction on the witness |
| --- | --- |
| Zero or one | Impossible: all pattern counts are even. |
| Two sharing a row or column | Impossible: the neither and two single choices each occur twice. |
| Two in distinct rows and columns | Possible by parity; the four pattern counts are 3, 1, 1, 1. |
| Three forming a star | Impossible: each leaf choice occurs twice. |
| Three forming a three-edge path | The middle bundle must be unused in the exceptional pattern; each of the four choices of the two outer bundles then occurs once. |
| Three forming an adjacent pair plus a disjoint edge | Exactly one of the adjacent pair must be selected in the exceptional pattern; each such pattern occurs once, independently of the disjoint edge. |
| Three forming a matching | The exceptional pattern selects exactly one bundle or all three; all these occur once. |

The table follows by inspecting the six permutations on three symbols; it constrains placement, not path lengths. In particular the one-component odd branch still requires ruling out these conformal subdivisions under the original cubic/no-short-cycle hypotheses, or forcing a dyadic cycle from one. The [matching-component reduction](AT-MOST-TWO-MATCHING-COMPONENTS.md) treats the other branch separately. The Pfaffian equivalence and the subdivision parity are standard sign mechanisms; the placement application is offered without priority claim. [Ducoffe–Dumitru](https://arxiv.org/abs/2609.28594) give independent partial results on the original conjecture.
