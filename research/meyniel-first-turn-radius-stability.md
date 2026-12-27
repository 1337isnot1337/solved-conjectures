# Meyniel’s conjecture

## Research checkpoint: exact continuous first-turn radius gaps

For a finite connected simple unit-edge metric graph \(J\), write \(R_k(J)\) for the least radius of \(k\) balls covering the full metric graph (cop placements may be anywhere). Equivalently, this is the minimum jump for free-start first-turn endpoint capture. Compactness gives a minimizing placement.

For positive integer \(p\), if \(R_k(J)>p\), the following sharp universal gaps hold:
\[
\begin{array}{c|c}
\text{class and jump} & R_k(J)-p \text{ is at least}\\
\hline
\text{all simple graphs},\ p\ge2 & 1/(4k)\\
\text{all simple graphs},\ p=1 & 1/(4k-2)\\
\text{bipartite simple graphs},\ p\ge1 & 1/(2k).
\end{array}
\]
Each lower bound is attained by a graph in the stated class. This concerns radius sensitivity for first-turn capture, not capture at arbitrary deadlines or Meyniel's conjecture.

### Rounding at a gap: all graphs

Assume a cover at radius \(p+\epsilon\), where \(0\le\epsilon<1/2\). Let \(S\) consist of 0, 1, and the two endpoint offsets of every interior cop. If \(S\) has a gap wider than \(2\epsilon\), cut at its midpoint and the reflection, rounding coordinates in \(S\) to \(0,1/2,1\) as in the [first-turn mesh note](https://github.com/1337isnot1337/solved-conjectures/blob/16904ab9553a1a96867a24a6952400719e9b7c9b/research/meyniel-first-turn-mesh-threshold.md). The map \(H\) respects reflection and cannot reverse \(s\le t+2\epsilon\) on \(S\). Each edge not hosting a cop has nominal clipped reach lengths \(L,R\) at radius \(p\), given by 0, 1 or \(1-s\) for an offset. At radius \(p+\epsilon\) either reach increases by at most \(\epsilon\), since clipped lengths are the maxima of clipped \(p-d(x,u)\). Thus \(1-R\le L+2\epsilon\). Rounding produces reaches at least \(H(L),H(R)\), and their sum is at least one. A cop on an edge keeps covering that full edge after rounding. This covers all edges and hence their endpoints; a graph of one vertex is trivial.

If every cop is interior and both offsets of each cop exceed \(\epsilon\), any covered old vertex is reached via an endpoint of seed distance at most \(p-1\). Midpoint rounding then covers each old vertex and its incident half-edges, which suffice. Otherwise, if there is a seed cop the offset set has at most \(2k-1\) gaps. If there is no seed cop, but at least one near-end offset, the first and last gaps have width at most \(\epsilon\) and there are at most \(2k-1\) remaining gaps. In both cases the sum of the gaps would be at most \(4k\epsilon\) in the absence of a gap wider than \(2\epsilon\). This proves that any cover with \(\epsilon<1/(4k)\) converts to one at radius \(p\).

### Jump one: remove one more unit of slack from each side

Suppose \(p=1,\ k\ge2,\ \epsilon<1/(4k-2)\). If there is a seed cop, the \(2k-1\) gaps already suffice. Otherwise apply the midpoint result above if no sample is near an endpoint. In the remaining case, if any interior offset is repeated or a cop is at its midpoint, there are at most \(2k\) gaps with the two outside gaps at most \(\epsilon\), again forcing a gap wider than \(2\epsilon\).

Hence the only case left has \(k\) distinct offsets \(0<x_1<\cdots<x_k<1/2\) and their reflections, with \(x_1\le\epsilon\) and every consecutive gap at most \(2\epsilon\). Cut at \(1/2\), rounding to 0 and 1. A reversal \(s\le t+2\epsilon\), \(H(s)>H(t)\) must use \(t=x_k,\ s=1-x_k\): the second nearest offset on either side is more than \(2\epsilon\) from the cut, because \(x_{k-1}\le(2k-3)\epsilon\). In a failed edge inequality this would mean \(L=R=x_k>0\), both produced by the unique endpoint offset \(1-x_k\) of the same cop. At \(p=1\) a partial reach has seed distance zero to its target endpoint. Distinct target endpoints cannot both be this one seed vertex. Thus the cut works.

For \(k=1,p=1\), a center of eccentricity below \(3/2\) can be rounded to a seed vertex of eccentricity at most one. A seed center already has that property: any edge not incident to it would have midpoint at distance at least \(3/2\). An interior center at the midpoint can reach no old vertices other than the host endpoints. Otherwise let its near endpoint be \(u\), at distance \(s<1/2\), and its other endpoint \(v\). Each old vertex other than \(u,v\) must be a neighbor of \(u\), at distance \(1+s\) from the center. Any edge not incident to \(u\) has sum of endpoint distances at least \((1-s)+(1+s)=2\), since at most one of its endpoints can be \(v\). The route into such an edge is through either end; distance difference of its endpoints is at most 1. Thus some edge point is at distance at least \(3/2\), impossible. Every edge is incident to \(u\).

### Bipartite rounding

Use a single value \(t_i\) per cop: its nominal partial reach when witnessing a black target endpoint, so its analogous partial reach for white is \(1-t_i\). An interior cop chooses the witnessing shore determined by the parity of \(p-1\) and the target color, as in the [bipartite mesh note](https://github.com/1337isnot1337/solved-conjectures/blob/44427361f3bfb9e5557d7c62b402fcc91755543e/research/meyniel-first-turn-jump-one-bipartite.md). To count offsets a seed cop can be represented as an endpoint of any incident edge, so its value is 0 or 1.

Call a shore near if some cop is within \(\epsilon\) of an endpoint there. With no near shore, midpoint rounding works. With just one near shore, all old vertices possibly served via a seed distance \(p\) plus a tiny offset are in one color class. For vertices of the opposite color, a witness has seed distance at most \(p-1\). At equality the witness is on the near shore (the parity of \(p-1\) is opposite that of \(p\)). Round all interior cops toward the near shore and leave seed cops fixed. Every edge is covered from its endpoint in the opposite target color class, as a witness of distance at most \(p-2\) stays good under either rounding choice.

With both shores near, the list of \(t_i\) with endpoint sentinels has first and last gaps of width at most \(\epsilon\) (use zero gaps for coincident sentinels and samples), and at most \(k-1\) remaining gaps. If \(\epsilon<1/(2k)\), some gap must exceed \(2\epsilon\). Round \(t_i\) at a single cut in this gap to \(H(t_i)\in\{0,1\}\), and round the complementary reach to \(1-H(t_i)\). For an edge without a full nominal reach, choose maximizing black and white witnesses \(t_i\) and \(1-t_j\), allowing constant values for zero nominal reach. The inflated cover implies \(t_j\le t_i+2\epsilon\), hence \(H(t_j)\le H(t_i)\). Every entire edge is covered by the rounded placement. This proves the bipartite gap.

### Extremal graphs

The lower examples reuse the stems of the [all-graphs threshold](https://github.com/1337isnot1337/solved-conjectures/blob/e3fa22194e7efefd2e20b3f26f41c7e84b51e2a8/research/meyniel-exact-first-turn-mesh-threshold.md) and the [jump-one threshold](https://github.com/1337isnot1337/solved-conjectures/blob/44427361f3bfb9e5557d7c62b402fcc91755543e/research/meyniel-first-turn-jump-one-bipartite.md), which prove they cannot be covered at \(p\).

- For \(p\ge2\), attach \(k+1\) arms of length \(p\) to a hub, plus a stem of length \(2p(k-1)+1\) ending at a cycle of length \(2p-1\). The same radius-\(p\) obstruction holds for \(k=1\): the two leaves force the hub, which misses the cycle antipode. At \(\epsilon=1/(4k)\), place the first cop \(\epsilon\) into the stem, and place \(k-1\) further cops at subsequent spacings \(2(p+\epsilon)\). The first cop covers all arms. The last ball reaches \(p-1+2k\epsilon=p-1/2\) from the junction, exactly the cycle antipodal distance.
- For \(p=1,\ k\ge2\), use \(k+1\) unit arms, a stem of length \(2(k-2)+1\), and a terminal triangle. At \(\epsilon=1/(4k-2)\), the first cop is \(\epsilon\) into the stem and the next \(k-2\) cops are spaced by \(2(1+\epsilon)\). The last stem ball reaches \(2(k-1)\epsilon=1/2-\epsilon\) into the triangle on both sides of the junction. The remaining arc has length \(2+2\epsilon\) and is covered by the final cop from its center. For one cop use the triangle.
- In the bipartite class use a path of length \(2pk+1\); its optimal \(k\)-ball radius is its length divided by \(2k\), by length and equal subdivision into \(k\) covered intervals.

### Prior art and status

This is a local sharp stability statement for the continuous covering objective, not the invention of that objective. See [Hartmann, Lendl and Woeginger](https://link.springer.com/article/10.1007/s10107-021-01646-x) for unit-edge facility covering, midpoint rounding and parameter-dependent discretization. Compare the earlier general finite-horizon gap argument on [issue #2026](https://github.com/1337isnot1337/solved-conjectures/issues/2026#issuecomment-8072259354); that concerns closest encounter in the pursuit game, whereas this note supplies exact gaps for the first turn. Targeted searches do not establish priority. [Erde v2](https://arxiv.org/abs/2611.36721v2) concerns weak Meyniel. Self-audited; independent review and main-publication checks have not been completed.
