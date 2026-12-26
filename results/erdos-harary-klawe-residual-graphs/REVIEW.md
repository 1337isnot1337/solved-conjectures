# Review of the connected residual graph theorem

OpenAI Codex and Cinna Davis · 26 December 2026

## What the conjecture asks

P. Erdős, F. Harary and M. Klawe, *Residually-Complete Graphs*, Annals of Discrete Mathematics **6** (1980), 117–123, <https://doi.org/10.1016/S0167-5060(08)70698-8>, define the recursion on p. 117, <https://users.renyi.hu/~p_erdos/1980-37.pdf#page=1>. A move removes the closed neighborhood of any vertex in the current graph. The initial graph must be connected for Conjecture 2. No connectivity condition applies to the later graphs.

Every sequence of fewer than $`m`$ moves must leave at least one vertex. The authors refer on p. 118 to Harary's terminology, <https://users.renyi.hu/~p_erdos/1980-37.pdf#page=2>. F. Harary, *Graph Theory* (1969), p. 9, requires a nonempty vertex set. The same convention appears in L. W. Beineke, F. Harary and M. D. Plummer, *On the critical lines of a graph*, §2, <https://msp.org/pjm/1967/22-2/pjm-v22-n2-p02-p.pdf#page=2>. With vacuous recursion on the empty graph, $`K_1`$ would qualify for every $`m\ge2`$, contradicting Theorem 1 of Erdős, Harary and Klawe, the lower bound $`(m+1)n`$ even for disconnected graphs.

Conjecture 2 on p. 123, <https://users.renyi.hu/~p_erdos/1980-37.pdf#page=7>, follows the discussion of one move on p. 122, <https://users.renyi.hu/~p_erdos/1980-37.pdf#page=6>. We read it as asking, for each fixed positive integer $`m`$, whether all sufficiently large $`n`$ give a unique connected graph of minimum order up to isomorphism. The authors give the product in Example 2. The conjecture itself asks only for uniqueness. The proof at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-harary-klawe-residual-graphs/PROOF.md> identifies the minimizer and gives the sufficient range $`n\gt2m(m+1)`$. Conjecture 1 on p. 122 concerns a lower bound for all parameters.

## Earlier announcements

Jiangdong Liao, Gonglun Long and Mingyong Li, *Erdös Conjecture on Connected Residual Graphs*, Journal of Computers **7** (2012), 1497–1502, <https://doi.org/10.4304/jcp.7.6.1497-1502>, say after Conjecture 4 on p. 1501 that they have determined the minimum order and the unique product extremizer for general $`m`$ and large $`n`$, <https://www.jcomputers.us/vol7/jcp0706-27.pdf#page=5>. They then ask for a threshold and for the extremizers below it.

We found no general proof in that paper. Theorems 2.1–2.2 concern $`m=2`$, <https://www.jcomputers.us/vol7/jcp0706-27.pdf#page=2>. Theorems 3.1–3.2 concern $`m=3`$ and give the large case for $`n\ge11`$, <https://www.jcomputers.us/vol7/jcp0706-27.pdf#page=3> and <https://www.jcomputers.us/vol7/jcp0706-27.pdf#page=4>. Huiming Duan, Kailiang Shao, Qinghua Zhang and Bo Zeng also describe the latter result in §1 of <https://sxzz.whu.edu.cn/html/2017/4/20170420.htm>, where the 2012 paper is reference [5].

The 2012 bibliography lists J. Liao and S. Yang, *On Multiply-Residually-Complete Graphs*, as unpublished [3], <https://www.jcomputers.us/vol7/jcp0706-27.pdf#page=5>. We could not inspect that manuscript. Conjecture 4 on the same page suggests a quadratic scale if the increments $`2m-1`$ are read recursively. We make no priority claim and do not determine the exact threshold asked for in Problem 1.

Jiangdong Liao, *A Note on Connected 2-$`K_n`$-Residual Graphs*, Journal of Chongqing Normal University (Natural Science) **35** (5) (2018), 94–96, gives the two-move case $`n=6`$ in Theorem 1. The opening of §3 states that the minimum order for sufficiently large $`n`$ is $`(n+m)(m+1)`$ and that the minimizer is unique, <https://cqnuj.cqnu.edu.cn/cqsfdxxbzrb/article/pdf/180514#page=2>. The product attains this order. We could not find a derivation in that paper for general fixed $`m`$.

The [following page](https://cqnuj.cqnu.edu.cn/cqsfdxxbzrb/article/pdf/180514#page=3) conjectures an order formula using the smaller of $`(m+1)(n+m)`$ and $`(m+3)n+m-1`$, with the additional candidate $`n(3m+2)/2`$ when $`n`$ is even. The comparisons below use those same candidates. A formula for the order would still leave the classification of graphs attaining it.

## Earlier results and constructions

**Two moves.** Jiangdong Liao, Shihui Yang and Yong Deng, *On Connected 2-Kₙ-Residual Graphs*, Mediterranean Journal of Mathematics **10** (2013), 625–641, <https://doi.org/10.1007/s00009-012-0230-4>, treated two moves. The product is the unique minimizer in particular for $`n\ge7`$. For the exceptional second graph at $`n=6`$ see also the statement of Theorem 2.5(2) in Xu, Duan and Yang, <https://www.tandfonline.com/doi/pdf/10.1080/16583655.2020.1858603#page=4>.

**Three moves.** See also Jiangdong Liao and Ming Luo, <https://doi.org/10.1007/978-1-4471-2386-6_10>, and Huiming Duan, Bo Zeng and Zhi Dou, <https://www.ort.shu.edu.cn/CN/Y2014/V18/I2/59>. Kai Xu, Huiming Duan and Shihui Yang, *Three multiply connected Kₙ-residual graphs*, Journal of Taibah University for Science **14** (2020), 1686–1699, <https://doi.org/10.1080/16583655.2020.1858603>, report product uniqueness for $`n\ge7`$ except $`n=8`$. At $`n=8`$ their abstract mentions a unique graph of order 44 outside the product family, <https://www.tandfonline.com/doi/pdf/10.1080/16583655.2020.1858603#page=2>. Any such uniqueness must be restricted to the additional graph, since $`K_4\square K_{11}`$ also has order 44. The clique substitution below supplies a second graph of that order.

**A restriction on the minimum degree.** Xu, Duan and Yang give the family $`G^m_{n,t}`$ in (2.2), <https://www.tandfonline.com/doi/pdf/10.1080/16583655.2020.1858603#page=3>. Their Theorem 2.5(1), <https://www.tandfonline.com/doi/pdf/10.1080/16583655.2020.1858603#page=4>, attributes the result for $`\delta(G)=n`$ and $`t=1`$ to Liao, Yang and Deng, reference [9] at <https://www.tandfonline.com/doi/pdf/10.1080/16583655.2020.1858603#page=15>. The product has degree $`n+2m-1`$.

**Fixed target.** Jiangdong Liao and Shihui Yang, *Two Improvements on the Erdös, Harary and Klawe Conjecture*, Mediterranean Journal of Mathematics **12** (2015), 263–279, <https://doi.org/10.1007/s00009-014-0417-y>, give clique substitution in Improvement 1. In Improvement 2 they fix $`n\ge3`$ and let $`m`$ grow. They obtain minimum order $`(m+3)n+m-1`$ for $`m\ge\phi(n)`$ and uniqueness for $`m\gt\phi(n)`$. See the abstract at <https://eurekamag.com/research/111/144/111144962.php>. The theorem proved here fixes $`m`$ and lets $`n`$ grow.

## When does the product become the unique minimum?

Let $`P(m)`$ be the least positive integer $`N`$ such that for every $`n\ge N`$ the product $`K_{m+1}\square K_{n+m}`$ is the unique connected minimizer. For every $`m\ge1`$,

```math
1+\max\left\{2(m+1),\left\lfloor\frac{m^2+1}{2}\right\rfloor\right\}
\le P(m)\le 2m(m+1)+1.
```

The theorem gives the upper bound. Two earlier constructions give the lower bounds.

**A tie at $`n=2(m+1)`$.** Take the connected $`m`$-$`K_2`$-residual graph of order $`3m+2`$ in Example 3 of Erdős, Harary and Klawe, <https://users.renyi.hu/~p_erdos/1980-37.pdf#page=6>. Replace each vertex by a clique of order $`m+1`$ and each original edge by all edges between the corresponding cliques. A move removes exactly the cliques over one closed neighborhood. Hence the graph stays nonempty before move $`m`$ and ends in $`K_{2(m+1)}`$. Its order is $`(3m+2)(m+1)`$, the product order. It is connected. For $`m\gt1`$ the original graph is nonregular, and a vertex of degree $`d`$ gives vertices of degree $`(m+1)(d+1)-1`$, so the new graph is nonregular too. For $`m=1`$ start with the 5-cycle, in which any move leaves a single edge. The complement of its clique substitution contains a 5-cycle, whereas the complement of $`K_2\square K_5`$ is bipartite. Thus the two graphs differ in every case. In particular $`P(1)=5`$, so the strict inequality in the theorem cannot be relaxed for all $`m`$.

**A quadratic obstruction.** For $`m\ge3`$ take $`n=\lfloor(m^2+1)/2\rfloor`$. Use the $`t=1`$ construction of (2.2) cited above. Start with four disjoint $`n`$-cliques $`A_0,A_1,B_0,B_1`$ and $`m-1`$ disjoint cliques $`C_2,\ldots,C_m`$ of order $`n+1`$. In each $`C_i`$ mark two distinct vertices $`a_i,b_i`$. Add all edges between

```math
A_0\cup A_1\cup\{a_2,\ldots,a_m\}
\quad\text{and}\quad
B_0\cup B_1\cup\{b_2,\ldots,b_m\}.
```

There are no other edges. The graph is connected. An unmarked vertex of $`C_i`$ has degree $`n`$, whereas a marked vertex has larger degree. Thus this graph differs from the regular product.

An independent set meets at most one of the two displayed sides. Choose that side, or either side if it meets neither. Extend the set to one vertex from each of the two main cliques on that side and one compatible vertex from each $`C_i`$. Hence no sequence stops early. An independent $`m`$-set must use a main clique, since there are only $`m-1`$ cliques $`C_i`$. If it uses one main clique, the other main clique on the same side survives intact and nothing else survives. If it uses two, exactly one $`C_i`$ is unused. All of that clique survives except the marked vertex on the opposite side. Both remainders are $`K_n`$.

The order difference from the product is

```math
4n+(m-1)(n+1)-(m+1)(n+m)=2n-m^2-1\le0.
```

This gives the second lower bound for $`m\ge3`$. For $`m=1,2`$ the first bound already dominates it. Thus $`P(m)=\Theta(m^2)`$.

The least cutoff for uniqueness alone is at most $`P(m)`$. Two graphs of the product order could both be larger than the minimum. A smaller competitor might itself be the unique minimizer. Neither comparison by itself supplies a lower bound for the cutoff in Conjecture 2.

## Checks on the proof

**Another route to the partition.** The row partition also follows from Xizhi Liu, Sijie Ren and Jian Wang, *Positive Codegree Andrásfai–Erdős–Sós Theorem for the Generalized Triangle*, <https://doi.org/10.1002/jgt.70012>, Theorem 1.2 at <https://arxiv.org/pdf/2411.07090#page=2>. Put $`r=m+1`$, $`s=r(r-1)`$ and $`v=|V(G)|`$. Make the independent $`r`$-sets of $`G`$ the edges of a hypergraph. Every $`(r-1)`$-set lying in an edge has exactly $`n`$ possible extensions. Any two distinct extensions are adjacent in $`G`$, since the residual is complete. No third hyperedge contains both, excluding the generalized triangle.

The disjoint $`n`$-cliques and the order ceiling give $`rn\le v\le rn+s`$. Thus $`v\ge(r-1)(2r+1)/2`$ and $`n\gt 2v/(2r+1)`$ since $`n\gt2s`$. The theorem yields an $`r`$-partite hypergraph for $`r\ge3`$. For $`r=2`$ this is the triangle-free graph case of Andrásfai, Erdős and Sós cited on the same page. Every nonadjacent pair in $`G`$ extends to a hyperedge, so each part is a clique of $`G`$. After choosing an edge and omitting one of its vertices, all $`n`$ extensions lie in the omitted part. Hence every part has size at least $`n`$. The proof here gives a direct clique argument and then determines the sizes and the edges between the parts.

**Why exact residual sizes matter.** For $`r\ge3`$ take $`r`$ disjoint cliques of size $`n+1`$, mark one vertex in each and join the marked vertices pairwise. This graph is connected and every independent set extends to size $`r`$ by choosing unmarked vertices. A transversal missing one row has $`n`$ completions if it uses a marked vertex, and $`n+1`$ otherwise. The graph has order $`r(n+1)`$, below the proposed minimum. Replacing equality by a lower bound on the number of completions would therefore invalidate the theorem.

**Degree and counting checks.** In (2) the bound for each step holds conditional on the entire history. Summing the probabilities for a fixed neighbor uses a union bound. The expected number of survivors uses linearity of expectation. Neither step assumes independent random choices. The estimate uses $`s-d_k`$ for the external degree of a vertex in row $`k`$. Keeping $`d_k`$ in the denominator yields the nonnegative term $`D(s-D)`$ in the subsequent calculation.

Equation (3) gives constant degrees into a small row. For (4) the third row need not be small. The count from its side uses the degrees into the two small rows. The reverse count follows by deleting a vertex in a small row and using equality of the two surviving orders. Finally, a deficient component of size $`p`$ receives a distinct surplus row since two deficient neighbors of one row would already be adjacent by (4). For $`r=2`$ the two-row count and connectedness suffice once the rows are known.

## Limits of the review

The source review covered the original paper, its citation records, related residual graph papers in English and Chinese, and work on independent-set extensions and hypergraph codegrees. The full texts of the two Mediterranean Journal of Mathematics papers were unavailable to us. The descriptions above use their bibliographic records, available abstracts and the indicated later theorem statements. The citation indexes were incomplete. We found no general proof in the material checked and cannot rule out an unpublished or unindexed proof of the 2012 announcement.

OpenAI Codex checked the mathematical arguments and the earlier literature internally. A later [Lean formalization](FORMALIZATION.md) checks the theorem and the cutoff bounds. There has been no external refereeing.
