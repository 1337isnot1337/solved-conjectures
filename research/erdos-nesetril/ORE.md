# The sharp strong chromatic index bound at Ore-degree nine

[Mikita Aharodni](https://github.com/qqhgdkktu) with OpenAI Codex, 29 December 2026

[Issue 339](https://github.com/1337isnot1337/solved-conjectures/issues/339) · [Local bounds](CORE.md) · [Degree-six case](ORE-SIX.md) · [Enumeration](check_ore.py) · [Degree assignments](ore_roles.hpp)

**Theorem (research candidate).** Let $`G`$ be a finite loopless multigraph, with parallel edges counted in the degrees. If $`d_G(x)+d_G(y)\le9`$ on every edge $`xy`$, then $`G`$ admits a **strong edge coloring with at most 24 colors**. Edges at distance one or two in the line graph must have different colors, including parallel copies.

The Ore-degree is the maximum sum of endpoint degrees on an edge, taken as zero for the empty edge set. This theorem gives the $`\theta=9`$ case of the [Chen–Huang–Yu–Zhou conjecture](https://doi.org/10.1016/j.disc.2019.111779) as stated in [Hu, Kong and Xue, Conjecture 1.2](https://arxiv.org/pdf/2611.25381v1#page=2). Their Theorem 1.3 gives 28 colors at Ore-degree at most nine, including loopless multigraphs. At maximum degree at most five, the hypothesis means that the vertices of degree five are independent. There is no separate maximum-degree hypothesis here.

The bound is sharp. Replace the vertices of a five-cycle by independent sets of sizes $`3,2,2,2,2`$ in cyclic order and join consecutive sets completely. The only vertices of degree five are in the two nonadjacent parts next to the part of size three. The Ore-degree is nine. Any two edges of the cycle share a vertex or are joined by a cycle edge, and complete joins ensure that all 24 edges of the blow-up conflict pairwise.

## Parallel edges

We sharpen the count in [Hu, Kong and Xue, Claim 3.1](https://arxiv.org/pdf/2611.25381v1#page=5) by using the endpoint degree sum. If two edges have the same endpoints $`x,y`$, delete one copy $`e`$. This preserves the Ore-degree bound. The other copy still witnesses every conflict between remaining edges that used $`e`$. Let $`a=d_G(x)\ge b=d_G(y)`$ before deletion. At most $`a+b-3`$ other edges meet these endpoints. At $`x`$, at most $`a-2`$ other neighbors each contribute at most $`8-a`$ further edges, and likewise at $`y`$. Thus the number of conflicts of $`e`$ is at most

```math
\begin{aligned}
 &a+b-3+(a-2)(8-a)+(b-2)(8-b)
\\ &\qquad=1+(a-2)(9-a)+(b-2)(9-b)
\\ &\qquad\le 1+12+10=23,
\end{aligned}
```

since $`2\le b\le4`$ and $`a+b\le9`$. Once the smaller graph has a strong 24-edge-coloring, one color is available for $`e`$. Induction reduces the problem to **simple graphs**, as assumed in the rest of the proof.

## Reduction to two kinds of cliques

Put $`H=L(G)^2`$. Two edges conflict when they meet or an edge of $`G`$ joins their endpoints. These are precisely the adjacencies in $`H`$, so a proper coloring of $`H`$ gives a strong edge coloring of $`G`$. Degrees in $`H`$ always refer to the full host.

For $`e=xy`$ write $`a=d_G(x)\ge b=d_G(y)`$. Use the loss $`\ell(e)=4t_e+|E(G[X_e])|`$ from [the local inequality](CORE.md#the-local-inequality), with $`X_e=(N_G(x)\cup N_G(y))\setminus\{x,y\}`$ and $`t_e=|N_G(x)\cap N_G(y)|`$. The identity $`d_H(e)=\sum_{z\in X_e}d_G(z)-|E(G[X_e])|`$ holds at every maximum degree. Count each common neighbor on the side of $`x`$ alone. Since $`b\le4`$,

```math
\begin{aligned}
d_H(e)+\ell(e)
 &\le (a-1)(9-a)+(b-1)(9-b)
\\ &\qquad -(5-b)t_e
\\ &\le 31.
\end{aligned}
```

Indeed the four maxima of the first two terms together for $`b=1,2,3,4`$ are 16, 23, 28 and 31. Thus each end of an edge with $`d_H(e)\ge24`$ has degree between three and six, and every such edge has $`\ell(e)\le7`$.

The [coloring criterion of Davis and Codex](critical-partitions.md#a-coloring-criterion) with $`K=24`$ has parameter $`\lfloor3K/2\rfloor-1/3=107/3>31`$. Thus it suffices to prove that every clique $`Q`$ of $`H`$ consisting of edges with $`d_H(e)\ge24`$ satisfies

```math
\sum_{e\in Q}\frac{3}{107-3d_H(e)}\le2.
```

The weighted criterion uses the switching construction from [Liu, Wang and Shao, proof of Theorem 1, Claims 1 and 2](https://arxiv.org/pdf/2612.33441v1#page=3). Their subsequent numerical bound requires a larger degree gap and is not invoked here.

Call the edges of $`Q`$ red. If any red endpoint has degree six, [the degree-six lemma](ORE-SIX.md) gives the strict inequality by counting the red edges near that endpoint and outside its neighborhood. The remaining case, proved below, has only red endpoints of degrees three, four and five. Other vertices of $`G`$ may still have larger degrees.

## Enumerating potential violations

Suppose the inequality fails in the remaining case. Let $`P`$ be the subgraph induced in $`G`$ by all red endpoints. It has maximum degree at most five, and every red conflict is present in $`P`$ since its witnessing edge joins two red endpoints. Add private leaves and complete $`P`$ to a 5-regular graph as in [the finite lemma](CORE.md#verification-of-the-finite-lemma). No original red edge gains a triangle or an edge inside its $`X_e`$. Write $`\ell_P`$ for the loss in this completion. Since $`P\subseteq G`$ before completion, $`\ell_P(e)\le\ell(e)`$. Thus

```math
\begin{aligned}
\ell_P(e)&\le7,
\\ \frac{3}{107-3d_H(e)}&\le w(\ell_P(e)),
\\ w(j)&=\frac{3}{14+3j}.
\end{aligned}
```

In particular the sum of these upper weights exceeds two. On every red edge the sum of the two red degrees is at most nine, by the Ore-degree bound in $`G`$.

We use the [31-color enumeration](degree-five-31.md#enumerating-the-heavy-cliques) with four parameter changes. The triangle coefficient is four, the loss cutoff is seven, the constant in the weight denominator is 14 and the maximum red degree sum is capped at nine. The following details explain coverage with these parameters.

1. Choose a red edge $`vi`$ maximizing the red degree sum. Let $`D_v`$ consist of the red edges meeting $`N(v)`$ and avoiding $`v`$, with $`D_i`$ defined symmetrically. They cover exactly the other red edges. The two orientations of $`w(\ell_P(vi))+2W(D_v)-W(D_v\cap D_i)`$ average to the total upper weight, where $`W`$ sums the upper weights. Keep the orientation scoring above two.
2. The enumeration tries every graph on the five neighbors of $`v`$ and every multiset of nonempty neighborhoods into these five, up to permutations preserving earlier choices. The multiset fills their remaining degrees. Equal neighborhoods allow the columns of red incidences to be ordered lexicographically. These symmetry choices depend only on incidences. Once $`D_v`$ is chosen, a missing conflict within it forces the edge between the outside endpoints since all edges at the five neighbors are already fixed. The same test for an undecided edge checks that its distinct required connectors would fit.
3. For each possible arm $`i`$ and set of red spokes, the program computes the proposed maximum red degree sum. At a red spoke $`vj`$ the red degree of $`j`$ is one plus its number of incidences in $`D_v`$. This justifies both the arm comparison and the new cap of nine. All red degree bounds remain necessary during extension.
4. Every further red edge has both ends outside the closed neighborhood of $`v`$. It must meet an outside neighbor of each red spoke endpoint. For $`i`$ alone there are at most four such neighbors with at most four free places each. The program tries all possible pairs, introducing fresh vertices in order of first use. When a conflict is missing, it tries all possible connectors between outside ends. A connector already inserted can later be selected as a red edge.
5. The loss is monotone as edges are exposed. Orientation coefficients are fixed and positive because the neighborhoods of $`v,i`$ are already known. Hence including all still possible edges, using exposed losses and rounding weights up gives an upper bound for score pruning. Additional weight at an outside vertex is at most its free red capacity times $`w(0)`$. The maximum red degree sum also caps this capacity by the slack on every incident red edge. If its neighborhood misses a red spoke endpoint, its partner must have nonempty neighborhood into the five. The program then also bounds the weight by summing over these possible partners after adding just the pair and testing the orientation. Summing the resulting bounds at the outside neighbors of any red spoke endpoint covers all remaining red edges.

Therefore a violating clique occurs as the entire red set of an output model. All edges of this model between red endpoints belong to $`G`$ in the corresponding embedding. The 5-regular completion does not introduce edges between original vertices.

## Recovering the possible host degrees

For an output model restrict to the graph $`R`$ it specifies on red endpoints, retaining connectors. It is enough to use this subgraph, which can omit some edges of $`P`$. For each vertex $`v`$ put $`p_v=d_R(v)`$. Call a vertex high if its degree in $`G`$ is five, and low otherwise. High vertices are independent. Every $`v`$ with $`p_v=5`$ is high.

For a partial assignment put $`c_v=4`$ at known low vertices and $`c_v=5`$ elsewhere. Put $`b_v=4`$ at known high vertices and $`b_v=5`$ elsewhere. For each red edge $`xy`$ let $`X=(N_R(x)\cup N_R(y))\setminus\{x,y\}`$ and set

```math
U(xy)=\sum_{z\in X}c_z-|E(R[X])|
       +\sum_{v\in\{x,y\}}(c_v-p_v)b_v.
```

**Claim.** If the partial labels agree with the host, then $`d_H(xy)\le U(xy)`$.

Completing the labels can only decrease $`U`$ because $`c_v\ge p_v`$. For complete labels put $`d_v=d_G(v)`$. Without replacing any degrees, the following is an upper bound.

```math
\sum_{z\in X}d_z-|E(R[X])|
       +\sum_{v\in\{x,y\}}(d_v-p_v)(9-d_v).
```

Every missing neighbor is covered by a free incidence at one of the endpoints, with degree at most $`9-d_v`$. Duplicate counts and ignoring additional internal edges only increase the bound.

In the first sum each $`z\in X`$ is a red endpoint, so $`c_z\ge d_z`$. For $`d_v=4,5`$ the change in the free-incidence term is zero. For $`d_v=3`$, even if the missing neighbors have degree six, replacing the term by $`(4-p_v)5`$ gains $`2+p_v`$. This proves the claim.

The [degree checker](ore_roles.hpp) marks the forced high vertices and their low neighbors and rejects a contradiction. It branches on an undecided vertex, either marking it high and its neighbors low or marking it low. At each step it uses $`u_e=\min(31,U(e))`$. It rejects the branch if some $`u_e\lt24`$ or if the sum of upward-rounded $`w(31-u_e)`$ is at most two. The true assignment of a violating clique would survive every test. No assignment survived.

## Reproduction

[The driver](check_ore.py) checks the source hash, makes the specified changes in a temporary directory, compiles the modified enumerator and tests each record in memory. Scaled weights are $`\lceil 3\cdot10^7/(14+3j)\rceil`$. There are at most 41 terms or units of orientation coefficient, each at most 2,142,858, so these sums fit signed 32-bit integers. Masks use at most 42 bits. The counters use unsigned 64-bit arithmetic. A control on $`K_{2,3}`$ checks rejection at the exact upper sum of 9,000,000 scaled units and acceptance one unit below it.

```sh
python3 ore_six.py
CXX=clang++ python3 check_ore.py
```

The first script verifies the rational estimates in the degree-six case, the parallel-edge count and the sharpness example. The enumeration with Apple Clang 21 and Python 3.14 gave 34 neighbor graphs, 828,395 patterns, 66,074 representatives, 186,629,767 search nodes, 10,286,042 extension nodes and 572,972 models before the degree check. The argument depends on the finite enumeration and the cited switching criterion. It has no Lean verification.

## Scope and review

The literature search included the terms “Ore-degree”, “maximum edge weight”, “strong chromatic index”, the value 24 and the conjecture authors, as well as the earlier work in [#339](https://github.com/1337isnot1337/solved-conjectures/issues/339). The [bipartite problem](https://arxiv.org/abs/2612.15484) has a different graph class. I found no previous proof of this exact bound in the sources checked. This is a bounded search. The proof and programs have had internal checks with Codex, with no external referee report. The other prescribed Ore-degree bounds and the unrestricted 29-color question at maximum degree five are outside this result.
