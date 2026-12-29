# Strong edge coloring from the subgraph on vertices of degree five

[Mikita Aharodni](https://github.com/qqhgdkktu) with OpenAI Codex, 29 December 2026

[Issue 339](https://github.com/1337isnot1337/solved-conjectures/issues/339) · [Finite check](check_core.py)

**Research candidate.** The proof uses a finite enumeration. The unrestricted 29-color problem remains open here.

Let $`G`$ be a finite simple graph of maximum degree at most five. Write $`F`$ for the subgraph induced by its vertices of degree five and $`h(x)=d_F(x)`$ for $`x\in V(F)`$. Put

```math
m(F)=\max_{xy\in E(F)}(h(x)+h(y)),
```

taking the empty maximum to be zero. A strong edge coloring partitions the edges of $`G`$ into induced matchings.

**Theorem.** Each row gives a sufficient condition for the indicated number of colors.

| Upper bound m on m(F) | Colors K |
| --- | --- |
| 1 | 25 |
| 3 | 26 |
| 4 | 27 |
| 6 | 28 |
| 7 | 29 |

In the 27- and 29-color rows one may allow the edges $`xy\in E(F)`$ with $`h(x)+h(y)>m`$ to form an induced matching. All degrees are computed before any deletions.

In particular, 26 colors suffice when $`F`$ is a matching, 27 when $`\Delta(F)\le2`$, and 28 when $`\Delta(F)\le3`$. The first row means that $`F`$ has no edges. The [separate Ore-degree argument](ORE.md) improves that row to 24 colors.

## The local inequality

Put $`H=L(G)^2`$. Two vertices of $`H`$ are adjacent if their edges meet or an edge of $`G`$ joins their endpoints. We keep all these conflicts when restricting to any set of edges. For $`e=xy`$ let

```math
\begin{aligned}
X_e&=(N_G(x)\cup N_G(y))\setminus\{x,y\},
\\ t_e&=|N_G(x)\cap N_G(y)|,
\\ \ell(e)&=4t_e+|E(G[X_e])|.
\end{aligned}
```

Write $`D_e=\sum_{z\in X_e}(5-d_G(z))`$. The closed neighborhood of $`e`$ in $`H`$ consists of the edges meeting $`X_e\cup\{x,y\}`$. Summing degrees there and subtracting the number of internal edges gives

```math
\begin{aligned}
&d_H(e)=\sum_{z\in X_e}d_G(z)-|E(G[X_e])|,
\\ &d_H(e)+\ell(e)
\\ &\qquad=5(d_G(x)+d_G(y)-2)-D_e-t_e.
\end{aligned}
```

Writing $`a=d_G(x)\ge b=d_G(y)`$, we obtain

```math
d_H(e)+\ell(e)\le
\begin{cases}
30+h(x)+h(y) & a=b=5,
\\ 31+h(x) & a=5,\ b\le4,
\\ 30 & a\le4.
\end{cases}
```

Indeed, for two degree-five ends there are $`10-h(x)-h(y)`$ incidences from them to neighbors of degree below five. Each such neighbor contributes at least one to $`D_e`$, and a repeated incidence is covered by $`t_e`$. For degrees five and four, $`x`$ has $`4-h(x)`$ other neighbors of degree below five. Smaller degree sums give at most 30 directly. This accounts for the coefficient four on triangles.

## A finite fact about cliques

Give $`e`$ weight $`w(\ell(e))`$, where $`w(j)=3/(17+3j)`$. For a clique $`Q`$ in $`H`$ call a vertex of $`G`$ saturated if five edges of $`Q`$ meet it. Let $`C`$ consist of the edges of $`Q`$ with two saturated ends, regarded as a graph on their endpoints.

**Finite lemma.** Suppose $`\ell(e)\le9`$ throughout $`Q`$ and its total weight exceeds two. Then some $`xy\in E(C)`$ satisfies $`d_C(x)+d_C(y)\ge4`$. For $`b`$ the smaller of two and the maximum matching size in $`C`$,

```math
\sum_{e\in Q} w(\ell(e))\lt 2+\frac{b}{25}.
```

The verification is given below.

## Paying for the excess at saturated vertices

Fix a row of the table. Define $`s_K=\lfloor3K/2\rfloor-1/3`$, so that

```math
s_K=30+m+17/3.
```

For the moment require $`h(x)\le m-1`$ at every vertex of $`F`$. Consider a clique $`Q`$ of edges of conflict degree at least $`K`$ in $`H`$, with $`h(x)+h(y)\le m`$ on its edges belonging to $`F`$. We claim

```math
\sum_{e\in Q}\frac{1}{s_K-d_H(e)}\le2.
```

By the local inequality, $`d_H(e)+\ell(e)\le30+m`$. Thus $`\ell(e)\le c=30+m-K\le8`$ and each summand is at most $`w(\ell(e))`$. If the claim fails, the finite lemma applies. Since $`C\subseteq F`$ and all its edges belong to $`Q`$, the conclusion about the degree sum excludes $`m=1,3`$.

Choose $`b`$ disjoint edges in $`C`$. At each endpoint $`x`$ of these edges all $`5-h(x)`$ edges from $`x`$ to vertices of degree below five belong to $`Q`$. No such edge is counted at two endpoints. For each of them put $`p=m-1-h(x)\ge0`$. The local inequality gives

```math
\begin{aligned}
d_H(e)+\ell(e)&\le30+m-p,
\\ \ell(e)+p&\le c,
\\ \frac{1}{s_K-d_H(e)}&\le w(\ell(e)+p).
\end{aligned}
```

Since $`w`$ is decreasing and convex, the saving on that edge is at least $`w(c-p)-w(c)`$. Put

```math
f(h)=(5-h)\big(w(c-(m-1-h))-w(c)\big).
```

For each chosen edge, minimize $`f(i)+f(j)`$ over $`1\le i,j\le5`$ with $`i+j\le m`$. Direct substitution gives the following minima.

| m | c | Minimizing pair | Minimum saving |
| --- | --- | --- | --- |
| 4 | 7 | 2, 2 | $`27/665`$ |
| 6 | 8 | 3, 3 | $`72/1435`$ |
| 7 | 8 | 3, 4 | $`1233/22960`$ |

Each exceeds $`1/25`$. The total saving exceeds $`b/25`$, contradicting the finite lemma's upper bound on the excess. This proves the claim.

## Coloring and exceptions

We use the [coloring criterion of Davis and Codex](critical-partitions.md#a-coloring-criterion), based on the switches of [Liu, Wang and Shao](https://arxiv.org/pdf/2612.33441v1#page=3). For a finite simple graph $`J`$ of maximum degree below $`s_K`$, it suffices for $`K`$-colorability that every clique on vertices of degree at least $`K`$ have reciprocal sum at most two with degrees in $`J`$.

If $`m(F)\le m`$, then $`h(x)\le m-1`$ since a nonisolated vertex has a neighbor of positive degree. The local inequality bounds every conflict degree by $`30+m\lt s_K`$. Our claim therefore applies directly to $`J=H`$.

For the two rows allowing exceptions, let $`M`$ be the exceptional edges. For $`m=7`$, the condition $`h(x)\le m-1`$ is automatic. For $`m=4`$, any vertex of $`F`$ with degree at least four would have all its incident edges in $`M`$, contradicting the matching condition. Extend $`M`$ to a maximal independent set $`I`$ of $`H`$. Every survivor in $`J=H-I`$ has lost at least one neighbor, and $`s_{K-1}=s_K-1`$ since $`K`$ is odd. Hence $`\Delta(J)\lt s_{K-1}`$. Every clique tested in $`J`$ for $`K-1`$ consists of edges of original conflict degree at least $`K`$, contains no exception and has reciprocal sum no larger than in the claim. Color $`J`$ with $`K-1`$ colors and give $`I`$ the last color. In particular every conflict witnessed by an edge of $`I`$ is still present in $`J`$.

## Verification of the finite lemma

First attach separate new leaves to fill every original vertex up to degree five. Then repeatedly double the graph and join corresponding vertices of degree below five until all degrees are five. In an original copy of the first graph the new leaves are pairwise nonadjacent. The neighborhoods of the original vertices remain fixed after the leaf step, so losses and conflicts on original edges are unchanged. The completion is used only for the finite lemma.

We use the [enumeration of Davis and Codex](degree-five-31.md#enumerating-the-heavy-cliques) and its [source](enumerate_31.cpp). The only change replaces the triangle multiplier five by four in the loss function. The cap nine, weight function, upward rounding and threshold stay fixed. Only the coverage by models is used here. The overlap and list coloring checks of the 31-color proof are unnecessary.

For clarity, the coverage argument still works with the changed loss. Mark the edges of $`Q`$ red and choose a red edge $`vi`$ maximizing the sum of red degrees at its ends. The red edges meeting $`N_G(v)`$ but not incident with $`v`$ form $`D_v`$, and similarly for $`D_i`$. Their union is $`Q\setminus\{vi\}`$. For the weight sum $`W`$, one orientation has

```math
w(\ell(vi))+2W(D_v)-W(D_v\cap D_i)\gt2
```

by averaging. The enumeration fixes the radius-two neighborhood at $`v`$ up to permutations and tries the possible sets $`D_v`$ with their forced connectors. For each surviving orientation it tries the red spokes and completes the red edges on outside vertices. Each additional edge must see every red spoke, hence must meet an outside neighbor of $`i`$. There are at most four such neighbors with at most four free places each. The completion tries existing and new endpoints and all missing conflict witnesses as in the linked enumeration. Throughout, the loss for a fixed red edge can only increase as host edges are exposed. Consequently the cap test and all upper bounds based on positive edge weights and fixed positive score coefficients remain valid. Red degree, capacity and symmetry tests are unchanged.

Every violating clique therefore occurs as the entire red set of a model embedded in the completion. Extra host edges can only decrease the weight sum. The graph $`C`$ depends only on the red set. [The checker](check_core.py) recomputes losses, conflicts, central degrees, disjoint pairs and rational weights on every output record, including repetitions.

| b | Records | Largest weight sum |
| --- | --- | --- |
| 1 | 6 | $`6601119/3294980`$ |
| 2 | 3228 | $`91581/44080`$ |

Both maxima are strictly below $`2+b/25`$. The checker also verifies the three savings in the proof. To reproduce using Python 3 and a C++20 compiler, run the following in this directory.

```sh
CXX=clang++ python3 check_core.py
```

With Apple Clang 21 and Python 3.14 the modified enumeration visited 114,974,570 search nodes and 69,396 extension nodes. Its 3,234 records have SHA-256
`7b08cccf2db68fb14bbc5dd5da9fa9a162a1d30c2025d06193a67977df7c8f5d`.
The stream agrees with the earlier one despite the changed search. An actual realization can have additional triangles. The proof uses monotonicity of the new loss in that realization.

## A limit of the direct 29-color test

The degree-sum threshold seven cannot simply be raised to eight in the reciprocal-sum argument. Here is a clique violating that sufficient condition with $`\Delta(F)=4`$. A failure of this test does not rule out a 29-coloring.

On vertices $`a,\ldots,l`$ take the fourteen red edges in the first line and the six other edges in the second.

```text
ab ac ad ae cf bg bh bi ci bj cj ki kj li
dk dl ek el fg fh
```

Prescribe degree five at every original vertex except $`g`$, which has degree four. Attach private neighbors so that each original vertex has exactly four neighbors of prescribed degree five. Then fill any remaining slots with private neighbors of prescribed degree four. Give each new neighbor its prescribed degree by adding private leaves. This constructs a simple graph with $`m(F)=8`$.

The red edges conflict pairwise already on the twelve vertices. In the displayed order, the local identity above gives their full conflict degrees as

```text
36 36 36 36 38 34 37 35 35 35 35 34 36 36
```

For example, the edge $`cf`$ has eight other neighbors at its ends, six of degree five and two of degree four. These eight vertices are independent, giving $`6\cdot5+2\cdot4=38`$. At $`K=29`$ the sum of $`3/(128-3d_H(e))`$ over this clique is $`363507/177905\gt2`$.

## Scope and related work

[Hu, Kong and Xue](https://arxiv.org/pdf/2611.25381v1#page=1) give 28 colors for loopless multigraphs of Ore-degree at most nine. In simple graphs of maximum degree at most five their condition is exactly the first row. The [24-color proof](ORE.md) uses the degrees of the red endpoints to sharpen the first row. [Lu, Liu and Hu](https://doi.org/10.1016/j.dam.2023.11.023) give 29 colors for maximum average degree below $`22/5`$. For example, two copies of $`K_{4,4}`$ with a perfect matching joining one side of the first copy to one side of the second have average degree $`9/2`$ and $`F`$ a matching. [Garcia, Lidický and Methuku](https://hexagonmath.org/pdf/2612.03776v1#page=2) give an integral result for sufficiently large maximum degree and a fractional result at every positive maximum degree. The [31-color theorem](degree-five-31.md) and [small restrictions](LAYERS.md) concern different ranges. The present proof imposes no size bound. It gives no conclusion for general 5-regular graphs. No priority claim or Lean verification is intended.
