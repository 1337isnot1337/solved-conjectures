# Odd maximum degree in the strong edge coloring problem

**Research draft, 25 December 2026.** OpenAI Codex and Cinna Davis. This is partial progress on Erdős problem 149. The unrestricted integral bound remains open. There is no claim of priority or formal verification.

* https://www.erdosproblems.com/149
* https://www.proofatlas.ai/open-problems/#problem-erdos-nesetril-strong-edge-coloring-conjecture
* https://github.com/1337isnot1337/solved-conjectures/issues/339

## Statement

Let $`G`$ be a finite simple graph of maximum degree at most an odd integer $`d\ge425`$. Put
```math
D=d^2,\qquad K=d^2+\lfloor d/2\rfloor^2,\qquad X=L(G)^2.
```
Vertices of $`X`$ are edges of $`G`$. Two distinct edges conflict when they meet or an edge joins their endpoints. We keep these conflicts even when coloring just part of the edge set.

**Theorem.** The fractional strong chromatic index of $`G`$ is at most $`K`$. Moreover, the integral strong chromatic index is at most $`K`$ if each component has at most $`2K+2`$ edges. The latter conclusion also holds if in each component deleting one induced matching leaves no three edges forming an induced matching in the original graph. One can choose the size or matching condition separately in each component.

Cheng and Wang prove the full integral bound for $`d\ge1275`$ and the fractional bound $`5d^2/4`$ in all degrees. The point here is the odd-degree correction below their cutoff. The two integral conclusions extend the scope of the repository's component argument. They still leave large connected graphs with many induced matchings to consider.

* Jiawei Cheng and Runze Wang, *The Erdős-Nešetřil conjecture for graphs of large maximum degree*, version 1, Theorem 1.2, Corollary 1.3 and Sections 3–6. https://arxiv.org/html/2612.29989v1
* Youwen Xu, *Sharp bounds, stability, and arithmetic fluctuations for induced pentagons*, version 1, Theorem 1.1. https://arxiv.org/html/2610.40691v1
* The repository's clique lemma and peeling argument. https://github.com/1337isnot1337/solved-conjectures/blob/ead5386e85b4d1df17e8e87ad7bae59b9062d07d/results/erdos-nesetril/PROOF.md

We use the two preprints' computer-assisted inequalities as theorem inputs. We have not independently checked their certificates. We follow Cheng and Wang's five-part extension argument, including the deficit count at the end. The changes below use a clique in place of a nearly complete set of conflicts, Xu's upper bound to obtain larger parts, and a single pairing quota accounting for the whole exterior cut.

The accompanying Python verifier checks only the scalar inequalities. On 25 December 2026 the exact rational checks passed, with minimum margin $`1379/85000000`$ in the five flag rows. It does not verify either preprint or the combinatorial arguments below.

## A weighted clique in a minimal obstruction

Enlarge the graph to a $`d`$-regular graph by repeatedly taking two copies and joining corresponding vertices of degree less than $`d`$. This preserves the old graph as an induced subgraph. In the integral case, take the edge set of an offending original component. In the fractional case, take the entire original edge set. Choose an inclusion-minimal subset $`F`$ of that set still violating the respective conclusion. The host graph below is the regular enlargement. Each vertex of $`X[F]`$ has degree at least $`K`$, since one can otherwise extend a coloring after deleting that vertex. In the fractional case use an integer $`b\ge1`$ and $`bK`$ shades, assigning each vertex $`b`$ shades disjoint from those at every neighbor. A fractional coloring with rational budget exists in this form by rational linear programming. In the integral case fix $`b=1`$.

For $`e\in F`$ set
```math
w_e=(2K-1-d_X(e))^{-1}.
```
These denominators are positive since $`1+d_X(e)\le2D`$. There is a clique $`S\subseteq F`$ with $`\sum_{e\in S}w_e\ge1`$.

Indeed, suppose all clique sums are strictly below one. In the integral case the repository's two finishing criteria and peeling, with $`c=2K`$ and $`R=2`$, apply to $`X[F]`$ in the size case. In the matching case extend the specified matching intersected with $`F`$ to a maximal independent set of $`X[F]`$. Color it with one color. The remaining graph has independence number at most two and satisfies the strict clique inequality at $`c=2K-1`$, since every survivor has lost a neighbor. The second finishing criterion applies with $`p=K-1`$.

For the fractional case let every vertex start with unit demand. On the graph of vertices with positive demand, sample a maximum-cardinality independent set $`I`$ with probability proportional to $`\prod_{x\in I}w_x`$. Write $`p_x=\Pr(x\in I)`$. For $`x\in I`$, the vertices outside $`I`$ with $`x`$ as their only neighbor in $`I`$ form a clique with $`x`$, since two nonadjacent ones could replace it. Swapping $`x`$ with one such vertex $`y`$ multiplies the probability by $`w_y/w_x`$. This is a bijective count of the sets in which $`x`$ is outside with just one neighbor in the set. Their total probability is at most $`(1/w_x-1)p_x`$. Counting neighbors in $`I`$ therefore gives
```math
2\le (1+1/w_x)p_x+\sum_{y\sim x}p_y .
```
Allocate color at the sampled probabilities until some demand reaches zero, remove all saturated vertices, and repeat. At most $`|F|`$ stages are needed. For a vertex saturated last, integration up to the total time $`t`$ gives $`2t\le 1+1/w_x+d_X(x)=2K`$. This is a fractional coloring of cost at most $`K`$, a contradiction.

## A complete five-part core

Give vertices mass $`\ell=1/d`$ and edges or unordered pairs mass $`1/D`$. Use product masses in sums written as integrals. Restrict $`S`$ to $`\lfloor1.25D\rfloor`$ edges if larger. The weight inequality survives because this many edges are at least $`K`$ in number and each has weight at least $`1/K`$. Color the edges of $`S`$ red. In the notation of Cheng and Wang, put
```math
p=\#S/D,\qquad q_e=\frac{D}{2.5D-1-d_X(e)},\qquad Q=\frac1D\sum_{e\in S}q_e.
```
We have $`r=0.799\le q_e\le2`$ by the degree bounds. With $`\tau=\ell-\ell^2/2`$ we have $`Dw_e=q_e/(1-\tau q_e)`$. The chord upper bound on this convex function over $`[r,2]`$ gives
```math
1\le\frac{Q-2r\tau p}{(1-r\tau)(1-2\tau)},\qquad
1-Q\le (2.799-1.598p)/425.
```
Also $`p\ge(1-2\tau)/2>0.49`$.

Let $`P`$ be the number of ordered induced pentagons of the host with red sides divided by $`2(\#S)d^3`$. At each such pentagon with vertices $`w_i`$ in cyclic order, let $`U_i`$ consist of vertices with exactly the neighbors $`w_{i-1},w_{i+1}`$ on the pentagon and both incidences red. Include $`w_i`$ itself. Write $`R`$ for the sum of the masses of their unions over the ordered pentagons divided by the same denominator. Each counted pentagon is induced in the red graph. By Xu's theorem, allowing ten orderings per pentagon,
```math
P\le\frac{3}{2\sqrt2}(p/5)^{3/2}\le\frac{3}{16\sqrt2}<0.133 .
```

For the five rows of Cheng and Wang, Lemma 3.1, write $`L`$ for their linear function of $`p`$ and $`\epsilon,\xi`$ for the tabulated coefficients. The nonconflicting pair count $`Z`$ vanishes, so their equations (3.1) and (3.2) imply
```math
\xi(R-2.415P)\ge-\epsilon-\frac{L^2}{2p}\frac{2.799-1.598p}{425}.
```
Here one can drop the extra nonnegative squares in (3.1) and use $`Q`$ in place of $`Q^*`$. To avoid any degree cutoff in applying Lemma 3.1, first replace every vertex by $`t`$ independent copies and every edge by the complete bipartite graph in its original color, taking $`td\ge1275`$. The closed conflict neighborhood of each lift consists of all lifts of the original closed neighborhood. Thus $`q_e,p,Q`$ are unchanged, and the red set remains a strong clique. An induced pentagon projects injectively since its vertices have distinct open neighborhoods, so pentagon counts scale by $`t^5`$ and the associated part sizes scale by $`t`$. Consequently $`P,R`$ are unchanged as well.

In row order the upper bounds for $`L^2/(2p)`$ are $`1.10,0.664,0.655,0.623,0.625`$ by convexity and endpoint evaluation. Using the left endpoint for the remaining factor, the right side exceeds $`0.04\cdot0.133\xi`$ in each row. For example, in the last row the lower bound is $`0.0036-0.625\cdot0.8814/425>0.04\cdot0.133\cdot0.43`$. Hence $`\xi>0`$ and $`R>2.455P`$.

Fix a pentagon with $`|U|>2.455`$ for $`U=\bigcup_i U_i`$, where bars now denote mass. Consecutive parts are completely joined. Indeed, a missing pair $`y\in U_i,z\in U_{i+1}`$ gives two nonconflicting red edges $`yw_{i-1},zw_{i+2}`$. Write $`v_i=|U_i|`$, $`\delta_i=1-v_{i-1}-v_{i+1}\ge0`$ and $`\delta=\sum\delta_i<0.09`$. Solving the five equations gives
```math
v_i=0.5-\delta/2+\delta_{i-2}+\delta_{i+2}\ge0.455+\delta_{i-2}+\delta_{i+2}.
```
The mass of incidences at $`U`$ other than those between consecutive parts is
```math
E_U=\sum_i v_i\delta_i=\delta/2-\delta^2/2+2\sum_i\delta_i\delta_{i+2}\le0.045.
```
The cyclic product sum is at most $`\delta^2/4`$. To see this, merge two positive entries that are not multiplied together onto whichever has the larger neighbor sum. Repeat until at most two adjacent entries in the product graph remain.

## Enlarging the core and pairing standard edges

Enlarge $`U_i`$ to $`A_i`$ by adding all vertices outside $`U`$ missing mass at most $`0.046`$ from $`U_{i-1}\cup U_{i+1}`$. These tests are disjoint since $`3\cdot0.455-2\cdot0.046>1`$. Put $`A=\bigcup A_i`$, $`O=V(G)\setminus A`$, $`h_i=|A_i\setminus U_i|`$ and $`h=\sum h_i`$. Write $`m`$ for the mass of missing pairs in consecutive parts of $`A`$. Then
```math
2h\le\delta+0.046h/0.455,\qquad h<0.0475,\qquad
m\le0.046h+h^2/4<0.00275.
```
Indeed each original part $`U_i`$ has at most $`v_i\delta_i`$ available incidence mass for new neighbors. Divide by $`v_i`$ and sum, charging at most $`0.046h`$ for missing incidences. For the new-new pairs use the cyclic product bound.

A **standard** edge joins consecutive parts of $`A`$. Let $`M`$ be their mass. Write $`I`$ for the mass of other edges inside $`A`$ and $`B`$ for the mass of edges from $`A`$ to $`O`$. Call these latter two types exceptional. Each new vertex has neighbor mass at least $`1-0.09-0.046=0.864`$ in the two adjacent original parts. Thus
```math
E=2I+B\le0.045-0.728h.
```
For $`u\in A_i`$ let $`m_u`$ be its missing neighbor mass in the adjacent parts and $`j_u`$ its exceptional degree in vertex mass. With $`a_i=|A_i|`$, $`a=\min a_i`$, $`k_i=1-a_{i-1}-a_{i+1}`$ we have
```math
m_u\le0.046+h<0.094,\qquad
j_u=k_i+m_u\le \delta_i+0.046,
```
and $`j_u\le\delta_i`$ on $`U_i`$. Write $`k=\sum k_i`$, $`c_i=a_i-1/2`$ and $`\mathcal Q=\sum c_ic_{i+1}`$. As in Cheng and Wang (5.1),
```math
\begin{aligned}
c_i&=k_{i-2}+k_{i+2}-k/2,\qquad
\mathcal Q=k^2/4-\sum k_i k_{i+2},
\\ M&=1.25-k/2+\mathcal Q-m,\qquad
E=k/2-2\mathcal Q+2m .
\end{aligned}
```
If $`p_+,p_-`$ are the sums of positive and negative parts of the deficits, then $`ap_+\le E`$, $`ap_-\le2m`$ and $`a\ge0.5-(p_++p_-)/2`$. Applying the cyclic product bound separately to both signs gives $`\mathcal Q\ge-p_+p_-/2\ge-Em/a^2\ge-0.5m`$.

For each missing pair $`u\in A_i,v\in A_{i+1}`$ form two pairs of nonconflicting standard edges $`ux,vy`$ with $`x\in U_{i-1}, y\in U_{i+2}`$. Use each edge at most once. We give the bounds for the greedy procedure of Cheng and Wang, Lemma 5.1. Direct the choices toward $`x,y`$ and cap the number entering each original vertex $`z`$ from each adjacent part at $`\lfloor(0.29-2m_z)d\rfloor`$. The vertices already at this cap in a target part have mass at most $`2m/(0.29-\ell)<0.02`$. Indeed, for that set $`W`$ the entering edges have mass at least $`(0.29-\ell)|W|-2\int_W m_z`$ and at most $`2(m-\int_W m_z)`$, since the missing pairs generating these edges avoid the target part.

For $`x`$, excluding the neighbors of $`v`$ leaves at least $`0.455-0.046`$ by the formula for $`v_{i-1}`$. For $`y`$, excluding the neighbors of $`u,x`$ leaves at least the same by the formula for $`v_{i+2}`$. In either choice, nonneighbors of the source and used outgoing edges cost at most twice its missing mass. For this count, outgoing edges already chosen toward the target part come from missing pairs on the other side of the source. Including used incoming edges costs at most $`0.29`$ in all, by the cap. Thus both choices are possible. Between any two consecutive parts, missing pairs and used edges together have mass at most $`2m`$. Inside $`U`$ the used edges have total mass at most $`0.092h`$, since only a missing pair with an original endpoint contributes and it uses at most two such edges.

## One quota for the entire cut

For $`v\in O`$ put $`s_i=|N(v)\cap A_i|`$, $`W=W_v=\sum s_i`$. We will pair some cut edges $`uv`$, $`u\in A_i`$, with unused standard edges inside $`U`$ between $`U_{i-2},U_{i+2}`$ avoiding all neighbors of both endpoints. Process the exterior vertices in nonincreasing order of $`W`$. After each prefix the quota for the total number of pairs is
```math
\left\lceil d\sum_{v\text{ in prefix}}g(W_v)\right\rceil,
\qquad g(W)=0.9W-0.7W^2.
```
At most $`(g(W)+\ell)d<0.292d`$ pairs are required at a single vertex, and no more than its actual cut degree since $`g(W)\le W`$. At any point there the mass of used standard edges inside $`U`$, including the earlier pairs for missing adjacencies, is at most
```math
0.092h+(0.9-0.7W)(0.045-0.728h)+\ell^2\le0.045(0.9-0.7W)+\ell^2.
```

**Two large opposite parts.** Suppose $`s_i,s_{i+2}\ge0.39`$. The nonneighbors of $`v`$ in $`U_i\cup U_{i+2}`$ have mass $`X>0.046`$, since $`v`$ was not added to $`A_{i+1}`$. Also $`X\le0.22+h<0.268`$. Pair these possible first endpoints with nonneighbors in $`U_{i-1}`$ or $`U_{i+3}`$, respectively. Each corresponding second set has mass at least $`0.455-X`$, since the remaining neighbor budget at $`v`$ is at most $`X+\delta_{i+1}`$. Hence we have candidate mass at least $`X(0.455-X)\ge0.046\cdot0.409`$, greater than the used mass since $`W\ge0.78`$. Choose an unused edge. Its endpoints exclude total mass at most $`0.09`$ in the opposite cut part, leaving at least $`0.30`$ for the cut endpoint, above the quota.

**Other vertices.** Process cut edges in order of nonincreasing $`s_i`$, taking those to $`U_i`$ before others to the same part. For a cut edge to $`u\in A_i`$ let $`b_1\ge b_2`$ be the two opposite neighbor masses $`s_{i-2},s_{i+2}`$. We have $`b_1\le0.39`$, since if $`b_1>s_i`$ its edges were already paired and $`b_1<0.292`$. The two target parts in $`U`$ have masses at least $`0.455+\delta_i`$. Their common nonneighbors of $`u,v`$ give candidate mass at least
```math
(0.409-b_1)(0.455-b_2).
```
Indeed the total additional loss to $`u`$ is at most $`\delta_i+0.046`$, with the smallest product obtained by placing the extra $`0.046`$ on the smaller residual side. If $`b_1\ge0.34`$ we may replace $`0.409`$ by $`0.455`$, since $`s_i\ge b_1`$ leaves at least $`0.34-h>0.292`$ in $`U_i`$ and we only reach cut edges there.

Here are details that the candidate mass exceeds $`0.045(0.9-0.7W)+\ell^2`$.

* If $`b_1+b_2\le0.292`$, the product is at least $`(0.409-0.292)0.455`$ by concavity.
* If $`b_1+b_2>0.292`$ and $`b_1\le0.292`$, we have $`s_i\ge b_2`$ by the processing order, so take $`W\ge b_1+2b_2`$. The margin decreases in each variable and is positive at $`b_1=b_2=0.292`$.
* Otherwise $`b_1\ge0.292`$, $`s_i\ge b_1`$ and $`W\ge2b_1+b_2`$. The margin decreases in $`b_2`$, so set $`b_2=\min(b_1,1-2b_1)`$. Up to $`b_1=1/3`$ the margin decreases and the endpoint product exceeds $`0.0092`$. Above $`1/3`$ the product is concave on each of $`[1/3,0.34]`$ and $`[0.34,0.39]`$, using the improved first factor on the second interval. All endpoint products exceed $`0.0092`$, while $`0.009+\ell^2<0.00901`$.

This proves the quota. Put $`S_0=\int_O W_v(1-W_v)`$. Continue pairing greedily until maximal, allowing mates anywhere in the corresponding two opposite parts of $`A`$, except that for $`W_v<0.05`$ both mate endpoints must lie in $`U`$. Also allow mates in the opposite parts of $`A`$ for an edge internal to one part, always requiring nonconflict. If $`T`$ is the final mass of exceptional edges with mates then
```math
T\ge0.7S_0+0.2B .
```

## Extending the exterior coloring

Precolor $`F\cap E(G[O])`$ by minimality, since the pentagon is in $`F`$. Use mass $`1/(bD)`$ for a shade and write $`f=K/D=1.25-\ell/2+\ell^2/4`$. For each shade $`\alpha`$ let $`Z_\alpha`$ be the vertices in $`A`$ adjacent to endpoints of exterior edges using that shade. Then
```math
\sum_\alpha \frac{|Z_\alpha|}{bD}\le S_0,
```
because a vertex $`v\in O`$ sees at most $`bd(1-W_v)`$ shades on its incident exterior edges.

Give each pair and each unpaired exceptional edge its own set of $`b`$ shades, disjoint across these groups. Color the cut edges with their mates first. For $`uv`$ as above with mate $`xy`$, the forbidden exterior shade mass is at most $`1-W_v+j_u+j_x+j_y`$, omitting unused terms. Indeed, the stars at exterior neighbors of $`v`$ cost at most $`1-W_v`$, and the other three endpoints charge their exterior neighbors. The three part indices are distinct. For $`W_v\ge0.05`$ the bound is at most $`1-0.05+0.09+3\cdot0.046=1.178`$. Otherwise the bound is at most $`1+0.09+0.046`$. Adding the whole cut mass $`B\le0.045`$ still gives less than $`f`$. For the other groups the corresponding bound including all groups is $`4\cdot0.136+2m+I+B<f`$.

The remaining standard edges have mass $`M-4m-T`$ and their palette has mass $`f-2m-I-B`$. Each edge can use shades whose $`Z_\alpha`$ misses both endpoints. If the lists admit disjoint choices of $`b`$ shades each, we are done. Otherwise Hall's theorem applied to $`b`$ copies per edge gives a nonempty family $`R`$ whose union of lists has mass less than $`|R|`$. Let $`r`$ be the mass of remaining standard edges outside $`R`$, $`L`$ the mass of palette shades blocked on all of $`R`$, and $`J=I+B-T`$. Thus
```math
\begin{aligned}
 f&< M-2m+J+L-r=1.25-\mathcal Q-m-I-T+L-r,
 \\ T+r+I+0.5m&\lt L+\ell/2 .
\end{aligned}
```

For a blocked shade, $`Z_\alpha`$ covers $`R`$. For $`Y=U,A`$ put $`y_i=|Y\cap A_i|`$ and write $`P_Y`$ for the mass of pairs in consecutive parts there outside $`R`$, including nonedges. Cheng and Wang (5.7) gives
```math
|Z_\alpha\cap Y|\ge |Y|-\max_i(y_{i-1}+y_{i+1})-P_Y/\min_i y_i .
```
Indeed the uncovered masses $`z_i`$ satisfy $`\sum z_i z_{i+1}\le P_Y`$. The maximum of $`\sum z_i-\sum z_i z_{i+1}/\min y_i`$ on the box $`0\le z_i\le y_i`$ is attained at a corner by separate affinity. There one can delete an entry of any adjacent positive pair without decreasing the objective.

Each list has mass at least $`f-2m-I-B-2\cdot0.136>0.92`$. Hence $`|R|>0.92`$ and $`|Z_\alpha|>0.92`$ for every blocked shade by the degree bound. Consequently $`L\le S_0/0.92<0.049`$. Now
```math
P_U\le0.092h+T+r<0.092h+L+\ell/2<0.055.
```
The cover inequality gives $`|Z_\alpha|\ge1.455-0.055/0.455>1/0.75`$, so $`L\le0.75S_0`$. As $`T\ge0.9S_0`$, this implies $`0.15S_0<\ell/2`$. Substituting again gives $`P_U<0.092h+3\ell<0.0115`$, whence $`|Z_\alpha|>1/0.7`$. Thus
```math
L\le0.7S_0,\qquad J+L\le I+0.8B,\qquad I+0.5m+0.2B<\ell/2.
```
In particular $`E<2.5\ell`$, $`m<\ell`$, $`a>0.488`$ by the bound on $`p_++p_-`$, and $`\mathcal Q\ge-0.03m`$.

## Using the integer deficits

Substituting $`J+L\le I+0.8B`$ in the first Hall inequality yields
```math
f<1.25-0.10k-1.35m-0.60I-r.
```
The number $`k/\ell=5d-2\#A`$ is odd. If $`k=-q\ell<0`$ then $`m\ge0.488\ell\max(1,q/2)`$. A negative part deficit forces at least $`\ell`$ missing mass per vertex there, and $`2m\ge ap_-`$. But $`1.35\cdot0.488\max(1,q/2)-0.10q>0.5`$ for $`q=1`$ and $`q\ge3`$. Hence $`k=\ell`$ or $`3\ell`$. We have $`m<0.297\ell`$ and no negative part deficits. In particular $`\mathcal Q\ge0`$.

**One unit.** Rotate so that $`k_0=\ell`$. Then $`M=f-m`$, $`\mathcal Q=\ell^2/4`$, and the total exceptional incidence mass outside $`A_0`$ in $`A`$ is at most $`2m`$, with at most $`m`$ in each such part. Every cut edge from $`u\in A_0`$ has a mate. For $`W_v<0.05`$, the two opposite original parts each leave common nonneighbor mass at least $`0.455-0.136-0.05`$. Otherwise each opposite enlarged part leaves at least $`0.498-0.136-0.297`$, since neighbors of $`v`$ in each have mass at most $`m/\ell`$. In both cases the product exceeds the unavailable mass
```math
2m+T\le2m+E<1.69\ell.
```
Here $`(0.498-0.136-0.297)^2>1.69/425`$. Every edge within a part also has a mate since $`(0.488-2\cdot0.136)^2>1.69\ell`$. Thus $`J\le2m`$. Every shade satisfies $`|Z_\alpha|\le a_0+2m/\ell<1/0.7`$, so $`L=0`$. The first Hall inequality gives $`f<f-m-r`$, impossible.

**Three units.** Now $`m<0.149\ell`$, $`E<1.8\ell`$, and $`0.496<a_i<0.504`$. Since $`T+r<L+\ell/2\le0.7E+\ell/2`$, we have $`P_A\le5m+T+r<2.505\ell`$. Each blocked shade therefore satisfies
```math
|Z_\alpha|\ge 1.5-1.5\ell-2.505\ell/0.496>1/0.676,
\qquad L\le0.676 S_0 .
```

We check the additional pairing estimate needed here. If $`W_v<0.35`$, all its cut edges have mates. Below $`0.05`$ use the original-part estimate from the one-unit case. Otherwise in the two opposite enlarged parts the common nonneighbors have product at least $`(0.496-0.136-0.35)0.496`$, since total loss is at most $`0.136+0.35`$. This exceeds $`2m+T<2.098\ell`$.

For $`W_v\ge0.35`$, write $`s_i=|N(v)\cap A_i|`$ as before, choosing $`i`$ with maximum $`s_i`$. We show that the unpaired cut degree in vertex mass is at most $`\max(0.049,W_v-0.39)`$.

* If $`s_i<0.418`$, every cut edge from $`u`$ with $`m_u\le0.0145`$ has a mate. For $`u\in A_j`$ the two target part masses are at least $`0.496+k_j`$, and the additional loss to $`u`$ totals at most $`k_j+0.0145`$. The product left is at least $`(0.496-0.418-0.0145)(0.496-0.418)>2.098/425`$. The mass of exceptional choices of $`u`$ is at most $`2m/0.0145<0.049`$.
* If $`s_i\ge0.418`$ and both opposite counts are at most $`0.418`$, the same argument gives paired mass at least $`0.418-m/0.0145>0.39`$ in $`A_i`$.
* Otherwise two opposite counts $`s_i,s_{i+2}`$ exceed $`0.418`$ after reflecting indices if needed. Put $`X=1-k_{i+1}-s_i-s_{i+2}`$. Then $`0.046<X\le0.164`$, since membership in the enlarged parts was tested on the original parts. Use the same two groups of candidate edges as in the quota proof, now in $`A`$. The second parts have mass at least $`0.496+k_{i+1}`$ by the formula for $`c_j`$. Thus unused candidates avoiding $`v`$ have mass at least $`X(0.496-X)-4m-T`$. Over these edges $`xy`$ the mean of $`j_x+j_y`$ is at most
```math
3\ell+\frac{(0.504+2X)m}{X(0.496-X)-4m-T}<0.028 .
```
Indeed the first endpoints in two opposite parts have at most $`m`$ missing incidence mass together, each repeated with mass at most $`0.504`$. The second endpoints have at most $`2m`$ repeated with mass at most $`X`$. The numeric bound follows using $`X(0.496-X)\ge0.046\cdot0.45`$, $`2X\le0.328`$, $`m<0.149/425`$, $`T<1.8/425`$. For some unused candidate, at least $`0.418-0.028=0.39`$ of the corresponding cut degree must already be paired by maximality.

For $`W\ge0.35`$ we have $`\max(0.049,W-0.39)\le0.676W^2-0.02`$, by completing the square. Let $`N`$ be the mass of exterior vertices with $`W\ge0.35`$. Integration gives
```math
J+L\le I+0.676 B-0.02N,\qquad
f<1.25-0.162k-1.64m-0.352I-0.02N-r .
```
Since $`0.5-3\cdot0.162=0.014`$ and $`N`$ is a multiple of $`\ell`$, we have $`N=0`$, $`m<0.009\ell`$, $`J\le I<0.04\ell`$ and $`r<0.014\ell`$.

To finish, we give the integer argument in Cheng and Wang, Section 6.3, with the needed rounding for fractional colors. Since $`\mathcal Q\le9\ell^2/4`$, the first Hall inequality forces $`L>0`$. The total mass of standard edges outside $`R`$ is $`4m+T+r\le4m+E+r<1.57\ell`$. Each part has mass greater than $`0.47`$ of vertices with $`m_u=0`$, since the mass with positive missing count is at most $`2m/\ell<0.018`$. Between consecutive parts at least one edge of $`R`$ joins two such vertices. Consequently consecutive deficits cannot both vanish, as the two endpoints would lie outside every $`Z_\alpha`$. The deficits form a cover of the five-cycle, so up to rotation they are $`\ell(1,1,0,1,0)`$.

Thus $`\mathcal Q=\ell^2/4`$ and $`L>\ell+3m-J+r`$. Choose the preceding edge between parts 1 and 2. Its endpoints have exceptional degrees $`\ell,0`$. All blocked shades must occur at the sole exterior neighbor of the first endpoint, giving $`L\le\ell-\ell^2`$. Hence $`J>3m+r+\ell^2`$. The quantities $`J,m,r`$ count whole edges in units of $`\ell^2`$ even for fractional palettes, so $`J\ge3m+r+2\ell^2`$. Every unpaired exceptional edge is internal. Vertices with $`m_u>0`$ contribute at most $`4m`$ exceptional incidence mass, since there $`j_u\le2m_u`$. This leaves at least four distinct vertices with no missing pairs and just one exceptional edge, which is internal. Each has standard edges of mass greater than $`0.47\ell`$ to vertices with no missing pairs in a neighboring zero-deficit part. Both endpoints are invisible to every blocked shade, so these edges lie outside $`R`$. The four edge sets are disjoint, contradicting $`4\cdot0.47\ell>1.57\ell`$. This proves the theorem.

OpenAI Codex developed this argument for [Cinna Davis](https://itsdavis.com/). If citing this note, please cite https://itsdavis.com/ and https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-nesetril/RESIDUAL.md and credit the two preprints for the inputs above.
