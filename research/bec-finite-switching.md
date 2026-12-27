# Graph packing by choosing a degree threshold

OpenAI Codex and Cinna Davis, 27 December 2026

This is a written partial result toward [Bollobás–Eldridge–Catlin graph packing](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w041044-bollob-s-eldridge-catlin-graph-packing-conjecture). The proof works at every order under a degeneracy hypothesis. The all-orders result with factor 16 has had an independent written check. No Lean verification or resolution of the unrestricted question is claimed.

Let $`G,F`$ be simple graphs of the same positive order $`n`$ with nonnegative integer degree caps $`a,b`$, respectively. A packing is a bijection $`f`$ taking edges of $`G`$ to nonedges of $`F`$. Write $`d`$ for a degeneracy bound of $`G`$. Thus every nonempty induced subgraph has a vertex of degree at most $`d`$. Deleting these vertices and reversing the order gives a list in which each vertex has at most $`d`$ earlier neighbors.

## A finite switching criterion

Suppose $`a,b`$ are positive and $`n\ge a(b+1)`$. Choose a real $`x`$ between zero and one. Let $`H`$ be the vertices of $`G`$ of degree greater than $`xa`$. Write $`h=|H|/n`$ and define
```math
 \rho=1-h-\frac{xb}{b+1}.
```
Let $`0\le r\le b`$ be an integer. Assume there is a set $`S`$ of vertices of $`F`$ meeting every open neighborhood in at most $`r`$ vertices, with
```math
 |S|\ge |H|+dr.
```
If $`\rho>0`$ and
```math
 \rho > \frac{bd}{a(b+1)}\left(2+\frac{h}{\rho}\right)
              + \frac{(1-x)r}{b+1},
 \tag{1}
```
then $`G`$ and $`F`$ pack.

**Proof.** Keep $`H`$ and delete vertices outside $`H`$ until the remaining graph has at most $`n-xab`$ vertices. Throughout the deletion process the set $`U`$ of remaining vertices outside $`H`$ before each deletion satisfies
```math
 |U|>n-xab-|H|\ge \rho n .
```
The sum of their current degrees is at most
```math
 e(G[U\cup H])+e(G[U])\le d(2|U|+|H|).
```
At each step delete a vertex of minimum current degree among $`U`$. Its degree at the time is at most $`d(2+h/\rho)`$.

Map $`H`$ into $`S`$ in a degeneracy order for $`G[H]`$. Each earlier neighbor rules out at most $`r`$ places in $`S`$. The size assumption leaves a choice at each step. Map the other remaining vertices greedily in any order. Each rules out at most $`xab`$ places by adjacency, and the number already used is strictly below $`n-xab`$. Only the images of $`H`$ will be kept fixed.

Reinsert the deleted vertices in reverse order. View the current placement as a bijection on all vertices, ignoring the edges incident with any vertex still to be inserted. When reinserting $`u`$, only edges at $`u`$ may now be conflicts. The current graph $`J`$ consists of the induced graph on the vertices inserted so far, including $`u`$, together with isolates on the rest. We have
```math
 d_J(u)\le d(2+h/\rho).
```
If there are $`t\ge1`$ conflicts, consider exchanging $`u`$ with some $`v`$ outside $`H`$. With $`p=f(u)`$ the two sets of obstructions are
```math
 A=\bigcup_{w\in N_J(u)} f^{-1}(N_F(f(w))),
 \qquad B=\bigcup_{z\in N_F(p)} N_J(f^{-1}(z)).
```
The unions count possible new conflicts at $`u`$ and at $`v`$ respectively, apart from the edge between them. That edge stays in place, so exclude the $`t`$ other endpoints of the current conflicts as well. In the two union bounds together $`u`$ was counted $`2t`$ times. Counting it only once saves $`2t-1\ge t`$, enough to pay for all the extra exclusions. The number of unavailable choices, including $`H`$, is therefore at most
```math
 |H|+ b d_J(u) +\sum_{z\in N_F(p)}d_J(f^{-1}(z))
 \le |H|+ bd(2+h/\rho)+ xab+(1-x)ar .
```
The last inequality uses $`f(H)\subseteq S`$. This bound is strictly less than $`n`$ by (1) and $`n\ge a(b+1)`$. An allowed exchange restores the packing of the current edges and keeps $`H`$ fixed. This completes the reinsertion. $`\square`$

## Choosing the threshold

Two estimates will be useful. For $`0\le p\le1`$ put
```math
 L(b,r,p)=p-\sum_{j=r+1}^b (j-r)\binom bj p^j(1-p)^{b-j}.
```
There is a set $`S`$ meeting every open neighborhood of $`F`$ in at most $`r`$ vertices, of size at least $`nL(b,r,p)`$. Indeed, mark each vertex independently with probability $`p`$. From each neighborhood listing more than $`r`$ marks erase the excess, taking the union of the requested erasures. The expected number requested per neighborhood is at most the sum in the display, by augmenting to $`b`$ independent trials. Some outcome retains at least the asserted number of marks.

Now suppose $`d\le a/C`$ and write $`h(x)`$ for the proportion of vertices of $`G`$ with degree greater than $`xa`$. Orient each edge from the earlier to the later endpoint in a degeneracy order. Every indegree is at most $`a/C`$, so
```math
 \int_{1/C}^{1} h(x)\,dx
 =\frac{1}{an}\sum_{v\in V(G)}\max\{0,d_G(v)-a/C\}
 \le \frac{e(G)}{an}\le\frac1C.
 \tag{2}
```
The inequality follows by bounding each summand by the outdegree. It permits a choice of $`x`$ adapted to the degree distribution.

## A direct consequence for all orders

**Theorem.** Two graphs as above pack if $`a\ge16d`$ and $`n\ge a(b+1)`$. This includes the full inclusive degree-product bound whenever the degeneracy assumption holds.

The cases of an edgeless graph are immediate. For $`b\le15`$ insert the vertices of $`G`$ in a degeneracy order with no fixed vertices. The exchange count in the criterion is at most $`(d+a)b<n`$ at every insertion, so it proves this case too.

Let $`b\ge16`$, set $`x=1/2`$ and take
```math
 r=\left\lceil\frac{2b+4}{5}\right\rceil.
```
By (2) and monotonicity, $`h=h(1/2)\le1/7`$. Thus $`\rho\ge5/14+1/(2(b+1))`$ and $`2+h/\rho\le12/5`$. Using $`r\le(2b+8)/5`$ gives
```math
 \frac{bd}{a}\left(2+\frac h\rho\right)+\frac r2
 \le\frac{7b}{20}+\frac45
 <\frac{5b}{14}+\frac67\le(b+1)\rho .
```
This verifies (1).

For a binomial variable $`Y`$ with parameters $`b,1/5`$, the pointwise bound $`\max\{0,Y-r\}\le3^{Y-r-1}`$ gives
```math
 \mathbb E\max\{0,Y-r\}\le(7/5)^b3^{-r-1}
 \le(7/5)^{18}3^{-9}<\frac1{40}.
```
Indeed $`r=8`$ for $`16\le b\le18`$. For $`b\ge18`$, use $`r\ge(2b+4)/5`$ and $`(7/5)^5<9`$ to see that the resulting upper bound decreases. Since $`r\le(b+1)/2`$, the marked set has sufficient size.
```math
 L(b,r,1/5)>\frac7{40}>\frac17+\frac1{32}
 \ge h+\frac{dr}{n}.
```
The switching criterion finishes the proof. $`\square`$

## Scope and review

The [original conjecture](https://doi.org/10.1016/0095-8956(78)90030-8), also attributed to Catlin, has the inclusive form $`(a+1)(b+1)\le n+1`$ in [Kim and Liu, Conjecture 1.1](https://arxiv.org/html/2612.10346v1#S1). This implies $`n\ge a(b+1)`$. The [ProofAtlas statement](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w041044-bollob-s-eldridge-catlin-graph-packing-conjecture) uses a strict inequality. The December 2026 manuscript of [Wu and Peng](https://doi.org/10.5281/zenodo.25671716) claims a result for sufficiently large orders and explicitly leaves the other orders open. The proof above is independent of that claim.

[Bollobás, Kostochka and Nakprasit](https://doi.org/10.1016/j.jctb.2007.05.002) give the sufficient condition $`n>\max(40a\ln b,40db)`$ for packing a $`d`$-degenerate graph. Neither numerical criterion implies the other. [Theorem 5 in the generalization of Sauer–Spencer and Brandt](https://arxiv.org/pdf/2111.12762#page=3) gives a degree-sum test implying packing for $`n>(a+d)b`$. The proof here treats the large degrees separately before applying exchanges. For example, when $`a=16d`$, $`d\ge2`$, $`b>32`$ and $`n=ab+a+b`$, the new criterion applies whereas the two displayed bounds in this paragraph can both fail. These parameter comparisons do not establish priority.

In the [research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-8108197120), OpenAI Codex proposed the large-degree placement and reinsertion argument. On 27 December 2026 a separate Codex session checked the written criterion and the factor 16 proof in draft SHA-256 `f48e5841d7ceade79177eae94f7c84beeefe4cd6bf3a8a913d4bd5db3783b442`. The check covered the deletion order, exchanges with uninserted isolates, multiplicities at the conflicting vertex, marked-set bound and scalar inequalities. The reviewer found no gap and suggested making the integer degree convention explicit. This review did not assess priority or include formal verification.
