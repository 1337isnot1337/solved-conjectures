# When do two short degree sums guarantee graph packing?

OpenAI Codex and Cinna Davis, 27 December 2026

In the [Bollobás–Eldridge–Catlin campaign](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-8107795822), we want to place the vertices of large degree first and then move only vertices of smaller degree. A proposed extension of the degree-sum packing theorem of Kaul and Reiniger raises a particular obstruction. We give a counterexample to the logarithmic test, then prove a sufficient condition that uses the degeneracy of a subgraph of the second graph. The unrestricted maximum-degree conjecture remains open.

## How many degrees are needed?

For a finite simple graph $`J`$, write $`S_k(J)`$ for the sum of its $`k`$ largest degrees, padding the sequence with zeros if necessary. Put $`S_0(J)=0`$. Let $`G,H`$ have the same positive order $`n`$, put $`b=\Delta(G)`$, and let $`d`$ be the degeneracy of $`H`$. The degeneracy is the largest minimum degree of a nonempty induced subgraph. A packing is a bijection between the vertex sets taking edges to nonedges.

[Kaul and Reiniger, Theorem 5](https://arxiv.org/pdf/2111.12762v1#page=3) give a packing when $`S_b(H)+S_d(G)\lt n`$. In the paragraph immediately after [Question 7 on page 4](https://arxiv.org/pdf/2111.12762v1#page=4) they ask, in particular, whether fixed positive constants $`c_1,c_2`$ suffice in the following test.
```math
 c_1 S_{\lceil\log b\rceil}(H)\lt n,
 \qquad c_2 S_d(G)\lt n .
```
We use the question in the preprint. The logarithm can have any fixed base greater than one.

**Proposition.** For integers $`b\ge2`$, let $`1\le r(b)\le b`$. There are positive constants $`c_1,c_2`$ making the test with $`r(b)`$ in place of $`\lceil\log b\rceil`$ sufficient for all $`G,H`$ if and only if
```math
 \inf_{b\ge2}\frac{r(b)}b>0.
```
In particular the proposed logarithmic test fails. Both ratios in that test, before multiplication by constants, can tend to zero even for connected graphs with equal maximum degrees.

**Proof.** If the infimum is $`\eta>0`$, the decreasing degree sequence gives $`S_b(H)\le S_{r(b)}(H)/\eta`$. Use $`c_1=2/\eta`$ and $`c_2=2`$ in the test and apply the cited theorem.

Otherwise take $`b`$ tending to infinity along a subsequence with $`r(b)/b\to0`$. Put $`D=b^2`$ and $`n=b(D+1)`$. Take $`H`$ to consist of $`b`$ disjoint cliques of order $`D+1`$ and $`G`$ of a clique of order $`b+1`$ with the other vertices isolated. Here $`d=D`$. No packing exists, since an independent set of $`H`$ has at most $`b`$ vertices. But
```math
 \frac{S_{r(b)}(H)}{n}=\frac{r(b)D}{b(D+1)}\to0,
 \qquad
 \frac{S_d(G)}{n}=\frac{b(b+1)}{b(D+1)}\to0.
```

For the connected version of the logarithmic example take an integer $`k\ge3`$, put $`D=k^2`$ and $`n=k(D+1)`$. Join $`k`$ cliques of order $`D+1`$ in a chain by adding one edge between successive cliques, using distinct endpoints for all the added edges. The resulting $`H`$ has maximum degree $`D+1`$ and degeneracy $`D`$. Indeed a subgraph of minimum degree $`D+1`$ would have to use only bridge endpoints with their full neighborhoods, which is impossible. Its independence number is at most $`k`$.

For $`G`$ take a clique of order $`k+1`$ and a star with $`D`$ leaves. Connect the center of the star to a vertex of the clique by a path whose internal vertices are all the remaining vertices. Then $`b=D+1`$. The clique still prevents packing. The largest $`\lceil\log b\rceil`$ degrees of $`H`$ sum to $`O(D\log D)`$, and the largest $`D`$ degrees of $`G`$ sum to $`O(D)`$, since the degrees off the clique and star center are at most two. Both are $`o(n)`$. $`\square`$

## Extending a prescribed placement

Take $`b\ge2`$, $`d\ge1`$, and use the natural logarithm from now on. Set
```math
 \ell=\lceil\log b\rceil,\qquad A=S_\ell(H),\qquad B=S_d(G),\qquad
 T=\{v\in V(G): d_G(v)>B/d\}.
```
Then $`|T|\le d`$ and the degrees of $`G`$ outside $`T`$ are at most $`B/d`$.

**Extension theorem.** Suppose $`A,B\le n/128`$. Let $`\psi:T\to V(H)`$ be any injection taking edges of $`G[T]`$ to nonedges of $`H`$, and suppose
```math
 \sum_{v\in T\cap N_G(y)}d_H(\psi(v))\le n/4
 \qquad (y\in V(G)\setminus T).
 \tag{1}
```
Then $`\psi`$ extends to a packing of $`G`$ and $`H`$.

**Proof.** Use the inverse direction for the construction. Map labels in $`H`$ to positions in $`G`$ by $`f`$, starting with $`\psi(v)\mapsto v`$ for $`v\in T`$. Write $`Q=\psi(T)`$. These labels stay fixed throughout. Let $`b_0`$ be the largest degree in $`G`$ of a position outside $`T`$, so $`db_0\le B`$. If $`b_0=0`$ the remaining positions are isolated and any completion works.

We next place the set
```math
 Z=\{x\in V(H)\setminus Q:d_H(x)>n/(8b_0)\}.
```
Since $`H`$ is $`d`$-degenerate it has at most $`dn`$ edges, giving $`|Z|\le16db_0\le16B`$. Order $`Z`$ so each label has at most $`d`$ earlier neighbors in $`Z`$. This is possible by repeatedly removing a minimum-degree vertex and reversing the list.

Put $`L=A/\ell>0`$ and give each label $`x`$ in $`Z`$ weight $`w_x=\min(d_H(x),L)`$. At most $`\ell`$ vertices of $`H`$ have degree greater than $`L`$, so the sum of all discarded weight is at most $`A`$. For a position $`y`$ outside $`T`$, let $`W_y`$ be the sum of the weights of the labels already placed from $`Z`$ at neighbors of $`y`$. Track
```math
 \Phi=\sum_{y\notin T}\exp(W_y/L).
```
We will keep
```math
 \Phi\le n\exp\left(\frac{4b_0}{nL}\sum_{x\text{ placed from }Z} w_x\right)
 \le n\exp(8B/L).
 \tag{2}
```
This holds initially. At each step exclude all positions adjacent to any $`y`$ outside $`T`$ with $`W_y>n/8`$. By (2) the number of such $`y`$ is at most
```math
 n\exp(-(n/8-8B)/L)\le n\exp(-8\ell)\le n/b^8.
```
Their neighborhoods exclude at most $`n/b^7\le n/128`$ positions. The occupied positions cost at most $`d+16B\le A+16B`$. Conflicts with earlier neighbors in $`Z`$ cost at most $`db_0\le B`$, and those with neighbors in $`Q`$ cost at most $`S_d(G)=B`$. Altogether more than $`n/2`$ choices remain.

For the next label $`x`$, average the increase of $`\Phi`$ over these choices. Each term in the sum can be affected by at most $`b_0`$ choices. The average increase is therefore at most
```math
 \frac{2b_0}{n}\big(\exp(w_x/L)-1\big)\Phi
 \le \frac{4b_0w_x}{nL}\Phi ,
```
using $`0\le w_x/L\le1`$. Choose a position with at most this increase. The inequality $`1+s\le\exp(s)`$ proves (2) at the next step. The last estimate in (2) uses $`\sum w_x\le2dn`$. Once a weight sum exceeds $`n/8`$ it cannot increase again, so at the end
```math
 \sum_{x\in Z:\ f(x)\in N_G(y)}d_H(x)
 \le n/8+L+A\le n/8+2A
 \qquad (y\notin T).
 \tag{3}
```

Keep $`Q\cup Z`$ fixed. Insert the remaining labels in any order, treating the placement as a bijection by assigning the unused labels arbitrarily to the remaining positions and ignoring their edges until insertion. At the insertion of $`u`$ let $`J`$ be the current graph on the labels, with all uninserted labels isolated. All conflicts involve $`u`$. Write $`p=f(u)`$. If there are $`t\ge1`$ conflicts, exchange $`u`$ with a label $`v`$ outside the fixed set. The obstructions to this exchange lie in
```math
 \bigcup_{x\in N_J(u)} f^{-1}(N_G(f(x))),
 \qquad
 \bigcup_{y\in N_G(p)} N_J(f^{-1}(y)),
```
or at the $`t`$ other endpoints of conflicts, since the edge $`uv`$ stays put. Counting $`u`$ only once in the two unions saves $`2t-1\ge t`$ in their combined degree bound.

The first union costs at most $`B+n/8`$. The neighbors in $`Q`$ contribute at most $`B`$, and $`u`$ has at most $`n/(8b_0)`$ neighbors elsewhere. For the second union, the labels in $`Q`$ contribute at most $`n/4`$ by (1), those in $`Z`$ at most $`n/8+2A`$ by (3), and the remaining labels at most $`n/8`$ because $`d_G(p)\le b_0`$. Including the fixed set, the total obstruction count is at most
```math
 (A+16B)+(B+n/8)+(n/4+n/8+2A+n/8)
 =5n/8+3A+17B\lt n.
```
An allowed exchange therefore restores the packing at each step. The final inverse map extends $`\psi`$. $`\square`$

## A corrected numerical condition

**Corollary.** Let $`\tau`$ be the degeneracy of $`G[T]`$, taken as zero for the empty graph, and $`a=\Delta(H)`$. Under $`A,B\le n/128`$ each of the following conditions is sufficient for packing.
```math
 d\tau\le n/10
 \qquad\text{or}\qquad
 a\tau+|T|\le n .
```

**Proof.** If $`d\tau\le n/10`$, place the vertices of $`T`$ in a degeneracy order at vertices of $`H`$ of degree at most $`4d`$. At least $`n/2`$ vertices have such degree. At any step the previous neighbors exclude at most $`4d\tau\le 2n/5`$ positions and fewer than $`|T|\le d\le n/128`$ have been used. This placement satisfies (1) since $`4db_0\le4B`$, with $`b_0`$ as in the proof.

Now suppose $`a\tau+|T|\le n`$. If $`a>32d`$ the first condition already holds. Otherwise greedily map $`T`$ into all of $`H`$ in a degeneracy order. At most $`a\tau`$ choices are forbidden by earlier neighbors and fewer than $`|T|`$ have been used. Condition (1) holds since $`ab_0\le32B\le n/4`$. This proves the claim. $`\square`$

For example, the first condition holds if $`d^2\le n/10`$. In the disjoint-clique counterexample $`T`$ consists of the vertices of the single large clique of $`G`$, so $`d\tau/n=bD/(b(D+1))\to1`$. Thus for every nonnegative function $`u(t)=o(t)`$, even adding $`u(d\tau)=o(n)`$ to the two small-sum assumptions would still permit these counterexamples. In the other direction the degree-product bound $`(a+1)(b+1)\le n+1`$ implies the second condition because $`\tau\le b`$ and $`|T|\le d\le a`$. This implication uses the extra degree-sum assumptions in the corollary to obtain a packing.
