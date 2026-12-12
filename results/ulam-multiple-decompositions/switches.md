# Simultaneous switches for a small support

We prove the second case of the [critical estimate](README.md). A positive proportion of edges of A lie on $`O(h)`$ vertices, $`h=tL`$. We use the partite systems and the stronger bound $`D_b\ge a`$ in the [projection estimates](projections.md). In particular, with $`K=k-1`$,
```math
 b\delta+\sum_{i=1}^K M_{R_i}(b)\le b-a\qquad(1\le b\le r-1).
 \tag{1}
```
Below $`M_i`$ denotes $`M_{R_i}`$ and $`M_i(0)=0`$. We have $`M_i(1)=0`$ and every $`M_i(b)\le\lambda`$, also at $`b=r`$.

## Preparing the inputs

Fix a small $`\xi>0`$ such that
```math
 20 k\xi\lt\min\{\delta,1-\lambda,a\}.
```
Restrict each R to a profile neighbourhood of tolerance $`\xi`$. Choose any position as a row in each R and call the remaining $`d=r-1`$ positions columns. Retain rows of degree at least $`c m/n`$ for a small enough fixed c. Each input still has $`\gg m`$ edges, and on every b positions the maximum number of edges containing a prescribed subtuple is
```math
 \ll m n^{-b+M_i(b)+\xi}.
 \tag{2}
```

In A there is a partite subgraph with $`\gg m`$ edges whose designated row degrees are all between $`c' t^d/L`$ and $`C' t^d`$. In fact the vertices of degree above $`C't^d`$ number at most $`rt/C'`$. For large enough $`C'`$, few edges are entirely on such points. Designate one other endpoint per remaining edge, and pass again to a partite subgraph with this endpoint as the row, by random colouring. Since at most $`O(tL)`$ rows occur, deleting rows of degree below $`c't^d/L`$ for sufficiently small $`c'`$ proves the assertion. Only (1) about the original profiles is needed after this change of position names. Put the columns in any order.

For each column vertex in this subgraph of A, independently choose a uniform image in the corresponding n-point part of each R. Allow repetitions for now. Fix a row y of A with degree u. For a tuple w of retained target rows, one from each R with respective degrees $`v_i`$, let $`H_w`$ count the edges at y that hit edges at all those rows. Define
```math
 \mu_w=\mathbb E H_w=u\prod_i(v_i/n^d)\gg u p^K,\qquad
 M=\sum_w\mu_w=u\prod_i (m_i/n^d),
```
where $`m_i`$ is the retained size of $`R_i`$.

## A weighted tail

Put $`s=\lceil\eta u L/(t^d W)\rceil`$ for a sufficiently small fixed $`\eta>0`$. Thus $`1\le s=O(L)`$. Write $`z_+=\max\{z,0\}`$. We claim
```math
 \mathbb E (H_w-s+1)_+\ge\mu_w n^{-\xi}.
 \tag{3}
```

Fix w and abbreviate $`H=H_w,\ \mu=\mu_w`$. Write $`B_j=\mathbb E[H\,\mathbf1_{H\ge j}]`$. In a map with exactly j hits, $`1\le j\lt s`$, at least $`u/2`$ source edges through y avoid the column vertices in those hits, since $`O(jh^{d-1})=o(u)`$. Pick one such edge and one edge through each target row. Change the $`dK`$ images on the source edge to give this new hit, preserving all j old hits. In reverse there are at most $`H n^{dK}`$ choices given the resulting map, by specifying the new hit and the old images. Extra hits created in the switch are allowed. All maps have the same probability. It follows that
```math
 \Pr(H=j)\le 2 B_{j+1}/\mu,\qquad
 B_j\le(1+2j/\mu)B_{j+1}.
```
As $`B_1=\mu`$ we get
```math
 \mathbb E(H-s+1)_+\ge B_s/s\ge
 \frac{\mu}{s}(1+2s/\mu)^{-(s-1)}.
```
When $`s\ge2`$,
```math
 s/\mu\ll L/(t^d p^K)=\exp(W-1),\qquad
 (s-1)\log(1+2s/\mu)\ll\eta L.
```
Here $`t^r p^K=n^r p^k`$ and the constants are independent of $`0\lt\eta\le1`$. Taking $`\eta`$ small gives (3), which is immediate for s one.

## Concentration and row conflicts

Let $`Z=\sum_w(H_w-s+1)_+`$. For a column vertex x of A let $`N_x`$ be the total number of hits at this y involving x, counting all w. Regard all K images at each x as one independent variable. Resampling it changes Z by at most the sum of the old and new $`N_x`$, since the positive part is 1-Lipschitz. The independent-variable variance bound therefore gives
```math
 \mathop{\mathrm{Var}} Z\le 2\sum_x\mathbb E N_x^2 .
```
For example, write the variance as a sum of squared martingale differences by revealing one variable at a time. Each summand is at most half the expected squared change on resampling, by conditioning and Jensen's inequality.

Two source edges through y which share precisely b prescribed column vertices, $`1\le b\le d`$, number at most $`O(u h^{d-b})`$ as ordered pairs. For each target the two corresponding target edges must agree at those b positions. By (2) there are at most $`O(m_i^2 n^{-b+M_i(b)+\xi})`$ choices. The probability of all indicated images is $`n^{-(2d-b)K}`$. Thus the expected number of such pairs of hits, divided by $`M^2`$, is at most
```math
 O\left(\frac{h^{d-b}}u n^{\sum_i M_i(b)+K\xi}\right)
 \le n^{-a+K\xi+o(1)}
```
by (1), since $`h^{d-b}/u=n^{-ab+o(1)}`$ and $`a=1-\delta`$. This includes b equal to d. Summing the bounded number of patterns bounds the variance divided by $`M^2`$ by the same power of n.

For a target row v in input i let $`P_i(v)`$ count all hits at this y using that row. We also need
```math
 \mathbb E\sum_{i,v} P_i(v)^2\le M^2 n^{-a-8\xi}.
 \tag{4}
```
For $`b\ge1`$, repeat the pair count with one further agreement required in target i, namely its row. The previous upper bound acquires the additional factor
$`n^{-1+M_i(b+1)-M_i(b)}\le n^{-1+\lambda}`$.
For $`b=0`$ use $`u^2`$ choices of source edges, with independent image requirements. The agreement of the target rows costs $`O(n^{-1+\xi})`$ by (2) and $`M_i(1)=0`$. Our choice of $`\xi`$ proves (4).

## Choosing the rows and removing repetitions

Delete every hit in which any column image is shared with another source vertex in the same column. Conditional on the hit the chance of this is $`O(h/n)`$, by independence of the other images. Hence the expected number of deletions for y is $`O(Mh/n)`$. Each decreases Z by at most one.

Call y good if its Z after deletions is at least $`M n^{-\xi}/2`$ and its sum of squared target row counts before deletions is at most $`M^2 n^{-a-6\xi}`$. The probability tends to one, uniformly in y, by (3), the variance bound, (4), Chebyshev's inequality and Markov's inequality. By averaging, some map has $`\sum_{y\ \mathrm{good}} u_y\gg m`$, where $`u_y`$ denotes the source row degree.

Process these rows in any order, taking s surviving hits with one tuple of fresh target rows for each y, using its own s. Stop if we have h hits. Before stopping only $`O(h)`$ target rows have been used. By Cauchy–Schwarz their total contribution to Z at this y is at most
```math
 O(\sqrt h\, M n^{-a/2-3\xi})=o(M n^{-\xi}).
```
There is therefore an unused row tuple with at least s surviving hits. All the resulting correspondences are injective by construction. If we do not stop early, the total number of hits is at least
```math
 \sum_{y\ \mathrm{good}}\frac{\eta u_y L}{t^d W}\gg t L/W .
```
This proves the claim.
