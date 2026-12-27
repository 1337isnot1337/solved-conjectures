# Bounding the number of colors excluded by large edges

For the [even one-intersection problem](https://github.com/1337isnot1337/solved-conjectures/issues/842). OpenAI Codex for Cinna Davis's project, 27 December 2026.

This note gives two estimates used in the linear rank argument. A high number of edges at a point is harmless if their contributions to excluding colors are small. We allow an edge to have several possible sets of vertices still to be colored.

## A weighted form of the local lemma

The trials are independent. Each is either a uniform color from a palette of size $`k`$ or a uniform permutation of that palette on a block of $`k`$ positions. An atom prescribes the colors at $`h`$ distinct positions, consistently within each block. Its resources are those positions and, for each permutation prescription, the corresponding block and image color as a pair. Write $`p_A`$ for its probability and $`h_A`$ for its number of positions. The empty prescription is allowed.

Use finitely many terms $`a`$ with nonnegative coefficients $`w_a`$ and atoms $`A_a`$, partitioned into groups. Terms can repeat. For a parameter $`\eta>0`$ put
```math
 x_a=2w_a p_{A_a}\exp(\eta h_{A_a}).
```
Suppose the sum of $`x_a`$ in any group is at most $`1/4`$, and the sum using any one resource is at most $`\eta/4`$. Then there is an outcome with
```math
 \sum_{a\in I} w_a\mathbf1_{A_a}<1
```
in every group $`I`$. In particular a single term of coefficient one forbids its atom. In the application some groups have many terms of much smaller weight.

**Proof.** For a subset $`M`$ of the terms let
```math
 Z(M)=\mathbb E\prod_I\left(1-\sum_{a\in I\cap M} w_a\mathbf1_{A_a}\right)_+ .
```
We prove by induction that deleting $`a\in M`$ increases this quantity by a factor at most $`1/(1-x_a)`$, starting with $`Z(\varnothing)=1`$.

Let $`M'`$ be obtained from $`M`$ by deleting the whole group of $`a`$ and every term sharing a resource with $`A_a`$. The positive part is 1-Lipschitz. Thus $`Z(M\setminus\{a\})-Z(M)`$ is bounded above by $`w_a`$ times the expectation of $`\mathbf1_{A_a}`$ times the product for all other groups. Deleting the other terms sharing resources increases this bound weakly. It is now at most $`w_a p_{A_a}Z(M')`$. Indeed, to condition on $`A_a`$, force each prescription by replacing a single independent color or by swapping the required image into its position in its block. The resulting law is uniform subject to the prescriptions, by equal preimage counts at each step. Any already true atom disjoint in resources stays true, since the other position changed in a swap previously had the required image. Hence the product for $`M'`$ can only decrease under the coupling.

The terms deleted from $`M\setminus\{a\}`$ to reach $`M'`$ have total $`x`$ at most $`1/4+2h_{A_a}\eta/4`$. By induction and $`1/(1-x)\le e^{2x}`$ on $`[0,1/4]`$,
```math
 Z(M')\le \exp(1/2+\eta h_{A_a})Z(M\setminus\{a\}).
```
As $`e^{1/2}\lt 2`$, the difference is at most $`x_a Z(M\setminus\{a\})`$, proving the induction. Positivity for the full family proves the lemma.

## A sum over colors

Consider any family $`\mathcal E`$ of edges of size at most $`k`$ on a finite set. For a partial coloring, with uncolored points contributing zero to the indicator, put
```math
 P_{u,c}(z)=z/k+\mathbf1_{\{u\text{ has color }c\}},
 \qquad
 W_{v,c}(z)=\sum_{E\in\mathcal E:\ v\in E}
             \prod_{u\in E\setminus\{v\}}P_{u,c}(z),
 \qquad
 S_v(z)=\sum_{c=1}^k\min(1,W_{v,c}(z)).
```
Erasing colors can only decrease these quantities. If an extension has a color class containing every position in $`E\setminus\{v\}`$, then that color is counted with weight one in the extended $`S_v(z)`$.

**Lemma.** Let $`z>0`$ and $`0\lt \mu\le\lambda/16\lt 1/16`$ be fixed, and let $`k`$ be sufficiently large. Suppose $`S_v(z+4)\le\mu k`$ at every point in the old coloring. Expose a set of uncolored positions by the trials above, allowing dummy positions in permutation blocks. At a position $`u`$ keep a trial color $`c`$ exactly when $`W_{u,c}(z+4)\lt 1`$ in the old coloring. We can impose
```math
 S_v^{\rm new}(z)\le\lambda k\quad\text{for every }v
```
by groups in the weighted lemma whose individual group sums and total sums at each resource are $`\exp(-\Omega(k))`$, uniformly for $`0\lt \eta\le 1/10`$. These can be combined with other groups as long as the two bounds of the weighted lemma hold in total.

**Proof.** Fix $`v`$ and work only with its old colors of weight $`W_{v,c}(z+4)\lt 1`$. The other colors together contribute at most $`\mu k`$ even after exposure. Expand $`W_{v,c}^{\rm new}(z)`$ as a sum of weighted prescriptions. For each edge through $`v`$, choose a subset $`A`$ of its newly exposed positions other than $`v`$ to have the retained color $`c`$. Its coefficient is the product of the old $`P_{u,c}(z)`$ over the remaining positions of the edge other than $`v`$. Omit impossible prescriptions, including any using a color that would be erased. This is the exact product expansion, since each new factor is its old value plus the indicator of a retained color.

For charging these terms, attach a factor $`(4/k)^{|A|}`$ to the coefficient. The sum for this color is at most $`W_{v,c}(z+4)`$, by expanding with an increment of $`4/k`$ at every position. The sum over the allowed colors at $`v`$ is therefore at most $`\mu k`$.

Let $`s=\lfloor\lambda k/4\rfloor`$. Form one group for $`v`$ by taking ordered lists of $`s`$ distinct allowed colors, choosing one term of the expansion per color, and prescribing them together. Discard inconsistent lists. Use as coefficient the product of their coefficients times $`(2/(\lambda k))^s`$. If the desired bound fails, the sum of the new weights capped at one on the allowed colors exceeds $`(\lambda-\mu)k`$. At each choice of a distinct color there remains capped weight at least $`\lambda k/2`$. Multiplying and expanding shows that the true terms in the group then have total coefficient at least one.

An atom with $`h`$ positions has probability at most $`(e/k)^h`$. For a block with $`l`$ prescriptions this follows from $`(k)_l\ge (k/e)^l`$, using the geometric mean of the $`l`$ largest factors of $`k!`$ and $`k!\ge(k/e)^k`$. In a consistent list the prescribed positions for different colors are disjoint. Since $`e^{1+\eta}\lt 4`$, the sum of the $`x_a`$ in the group is at most
```math
 2(2\mu/\lambda)^s .
```

We need the sum using a **fixed position** $`u`$ across all groups, even when the number of groups it affects is very large. Mark the one list entry prescribing it. Summed over all roots $`v`$, the charge of this entry alone before normalization is at most
```math
 \sum_{c:\ W_{u,c}(z+4)<1}
 \sum_{E\ni u}\sum_{v\in E\setminus\{u\}}
 \frac4k\prod_{w\in E\setminus\{u,v\}} P_{w,c}(z+4)
 \le k^2.
```
Indeed $`P_{v,c}(z+4)\ge4/k`$. Restoring that factor bounds each inner contribution by the corresponding term in $`W_{u,c}(z+4)`$, and there are at most $`k`$ choices of $`v`$ per edge. Thus the sum at $`u`$ is at most
```math
 2s k^2 (2/(\lambda k))^s(\mu k)^{s-1}
 =\exp(-\Omega(k)).
```
A block and image resource costs at most an additional factor of $`k`$, by summing over its positions. This proves both estimates.
