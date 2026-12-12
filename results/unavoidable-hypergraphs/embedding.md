# Embedding a tree of edges

Here is the lower bound in the [main theorem](README.md). All implicit constants in this proof depend only on r when $`n^{r-1}\le e\le\binom nr`$. The same argument works down to $`c_0 n^{r-1}`$ for any fixed $`c_0>0`$, with constants also depending on $`c_0`$.

## The fixed pattern

Set
```math
 R=r-1,\quad L=\log n,\quad
 \lambda=\min\{1,\log(n^r/e)/L\},\quad
 \beta=\lambda/R,\quad \gamma=1-\lambda .
```
Thus $`0\lt\lambda\le1`$. Take branching exponents
```math
 b_1=\min\{\beta/r,\gamma\},\qquad
 b_2=\cdots=b_R=\beta,\qquad b_r=\gamma .
 \tag{1}
```
The middle list is empty if r is two. For a small constant $`c>0`$ to be fixed, let
```math
 m_i=\max\{1,\lfloor c n^{b_i}\rfloor\},\qquad
 d_i=\lceil m_i/2\rceil .
```
Use a rooted tree of depth r, with every node at depth i−1 having $`d_i`$ children. **Each nonroot node is a distinct vertex of the pattern.** Each path from the root to a leaf gives an edge of its r nonroot nodes. In particular this is a disjoint union of generalized stars, with no vertex for the root.

The edge count has order $`n^{\sum_i b_i}`$. Indeed $`d_i\asymp n^{b_i}`$ uniformly including when a branching factor is one. Also
```math
 \sum_i b_i=(r-2)\beta+\gamma+\min\{\beta/r,\gamma\}
 =\min\{1-\lambda/r,2-r\lambda/(r-1)\}.
```
This gives the claimed minimum since $`e\asymp n^{r-\lambda}`$. Only the embedding in every host remains.

## Conditional probabilities on one edge

Pass to an r-partite subgraph with $`M\gg e`$ edges by colouring vertices independently and uniformly in r colours and keeping edges with all colours distinct. Sample an edge X uniformly from the subgraph, with one coordinate for each colour. Let V be the set of coordinates. For an outcome x define
```math
 D(S)=\log\big(n^{|S|}\Pr(X_S=x_S)\big),\qquad S\subseteq V .
```
Thus $`D(\varnothing)=0`$, $`D(V)=\log(n^r/M)=\lambda L+O(1)`$ and
```math
 D(y\mid S)=D(S\cup\{y\})-D(S)=
 \log\big(n\Pr(X_y=x_y\mid X_S=x_S)\big)
```
for a position y outside S.

There is a constant C such that for at least half the outcomes, **simultaneously** for every $`S\subseteq T\subseteq V\setminus\{y\}`$,
```math
 D(y\mid S)\ge-C,\qquad D(y\mid T)\ge D(y\mid S)-C .
 \tag{2}
```
For the first inequality fix the values on S. The total conditional probability of values of $`X_y`$ of probability below $`\exp(-C)/n`$ is at most $`\exp(-C)`$. For the second fix the values on T. Sum the conditional probabilities of values that have fallen below $`\exp(-C)`$ times their conditional probabilities given just the specified S values. This sum is again at most $`\exp(-C)`$. A union bound proves (2) for large enough C.

For any such good outcome the corrected function
```math
 F(S)=D(S)+C |S|^2
```
is nondecreasing and supermodular by (2). Apply the [ordering lemma](ordering.md) with $`W=RF/F(V)`$ and $`\sigma=\gamma/\beta`$. Its weights $`u_p`$ satisfy $`\beta u_p=b_p`$ and $`\beta(R+\sigma)=1`$. Since $`F(V)=\lambda L+O(1)`$ and every W increment is between zero and R, the chosen order satisfies
```math
 D(y_j\mid S_i)
 \le \beta L W(y_j\mid S_i)+O(1)
 \le L\left(1-\sum_{p=i+1}^j b_p\right)+O(1)
 \quad(0\le i\lt j\le r),
```
where $`y_j`$ denotes the j-th position and $`S_i`$ the first i positions. The errors are bounded even when $`\lambda`$ is small. In particular the original conditional point probabilities satisfy
```math
 \Pr(X_{y_j}=x_{y_j}\mid X_{S_i}=x_{S_i})
 \le C_1 n^{-\sum_{p=i+1}^j b_p}.
 \tag{3}
```

## Choosing a common order and trimming prefixes

One order works on a set A of at least $`M/(2r!)`$ outcomes. Number the coordinates in that order. We want to sample only from A while retaining (3). To this end start with A and repeatedly choose a prefix of length between zero and r−1 with a positive number of current extensions less than $`\eta`$ times its original number, and delete these extensions. Here $`\eta=1/(4r\cdot r!)`$. A given prefix is used at most once, and at each length the original numbers sum to M. Thus at most $`r\eta M`$ outcomes are lost.

Call the nonempty remainder B. For a uniform sample from B, at every surviving prefix of length i the conditional probability of **each possible value** in position $`j>i`$ is at most
```math
 C_2 n^{-\sum_{p=i+1}^j b_p},\qquad C_2=C_1/\eta .
 \tag{4}
```
Indeed the numerator can only shrink, and a value with positive numerator is covered by (3) on an outcome of B.

## Sampling and pruning

Start with the larger tree having branching numbers $`m_i`$. Given the prefix along the path to a node, label its children by independent samples of the next coordinate conditioned on this prefix in B. Continue independently down the different child subtrees. Every root-to-leaf path gives an edge of the host. Distinct levels use disjoint colour classes.

Call a leaf bad if one of its nonroot path nodes has the same label as a distinct node at its level, anywhere in the tree. Fix a leaf and a level j. For nodes at that level whose paths last agree with this path at depth i, the number of candidates is at most
```math
 (m_{i+1}-1)m_{i+2}\cdots m_j.
```
Here agreement refers to tree nodes, regardless of labels. If this product is nonzero, the first factor is at most $`c n^{b_{i+1}}`$ and the others are at most $`n^{b_p}`$ for $`c\le1`$. Condition on the common prefix and on the fixed path. The other path below the split uses independent samples, so its label at level j has the conditional distribution in (4). Hence the total collision probability for this i,j is at most $`cC_2`$. Choose c so small that the sum over all pairs is below $`2^{-r}`$. Some labelling then has fewer than a $`2^{-r}`$ fraction of bad leaves.

Discard these leaves. Working upwards, discard each node that has fewer than $`d_i`$ surviving children at the next level i. A discarded internal node has lost at least half its children. By induction a discarded node at depth j had at least a $`2^{-(r-j)}`$ fraction of bad leaves below it in the original tree. Thus the root survives. Keep exactly the prescribed number of children of each surviving node, starting at the root. Every retained node lies on a good path and hence has a unique label at its level. This embeds the fixed pattern injectively and proves the lower bound.
