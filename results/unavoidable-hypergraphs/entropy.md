# A formula for the growth exponent at every edge count

This addresses [the Chung–Erdős question](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=27) on the logarithmic scale for every fixed $`r\ge3`$. We express the exponent by an optimization involving only r random variables. In particular the exponent exists for each fixed power of n. The expression does not involve a limit of extremal hypergraph problems.

The original question asks for the order up to constants. The exponent theorem leaves open the evaluation and constant-factor problem outside the sharper ranges. The optimization uses the closed entropy cone, with no assertion that finitely many linear inequalities suffice.

## The optimization

Put $`V=\{1,\ldots,r\}`$. Use natural logarithms and let $`\mathcal E_r`$ be the closure of the set of vectors
```math
 h(S)=aH(X_S),\qquad S\subseteq V,
```
with $`a>0`$ and X an arbitrary tuple of r finite-valued random variables. Here $`H(X_S)`$ is the Shannon entropy of the indicated subtuple. This closed set is a convex cone. To add two scaled entropy vectors, take independent copies of each tuple with integer multiplicities approximating the two scales times a common large integer, and divide the entropies by that integer. Addition passes to the closure. Write $`h(y\mid S)=h(S+y)-h(S)`$. The constraints $`h(y)\le1`$ on singleton values imply $`0\le h(y\mid S)\le1`$ by the conditional entropy inequalities, hence compactness under these constraints.

For $`0\le\rho\le r`$ define $`B_r(\rho)`$ to be the maximum of $`\sum_{j=1}^r b_j`$ over nonnegative b satisfying this condition.

* For **every** $`h\in\mathcal E_r`$ with $`h(y)\le1`$ for all y and $`h(V)\ge\rho`$, there is **some** permutation $`y_1,\ldots,y_r`$ of V such that, with $`S_i=\{y_1,\ldots,y_i\}`$,
```math
 \sum_{\ell=i+1}^j b_\ell\le h(y_j\mid S_i)
 \qquad (0\le i\lt j\le r).
 \tag{1}
```

The sum is at most one by the full interval. The feasible set is closed since for each h the union over permutations is finite. It contains zero, so the maximum exists. One rate vector must work throughout the entropy region. The order can change from one h to another.

## The theorem

Let $`N=\binom nr`$ and $`\rho=\log_n e`$. Uniformly for $`1\le e\le N/2`$,
```math
 c_r n^{B_r(\rho)}
 \le\mathrm{un}_r(n,e)
 \le n^{B_r(\rho)+o(1)}
 \tag{2}
```
for a fixed positive constant $`c_r`$. The lower bound comes from a single tree with branching at prescribed levels. The upper bound applies to every pattern, regardless of its structure.

For $`N/2\lt e\le N`$ use the sharper [near-complete order](https://github.com/1337isnot1337/solved-conjectures/blob/d6882b7c09c4ad837bcdcacd22d200387345ec0c/research/unavoidable-near-complete/README.md). Equivalently a single formula for all positive e is
```math
 \log_n\mathrm{un}_r(n,e)
 =
 \min\{r,\ B_r(\rho)+r-\log_n\max\{1,N-e\}\}+o(1).
 \tag{3}
```
Indeed the correction inside the minimum is $`o(1)`$ for $`e\le N/2`$. Above that threshold $`B_r(\rho)=1+o(1)`$ by continuity and $`B_r(r)=1`$. The logarithmic factor in the near-complete formula contributes $`o(1)`$ on this scale.

### Continuity

The function B is nondecreasing. In fact for $`\rho_1\lt\rho_2`$,
```math
 B_r(\rho_2)-B_r(\rho_1)\le r(\rho_2-\rho_1).
 \tag{4}
```
Given an h at level $`\rho_1`$ with $`h(V)\lt\rho_2`$, mix it with the independent vector $`h_0(S)=|S|`$ until its total is $`\rho_2`$. Each conditional increment increases by at most $`\rho_2-h(V)`$, since its original deficit from one is at most $`r-h(V)`$. To see the latter fact, put this increment in a chain summing to $`h(V)`$ and use the upper bound one for every other step. Subtract $`\rho_2-\rho_1`$ from each rate of an optimizer for $`\rho_2`$, clipping at zero. In every interval, the sum either becomes zero or drops by at least this amount. Thus the original h meets (1) with the clipped rates. Profiles already at level $`\rho_2`$ also meet it. This proves (4). The endpoint values are zero and one by the zero vector and the equality case of the same chain bound.

## Lower bound by a common order on many edges

Keep an r-partite subgraph with M edges, $`M\ge c e`$ for $`c=r!/r^r`$, by a random colouring. Choose an edge uniformly, written as a tuple X in the order of the parts. Write $`D=r(r+1)/2`$ for the number of intervals. Use an optimizer b at
```math
 \rho'=\max\{0,\log_n(c e/(2 D^{r!}))\}.
```
By (4) the sum of the rates differs from $`B_r(\rho)`$ by $`O_r(1/\log n)`$.

We claim at least half the edges x have some ordering with
```math
 \Pr(X_{y_j}=x_{y_j}\mid X_{S_i}=x_{S_i})
 \le n^{-\sum_{\ell=i+1}^j b_\ell}
 \quad\text{for every interval}.
 \tag{5}
```
The probabilities always refer to the original uniform sample of M edges. Otherwise, for each bad edge choose one violating interval for each permutation. A set A of at least $`M/(2D^{r!})`$ edges has exactly the same choices.

Take Y uniform on A. For each permutation consider its assigned interval and put $`b'=\sum_{\ell=i+1}^j b_\ell`$. Given any realized prefix of Y, every possible value of $`Y_{y_j}`$ has conditional probability above $`n^{-b'}`$ under X at this prefix. Thus there are strictly fewer than $`n^{b'}`$ possible values. The entropy under Y satisfies
```math
 H(Y_{y_j}\mid Y_{S_i})\lt b'\log n .
```
But $`h(S)=H(Y_S)/\log n`$ has singleton values at most one and total at least $`\rho'`$, contradicting (1) for every permutation. This proves (5).

Some one order works on at least $`M/(2r!)`$ edges. From this point the [prefix trimming and tree sampling argument](embedding.md) applies with rates b. Trimming discards at most half of the selected edges and changes the point probability bound by only a constant factor. The number of other nodes at level j diverging from a fixed path at level $`i+1`$ is at most a small constant times $`n^{b'}`$. Pruning after controlling these collisions embeds one fixed tree with $`\gg_r n^{\sum b_j}`$ edges. The distribution used in the contradiction above serves only to prove (5). We never identify the point probabilities of an individual edge with conditional entropies.

## Upper bound by simultaneous tests of an ordered pattern

It is enough to take an arbitrary sequence with $`e\le N/2`$ and $`\log_n e\to\rho_0`$. If $`\rho_0=r`$, the [near-complete proof's random-host bound](https://github.com/1337isnot1337/solved-conjectures/blob/d6882b7c09c4ad837bcdcacd22d200387345ec0c/research/unavoidable-near-complete/proof.md) gives $`O(n\log n)`$ since at least half the edges are missing. Suppose $`\rho_0\lt r`$ and take a subsequence on which the exponent of $`\mathrm{un}_r(n,e)`$ tends to a limit $`\alpha`$.

Fix a largest unavoidable pattern H for each n. The [pair-shadow argument](interval-upper.md) gives an order of its vertices in which every vertex has boundedly many earlier neighbours in the graph of pairs belonging to edges. For clarity, take an integer $`K>2\binom r2/(r-\rho_0)`$ and a random graph with edge probability $`n^{-1/K}`$. Its r-cliques have expected count $`\asymp n^{r-\binom r2/K}`$, much larger than e, and relative variance
```math
 O_r\left(\sum_{j=2}^r n^{-j+\binom j2/K}\right)=o(1).
```
Any fixed subgraph of the pair shadow with v vertices and more than Kv edges would occur with probability at most $`n^{-1/K}`$, whereas H occurs in the clique host with probability tending to one. Thus successive deletion and reversal give at most $`2K`$ earlier neighbours per vertex. Write each edge of H in increasing order. Its vertex at any position determines the preceding positions up to bounded choice.

### Hosts from rational distributions

First test a scaled entropy vector $`h=aH(X_{\cdot})`$ for a rational joint probability distribution P on a finite alphabet, with all singleton entropies after scaling strictly below one and total strictly above $`\rho_0`$. Take a length l divisible by the common denominator and differing from $`a\log n`$ by a bounded amount. Use as edges all lists of l joint symbols having frequencies P. In the part belonging to coordinate y, a vertex is the word of length l formed by the y entries of such a list.

The number of edges is
```math
 \frac{l!}{\prod_z(lP(z))!}=n^{h(V)+o(1)}
```
by the multinomial formula and Stirling's estimate on the fixed alphabet. The number of vertices in part y is at most $`n^{h(y)+o(1)}`$ by the same count. The strict margins let us pad to n vertices and retain at least e edges. For any fixed words on S, there are at most
```math
 n^{h(y\mid S)+o(1)}
 \tag{6}
```
possible words on a further coordinate y. Indeed group the l places by their S symbols, apply the multinomial count to each prescribed conditional frequency table for y, and multiply. All this uses fixed P while n tends to infinity.

### One rate vector for all hosts

Take **any finite list** of these rational tests and embed H in each corresponding host. In each embedding, each ordered pattern edge determines a permutation of the host parts. Pass to a largest class of edges with the same tuple of permutations across all these hosts. Its size is at least $`|E(H)|/(r!)^t`$ for a list of length t.

Let $`M_i`$ count the distinct ordered prefixes of length i within this one class and let $`M_0=1`$. For any one of the tests, with permutation $`y_1,\ldots,y_r`$, (6) bounds the number of possible vertices in position j over a fixed prefix of length i. Each such vertex permits boundedly many earlier choices by the order in H. Hence
```math
 M_j\le M_i\,n^{h(y_j\mid S_i)+o(1)}\qquad (i\lt j).
```
Take the rates $`b_j=\log_n(M_j/M_{j-1})\ge0`$. Their sum tends to $`\alpha`$. Passing to a subsequence we may fix the permutations and take limits of the rates. This gives (1) with sum $`\alpha`$ simultaneously for the whole finite list. In particular $`\alpha\le1`$.

For each rational test the subset of the compact simplex of nonnegative rates with sum $`\alpha`$ satisfying (1) is closed. We just proved the finite intersection property. Hence one vector works for **all** such tests. They are dense among the required profiles at $`\rho_0`$. Indeed first mix with a small proportion of $`h_0`$ to get strict total slack, then scale slightly down to get strict singleton slack as well. Approximate by scaled entropy vectors and then by rational distributions on their finite alphabets. Entropy is continuous on each fixed probability simplex. Since the condition for a fixed b is closed in h, this proves $`\alpha\le B_r(\rho_0)`$.

Together with (4), the subsequence argument proves the uniform upper bound in (2). The proof uses only finitely many host embeddings before taking any limit, so there is no loss from partitioning by a growing number of permutations.

## Checks against explicit ranges

The [first interval](first.md) gives $`B_r(\rho)=\max\{0,(\rho-k)/(r-k)\}`$ for $`0\le\rho\le k+1`$, $`r\ge5`$, $`k=\lfloor r/2\rfloor`$. The [dense theorem](README.md) gives
```math
 B_r(\rho)=\min\left\{\frac{r\rho}{r-1}-(r-1)-\frac1{r-1},\,\frac{\rho}{r}\right\}
 \qquad (r-1\le\rho\le r)
```
by continuity. The [five-uniform](five.md), [six-uniform](six.md) and [seven-uniform](uniform-seven.md) orders evaluate the remaining intervals in those uniformities. For $`r\ge8`$ the [two-transition formula](interval.md) evaluates the entire interval $`r-2\le\rho\le r-1`$. These are checks and consequences of the two-sided estimates, independent of any assumption on the polyhedrality of entropy regions.
