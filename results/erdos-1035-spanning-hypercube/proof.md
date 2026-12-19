# A constant missing fraction for a spanning hypercube

## 1. Statement and matching criterion

**Theorem.** There is an absolute constant $`c>0`$ such that for every nonnegative integer $`d`$, every simple graph on $`2^d`$ vertices with minimum degree greater than $`(1-c)2^d`$ contains a spanning copy of $`Q_d`$.

This is [Erdős problem 1035](https://www.erdosproblems.com/1035). We use the cube on binary strings of length $`d`$, with adjacency at Hamming distance one. For all sufficiently large $`d`$ we will prove the following bipartite version. Put

```math
N=2^{d-1},\qquad \epsilon=10^{-200}.
```

Let $`A,B`$ be the two parts of a bipartite graph, each of size $`N`$. Assume that every vertex has at most $`\epsilon N`$ nonneighbors across the partition. There is an embedding mapping the odd vertices of the cube bijectively to $`A`$ and the even vertices bijectively to $`B`$. Call the cube vertices *roles* and their possible images *labels*. We use $`u`$ for odd roles, $`v`$ for even roles and $`a,b`$ for labels on the respective sides. Write $`\Gamma`$ for neighborhoods in the appropriate graph.

The theorem follows. For a graph of order $`2N`$ with missing fraction at most $`\epsilon/4`$, a uniform balanced partition works for the bipartite version with positive probability. Indeed, conditional on the part of any given vertex, the number of its nonneighbors across is hypergeometric with mean at most $`\epsilon N/2`$, and the probability it exceeds $`\epsilon N`$ is exponentially small in $`N`$ by the sampling-without-replacement Hoeffding bound. Take a union bound. If this argument works from dimension $`d_0`$ on, take $`c=\min\{\epsilon/4,2^{-d_0}\}`$. In smaller dimensions the strict degree condition is impossible.

### What will suffice on the even side

We will first place the odd roles by a permutation $`\pi`$. Define

```math
L_v=\bigcap_{u\in\Gamma(v)}\Gamma(\pi(u))\subseteq B.
```

Write $`U`$ for the uniform probability on $`B`$ and $`U_A`$ for the uniform probability on $`A`$. Use natural logarithms. Inequalities between measures are pointwise. Put

```math
\delta=10^{-40},\qquad \lambda=10^{-4},\qquad M=e^{\lambda d}.
```

We will use an auxiliary probability $`\mu`$ on $`B`$ satisfying

```math
(1-\delta)U\le\mu\le M U.
\tag{1}
```

Thus its total variation distance from $`U`$ is at most $`\delta`$. Write $`\nu=U\otimes\mu`$ for a probability on ordered pairs, allowing repetitions. Suppose there are nonnegative measures $`W_v`$ on $`L_v\times L_v`$ of masses between $`0.99`$ and one. With $`\overline W=N^{-1}\sum_v W_v`$, suppose

```math
\begin{aligned}
\overline W(b,b') &\le 1.01\,\nu(b,b') &&\text{for all } b,b',
\\ \overline W(b,B)+\overline W(B,b)&\ge 1.9/N
 &&\text{except for at most } N/(M-1)\text{ labels }b.
\end{aligned}
\tag{2}
```

Finally require, for **every** label,

```math
\#\{v:b\in L_v\}\ge N e^{-0.000004d}.
\tag{3}
```

These conditions give a perfect matching from the even roles to the labels in their lists. Indeed, for $`J\subseteq B`$ of size at most $`N/2`$, the number of roles with $`L_v\subseteq J`$ is at most

```math
\frac{N}{0.99}\overline W(J,J)
  \le \frac{1.01}{0.99}|J|(1/2+\delta)\le |J|.
```

For larger $`J`$, put $`S=B\setminus J`$. The number of roles with $`L_v`$ meeting $`S`$ is at least

```math
\begin{aligned}
N\big(\overline W(S,B)+\overline W(B,S)-\overline W(S,S)\big)
&\ge 1.9\big(|S|-N/(M-1)\big)
\\ &\quad -1.01 |S|(1/2+\delta).
\end{aligned}
```

This is at least $`|S|`$ when $`|S|\ge10N/(M-1)`$. For smaller nonempty $`S`$ we use (3) for one label of $`S`$, which suffices for large $`d`$. The empty case is immediate. Hence at most $`|J|`$ lists lie inside any $`J`$. This implies Hall's condition by taking the union of any collection of lists.

### How the construction works

A role will have a group of provisional labels shared with nearby roles. We will sample many provisional pairs for each even role and require its odd neighbors to choose labels adjacent to both entries of every such pair. A typical choice of many independent labels can have no common neighbor, even in a very dense graph. We first sample auxiliary tuples on the odd side and use them in the law of the pairs. This ensures nonempty common neighborhoods. We will use the conditional distributions of the original tuples to choose the odd labels. A hierarchy of list sizes deals with the atypically small neighborhoods.

After a small adjustment of these distributions we can sample an actual permutation on the odd side. To obtain $`W_v`$, we ask what the observed odd labels tell us about a uniformly selected provisional pair at $`v`$. Sharing many pairs lets us divide an information bound by the length of the list. We cap the resulting conditional probabilities to make them concentrate simultaneously for all labels. The cap can disproportionately affect particular labels. A fixed point in the choice of $`\mu`$ compensates for this effect in (2). A separate one-label argument gives (3).

The use of hidden labels, likelihood comparisons and heights on Hamming balls builds on Sections 3–7 of the [OpenAI hypercube Ramsey paper](https://github.com/openai/math/blob/main/preprints/The-hypercube-Ramsey-number-has-linear-order-September-23-2026/paper.pdf). The calculations below are self-contained apart from standard probability inequalities, Hall's theorem and Brouwer's fixed point theorem. All estimates from here on hold for sufficiently large $`d`$, uniformly in the graph and in (1).

## 2. Auxiliary labels and random lists

Split $`400\lfloor d/400\rfloor`$ coordinates into 400 disjoint blocks of equal size. Let $`g(x)`$ be the vector of their Hamming weights at a role $`x`$. Call these vectors keys. Their distance is the sum of the absolute coordinate differences, so adjacent roles have keys at distance at most one. There are at most 801 keys within distance one of a key. By the largest binomial probability bound and independence of the blocks, any one key occurs on at most $`O(N d^{-200})`$ roles of either parity. The constant implicit here is fixed.

For each key $`g`$ draw an ordered tuple $`\alpha_g`$ of $`k=10^{14}`$ independent uniform labels in $`A`$. Use independent tuples for different keys. Denote the entire array by $`\alpha`$. For each $`g`$ let $`D_g\subseteq B`$ be the common neighborhood of every entry of every tuple with key at distance at most one from $`g`$. Define $`\nu_g`$ to be $`\nu`$ conditioned on $`D_g\times D_g`$. If

```math
\xi_g=\nu(D_g\times D_g),\qquad \sigma=10^{-35},
```

then

```math
\xi_g^{-1}\le e^\sigma,\qquad
\mathbb E_\alpha (\xi_g^{-1}-1)\le 10^{-180}.
\tag{4}
```

In fact $`1-\xi_g\le 2\cdot801 k\epsilon+\delta`$ by (1). Its expectation is at most $`2\cdot801 k\epsilon`$, since for any given pair each uniform auxiliary label fails adjacency to at least one entry with probability at most $`2\epsilon`$. Use $`\xi_g^{-1}-1\le 2(1-\xi_g)`$.

Let $`r=\lfloor d/1000\rfloor`$, and write $`V`$ for the volume of a radius-$`r`$ Hamming ball. The ball of radius $`r+1`$ has volume at most $`2000V`$, by comparing successive binomial coefficients. Let

```math
q_0=\lceil 10^6\log d\rceil,\qquad
q_j=2^j q_0,\qquad
J=\min\{j:q_j\ge 1000d\},\qquad C=10^8 .
```

Thus $`q_J<2000d`$ and $`J=O(\log d)`$. For every triple consisting of a cube position $`x`$, a key $`g`$ and a level $`0\le j\le J`$, activate that triple with probability $`2q_j/V`$, independently of all else. Give each active triple a pair $`Z`$ of labels in $`B`$ drawn from $`\nu_g`$, independently given the tuples and activations. The key in a triple need not be the key of its position. Use a fixed ordering of the triples.

At an even role $`v`$, the candidates at level $`j`$ are the active triples of level $`j`$, key $`g(v)`$ and position within distance $`r`$ of $`v`$. If fewer than $`q_j`$ are present, mark this role and level bad. Otherwise its list at that level consists of the pairs of the first $`q_j`$ such triples.

At an odd role $`u`$, let $`\mathcal C_{uj}`$ consist of the active triples with

* level within one of $`j`$,
* key within one of $`g(u)`$,
* position within $`r+1`$ of $`u`$.

Let $`S_{uj}\subseteq A`$ consist of the common neighbors of all entries of all pairs from $`\mathcal C_{uj}`$. Every entry of $`\alpha_{g(u)}`$ lies in $`S_{uj}`$. Mark $`(u,j)`$ bad if

```math
|\mathcal C_{uj}|> C q_j
\quad\text{or}\quad
|S_{uj}|< N \exp(-10^{-12} q_j).
\tag{5}
```

### Failure estimates and heights

For every role and level the probability of being bad is at most $`e^{-0.1 q_j}`$. We need the following additional version. Prescribe that one specified triple is active, retaining the usual distribution of all other activations. The joint probability of being bad and the prescribed triple having pair $`z`$ is at most $`e^{-0.1 q_j}\nu(z)`$. This assertion integrates over the tuples.

For the even count the mean before a prescription is $`2q_j`$. A prescribed activation can only increase it. The odd count has mean at most $`801\cdot2000\cdot7q_j`$, with at most one added under a prescription. The factor seven bounds the sum of the three activation rates in units of $`q_j/V`$. The claimed count tails follow by binomial Chernoff bounds, with slack (the even lower tail is at most $`e^{-q_j/4}`$). For a prescribed pair there is at most the additional factor $`e^\sigma\nu(z)`$.

For the second test in (5), fix all activations satisfying the count test. Compare the pair draws in $`\mathcal C_{uj}`$ with independent draws from $`\nu`$. Their likelihood ratio is at most $`\exp(\sigma Cq_j)`$ and vanishes unless the entire tuple $`\alpha_{g(u)}`$ lies in $`S_{uj}`$. For fixed pair values in the comparison law, if the common neighborhood is too small then the probability of this last requirement for the uniform tuple is at most $`\exp(-10^{-12} kq_j)`$. This proves the estimate. With a specified pair value, take out its factor $`\nu(z)`$ in the comparison, including its triple in the likelihood calculation if outside the collection. This costs at most one extra factor $`e^\sigma`$. The same tuple requirement still holds.

Use the height

```math
h(x)=\max\big(\{0\}\cup
 \{1+j-\mathop{\mathrm{dist}}(x,y):(y,j)\text{ bad}\}\big).
```

It changes by at most one across an edge. If $`h(x)\le J`$, its own level is good. For $`1\le i\le J+1`$,

```math
\Pr(h(x)\ge i)\le e^{-0.02 q_{i-1}} .
\tag{6}
```

The same upper bound times $`\nu(z)`$ holds jointly with value $`z`$ for a prescribed active triple. No independence between the bad events is needed. Indeed, a witness at distance $`s`$ requires a bad level $`j\ge i+s-1`$. Sum the preceding bounds over at most $`d^s`$ sites at distance $`s`$ and these levels, using $`q_{i+s-1}=2^s q_{i-1}`$ and $`q_0\ge10^6\log d`$. In particular all heights are at most $`J`$ with probability tending to one, since $`0.02 q_J\ge 20d`$.

When $`v`$ and its neighbors have heights at most $`J`$, every candidate in the list at $`v`$ at its own height is consulted at every neighboring $`u`$ at height $`h(u)`$. This follows from the key distance bound, the one-step expansion of the ball and the one-step height bound. Consequently **any** assignment of odd labels in the respective $`S_{u,h(u)}`$ leaves both entries of each such pair in $`L_v`$.

## 3. Laws for the odd roles

For a prescribed $`u,j`$ define $`p_{uj}`$ as the posterior distribution of the first entry of $`\alpha_{g(u)}`$ given

1. the tuples at the other keys,
2. the activation pattern in the test defining $`\mathcal C_{uj}`$,
3. the pairs in that collection.

The test is at a fixed level. Using its formula later at a random height does not assert a posterior identity conditional on that choice. Explicitly, to try a possible tuple at $`g(u)`$, replace the actual tuple by it, require all its entries to lie in $`S_{uj}`$, and weight it by the product of the inverse normalizers $`\xi_g^{-1}`$ in (4) for the triples in the collection, recomputed with that replacement. The other adjacency conditions hold for the observed pairs and the fixed tuples. Normalize these weights on all ordered tuples and then take the first coordinate. This formula follows by cancellation of the base pair probabilities. It does not require the actual value of the tuple being inferred.

At a good level the support is $`S_{uj}`$ and on that set

```math
\frac{e^{-\sigma C q_j}}{N}
 \le p_{uj}(a)\le \frac{e^{2\cdot10^{-12}q_j}}{N}.
\tag{7}
```

Indeed the weights on $`S_{uj}^k`$ lie between one and $`e^{\sigma C q_j}`$. Define the following rows. A zero row in these definitions has total mass zero.

* $`T_u=p_{u0}`$ if $`(u,0)`$ is good and zero otherwise.
* $`p_u=p_{u,h(u)}`$ if $`h(u)\le J`$ and zero otherwise.

For every $`a`$, $`\mathbb E T_u(a)\le1/N`$ by the posterior identity at the fixed level zero. Define deterministic numbers

```math
\Delta_a=1-\sum_u\mathbb E T_u(a)+d^{-40}.
```

They are nonnegative and $`\sum_a\Delta_a\le2Nd^{-40}`$, by the probability bound for (5). For $`p_u`$ nonzero define $`\widehat p_u`$ by normalizing

```math
p_u(a)+\frac{d^{0.0001}}{N}\Delta_a\,\mathbf{1}_{a\in S_{u,h(u)}}.
\tag{8}
```

Otherwise set $`\widehat p_u=0`$. This local comparison law will allow a deterministic correction depending on the entire array. The added mass is at most $`2d^{-39}`$ and at height $`j`$ we have

```math
\widehat p_u(a)\le \frac{\exp(10^{-9}q_j)}{N}.
\tag{9}
```

Here $`\Delta_a\le 1+d^{-40}`$, and the bound follows from (7) and the choice of $`q_0`$.

### Concentration convention

We give the details of the simultaneous estimates used below. If $`N`$ variables in $`[0,R]`$ have a dependency graph of maximum degree less than $`D`$, the probability that their average differs from its mean by more than $`t`$ is at most

```math
2\exp\left(-\frac{2Nt^2}{D R^2}\right).
\tag{10}
```

Here we use graphs obtained by joining variables with intersecting sets of independent inputs. Color greedily with $`D`$ colors. Apply Hölder with exponents $`D`$ to the product of the exponentials of the centered color-class sums and use Hoeffding's exponential moment bound inside each class. This bounds the moment generating function of the centered total at $`s`$ by $`\exp(Ds^2 N R^2/8)`$, giving (10).

An observation involving a role, its neighbors, their heights and the corresponding local laws reads only tuples at key distance $`J+O(1)`$ from the key of that role. It reads activation and pair randomness only at positions within Hamming distance $`r+J+O(1)`$ of the role. This follows from the height formula, since witnesses farther than $`J+1`$ cannot raise a height. We may generate the pairs with independent private random numbers at the triples, using the specified tuples. Thus in (10) we can take

```math
D=\lceil Nd^{-190}\rceil
\tag{11}
```

for large $`d`$. Indeed the number of roles with keys within $`2J+O(1)`$ is $`O(Nd^{-200}(\log d)^{400})`$. The number within spatial distance $`2r+2J+O(1)`$ is at most $`e^{0.04d}`$, by the usual binomial sum bound at radius $`d/200`$. If instead the tuples are fixed, we may take $`D=\lceil e^{0.04d}\rceil`$. These bounds apply also to conditional expectations computed by integrating out local inputs, using the remaining inputs only.

### Three simultaneous estimates

With probability tending to one the heights are all at most $`J`$ and all three assertions below hold.

**Column totals.** For every $`a`$,

```math
1-\Delta_a\le \sum_u p_u(a)\le 1+2d^{-40}.
\tag{12}
```

Use (10) and (11) for $`N T_u(a)`$, bounded by $`d^{0.0001}`$ by (7), with error $`d^{-50}`$. This works simultaneously for all labels. The change at positive heights is uniformly negligible. Indeed (6) and (7) give

```math
\begin{aligned}
\mathbb E\sum_u\max_a |p_u(a)-T_u(a)|
&\le \sum_{j=1}^J 2\exp(2\cdot10^{-12}q_j-0.02q_{j-1})
\\ &\quad +d^{0.0001} e^{-0.02q_J}\lt d^{-100}.
\end{aligned}
```

Apply Markov's inequality with threshold $`d^{-45}`$.

**Pairs of odd labels.** For all $`a,a'\in A`$, at least $`Nd^{-0.0001}`$ rows have height zero with both labels in their support. In each such row both entries are at least $`1/(dN)`$ by (7).

To see this, condition on the tuples and on the activations. When $`|\mathcal C_{u0}|\le Cq_0`$, the chance of both labels being in $`S_{u0}`$ is at least $`(1-10^{-35})^{Cq_0}`$. Each pair draw has failure probability at most $`e^\sigma(4\epsilon+\delta)`$ by the minimum degree and (1), and the draws are conditionally independent. Remove the unconditional probabilities of excess count and of a positive height. The remaining probability is greater than $`2d^{-0.0001}`$ for large $`d`$. Apply (10) and (11) to the indicators and take a union bound over the pairs.

**Access to individual even labels.** For every $`b\in B`$, at least $`0.8N`$ even roles satisfy

```math
\prod_{u\in\Gamma(v)} p_u(\Gamma(b))\ge e^{-10^{-6}d}.
\tag{13}
```

Here the qualifying roles may depend on $`b`$. For each odd neighbor set $`m_u=p_{u0}(\Gamma(b))`$ and let $`I_u`$ indicate that the first entry of its actual tuple lies in $`\Gamma(b)`$. Since $`m_u`$ is its conditional probability in the fixed-level experiment,

```math
\mathbb E\big[I_u\log(1/m_u)\big]\le
\mathbb E(1-m_u)\le\epsilon ,
```

with zero contribution for $`I_u=0`$, using $`x\log(1/x)\le1-x`$. For a given $`v`$ there are at most 801 distinct tuple keys among the neighbors. The chance that any $`I_u=0`$ there is at most $`801\epsilon`$. By Markov's inequality, the sum of the indicated logarithms exceeds $`10^{-6}d`$ with probability at most $`10^6\epsilon`$. Also, by (6) the chance of any positive neighbor height is $`o(1)`$. Thus the probability in (13) exceeds $`0.9`$. Again (10) and (11) and a union bound suffice.

### Correction to exact column totals

On these simultaneous events let $`P`$ be the following doubly stochastic matrix. Start with the rows $`p_u`$. Send the column excesses above one to the deficits below one in any nonnegative transportation plan. For each ordered pair of columns involved, divide the transfer equally among the height-zero rows with both labels in their supports, using the supports before any transfers.

Each column sends a total at most $`2d^{-40}`$ or receives at most $`\Delta_a`$. A sending entry decreases by at most $`2d^{-40} d^{0.0001}/N`$ and started at least $`1/(dN)`$ if used. An increase is at most the extra term in (8). Thus the matrix has the original supports and

```math
(1-d^{-30})p_u(a)\le P_{ua}\le (1+d^{-30})\widehat p_u(a).
\tag{14}
```

In particular by (9), the bound on $`q_J`$ and the pair estimate,

```math
\max_{u,a} P_{ua}\le e^{0.001d}/N,\qquad
(P^{\mathsf T}P)_{a a'}\ge d^{-4}/N\quad (a,a'\in A).
\tag{15}
```

## 4. Sampling the first permutation

Use a random permutation from the odd roles to $`A`$ with probability proportional to $`\prod_u P_{u,\pi(u)}`$. This is defined because a doubly stochastic matrix has a perfect matching in its support by Hall's theorem. We claim that any prescriptions on $`m\le e^{0.02d}`$ distinct rows have joint probability at most

```math
(1+e^{-0.1d})^m\prod_{i=1}^m P_{u_i a_i}.
\tag{16}
```

It suffices to prove the one-row bound conditional on feasible earlier prescriptions, and multiply. Consider a row $`i`$ still free and a label $`a`$ still free. Suppose $`P_{ia}>0`$. For a permutation $`\pi`$ let $`R_{xy}=P_{x,\pi(y)}`$ on the rows. It is doubly stochastic. By (15), $`R^{\mathsf T} R`$ has every entry at least $`d^{-4}/N`$. Subtract $`d^{-4}`$ times the uniform matrix and divide by $`1-d^{-4}`$ to get another doubly stochastic matrix, an $`\ell^2`$ contraction. Thus on the orthogonal complement of constants the norm of $`R`$ is at most $`\sqrt{1-d^{-4}}`$. For $`l=\lceil d^7\rceil`$ every entry of $`R^l`$ and $`R^{l-1}`$ differs from $`1/N`$ by at most $`e^{-d^2}`$. Every positive power has entries at most $`p_* = e^{0.001d}/N`$.

Start at a permutation with $`\pi(i)=a`$. Sum the weights of length-$`l`$ walks in $`R`$ from $`i`$ back to $`i`$, with distinct rows before the final return and avoiding the fixed rows. The sum is at least

```math
1/N-e^{-d^2}-(l m+l^2)p_*^2\ge(1-e^{-0.2d})/N.
```

For a specified intermediate time and forbidden row the cost of visiting it and returning is at most $`p_*^2`$. For equality at two times separated by $`s`$, with $`0<s<l`$, bound the loop entry of $`R^s`$ by $`p_*`$ and the remaining return entry of $`R^{l-s}`$ by $`p_*`$.

Move the label of each next row on such a cycle to its predecessor. The permutation weight times the walk weight is unchanged when taking the new permutation and the reversed walk in its corresponding matrix. This follows by multiplying the entries on the old and new assignments, as rows outside the cycle stay fixed. In the reverse direction the first step from $`i`$ must go to the row now holding $`a`$, with weight $`P_{ia}`$. The remaining walk back has total weight at most $`1/N+e^{-d^2}`$. The reversal is injective on the weighted objects. Sum over permutations respecting the earlier prescriptions and divide the two estimates to prove (16). Zero entries or incompatible prescriptions have zero probability. In particular, (16) applies by summation to any event on that many rows, by comparison with independent draws from $`P`$.

## 5. Inferring pairs from the observed odd labels

We construct the measures in Section 1. There are two distinct experiments. In this section we use the auxiliary random data from Sections 2 and 3 with independent observations. In Section 7 we evaluate the resulting functions at the actual permutation.

At $`v`$ let $`E_j`$ be the event that $`h(v)=j\le J`$ and all its odd neighbors have heights at most $`J`$. The role $`v`$ is understood in this notation. On this event write $`Z_1,\ldots,Z_{q_j}`$ for the list at $`v`$. Conditional on all the auxiliary data, draw the $`d`$ observations $`y=(y_u:u\in\Gamma(v))`$ independently from $`\widehat p_u`$. Given just $`\alpha`$, put

```math
m_j(y\mid\alpha)=\Pr(E_j,\text{ observations }y\mid\alpha).
```

We integrate over the activations and pair values as well as the observations. For positive $`m_j`$, let $`z_v=z_v(\alpha,j,y)`$ be the conditional law of a uniformly chosen entry of the list given $`\alpha,E_j,y`$, averaging the $`q_j`$ coordinate marginals of the conditional list law. Define

```math
W_v(b,b')=\min\{z_v(b,b'),M\nu(b,b')\}.
\tag{17}
```

Use zero when the conditioning has zero mass or no such event occurs. The uniform choice is from the list positions, counting repeated pairs with multiplicity. The function at positive mass is supported on $`L_v(y)^2`$, where $`L_v(y)=\bigcap_{u\sim v}\Gamma(y_u)`$. Indeed, every realization contributing to this conditional law has both labels of every listed pair adjacent to every observed label by Section 2 and the supports in (8).

Below, $`\mathbb E_{\widehat p}`$ includes the auxiliary data and these independent draws. The notation $`\mathbb E_p`$ uses the same functions (17), **including the same inference rule**, with independent observations from $`p_u`$ instead. Both experiments give zero contribution if all $`E_j`$ fail. Conditional versions will also be used.

### A lower bound for the mass at a given observation

For fixed $`\alpha,j`$ the first $`q=q_j`$ pairs at that level, when available, have product law $`\nu_{g(v)}^{\otimes q}`$ conditional on the activations, before imposing $`E_j`$. For any prescribed list $`\mathbf z`$,

```math
\Pr(E_j,y,\mathbf Z=\mathbf z\mid\alpha)
\le \left(\frac{e^{2\cdot10^{-9}q}}{N}\right)^d
       e^{\sigma q}\nu^{\otimes q}(\mathbf z).
\tag{18}
```

Indeed, on the event the neighbor heights are at most $`j+1`$, so (9) bounds the likelihood of $`y`$. After taking out that bound we can drop the height tests altogether, keeping availability of the first $`q`$ pairs. This order avoids conditioning the original pair draws on having passed a height test.

If

```math
m_j(y\mid\alpha)\ge N^{-d}\exp(-10^{-9}d q_j),
\tag{19}
```

the conditional joint list distribution is bounded by $`\exp(4\cdot10^{-9}d q)`$ times $`\nu^{\otimes q}`$. Write $`D(P\Vert Q)`$ for relative entropy with natural logarithms. Relative entropy against a product law dominates the sum of the marginal relative entropies, by subadditivity of entropy. Convexity then gives

```math
D(z_v\Vert\nu)\le 4\cdot10^{-9}d.
```

For any probability $`z`$ let $`F=\{w:z(w)>M\nu(w)\}`$. Grouping into $`F`$ and its complement shows

```math
z(F)\le\frac{D(z\Vert\nu)+\log 2}{\log M},
\tag{20}
```

since $`\nu(F)\le 1/M`$. This bounds the mass removed in (17). Thus (19) gives $`W_v(B,B)\ge0.99`$ for large $`d`$. Conditional on $`\alpha`$, the total probability in the experiment with $`\widehat p`$ of an $`E_j`$ with (19) failing is at most

```math
\sum_{j=0}^J \exp(-10^{-9} d q_j),
\tag{21}
```

by summing over the $`N^d`$ possible observations.

### An upper bound for each pair in expectation

For every $`v`$ and pair $`w`$,

```math
\mathbb E_{\widehat p} W_v(w)\le (1+10^{-140})\nu(w).
\tag{22}
```

With $`\alpha`$ fixed, we also have the rougher bound $`2(J+1)\nu(w)`$. Indeed we may replace $`W_v`$ by $`z_v`$ for an upper bound. Its integral on $`E_j`$ is the expected fraction of entries equal to $`w`$ times the event indicator. Dropping the height tests bounds this contribution by $`\xi_{g(v)}^{-1}\nu(w)`$, proving the conditional bound. For $`j=0`$ integrate this estimate with (4).

For $`j\ge1`$, count all active triples at level $`j`$, key $`g(v)`$, within distance $`r`$ of $`v`$ with value $`w`$, on $`h(v)\ge j`$, and divide by $`q_j`$. By the prescribed-activation version of (6), the resulting expectation is at most

```math
\frac{V}{q_j}\frac{2q_j}{V}\,e^{-0.02 q_{j-1}}\nu(w).
```

Summing proves (22). The same conditional bound with factor $`3(J+1)`$ holds for $`\mathbb E_p`$ because $`p_u\le(1+2d^{-39})\widehat p_u`$ on the nonzero rows.

### The average loss is much smaller

To choose $`\mu`$ we will need a much smaller average loss than the uniform one percent allowance. We show

```math
\mathbb E_p W_v(B,B)\ge 1-10^{-100}.
\tag{23}
```

First estimate the information entering a single odd row at a fixed level. For $`j=0,1`$,

```math
\mathbb E\big[\mathbf{1}_{|\mathcal C_{uj}|\le Cq_j} D(p_{uj}\Vert U_A)\big]
\le C q_j\,10^{-180}.
\tag{24}
```

Fix the activations passing the count test. Condition on the tuples other than the one at $`g(u)`$. The expected relative entropy of the posterior for its first entry is the mutual information between that entry and the observed pairs, given these fixed data. It is bounded by the mutual information for the whole tuple. This in turn is at most the average relative entropy of the pair law given all tuples against a product of copies of $`\nu`$. Indeed this latter quantity is the mutual information plus the relative entropy of the mixed pair law against the reference law, by factoring the likelihood ratio. The product comparison costs $`\sum\log(1/\xi_g)`$, summed over the active triples in the test. Averaging over the tuples, (4) gives (24).

On $`E_0`$, each odd neighbor has height zero or one. On the height-$`j`$ event the law (8) is a mixture of $`p_{uj}`$ and another probability with mixing weight at most $`2d^{-39}`$ on the latter. The relative entropy of any probability against $`U_A`$ is at most $`\log N`$. By nonnegativity, convexity and (24),

```math
\mathbb E\big[\mathbf{1}_{E_0}D(\widehat p_u\Vert U_A)\big]
\le 3Cq_0\,10^{-180}+2d^{-39}\log N.
\tag{25}
```

For this formula the integrand is taken to be zero outside the event.

We detail the joint comparison, since the event of selecting level zero can depend on the pairs to be inferred. Put $`q=q_0`$. Use the law of all the data and observations restricted to $`E_0`$, with no division by its probability. Compare to a probability law with the same tuple and activation distribution. In the comparison, replace the first $`q`$ pairs at level zero at $`v`$ by independent $`\nu`$ draws, leaving the conditional law of all other pairs as before. If there are too few triples, use an independent dummy list of length $`q`$ instead. Use independent uniform observations on $`A`$ in the comparison. Its marginal on $`\alpha,y,\mathbf Z`$ is the product of the tuple law, $`U_A^{\otimes d}`$ and $`\nu^{\otimes q}`$.

For a subprobability $`P`$ we use $`D(P\Vert Q)=\sum P\log(P/Q)`$ with zero terms omitted. The log-sum inequality still gives monotonicity under taking marginals. On $`E_0`$ the log likelihood ratio of the restricted law against the comparison is

```math
q\log(1/\xi_{g(v)})+\sum_{u\sim v}\log(N\widehat p_u(y_u)).
```

Upon integration the first term costs at most $`q\,10^{-180}`$, and the second is bounded by summing (25), since $`E_0`$ is determined before the observations. Take the marginal on $`\alpha,y,\mathbf Z`$ and split the relative entropy into that of $`\alpha,y`$ and the integrated conditional entropy cost for the list. The first part is at least $`-1`$, since a subprobability of mass $`s`$ against a probability has relative entropy at least $`s\log s`$. As in (18)–(20), average the coordinate marginals and use convexity. We get

```math
\mathbb E_{\widehat p}[\mathbf{1}_{E_0}D(z_v\Vert\nu)]
\le \frac{1+q\,10^{-180}
  +d(3Cq\,10^{-180}+2d^{-39}\log N)}{q}.
```

Using (20) with this bound, the limit superior of the expected loss on $`E_0`$ is at most $`3C\,10^{-180}/\lambda`$. By (6), $`\Pr(E_0)=1-o(1)`$. Changing the observation law from $`\widehat p`$ to $`p`$ changes the expectation of a function in $`[0,1]`$ by at most $`2d^{-38}`$, by (8) and the product total variation bound. This proves (23).

## 6. Choosing the distribution of the second label

For each permitted $`\mu`$ use the two marginals under the original row laws, putting

```math
H_b=\frac1N\sum_v
   \mathbb E_p\big[W_v(b,B)+W_v(B,b)\big],
\qquad l_b=(U(b)+\mu(b)-H_b)_+.
```

The sum of the $`l_b`$ is at most $`\delta/4`$ for large $`d`$. Indeed the sum of the $`H_b`$ is at least $`2(1-10^{-100})`$ by (23), and by (22) and $`p_u\le(1+2d^{-39})\widehat p_u`$,

```math
H_b\le(1+10^{-140})(1+2d^{-39})^d (U(b)+\mu(b)).
```

The sum of the positive excesses is therefore at most $`2\big((1+10^{-140})(1+2d^{-39})^d-1\big)`$. Adding this to the total signed shortfall gives the assertion.

Set

```math
r_b=\min\{2l_b,(M-1)/N\},\qquad R=\sum_b r_b.
```

Map $`\mu`$ to the probability with entries $`(1-R)U(b)+r_b`$. Since $`R\le\delta/2`$ this maps the compact convex set (1) to itself. The map is continuous. All random data spaces for a fixed dimension are finite. Every pair has strictly positive base probability. The admissible pair supports and height tests for fixed data are independent of $`\mu`$. The supports of the posterior rows in Section 3 are fixed for each realization, and (8) preserves them. Hence the observation probabilities used as denominators in Section 5 are either always positive or identically zero for the given tuple values, level and observations. All the expectations, minima and positive parts used in the map are continuous.

Take a fixed point by Brouwer's theorem and use that $`\mu`$ throughout the construction. Apart from at most $`N/(M-1)`$ labels where the cap in $`r_b`$ is attained, we have

```math
H_b\ge U(b)+\mu(b)-l_b
      =(1.5-R/2)U(b)+0.5\mu(b).
\tag{26}
```

This leaves slack even for labels whose second-coordinate weight is much larger than their uniform weight. We will use (13) to handle sets small enough that the exceptions could matter.

## 7. Transferring the estimates to one permutation

All the following estimates are for the fixed choice of $`\mu`$. We first fix auxiliary data and then sample a permutation using Section 4. Throughout, when testing a particular ordered pair $`w`$ use the normalized function

```math
F_v=W_v(w)/\nu(w)\in[0,M].
```

Here $`W_v`$ is given by (17) for the auxiliary data and the observed labels at the neighbors. It uses the inference rule integrating over the random activations and pair values, even when evaluated for a specified realization. This distinction ensures that its support statement and its bounds in expectation are both available.

### Fixing the auxiliary data

For $`s=p`$ or $`s=\widehat p`$, let $`f_{vs}`$ be the expectation of $`F_v`$ over just the independent neighbor observations from the indicated rows, with all auxiliary data fixed. It is zero if no $`E_j`$ holds at $`v`$. With probability tending to one, simultaneously for both choices and every $`w`$,

```math
\left|\frac1N\sum_v f_{vs}-\frac1N\sum_v\mathbb E_s F_v\right|
 \le 0.001.
\tag{27}
```

First, the functions $`\mathbb E[f_{vs}\mid\alpha]`$ are bounded by $`3(J+1)`$ by Section 5. They depend on tuples only at key distance $`J+O(1)`$. In particular, in computing (17) conditional on $`\alpha`$, only such tuple values enter the experiment at $`v`$. The $`\Delta_a`$ in (8) are deterministic. Apply (10) and (11) with tolerance $`0.0005`$.

Second, conditional on $`\alpha`$, the functions $`f_{vs}`$ are bounded by $`M`$ and use only the spatial inputs described after (11). Apply (10) with $`D=\lceil e^{0.04d}\rceil`$, again with tolerance $`0.0005`$. In both steps the tail bounds admit a union over $`2N^2`$ tests since their negative log bounds grow faster than $`d`$. This proves (27).

We also need to avoid (19) failing. Given the auxiliary data, let $`b_v^*`$ be the probability under the independent $`\widehat p`$ observations that some $`E_j`$ occurs at $`v`$ with (19) failing. By (21),

```math
\mathbb E\sum_v b_v^*
\le N\sum_{j=0}^J \exp(-10^{-9} d q_j)=o(1).
```

In particular, with probability tending to one $`\sum_v b_v^*\le 1/100`$. Fix data having this property, (27), all heights at most $`J`$, and the simultaneous properties in Section 3. Correct the rows to $`P`$ as in that section.

### Comparison of the empirical pair entries

Write $`f_{vP}`$ for the independent expectation using rows of $`P`$ on the neighbors. By (14) and nonnegativity,

```math
(1-d^{-30})^d f_{vp}\le f_{vP}\le (1+d^{-30})^d f_{v\widehat p}.
\tag{28}
```

With probability tending to one under the permutation in Section 4,

```math
\left|\frac1N\sum_v F_v(\pi)-\frac1N\sum_v f_{vP}\right|
\le 0.001
\quad\text{for every pair }w.
\tag{29}
```

Here $`F_v(\pi)`$ uses the actual odd labels of $`\pi`$. We justify this estimate without asserting independence for disjoint neighborhoods under a permutation.

Independently of the permutation take $`m=\lceil e^{0.01d}\rceil`$ uniform even roles with replacement and condition on disjoint odd neighborhoods. This conditioning event has probability $`1-o(1)`$ by the union bound $`O(m^2 d^2/N)`$ for intersections. For any fixed values in $`[0,M]`$ on the roles, the sampled mean differs from their population mean by more than $`0.0003`$ with probability at most

```math
4\exp\left(-2m(0.0003)^2/M^2\right)
```

by Hoeffding's bound before conditioning. Apply this both to the values $`F_v(\pi)`$ with the permutation fixed and to $`f_{vP}`$.

Given a fixed such sample of roles, the difference between the sampled means of $`F_v`$ and $`f_{vP}`$ has the same tail bound with independent observations from $`P`$, since the neighborhoods are disjoint. By (16) the bound for the permutation is at most this times $`(1+e^{-0.1d})^{md}=1+o(1)`$. The triangle inequality and a union bound over $`N^2`$ pairs prove (29), since $`m/M^2`$ is exponential in $`d`$. The assertion in (29) concerns only the permutation, so the auxiliary sample may be discarded.

For the upper bound in (2), combine (22) and (27)–(29) to get

```math
\overline W(w)/\nu(w)
 \le 0.001+(1+d^{-30})^d(1+10^{-140}+0.001)<1.01.
```

For the lower bound, multiply the lower estimates by $`\nu(w)`$ and sum over each of the two coordinate slices containing $`b`$. This gives

```math
\overline W(b,B)+\overline W(B,b)
\ge (1-d^{-30})^d H_b -0.002(U(b)+\mu(b)).
```

By (26) and (1) this exceeds $`1.9/N`$ outside the stated exception set.

By (14), (16) and our bound on $`\sum_v b_v^*`$, the probability of (19) failing at any role is at most

```math
(1+e^{-0.1d})^d(1+d^{-30})^d/100<0.02.
```

Thus with probability bounded away from zero the preceding estimates hold and every measure (17) has mass at least $`0.99`$.

### Very small sets

It remains to prove (3) with probability tending to one. Fix $`b`$. In the family of at least $`0.8N`$ roles given by (13), each role has independent-observation probability at least $`(1-d^{-30})^d e^{-10^{-6}d}`$ of having $`b`$ in its list, by (14).

Take $`m'=\lceil e^{0.000002d}\rceil`$ independent uniform members of this family conditioned on disjoint neighborhoods. Again the conditioning has probability $`1-o(1)`$. Given the chosen roles, (16) bounds the probability that their lists under the permutation all miss $`b`$ by

```math
(1+e^{-0.1d})^{dm'}
\exp\big(-m'(1-d^{-30})^d e^{-10^{-6}d}\big).
```

This is $`o(1/N)`$. On the other hand, conditional on any permutation failing (3) at $`b`$, the sample misses all hits with probability at least $`1-o(1)`$, by the union bound $`m'e^{-0.000004d}/0.8`$ before conditioning. Therefore the chance that (3) fails for the fixed label is $`o(1/N)`$. Sum over $`B`$.

Choose a permutation satisfying all these conditions. By (14) it uses only the specified supports, so its observations on every neighborhood have positive probability in the corresponding experiment. We have obtained (2), (3) and the required masses on the compatible pairs simultaneously. Section 1 now supplies a bijection for the even roles. This proves the bipartite assertion and the theorem.
