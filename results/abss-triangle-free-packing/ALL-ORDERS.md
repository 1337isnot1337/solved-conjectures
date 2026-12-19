# A logarithmic packing bound for triangle-free graphs at every order

**Theorem.** There is an absolute constant $`C`$ with the following property. Let $`F,H`$ be simple graphs on $`n`$ vertices with maximum degrees $`D,d\ge1`$, and let $`F`$ be triangle-free. Write $`m=\min(D,d)`$. If

```math
 n\ge C\,\frac{Dd}{\log(2+m)},
```

then there is a bijection carrying edges of $`F`$ to nonedges of $`H`$.

In particular, neither degree needs to be small compared with a fixed power of the other. The gain applies when both are of order $`\sqrt{n\log n}`$ with sufficiently small constants. The smaller degree in the logarithm matters. See the [source discussion, barriers and checks](ALL-ORDERS-AUDIT.md).

We may take $`m`$ sufficiently large throughout. Indeed, when $`m`$ is bounded a sufficiently large constant gives $`n>2Dd+2`$. In a bijection with fewest conflicts, swapping an endpoint of a conflicting edge with a vertex outside that edge costs at most $`Dd`$ choices for each of the two vertices to avoid new conflicts, an immediate contradiction.

## 1. Orders at least twice the fifth power of the smaller degree

We use the [original grouped proof](PROOF.md) and its [concentration](CONCENTRATION.md) and [completion](COMPLETION.md) lemmas. If $`D\le d`$, its row graph can be taken to be $`F`$, giving the conclusion directly for $`C`$ sufficiently large. Otherwise use $`H`$ for the rows and $`F`$ as the forbidden graph on labels. The row degree parameter of that proof is then $`m=d`$, and the forbidden degree is at most $`10^{-13}n\log m/m`$ by increasing $`C`$. We verify the two changes when it is the forbidden graph which is triangle-free.

1. In Section 4 of the original proof, the first product estimate is needed only for cells on an edge of the row graph and an edge of the forbidden graph. Indeed the two statistics $`D_{xy},J_{Ai}`$ have this restriction. At any shared proposing neighbor, the two failure events are mutually exclusive. A proposed label cannot be adjacent to both ends of an edge of a triangle-free graph. If the failure probabilities at this proposer are $`a,b`$, joint survival has probability $`1-a-b\le(1-a)(1-b)`$. Multiplication over independent proposers gives the upper bound by separate survival probabilities, sufficient in place of equality. The subtraction for removal of the two or three summed indices uses the uniqueness of a neighbor in a given group, independent proposals and the per-proposer probability bound. All three still hold. The second product, with a common row, already takes account of shared proposals.
2. In Section 3 of the concentration proof, rejections within $`U=N_R(x)`$ can now involve two members of $`U`$. Use the directed-cut estimate from the [bounded-codegree packing argument](https://github.com/1337isnot1337/solved-conjectures/blob/737d43eb9c868a3e2fd35cab05838f04fb895143/research/packing-bounded-codegree/GROUPS.md#3-rejections-around-a-vertex). Specifically, give $`U`$ distinct binary names and split its internal directed edges by a bit where the endpoints differ, using each direction. For each of the $`O(\log m)`$ cuts, first expose its target side. The number of incidences into proposing targets is at most $`2\theta m^2`$ except with probability $`\exp(-\Omega(\theta m))`$, since the independent indicators have incidence weights at most $`m`$ summing to at most $`m^2`$. On this event the independent source conflict indicators have mean sum at most $`2\theta^2 m L=2m^{0.77}`$ in that proof's parameters. With failure probability $`\exp(-\Omega(m^{0.78}))`$ their count is at most $`m^{0.78}`$. The same argument works for the cut to outside neighbors. Summing the counts costs $`o(m^{0.79})`$, leaving the original rejection bound. Collisions within groups and all other concentration estimates use only distance at least three between distinct members of each group and the stated degree bounds.

The original parameters, induction, local lemma and final assignment are therefore unchanged. This proves the theorem in the large-order range.

## 2. A weighted process in the remaining range

Suppose $`n\lt 2m^5`$. For sufficiently large $`m`$ and $`C`$ we have

```math
 n^{0.19}\le D,d\le n^{0.82},\qquad
 Dd/n\le10^{-14}\log n .
```

Use rows in $`F`$ and columns in $`H`$. We will maintain a nonnegative matrix of allowed assignments, using the logarithmic potential of the [earlier proof](PROOF.md#3-a-round). The difficulty is to preserve the needed estimates inside a single square matrix, since vertices can now have many neighbors in the same group.

After $`s`$ assignments let $`A,B`$ denote the remaining rows and columns, of size $`u=n-s`$, and set $`p=u/n`$. Fix

```math
 \rho=n^{-0.003},\qquad K=n^{0.00001},\qquad
 L=n^{0.02},\qquad \eta=n^{-0.05}.
```

Stop when $`u=\lceil\rho n\rceil`$. The matrix $`W=(w_{xi})`$ on $`A\times B`$ starts with all entries one. Throughout, every positive entry is in $`[1,K]`$ and is compatible with the assignments already made. Define

```math
 g(0)=0,\qquad g(w)=w(1-\log(w)/\log K)\quad(w>0).
```

On retained entries $`0\le g(w)\le w`$. In statistics below, all summation indices range over the remaining sets. Sums over edges use both orientations. Put

```math
\begin{aligned}
 r_x&=\frac1n\sum_i g(w_{xi}), & b_i&=\frac1n\sum_x g(w_{xi}),
\\ C_{ij}&=\frac1n\sum_x w_{xi}w_{xj},
 & T_{xy}&=\frac{1}{nd}\sum_{ij\in E(H)}w_{xi}w_{yj} \quad(xy\in E(F)),
\\ J_i&=\frac{1}{nDd}\sum_{xy\in E(F)}\sum_{j\in N_H(i)}w_{xi}w_{yj}.
\end{aligned}
```

We require the following inequalities for all surviving fixed indices, including equal column indices in $`C`$.

```math
\begin{aligned}
 |N_F(x)\cap A|/D,\quad |N_H(i)\cap B|/d&\le p+4\eta,
\\ r_x,\quad b_i&\ge0.99p,
\\ \frac1n\sum_{j\in B}(C_{ij}-p)_+&\le 4\eta,
\\ T_{xy}&\le p^2+4\eta,\qquad J_i\le p^3+4\eta .
\end{aligned}
```

All hold initially. They give the [fractional matching criterion](COMPLETION.md#1-a-fractional-matching-criterion). Indeed the row and column means are at least $`0.99`$, and the excess for each column, normalized by the current size, is at most $`4\eta/p^2=o(1)`$. Thus we can choose a doubly stochastic matrix $`M`$ with $`M_{xi}\le16w_{xi}/u`$.

## 3. One assignment

Select a pair $`(y,j)`$ with probability $`M_{yj}/u`$ and assign $`y`$ to $`j`$. Both marginals are uniform. Strike every cell $`xi`$ for which $`xy\in E(F)`$ and $`ij\in E(H)`$. The strike probability given the current state satisfies

```math
 h_{xi}=\frac1u\sum_{y\in N_F(x),\,j\in N_H(i)}M_{yj}
 \le16K Dd/u^2\le L/n .
```

Set struck entries to zero. For an unstruck entry use $`w_{xi}/(1-h_{xi})`$, replacing this by zero if it exceeds $`K`$. Remove the selected row and column. For any fixed statistic evaluate the transition on the old matrix, restricting **only the summed indices** to surviving rows and columns. Stop following it after this step if any fixed index has disappeared. This avoids conditioning on the survival of those indices.

Write $`\mathbb E_s`$ for expectation conditional on the state before the step, and use primes for the next values.

### Degree and potential estimates

Each normalized degree has conditional mean its old value times $`1-1/u`$. For a retained weight $`w`$ at a cell with hazard $`h`$, before restricting the summation indices, the expected new potential is at least

```math
 (1-h)g(w/(1-h))
 \ge g(w)-2wh/\log K .
```

The cutoff can only improve this lower bound. Removing the summed index has probability $`1/u`$, at which the potential lost is at most $`g(w)/(1-h)`$. Thus the expected next potential at that cell including index removal is at least

```math
 (1-1/u)g(w)-2wh/\log K-O(KL/(nu)).
```

The sum of hazards weighted by entries can be controlled without any uniformity assumption on the lists of individual neighbors. For a row, using the remaining degree and edge estimates,

```math
 \frac1n\sum_i w_{xi}h_{xi}
 \le\frac{16}{nu^2}\sum_{y\in N_F(x)}nd\,T_{xy}
 \le\frac{64pDd}{n^2}.
```

Here $`|N_F(x)\cap A|\le 2pD`$ and $`T_{xy}\le2p^2`$. For a column the analogous sum is at most $`16 Dd J_i/u^2\le32pDd/n^2`$. For either statistic $`Z=r_x,b_i`$ this gives

```math
 \mathbb E_s Z'\ge (1-1/u)Z
 -128pDd/(n^2\log K)-O(KL/(nu)).
```

### Products across an edge

Consider $`w_{xi}w_{yj}`$ for $`xy\in E(F),ij\in E(H)`$. Both cells cannot be struck by the same chosen pair because $`F`$ is triangle-free. Thus joint survival before cutoff is at most the product of separate survivals. The rescaled product, omitting cutoffs for an upper bound, has expectation at most the old product.

In $`T_{xy}`$ the two summed columns must survive. In $`J_i`$ the summed indices are the two rows and the second column. Write $`k=2,3`$, respectively. The probability of removing one of these objects without a strike to either cell is at least

```math
 k/u-O\!\left(K(1+D+d)/u^2\right).
```

Indeed every object has removal probability $`1/u`$. Removing both a specified row and a specified column costs at most $`16K/u^2`$. A specified row removal together with a strike to a specified cell allows at most $`d`$ choices for the chosen column. Similarly a specified column removal and strike allow at most $`D`$ rows. Sum the bounds over the constantly many pairs of events.

On this removed, unstruck event the rescaled product before cutoff is at least the old product. Consequently for $`Z=T_{xy},J_i`$, respectively,

```math
 \mathbb E_s Z'\le (1-k/u) Z+O\!\left(K^3(1+D+d)/u^2\right).
```

The normalizations work here because there are at most $`nd`$ and $`nDd`$ possible terms.

### Products in the same row

For columns $`i,j`$ let $`h_{xij}`$ be the probability of striking both entries in row $`x`$. This includes $`h_{xii}=h_{xi}`$. The ratio of joint to separate survival probabilities is at most $`1+2h_{xij}`$, by expanding the numerator and using $`h_{xi},h_{xj}\le L/n`$. Removal of row $`x`$ precludes both strikes. Thus

```math
 \mathbb E_s C'_{ij}\le (1-1/u) C_{ij}+G_{ij},\qquad
 G_{ij}=\frac{2K^2}{n}\sum_x h_{xij}.
```

For each row a strike at column $`i`$ can strike at most $`d`$ columns in total there. Hence $`\sum_j h_{xij}\le d h_{xi}`$ and

```math
 \frac1n\sum_{j\in B}G_{ij}\le 2K^2 d L/n^2 .
```

## 4. Concentration with a single chosen pair

Stop the process on the first failure of any required inequality. For each statistic $`Z`$ use the martingale differences $`Z'-\mathbb E_s Z'`$, padded with zeros when stopped or after its fixed indices disappear. We show that with positive probability every prefix of every difference sum has absolute value at most $`\eta`$.

For a given state form the scaled matrix with cutoffs **before** strikes and removals. This is deterministic. For each statistic the actual update is its value on this intermediate matrix minus a nonnegative random loss $`Y`$. For degrees use the old degree as intermediate value. We claim

```math
 Y=O(K^2 n^{-0.18}),\qquad \mathbb E_sY=O(K^2 L/n).
```

For the first estimate here is a count of affected terms, using only degree bounds.

- Degree losses are at most $`1/D`$ or $`1/d`$ after normalization. In a row or column potential at most $`1+d`$ or $`1+D`$ entries are lost. For a column product at most $`1+2D`$ rows contribute to the loss.
- For $`T_{xy}`$ a removed column costs at most $`2d`$ terms. Strikes in the two rows cost at most $`2d^2`$ terms.
- For $`J_i`$ the removed row costs at most $`2Dd`$ terms, and the removed column at most $`nD`$ terms. At most $`D`$ rows can be struck in column $`i`$, each costing at most $`Dd`$ terms. Strikes to the other factor involve at most $`Dd`$ cells, each appearing with at most $`D`$ choices of first row. After division by $`nDd`$, the loss is $`O(K^2(1/d+D/n))`$.

For the mean bound each surviving intermediate term is lost with probability at most $`3/u+2L/n`$, by the uniform marginals and the strike bound. Its value before normalization is at most $`K^2`$. The possible term counts are at most the respective normalization denominators. This also covers the degree tests.

The sum of conditional variances over at most $`n`$ steps is therefore $`O(K^4 L n^{-0.18})\le n^{-0.14}`$ for large $`n`$. Absolute martingale increments are at most $`n^{-0.14}`$ as well. With $`v=n^{-0.14}`$ the probability of a given prefix exceeding $`\eta`$ in absolute value is at most $`2\exp(-\eta^2/(4v))`$. Indeed for either sign take $`\lambda=\eta/(2v)`$ and use $`e^z\le1+z+z^2`$ for $`z\le1`$ on each scaled increment. The exponential of $`\lambda`$ times the running sum less $`\lambda^2`$ times the accumulated conditional variance is a supermartingale. Markov's inequality proves the bound. A union bound covers the $`O(n^3)`$ test-prefix pairs.

## 5. Propagation and completion

Work on the event just obtained. In a recurrence with contraction factors in $`[0,1]`$, the cumulative error from the martingale differences is at most $`2\eta`$ in absolute value. Indeed their coefficients at a given time are nondecreasing products of subsequent factors, between zero and one. Summation by parts bounds the weighted sum by twice the maximum absolute prefix sum.

This immediately gives the degree bounds. For the edge statistics use $`1-k/u\le(1-1/u)^k`$. Their accumulated deterministic error is

```math
 O\!\left(K^3(1+D+d)/(\rho^2 n)\right)=o(\eta).
```

For each surviving column pair the positive excess over $`p`$ is at most $`2\eta`$ plus the cumulative $`G_{ij}`$. Average over surviving columns with denominator $`n`$ and use nonnegativity. The additional error is at most $`2K^2dL/n=o(\eta)`$.

For the potentials the factor $`1-1/u`$ equals $`p_{s+1}/p_s`$. After division by the final value of $`p`$ at any prefix, the loss from one in either potential ratio is at most

```math
 2\eta/\rho + 256Dd/(n\log K)+O(KL/(\rho^2 n))\lt0.01 .
```

Here $`p_s/p_{s+1}\le 2`$, $`Dd/n\le10^{-14}\log n`$, and $`\log K=10^{-5}\log n`$. Thus no first failure is possible.

At the stopping size the row and column means are at least $`0.99`$ and every normalized column excess is at most $`4\eta/p^2=o(1)`$. The remaining maximum degrees are at most $`a=2pD,b=2pd`$. We have

```math
 Kab/u\le 4KpDd/n=o(1),\qquad
 K^5 a\log^2 u/u\le 2K^5 D\log^2 n/n=o(1).
```

Apply the [rotation lemma](ROTATIONS.md) to the remaining matrix. Its positive entries respect all the earlier assignments, and the new bijection has no internal conflict. This proves the theorem.
