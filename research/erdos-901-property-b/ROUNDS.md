# A square-root lower bound for Property B

OpenAI Codex and Cinna Davis · 25 December 2026 · [Erdős 901](https://www.erdosproblems.com/901) · [Issue 1607](https://github.com/1337isnot1337/solved-conjectures/issues/1607)

**Research candidate.** Write $m(n)$ for the minimum number of edges of a finite $n$-uniform hypergraph without a proper two-coloring. For all sufficiently large $n$,

```math
 m(n)>10^{-18}\,2^n\sqrt n .                                            \tag{1}
```

This improves the [capped second moment bound](https://github.com/1337isnot1337/solved-conjectures/blob/bc442581c0553d9904910a2cf6bb2c48d3c9c080/results/erdos-901-property-b/CAPPED.md) by removing the iterated logarithm. It leaves open the order $`n2^n`$ suggested by [Erdős and Lovász, page 610](https://users.renyi.hu/~p_erdos/1975-34.pdf#page=2).

The main change is how we handle an edge whose vertices are being queried too often. Pause along the query history and start another round on a smaller family, renormalizing by its total weight. We use dyadic intervals of the sum of squared query weights to decide where to pause. There are many short intervals, but acquiring many positive likelihood factors in a short interval has an exceptionally small probability after a change of measure. All rank cuts use the same queries.

## 1. The cut and scale of a failure

Suppose a counterexample has $m$ edges. Use natural logarithms unless specified and put

```math
 c=10^{-18},\quad M=m2^{-n}\le c\sqrt n,\quad L=\log n,\quad b=\log L,\quad
 l=\tfrac12-L/(4n),\quad h=\tfrac12+L/(4n),\quad p_* =1-l .
```

Give all vertices independent uniform ranks $T_x$ in $`[0,1]`$. As in [Cherkashin and Kozik](https://arxiv.org/pdf/1310.1368#page=2), process them in increasing order, giving each the positive sign unless that would complete an all-positive edge. An all-negative edge $F$ must result. For each $`x\in F`$ there is a witness edge meeting $F$ just at $x$ with its other vertices earlier. Call those other vertices a link at $x$. Except with probability at most $`ml^n\le c`$ no edge lies below $l$, so by its first witness any failing edge has all ranks above $l$.

For fixed $F$ and fixed outside ranks, let $b_x$ be the earliest completion time of any link at $x$, clamped to $`[l,h]`$ and set to $h$ if no link exists. A failure with minimum above $l$ requires $`T_x\ge b_x`$ for all $`x\in F`$. This box has conditional probability $P$. Write

```math
 P=\prod_{x\in F}(1-b_x),\qquad R=\frac1n\sum_{x\in F}(1-b_x)^n .
```

For $`l\le y\lt h`$ call a vertex early if its rank is at most $y$ and active in $F$ if it has a link of entirely early vertices. If $d_F$ edges meet $F$ just once, the expected number active is at most $`d_F y^{n-1}`$. Integrating the derivative of $`(1-y)^n`$ from each $b_x$ to $h$ gives

```math
 \sum_F \mathbb E R\le m(1-h)^n+m^2(h-l)4^{1-n}\le c+2c^2 L.
```

Discard boxes with $`P\lt R/L`$ at cost at most $`c/L+2c^2`$.

Order the $b_x$ increasingly as $b_1,\ldots,b_n$. Put $`u_i=n\log(1-b_i)`$ and $`k_0=\lceil n/(4b)\rceil`$. Choose the first $`k\ge k_0`$ satisfying

```math
 u_k\ge \log P+4\log(n/k)-6 .
```

Such a $k$ exists. By Jensen the sum of $`u_i-\log P`$ over the first $k_0$ terms is at most $`k_0\log(nL/k_0)=(1/4+o(1))n`$. If the inequality fails at every later index, the remaining sum is at most $`4n-6(n-k_0)`$, since $`\sum_{i=1}^n\log(n/i)\le n`$. The total must be zero.

Take a grid of spacing $1/n$ with independent uniform offset in $`[0,1/n)`$. Choose the first grid point $`y\ge b_k`$, put $p=1-y$, and use the scale $`a=2^{-j}`$ with integer $`j\ge0`$ and $`an/2\lt k\le an`$. These choices use only the grid and outside ranks. As $`p\ge1/3`$,

```math
 P\le e^9(k/n)^4p^n .                                                   \tag{2}
```

Set $`h_a=1/2+(L+4\log a)/(4n)`$. Discard choices with $`y\ge h_a`$. At scale $a$ this costs at most $`e^9 a^4 m(1-h_a)^n\le e^9 c a^2`$. Also discard samples with more than $`an/256`$ edges entirely below $h_a$ for any scale. This costs at most $`\sum_a 256ca`$, since $`m h_a^n\le cna^2`$. Only scales with $`a\ge1/(4b)`$ are needed.

With probability greater than $0.99$ some $F$ therefore satisfies its box constraints at its chosen cut $`l\le y\lt h_a`$ and scale, with at least $k$ active vertices and at most $`an/256`$ early edges disjoint from $F$. We call such an edge eligible. We will upper bound this probability.

## 2. A tree of query histories

Fix the scale $a$. A query reveals just whether $`T_x>l`$. With $j_F$ queried vertices of $F$ along a history put

```math
 Y_F=p_*^{-j_F}\mathbf1_{\{\text{all queried members of }F\text{ exceed }l\}} .
```

The weight of a family is $`\sum_{F}Y_F/m`$ over its members. The root starts with all edges, weight one and no queries. Every node starts with a history and a family $`\mathcal G`$ of positive weight $w$. Its depth is $i$ and its integer parameter is $q$. At the root $i=0$ and $q=1+j$. Put

```math
 T=\lfloor L/32\rfloor,\quad B=10^4 q,\quad
 J=\left\lfloor\frac{an}{128\,2^i}\right\rfloor,\qquad
 d=\frac{10^{16} q\,2^i}{an}.
```

Nodes with $`q>T`$ are leaves where we stop immediately. In all other nodes, $`i\le q\le T`$. In particular $`J\ge an/(256\,2^i)`$ and $J$ grows faster than $`(\log n)^3`$, uniformly over these nodes.

During the round at a node keep its family fixed and use the updated $Y_F$ to form

```math
 S=1+\frac{\sum_{F\in\mathcal G}Y_F}{mw},\qquad
 W_x=\frac{\sum_{F\in\mathcal G:\ x\in F}Y_F}{mwS}.
```

Initially $S=2$. Query any unqueried vertex with $`W_x>d`$, by a fixed rule, until none remains. At the end we count all eligible members with at most $J$ queries of their vertices **in this round**. To cover the others we form additional nodes starting at prefixes of this same round.

At a step write $W$ for the chosen pre-query $W_x$, $`X=\mathbf1_{\{T_x>l\}}/p_*-1`$, and $Q$ for the sum of $W^2$ in this round through the step. Crucially, the new value of $Q$ is known before the answer. For $`1\le r\le R_*=\lceil4\log_2 n\rceil`$ divide $`(0,B]`$ into $2^r$ intervals of length $`\epsilon=B2^{-r}`$, open on the left and closed on the right. Each interval gives a block of consecutive steps according to the new values of $Q$. Omit empty blocks.

At the end of each block start one child with depth $i+1$ and parameter $q+r$. Give it the history only through that block and the members $F$ of $`\mathcal G`$ of positive current weight satisfying both conditions below.

* $F$ has at most $J$ queries of its vertices so far in this round.
* At least $`J/(2r^2)`$ of them lie in this block.

Omit children of zero weight. The endpoint of a block is a stopping time because the next $W$ and the decision to stop are predictable. Every path to any fixed node label thus queries fresh ranks adaptively without looking at any other branch. All branches use the same original ranks. An edge may be counted more than once.

If $`Q\le B`$ throughout the round, this covers every eligible $F$ in the node. Indeed, if it reaches its $(J+1)$-st query, follow the dyadic intervals containing that step's $Q$ value, starting from $`(0,B]`$. At level zero there are no steps before the interval. At level $`R_*`$ there are exactly $J$ queries in $F$ before the interval, since $`B2^{-R_*}\lt d^2`$ and consecutive values are separated by more than $d^2$. The increase at each refinement counts the queries in $F$ in the left half when the designated step lies in the right half, and is zero otherwise. Since $`\sum_{r\ge1}1/(2r^2)\lt1`$, one of these left halves gives the requisite child. Eligibility implies $`Y_F>0`$ all along. At any counted terminal history or leaf the total queried in $F$ is at most $`\sum_{i\ge0} an/(128\,2^i)=an/64`$.

## 3. Why the children have small weight

We prove that with probability at least $0.99$ all expanded nodes at all scales have $`Q\le B`$ throughout and each child has weight at most

```math
 w\exp(-400(q+r)).                                                     \tag{3}
```

All estimates in one node condition only on its starting history. In particular we impose no requirements on the rest of its parent's round.

The multiplier of $S$ in a step is $`1+WX`$. For large $n$, $`2/3\le |X|\le 1.5`$, and $X$ has conditional mean zero. Put $`H=\sum(WX-\log(1+WX))`$ in this round. Then $`\sqrt S\exp(H/16)`$ is a nonnegative supermartingale. Its multiplier $`(1+z)^{7/16}e^{z/16}`$ at $z=WX$ is concave on $`-1\lt z\le1.5`$ since the sign of its second derivative is that of $`(8+z)^2-112`$. Also $`z-\log(1+z)\ge z^2/5`$ there, so $`Q\le12H`$. As $`S\ge1`$, the probability that $Q$ exceeds $B$ is at most $`\sqrt2 e^{-B/192}`$.

Fix one block at level $r$. Omit its first step and write $Z$ for the sum of $WX$ on the remaining steps. Their total squared weight is at most $`\epsilon`$ because both the first and last values of $Q$ in the block lie in the same interval. Membership after this omission is predictable. Hoeffding's bound gives

```math
 \Pr\{Z>100\sqrt{\epsilon(q+r)}\}\le e^{-2500(q+r)}.                    \tag{4}
```

Indeed the conditional exponential moment of $`\theta WX`$ is at most $`\exp(\theta^2 W^2)`$, using a range of length at most $`2.5W`$. Multiplying these bounds with the predictable indicators gives the stated tail, also for an empty sum.

For a fixed $`F\in\mathcal G`$ of positive starting weight, tilt the law up to the block endpoint by the ratio of its endpoint $Y_F$ to its starting $Y_F$. This simply forces all fresh queries in $F$ to answer above $l$. All other steps still have the old conditional law. The same lower-tail inequality as in (4) applies to the sum in $Z$ over steps outside $F$, under this tilted law.

For membership in the child, even after the omission there must be at least $`J/(4r^2)`$ steps in $F$ in the sum for $Z$, since $`J\ge4R_*^2`$. Under the tilt their contribution is at least

```math
 \frac{Jd}{6r^2}\ge\frac{10^{16}q}{1536r^2}
 \ge 200\sqrt{\epsilon(q+r)} .
```

For example $`r^2\sqrt{1+r}\,2^{-r/2}\le 10^3`$ for integers $`r\ge1`$, by bounding the first 16 terms directly and taking successive ratios thereafter. Membership together with $`Z\le100\sqrt{\epsilon(q+r)}`$ therefore has tilted probability at most $`e^{-2500(q+r)}`$. Summing with the starting weights gives an expected child weight on the event $`Z\le100\sqrt{\epsilon(q+r)}`$ of at most $`w e^{-2500(q+r)}`$. Markov's inequality and (4) bound the chance that (3) fails by $`2e^{-2100(q+r)}`$.

For one root write $`s=\sum r`$ along a path. There are at most $4^s$ labels with that sum, since the positive parts form a composition of $s$ and the interval choices have product $2^s$. Including all root scales, the number of labels of parameter $q$ is at most $4^q$. Summing $`4^q\sqrt2 e^{-10^4q/192}`$ and $`4^q 2e^{-2100q}`$ over $`q\ge1`$ proves the simultaneous assertion. There is no independence requirement between labels.

We now use only local consequences of that assertion. Every reached node has starting weight at most $`e^{-400s}`$. For a leaf, $`q>T`$ and $`1+j=o(T)`$, so $`s\ge q/2`$ for large $n$. Given its starting history, the expected number of edges in the leaf entirely above $l$ is $`mp_*^n w\le c n w`$. Indeed every remaining member of each edge has a fresh rank. Hence the probability of an eligible edge at any leaf on the simultaneous good event is at most

```math
 cn\sum_{q>T}4^q e^{-200q}=o(1).
```

Here we retained only the starting weight bound before conditioning. The simultaneous event itself is never used as a conditional law.

## 4. Counting a terminal family

Fix one expanded label and a grid point $`l\le y\lt h_a`$. Retain only the condition $`w\le e^{-400s}`$ on its starting history. At the terminal history consider $`F\in\mathcal G`$ with positive $Y_F$ and at most $J$ queries of its vertices in the last round. Given that history the queried ranks are independent uniforms on their indicated sides of $l$, and all unqueried ranks are fresh. Given also the ranks outside $F$, eligibility at this point and scale has probability at most

```math
 P Y_F\le e^9 (k/n)^4 p^n Y_F,                                        \tag{5}
```

and is impossible unless the outside data select this cut and scale. We need at least $`k/2`$ unqueried active vertices and at most $`an/256`$ early edges disjoint from $F$. Both conditions depend only on the history and outside ranks. Indeed at most $`an/64\le k/32`$ vertices of $F$ were queried.

After integrating out the box conditions, redraw the ranks on $F$ from their ordinary laws given the history. With probability at least $1/2$ at least $`k/8`$ of the unqueried active vertices are early, by independence and $`y\ge0.4`$. This gives distinct early edges with distinct singleton contacts in $F$. We can thus bound (5) with the outside conditions by twice its contribution on such successful redraws. When averaged, these are ordinary samples from the same conditional distribution for every $F$.

Let $D_F$ count the early edges containing some queried vertex in $F$ in this sample. For each fixed label, $E,F$ and cut,

```math
 \mathbb E\left[Y_F\mathbf1_{\{E\text{ early, a query in }E\cap F\}}\right]
 \le y^n\rho,\qquad
 \rho=\frac{y-l}{yp_*}=O(L/n).                                        \tag{6}
```

To see this, follow just the specified path, stopping if its label is absent. In addition to the answers used for the decisions, record whether each queried rank is early. If $j_E$ members of $E$ have been queried, set $`X_E=y^{-j_E}\mathbf1_{\{\text{all queried members of }E\text{ early}\}}`$. The conditional probability that $E$ is early at the end is $`y^n X_E`$. Before the first common query $X_EY_F$ is a nonnegative martingale. At that predictable step its conditional mean multiplier is $`\rho`$ and thereafter it is a supermartingale. All stopping times are bounded by the number of vertices. This proves (6), dropping any restrictions to reached labels or eligible edges for the upper bound.

The contribution with $`D_F>an/256`$ is at most $`512 e^9 M^2\rho/(an)`$ per label and grid point, by (5), (6) and $`yp\le1/4`$. There are $O(L)$ grid points and at most $`\sum_{q\le T}4^q=O(n^{1/20})`$ expanded labels across all scales. Since $`a\ge1/(4b)`$, this error sums to $o(1)$.

Let $A$ be the early set of an ordinary sample, $U$ the number of edges in $A$ and $m_x$ the number of them through $x$. On the remaining successful redraws,

```math
 U\ge k/8,\quad U-m_x\ge k/16\ (x\in F),\qquad
 \sum_{x\in F\text{ unqueried}}m_x\ge U/2 .
```

The first two inequalities follow from the singleton contacts. The last uses that at most $`2an/256`$ early edges avoid all the unqueried members of $F$. Define

```math
 \gamma_x(A)=\frac{n m_x(U-m_x)}{(n+U)(n+U-m_x)},\qquad
 \Gamma(A)=\sum_x\gamma_x(A).
```

As $`k\le n`$, these inequalities give

```math
 \sum_{x\in F\text{ unqueried}}\gamma_x(A)
 \ge \frac{nU}{2(n+U)}\frac{k}{16n+k}\ge\frac{k^2}{306n}.
```

In the terminal family each unqueried vertex has total incident weight at most $wSd$. Multiply by the weights $Y_F/m$, use $`(k/n)^4\le a^2(k/n)^2`$ and sum over successful $F$. Thus after the factor two the remaining probability for this label and cut is at most

```math
 612 e^9 m p^n \frac{a^2 d}{n}\,
 \mathbb E\left[\mathbf1_{\{\text{label reached},\ w\le e^{-400s}\}}w S\Gamma(A)\right].
                                                                         \tag{7}
```

## 5. Integration over all cuts and labels

We recall two facts from the [capped second moment proof, Sections 4 and 5](https://github.com/1337isnot1337/solved-conjectures/blob/bc442581c0553d9904910a2cf6bb2c48d3c9c080/results/erdos-901-property-b/CAPPED.md).

First, $`A\subseteq A'`$ implies $`\Gamma(A)\le2\Gamma(A')`$. For any $n$-set $C$ write $`g_x=n(U-m_x)/(n+U-m_x)`$ and $`f_A(C)=\sum_{x\in C}g_x`$. In $`(n+U)\Gamma(A)=\sum_x m_xg_x`$ the sum on $C$ is at most $`Uf_A(C)`$. The sum outside is at most

```math
 \frac{nU}{n+U}\sum_{x\notin C}m_x
 =\frac{nU}{n+U}\sum_{x\in C}(U-m_x)\le Uf_A(C).
```

Now $g_x$ increases with $A$ because $U-m_x$ counts edges avoiding $x$. Average over the edges $C$ in $A'$ and use monotonicity of $`U/(n+U)`$ to obtain the comparison. An empty early family is immediate.

Fix a starting history of the node in (7). The excess $S-1$ is a convex combination, with normalized starting weights, of the individual ratios of terminal to starting $Y_F$. Under any such ratio we can generate the new ranks by replacing the fresh uniform $t$ at each query in $F$ with $`l+p_*t`$, leaving all other ranks alone. Decisions use the resulting answers. This is exactly the tilted law, and it only shrinks the early set. The conditional expectation of $`S\Gamma(A)`$ is therefore at most three times the ordinary conditional expectation of $`\Gamma(A)`$. Using the starting weight bound in (7) and averaging over starting histories, we can bound the expectation there by

```math
 3e^{-400s}\mathbb E\Gamma(A).
```

Here the right side uses the original product measure. Reaching a fixed label and its weight at entry are determined by the history up to entry, so the tower property applies before dropping the entry restrictions.

Second, for an ordinary early set with inclusion probability $y$ let $`\Phi(u)=u^2/(n+u)`$ and $`f(y)=\mathbb E\Phi(U)`$. Differentiating the finite product expectation one vertex at a time gives

```math
 y f'(y)-n f(y)
 =\mathbb E\sum_x\left(\Phi(U)-\Phi(U-m_x)-\frac{m_x}{U}\Phi(U)\right)
 =\mathbb E\Gamma(A).
```

The derivative counts the loss on deleting present vertices, $`\sum_xm_x=nU`$, and summands are zero for $U=0$. As $`0\le f(y)\le m y^n`$ we obtain

```math
 \int_l^h y^{-n}\mathbb E\Gamma(A)\,\frac{dy}{y}
 =[y^{-n}f(y)]_l^h\le m .
```

Average the grid sum of (7) over its uniform shift. This gives $n$ times the integral, bounded using $`y^n p^n\le 4^{-n}`$. The total remaining probability is at most

```math
 \begin{aligned}
 10^8 M^2\sum_{\text{expanded labels}} a^2 d e^{-400s}
 &\le 10^{24} c^2 \sum_{j,s\ge0} 2^{-j}(1+j+s) 8^s e^{-400s}
 \\ &\le 5\cdot 10^{24}c^2 .
 \end{aligned}
```

We used $`3\cdot612e^9\lt10^8`$, the count $4^s$ for one root and $`i\le s`$. Even including the exceptional probability in Section 3 and the vanishing errors, this is less than $0.02$. Section 1 required probability greater than $0.99$, proving (1).

OpenAI Codex developed this argument for Cinna Davis. It is an unrefereed partial result. The [finite checks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/check_rounds.py) test the block cover and the stopped likelihood calculation on small examples. They do not prove the asymptotic theorem.
