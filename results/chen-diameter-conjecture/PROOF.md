# Diameter from two local intersection numbers

[Chen’s Conjecture 3.4](https://arxiv.org/pdf/2610.36620v2#page=14) has an affirmative answer with the convention that a neighbor count cannot exceed the maximum degree. At scales at least three and with at least three choices toward the other endpoint, we get a logarithmic bound without a further degree hypothesis.

## Statement

Take a connected simple graph $`G`$ of maximum degree $`k`$ and girth $`2s-1`$ or $`2s`$, where $`s\ge2`$. Write $`S_i(x)`$ for the vertices at distance $`i`$ from $`x`$ and $`N(x)=S_1(x)`$. Suppose that for every ordered pair $`x,y`$ we have

```math
\begin{aligned}
 |N(x)\cap S_{s-1}(y)|&=c &&\text{if }d(x,y)=s,
 \\ |N(x)\cap S_{s-1}(y)|&=a &&\text{if }d(x,y)=s-1 .
\end{aligned}
```

We impose no intersection conditions at larger distances. In particular we do not assume distance regularity, transitivity or finiteness.

**Theorem.** Let $`2\le c\le k`$ and $`0\le a\le c`$. Put $`t=s-1`$ and $`C_s=2^{25}t^3`$. Then

```math
 \mathop{\mathrm{diam}} G\le C_s\,\frac{k}{c}.
```

For $`s\ge3`$ and $`c\ge3`$ we have the stronger bound

```math
 \mathop{\mathrm{diam}} G\le C_s\,\frac{\log k}{\log c}.
```

In this last bound one can replace $`C_s`$ by $`134t`$ for $`k\ge2^{24}t^2`$. At every scale we also obtain the elementary bound $`2tk`$, useful for $`c=2`$. The constants are chosen for simplicity.

**Empty layer.** The earlier [Armchair Mathematics, entry 213](https://github.com/incrediblecrab/armchair-mathematics/blob/b5804d120e6abf0aaed63abdfcc23c15189210b3/results/arxiv-sweeps/paper-check.md#L58) and its [scope note](https://github.com/incrediblecrab/armchair-mathematics/blob/b5804d120e6abf0aaed63abdfcc23c15189210b3/results/arxiv-sweeps/triage.md#L57) identify the issue at $`s=3`$. If the diameter is at least $`s`$, the hypothesis $`c\le k`$ follows from the count. If it is smaller, the bounds hold at once for $`2\le c\le k`$. There is a caveat if the [definition on page 6](https://arxiv.org/pdf/2610.36620v2#page=6) is read as permitting arbitrarily large labels on an empty layer. Under that reading the unrestricted formula with $`k/c`$ is false. The cycle of length $`2s-1`$ has $`k=2`$, $`a=1`$ and diameter $`s-1`$. It would satisfy the premise for every $`c\ge2`$. The theorem handles every graph in which the count $`c`$ occurs and every choice $`2\le c\le k`$ on an empty layer.

## Where the new bound enters

[Terwilliger](https://doi.org/10.1016/0095-8956%2883%2990015-1) established finiteness when $`a\le c`$. [Chen, Theorem 1.3](https://arxiv.org/pdf/2610.36620v2#page=3) proves a bound of $`2k/c+1`$ at $`s=2`$. [Theorem 1.12](https://arxiv.org/pdf/2610.36620v2#page=6) of the same paper gives logarithmic bounds when $`c\gt2`$ and either $`a=0`$ or the degree is sufficiently large relative to $`a`$. Our argument for $`s\ge3`$ works throughout $`1\le a\le c`$, even when both parameters grow with $`k`$.

The proof combines two ideas from Chen’s Sections [3.1](https://arxiv.org/pdf/2610.36620v2#page=13) and [5.1](https://arxiv.org/pdf/2610.36620v2#page=35), transport of a Lipschitz function and contraction of variance. We average on **balls**. When we subtract two ball sums at adjacent vertices, the terms cancel except on two sets of paths pointing away from the edge. A weighted matching between their endpoints already gives a bound linear in $`k`$. Squaring the transport coefficients gives a stronger estimate for the variance over the neighbors of one vertex. An error term involves the variance after a bounded number of ordinary random-walk steps. We retain those extra steps in the iteration.

## 1. Comparing the two sides of an edge

Assume henceforth that the diameter is at least $`s`$. We use the regularity reduction [Terwilliger, Lemma 3.2, as stated in Chen, Lemma 5.1](https://arxiv.org/pdf/2610.36620v2#page=34). The graph is $`k`$-regular except possibly for a bipartite graph with a constant degree on each part. Unequal degrees require $`a=0`$ and $`s`$ odd. In that case both degrees are at least $`c`$ by looking at the two ends of a shortest path of length $`s`$.

Let $`B_t(x)`$ be the closed ball of radius $`t`$. For $`x\sim y`$ put

```math
 U_{x|y}=\{u\in S_t(x):\text{the shortest path from }x\text{ to }u
                         \text{ does not start with }y\}.
```

All nonbacktracking paths of length at most $`t`$ are shortest and unique between their endpoints, by the girth bound $`2t+1`$. In the regular case put $`r=k-1`$. The size $`n`$ of $`U_{x|y}`$ is $`r^t`$. In the unequal-degree case $`t`$ is even, so $`n=((\deg(x)-1)(\deg(y)-1))^{t/2}`$. Thus the two sides have equal size.

For any real function $`f`$, the difference of its sums on the two balls equals the difference on $`U_{x|y}`$ and $`U_{y|x}`$. Indeed a vertex in one ball only belongs to the corresponding set $`U`$. A vertex from both balls that occurs in either set $`U`$ has distance $`t`$ to both endpoints and occurs in both sets. In particular the ball sizes are equal, say $`b`$, and

```math
 b\ge n+n/(k-1).
```

To see the inequality, include also the paths of length $`t`$ from $`x`$ starting with $`y`$. Their number is $`n/(\deg(x)-1)`$. Write $`S`$ for averaging on the ball of radius $`t`$.

**Transport.** For each $`u\in U_{x|y}`$ use all edges to $`v\in U_{y|x}`$. When $`d(u,y)=s`$ there are $`c-1`$ such edges. Exactly one of the $`c`$ steps from $`u`$ toward $`y`$ goes to the parent of $`u`$ on its path from $`x`$. This step is excluded since the path from $`y`$ to the parent goes through $`x`$. Every other step toward $`y`$ ends at distance at least $`t`$ from $`x`$.

When $`d(u,y)=t`$, the same reasoning gives $`a-1`$ edges. This time the parent is one of the $`a`$ steps staying at distance $`t`$ from $`y`$. Also $`u`$ belongs to both sets. Add weight $`c-a`$ from $`u`$ to itself. The other edges have weight one. Swapping $`x,y`$ proves that the column sums, like the row sums, are $`c-1`$.

The diagonal terms have zero difference. Thus

```math
 b(c-1)(Sf(y)-Sf(x))
 =\sum_{u\in U_{x|y}}\ \sum_{\substack{v\sim u\\ v\in U_{y|x}}}
        (f(v)-f(u)).                                              \qquad (1)
```

The weights are nonnegative, so the edge Lipschitz seminorm contracts by a factor at most $`n/b\le1-1/k`$. For a $`1`$-Lipschitz $`f`$ we have $`\|Sf-f\|_\infty\le t`$. More generally

```math
 \|S^{j+1}f-S^j f\|_\infty\le t(1-1/k)^j .
```

Telescope at two vertices and let $`j`$ tend to infinity. The difference of the smoothed values tends to zero, so $`|f(x)-f(y)|\le2tk`$ for arbitrary $`x,y`$. Taking $`f`$ to be distance from one endpoint gives the elementary estimate.

## 2. Squared transport coefficients

For this section and the next two, let $`s\ge3`$, $`c\ge3`$ and suppose the graph is regular. Fix a root $`x`$. Abbreviate

```math
 Z=S_t(x),\qquad W=S_{t+1}(x),\qquad m=|Z|=k r^{t-1}\le b .
```

To measure variation among the neighbors of $`x`$, take real numbers $`h_y`$ indexed by $`y\sim x`$ with sum zero and mean square one. Write $`p(u)`$ for the first neighbor on the path to $`u\in Z`$, and put

```math
 T_u=h_{p(u)},\qquad
 g_v=\sum_{\substack{y\sim x\\d(y,v)=t}} h_y\quad (v\in Z\cup W).
```

We write $`g_Z,g_W`$ for restrictions. Each first branch has the same size, so $`T`$ sums to zero and $`\|T\|^2=m`$ in the counting norm.

**Two counts.** The identities we use are the first-branch counts of [Chen, equation (64)](https://arxiv.org/pdf/2610.36620v2#page=37). We give the counting details here. For $`u\in Z`$ let $`L(u)=N(u)\cap(Z\cup W)`$, all its neighbors except its parent. Then

```math
 \langle T,g_Z\rangle=-\frac{a}{r}m,\qquad
 \sum_{v\in L(u)}g_v=(k-c)T_u+(a-c)g_u .                        \qquad (2)
```

For the first identity, partition $`Z`$ into sets of $`r`$ children of a single parent in $`S_{t-1}(x)`$. These children have the same first branch $`p`$ since $`t\ge2`$. For $`y\sim x`$ other than $`p`$, the distance to the parent is $`t`$ via $`x`$. Exactly $`a`$ children are at distance $`t`$ from $`y`$, since the step back from the parent decreases that distance. For $`y=p`$ no child is at distance $`t`$. On each such set the average of $`g`$ is therefore $`-a h_p/r`$.

For the second identity count the neighbors $`v`$ in $`L(u)`$ at distance $`t`$ from $`y`$. For $`y=p(u)`$ there are $`r`$, because the path of length $`t`$ from $`y`$ via $`u`$ to each such $`v`$ is shortest. For the other $`y`$, the parent of $`u`$ is at distance $`t`$ from $`y`$. Excluding this parent gives $`a-1`$ choices when $`d(u,y)=t`$ and $`c-1`$ when $`d(u,y)=t+1`$. Multiply by $`h_y`$ and sum to get (2).

For each $`v\in Z\cup W`$, the sum of $`T_u`$ over adjacent $`u\in Z`$ equals $`g_v`$. Indeed, a path from $`x`$ through $`y`$ to such a $`u`$ followed by the step to $`v`$ gives a shortest path of length $`t`$ from $`y`$ to $`v`$. Conversely, a shortest path of length $`t`$ from $`y`$ to $`v`$ cannot pass through $`x`$ since $`d(x,v)\ge t`$. Prepend the edge $`xy`$. The first $`t`$ steps are nonbacktracking, hence shortest, so the penultimate vertex belongs to $`Z`$ and has first branch $`y`$. Uniqueness of the length-$`t`$ path from $`y`$ shows this correspondence is bijective.

Now multiply the second formula in (2) by $`T_u`$ and sum over $`u`$. We obtain

```math
 \|g_Z\|^2+\|g_W\|^2
 =\left(k-c+\frac{a(c-a)}r\right)m\le r m .                     \qquad (3)
```

For the inequality, $`a(c-a)\le c^2/4\le(c-1)^2`$ and $`r\ge c-1`$.

**The transport sum.** Multiply (1) by $`h_y`$ and sum over $`y\sim x`$. For fixed $`u\in Z`$ and $`v\in L(u)`$, the admissible $`y`$ are the summation set for $`g_v`$ with $`p(u)`$ removed. Indeed $`d(p(u),v)=t`$ and $`d(x,v)\ge t`$. Thus

```math
 \frac1k\sum_{y\sim x}h_y Sf(y)
 =\frac{1}{kb(c-1)}
   \sum_{u\in Z}\sum_{v\in L(u)} w_{uv}(f(v)-f(u)),
 \qquad w_{uv}=g_v-T_u .                                         \qquad (4)
```

Each $`v`$ in $`Z`$ occurs $`a`$ times and each $`v`$ in $`W`$ occurs $`c`$ times. The cross term on expanding the square of $`w`$ uses the bijection just proved. Hence

```math
 \begin{aligned}
 \sum_{u\in Z}\sum_{v\in L(u)} w_{uv}^2
 &=(a-2)\|g_Z\|^2+(c-2)\|g_W\|^2+r m
 \\ &\le (c-1)r m .
 \end{aligned}                                                     \qquad (5)
```

This is where $`a\le c`$ keeps the estimate uniform. We also need the row sums. By (2),

```math
 \sigma_u=\sum_{v\in L(u)}w_{uv}=-(c-1)T_u-(c-a)g_u,\qquad
 \sum_u\sigma_u=0,\qquad
 \|\sigma\|\le(c-1)(1+\sqrt r)\sqrt m .                           \qquad (6)
```

The sum of $`g_Z`$ is zero by the averages on children. The norm bound follows from (3) when $`a\ge1`$. When $`a=0`$ the vector $`g_Z`$ vanishes.

## 3. A variance estimate allowing extra walk steps

Let $`P`$ be the simple random-walk operator. For bounded real $`f`$ write

```math
 V(f)=P(f^2)-(Pf)^2,\qquad
 D(f)=\sup_z\sqrt{V(f)(z)},\qquad
 H(f)=\max_{0\le i\le t} D(P^i f).
```

Both $`D`$ and $`H`$ are seminorms. For $`k\ge t+1`$ we claim

```math
 D(Sf)\le\left(\frac1{\sqrt{c-1}}+7\sqrt{\frac{t}{k}}\right)H(f).
                                                                    \qquad (7)
```

First, for the uniform law on $`Z`$, the standard deviation of $`(P-I)f`$ is at most $`2\sqrt{3t}\,H(f)`$. Indeed a walk of length $`t`$ from $`x`$ has probability $`(r/k)^{t-1}\ge1/3`$ of never backtracking. Here $`(1+1/t)^t\le e\lt3`$. Conditional on this event the walk ends uniformly in $`Z`$. For $`j=0,1`$ the unconditional variance of $`P^j f`$ at the endpoint is

```math
 \left(P^t((P^j f)^2)-(P^{t+j}f)^2\right)(x)
 =\sum_{i=0}^{t-1}\left(P^{t-1-i}V(P^{i+j}f)\right)(x)
 \le t H(f)^2.
```

Total variance bounds each conditional variance by $`3t H(f)^2`$. The triangle inequality for standard deviation gives the claim.

In (4) split $`f(v)-f(u)`$ into $`f(v)-Pf(u)`$ and $`(P-I)f(u)`$. For the first part Cauchy–Schwarz and (5) give an upper bound in absolute value of

```math
 \frac{\sqrt{(c-1)r m}\sqrt{km}\,D(f)}{kb(c-1)}
 \le\frac{D(f)}{\sqrt{c-1}},
```

since we may include all neighbors in the sum of squared centered values. For the second part subtract the uniform mean of $`(P-I)f`$ on $`Z`$, using (6). Its contribution is bounded in absolute value by

```math
 \frac{(1+\sqrt r)m}{kb}\,2\sqrt{3t}\,H(f)
 \le 7\sqrt{t/k}\,H(f).
```

The supremum of the left side of (4) over $`h`$ is the standard deviation on the neighbors of $`x`$. This proves (7).

## 4. Iteration and the original metric

The ball operator $`S`$ commutes with $`P`$. Indeed the matrix summing over vertices at distance $`i\le t`$ counts nonbacktracking paths of length $`i`$ and is a polynomial in adjacency $`A`$. The first three such matrices are $`I,A,A^2-kI`$. Thereafter extend a path by a step and subtract $`r`$ times the matrix for paths two steps shorter, to exclude immediate reversals. Divide the sum of these matrices by the common ball size.

Suppose $`k\ge2^{24}t^2`$. The coefficient in (7) is at most $`(c-1)^{-1/4}`$, since

```math
 7\sqrt{t/k}\le \frac7{64} k^{-1/4}
 \le (1-2^{-1/4})(c-1)^{-1/4}.
```

Consequently for any integer $`j\ge0`$,

```math
 D(S^j f)\le(c-1)^{-j/4}\max_{0\le i\le tj}D(P^i f).
```

Indeed each application of (7) adds at most $`t`$ powers of $`P`$, which commute past the remaining powers of $`S`$.

For a bounded $`1`$-Lipschitz $`f`$, we have $`\|P^i f-f\|_\infty\le i`$ and $`D(P^i f)\le i+1`$, by centering at the starting value of $`f`$. Take

```math
 j=\left\lceil\frac{16\log k}{\log(c-1)}\right\rceil,\qquad
 w=S^j f,\qquad h=(I+P)w/2 .
```

For $`x\sim y`$, the differences $`w(x)-Pw(y)`$ and $`w(y)-Pw(x)`$ are each at most $`\sqrt k D(w)`$ in absolute value. Subtracting them and dividing by two gives

```math
 \mathop{\mathrm{Lip}}(h)
 \le\sqrt k\,D(w)
 \le\sqrt k\,k^{-4}(tj+1)\le1/2 .
```

For the last inequality one may use $`j\le17k`$, $`t\le k`$ and $`18k^{-3/2}\le1/2`$. The averaging that produced $`h`$ moves at most $`tj+1`$ steps, so $`\|h-f\|_\infty\le tj+1`$.

For arbitrary vertices $`x,y`$ take $`f`$ to be distance from $`x`$ truncated at $`d(x,y)`$. Then

```math
 d(x,y)\le 2(tj+1)+d(x,y)/2 .
```

Since $`\log c\le2\log(c-1)`$ and $`\log k/\log c\ge1`$, the bound $`4tj+4`$ for the distance is at most $`134t\log k/\log c`$.

## 5. Remaining cases

For $`s\ge3`$, $`c\ge3`$ and $`k\lt2^{24}t^2`$, the elementary estimate $`2tk`$ is already at most $`C_s`$. For unequal degrees $`a=0`$, so we can use [Chen, Theorem 1.12(3)](https://arxiv.org/pdf/2610.36620v2#page=6). This gives

```math
 \mathop{\mathrm{diam}}G
 \le 2t\,\frac{\log(2k)}{\log(c-1)}+10s
 \le 23t\,\frac{\log k}{\log c}
```

for $`s\ge3`$ and $`c\ge3`$, since $`s\le3t/2`$. This finishes the logarithmic estimate. It implies the proposed bound because for $`k\ge c\ge3`$,

```math
 \frac{\log k}{\log c}
 =1+\frac{\log(k/c)}{\log c}
 \le\frac{k}{c}.
```

For $`c=2`$ use $`2tk=4tk/c`$. For $`s=2`$ the graph of diameter at least two is amply regular and [Chen, Theorem 1.3](https://arxiv.org/pdf/2610.36620v2#page=3) gives $`2k/c+1\le3k/c`$. This proves the theorem.

[Summary](README.md) · [Author checks and sources](REVIEW.md) · [Exact finite tests](check.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1775)
