# A reserve and the first assigned positions

[Embedding theorem and parameters](ROBUST.md) · [Next step](LISTS.md)

Use the notation of the embedding theorem. All random choices in this note are completed before sampling the lists of positions for individual colors.

## 1. Colors with very small pair losses

There are disjoint color sets $`W,X_0`$ of sizes $`w\ge bt/3`$ and $`|X_0|\ge(1+8\xi)t`$, respectively, with the following properties. All but at most $`2\xi t`$ of the original colors belong to $`X_0`$. Unless specified otherwise, colors in estimates below range over $`X_0\cup W`$.

```math
\begin{gathered}
p(x,y)\le T\quad(x\in W),\qquad
p_W(x,y)\le 6(p(x,y)+T),
\\ \sum_y p_W(x,y)\le B,\qquad
|\{\{y,z\}\subseteq W: z\in M(x,y)\}|\le B w^2/t.
\end{gathered}\qquad (1)
```

Indeed choose a uniform subset $`W_0`$ of $`w_0=\lfloor bt\rfloor`$ colors. All pairs simultaneously satisfy $`p_{W_0}(x,y)\le p(x,y)+T`$ with high probability, by the sampling-without-replacement Hoeffding bound and $`T^2 w_0=t^{1-o(1)}`$. The number of other colors $`y`$ with $`p(x,y)>T`$ is at most $`2C/T`$ for any $`x`$. Delete all colors outside the sample having such a neighbor in the sample. This costs $`O(b t/T)=o(t)`$ colors. The expected number of sample vertices with such a neighbor in the sample is $`O(w_0 b/T)=o(w_0)`$. Delete these too.

For each $`x`$, the expected values of $`\sum_y p_{W_0}(x,y)`$ and the number of missing triples through $`x`$ with both other colors in $`W_0`$ are at most $`4C`$ and $`4Cw_0^2/t`$. These bounds hold also conditional on $`x\in W_0`$ or $`x\notin W_0`$, by sampling the other colors. Discard vertices exceeding $`B/10`$ or $`B w_0^2/(10t)`$ in these tests. By Markov's inequality the expected discarded counts inside and outside the sample are at most $`80C w_0/B`$ and $`80 C^2t/B`$. Thus with positive probability all requirements hold with at most $`w_0/2`$ losses inside and $`\xi t`$ outside in total. Take the surviving sample as $`W`$ and remaining outside colors as $`X_0`$. The bounds (1) follow since $`w\ge w_0/2`$. Every pair has at least $`8\xi t`$ allowed completions in $`X_0`$.

## 2. Assigning a sparse set

Independently at each position mark it with probability $`\sigma`$, and if marked give it a uniform color in $`X_0`$, independently. Delete marks participating in any of the following, simultaneously using the original marks.

* Two marks have equal colors, or colors $`y,z`$ with $`p(y,z)>\sqrt\sigma`$.
* A marked triple of $`F`$ with distinct colors maps to a missing triple.

Let $`S`$ consist of the surviving marked positions and $`f`$ be their assigned colors. Thus $`f`$ is an embedding on $`S`$. The number of initial marks is at most $`2\sigma t`$ with high probability. From $`X_0`$ discard $`f(S)`$ and all colors $`x`$ with $`p(x,f(s))>\sqrt\sigma`$ for some $`s\in S`$. Since each marked color removes at most $`1+2C/\sqrt\sigma`$ colors, the remaining set $`X`$ has size at least $`(1+7\xi)t`$. The reserve $`W`$ is unchanged.

We will use the following further properties, which hold with high probability. Call a color illegal at $`u\in U=V(F)\setminus S`$ if assigning it there would violate an edge whose other two positions are in $`S`$.

* At each $`u\in U`$ at most $`q^{-10}t`$ primary colors and at most $`q^{-10}w`$ reserve colors are illegal.
* For every $`x\in X\cup W`$,
  $`\sum_{s\in S}p(x,f(s))\le q^{-10}`$ and $`\sum_{s\in S}p_W(x,f(s))\le q^{-10}`$.

To check the first assertion, use the matching of pairs through $`u`$. Sum $`p(y,z)`$ or $`p_W(y,z)`$ over its pairs whose positions are initially marked with colors $`y,z`$ satisfying $`p(y,z)\le\sqrt\sigma`$. These independent nonnegative terms are bounded by $`12\sqrt\sigma`$ by (1). Their total expectation is $`O(B\sigma^2)`$ by the row sums in (1) and the original row sums for $`p`$. The sum dominates the illegal count divided by $`t`$ or $`w`$ respectively. For the second assertion sum over all initial marks with $`p(x,y)\le\sqrt\sigma`$. The same individual bound holds and the expectation is $`O(B\sigma)`$. In both applications the probability of exceeding $`q^{-10}`$ is superpolynomially small. Indeed for terms bounded by $`a`$, independence and convexity give the exponential-moment bound $`\exp((\exp(1)-1)\mu/a)`$ at parameter $`1/a`$ when their total mean is $`\mu`$. Here $`q^{-10}/\sqrt\sigma`$ grows faster than $`\log t`$. This allows all stated tests simultaneously.

## 3. Common choices for difficult pairs

Call a color pair $`x,y\in X_0`$ difficult if $`p(x,y)>\theta`$. Write

```math
d_{xy}=\sigma\frac{|\{z\in X_0:\{x,y,z\}\in J\}|}{|X_0|}
\ge 8\xi\sigma/C .
```

For each difficult pair construct a symmetric relation $`R_{xy}`$ between distinct remaining positions. For $`u,v`$ in a common pattern triple, require that the completing position $`w`$ belongs to $`S`$ and $`\{x,y,f(w)\}\in J`$. For an uncovered position pair use an independent Bernoulli variable of mean $`d_{xy}`$, one per uncovered unordered pair and difficult unordered color pair. These extra restrictions make the same estimates available for incomplete systems.

Set $`K=\lceil2C/\theta\rceil`$. We can arrange that for **all** $`j\le(K+4)q`$, distinct anchors $`v_1,\ldots,v_j\in U`$ and difficult pairs $`x_i,y_i`$ (repetitions allowed), the number of $`u\in U`$ related to every $`v_i`$ in $`R_{x_i y_i}`$ is

```math
(1\pm q^{-5})|U| \prod_{i=1}^j d_{x_i y_i}.
\qquad (2)
```

Here and below $`1\pm a`$ denotes any factor between $`1-a`$ and $`1+a`$.

**Expectation.** For fixed data count positions by the stated tests even when the anchors themselves eventually fall outside $`U`$, ignoring the membership condition for the anchors only. Exclude candidates equal to an anchor. Except for $`O((j+1)^2)`$ candidates $`u`$, all requested actual witnesses are distinct from one another and from the anchors. Indeed a violation would put two anchors in a triple with $`u`$, and each anchor pair has at most one completion. Before deletion of marks and ignoring whether $`u`$ itself was marked, the tests for each nonexceptional candidate thus have probability exactly $`P=\prod_i d_{x_i y_i}`$.

Conditional on passing, each requested actual witness is marked with an independent uniform color from a set of size at least $`8\xi t`$. The candidate itself is unmarked with probability $`1-\sigma`$. The conditional probability of losing any requested witness to a repetition or excessive pair loss is

```math
O\left(\frac{j^2}{t\sqrt\sigma}+j\sqrt\sigma\right)
```

by the bound on the number of colors with $`p>\sqrt\sigma`$ in each row. A triple with exactly one witness requires two additional marks and fails with probability $`O(\sigma^2/t)`$, since every color is in at most $`Ct`$ missing triples. There are at most $`jt`$ such triples. There are at most $`\binom j2`$ triples with at least two witnesses. Their failure probabilities are $`O(1/t)`$ each, using independence and the same bound, even when all three colors are sampled from prescribed sets of size at least $`8\xi t`$. The total relative loss is $`o(q^{-6})`$. Since $`P\ge(8\xi\sigma/C)^{(K+4)q}=t^{-o(1)}`$, the exceptional candidates are negligible. The expectation is $`(1+o(q^{-6}))tP`$ uniformly.

**Concentration.** Here are details to account for the simultaneous deletion rule. With probability $`1-o(t^{-a})`$ for every fixed $`a`$, each initial color multiplicity is at most $`(\log t)^2`$ and each marked position participates in at most $`(\log t)^2`$ failed fully marked triples. The first assertion follows from binomial tails. For the second, condition on that position and its color. The other pairs in its link are disjoint, and their total expected failures are $`O(1)`$, so the ordinary independent Bernoulli tail bound applies. This typical event is common to all the tests (2).

Between any two typical inputs differing at $`m`$ independent coordinates, the number of positions changing their surviving status or surviving color is $`O(m(\log t)^{53})`$. Indeed a mark changes its fate only through a changed input at its own position or a violation touching a changed position in one of the two inputs. Each changed position in either typical input meets at most $`(1+2C/\sqrt{\sigma})(\log t)^2`$ pair violations and at most $`(\log t)^2`$ triple violations. For a fixed anchor, each witness position can affect at most one candidate by linearity. A changed artificial Bernoulli variable affects at most two candidates. Hence the count in (2) has Lipschitz constant at most $`D=(\log t)^{56}`$ in Hamming distance on typical inputs for large $`t`$.

For the fixed test only $`O((j+1)t)`$ independent coordinates are needed. Extend its count $`g`$ from typical inputs by taking the minimum over typical $`z`$ of $`g(z)+D\,\mathrm{dist}(z,\cdot)`$ and clipping to $`[0,t]`$. This is $`D`$-Lipschitz and equals the count on typical inputs. Its mean differs by a superpolynomially small amount. The bounded differences inequality gives probability at most $`2\exp(-t^{1/2})`$ of a deviation larger than $`t^{9/10}`$ for large $`t`$. This beats the number $`\exp(O(q\log t))`$ of tests. On the common typical event, (2) follows since $`|U|=t(1-O(\sigma))`$ and $`t^{9/10}=o(q^{-6}tP)`$.

Fix one outcome satisfying all the requirements. In using (2) we may subtract $`O_K(q)`$ additional positions at negligible relative cost, since every intersection there has size $`t^{1-o(1)}`$.
