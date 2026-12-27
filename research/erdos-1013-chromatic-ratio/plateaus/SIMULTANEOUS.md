# Simultaneous recoloring from several source classes

OpenAI Codex and Cinna Davis, 27 December 2026. Research for <https://github.com/1337isnot1337/solved-conjectures/issues/1368>. The successive-order question <https://www.erdosproblems.com/1013> remains open.

Let $`h(s)`$ denote the least order of a triangle-free graph of chromatic number $`s`$. Let $`G`$ be a finite simple triangle-free graph of chromatic number $`k`$, with any proper coloring $`f:V(G)\to[k]`$. Write

```math
L_x=[k]\setminus f(N_G(x)),\qquad d_x=|L_x|.
```

Thus $`f(x)\in L_x`$. The [earlier bound](https://github.com/1337isnot1337/solved-conjectures/blob/f6fa91143278431325b0f3b46af2daef99400978/research/erdos-1013-chromatic-ratio/plateaus/PROFILE.md) assigns each destination to one source class. It gives $`\sum_{x:f(x)\in A}1/d_x\ge (1/4-o(1))r\log^2 r`$ for every set $`A`$ of $`r`$ colors. Here several classes may move to the same color. This gives a power bound for a second moment and a dichotomy between many short lists and heavy use of a small number of possible destinations.

## Statement

Fix $`A\subseteq[k]`$ of size $`r`$ and put $`X=f^{-1}(A)`$. For every $`x\in X`$ choose any set of alternatives $`D_x\subseteq L_x\setminus\{f(x)\}`$, including possibly the empty set. Define

```math
a_x=|D_x|,\qquad U=\sum_{x\in X}e^{-a_x/64},\qquad
 w_b=\sum_{x\in X:\ b\in D_x}\frac{1}{a_x^2}\quad (b\in[k]).
```

Only nonempty sets contribute to the weights. For every integer $`2\le s\le r/16`$ we have, with an absolute constant $`C`$,

```math
h(s)\ \le\ C\left(\frac{s}{r}U+
                 \frac{s^3}{r^2}\sum_{b=1}^k w_b^2\right). \tag{1}
```

Taking $`s=\lfloor(r/\log r)^{1/3}\rfloor`$ gives, for all sufficiently large $`r`$,

```math
\max\left\{U,\ \sqrt{r\sum_b w_b^2}\right\}
 \ \ge\ c\,r^{4/3}(\log r)^{2/3}. \tag{2}
```

Indeed [Davies and Illingworth, Theorem 1](https://arxiv.org/pdf/2107.12288) gives $`h(s)\ge (1/2-o(1))s^2\log s`$. After multiplication by $`r/s`$ in (1), one of $`U`$ and $`(s^2/r)\sum_b w_b^2`$ must be at least a constant times $`rs\log s`$.

Take all alternatives, so $`a_x=d_x-1`$. Write $`M=\sum_{x\in X}1/d_x`$. Then $`U\le C' M`$ and $`\sum_b w_b\le2M`$. It follows that

* if $`r\sum_b w_b^2\le K(\sum_b w_b)^2`$ for a fixed $`K`$, then $`M\ge c_K r^{4/3}(\log r)^{2/3}`$,
* if $`M=O(r\log^2r)`$, then $`\max_b w_b\ge c' (r/\log r)^{2/3}`$, by $`\sum_b w_b^2\le (\max_b w_b)\sum_b w_b`$.

The constants in the second implication may depend on the constant in the hypothesis. For $`A=[k]`$ one can record the unconditional bound as a root mean square. Put

```math
z_b=\sum_{x:\ f(x)=b}\frac1{d_x}
       +\sum_{x:\ b\in L_x\setminus\{f(x)\}}\frac1{d_x(d_x-1)} .
```

Then $`M\le\sum_b z_b\le2M`$, and $`z_b\ge w_b/2`$. By Cauchy–Schwarz and (2),

```math
\left(\frac1k\sum_b z_b^2\right)^{1/2}
 \ \ge\ c''(k\log^2 k)^{1/3}.
```

The second moment can be large for a very uneven distribution. No unconditional bound of this order for the arithmetic mean follows here.

## Independent sets with prescribed lower bounds on the marginals

Let $`H`$ be a nonempty finite triangle-free graph and let $`q_x>0`$ for each vertex. There is a random independent set with inclusion probabilities at least $`q_x/(\sqrt2\|q\|_2)`$ simultaneously for all $`x`$.

To see this, let $`y\ge0`$ assign weight at most one to each independent set. The closed neighborhood of each vertex has weight at most two, since its open neighborhood is independent. Use independent exponential clocks of rates $`y_x`$ on the positive-weight vertices. Take all vertices whose clocks ring before those of their positive-weight neighbors. This is an independent set, and a positive-weight vertex is chosen with probability

```math
\frac{y_x}{y_x+\sum_{v\in N_H(x)}y_v}\ge y_x/2 .
```

Thus $`\sum_x y_x^2\le2`$ by the expectation of its weight. Cauchy–Schwarz gives $`\langle y,q/(\sqrt2\|q\|_2)\rangle\le1`$. These inequalities imply membership of the indicated vector in the convex hull of the incidence vectors of independent sets. Indeed a separating linear functional could be made nonnegative by deleting negative coordinates, since independent sets are closed under subsets, then normalized by its positive maximum on the hull. That would contradict the inequality just proved.

Now partition $`V(H)`$ into independent classes. Set $`R_x=\sum_{y\text{ outside the class of }x}q_y^2`$. We can achieve simultaneously

```math
\Pr(x\text{ included})\ \ge\
 \tfrac14\min\{1,q_x/\sqrt{R_x}\}, \tag{3}
```

where the minimum equals one if $`R_x=0`$. Use the previous distribution with probability one half. With the other half take any class carrying more than half the total squared weight, or the empty set if no such class exists. In every class except a possible heavy one, $`2R_x\ge\|q\|_2^2`$, proving (3). The heavy class has inclusion probability at least one half.

## Moving the vertices

Choose a uniform $`s`$-subset $`B`$ of $`A`$. For each $`b\in[k]\setminus B`$ independently consider

```math
T_b=\{x\in X:f(x)\in B,\ b\in D_x\}.
```

With probability one half pick a uniform class of $`B`$ and give every vertex of that class in $`T_b`$ permission to move to $`b`$. Otherwise use (3) on $`G[T_b]`$ with classes given by $`f`$ and $`q_x=1/a_x`$, giving permission to the chosen independent set. Skip empty candidate sets. Each vertex with at least one permission moves to one of its authorized destinations.

This is proper. The vertices moving to $`b`$ are independent, and they have no neighbors in the old class $`b`$ by the definition of $`D_x`$. The vertices left using $`B`$ induce a graph of chromatic number exactly $`s`$. Any coloring with fewer colors would combine with the outside classes to save a color on $`G`$. In particular at least $`h(s)`$ vertices remain, for every outcome.

## Estimating the number left

Fix $`x\in X`$ and condition on $`f(x)\in B`$. Suppose $`a=a_x>0`$. For all $`b\in D_x`$, including those in $`B`$, put

```math
R_{xb}=\sum_{\substack{y\in X:\ b\in D_y\\ f(y)\in B\setminus\{f(x)\}}}
             \frac1{a_y^2},\qquad
 R=\frac1a\sum_{b\in D_x}R_{xb}.
```

The conditional mean of $`R_{xb}`$ is at most $`(s-1)w_b/(r-1)\le(s/r)w_b`$. The probability that at least half the alternatives fall in $`B`$ is at most $`2^a(s/r)^{a/2}\le2^{-a}`$ by a union bound, since any prescribed $`j`$ alternatives have conditional inclusion probability at most $`(s/r)^j`$.

In every other outcome for $`B`$, at least $`a/2`$ alternatives are outside $`B`$ and at least $`a/4`$ of those have $`R_{xb}\le4R`$. For each outside alternative the first half of the mixture contributes $`1/(2s)`$ to the permission probability. For the latter $`a/4`$, the second half contributes at least $`(1/8)\min\{1,1/(2a\sqrt R)\}`$. By independence over destinations and $`1-t\le e^{-t}`$, the conditional probability given this $`B`$ of staying put is at most

```math
e^{-a/(4s)} \exp\left(-\tfrac1{64}\min\{a,1/\sqrt R\}\right)
 \ \le\ e^{-a/64}+C_1 e^{-a/(4s)} R.
```

Here $`1/\sqrt0=+\infty`$ and $`\exp(-1/(64\sqrt R))\le C_1 R`$ for every $`R>0`$. Including the exceptional choices of $`B`$ and averaging, we get an upper bound of

```math
2 e^{-a/64}+C_1 e^{-a/(4s)}\,\frac{s}{ra}\sum_{b\in D_x}w_b
```

conditional on $`f(x)\in B`$. For $`a=0`$ the first term alone suffices. Finally,

```math
\sum_{x\in X:\ a_x>0}\frac{e^{-a_x/(4s)}}{a_x}\sum_{b\in D_x}w_b
 \ \le\ 4s\sum_b w_b^2,
```

since $`a e^{-a/(4s)}\le4s`$. Multiplying by the inclusion probability $`s/r`$ and comparing the expected number left with $`h(s)`$ proves (1).

The available sets and the overloaded destinations depend on the coloring. In particular this argument does not give a set of $`o(h(k))`$ vertices working simultaneously for all optimal colorings on a minimum graph. No conclusion on $`h(k+1)/h(k)`$ is claimed.
