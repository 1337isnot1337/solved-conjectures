# Comparing squares on a bipartite graph

**Lemma.** Let $G$ be a finite bipartite graph with parts $U,V$, positive activities $x_i$ and hard-core independent set $I$. As in the [first part](PROOF.md), use

```math
A_i=\{I\cap N[i]=\varnothing\},\quad a_i=\Pr(A_i),\quad
p_i=x_i a_i=\Pr(i\in I),\quad q_i=(1+\sum_{j\in N[i]}x_j)^{-1}.
```

Suppose $a_i>a_j$ on every edge $ij$ with $i\in U$, $j\in V$. Then

```math
\sum_{i\in U}x_i(a_i^2-q_i^2) \ge
\sum_{j\in V}x_j(q_j^2-a_j^2).
```

In particular the activity-weighted sum of the squared vacancies is at least that of the squared benchmarks.

Isolated vertices contribute zero and may be discarded. We will use two bounds on the selections in $U$. The first counts how often the neighbors of each $i\in U$ are selected. The second bounds the cost of the neighborhoods covered by the selected vertices of $U$. A neighborhood covered just once can be treated by insertion. For neighborhoods covered more than once we use convexity to combine the two bounds.

## 1. An estimate at each vertex of the first part

Use $N(i)$ for an open neighborhood. For $i\in U$ put

```math
z_i=1/a_i,\quad R_i=a_i/q_i-1,\quad h_i=1+\log z_i-p_i/2,
\quad L_i=|I\cap N(i)|,\quad m_i=\mathbb E (L_i-1)_+ ,
```

where the subscript $+$ denotes positive part and logarithms are natural. For $ij$ an edge to $V$ put

```math
\beta_{ij}=x_j(a_i-a_j),\qquad
\rho_{ij}=\left(1-\frac{1+x_j}{z_i}-p_i\right)_+ .
```

We will need

```math
\sum_{j\in N(i)}\beta_{ij}=R_i-m_i,\qquad
\sum_{j\in N(i)} p_j\rho_{ij}\le2m_i. \tag{1}
```

For the identity use $`\mathbb E L_i=\sum_{j\in N(i)}p_j`$ and $`\Pr(L_i>0)=1-(1+x_i)a_i`$. In particular $R_i>0$.

For the inequality, selection of $j$ and selection of at least one other neighbor of $i$ are positively correlated. Here is a direct justification. Order independent sets by increasing membership on $V$ and decreasing membership on $U$. Compare the two laws with $j$ fixed present and fixed absent. Start with only $j$ present in the first chain and the empty set in the second. At each step resample a uniformly random vertex other than $j$ in both chains, using the same vertex and the same uniform random number. If its neighbors are absent, take it with probability $x/(1+x)$ at its own activity $x$, and otherwise leave it out. The first chain remains above the second in the specified order. Each finite chain has the corresponding conditional law as stationary distribution by resampling, is irreducible by deleting all unfixed vertices and then rebuilding, and has a self-loop. Passing to stationarity proves the correlation claim.

The probability that another neighbor is selected is at least

```math
\Pr(L_i>0)-p_j=1-a_i-p_i-x_j a_j\ge\rho_{ij}
```

when the expression inside the positive part is nonnegative. Otherwise the lower bound zero suffices. Hence $`\sum_{j\in N(i)}p_j\rho_{ij}\le\mathbb E[L_i\mathbf1_{L_i\ge2}]\le2m_i`$.

## 2. Entropy of the covered neighborhoods

For $j\in V$ put $`W_j=I\cap N(j)`$ and $`\ell_j=\log(1+x_j)`$. For any nonnegative constants $b_i$ on $U$ we claim

```math
\sum_{j\in V}\ell_j\,
\mathbb E\left[\mathbf1_{W_j\ne\varnothing}\min_{i\in W_j} b_i\right]
\le\sum_{i\in U} b_i p_i h_i . \tag{2}
```

The expression in brackets is defined to be zero for an empty set. After summing over choices in $V$, the law of $S=I\cap U$ is proportional to

```math
\prod_{i\in S}x_i\,
\exp\left(-\sum_{j:W_j\ne\varnothing}\ell_j\right).
```

First let $b$ be the indicator of a subset $D$ of $U$. Condition on $S\setminus D$. After dropping constant factors, the weight of a choice in $D$ is the product of its activities times the exponential penalty only for $`\varnothing\ne W_j\subseteq D`$. The empty choice has weight one. Hence the logarithm of the conditional normalizing sum is nonnegative. Writing it as the conditional entropy plus the conditional expected log weight, then averaging, gives

```math
\sum_{j\in V}\ell_j\Pr(\varnothing\ne W_j\subseteq D)
\le H(S\cap D\mid S\setminus D)+\sum_{i\in D}p_i\log x_i .
```

By the entropy chain rule and reduction under conditioning, the entropy here is at most the sum of the Bernoulli entropies with parameters $p_i$ on $D$. Each term together with $p_i\log x_i$ is at most $p_i h_i$, since

```math
-p_i\log p_i+p_i\log x_i=p_i\log z_i,\qquad
-(1-p_i)\log(1-p_i)\le p_i-p_i^2/2.
```

The latter follows by the power series for the logarithm. This proves (2) for indicators. Integrate over sets $`D=\{i:b_i\ge t\}`$ for $t>0$ to get (2) in general.

## 3. From a squared deficit to events with two or more selections

Fix $j\in V$ and abbreviate $y=x_j$, $a=a_j$, $W=W_j$, $`X=\sum_{i\in N(j)}x_i`$ and $`c=\Pr(W\ne\varnothing)=1-(1+y)a`$. Here $c>0$. For $i\in N(j)$ define

```math
u_i=\frac{\Pr(W=\{i\})}{p_i}
=\frac{\Pr(A_i\cap A_j)}{a_i}
\le \frac{a}{a_i}=d_i\lt1,\qquad \omega_i=\frac1{1-u_i}.
```

The equality follows by removing the unique selected neighbor. Thus each $i$ occurs in events with at least two selections with probability $p_i/\omega_i$. Use angle brackets for expectation restricted to $|W|\ge2$, **without** normalizing. On this event set

```math
B=1+\sum_{i\in W}(\omega_i-1),\qquad
Z'=\sum_{i\in W}\omega_i/a_i,\qquad E=B-a Z'.
```

These are local variables, with $Z'$ unrelated to the partition function. We have

```math
\langle B\rangle=\Pr(|W|\ge2)+\sum_{i\in N(j)}p_i u_i=c,
\qquad \langle Z'\rangle=X .
```

In particular weighting by $B/c$ in the restricted expectation gives a probability distribution under which $c Z'/B$ has mean $X$. The function $`s\mapsto(1+y+s)^{-2}`$ is convex on the nonnegative axis. Put

```math
Q=\frac1{1+y+c Z'/B}=\frac{B}{Z'+(1+y)E}.
```

By Jensen's inequality, using $`Q-a=c E/(Z'+(1+y)E)`$,

```math
y(q_j^2-a^2)
\le\left\langle\frac{yB}{c}(Q^2-a^2)\right\rangle
=\langle y E Q(Q+a)\rangle . \tag{3}
```

For **each** $i\in W$,

```math
E=1-\sum_{k\in W}\omega_k(d_k-u_k)
\le \omega_i(1-d_i),\qquad E/Z'\le a_i-a .
```

If $E>0$, the function $`s\mapsto(a+s)/(1+(1+y)s)`$ is increasing for $s\ge0$ since $c>0$. Applying it to $E/Z'$ gives $`Q\le a_i/(1+t_i)`$, with $`t_i=(1+y)(a_i-a)`$. Consequently, also trivially when $E\le0$,

```math
y E Q(Q+a)
\le a_i\omega_i\beta_{ij}
\left(\frac{1}{(1+t_i)^2}+\frac{d_i}{1+t_i}\right). \tag{4}
```

## 4. Summing the two estimates

Use the [scalar lemma](SCALAR.md) with $`z=z_i, p=p_i, R=R_i`$. For each $i\in U$ it gives three nonnegative constants $C_i,D_i,F_i$, the **same for every neighbor**. For each incident edge use $`y=x_j, d=a_j/a_i`$. The hypotheses hold since $`p_i+a_i\le1`$ and $`(1+x_j)a_j\le1`$. The conclusions are

```math
\begin{aligned}
C_i R_i+D_i h_i &\le 1-(1+R_i)^{-2},\qquad 2 F_i\le C_i,\\ {}
\beta_{ij}\left(\frac{1}{(1+t_i)^2}+\frac{d_i}{1+t_i}\right)
&\le C_i\beta_{ij}+D_i\ell_j+F_i p_j\rho_{ij}.
\end{aligned}
```

Put $`b_i=a_i D_i`$ and $`f_{ij}=a_i(C_i\beta_{ij}+F_i p_j\rho_{ij})`$. By (4) the integrand on the right of (3) is at most $`\omega_i(f_{ij}+b_i\ell_j)`$ for every $i\in W$. Choose a minimizing $b_i$ on $W$ and enlarge the other nonnegative terms to sums. This gives

```math
y E Q(Q+a)\le
\sum_{i\in W}\omega_i f_{ij}
+\ell_j\sum_{i\in W}(\omega_i-1)b_i
+\ell_j\min_{i\in W} b_i .
```

Take restricted expectations. The first term contributes $`\sum_{i\in N(j)}p_i f_{ij}`$. The second contributes $`\ell_j\sum_{i\in N(j)}p_i u_i b_i`$, exactly the singleton contribution missing from the third. Thus (3) yields

```math
x_j(q_j^2-a_j^2)
\le\sum_{i\in N(j)}p_i f_{ij}+
\ell_j\,\mathbb E\left[\mathbf1_{W_j\ne\varnothing}\min_{i\in W_j}b_i\right].
```

Sum over $j\in V$ and use (2), then (1). The total right side is at most

```math
\begin{aligned}
\sum_{i\in U}p_i a_i
 \left(C_i(R_i-m_i)+2F_i m_i+D_i h_i\right)
&\le \sum_{i\in U}p_i a_i \left(1-(1+R_i)^{-2}\right)\\ {}
&=\sum_{i\in U}x_i(a_i^2-q_i^2).
\end{aligned}
```

This proves the comparison.
