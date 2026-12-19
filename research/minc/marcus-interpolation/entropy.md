# Two conditional losses in permutation entropy

Let $C$ be symmetric, entrywise nonnegative with diagonal one, entries at most one and a positive off-diagonal entry in each row. Give each permutation $\sigma$ probability proportional to $\prod_i c_{i,\sigma(i)}$. Suppose that for each distinct $i,j$,

```math
\Pr(\sigma(i)=i,\ \sigma(j)=j)\le (1+c_{ij})^{-2}.
\tag{1}
```

We work with ordinary real probabilities even though the [matrix problem](README.md) is complex. The entrywise modulus of the Gram matrix need not be positive semidefinite.

## Row bound

Write $p_{ij}=\Pr(\sigma(i)=j)$, $m_i=1-p_{ii}$ and $R_i=\sum_{j\ne i} c_{ij}v_j/v_i$ for arbitrary positive weights $v_i$. In one row $i$ abbreviate its movement probability to $m=m_i$ and set

```math
p=\max\left(\frac m2,\max_{j\ne i}p_{ij}\right),\qquad
l=m-p,\qquad d_0=m-2l,\qquad
b_0=\min(1/4,1-m)-d_0.
```

We show that $0\le l\le m/2$, $p\le 1/2$, $b_0\ge0$ and

```math
\log\mathop{\mathrm{per}} C\le\sum_i(m_i\log R_i+B_i),\qquad
B_i=b(m,l)-L_1-L_2 .
\tag{2}
```

For $f(x)=x\log x$ with $f(0)=0$, the terms are

```math
6b(m,l)=-5f(m)-4f(1-m)+2f(p)+2f(l)+f(1-p)+f(1-l).
```

Use $`j\in\{0,1,2,3,4,6,8\}`$ as a numerical index only in the next definitions. Put $s=j/2$, $a_s=1-(61/100)^j$, $h_s(q)=a_s q+(a_s q)^2/2$. The two nonnegative losses are

```math
\begin{aligned}
6L_1 &=\max_s\{(3p-m)h_s(p)-3sl\},
\\ 6L_2 &=\max_s\left\{(3d_0+b_0)h_s\left(\frac{l}{3(1-p)}\right)-s b_0\right\}.
\end{aligned}
\tag{3}
```

## Revealing the rows

Assign independent uniform reveal times in $[0,1]$ to the rows, independently of $\sigma$. At row $i$, condition on the order and the images already revealed. Write $P$ for the true conditional law of the image and $Q$ for the row of marginals $p_{ij}$ restricted to the available columns and renormalized. Call the available marginal mass $Z$. The expected conditional entropy is

```math
-\sum_j p_{ij}\log p_{ij} +\mathbb E\log Z
 -\mathbb E D(P\Vert Q),
```

where $D$ is relative entropy. This follows by expanding its definition. Sum over the rows by the chain rule and add the expected log permutation weight to recover the log permanent. Scaling entries to $c_{ij}v_j/v_i$ leaves every permutation weight unchanged. Log-sum over off-diagonal entries in this row then bounds its contribution by

```math
m\log R_i-f(m)-f(1-m)+\mathbb E\log Z-\mathbb E D(P\Vert Q).
\tag{4}
```

The first part is the random-order entropy bound used in [Zhang, Section 4](https://arxiv.org/pdf/2612.07595v1). To see the bound on $\mathbb E\log Z$, for a vector of probabilities $y$ set

```math
T(y)=\int_0^1 \frac1t\,\mathbb E f\left(\sum_{j:\xi_j\le t} y_j\right)\,dt ,
```

where the $\xi_j$ are independent uniform variables. Expanding the sum multiplying the logarithm and conditioning on $\xi_j\le t$ shows that this integral is $\mathbb E\log Z$ for the marginal row. Indeed, given the permutation and the time of row $i$, its own column is available and each other column is independently available with probability one minus this time.

The function $T$ is convex and symmetric, and appending zeros has no effect. The off-diagonal probabilities sum to $m$ with maximum at most $p$. Hence the vector $(p,l,0,\ldots)$ majorizes them, padding with zeros as needed. Equivalently the original vector is a mixture of permutations of this vector. Thus $\mathbb E\log Z\le T(1-m,p,l)$. For three coordinates the singleton terms in the integral have coefficient $1/3$ and the pair terms have coefficient $1/6$. Substitution in (4) gives $m\log R_i+b(m,l)$ before the relative entropy loss.

## A distinguished column

If $p=m/2$, all parameter restrictions hold and both losses (3) vanish. Indeed $h_s(q)\le s$ on $0\le q\le1$ because $e^{-1/2}\le61/100$ and

```math
h_s(q)\le-\log(1-(1-e^{-s})q)\le s .
```

Otherwise take a column $j\ne i$ attaining $p$. By inversion symmetry $p_{ji}=p$. Abbreviate $c=c_{ij}$, and let $\delta$ be the probability that both indices are fixed. Let $d$ be the probability they form a transposition. Then $d=c^2\delta$. By (1),

```math
d\le 1/4,\qquad d\le\delta\le1-m,\qquad
\delta\le(1-\sqrt d)^2.
```

Let $\beta$ be the probability that $j$ is fixed and $i$ moves. Either of the events $\sigma(i)=j$ and $\sigma(j)=i$ forces $i$ to move and excludes this last event. Their union has probability $2p-d$. Thus

```math
m\ge 2p-d+\beta,\qquad
p\le1/2,\quad d\ge d_0,\quad 0\le\beta\le b_0,\quad p-d\le l.
\tag{5}
```

For any event $E$ about the value of the current image, tilting $Q$ by $`\exp(-s\,1_E)`$ and using nonnegative relative entropy gives

```math
D(P\Vert Q)\ge -s P(E)-\log(1-(1-e^{-s})Q(E)).
\tag{6}
```

On any specified class of reveal histories, the expectation of the last term is at least $h_s(q)$ if the conditional average of $Q(E)$ on this class is at least $q$. This uses convexity, the first two terms of the logarithm series, and $1-e^{-s}\ge a_s$.

### First loss

Consider histories where row $j$ was revealed before $i$, its image is outside $`\{i,j\}`$ and column $j$ is still available. The probability of these histories is

```math
A_1=\frac{p-d}{2}+\frac{m_j-2p+d}{6}
=\frac{m_j+p-2d}{6}.
```

In the first term $i$ uses column $j$ and only the order of two rows matters. In the second, the order must be $j,i,\sigma^{-1}(j)$ among those three distinct rows. Since $m_j=1-\delta-\beta$, (5) gives

```math
6A_1\ge1-\delta-m+3p-3d
 \ge 3p-m+2\sqrt d-4d\ge 3p-m.
```

For $E$ the event of choosing column $j$, $Q(E)\ge p$ because the available mass is at most one. The unconditional mass of $E$ within this class is $(p-d)/2\le l/2$. Applying (6), multiplying by $A_1$ and maximizing over $s$ gives at least $L_1$.

### Second loss

Consider histories where $j$ appeared before $i$, was fixed, and column $i$ is available. This disjoint class has probability $A_2=\delta/2+\beta/6$, with the same two possible order counts. Let $E$ be the event that $i$ moves, whose mass within the class is $\beta/6$ before conditioning.

For any column $k$ outside $`\{i,j\}`$, its conditional probability of availability on this class is at least $1/3$. To check this, first fix the permutation. When both $i,j$ are fixed the order constraint is $j$ before $i$, and the chance that $\sigma^{-1}(k)$ comes later than $i$ is $1/3$. When only $j$ is fixed among them the order is $j,i,\sigma^{-1}(i)$. If $\sigma^{-1}(k)=i$ the column is available, and otherwise a fourth row comes after the second of three ordered rows with probability $1/2$.

Column $j$ is used, so the denominator in $Q$ is at most $1-p$. The conditional average of $Q(E)$ is consequently at least $q=l/(3(1-p))$. From (6) the loss multiplied by six is at least

```math
(3\delta+\beta)h_s(q)-s\beta
\ge (3d_0+b_0)h_s(q)-s b_0 ,
```

since $\delta\ge d_0$, $\beta\le b_0$ and $h_s(q)\le s$. Maximizing gives $L_2$. Empty history classes contribute zero and the same bounds follow from the mass formulas. Adding the two losses in (4) proves (2).
