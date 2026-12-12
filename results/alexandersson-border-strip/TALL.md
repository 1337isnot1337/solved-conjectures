# Every Schur index up to a 70 percent input row or column

**Theorem.** If $`\max(\lambda_1,\lambda'_1)\le 7n/10`$, then for every $\nu\vdash n$ and all sufficiently large $n$,

```math
C_{\lambda,\nu}\ge f^\lambda f^\nu/250 .
```

Here we use [the same definitions and character estimates](PROOF.md). This extension uses a finite [exact certificate](tall.py) in addition to the written argument. The finite calculation certifies inequalities for an infinite family. It does not set a starting degree for the theorem.

## Limit and restriction

It suffices to consider a hypothetical violating sequence with $`\ell(\nu)>2n/3`$ by the previous theorem. Take subsequences on which both diagrams have limiting row and column proportions. Use $q_j$ for the limiting normalized character of a $j$-cycle for $\nu$ and $P_j$ for that of $\lambda$, with $P_1=1$. Write $\alpha$ for the larger of the limiting proportions of the input's first row and column. In this proof $\alpha\le7/10$. We separate the ranges at $A=51/100$. If $\alpha\le A$, then

```math
|P_j|\le A^j+(1-A)^j,\qquad P_j\ge0\ \text{for odd }j.
```

Indeed, the nonnegative proportions have sum at most one. Moving mass to the larger entry up to the cap $A$ only increases the sum of powers. The signs follow from the Vershik–Kerov formula.

For $\nu$ let $\beta\in[2/3,1]$ be its first column proportion. For $j\ge2$ the sign of $q_j$ is $(-1)^{j-1}$, and

```math
\beta^j-\mathbf1_{2\mid j}(1-\beta)^j
\ \le\ |q_j|\ \le\ \beta^j+(1-\beta)^j .
```

The other row and column proportions have total mass at most $1-\beta$.

Let $s_\eta(P)$ denote substitution of $P_j$ for the power sums. For a partition $\pi$ with all parts at least two and any fixed $m\ge|\pi|$, the limit of $w_n(\pi)$ is

```math
w(\pi)=\sum_{\eta\vdash m}s_\eta(P)
        b_\eta(\pi,1^{m-|\pi|}).
\tag{1}
```

Indeed, condition on the shape at size $m$. The number of completions by singletons is $f^{\lambda/\eta}$. By branching, $f^{\lambda/\eta}/f^\lambda$ is the inner product of the normalized character restricted to $S_m$ with $\chi^\eta$. Its limit is $s_\eta(P)$ by the fixed-support formula and Frobenius expansion. In particular $s_\eta(P)\ge0$ and $`\sum_{\eta\vdash m} f^\eta s_\eta(P)=1`$.

The [commutator estimate](ESTIMATES.md#support-estimate) gives $`w_n(\pi)\le C\exp(-c|\pi|)`$ because $D(\lambda)\ge 3n/10$. Thus even for a single-column index we have absolute domination by support size, and

```math
\frac{C_{\lambda,\nu}}{f^\lambda f^\nu}
\longrightarrow S=\sum_\pi w(\pi)\prod_{j\in\pi} q_j.
```

## A finite lower bound

Set $K=22$. Group by the subpartition $\tau$ of parts at least three. In each group the remaining twos give an alternating series with decreasing magnitudes by the prefix inequality. For $|\tau|\le K$, keep all negative terms through size $K$ and all positive terms through size $K-2$. This stops just after a negative term or keeps no terms, so it gives a lower bound for that group. For $|\tau|>K$ we may omit any group starting positive. A group starting negative costs at most its first magnitude. We estimate these costs below.

For a partition $\pi$ with parts at least two, write $s=|\pi|$ and put $`\epsilon_\pi=(-1)^{s-\ell(\pi)}`$. In the finite part use (1) at $m=K$. Replace positive products by their lower bounds and negative products by minus their upper bounds. Substitute $`\beta=(1+2z)/(1+3z)`$ with $z\ge0$ and clear $(1+3z)^K$. The endpoint $2/3$ follows by continuity. For each $\eta\vdash K$ the resulting polynomial is

```math
\begin{aligned}
A_\eta(z)&=\sum_{\substack{\epsilon_\pi=1\\s\le K-2}}
b_\eta(\pi,1^{K-s})(1+3z)^{K-s}
\prod_{j\in\pi}\left((1+2z)^j-\mathbf1_{2\mid j}z^j\right)
\\ &\quad-\sum_{\substack{\epsilon_\pi=-1\\s\le K}}
b_\eta(\pi,1^{K-s})(1+3z)^{K-s}
\prod_{j\in\pi}\left((1+2z)^j+z^j\right).
\end{aligned}
```

The exact integer check in `finite()` verifies coefficientwise, for every $\eta$,

```math
A_\eta(z)\ \ge_{\rm coeff}\ c_d f^\eta (1+2z)(1+3z)^{K-1},
\qquad d=K-\max(\eta_1,\eta'_1).
```

| Defect $d$ | Shapes | $c_d$ |
| --- | ---: | ---: |
| 0 | 2 | $-180$ |
| 1 | 2 | $-10$ |
| 2 | 4 | $-1$ |
| At least 3 | 994 | $3/5$ |

To reproduce the check, remove a last strip by a beta-number move. If its length is $j$, the remaining strips must have length at least $j$. Track the parity of the number of even lengths and multiply by the displayed factor, using $1+3z$ for each singleton. For the positive sum first remove two singletons in all possible orders. This recursion counts each ordered tableau once. Compare all 23 coefficients after multiplying by five.

## Inputs with $\alpha\le A$

Write $`H_j=\sum_{r=0}^j A^r(1-A)^{j-r}`$. Under the probabilities $f^\eta s_\eta(P)$, the mass of a fixed defect $d\le2$ is at most

```math
2\binom Kd H_{K-d} .
```

For a first row of length $L=K-d$, write the remainder as $\delta$. Choosing the entries below the row gives $`f^\eta\le\binom Kd f^\delta`$. Pieri gives $s_\eta(P)\le h_L(P)s_\delta(P)$. Sum using $`\sum f^\delta s_\delta(P)=1`$. For a first column the same argument uses $e_L$. Both $h_L(P)$ and $e_L(P)$ are bounded by $H_L$, since their exponential generating identities are majorized coefficientwise by

```math
\exp\left(\sum_{j\ge1}(A^j+(1-A)^j)t^j/j\right)
=\frac1{(1-At)(1-(1-A)t)}.
```

Consequently the finite part is at least $(23/40)\beta$ after subtracting these three possible losses from $3/5$.

### Bounding the discarded groups

Any division of $\tau$ into consecutive constant-length blocks $\rho$ gives

```math
w(\tau)\le\prod_{\rho} w(\rho).
```

Indeed use (1) with $m=|\tau|$. Apply the restriction inequality (1) of [the unsigned estimates](ESTIMATES.md#from-an-unsigned-count-to-restriction-of-characters) separately to these blocks, allowing a run of equal lengths to be split. Summing the Littlewood–Richardson multiplicities against $s_\eta(P)$ gives products of specialized Schur functions. On a constant-length block the character in absolute value counts every filling, giving the stated product.

For a singleton block $w(j)$ is the sum of $s_\eta(P)$ over hooks of size $j$. By Pieri, twice this sum is the degree $j$ coefficient in the product of the complete and elementary generating series. For $j\ge1$ this gives

```math
2w(j)=[t^j]\exp\left(2\sum_{i\ {\rm odd}}P_i t^i/i\right)
\le [t^j]\frac{(1+At)(1+(1-A)t)}{(1-At)(1-(1-A)t)},
\qquad w(j)\le u_j=H_{j-1}.
```

Use pairs of equal parts as well. The bounds are $w(3,3)\le141/500$ and $w(4,4)\le3/32$. For clarity, `pair_bound(k)` expands (1) with $m=2k$. The coefficient of $`\prod_{i\in\gamma}P_i`$ is

```math
\frac{\sum_{\eta\vdash 2k} b_\eta(k,k)\chi^\eta(\gamma)}
{\prod_i i^{m_i(\gamma)} m_i(\gamma)!}.
```

A monomial with every even index occurring an even number of times is nonnegative, so its negative coefficient can be dropped in an upper bound. For all remaining terms take absolute values and use $`\prod_{i\in\gamma}(A^i+(1-A)^i)`$ for the monomial bound. The two finite sums use ordinary signed and unsigned strip removal.

For $3\le j\le K$ take $v_3=141/500$, $v_4=3/32$ and $v_j=u_j^2$ otherwise. Assign weight

```math
W(\tau)=\prod_j u_j^{m_j(\tau)\bmod 2}
                    v_j^{\lfloor m_j(\tau)/2\rfloor}
```

to partitions with parts in $[3,K]$. This majorizes $w(\tau)$ by pairing within each run. Put

```math
T=\prod_{j=3}^K\frac{1+u_j}{1-v_j},\qquad
T'=\prod_{j=3}^K\frac{1+(-1)^{j-1}u_j}{1-v_j},\qquad
V=\sum_{j>K}j A^{j-1}=\frac{A^K(K+1-KA)}{(1-A)^2}.
```

The total weight for negative sign is $(T-T')/2$. Subtract the already treated sizes. For groups with any larger part we can overcount by allowing a nonempty ordered list of such parts with total weight at most $V/(1-V)$ since $u_j\le jA^{j-1}$ and arbitrary smaller parts in $[3,K]$. The exact rational check in `tail()` gives

```math
\frac{T-T'}2-
\sum_{\substack{\epsilon_\tau=-1,\ |\tau|\le K\\\text{all parts at least three}}}
 W(\tau)+T\frac{V}{1-V}\lt\frac{14}{25}.
```

Every omitted negative group carries a product of character limits with magnitude at most $\beta$, since the largest row or column proportion of the index is $\beta$ and the group is nonempty. Thus $`S\ge\beta(23/40-14/25)\ge1/100>1/250`$. This rules out the violating sequence in the first range.

## Inputs with $A\le\alpha\le7/10$

Transpose the input if needed. Separate the largest row atom from the specialization, writing $P=\alpha+\Gamma$ in alphabet notation. Thus $P_j=\alpha^j+\Gamma_j$ and $\Gamma_1=1-\alpha$. The [bead estimate](MAJORITY.md#the-bead-estimate) proves

```math
w(\tau)\le\frac1{2\alpha-1}\prod_{j\in\tau}
\big(\alpha^j+(1-\alpha)^j\big).
```

For $a\le\alpha\le b$ repeat the tail calculation with

```math
u_j=b^j+(1-b)^j,\qquad v_j=u_j^2,\qquad
V=\frac{b^{K+1}}{1-b}+\frac{(1-b)^{K+1}}b .
```

Convexity gives the upper bound for each factor. Divide the resulting tail cost by $2a-1$ once for the whole product. As above the factor $\beta$ applies to the tail.

In the finite part, consider a long row $L=K-d$, with remaining shape $\xi$ of size $d\le2$. By [horizontal-strip branching](MAJORITY.md#the-bead-estimate),

```math
s_{(L,\xi)}(P)\le
\alpha^L s_\xi(\Gamma)\sum_{h\ge0}h_h(\Gamma)\alpha^{-h}
\le \alpha^L s_\xi(\Gamma)\frac{\alpha}{2\alpha-1}.
```

Indeed the interlacing shape in the residual alphabet is obtained by adding a horizontal strip to $\xi$. Drop the first-row cutoff and use Pieri. Use $h_h(\Gamma)\le(1-\alpha)^h$ for the second inequality. For a long column use $`e_L(P)\le (1-\alpha)^L+\alpha(1-\alpha)^{L-1}`$ by separating the same atom. Thus in place of the earlier defect mass bound we may take

```math
\binom Kd \left(
 b^L(1-a)^d\frac{a}{2a-1}
 +(1-a)^L+b(1-a)^{L-1}\right).
```

Here $`\sum f^\xi s_\xi(\Gamma)=(1-\alpha)^d`$. For the column part sum over the transposed shapes below a row in the transposed alphabet, whose total mass is one.

The `intermediate()` check takes consecutive endpoints from $`(51,55,60,65,68,70)/100`$. After subtracting the three finite losses and the tail cost from $3/5$ the remainder is greater than $1/16$ on each interval. Thus $S\ge\beta/16>1/250$. This completes the proof.
