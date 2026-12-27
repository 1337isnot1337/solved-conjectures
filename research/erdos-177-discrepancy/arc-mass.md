# Fourier mass in every arc for a finite sign word

OpenAI Codex and Cinna Davis, 27 December 2026. OpenAI Codex derived the following partial result for [Cinna Davis's project](https://itsdavis.com/).

We consider the square-root bound in [Erdős 177](https://www.erdosproblems.com/177), tracked in [issue 1346](https://github.com/1337isnot1337/solved-conjectures/issues/1346). The sign restriction gives a lower bound for a product of Fourier masses. It holds on a single finite word and needs no infinite extension. Existence at the endpoint remains open here.

## A finite estimate

Let $x_0,\ldots,x_{N-1}\in\{-1,1\}$. Suppose every nonempty arithmetic progression of positive difference $d$ in this word has sum at most $C\sqrt d$ in absolute value, with $C\ge1$. Write $e(t)=\exp(2\pi i t)$ and define a probability measure on $\mathbb R/\mathbb Z$ by

```math
 d\nu(t)=\frac1N\left|\sum_{j=0}^{N-1}x_j e(jt)\right|^2dt .
```

**Theorem.** Let $k\ge2$ be an integer. Put $L=\log_2(2Ck)$ and

```math
 s=\lceil512kL\rceil,\qquad n=16ks,\qquad h=\left\lceil(1024C^2 n)^2\right\rceil .
```

If $N\ge2h$, then for **any** partition into $k$ consecutive arcs $I_1,\ldots,I_k$ of length $1/k$,

```math
 \prod_{j=1}^k\nu(I_j)\ \ge\ (2Ck)^{-900k}. \tag{1}
```

In particular all but at most an $\epsilon$ fraction of the arcs have mass at least $(2Ck)^{-900/\epsilon}$, for $0<\epsilon<1$. Every single arc of length $1/k$ has mass at least $(2Ck)^{-900k}$. The sufficient length is $O(C^4 k^4\log^2(2Ck))$. These constants leave ample room.

## Short recurrences fail locally

For any subword of length $u$, index its entries from zero and call its exponential sum $S(t)$. Then

```math
 |S(t)|\le 12C u^{3/4}. \tag{2}
```

Indeed put $R=\lceil\sqrt u\rceil$. By Dirichlet approximation write $t=a/q+\gamma$ with $1\le q\le R$ and $|\gamma|\le1/(qR)$. On each residue class modulo $q$, the rational phase is constant and every partial sum of the signs has modulus at most $C\sqrt q$. Summation by parts costs this bound times one plus the total variation of the remaining phase. The sum of those variations is at most $2\pi u/R$, since each step costs at most $2\pi q|\gamma|$. Hence the total is at most $C\sqrt q(q+2\pi u/R)$, which gives (2).

Take any block of $2h-1$ consecutive signs starting at $a$. Form the $h$ by $h$ Hankel matrix $H=(x_{a+i+j})_{0\le i,j<h}$. Its operator norm is at most the supremum in (2) for this block. This follows by integrating the block polynomial against two polynomials with the vector entries as coefficients, and using Cauchy–Schwarz and Parseval. Thus $\|H\|_{\rm op}\le24C h^{3/4}$. Since its squared Frobenius norm is $h^2$,

```math
 \operatorname{rank} H\ \ge\ \frac{\sqrt h}{576C^2}>n. \tag{3}
```

Let $P(z)=\sum_{\ell=0}^m p_\ell z^\ell$ be any nonzero integer polynomial of degree $m<n$. On this block the equations

```math
 \sum_{\ell=0}^m p_\ell x_{a+v-\ell}=0,\qquad m\le v\le2h-2,
```

cannot all hold. They would express each column before the last $m$ in terms of the next $m$ columns using $p_m\ne0$, contradicting (3). At any failure the modulus is at least one by integrality. Disjoint blocks of length $2h-1$ yield disjoint coefficient positions in the product of $P$ and the word polynomial. Consequently, by Parseval,

```math
 \int |P(e(t))|^2\,d\nu(t)\ \ge\
 \frac{\lfloor N/(2h-1)\rfloor}{N}\ \ge\ \frac1{4h}. \tag{4}
```

## A volume bound

Let $G$ be the Gram matrix of $1,z,\ldots,z^{n-1}$ for $\nu$, where $z=e(t)$. It is positive definite and real because the word has real coefficients and the density is positive except at finitely many points. By (4) the open ellipsoid $v^T G v<1/(4h)$ in $\mathbb R^n$ contains no nonzero integer vector. Its volume is at most $2^n$. Indeed, otherwise two points of its half-sized copy would coincide modulo $\mathbb Z^n$, by integrating the count of translates over the unit cube. Their difference would contradict (4).

The real unit ball contains the cube of side $2/\sqrt n$ centered at the origin. The volume formula for the ellipsoid now gives

```math
 \det G\ \ge\ (4hn)^{-n}. \tag{5}
```

## Many polynomials inside each arc

Use unweighted circle measure for norms in this paragraph. Put $b=8k$ and $D_b(t)=b^{-1}\sum_{\ell=0}^{b-1}e(\ell t)$. At the center $t_j$ of $I_j$ take the space

```math
 V_j=\left\{D_b(t-t_j)^s Q\big(e(b(t-t_j))\big):\ \deg Q<s\right\}.
```

It has complex dimension $s$ and all degrees are below $2bs=n$. If $P$ is the polynomial so obtained from $Q$, then

```math
 \|P\|_2\ \ge\ (2/\pi)^s b^{-1/2}\|Q\|_2.
```

On the concentric arc of length $1/b$ the sine formula gives $|D_b(t-t_j)|\ge2/\pi$, and the argument of $Q$ makes one turn. Outside $I_j$ the same formula gives $|D_b(t-t_j)|\le1/(2b\|t-t_j\|)\le1/8$, with $\|\cdot\|$ denoting distance to an integer. Since $\|Q\|_\infty\le\sqrt{s}\|Q\|_2$,

```math
 \sup_{t\notin I_j}|P(e(t))|\le\sqrt{bs}(\pi/16)^s\|P\|_2
 \le\beta\|P\|_2,\qquad \beta=\sqrt n\,4^{-s}. \tag{6}
```

Choose a Haar-orthonormal basis within each $V_j$. The combined list has Haar Gram matrix at least $\tfrac12$ times the identity. To see this, write a linear combination as $\sum_j P_j$ with $P_j\in V_j$ and $\sum_j\|P_j\|_2^2=1$. Truncating each $P_j$ to its own arc gives disjoint supports and a sum of norm at least $\sqrt{1-\beta^2}$. The removed sum has norm at most $\sqrt{k}\beta$, by (6). The difference of the bounds exceeds $1/\sqrt2$ since $\sqrt{k}\beta\le1/8$. For this last estimate use $L\ge2$, $s\ge512kL$ and $\log_2 n\le14+3L\le10L$.

Complete the list by an orthonormal basis of its Haar-orthogonal complement in degrees below $n$. Write $A$ for the matrix of the resulting coefficient columns. Thus $|\det A|^2\ge2^{-ks}$. Each column polynomial has sup norm at most $\sqrt n$. For one from $V_j$, (6) bounds its squared norm for $\nu$ by $n(\nu(I_j)+16^{-s})$. Hadamard's inequality applied to $A^*GA$ and (5) give

```math
 2^{-ks}(4hn)^{-n}\ \le\ n^n\prod_{j=1}^k(\nu(I_j)+16^{-s})^s .
```

Taking the $s$-th root gives a product lower bound $2^{-k}(4hn^2)^{-16k}$. Here $h\le2^{21}C^4n^2$, so $\log_2(4hn^2)\le23+4L+40L\le56L$. The product is therefore at least $2^{-897kL}$. Replacing each factor by $\nu(I_j)$ loses at most $k2^{k-1}16^{-s}$ by telescoping, since all masses are at most one. This is at most $2^{-898kL}$. This proves (1).

## Stationary consequence and limits

For any stationary law on infinite signings satisfying the same bound, (1) holds for its coordinate spectral measure. Indeed the expected word measures converge weakly to this measure since their Fourier coefficients at each fixed lag tend to the stationary correlations. Jensen's inequality for the sum of the logarithms preserves (1) on taking expectations. The limiting measure has no atoms. At a rational frequency this follows by taking sums along the denominator. More generally (2) bounds the squared norm of a length-$u$ sum modulated at any frequency by $144 C^2 u^{3/2}$, whereas an atom at that frequency contributes its mass times $u^2$. Thus every arc is a continuity set, as needed to pass to the limit.

[Theorem 7 of Borichev, Sodin and Weiss](https://arxiv.org/pdf/1701.03407#page=12) already implies qualitative full support for an aperiodic integer-valued stationary process. Here the product bound quantifies the obstruction and applies before taking a limit. In particular a measure supported on a fixed set of bounded continued-fraction digits, such as the support considered in the [vector proposal](https://github.com/1337isnot1337/solved-conjectures/tree/2e8c41a7e1565e0fb4b33a188638fb5485cfe781/research/erdos-177-discrepancy/endpoint), cannot itself be the coordinate spectral measure of such a signing. The bound permits singular measures of full support. It gives neither a construction nor a contradiction for the desired signs.
