# A consequence for Tutte polynomials, including connected spanning subgraphs

Use the [notation and sequence hypothesis of the limit theorem](limit.md). For $d\ge2$ the number $\kappa=k(E)$ of components is $o(n)$. Each component contains a cycle. Components of order at most $L$ therefore number $o(n)$ for fixed $L$, and the others number at most $n/L$.

Write $T_G$ for the Tutte polynomial. The elementary expansion

```math
 T_G(x,1+w)=\sum_{A\subseteq E}
     (x-1)^{k(A)-\kappa} w^{|A|+k(A)-n}
```

gives, for $x\gt1$, $w\gt0$ and $q=(x-1)w$,

```math
 T_G(x,1+w)=(x-1)^{-\kappa} w^{-n} Z_G(q,w).
```

Thus if $0\lt q\lt2$ the limit of the $`n`$th root is $F(r)/w$. For $q\ge2$ existence is already [Bencs, Borbényi and Csikvári, Theorem 1.1](https://real.mtak.hu/191052/1/s00220-022-04552-1.pdf#page=3). We address $x=1$ separately.

## The edge $x=1$

Let $w\gt0$ and $p=w/(1+w)$. Let $P_G$ be the probability that independent retention with probability $p$ preserves the components of $G$. For connected $G$ this is all-terminal reliability. The expansion at $x=1$ gives

```math
 T_G(1,1+w)=w^{\kappa-n}(1+w)^m P_G .
 \tag{1}
```

For $d\ge3$, set $c=-1$ in $A,B,J$ from the limit theorem. Use the smallest root $r$ of $r=(B(r)/A(r))^{d-1}$ in $[0,1]$. Then

```math
 \lim_{n\to\infty}T_G(1,1+w)^{1/n}
 =\frac{A(r)^d-B(r)^d}{w J(r)^{d/2}}.
 \tag{2}
```

In fact $r\lt1$. The fixed-point map is strictly convex, positive at zero, fixes one and has derivative $d-1\gt1$ there. Thus there is exactly one smaller root. Both $A(r)-B(r)=w(1-r)$ and $J(r)$ are positive.

To prove (2), use the [interpolation theorem](pressure.md) with $c=-1$ and $0\lt z\lt1$. Write $L(z)$ for the limit of $n^{-1}\log W_G(z)$. As before, $r(z)$ increases to $r$ by iteration from zero and comparison with every fixed point at $z=1$. Since $r\lt1$, $`L_*=\lim_{z\uparrow1} L(z)`$ is finite and obtained by substitution. We show that $n^{-1}\log P_G$ tends to $`L_*`$.

On the event of preserving the components, the product of factors $1-z^{|X|}$ is at least $(1-z)^\kappa$. Consequently $W_G(z)\ge (1-z)^\kappa P_G$. Taking the upper limit in $n$ for fixed $z$, then letting $z$ increase to one, gives the upper bound $`L_*`$ on the limiting logarithmic rate of $P_G$.

For the reverse bound take $0\lt\epsilon\lt1/2$ and $K=\lceil2/\epsilon\rceil$. When $k(A)\gt\epsilon n$, at least $\epsilon n/2$ components have order at most $K$. Their factors are at most $K(1-z)$. Choose $z$ close enough to one that $(K(1-z))^{\epsilon/2}\lt p/2$. The contribution to $W_G(z)$ from these configurations is then at most $(p/2)^n$. Also $P_G\ge p^{n-\kappa}\ge p^n$ by retaining any fixed spanning forest of $G$.

Every $A$ with $k(A)\le\epsilon n$ can be extended to preserve all the components by adding at most $\epsilon n$ edges. Use a deterministic choice. Given the resulting set, the added edges specify the input, and adding $j$ edges changes its probability by the factor $(p/(1-p))^j$. All factors in $W_G(z)$ are at most one. Hence

```math
 W_G(z)\le
 P_G\left(2^{-n}+\sum_{j\le\epsilon n}
       \binom{m}{j}\left(\frac{1-p}{p}\right)^j\right).
```

The limiting upper bound for the logarithm of the parenthesis divided by $n$ tends to zero with $\epsilon$, by $\binom mj\le(em/j)^j$. Let $n$ tend to infinity, then $z$ tend to one and finally $\epsilon$ tend to zero. This proves the reverse bound. Substitution in (1) yields (2).

For $d=2$ each component is a cycle. A cycle of length $s$ has $T(1,1+w)=s+w$, by omitting at most one edge. Concavity of the logarithm gives $n^{-1}\log T_G(1,1+w)\le(\kappa/n)\log(n/\kappa+w)\to0$, hence the limit of the $`n`$th root is one.

Together with [Bencs and Csikvári, Theorem 1.3](https://arxiv.org/pdf/2105.06798#page=2) for $x\ge1$ and $0\le y\le1$, these results establish existence throughout $x\ge1$, $y\ge0$. The [signed extension](signed.md) supplies the remaining range $x\lt1$ with the stated bridge condition at zero.
