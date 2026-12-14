# An obstruction to approximating the normalized denominators

[Problem 263(i)](https://www.erdosproblems.com/263) · [Rational tails](spacing.md) · [Sources](sources.md)

Put $E_n=2^{2^n}$, let $b_n$ be positive integers and write $w_n=b_n/E_n\to1$. The following criterion works even if the approximating algebraic numbers initially belong to different fields.

**Theorem.** Suppose that for some $\epsilon>0$ there are algebraic numbers $z_n$ of uniformly bounded degree satisfying

```math
 h(z_n)=o(n),\qquad |w_n-z_n|\le e^{-\epsilon n}
```

at every sufficiently large index. Then $\sum_n 1/b_n$ is irrational. Here $h$ denotes absolute logarithmic Weil height.

We prove a version allowing weaker precision. Under the assumption of rationality let $r_n$ be the [rational tail ratios](spacing.md). Take any scale $0<\rho_n\le n$ tending to infinity with $\rho_{n+1}/\rho_n$ bounded above and bounded away from zero, such that $h(r_n)=o(\rho_n)$. Then the two approximating conditions with $n$ replaced by $\rho_n$ on the right are impossible. The choice $\rho_n=n$ is automatic since $r_n=C_{n+1}/C_n$ and $\log C_n=o(n)$.

## The approximating orbit becomes exact

The tail relations give

```math
 x_n=b_n-r_n,\qquad x_{n+1}=x_n b_n/r_n,\qquad
 w_{n+1}=w_n^2/r_n+O(E_n^{-1}),\qquad r_n\longrightarrow1.
```

In fact $b_{n+1}=b_n^2/r_n-b_n+r_{n+1}$. Hence $z_{n+1}-z_n^2/r_n$ has modulus at most $\exp(-c\rho_n)$ for some fixed $c>0$ and all sufficiently large $n$. It has bounded degree and height $o(\rho_n)$, so it vanishes. The same reasoning applied to $z_n-\overline{z_n}$ shows that $z_n$ is real, hence positive eventually.

For clarity, the height facts used here are $h(uv)\le h(u)+h(v)$, $h(u+v)\le h(u)+h(v)+\log 2$, $h(u^m)=|m|h(u)$ for $u\ne0$ and integral $m$, and invariance under conjugacy. They follow by summing the local inequalities for the logarithms of $\max(1,|u|_v)$ with local degree weights and applying the product formula. For a nonzero algebraic number $u$ of degree $d$, the contribution of the chosen embedding to $h(1/u)$ gives $|u|\ge\exp(-d h(u))$.

Thus for some $N$ we have

```math
 z_{n+1}=z_n^2/r_n\qquad(n\ge N). \tag{1}
```

All these numbers now belong to $K=\mathbb Q(z_N)$. For every embedding $\sigma$ of $K$ into the complex numbers, (1) gives

```math
 \frac{\sigma z_{n+j}}{z_{n+j}}
 =\left(\frac{\sigma z_n}{z_n}\right)^{2^j}.
```

The height on the left is at most $2h(z_{n+j})=o(n+j)$. Fixing $n$ and letting $j$ grow shows that $h(\sigma z_n/z_n)=0$. There are only finitely many such values. Indeed, all have bounded degree in the normal closure of $K$, and a height-zero number is an algebraic integer with all conjugates of modulus at most one. The coefficients of its monic minimal polynomial are then bounded in terms of its degree.

Two indices with the same tuple of values for all $\sigma$ give a quotient $z_n/z_m$ fixed under every embedding, hence rational. Consequently there is a **finite** set of positive algebraic numbers $\beta$ such that

```math
 z_n=d_n\beta,\qquad d_n\in\mathbb Q_{>0},\qquad h(d_n)=o(n).
```

Take one representative per tuple. The $d_n$ are bounded above and away from zero since $z_n\to1$.

## Recovering the half term

Set $L_n=z_n E_n$. Then $L_{n+1}=L_n^2/r_n$, whereas $x_{n+1}=x_n^2(1+r_n/x_n)/r_n$. For $y_n=\log(x_n/L_n)\to0$, iterate $y_{n+1}=2y_n+\log(1+r_n/x_n)$ backwards to obtain

```math
 y_n=-\sum_{j\ge0}2^{-j-1}\log(1+r_{n+j}/x_{n+j})
     =-\frac{r_n}{2x_n}+O(E_n^{-2}).
```

The terms with $j\ge1$ contribute $O(E_n^{-2})$ since $x_i\sim E_i$ and $E_{n+1}=E_n^2$. Exponentiating yields the sharper approximation

```math
 b_n=L_n+r_n/2+O(E_n^{-1}). \tag{2}
```

This step uses approximations on a whole tail, including all successors of the index being estimated.

## The dyadic denominator

If an irrational representative $\beta$ occurs infinitely often, take those indices and reduce the fractions

```math
 \frac{p_n}{q_n}=\frac{b_n-r_n/2}{d_n E_n},\qquad q_n>0.
```

By (2), $|\beta-p_n/q_n|\ll E_n^{-2}$. Since $\beta$ is irrational these approximations give infinitely many distinct rational numbers. Before cancellation the denominator divides $2E_n$ times the denominator of $r_n$ times the numerator of $d_n$, both taken in lowest terms. Therefore

```math
 q_n\le E_n\exp(o(n)),\qquad
 q_n |q_n|_2\le\exp(o(n)),
```

where $|2|_2=1/2$ and the second product is the odd part. It follows that

```math
 q_n^{5/2}|p_n|_2|q_n|_2
 \left|\beta-\frac{p_n}{q_n}\right|
 \ll E_n^{-1/2}\exp(o(n))\longrightarrow0.
```

This contradicts [Ridout's theorem, in the form of Queffélec, Theorem 2.4](https://www.kurims.kyoto-u.ac.jp/~kenkyubu/bessatsu/open/B46/pdf/B46_010.pdf#page=2), with just the prime 2 and exponent increment $1/2$.

It remains that $z_n$ is rational for all large $n$. In (2) the denominator of $b_n-L_n-r_n/2$ is at most $\exp(o(n))$, so the error is identically zero eventually. But the exact update for $b_n$ gives

```math
 b_{n+1}=\frac{(b_n-r_n/2)^2}{r_n}+r_{n+1}-r_n/4
        =L_{n+1}+r_{n+1}-r_n/4.
```

Comparison with $b_{n+1}=L_{n+1}+r_{n+1}/2$ forces $2r_{n+1}=r_n$, impossible since both ratios tend to one. This proves the theorem.

## Application to the smooth square-root question

[Edwin Jongsma, *Open Core and Complementary Scope*](https://github.com/dionyziuz/erdos263-palomar/blob/46ac8be49a7cc7075a37444ebf0c9c1d41db3e64/paper/main.tex#L559) specifically leaves open the floor with irrational $c>0$ in the example below.

**Corollary.** Let $c$ be any real number and $\alpha>0$ any real number with $2^{-\alpha}$ algebraic. If for some $\epsilon>0$

```math
 \frac{b_n}{E_n}=1+\frac{c}{(n+1)^\alpha}+O(e^{-\epsilon n}),
```

then the reciprocal sum is irrational. In particular this includes the floor and ceiling of $E_n(1+c/\sqrt{n+1})$ for every real $c>0$. In these cases the normalization introduces error at most $1/E_n$. The coefficient $c$ need not be algebraic.

**Proof.** Suppose the sum rational. Set $\gamma=2^{-\alpha}$ and $A(t)=1+\gamma(t-1)$. Then $w_{2n+1}=A(w_n)+O(e^{-\epsilon n})$. Moving $n$ forward by one moves $2n+1$ forward by two. Using the rational tail update once on the first index and twice on the second gives

```math
 P_n(w_n)=O(e^{-\epsilon n}),\qquad
 P_n(t)=A(t^2/r_n)-\frac{A(t)^4}{r_{2n+1}^2r_{2n+2}}.
```

Indeed, the two expressions approximate the same number $w_{2n+3}$. The quartic has leading coefficient tending to $-\gamma^4\ne0$, coefficients in the fixed field $\mathbb Q(\gamma)$, and coefficient heights $o(n)$. Factor over the complex numbers. Some root $z_n$ has distance $O(e^{-\epsilon n/4})$ from $w_n$. Its degree is at most $4[\mathbb Q(\gamma):\mathbb Q]$ and $h(z_n)=o(n)$. For the height bound divide by the leading coefficient. At each nonarchimedean place a root of a monic polynomial has absolute value at most the maximum of one and the absolute values of the coefficients. At each archimedean place twice this maximum suffices. Summing the logarithms bounds the height by $\log 2$ plus the sum of the monic coefficient heights. The theorem gives a contradiction.
