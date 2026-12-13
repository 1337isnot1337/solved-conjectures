# How close can one denominator get?

[Problem 263(i)](https://www.erdosproblems.com/263) · [Integer coordinates and the two-index bound](spacing.md) · [Sources](sources.md)

**Theorem.** Let $E_n=2^{2^n}$ and let $b_n$ be positive integers with $b_n/E_n\to1$. If the reciprocal sum is rational, then

```math
 \lim_{n\to\infty}\frac{\log_2\log |b_n-E_n|}{n}=1.
```

In particular, even **infinitely many isolated indices** with

```math
 |b_n-E_n|\le\exp\big((\log E_n)^{1-\delta}\big)
```

for one fixed $0<\delta<1$ force irrationality. Away from those indices only the original relative convergence is required. This complements the [spacing result](spacing.md), which allows larger errors but requires pairs of visits.

More generally let $0\le\theta<1/2$ be fixed. For any positive rationals $s_n$ of ordinary height $H(s_n)\le 2^{\theta n+o(n)}$, rationality implies

```math
 \log |b_n-s_nE_n|\ge 2^{(1-\theta-o(1))n}.
```

Here $H(p/q)=\max(p,q)$ in lowest positive terms. The lower bound means that every exponent $1-\theta-\epsilon$ with $\epsilon>0$ works for all sufficiently large $n$. No regularity of the rational targets is needed. Taking $s_n=1$ gives the lower half of the limit, and $|b_n-E_n|\le E_n$ eventually gives the other half.

## A moving quadratic estimate

Let $T$ tend to infinity through positive integers and suppose that $D$ is a positive integer, possibly depending on $T$, with $D\le T^{2\theta+o(1)}$. For every positive integer $X$ with $Y=|X^2-D4^T|\ne0$, we claim

```math
 \log Y\ge T^{1-\theta-o(1)}. \tag{1}
```

This is a restricted rational approximation argument of the kind used by [Bennett and Bugeaud](https://doi.org/10.4064/aa155-3-3). Here the quadratic field varies. We give the dependence explicitly, using a real logarithm estimate.

If $D$ is a square, factor the difference of squares to get $Y\ge 2^T$. Hence assume $D$ is nonsquare, and suppose $Y\le2^T$, since otherwise we are done. Put

```math
 L=\mathbb Q(\sqrt D),\qquad Z=X+2^T\sqrt D.
```

Then $Z$ is an algebraic integer of absolute norm $Y$ and $\log Z=T\log 2+O(\log(2D))$. Take a unit $\eta>1$ of norm one in $L$ with

```math
 1\ll R=\log\eta\ll\sqrt D\,\log^2(2D).
```

An elementary construction is given below. Write $Z=\eta^j\alpha$ with $j=\lfloor\log Z/R\rfloor=O(T)$, so $1\le\alpha<\eta$. The other conjugate of $\alpha$ has absolute value $Y/\alpha$. Since $\alpha$ is integral its absolute logarithmic height satisfies $2h(\alpha)\le R+\log Y$. Also $2h(\eta)=R$. Consider

```math
 \Lambda=\frac{\alpha}{2\sqrt D}\,\eta^j2^{-T}-1
        =\frac{X-2^T\sqrt D}{2^{T+1}\sqrt D}.
```

This quantity is nonzero and $|\Lambda|=Y/(2^{T+1}\sqrt D Z)\le 2^{-T}$. Apply [Matveev's bound](https://doi.org/10.1070/IM2000v064n06ABEH000314) in the multiplicative form of [Bugeaud, Mignotte and Siksek, Theorem 9.4](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf#page=16). All bases are positive in the chosen real embedding. There are at most three factors, the field has degree two, and the maximum absolute exponent is $O(T)$. The modified heights, which include the absolute real logarithms, are bounded respectively by constant multiples of $R+\log Y+\log(2D)$, $R$ and 1. For the first base use $h(2\sqrt D)\le\log(2\sqrt D)$ and $h(\alpha/(2\sqrt D))\le h(\alpha)+h(2\sqrt D)$. It follows that

```math
 T\ll -\log|\Lambda|\ll
 \log(2T)\,R\,\big(R+\log Y+\log(2D)\big).
```

Since $R\le T^{\theta+o(1)}$ and $2\theta<1$, the terms independent of $\log Y$ are $o(T)$. Rearrangement proves (1), with all estimates valid on subsequences.

### A unit of controlled size

Write $D=d h^2$ with $d>1$ squarefree. Use the ordinary continued fraction convergents $a/b$ to $\sqrt d$. For each, $0<|a^2-db^2|\le 2\sqrt d+1$ by $|a/b-\sqrt d|<1/b^2$. Their denominators grow by a factor at most $2\sqrt d+1$ at each step. Indeed the error is at least $1/((2\sqrt d+1)b^2)$ by the nonzero integral norm, and less than $1/(bb')$ for the next denominator $b'$.

Classify each convergent by its signed norm $M=a^2-db^2$ and $a/b$ modulo $|M|$, with one residue when $|M|=1$. The denominator is invertible because $\gcd(a,b)=1$. The residue solves $x^2\equiv d\pmod{|M|}$. For each modulus $m$ there are at most $4\tau(m)$ such roots, where $\tau$ counts divisors. In fact odd prime powers coprime to $d$ give at most two roots, powers of two coprime to $d$ give at most four, and a prime dividing squarefree $d$ gives one root at exponent one and none at larger exponents. These bounds also follow by factoring the difference of two squares. The Chinese remainder theorem and $\sum_{m\le y}\tau(m)\le y(1+\log y)$ give $O(\sqrt d\log(2d))$ classes.

Two of the first $O(\sqrt d\log(2d))$ convergents therefore share a class, taking the implicit constant large enough. Divide the larger $a+b\sqrt d$ by the smaller $a'+b'\sqrt d$. The ratio belongs to $\mathbb Z[\sqrt d]$ since $M$ divides both $aa'-dbb'$ and $a'b-ab'$. Its norm is one, hence it is a unit greater than one. Its logarithm is $O(\sqrt d\log^2(2d))$ by the denominator growth bound, and is bounded below by a positive constant since its trace is an integer exceeding two.

## The two consecutive squares cannot both be exact

Use the [tail notation](spacing.md). The rational ratios $r_j=C_{j+1}/C_j$ tend to one, and $H(r_j)\le\exp(o(j))$. From $x_j=b_j-r_j$ and $x_{j+1}=x_j b_j/r_j$,

```math
 b_n=\frac{(b_{n-1}-r_{n-1}/2)^2}{r_{n-1}}+c_n,
 \qquad c_n=r_n-r_{n-1}/4\longrightarrow3/4. \tag{2}
```

This is the [quadratic update from the 243 campaign](https://github.com/1337isnot1337/solved-conjectures/blob/734945a95ab4e6595afb7a172b0f3d309f714f33/research/erdos-graham-reciprocal-sum/recovering-the-critical-value.md). Write $r_{n-1}=a/b$, $s_n=p/q$ in lowest terms. Set $T=2^{n-1}$, $X=q(2b b_{n-1}-a)$ and $D=4abpq$. For large $n$, $X>0$ and $D\le T^{2\theta+o(1)}$. We have

```math
 X^2-D4^T=4abq^2(b_n-s_n E_n-c_n). \tag{3}
```

If the left side is nonzero, (1) gives the required estimate since $\log(4abq^2)=O(n)$ and $c_n$ stays bounded.

Suppose instead that equality to zero occurs infinitely often. By (2), positivity and $E_n=E_{n-1}^2$,

```math
 b_{n-1}=s' E_{n-1}+r_{n-1}/2,\qquad
 s'=\sqrt{r_{n-1}s_n}\in\mathbb Q_{>0}.
```

The height satisfies $H(s')^2\le H(r_{n-1})H(s_n)$, so $s'$ is an admissible target at $n-1$ with the same $\theta$. Apply the nonzero case of (3) there. The difference $b_{n-1}-s'E_{n-1}$ is bounded, so only the zero case is possible for all sufficiently late indices of this subsequence. It would give $r_{n-1}/2=c_{n-1}$. The two sides tend to $1/2$ and $3/4$ respectively, a contradiction.

## Limits of the result

The lower bound on the logarithm of the absolute error is compatible with relative error tending to zero. For example, an error of size $E_n/n$ has logarithm asymptotic to $\log E_n$. The theorem gives no contradiction in this regime. It is a written partial result without independent review or Lean verification.
