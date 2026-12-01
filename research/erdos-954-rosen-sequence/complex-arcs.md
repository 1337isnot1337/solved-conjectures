# What Rosen’s error estimate would imply about gaps

**Conditional result, Erdős #954.** Let $A(x)$ count the positive terms of Rosen’s sequence and let $D(n)=R(n)-n$, with the zero-pairs included in $R$. Fix $0<\theta<1$. If $D(n)=O((1+n)^\theta)$ for all integers $n\ge0$, then

```math
 A(x)=\sqrt{8x/\pi}+O_\theta\bigl(x^{\theta/2}\log(2x)\bigr).
```

The constant may also depend on the constant in the hypothesis. In particular a gap following a term $a$ has length $O_\theta(a^{(1+\theta)/2}\log(2a))$. If the full fourth-root estimate holds, these exponents are $1/8+o(1)$ for the counting error and $5/8+o(1)$ for the gaps. A fixed power improvement over the latter exponent along infinitely many actual gaps would refute the conjecture. The finite gap observations in [the earlier notes](NOTES.md) do not supply that infinitude.

## Recovering the generating function on an arc

Use the notation and the exact identity from [Lemma 1(f)](PROOF.md). The series $F$ includes the term at zero. Put $g(z)=\sum_{n\ge0}D(n)z^n$ and take the analytic square root $M(z)=\sqrt{2}(1-z)^{-1/2}$ positive on the real radius. Then

```math
 F(z)^2=M(z)^2+2(1-z)g(z)-F(z^2).
```

Fix an integer $X\ge2$, set $r=\exp(-1/X)$ and $z=r e^{it}$. From the coefficient bound, $|g(z)|\ll X^{1+\theta}$. At real radii $r^j$ for fixed positive $j$, the identity and nonnegativity give $F(r^j)\ll\sqrt X$ since $\theta<1$. Choose $T=cX^{-(1+\theta)/2}$ with $c>0$ sufficiently small. For $w=z$ and $w=z^2$ on $|t|\le T$ we have

```math
 \left|\frac{F(w)^2}{M(w)^2}-1\right|
 \le |1-w|^2 |g(w)|+\tfrac12 |1-w| F(|w|^2)\le\tfrac12
```

for all sufficiently large $X$. Indeed $|1-w|\ll X^{-1}+|t|$ and the preceding bounds apply to either radius. Starting at $t=0$, the quotient $F(w)/M(w)$ has positive real part. It stays in that half-plane by continuity since the displayed disk excludes squares of purely imaginary numbers. In particular $|F(z)+M(z)|\ge |M(z)|$ and $|F(z^2)|\ll |1-z^2|^{-1/2}\ll |1-z|^{-1/2}$ on the arc. Subtract the squares and divide to get, with $u=|1-z|$,

```math
 |F(z)-M(z)|\ll 1+u^{3/2}|g(z)|.
```

The diagonal contribution $F(z^2)$ required the second application of the arc bound. Bounding it only by its value at the positive radius loses information here.

## From the arc to a pointwise count

Put $W(z)=(F(z)-M(z))/(1-z)$. Parseval and the assumed bound on $D$ give $`\|g(re^{it})\|_2\ll X^{\theta+1/2}`$ on the full circle. Since $u\asymp X^{-1}+|t|$ on the arc and $T\gg X^{-1}$, Cauchy–Schwarz gives

```math
 \int_{-T}^{T}|W(re^{it})|\,dt
 \ll \log(2X)+\left(\int_{-T}^T u\,dt\right)^{1/2}X^{\theta+1/2}
 \ll \log(2X)+X^{\theta/2}.
```

To pass to coefficients, let $L=\lceil C/T\rceil$ and $m=\lceil 5\log_2(2X)\rceil$. Use the probability polynomial

```math
 K(z)=\left(\frac{1+z+\cdots+z^{L-1}}{L}\right)^m,\qquad H=m(L-1).
```

Its coefficients are nonnegative, sum to one, and vanish above $H$. On $T\le |t|\le\pi$, $|1-z|\gg T$ and $|1-z^L|\le2$, so choosing $C$ large gives $|K(z)|\le2^{-m}$. Everywhere on the integration circle $|K|\le1$ and $|W|\ll X^{3/2}$. Cauchy’s coefficient formula, with $r^{-j}=O(1)$ for $j=X$ or $X+H$ since $H=o(X)$, now gives

```math
 |[z^j]K(z)W(z)|\ll \log(2X)+X^{\theta/2}.
```

Write $B(j)=[z^j]M(z)/(1-z)$. The binomial expansion and Stirling’s formula give $B(j)=\sqrt{8j/\pi}+O(1)$ and $B(j)-B(j-1)\ll j^{-1/2}$ for $j\ge1$. The unsmoothed coefficients of $F/(1-z)$ are $1+A(j)$ and are nondecreasing. The averages of these coefficients at $j=X$ and $j=X+H$ therefore bracket $1+A(X)$. Their model averages are between $B(X-H)$ and $B(X+H)$, which differ from $B(X)$ by $O(H/\sqrt X)$. This proves the counting bound. In an empty interval $(a,a+h]$ with $h\le a$, the change of the main term is $\gg h/\sqrt a$. Comparison with the error bounds at the endpoints gives the gap assertion, first ruling out $h=a$ for large $a$.

## Remaining step

The proof used the representation identity and positivity of the counting measure. To turn its contrapositive into a disproof one needs a lower bound along infinitely many scales for the deviations of the term count or for the lengths of empty intervals in the greedy sequence. The contact identities at the selected terms are available for this step. No such lower bound is assumed in the result above.
