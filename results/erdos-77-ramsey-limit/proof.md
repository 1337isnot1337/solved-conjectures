# Recovering Ramsey growth from covers

[Statements](README.md) · [Sources and checks](audit.md)

All graphs are finite, simple and nonempty. Logs have base two. Both threshold functions in the [statements](README.md) can be written with ordinary Ramsey numbers. In particular

```math
q(k)=\max_{\substack{s,t\ge 1\\ st\le k^2}} (R(s+1,t+1)-1).
```

Here $s,t$ are integers. The shifts matter for the finite statements.

## A common estimate

Use one row at a time in the following table. The minima are over graphs of order $n$.

| $d$ | $H(n)$ | $T(k)$ | $F(n)$ | $D(n)$ |
| --- | --- | --- | --- | --- |
| 1 | $`\min_G\max(\alpha(G),\omega(G))`$ | $r(k)$ | $Z(n)$ | $A(n)$ |
| 2 | $`\min_G\sqrt{\alpha(G)\omega(G)}`$ | $q(k)$ | $f(n)$ | $B(n)$ |

Thus $H$ is nondecreasing by restriction, $`H(n)\le k`$ exactly when $`n\le T(k)`$, and $`D(n)=(\log n)(F(n)/n)^{1/d}`$. In both rows

```math
\log T(k)=\Theta(k),\qquad H(n)=\Theta(\log n)\quad(n\to\infty).
```

Indeed a random two-colouring of order $`\lfloor 2^{k/3}\rfloor`$ has expected number of monochromatic sets of size $k+1$ at most $`2^{1+k(k+1)/3-\binom{k+1}{2}}`$, less than one for large $k$. Conversely for $`s\le t`$ and $`st\le k^2`$, the elementary Ramsey recurrence gives

```math
\log R(s+1,t+1)\le\log\binom{s+t}{s}
\le s\log(e(1+t/s))
\le k\frac{\log(e(1+t/s))}{\sqrt{t/s}}=O(k).
```

The last fraction is bounded on $`t/s\ge1`$. Inverting gives the bounds for $H$.

Put $`u(n)=H(n)^{-d}`$ and $`v(n)=n^{-1}\sum_{j=1}^n u(j)`$. The common estimate is

```math
u(n)\le F(n)/n\le v(n).
```

For the lower bound use a minimizer for $H$. In the first row every part has size at most $H(n)$. In the second row use $`\chi\ge n/\alpha`$.

For the upper bound, at order $m$ remove a largest homogeneous set in row one, or a largest independent set in row two. Charge one unit in row one. In row two charge $`1/\omega(G)`$ using the **original** graph throughout. If $a$ vertices are removed, the charge is at most $`a u(m)`$. In row two this follows from $`a\omega(G)\ge a\omega(G_m)\ge H(m)^2`$, where $G_m$ is the graph just before removal. As $u$ is nonincreasing, the sum of $u$ from $m-a+1$ to $m$ pays for the charge. The resulting partition or colouring suffices.

Splitting the average at $`\lfloor\sqrt n\rfloor`$ gives $`v(n)=O((\log n)^{-d})`$. The following tail estimate is the useful extra information. For every $`N\ge2`$,

```math
0\le\sum_{n>N}\frac{(F(n)/n)^{1/d}-1/H(n)}{n}
\le 3v(N)^{1/d}=O(1/\log N).
```

In fact $`v(n)-u(n)=(n-1)(v(n-1)-v(n))`$. For $d=1$ this telescopes directly after division by $n$. For $d=2$ use

```math
\frac{\sqrt{v(n)}-\sqrt{u(n)}}{n}
\le\frac{v(n-1)-v(n)}{\sqrt{v(n)}}
\le (1+\sqrt{2})(\sqrt{v(n-1)}-\sqrt{v(n)}),
```

since $`v(n-1)/v(n)\le n/(n-1)`$. The estimate handles long plateaux without assuming $`H(n/2)\sim H(n)`$.

## The two endpoints

For the product row we use the two endpoint identities of [Henriksson, Section 3, equation (2)](https://zenodo.org/records/24751919/files/627-diagonal-oscillation.pdf#page=2), also in [his fixed-proportions paper](https://zenodo.org/records/24751940/files/627-fixed-ramsey-proportions.pdf#page=2). In his notation $`P(k)=q(k)+1`$, since $`P(k)`$ is the first excluded order. The change of one vertex has vanishing effect on the exponent by the exponential lower bound. Since $`g(n)=B(n)^2`$ and $`B(n)`$ is nonnegative and bounded, the identities give
```math
 \liminf_n B(n)=\liminf_k\frac{\log q(k)}{k},\qquad
 \limsup_n B(n)=\limsup_k\frac{\log q(k)}{k}.
```
These formulas hold before any product comparison is imposed.

We give the parallel elementary argument for cochromatic covers. Use the first row, with $`d=1`$, $`T=r`$, $`D=A`$. Write $`a_k=\log T(k)`$. For $`j=\lceil H(n)\rceil`$ we have $`a_{j-1}\lt\log n\le a_j`$ for sufficiently large $n$. In particular $`D(n)\ge (\log n)/H(n)\ge a_{j-1}/j`$. Taking $n=T(k)$ also gives $`D(n)\ge a_k/k`$. These prove both lower bounds for the lower and upper limits respectively.

For the upper bound on the upper limit take $`m=\lfloor n/(\log n)^4\rfloor`$. Then

```math
D(n)\le(\log n)(m/n+u(m))^{1/d}
\le \frac{\log m}{H(m)}+o(1).
```

The right side has upper limit at most $`\limsup_k a_k/k`$ by the same inverse inequalities. For the upper bound on the lower limit, take $`n=k^4 T(k)`$. After the first $T(k)$ terms all $u$ are at most $`k^{-d}`$. Hence

```math
D(n)\le(a_k+4\log k)(k^{-4}+k^{-d})^{1/d}
=\frac{a_k}{k}+o(1).
```

This proves both cochromatic endpoint identities. The shifts from $r(k)$ to $R(k,k)$ leave the limiting exponents unchanged.

## The area identity

For $`1\le X\lt Y`$ put $`[t]_{X,Y}=\min(Y,\max(X,t))`$ and $`n(x)=\lceil 2^x\rceil`$. Then

```math
\int_X^Y |B(n(x))-A(n(x))|\,\frac{dx}{\log n(x)}
=
\sum_{k\ge1}
\frac{[\log q(k)]_{X,Y}-[\log r(k)]_{X,Y}}{k(k+1)}
+O(1/X).
```

The constant is independent of $Y$. The same formula holds if the absolute value is dropped.

Indeed, in each row replace $`D(n(x))/\log n(x)`$ by $`1/\lceil H(n(x))\rceil`$. The integrated absolute error is $O(1/X)$. The tail estimate applies because each step with $n(x)=n$ has length at most $`\log(n/(n-1))=O(1/n)`$. Rounding $H$ costs at most $`1/H^2=O(1/x^2)`$ pointwise. Now

```math
\frac{1}{\lceil H(n(x))\rceil}
=\sum_{k\ge1}\frac{\mathbf 1_{\{x\le\log T(k)\}}}{k(k+1)}
```

by telescoping. The product row dominates the diagonal row term by term. Subtract and integrate, using the reverse triangle inequality for the unsigned comparison. The series test in the overview follows by taking $X=1$ and letting $Y$ grow, since the full step lengths are comparable to $1/n$ and only finitely many lower endpoints lie below one.

## From a small gap to balanced graphs

Logarithmic density zero for a set $S$ means $`\sum_{n\in S,\ n\le M}1/n=o(\log M)`$. In the step representation $n(x)$ this is equivalent to the corresponding set of $x$ having length $o(Y)$ in $[1,Y]$.

Suppose $`\log(q(k)/r(k))=o(k)`$. On $[X,2X]$ the nonzero terms of the area identity have $`k=\Theta(X)`$ by the exponential bounds. Each numerator is $o(X)$ uniformly there, so the integral is $o(1)$. Multiplying by $`\log n(x)\le 2X+1`$ shows that the ordinary integral of $|B-A|$ on this interval is $o(X)$. Summing over dyadic intervals and using boundedness at the bottom proves the logarithmic density condition.

Now assume just that density condition. Write $`h(n)=\min_G\max(\alpha(G),\omega(G))`$. The tail estimate in row one gives

```math
\int_X^{2X}
\left|A(n(x))-\frac{\log n(x)}{h(n(x))}\right|\,dx=O(1).
```

Consequently for each fixed tolerance, $`B(n)-(\log n)/h(n)`$ exceeds that tolerance in absolute value only on a set of logarithmic density zero.

There is a sequence along which the difference tends to zero and $`\log n_{i+1}/\log n_i\to1`$. To see this, for each fixed integer $j\ge1$ partition $`[2^m,2^{m+1})`$ into $j$ equal intervals in $x$. For all sufficiently large $m$ each contains a good point with tolerance $1/j$, since the entire bad length is $o(2^m)$. Use the largest $`j\le m`$ for which this works at level $m$ and pick one good point per interval. Then $j$ tends to infinity. Rounding by $n(x)$ preserves the ratio assertion. Discard initial levels and any repetitions.

At these orders take a graph realizing $h=h(n)$. Since $`(\log n)/h`$ is bounded below away from zero, $`f(n)=(1+o(1))n/h^2`$. We have

```math
n/h\le \chi\le f(n)\omega\le f(n)h=(1+o(1))n/h.
```

Thus $`\omega\sim h`$ too, by the middle inequality. This proves both required relations for the graphs.

## The obstruction on whole intervals

Suppose the subexponential comparison fails. Then for some $`\epsilon>0`$ and arbitrarily large $k$,

```math
\log q(k)\ge \log r(k)+\epsilon k.
```

First, a large gap persists when the diagonal parameter is slightly enlarged. For integers $b\ge0$,

```math
r(k+b)+1\le 4^b\binom{k+b}{b}(r(k)+1).
```

Indeed iterate the two-term Ramsey recurrence until one coordinate first hits $k+1$. This takes at most $2b$ steps, with each leaf bounded by $R(k+1+b,k+1)$. For $`1\le j\le k+1`$,

```math
R(k+1+b,j)\le \binom{b+j-1}{b}R(k+1,k+1)
```

by Pascal induction from $b=0$ and $j=1$. Choose a fixed $`\delta>0`$ so small that $`2\delta+\delta\log(e(1+\delta)/\delta)\lt\epsilon/4`$. For $`t=k+\lfloor\delta k\rfloor`$ we obtain $`r(t)\le r(k)2^{\epsilon k/3}`$ for all sufficiently large $k$ in the subsequence.

Consider every integer order in

```math
\log r(k)+\epsilon k/2\le\log n\le\log r(k)+3\epsilon k/4 .
```

Then $`n\le q(k)`$, so by restriction $`f(n)\ge n/k^2`$. Also $`r(t)/n\le2^{-\epsilon k/6}`$. In any graph at this order with $`\omega\le t`$, repeatedly remove independent sets of size $t+1$ until at most $r(t)$ vertices remain, then use singletons. Therefore

```math
\chi\le n/(t+1)+r(t)\le (1/(1+\delta)+o(1))n/k .
```

Choose a fixed $`0\lt\eta\lt1`$ with $`(1+\eta)/(1-\eta)\lt(1+\delta)^2`$ and $`1-\eta>1/(1+\delta)`$. If a graph in this interval satisfied both

```math
\chi/\omega\ge(1-\eta)f(n),\qquad
1-\eta\le\chi\omega/n\le1+\eta ,
```

then division would give $`\omega\le k\sqrt{(1+\eta)/(1-\eta)}\le t`$ for large $k$, while multiplication gives $`\chi\ge(1-\eta)n/k`$. This contradicts the colouring bound.

The ratio of the upper to lower **logarithmic** endpoints is bounded away from one since $`\log r(k)=O(k)`$. Every sequence as in the third condition must therefore hit these intervals at arbitrarily large orders. This contradiction proves the remaining implication. It also proves the stated uniform obstruction, since each interval contains $`[N,N^{1+c}]`$ for some fixed $c>0$ and $N$ tending to infinity.

Finally, under the comparison the two pairs of endpoints coincide. Equality within one pair is then equivalent to equality within the other. No step identifies the two endpoints of either pair unconditionally.
