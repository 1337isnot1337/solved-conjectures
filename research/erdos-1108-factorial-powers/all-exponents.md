# All perfect powers simultaneously

**Theorem.** The set of least indices $m$ for which any finite sum of distinct factorials beginning at $m!$ is a perfect power has natural density zero. The exponent can depend on the sum.

A countable union of zero-density sets need not have density zero. The additional argument counts pairs of nearby integers whose large prime divisors give valuations with a common large prime factor.

## Many known valuations at a typical start

Take $X\le m<2X$ and $H=\lfloor(\log X)^{1/2}\rfloor$. Call $t$ useful if $3\le t\le H$, $m+t=ap$ for a prime $p>X^{3/4}$, and $a\ge2$. For large $X$, $p^2>3X$ and $3(H-1)!<X^{3/4}$. The [local calculation](least-index.md) therefore gives $v_p(S)=a-1$ for **every** factorial sum $S$ starting at $m!$. Such a prime is unique for its offset.

For all but $o(X)$ starts there are $\gg H$ useful offsets, with an absolute implied constant. Indeed, apply Matomäki–Radziwiłł, Corollary 6, at $m$ with $u=4/3$ to the interval of length $\frac12\sqrt{\log m}$. A positive proportion of its integers have a prime factor above $m^{3/4}\ge X^{3/4}$. Rounding the endpoints costs $O(1)$, as in the [fixed-exponent argument](least-index.md). The prime entries themselves contribute $O(XH/\log X)$ incidences over all starts by the prime number theorem, so removing them costs more than any fixed positive fraction of $H$ at only $o(X)$ starts. [Matomäki and Radziwiłł](https://annals.math.princeton.edu/wp-content/uploads/annals-v183-n3-p06-p.pdf)

Put $K=\tfrac13\log\log X$. For all but $o(X)$ starts the [small-prime result](least-index.md) already excludes every exponent with a prime divisor at most $K$. If a remaining sum is a perfect power, there is a prime $\ell>K$ which divides $a-1$ at every useful offset. Each such start contributes $\gg H^2$ pairs of distinct useful offsets with this same $\ell$.

## Upper bound for those pairs

A pair of offsets supplies integers $n=ap$ and $n+d=bq$ in $[X,3X]$, with $1\le d\le H$, primes $p,q>X^{3/4}$, and $2\le a,b\le Y=3X^{1/4}$, both congruent to $1$ modulo $\ell$. Each $(n,d)$ has at most $H$ possible starting indices. Write $g=\gcd(a,b)$, so $g\mid d$. The integer solutions to $bq-ap=d$ parametrize the two primes as linear forms whose slopes are $b/g$ and $a/g$. The parameter lies in an interval of length $O(Xg/(ab))$, and we may enlarge it to that length with a fixed absolute constant. This length is at least a constant times $X^{1/2}$. Translating the parameter preserves the determinant, of absolute value $d/g$.

Uniformly, the number of such prime pairs for fixed $a,b,d$ is

```math
\ll \frac{Xg}{ab(\log X)^2}\log\log X.
```

Here are details of the uniformity. A nonprimitive form forces its prime value to divide its slope, too small for this range. In the primitive case both slopes are coprime, so for every prime $s$ at least one form has a root modulo $s$. Outside the divisors of $D=(a/g)(b/g)(d/g)$ the product has two roots. If the roots cover every class at $s=2$, no large-prime pair occurs. Otherwise the two-linear-form upper-bound sieve gives a factor at most $\prod_{s\mid D}(1-1/s)^{-1}=D/\varphi(D)$. Indeed the local root count at a divisor of $D$ is one. Use the middle bound of Ford's Theorem 2.5, whose constants depend only on the number of forms. As $1\le D\le Y^2 H$, Mertens' bound gives $D/\varphi(D)\ll\log\log X$, including $D=1$ separately. One can see the last estimate by splitting the prime divisors at $\log X$. [Ford, Sieve Methods, Theorem 2.5](https://ford126.web.illinois.edu/sieve2023.pdf)

Sum this upper bound over $d$ first. The factor from the gcd disappears since $g\lfloor H/g\rfloor\le H$. Also

```math
\sum_{\substack{2\le a\le Y\\a\equiv1\pmod\ell}}\frac1a
\le \frac{1+\log Y}{\ell}.
```

Including the at most $H$ starts for each pair, the total count, summed over all eligible primes $\ell$, is at most

```math
O\left(XH^2\log\log X\sum_{\ell>K\ {\rm prime}}\ell^{-2}\right)
=O\left(\frac{XH^2\log\log X}{K\log K}\right)
=o(XH^2).
```

The prime tail bound follows by dyadic summation of Chebyshev's upper bound for $\pi(y)$. Dividing by the $\gg H^2$ contributions of each surviving start proves the result on $[X,2X)$. Dyadic summation concludes the proof.

**Remaining gap.** Density zero allows infinitely many exceptional least indices. It also allows infinitely many powers with one fixed least index. For powerful numbers the positive valuations need not share a prime divisor.
